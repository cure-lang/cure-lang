defmodule Cure.Compiler.Artifacts.Lock do
  @moduledoc false

  require Logger

  alias Cure.Compiler.Context, as: CompilerContext

  @lock_name ".cure_artifact.lock"

  @spec with_lock(Path.t(), (-> result), keyword()) :: result | {:error, term()} when result: term()
  def with_lock(output_root, fun, opts \\ []) when is_function(fun, 0) and is_list(opts) do
    if match?({:ok, %File.Stat{type: :symlink}}, File.lstat(output_root)) and not File.exists?(output_root) do
      File.rm_rf!(output_root)
    end

    File.mkdir_p!(output_root)
    path = Path.join(output_root, @lock_name)

    case acquire(path, opts) do
      {:ok, handle} ->
        owner = lock_owner(path)
        write_owner(path, owner)

        try do
          CompilerContext.with_field(:artifact_lock_owner, {handle, path, owner}, fun)
        after
          release(handle)
        end

      {:error, reason} ->
        {:error, {:artifact_lock_failed, reason}}
    end
  end

  @doc false
  @spec set_intended_generation(binary()) :: :ok
  def set_intended_generation(generation) when is_binary(generation) do
    case CompilerContext.get(:artifact_lock_owner) do
      {handle, path, owner} ->
        owner = Map.put(owner, :intended_generation, generation)
        write_owner(path, owner)
        CompilerContext.put(:artifact_lock_owner, {handle, path, owner})
        :ok

      nil ->
        :ok
    end
  end

  defp acquire(path, opts) do
    case kernel_lock_command(path, opts) do
      {:ok, executable, args} -> acquire_kernel(executable, args, path)
      :unavailable -> {:error, :kernel_file_lock_unavailable}
    end
  end

  # SwiftPM uses flock(2) on Unix and LockFileEx on Windows. Use the platform's
  # standard flock frontend as a tiny port owner: the child prints only after
  # the kernel lock is held, then remains alive reading its stdin. Closing the
  # port exits the child and the kernel releases the lock, including when the
  # BEAM crashes. Ownership never depends on deleting the path, avoiding
  # marker-file ABA races. A non-blocking probe lets us report the current
  # owner before waiting indefinitely for a legitimate long-running writer.
  defp acquire_kernel(executable, args, path) do
    port =
      Port.open({:spawn_executable, executable}, [
        :binary,
        :exit_status,
        :use_stdio,
        {:line, 1_024},
        {:args, args}
      ])

    await_kernel_lock(port, path)
  rescue
    error -> {:error, {:kernel_lock, Exception.message(error)}}
  end

  defp await_kernel_lock(port, path) do
    receive do
      {^port, {:data, {:eol, "CURE_LOCK_BUSY"}}} ->
        log_waiting_owner(path)
        await_kernel_lock(port, path)

      {^port, {:data, {:eol, "CURE_LOCK_ACQUIRED"}}} ->
        {:ok, {:kernel, port}}

      {^port, {:exit_status, status}} ->
        {:error, {:kernel_lock_exited, status}}
    end
  end

  defp kernel_lock_command(path, opts) do
    backend = Keyword.get_lazy(opts, :backend, fn -> Application.get_env(:cure, :artifact_lock_backend, :auto) end)
    shell = System.find_executable("sh")
    flock = System.find_executable("flock")
    perl = System.find_executable("perl")
    python = System.find_executable("python3") || System.find_executable("python")

    case backend do
      :flock when is_binary(shell) and is_binary(flock) ->
        flock_command(shell, flock, path)

      :perl when is_binary(perl) ->
        perl_command(perl, path)

      :python when is_binary(python) ->
        python_command(python, path)

      :auto ->
        cond do
          shell && flock -> flock_command(shell, flock, path)
          perl -> perl_command(perl, path)
          python -> python_command(python, path)
          true -> :unavailable
        end

      _ ->
        :unavailable
    end
  end

  defp flock_command(shell, flock, path) do
    script =
      "exec 9>>\"$1\" || exit 73; " <>
        "if \"$2\" -n 9; then :; " <>
        "else printf 'CURE_LOCK_BUSY\\n'; \"$2\" 9 || exit 75; fi; " <>
        "printf 'CURE_LOCK_ACQUIRED\\n'; IFS= read -r _"

    {:ok, shell, ["-c", script, "cure-artifact-lock", path, flock]}
  end

  defp perl_command(perl, path) do
    script =
      "$| = 1; " <>
        "open(my $fh, '>>', $ARGV[0]) or exit 73; " <>
        "use Fcntl qw(:flock); " <>
        "if (!flock($fh, LOCK_EX | LOCK_NB)) { " <>
        "  print \"CURE_LOCK_BUSY\\n\"; " <>
        "  flock($fh, LOCK_EX) or exit 75; " <>
        "} " <>
        "print \"CURE_LOCK_ACQUIRED\\n\"; " <>
        "<STDIN>;"

    {:ok, perl, ["-e", script, "--", path]}
  end

  defp python_command(python, path) do
    script =
      "import fcntl, sys\n" <>
        "try:\n" <>
        "    f = open(sys.argv[1], 'a')\n" <>
        "except OSError:\n" <>
        "    sys.exit(73)\n" <>
        "try:\n" <>
        "    fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)\n" <>
        "except (BlockingIOError, OSError):\n" <>
        "    sys.stdout.write('CURE_LOCK_BUSY\\n')\n" <>
        "    sys.stdout.flush()\n" <>
        "    try:\n" <>
        "        fcntl.flock(f.fileno(), fcntl.LOCK_EX)\n" <>
        "    except OSError:\n" <>
        "        sys.exit(75)\n" <>
        "sys.stdout.write('CURE_LOCK_ACQUIRED\\n')\n" <>
        "sys.stdout.flush()\n" <>
        "sys.stdin.readline()\n"

    {:ok, python, ["-S", "-c", script, path]}
  end

  defp release({:kernel, port}) do
    if Port.info(port) do
      Port.command(port, "release\n")

      receive do
        {^port, {:exit_status, _status}} -> :ok
      after
        2_000 -> safe_port_close(port)
      end

      # Receiving the child exit status and closing the BEAM-side handle are
      # distinct operations. Discard the port handle deterministically.
      safe_port_close(port)
    end

    :ok
  catch
    :error, :badarg -> :ok
  end

  defp safe_port_close(port) do
    if Port.info(port), do: Port.close(port)
    :ok
  catch
    :error, :badarg -> :ok
  end

  defp lock_owner(path) do
    %{
      node: to_string(node()),
      pid: inspect(self()),
      os_pid: System.pid(),
      host: hostname(),
      acquired_at: System.os_time(:second),
      output_root: Path.dirname(path),
      intended_generation: :pending
    }
  end

  defp log_waiting_owner(path) do
    owner = read_owner(path)

    Logger.info(fn ->
      case owner do
        %{os_pid: os_pid, output_root: output_root} = details ->
          generation = Map.get(details, :intended_generation, :pending)

          "another Cure compiler (OS PID #{os_pid}) is publishing artifacts to " <>
            "#{output_root}; waiting for generation #{inspect(generation)} to finish"

        _ ->
          "another Cure compiler is publishing artifacts; waiting for it to finish"
      end
    end)
  end

  defp read_owner(path) do
    with {:ok, binary} <- File.read(path),
         owner when is_map(owner) <- :erlang.binary_to_term(binary, [:safe]) do
      owner
    else
      _ -> nil
    end
  rescue
    _ -> nil
  end

  defp write_owner(path, owner) do
    File.write!(path, :erlang.term_to_binary(owner, [:deterministic]), [:sync])
  end

  defp hostname do
    case :inet.gethostname() do
      {:ok, host} -> List.to_string(host)
      {:error, _} -> "unknown"
    end
  end
end
