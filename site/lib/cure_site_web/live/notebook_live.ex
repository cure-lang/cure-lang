defmodule CureSiteWeb.NotebookLive do
  @moduledoc """
  Browser Cure notebook with Livebook-style interactive features.

  Supports mixed Cure code cells and rendered Markdown prose cells,
  per-cell staleness badges powered by `Cure.Notebook.Graph`, single-cell
  and full-notebook execution, cell reordering, live multi-tab PubSub
  synchronization, and `.cure.md` / `.livemd` import & export.
  """

  use CureSiteWeb, :live_view

  alias CureSiteWeb.Notebook

  @impl true
  def mount(%{"id" => id}, _session, socket) do
    {:ok, pid} = Notebook.ensure_started(id)

    if connected?(socket) do
      Phoenix.PubSub.subscribe(CureSite.PubSub, Notebook.topic(id))
    end

    cells = Notebook.cells(pid)
    results = pid |> Notebook.results() |> Map.new(&{&1.index, &1})
    stale = Notebook.stale_indices(pid)

    {:ok,
     socket
     |> assign(:page_title, "Cure Notebook")
     |> assign(:notebook_id, id)
     |> assign(:notebook, pid)
     |> assign(:cells, cells)
     |> assign(:results, results)
     |> assign(:stale, stale)
     |> assign(:editing_md, MapSet.new())
     |> assign(:panel, nil)
     |> assign(:export_content, nil)
     |> assign(:export_format, nil)
     |> assign(:import_text, "")
     |> assign(:run_error, nil)}
  end

  # -- PubSub live sync --------------------------------------------------------

  @impl true
  def handle_info({:notebook_updated, %{cells: cells, results: results, stale: stale}}, socket) do
    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:results, Map.new(results, &{&1.index, &1}))
     |> assign(:stale, stale)}
  end

  # -- Cell editing & structure ------------------------------------------------

  @impl true
  def handle_event("update_cell", %{"index" => index, "code" => code}, socket) do
    idx = String.to_integer(index)
    cells = update_cell(socket.assigns.cells, idx, code)
    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  def handle_event("add_cell", _params, socket) do
    cells =
      socket.assigns.cells ++
        [
          %{
            index: length(socket.assigns.cells) + 1,
            type: :code,
            code: "",
            skip: false,
            silent: false,
            expect_error: nil
          }
        ]

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  def handle_event("add_markdown", _params, socket) do
    new_index = length(socket.assigns.cells) + 1

    cells =
      socket.assigns.cells ++
        [
          %{
            index: new_index,
            type: :markdown,
            code: "## Section\n\nWrite Markdown prose here.",
            skip: false,
            silent: false,
            expect_error: nil
          }
        ]

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:editing_md, MapSet.put(socket.assigns.editing_md, new_index))}
  end

  def handle_event("insert_cell", %{"index" => index, "type" => type}, socket) do
    idx = String.to_integer(index)
    cell_type = if type == "markdown", do: :markdown, else: :code
    default_code = if cell_type == :markdown, do: "", else: ""

    cells =
      Notebook.insert_cell(socket.assigns.notebook, idx, %{type: cell_type, code: default_code})

    editing_md =
      if cell_type == :markdown do
        MapSet.put(socket.assigns.editing_md, idx)
      else
        socket.assigns.editing_md
      end

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:editing_md, editing_md)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  def handle_event("move_cell", %{"index" => index, "dir" => dir}, socket) do
    idx = String.to_integer(index)
    direction = if dir == "up", do: :up, else: :down
    cells = Notebook.move_cell(socket.assigns.notebook, idx, direction)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  def handle_event("toggle_md_edit", %{"index" => index}, socket) do
    idx = String.to_integer(index)

    editing_md =
      if MapSet.member?(socket.assigns.editing_md, idx) do
        MapSet.delete(socket.assigns.editing_md, idx)
      else
        MapSet.put(socket.assigns.editing_md, idx)
      end

    {:noreply, assign(socket, :editing_md, editing_md)}
  end

  def handle_event("toggle_skip", %{"index" => index}, socket) do
    target = String.to_integer(index)

    cells =
      Enum.map(socket.assigns.cells, fn cell ->
        if cell.index == target, do: %{cell | skip: !cell.skip}, else: cell
      end)

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  def handle_event("toggle_silent", %{"index" => index}, socket) do
    target = String.to_integer(index)

    cells =
      Enum.map(socket.assigns.cells, fn cell ->
        if cell.index == target, do: %{cell | silent: !cell.silent}, else: cell
      end)

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  def handle_event("remove_cell", %{"index" => index}, socket) do
    target = String.to_integer(index)

    cells =
      socket.assigns.cells
      |> Enum.reject(&(&1.index == target))
      |> Enum.with_index(1)
      |> Enum.map(fn {cell, i} -> %{cell | index: i} end)

    results =
      socket.assigns.results
      |> Enum.reject(fn {i, _res} -> i == target end)
      |> Map.new(fn {i, res} ->
        new_i = if i > target, do: i - 1, else: i
        {new_i, %{res | index: new_i}}
      end)

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:results, results)
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))}
  end

  # -- Execution ---------------------------------------------------------------

  def handle_event("run", _params, socket) do
    case Notebook.run(socket.assigns.notebook) do
      {:ok, results} ->
        {:noreply,
         socket
         |> assign(:results, Map.new(results, &{&1.index, &1}))
         |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))
         |> assign(:run_error, nil)}

      {:error, reason} ->
        {:noreply, assign(socket, :run_error, reason)}
    end
  end

  def handle_event("run_cell", %{"index" => index}, socket) do
    idx = String.to_integer(index)

    case Notebook.run_cell(socket.assigns.notebook, idx) do
      {:ok, results} ->
        {:noreply,
         socket
         |> assign(:results, Map.new(results, &{&1.index, &1}))
         |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))
         |> assign(:run_error, nil)}

      {:error, reason} ->
        {:noreply, assign(socket, :run_error, reason)}
    end
  end

  def handle_event("reset_session", _params, socket) do
    :ok = Notebook.reset(socket.assigns.notebook)

    {:noreply,
     socket
     |> assign(:results, %{})
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))
     |> assign(:run_error, nil)}
  end

  # -- Import / Export (.cure.md & .livemd) ------------------------------------

  def handle_event("export", %{"format" => format}, socket) do
    content =
      case format do
        "livemd" -> Notebook.export_livemd(socket.assigns.notebook)
        _ -> Notebook.markdown(socket.assigns.notebook)
      end

    {:noreply,
     socket
     |> assign(:panel, :export)
     |> assign(:export_format, format)
     |> assign(:export_content, content)}
  end

  def handle_event("open_import", _params, socket) do
    {:noreply, assign(socket, :panel, :import)}
  end

  def handle_event("close_panel", _params, socket) do
    {:noreply, assign(socket, :panel, nil)}
  end

  def handle_event("do_import", %{"source" => source}, socket) do
    cells = Notebook.import_source(socket.assigns.notebook, source)

    {:noreply,
     socket
     |> assign(:cells, cells)
     |> assign(:results, %{})
     |> assign(:stale, Notebook.stale_indices(socket.assigns.notebook))
     |> assign(:panel, nil)
     |> assign(:import_text, "")}
  end

  # -- Internals ---------------------------------------------------------------

  defp update_cell(cells, index, code) do
    Enum.map(cells, fn cell ->
      if cell.index == index, do: %{cell | code: code}, else: cell
    end)
  end

  defp render_markdown(text) do
    MDEx.to_html!(text || "")
  end

  defp cell_badge(cell, results, stale) do
    case Map.get(results, cell.index) do
      %{status: :error} ->
        {:error, "error"}

      %{status: :skipped} ->
        {:skipped, "skipped"}

      %{status: :ok} ->
        if MapSet.member?(stale, cell.index), do: {:stale, "stale"}, else: {:ok, "fresh"}

      nil ->
        if cell.skip, do: {:skipped, "skip"}, else: {:stale, "not run"}
    end
  end

  @impl true
  def render(assigns) do
    ~H"""
    <Layouts.app flash={@flash}>
      <div>
        <div class="flex flex-wrap items-center justify-between gap-3">
          <div>
            <h1 class="text-3xl font-bold">Notebook</h1>
            <p class="mt-1 text-sm text-base-content/70">
              Session <code class="font-mono">{@notebook_id}</code>
              — mixed Cure and Markdown cells with live sync and <code>.livemd</code>
              export.
            </p>
          </div>
          <div class="flex flex-wrap gap-2">
            <button
              type="button"
              phx-click="open_import"
              class="rounded-md border border-base-300 px-2.5 py-1 text-xs"
            >
              Import
            </button>
            <button
              type="button"
              phx-click="export"
              phx-value-format="cure_md"
              class="rounded-md border border-base-300 px-2.5 py-1 text-xs"
            >
              Export .cure.md
            </button>
            <button
              type="button"
              phx-click="export"
              phx-value-format="livemd"
              class="rounded-md border border-base-300 px-2.5 py-1 text-xs"
            >
              Export .livemd
            </button>
            <button
              type="button"
              phx-click="reset_session"
              class="rounded-md border border-base-300 px-2.5 py-1 text-xs"
            >
              Reset
            </button>
          </div>
        </div>

        <div :if={@panel == :export} class="mt-4 rounded-lg border border-base-300 bg-base-200 p-4">
          <div class="mb-2 flex items-center justify-between">
            <span class="text-xs font-semibold uppercase tracking-wide text-base-content/70">
              Exported ({if @export_format == "livemd",
                do: ".livemd (Elixir Livebook)",
                else: ".cure.md"})
            </span>
            <button type="button" phx-click="close_panel" class="text-xs text-base-content/60">
              close
            </button>
          </div>
          <pre class="max-h-72 overflow-auto rounded bg-base-100 p-3 font-mono text-xs">{@export_content}</pre>
        </div>

        <div :if={@panel == :import} class="mt-4 rounded-lg border border-base-300 bg-base-200 p-4">
          <div class="mb-2 flex items-center justify-between">
            <span class="text-xs font-semibold uppercase tracking-wide text-base-content/70">
              Import .cure.md or .livemd
            </span>
            <button type="button" phx-click="close_panel" class="text-xs text-base-content/60">
              close
            </button>
          </div>
          <form phx-submit="do_import" class="flex flex-col gap-2">
            <textarea
              name="source"
              rows="8"
              placeholder="Paste .cure.md or .livemd content here..."
              class="w-full rounded border border-base-300 bg-base-100 p-2 font-mono text-xs"
            >{@import_text}</textarea>
            <div class="flex justify-end gap-2">
              <button
                type="submit"
                class="rounded-md bg-primary px-3 py-1 text-xs font-semibold text-primary-content"
              >
                Import notebook
              </button>
            </div>
          </form>
        </div>

        <div class="mt-6 flex flex-col gap-4">
          <div :for={cell <- @cells}>
            <%= if cell.type == :markdown do %>
              <div class="rounded-lg border border-base-300 bg-base-100 p-4">
                <div class="mb-2 flex items-center gap-2 text-xs text-base-content/60">
                  <span class="font-mono">markdown {cell.index}</span>
                  <button
                    type="button"
                    phx-click="toggle_md_edit"
                    phx-value-index={cell.index}
                    class="ml-auto rounded px-2 py-0.5 hover:bg-base-200"
                  >
                    {if MapSet.member?(@editing_md, cell.index), do: "preview", else: "edit"}
                  </button>
                  <button
                    type="button"
                    phx-click="move_cell"
                    phx-value-index={cell.index}
                    phx-value-dir="up"
                    class="rounded px-1.5 py-0.5 hover:bg-base-200"
                    title="Move up"
                  >
                    ↑
                  </button>
                  <button
                    type="button"
                    phx-click="move_cell"
                    phx-value-index={cell.index}
                    phx-value-dir="down"
                    class="rounded px-1.5 py-0.5 hover:bg-base-200"
                    title="Move down"
                  >
                    ↓
                  </button>
                  <button
                    type="button"
                    phx-click="remove_cell"
                    phx-value-index={cell.index}
                    class="rounded-md px-2 py-0.5 hover:text-error"
                  >
                    remove
                  </button>
                </div>

                <%= if MapSet.member?(@editing_md, cell.index) do %>
                  <form phx-change="update_cell" phx-value-index={cell.index}>
                    <textarea
                      name="code"
                      rows="4"
                      phx-debounce="150"
                      class="w-full rounded border border-base-300 bg-base-200 p-2 font-mono text-sm"
                    >{cell.code}</textarea>
                  </form>
                <% else %>
                  <div class="prose prose-sm max-w-none">
                    {Phoenix.HTML.raw(render_markdown(cell.code))}
                  </div>
                <% end %>
              </div>
            <% else %>
              <% {badge_kind, badge_label} = cell_badge(cell, @results, @stale) %>
              <div class="cure-code-window !mb-0">
                <div class="cure-code-window-bar">
                  <span class="cure-code-window-dots" aria-hidden="true"><i></i><i></i><i></i></span>
                  <span class="cure-code-window-label">cell {cell.index}</span>
                  <span class={[
                    "rounded px-1.5 py-0.5 text-[10px] font-semibold uppercase tracking-wide",
                    badge_kind == :ok && "bg-success/15 text-success",
                    badge_kind == :stale && "bg-warning/15 text-warning",
                    badge_kind == :error && "bg-error/15 text-error",
                    badge_kind == :skipped && "bg-base-300 text-base-content/60"
                  ]}>
                    {badge_label}
                  </span>
                  <button
                    type="button"
                    phx-click="run_cell"
                    phx-value-index={cell.index}
                    class="ml-auto rounded-md border border-base-300 px-2 py-0.5 text-xs hover:bg-base-200"
                  >
                    Evaluate
                  </button>
                  <button
                    type="button"
                    phx-click="toggle_silent"
                    phx-value-index={cell.index}
                    class={[
                      "rounded-md border px-2 py-0.5 text-xs",
                      if(cell.silent,
                        do: "border-primary bg-primary/10 text-primary",
                        else: "border-base-300 text-base-content/60 hover:bg-base-200"
                      )
                    ]}
                  >
                    silent
                  </button>
                  <label class="flex items-center gap-1 text-xs text-base-content/60">
                    <input
                      type="checkbox"
                      checked={cell.skip}
                      phx-click="toggle_skip"
                      phx-value-index={cell.index}
                      class="checkbox checkbox-xs"
                    /> skip
                  </label>
                  <button
                    type="button"
                    phx-click="move_cell"
                    phx-value-index={cell.index}
                    phx-value-dir="up"
                    class="rounded px-1.5 py-0.5 text-xs text-base-content/60 hover:bg-base-200"
                    title="Move up"
                  >
                    ↑
                  </button>
                  <button
                    type="button"
                    phx-click="move_cell"
                    phx-value-index={cell.index}
                    phx-value-dir="down"
                    class="rounded px-1.5 py-0.5 text-xs text-base-content/60 hover:bg-base-200"
                    title="Move down"
                  >
                    ↓
                  </button>
                  <button
                    type="button"
                    phx-click="remove_cell"
                    phx-value-index={cell.index}
                    class="rounded-md px-2 py-1 text-xs text-base-content/60 hover:text-error"
                  >
                    remove
                  </button>
                </div>

                <form phx-change="update_cell" phx-value-index={cell.index}>
                  <textarea
                    name="code"
                    wrap="off"
                    spellcheck="false"
                    autocapitalize="off"
                    autocomplete="off"
                    phx-debounce="150"
                    class="w-full font-mono text-sm"
                  >{cell.code}</textarea>
                </form>

                <%= case Map.get(@results, cell.index) do %>
                  <% nil -> %>
                  <% result -> %>
                    <div class="border-t border-base-300 bg-base-200 p-3 font-mono text-sm">
                      <%= case result.status do %>
                        <% :ok -> %>
                          <pre class="whitespace-pre-wrap text-base-content/80">{result.output}</pre>
                        <% :skipped -> %>
                          <p class="text-base-content/50">skipped</p>
                        <% :error -> %>
                          <pre class="whitespace-pre-wrap text-error">{result.output}</pre>
                      <% end %>
                    </div>
                <% end %>
              </div>
            <% end %>
          </div>

          <p :if={@run_error} class="text-sm text-error">{@run_error}</p>

          <div class="flex flex-wrap gap-3">
            <button
              type="button"
              phx-click="add_cell"
              class="rounded-md border border-base-300 px-3 py-1 text-sm"
            >
              Add cell
            </button>
            <button
              type="button"
              phx-click="add_markdown"
              class="rounded-md border border-base-300 px-3 py-1 text-sm"
            >
              Add Markdown
            </button>
            <button
              type="button"
              phx-click="run"
              phx-disable-with="Running…"
              class="rounded-md bg-primary px-3 py-1 text-sm font-semibold text-primary-content"
            >
              Run
            </button>
          </div>
        </div>
      </div>
    </Layouts.app>
    """
  end
end
