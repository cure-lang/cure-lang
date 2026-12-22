defmodule CureSiteWeb.NotebookLive do
  @moduledoc """
  Browser Cure notebook (Phase 4).

  A cell list where each cell is a Cure code block. Editing a cell and
  pressing **Run** re-evaluates only the cells the edit invalidated —
  `Cure.Notebook.Graph` decides which — and carries the rest of the
  results over from the previous run.

  ## Session

  The notebook's state lives in a `CureSiteWeb.Notebook` process, not in
  the LiveView. That way a page reload or a second tab sees the same
  cells and results, and a runaway cell is contained by the session's
  supervisor rather than taking the LiveView down with it.

  The notebook id comes from the URL (`/notebook/:id`), so a link is
  shareable.
  """

  use CureSiteWeb, :live_view

  alias CureSiteWeb.Notebook

  @impl true
  def mount(%{"id" => id}, _session, socket) do
    {:ok, pid} = Notebook.ensure_started(id)

    cells = Notebook.cells(pid)
    results = pid |> Notebook.results() |> Map.new(&{&1.index, &1})

    {:ok,
     socket
     |> assign(:page_title, "Cure Notebook")
     |> assign(:notebook_id, id)
     |> assign(:notebook, pid)
     |> assign(:cells, cells)
     |> assign(:results, results)
     |> assign(:run_error, nil)}
  end

  @impl true
  def handle_event("update_cell", %{"index" => index, "code" => code}, socket) do
    cells = update_cell(socket.assigns.cells, String.to_integer(index), code)
    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply, assign(socket, :cells, cells)}
  end

  def handle_event("add_cell", _params, socket) do
    cells =
      socket.assigns.cells ++ [%{index: length(socket.assigns.cells) + 1, code: "", skip: false}]

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply, assign(socket, :cells, cells)}
  end

  def handle_event("toggle_skip", %{"index" => index}, socket) do
    target = String.to_integer(index)

    cells =
      Enum.map(socket.assigns.cells, fn cell ->
        if cell.index == target, do: %{cell | skip: !cell.skip}, else: cell
      end)

    :ok = Notebook.set_cells(socket.assigns.notebook, cells)

    {:noreply, assign(socket, :cells, cells)}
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
     |> assign(:results, results)}
  end

  def handle_event("run", _params, socket) do
    case Notebook.run(socket.assigns.notebook) do
      {:ok, results} ->
        {:noreply,
         socket
         |> assign(:results, Map.new(results, &{&1.index, &1}))
         |> assign(:run_error, nil)}

      {:error, reason} ->
        {:noreply, assign(socket, :run_error, reason)}
    end
  end

  # -- Internals ---------------------------------------------------------------

  defp update_cell(cells, index, code) do
    Enum.map(cells, fn cell ->
      if cell.index == index, do: %{cell | code: code}, else: cell
    end)
  end

  @impl true
  def render(assigns) do
    ~H"""
    <Layouts.app flash={@flash}>
      <div>
        <h1 class="text-3xl font-bold">Notebook</h1>
        <p class="mt-2 text-base-content/70">
          Each cell is a Cure code block. <strong>Run</strong> evaluates the
          notebook; editing a cell re-runs only that cell and its dependents.
        </p>

        <div class="mt-8 flex flex-col gap-4">
          <div :for={cell <- @cells} class="cure-code-window !mb-0">
            <div class="cure-code-window-bar">
              <span class="cure-code-window-dots" aria-hidden="true"><i></i><i></i><i></i></span>
              <span class="cure-code-window-label">cell {cell.index}</span>
              <label class="ml-auto flex items-center gap-1 text-xs text-base-content/60">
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

          <p :if={@run_error} class="text-sm text-error">{@run_error}</p>

          <div class="flex gap-3">
            <button
              type="button"
              phx-click="add_cell"
              class="rounded-md border border-base-300 px-3 py-1 text-sm"
            >
              Add cell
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
