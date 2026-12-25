if Code.ensure_loaded?(Kino.SmartCell) do
  defmodule Cure.Livebook.SmartCell do
    @moduledoc """
    Livebook Smart Cell for writing and evaluating Cure code directly inside
    Elixir Livebook.

    Registered automatically when `:kino` is loaded alongside `:cure`. Provides
    Livebook's built-in collaborative editor alongside controls for:

      * **Session** -- share definitions across cells in the same named session
      * **Mode** -- `normal`, `silent`, `skip`, or `expect_error` (`E###`)
      * **Assign to** -- optional Elixir variable name to bind the raw BEAM value
    """

    use Kino.JS
    use Kino.JS.Live
    use Kino.SmartCell, name: "Cure"

    @default_session "default"
    @valid_modes ~w(normal silent skip expect_error)

    @impl true
    def init(attrs, ctx) do
      source = attrs["source"] || ""
      session = attrs["session"] || @default_session
      mode = if attrs["mode"] in @valid_modes, do: attrs["mode"], else: "normal"
      expect_error = attrs["expect_error"] || ""
      assign_to = attrs["assign_to"] || ""

      ctx =
        assign(ctx,
          source: source,
          session: session,
          mode: mode,
          expect_error: expect_error,
          assign_to: assign_to
        )

      {:ok, ctx, editor: [source: source, placement: :bottom]}
    end

    @impl true
    def handle_connect(ctx) do
      payload = %{
        session: ctx.assigns.session,
        mode: ctx.assigns.mode,
        expect_error: ctx.assigns.expect_error,
        assign_to: ctx.assigns.assign_to
      }

      {:ok, payload, ctx}
    end

    @impl true
    def handle_editor_change(source, ctx) do
      {:ok, assign(ctx, source: source)}
    end

    @impl true
    def handle_event("update_field", %{"field" => field, "value" => value}, ctx)
        when field in ~w(session mode expect_error assign_to) do
      key = String.to_existing_atom(field)
      value = if field == "mode" and value not in @valid_modes, do: "normal", else: value
      broadcast_event(ctx, "update_field", %{"field" => field, "value" => value})
      {:noreply, assign(ctx, [{key, value}])}
    end

    def handle_event(_event, _payload, ctx), do: {:noreply, ctx}

    @impl true
    def to_attrs(ctx) do
      %{
        "source" => ctx.assigns.source,
        "session" => ctx.assigns.session,
        "mode" => ctx.assigns.mode,
        "expect_error" => ctx.assigns.expect_error,
        "assign_to" => ctx.assigns.assign_to
      }
    end

    @impl true
    def to_source(attrs) do
      source = attrs["source"] || ""
      session = attrs["session"] || @default_session
      mode = attrs["mode"] || "normal"
      expect_error = attrs["expect_error"] || ""
      assign_to = String.trim(attrs["assign_to"] || "")

      tags = build_tags(mode, expect_error)

      opts =
        []
        |> then(fn o ->
          if session != "" and session != @default_session do
            Keyword.put(o, :session, session)
          else
            o
          end
        end)
        |> then(fn o ->
          if tags != [] do
            Keyword.put(o, :tags, tags)
          else
            o
          end
        end)

      {fun, prefix} =
        if valid_var_name?(assign_to) do
          {"Cure.Livebook.eval!", "#{assign_to} = "}
        else
          {"Cure.Livebook.eval", ""}
        end

      code_literal = inspect_heredoc(source)

      if opts == [] do
        "#{prefix}#{fun}(#{code_literal})"
      else
        "#{prefix}#{fun}(#{code_literal}, #{inspect(opts)})"
      end
    end

    defp build_tags("silent", _), do: ["silent"]
    defp build_tags("skip", _), do: ["skip"]

    defp build_tags("expect_error", code) do
      trimmed = String.trim(code)
      if Regex.match?(~r/^E\d{3}$/, trimmed), do: [trimmed], else: []
    end

    defp build_tags(_, _), do: []

    defp valid_var_name?(name) do
      Regex.match?(~r/^[a-z_][a-zA-Z0-9_]*$/, name)
    end

    defp inspect_heredoc(source) do
      if String.contains?(source, "\n") and not String.contains?(source, ~s(""")) do
        escaped = String.replace(source, "\\", "\\\\")
        ~s("""\n#{escaped}\n""")
      else
        inspect(source)
      end
    end

    asset "main.js" do
      """
      export function init(ctx, payload) {
        ctx.importCSS("main.css");

        ctx.root.innerHTML = `
          <div class="cure-bar">
            <span class="cure-badge">Cure</span>
            <label class="cure-field">
              <span>Mode</span>
              <select name="mode">
                <option value="normal">normal</option>
                <option value="silent">silent</option>
                <option value="skip">skip</option>
                <option value="expect_error">expect error</option>
              </select>
            </label>
            <label class="cure-field cure-error-code" style="display: none;">
              <span>Code</span>
              <input name="expect_error" type="text" placeholder="E091" size="6" />
            </label>
            <label class="cure-field">
              <span>Assign to</span>
              <input name="assign_to" type="text" placeholder="var_name" size="10" />
            </label>
            <label class="cure-field">
              <span>Session</span>
              <input name="session" type="text" placeholder="default" size="10" />
            </label>
          </div>
        `;

        const modeEl = ctx.root.querySelector('[name="mode"]');
        const errorWrap = ctx.root.querySelector('.cure-error-code');
        const errorEl = ctx.root.querySelector('[name="expect_error"]');
        const assignEl = ctx.root.querySelector('[name="assign_to"]');
        const sessionEl = ctx.root.querySelector('[name="session"]');

        function syncVisibility() {
          errorWrap.style.display = modeEl.value === "expect_error" ? "inline-flex" : "none";
        }

        modeEl.value = payload.mode || "normal";
        errorEl.value = payload.expect_error || "";
        assignEl.value = payload.assign_to || "";
        sessionEl.value = payload.session || "default";
        syncVisibility();

        for (const el of [modeEl, errorEl, assignEl, sessionEl]) {
          el.addEventListener("change", (event) => {
            if (el === modeEl) syncVisibility();
            ctx.pushEvent("update_field", { field: el.name, value: event.target.value });
          });
        }

        ctx.handleEvent("update_field", ({ field, value }) => {
          const el = ctx.root.querySelector(`[name="${field}"]`);
          if (el) {
            el.value = value;
            if (field === "mode") syncVisibility();
          }
        });

        ctx.handleSync(() => {
          if (document.activeElement && ctx.root.contains(document.activeElement)) {
            document.activeElement.dispatchEvent(new Event("change"));
          }
        });
      }
      """
    end

    asset "main.css" do
      """
      .cure-bar {
        display: flex;
        flex-wrap: wrap;
        align-items: center;
        gap: 12px;
        padding: 8px 12px;
        background: #f0f5f9;
        border: 1px solid #e1e8f0;
        border-radius: 8px 8px 0 0;
        font-family: Inter, system-ui, sans-serif;
        font-size: 12px;
        color: #304254;
      }
      .cure-badge {
        font-weight: 700;
        padding: 2px 8px;
        border-radius: 4px;
        background: #1e293b;
        color: #f8fafc;
        letter-spacing: 0.02em;
      }
      .cure-field {
        display: inline-flex;
        align-items: center;
        gap: 6px;
      }
      .cure-field span {
        font-weight: 500;
        color: #61758a;
      }
      .cure-field input,
      .cure-field select {
        padding: 3px 6px;
        border: 1px solid #cad5e0;
        border-radius: 4px;
        background: #ffffff;
        color: #1e293b;
        font-size: 12px;
      }
      """
    end
  end
end
