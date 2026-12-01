defmodule Cure.Doc.ExDoc.Theme do
  @moduledoc """
  ExDoc HTML theming and Cure keyword highlighting for Cure documentation.

  Provides:

    * `head_html/1` -- overrides ExDoc's `--main*` CSS custom properties with
      a warm Cure orange palette (mirroring how Erlang uses red in ExDoc) and
      styles highlighted Cure keywords in signatures and spec blocks.
    * `body_html/1` -- highlights Cure declaration keywords (`type`, `proof`,
      `fn`, `interface`, `indices`, etc.) inside ExDoc's `.signature` and
      `.summary-signature` elements.
  """

  @doc """
  HTML injected right before `</head>` by ExDoc's `:before_closing_head_tag`.
  """
  @spec head_html(atom()) :: String.t()
  def head_html(:html) do
    """
    <style>
      :root {
        --main: hsl(24, 88%, 50%);
        --mainDark: hsl(21, 86%, 41%);
        --mainDarkest: hsl(18, 84%, 32%);
        --mainLight: hsl(27, 90%, 60%);
        --mainLightest: hsl(30, 92%, 72%);
        --searchBarFocusColor: #e86a17;
        --searchBarBorderColor: rgba(232, 106, 23, 0.28);
      }

      body.dark {
        --link-color: hsl(28, 92%, 68%);
        --link-visited-color: hsl(24, 82%, 58%);
      }

      .cure-kw {
        color: #c2410c;
        font-weight: 700;
      }

      body.dark .cure-kw {
        color: #fb923c;
        font-weight: 700;
      }

      .specs pre code.makeup {
        background: transparent;
        border: 0;
        padding: 0;
      }

      .makeup .kd,
      .makeup .k {
        color: #c2410c;
        font-weight: 600;
      }

      body.dark .makeup .kd,
      body.dark .makeup .k {
        color: #fb923c;
        font-weight: 600;
      }
    </style>
    """
  end

  def head_html(_format), do: ""

  @doc """
  HTML injected right before `</body>` by ExDoc's `:before_closing_body_tag`.
  """
  @spec body_html(atom()) :: String.t()
  def body_html(:html) do
    """
    <script>
      (function () {
        var kwPattern = /\\b(type|proof|fn|interface|indices|struct|enum|actor|sup|app|mod|extern|local)\\b/g;

        function highlightElement(el) {
          if (!el || el.dataset.cureHighlighted) return;
          el.dataset.cureHighlighted = "1";
          var text = el.textContent;
          if (!kwPattern.test(text)) return;
          kwPattern.lastIndex = 0;

          var frag = document.createDocumentFragment();
          var last = 0;
          var m;
          while ((m = kwPattern.exec(text)) !== null) {
            if (m.index > last) {
              frag.appendChild(document.createTextNode(text.slice(last, m.index)));
            }
            var span = document.createElement("span");
            span.className = "cure-kw";
            span.textContent = m[0];
            frag.appendChild(span);
            last = m.index + m[0].length;
          }
          if (last < text.length) {
            frag.appendChild(document.createTextNode(text.slice(last)));
          }
          el.textContent = "";
          el.appendChild(frag);
        }

        function run() {
          document.querySelectorAll("h1.signature, .summary-signature a").forEach(highlightElement);
        }

        if (document.readyState === "loading") {
          document.addEventListener("DOMContentLoaded", run);
        } else {
          run();
        }
      })();
    </script>
    """
  end

  def body_html(_format), do: ""
end
