defmodule CureSite.MixProject do
  use Mix.Project

  def project do
    [
      app: :cure_site,
      version: "0.1.0",
      elixir: "~> 1.15",
      elixirc_paths: elixirc_paths(Mix.env()),
      start_permanent: Mix.env() == :prod,
      aliases: aliases(),
      deps: deps(),
      compilers: [:phoenix_live_view] ++ Mix.compilers(),
      listeners: [Phoenix.CodeReloader]
    ]
  end

  # Configuration for the OTP application.
  #
  # Type `mix help compile.app` for more information.
  def application do
    [
      mod: {CureSite.Application, []},
      extra_applications: [:logger, :runtime_tools]
    ]
  end

  def cli do
    [
      preferred_envs: [precommit: :test]
    ]
  end

  # Specifies which paths to compile per environment.
  defp elixirc_paths(:test), do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  # Specifies your project dependencies.
  #
  # Type `mix help deps` for examples and options.
  defp deps do
    [
      {:phoenix, "~> 1.8.5"},
      {:phoenix_html, "~> 4.1"},
      {:phoenix_live_reload, "~> 1.2", only: :dev},
      {:phoenix_live_view, "~> 1.1.0"},
      {:lazy_html, ">= 0.1.0", only: :test},
      {:esbuild, "~> 0.10", runtime: Mix.env() == :dev},
      {:tailwind, "~> 0.3", runtime: Mix.env() == :dev},
      {:heroicons,
       github: "tailwindlabs/heroicons",
       tag: "v2.2.0",
       sparse: "optimized",
       app: false,
       compile: false,
       depth: 1},
      {:nimble_publisher, "~> 1.0", runtime: false},
      {:mdex, "~> 0.12"},
      {:makeup, "~> 1.0"},
      {:makeup_cure, ">= 0.0.0"},
      {:makeup_elixir, ">= 0.0.0", runtime: false},
      {:makeup_erlang, ">= 0.0.0", runtime: false},
      {:telemetry_metrics, "~> 1.0"},
      {:telemetry_poller, "~> 1.0"},
      {:jason, "~> 1.2"},
      {:dns_cluster, "~> 0.2.0"},
      {:bandit, "~> 1.5"},
      {:yeesh, "~> 0.8"},
      {:cure, path: ".."},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false}
    ]
  end

  # Aliases are shortcuts or tasks specific to the current project.
  # For example, to install project dependencies and perform other setup tasks, run:
  #
  #     $ mix setup
  #
  # See the documentation for `Mix` for more info on aliases.
  defp aliases do
    [
      setup: ["deps.get", "assets.setup", "assets.build"],
      # ExDoc is a development dependency of the parent project. Generate its
      # complete bundle before digesting assets or packaging a production release.
      "docs.build": ["cmd --cd .. env MIX_ENV=dev mix docs.site"],
      "assets.setup": [
        "tailwind.install --if-missing",
        "esbuild.install --if-missing",
        "cmd --cd assets npm install",
        "katex.fonts"
      ],
      # `katex.fonts` stages KaTeX's web fonts under
      # priv/static/assets/css/fonts, where the relative `url(fonts/...)`
      # references inlined into the Tailwind bundle resolve. It has to run
      # before `phx.digest` so the fonts are digested too.
      "assets.build": [
        "docs.build",
        "compile",
        "tailwind cure_site",
        "esbuild cure_site",
        "katex.fonts"
      ],
      # Rebuilds the playground's highlighting grammar after a change to
      # ../tree-sitter-cure. Needs the tree-sitter CLI.
      "assets.grammar": [
        "cmd tree-sitter build --wasm -o assets/vendor/tree-sitter-cure.wasm ../tree-sitter-cure"
      ],
      "assets.deploy": [
        "docs.build",
        "cmd --cd assets npm ci",
        "tailwind cure_site --minify",
        "esbuild cure_site --minify",
        "katex.fonts",
        "phx.digest"
      ],
      precommit: [
        "docs.build",
        "compile --warnings-as-errors",
        "deps.unlock --unused",
        "format",
        "test"
      ]
    ]
  end
end
