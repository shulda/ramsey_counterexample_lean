# A counterexample to the Ramsey expansion conjecture

[![Lean CI](https://github.com/shulda/ramsey_counterexample_lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/shulda/ramsey_counterexample_lean/actions/workflows/lean.yml)

Lean 4 companion to the paper by **Manuel Bodirsky, Jan Hubička and Matěj Konečný**.

Two binary trees share a chain of levels and read it in opposite directions.
The resulting class in one unary and one quaternary relation is finitely
bounded and has strong amalgamation. A fixed two-element structure has
infinite embedding Ramsey degree. Hence the class has no precompact Ramsey expansion.

**[Article and Lean statements](docs/wiki/Main-article.md)** · [Wiki](https://github.com/shulda/ramsey_counterexample_lean/wiki) · [Documentation in this checkout](docs/wiki/Home.md) · [Proof snapshot](https://github.com/shulda/ramsey_counterexample_lean/tree/cdb008f534485e2a537b6e057f8bb3818d2656ca)

## Read the formalization

| Start with | What to look for |
| --- | --- |
| [Main theorem](TwoTrees/Main.lean) | The assertions of `TwoTrees.mainTheorem`, including the size of the witness |
| [Definitions](docs/wiki/Mathematical-definitions.md) | The exact signature, embeddings, levels, degree quantifiers and expansions |
| [Proof architecture](docs/wiki/Proof-architecture.md) | Extension, strong amalgamation, the colouring and the expansion obstruction |
| [The conclusion](docs/wiki/Conclusion.md) | The rational limit, five parameters, directed balls, transitivity, arity and convex Ramsey |
| [Verification and scope](docs/wiki/Verification.md) | Checked statements and the external general implications in the paper |
| [File index](docs/wiki/Lean-file-index.md) | Navigation by module, with a [JSON index](docs/theorem-map.json) for scripts |

## Verify locally

With Git, Python 3.10+ and [elan](https://github.com/leanprover/elan) installed, run these commands from the checkout.

```sh
lake exe cache get $(python3 tools/check_sources.py --mathlib-roots)
./verify.sh
```

[Lean CI](.github/workflows/lean.yml) builds all modules, elaborates the examples and statement index,
and checks the transitive axioms of every safe library declaration. The allowlist
is `propext`, `Classical.choice` and `Quot.sound`. The paper’s general external
criteria are not introduced as axioms.

To try the library, use `import TwoTrees`, or `import TwoTrees.Main` for the
finite counterexample alone. See [examples](docs/Examples.lean) and
[dependency instructions](docs/wiki/Using-the-library.md).

The formalization and accompanying documentation were prepared with OpenAI’s ChatGPT.
