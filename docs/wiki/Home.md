# A counterexample to the Ramsey expansion conjecture

Lean companion to the paper by **Manuel Bodirsky, Jan Hubička and Matěj Konečný**.

Two binary trees share a chain of levels. Red leaves split at their first differing bit, blue leaves at their last. In this language with one unary and one quaternary relation, a single red–blue pair has **infinite embedding Ramsey degree**. The class is hereditary, finitely bounded and has strong amalgamation.

[Read the main theorem](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean) · [Browse the source](https://github.com/shulda/ramsey_counterexample_lean) · [Check the latest build](https://github.com/shulda/ramsey_counterexample_lean/actions/workflows/lean.yml)

## Where to start

| Goal | Page |
| --- | --- |
| Follow the article in order, including unnumbered claims | [Main article](Main-article.md) |
| Compare the quantifiers and definitions with the paper | [Mathematical definitions](Mathematical-definitions.md) |
| See where the proof uses the opposite orders | [Proof architecture](Proof-architecture.md) |
| Find the proofs omitted from the conclusion | [The limit and its automorphisms](Conclusion.md) |
| See which general results remain external | [Verification and scope](Verification.md) |
| Run examples or import the library | [Using the library](Using-the-library.md) |
| Navigate by module | [Lean file index](Lean-file-index.md) |
| Update a source link or the Wiki | [Publishing](Publishing.md) |

The formalization was written with OpenAI’s ChatGPT. The [machine-readable index](https://github.com/shulda/ramsey_counterexample_lean/blob/main/docs/theorem-map.json) associates paper labels with declaration names and source ranges.
