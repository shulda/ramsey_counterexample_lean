# A counterexample to the Ramsey expansion conjecture

Lean companion to the paper by **Manuel Bodirsky, Jan Hubička and Matěj Konečný**.

Two binary trees share a chain of levels. Red leaves split at their first differing bit, blue leaves at their last. In this language with one unary and one quaternary relation, a single red–blue pair has **infinite embedding Ramsey degree**. The class is hereditary, finitely bounded and has strong amalgamation.

[Read the main theorem]({{repo}}/blob/main/TwoTrees/Main.lean) · [Browse the source]({{repo}}) · [Check the latest build]({{repo}}/actions/workflows/lean.yml)

## Where to start

| Goal | Page |
| --- | --- |
| Follow the article in order, including unnumbered claims | [Main article](wiki:Main-article) |
| Compare the quantifiers and definitions with the paper | [Mathematical definitions](wiki:Mathematical-definitions) |
| See where the proof uses the opposite orders | [Proof architecture](wiki:Proof-architecture) |
| Find the proofs omitted from the conclusion | [The limit and its automorphisms](wiki:Conclusion) |
| See which general results remain external | [Verification and scope](wiki:Verification) |
| Run examples or import the library | [Using the library](wiki:Using-the-library) |
| Navigate by module | [Lean file index](wiki:Lean-file-index) |
| Update a source link or the Wiki | [Publishing](wiki:Publishing) |

The formalization was written with OpenAI’s ChatGPT. The [machine-readable index]({{repo}}/blob/main/docs/theorem-map.json) associates paper labels with declaration names and source ranges.
