# A counterexample to the Ramsey expansion conjecture

[![Lean CI](https://github.com/shulda/ramsey_counterexample_lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/shulda/ramsey_counterexample_lean/actions/workflows/lean.yml)

Lean 4 formalization of the paper by Manuel Bodirsky, Jan Hubička and Matěj Konečný.
The formalization was written with OpenAI’s ChatGPT.

The class has one unary predicate, one quaternary relation, finite bounds and
strong amalgamation. A fixed red–blue pair has infinite embedding Ramsey degree.

Start with [the main theorem](TwoTrees/Main.lean) and
[the obstruction to precompact expansions](TwoTrees/Expansion.lean).
Run the following commands with the toolchain selected by Lean’s elan.

```sh
lake exe cache get $(python3 tools/check_sources.py --mathlib-roots)
./verify.sh
```
