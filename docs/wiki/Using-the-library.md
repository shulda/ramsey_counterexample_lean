# Using the library

## Build a checkout

Install Git, Python 3.10 or later, and [elan](https://github.com/leanprover/elan). The checkout selects Lean 4.37.0-rc1. The Mathlib revision and transitive dependencies are pinned in the manifest.

```sh
git clone https://github.com/shulda/ramsey_counterexample_lean.git
cd ramsey_counterexample_lean
lake exe cache get $(python3 tools/check_sources.py --mathlib-roots)
./verify.sh
```

For a quick rebuild use `lake build`. To inspect signatures and axioms alone after a build, run `lake env lean Audit.lean` and `lake env lean CheckAll.lean`. See [Verification](Verification.md) for the scope of each check.

## Import the finite counterexample

```lean
import TwoTrees.Main
open TwoTrees

#check mainTheorem
#check noPrecompactExpansion
example (t : ℕ) : ¬ DegreeLE (treeObject 0) t := pairInfiniteDegree t
```

The umbrella import `import TwoTrees` also includes the model theory, convex Ramsey theorem and topological arity obstruction. For a test case with a composite modulus, see [Examples.lean](https://github.com/shulda/ramsey_counterexample_lean/blob/main/docs/Examples.lean).

## Depend on the paper version

Use a compatible toolchain and the following dependency in a Lake TOML file. The revision is the [verified proof snapshot](https://github.com/shulda/ramsey_counterexample_lean/commit/cdb008f534485e2a537b6e057f8bb3818d2656ca).

```toml
[[require]]
name = "two_trees"
git = "https://github.com/shulda/ramsey_counterexample_lean.git"
rev = "cdb008f534485e2a537b6e057f8bb3818d2656ca"
```
