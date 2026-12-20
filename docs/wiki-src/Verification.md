# Verification and scope

[Lean CI]({{repo}}/actions/workflows/lean.yml) · [Verification script]({{repo}}/blob/main/verify.sh) · [Paper index](wiki:Main-article)

## Reading the statements independently

* The carrier of the fixed witness in {{lean:mainTheorem}} has cardinality two. Its membership is part of {{lean:treeObject}}. The obstruction family {{lean:forbidden}} is a finite set of actual labelled structures of size at most six.
* {{lean:FiniteStrongAP}} quantifies over both embeddings of the common part. Equality of the two composites gives one inclusion of the intersection. The final universal condition gives the reverse inclusion.
* In {{lean:pairObstruction}} the colouring may depend on the ambient structure. It must work simultaneously for all copies in it. The stronger single-row statement in {{lean:allColoursOneRow}} quantifies over the embedding before choosing the red leaf, and over the colour afterwards.
* {{lean:noPrecompactExpansion}} handles arbitrary families of extra relation symbols indexed by arity. {{lean:noFiniteLanguageExpansion}} requires only that the total set of extra symbols is finite.
* {{lean:noTernaryTopIso}} rules out a continuous multiplicative equivalence with continuous inverse. The topology is induced by evaluation on the discrete carrier. The proof does not assume the proposed isomorphism comes from a bijection of underlying sets.

## Where the formalization stops

| Paper claim | What the Lean development establishes | Remaining input |
| --- | --- | --- |
| Theorem 1 and the failure of precompact Ramsey expansion | The full assertions, including the general degree bound | None beyond Lean and Mathlib |
| Explicit limit and real algebraic closure | The age, ultrahomogeneity, and algebraic closure for arbitrary parameter sets | None |
| Distality and NIP | Determination of one-types over finite sets by at most five parameters in models of either complete theory | Simon’s criterion and the implication to NIP |
| VC-minimality and dp-minimality | The directed formula family and the Boolean generation condition for the named structure | The general implication from VC-minimality to dp-minimality |
| Observation 6 | The full convex Ramsey assertion with $C$ chosen before the colouring | Moore’s implication to amenability |
| Questions about extremely amenable groups and ω-categorical expansions | The finite degree obstruction and the convex Ramsey assertion | The general correspondences cited in the paper |

The open questions, the background discussion of unary languages and results attributed to other papers are outside the claim of verification. No external criterion in this table is postulated as a Lean axiom.

## What a successful build checks

1. [Source coverage]({{repo}}/blob/main/tools/check_sources.py) requires all library modules to be reachable from the umbrella import and scans the project for proof shortcuts.
2. Lake builds the project with the pinned [toolchain]({{repo}}/blob/main/lean-toolchain) and [manifest]({{repo}}/blob/main/lake-manifest.json). CI caches the toolchain and dependencies. Project proofs are compiled from the checkout.
3. [Tests]({{repo}}/blob/main/Tests.lean) cover height zero, both signs of the rectangle identity, a composite modulus, empty level types, degenerate averaging cases and a four-block witness. [Examples]({{repo}}/blob/main/docs/Examples.lean) and [the name index]({{repo}}/blob/main/docs/CheckTheoremMap.lean) are also elaborated.
4. [Audit.lean]({{repo}}/blob/main/Audit.lean) displays the signatures and axiom reports for selected results. [CheckAll.lean]({{repo}}/blob/main/CheckAll.lean) traverses the safe declarations in every imported project module. It rejects any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`.
5. The generated index and documentation must agree with the source files. This detects a stale line range. Comparing the mathematical meaning of a declaration with the paper remains a separate review.
