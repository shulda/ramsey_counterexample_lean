# Mathematical definitions

## Which structures are quantified over?

[`Rel`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L8-L10) contains a predicate `red` and a four-place relation `cmp`. A blue vertex is a vertex outside the predicate. [`Sym`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L7-L9) gives the same signature in Mathlib’s language of first-order structures, with no functions or constants. The translations [`toFO`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L51-L61) and [`ofFO`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L63-L73) let the finite construction and the model theory share the same semantics.

An [`Emb`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L12-L14) is injective and has an equivalence for each relation, on **all** tuples. Thus a repeated argument or an invalid pair cannot become a positive comparison in the image. [`FiniteObject`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L67-L71) packages a finite carrier, a relation and the proof of [`Good`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L54-L64). The empty structure and one-sided structures are allowed.

## Ordered representatives of unordered pairs

[`Valid`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L44-L44) requires two distinct vertices of the same colour. A pair is stored with an order. The two independent swap laws in `Good` make each comparison independent of those choices. The validity law rules out every other positive input.

There is one total preorder on the union of the two pair domains. Ties are allowed between a red split and a blue split. For a red triangle [`TwoMin`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L49-L50) says that two splits are tied strictly below the third. For a blue triangle [`TwoMax`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L51-L52) reverses this inequality. Three equal splits fail both tests.

A [`Level`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L9-L11) is a principal initial segment of the preorder. Equality of these segments identifies tied pairs, and inclusion orders their levels. The equivalence [`level_le_iff`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L53-L54) and the evaluation rule [`levelMap_apply`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L69-L80) connect this representation to the paper’s quotient and map on levels.

## Full trees and their limit

A [`Word`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L8-L8) is the finite set of positions carrying a one. On `Fin n` these are all binary words of length $n$. Lean’s position zero corresponds to position one in the paper. On the rationals this gives exactly the finitely supported words. [`SplitAt`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L14-L15) tests the first difference in the side’s reading order. [`tree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L90-L93) always compares the two resulting coordinates in the common order, even when both leaves in the first pair are blue.

For example, red `000` and `010` split at Lean position 1, blue `000` and `100` at position 0. Only the comparison with the blue pair first holds. In [`T`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L95-L95) at height zero each tree has its single empty word and there are no splits.

## What is coloured?

[`EmbeddingSystem.Arrow`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L24-L26) quantifies over colourings of embeddings of $A$ into $C$. A single embedding $f$ of $B$ into $C$ must make the colours of all composites $f ∘ e$ lie in a set of size at most $t$. The equivalent image-cardinality formulation is [`EmbeddingSystem.arrow_iff_card_image`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L28-L46).

[`EmbeddingSystem.DegreeLE`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L48-L49) fixes $A,t$, universally quantifies over $B$ and positive $r$, and only then chooses $C$. Excluding every natural bound also excludes zero. The witness $A$ in [`pairInfiniteDegree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L151-L158) is fixed once and for all.

## Expansions

[`RelationalExpansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L104-L108) specifies a nonempty collection of allowed interpretations on each labelled carrier and closure under restriction along **every** embedding. The additional relation symbols are indexed by arity. [`RelationalExpansion.pull_eq_iff`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L125-L136) spells out preservation and reflection of each new relation. Equality of pullbacks also handles tuples with repetitions and nullary symbols.

[`RelationalExpansion.Precompact`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L138-L138) counts interpretations on the given carrier. The proof of [`Expansion.degreeLE_of_precompactRamsey`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L60-L81) only needs finiteness of the fibre over the chosen $A$. It does not assume amalgamation of the expansion or the expansion property.
