# Mathematical definitions

## Which structures are quantified over?

{{lean:Rel}} contains a predicate `red` and a four-place relation `cmp`. A blue vertex is a vertex outside the predicate. {{lean:Sym}} gives the same signature in Mathlib’s language of first-order structures, with no functions or constants. The translations {{lean:toFO}} and {{lean:ofFO}} let the finite construction and the model theory share the same semantics.

An {{lean:Emb}} is injective and has an equivalence for each relation, on **all** tuples. Thus a repeated argument or an invalid pair cannot become a positive comparison in the image. {{lean:FiniteObject}} packages a finite carrier, a relation and the proof of {{lean:Good}}. The empty structure and one-sided structures are allowed.

## Ordered representatives of unordered pairs

{{lean:Valid}} requires two distinct vertices of the same colour. A pair is stored with an order. The two independent swap laws in `Good` make each comparison independent of those choices. The validity law rules out every other positive input.

There is one total preorder on the union of the two pair domains. Ties are allowed between a red split and a blue split. For a red triangle {{lean:TwoMin}} says that two splits are tied strictly below the third. For a blue triangle {{lean:TwoMax}} reverses this inequality. Three equal splits fail both tests.

A {{lean:Level}} is a principal initial segment of the preorder. Equality of these segments identifies tied pairs, and inclusion orders their levels. The equivalence {{lean:level_le_iff}} and the evaluation rule {{lean:levelMap_apply}} connect this representation to the paper’s quotient and map on levels.

## Full trees and their limit

A {{lean:Word}} is the finite set of positions carrying a one. On `Fin n` these are all binary words of length $n$. Lean’s position zero corresponds to position one in the paper. On the rationals this gives exactly the finitely supported words. {{lean:SplitAt}} tests the first difference in the side’s reading order. {{lean:tree}} always compares the two resulting coordinates in the common order, even when both leaves in the first pair are blue.

For example, red `000` and `010` split at Lean position 1, blue `000` and `100` at position 0. Only the comparison with the blue pair first holds. In {{lean:T}} at height zero each tree has its single empty word and there are no splits.

## What is coloured?

{{lean:EmbeddingSystem.Arrow}} quantifies over colourings of embeddings of $A$ into $C$. A single embedding $f$ of $B$ into $C$ must make the colours of all composites $f ∘ e$ lie in a set of size at most $t$. The equivalent image-cardinality formulation is {{lean:EmbeddingSystem.arrow_iff_card_image}}.

{{lean:EmbeddingSystem.DegreeLE}} fixes $A,t$, universally quantifies over $B$ and positive $r$, and only then chooses $C$. Excluding every natural bound also excludes zero. The witness $A$ in {{lean:pairInfiniteDegree}} is fixed once and for all.

## Expansions

{{lean:RelationalExpansion}} specifies a nonempty collection of allowed interpretations on each labelled carrier and closure under restriction along **every** embedding. The additional relation symbols are indexed by arity. {{lean:RelationalExpansion.pull_eq_iff}} spells out preservation and reflection of each new relation. Equality of pullbacks also handles tuples with repetitions and nullary symbols.

{{lean:RelationalExpansion.Precompact}} counts interpretations on the given carrier. The proof of {{lean:Expansion.degreeLE_of_precompactRamsey}} only needs finiteness of the fibre over the chosen $A$. It does not assume amalgamation of the expansion or the expansion property.
