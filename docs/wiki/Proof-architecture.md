# Proof architecture

The proof of [`mainTheorem`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean#L33-L39) has two independent inputs after the representation by full trees. Strong amalgamation allows arbitrary finite structures to be joined. The colouring argument only uses embeddings into full trees.

## From local constraints to templates

1. A failure of transitivity uses at most three pairs. The remaining conditions use at most four vertices. [`good_iff_sixLocal`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L51-L95) reduces membership to induced substructures on at most six vertices. [`finiteBounds`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L115-L133) then forbids the finite set of all bad labelled examples on the carriers of sizes zero through six.
2. Given the desired positions of all split levels, insert a red leaf by finding the old red leaf whose split with it is latest. Flip the chosen bit of this old word. The triangle rule forces all other splits. Read the order backwards for blue. This is [`realizes_insert`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L73-L139).
3. Iteration gives [`extendWithLevels`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L187-L223) for an arbitrary embedding of the common part into the larger structure, with any linearly ordered target of positions. Taking the common part empty yields [`embedFull`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L239-L245).

## Amalgamation

The paper merges two finite level chains and adds two endpoint bits. The Lean proof uses the rationals to provide room for the levels. [`extendIntoRatAvoid`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/OrderExtension.lean#L102-L105) lets the new levels avoid a finite set. [`rationalStrongAmalgamation`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Amalgam.lean#L109-L157) places the two structures over their common part and uses fresh extreme positions to separate the remaining leaves. Placing the extra bit beyond every possible first red difference and before every possible last blue difference leaves all old comparisons intact. Restricting to the finite union of the images gives [`strongAmalgamation`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Amalgam.lean#L160-L189).

## Why the colouring works

Fix $m ≥ 2$ and let $n = 2m-3$. The colouring [`colour`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L49-L50) is the number of common ones modulo $m$. Its pullback along an embedding of the height-$n$ template is a matrix of values $c(x,y)$.

For a red word $x$, let $C_i(x)$ consist of values obtained from blue words that agree with $x$ after the first $i$ bits. The two endpoints are a singleton and the entire row. Assume every final row misses some colour.

* Pair each $x$ with the word obtained by flipping the next bit. The two red images agree before their split, while the two blue images agree after that same split. In the alternating sum on a rectangle, all coordinates except the shared split therefore cancel. [`pullback_rectangle`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L64-L104) proves the remaining value is $1$ or $-1$, independent of the two allowed blue words.
* If neither row gains a colour, a nonempty proper subset of the cyclic group is closed under translation by that generator. This is impossible for every modulus, prime or composite. See [`gainPair`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L116-L144).
* The average size of the palettes starts at one and increases by at least one half at every step. After $2m-3$ steps it exceeds $m-1$. [`fullRow`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L173-L218) does the counting without division. [`allColoursOneRow`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L106-L109) applies it to the actual colouring.

Now fix **any** finite ambient structure $C$. Embed it into a template once and use that embedding to pull the colouring back to $C$. [`pairObstruction`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L128-L149) gives a single colouring working for every copy of the witness in $C$. Choosing more colours than a proposed degree bound yields [`pairInfiniteDegree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L151-L158).

## Why expansions cannot help

On a fixed expansion of $B$, apply the expanded Ramsey property successively to the finitely many expansions of the pair. Two embeddings inducing the same expansion then have the same colour. The bound is the number of labelled expansions of the pair, contradicting its infinite degree. This argument is formalized abstractly in [`Expansion.degreeLE_of_precompactRamsey`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L60-L81) and applied in [`noPrecompactExpansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L146-L149).

[Results about the limit](Conclusion.md) · [All statements in paper order](Main-article.md)
