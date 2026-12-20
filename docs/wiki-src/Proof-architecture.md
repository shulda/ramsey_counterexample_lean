# Proof architecture

The proof of {{lean:mainTheorem}} has two independent inputs after the representation by full trees. Strong amalgamation allows arbitrary finite structures to be joined. The colouring argument only uses embeddings into full trees.

## From local constraints to templates

1. A failure of transitivity uses at most three pairs. The remaining conditions use at most four vertices. {{lean:good_iff_sixLocal}} reduces membership to induced substructures on at most six vertices. {{lean:finiteBounds}} then forbids the finite set of all bad labelled examples on the carriers of sizes zero through six.
2. Given the desired positions of all split levels, insert a red leaf by finding the old red leaf whose split with it is latest. Flip the chosen bit of this old word. The triangle rule forces all other splits. Read the order backwards for blue. This is {{lean:realizes_insert}}.
3. Iteration gives {{lean:extendWithLevels}} for an arbitrary embedding of the common part into the larger structure, with any linearly ordered target of positions. Taking the common part empty yields {{lean:embedFull}}.

## Amalgamation

The paper merges two finite level chains and adds two endpoint bits. The Lean proof uses the rationals to provide room for the levels. {{lean:extendIntoRatAvoid}} lets the new levels avoid a finite set. {{lean:rationalStrongAmalgamation}} places the two structures over their common part and uses fresh extreme positions to separate the remaining leaves. Placing the extra bit beyond every possible first red difference and before every possible last blue difference leaves all old comparisons intact. Restricting to the finite union of the images gives {{lean:strongAmalgamation}}.

## Why the colouring works

Fix $m ≥ 2$ and let $n = 2m-3$. The colouring {{lean:colour}} is the number of common ones modulo $m$. Its pullback along an embedding of the height-$n$ template is a matrix of values $c(x,y)$.

For a red word $x$, let $C_i(x)$ consist of values obtained from blue words that agree with $x$ after the first $i$ bits. The two endpoints are a singleton and the entire row. Assume every final row misses some colour.

* Pair each $x$ with the word obtained by flipping the next bit. The two red images agree before their split, while the two blue images agree after that same split. In the alternating sum on a rectangle, all coordinates except the shared split therefore cancel. {{lean:pullback_rectangle}} proves the remaining value is $1$ or $-1$, independent of the two allowed blue words.
* If neither row gains a colour, a nonempty proper subset of the cyclic group is closed under translation by that generator. This is impossible for every modulus, prime or composite. See {{lean:gainPair}}.
* The average size of the palettes starts at one and increases by at least one half at every step. After $2m-3$ steps it exceeds $m-1$. {{lean:fullRow}} does the counting without division. {{lean:allColoursOneRow}} applies it to the actual colouring.

Now fix **any** finite ambient structure $C$. Embed it into a template once and use that embedding to pull the colouring back to $C$. {{lean:pairObstruction}} gives a single colouring working for every copy of the witness in $C$. Choosing more colours than a proposed degree bound yields {{lean:pairInfiniteDegree}}.

## Why expansions cannot help

On a fixed expansion of $B$, apply the expanded Ramsey property successively to the finitely many expansions of the pair. Two embeddings inducing the same expansion then have the same colour. The bound is the number of labelled expansions of the pair, contradicting its infinite degree. This argument is formalized abstractly in {{lean:Expansion.degreeLE_of_precompactRamsey}} and applied in {{lean:noPrecompactExpansion}}.

[Results about the limit](wiki:Conclusion) · [All statements in paper order](wiki:Main-article)
