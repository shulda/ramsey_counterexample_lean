# The limit and its automorphisms

## The explicit limit

The structure {{lean:Limit}} consists of two copies of the finite subsets of the rationals. A subset records the support of a binary word. The proof of {{lean:age_eq}} uses Mathlib’s age and the concrete signature {{lean:Lang}}. Level extension in the rationals gives {{lean:rationalExtension}}, then {{lean:limitHomogeneous}} and {{lean:isFraisseLimit}}.

## Algebraic closure and one-types

{{lean:infiniteOrbitOutside}} gives infinitely many images of each point outside a finite parameter set, under the pointwise stabilizer of that set. A finite solution set of a formula over those parameters is invariant under that stabilizer. {{lean:trivialAlgebraicClosure}} applies this to arbitrary parameter sets, for elements of the home sort.

Why five parameters? For a new leaf choose its nearest old leaf on the same side. The cut of their split among the old levels determines the orbit by {{lean:orbit_iff_cut}}. At most two old levels specify the cut, including the possibility of equality. Each of those levels has two endpoints. This accounts for $1+2+2$ points. An old leaf can name itself. With no old leaf on its side the named structure needs no parameters.

{{lean:realizeTupleType}} transfers the complete type of a finite tuple to the homogeneous reference structure by its finite atomic diagram. {{lean:transferOrbitBound}} then transports the bound to {{lean:fiveParameterTypes_models}}. Its conclusion uses agreement on **all** first-order formulas over the chosen parameters. The transitive variant has the corresponding {{lean:swapFiveParameterTypes_models}}.

## Directed generators

The family consists of open and closed balls, singletons and both sides. A pair of parameters names a radius. An invalid pair gives the empty set. {{lean:realize_ballFormula}} connects the formula to the concrete ball. {{lean:directedBalls_twoTuples}} compares two instances even when their parameter tuples differ. {{lean:unaryBoolean_models}} expresses every unary formula with a finite tuple of parameters as a Boolean combination of instances. These are the two ingredients in the definition of VC-minimality.

## The transitive variant

{{lean:SwapRel.reduct}} records the same-tree equivalence and two comparisons, weak and strict. Together they distinguish the three possible outcomes on valid pairs. Their direction depends on the first pair. The map {{lean:swapReflectionAut}} interchanges the sides and negates rational positions. {{lean:swapTransitive}} proves transitivity on vertices.

The variant has finite bounds, a homogeneous limit and trivial algebraic closure. In any Ramsey expansion opposite classes have different expanded singleton types, by the two-colouring argument {{lean:swapTypesSeparate}}. With labels realized jointly on each finite substructure, {{lean:swapRecoverLimit}} identifies one global set of labels that recovers the original structure. The separate proof of {{lean:swapNoExpansion}} uses a direct degree obstruction.

## Why arity four is essential

Changing two split levels can leave every triple unchanged. For the claim about *topological group isomorphisms*, the proof needs more. A target action could be on an entirely different set.

{{lean:finiteFixBasis}} identifies identity neighbourhoods with sets containing a finite pointwise stabilizer. Continuity in both directions gives {{lean:TopAutIso.stabilizerSandwich}}. For any required finite support, {{lean:fourBlocks}} builds two configurations of four translates of that support. Every choice of at most three blocks can be matched, yet four selected images cannot be matched together. On the target side, {{lean:threeLocal}} forces the whole tuple to match. Transporting back gives the contradiction in {{lean:noTernaryTopIso}}. The target language can be infinite.

## Convex Ramsey property

{{lean:chainRamsey}} supplies a Ramsey witness for finite chains. The averages of the given colouring over embeddings with a fixed level map are placed into small intervals. Choose a homogeneous copy of the level chain of $B$ and average over embeddings of $B$ inducing its map. By {{lean:sameLevels_transitive}}, composition with each fixed embedding of $A$ into $B$ gives a uniform distribution on the corresponding fibre. {{lean:convexRamsey}} concludes with nonnegative weights of total mass one and pairwise differences strictly below the prescribed tolerance.

[Which implications use outside results?](wiki:Verification)
