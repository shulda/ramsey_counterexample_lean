# Main article

The six numbered results appear in paper order together with the definitions and intermediate results. A key such as `prop:colours` is the article’s LaTeX label. Unlabelled passages use descriptive local keys. Open a name to see its declaration and proof. Every name belongs to the namespace `TwoTrees`.

[Mathematical definitions](Mathematical-definitions.md) · [Proof architecture](Proof-architecture.md) · [External implications](Verification.md)

### Theorem 1 · `thm:main`

The counterexample, including heredity, strong amalgamation and the size of the witness

[`mainTheorem`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean#L33-L39) · [`treeZero_card`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean#L26-L29)

### §2 · `embeddings`

The two symbols and induced embeddings. Tuples may have repeated entries.

[`Rel`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L8-L10) · [`Emb`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L12-L14) · [`Sym`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L7-L9) · [`Lang`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L11-L11) · [`encode`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L19-L23) · [`decode`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L25-L27) · [`ofFO`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L63-L73) · [`toFO`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L51-L61)

### §2 · `ramsey-degree`

An arrow colours embeddings. The degree bound is uniform in the target and number of colours.

[`EmbeddingSystem.Arrow`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L24-L26) · [`EmbeddingSystem.arrow_iff_card_image`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L28-L46) · [`EmbeddingSystem.DegreeLE`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L48-L49) · [`EmbeddingSystem.Ramsey`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L51-L51)

### §2 · `expansions`

Labelled expansions, pullbacks and the exact condition on a lifted embedding

[`Expansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L8-L14) · [`Expansion.Lift`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L22-L23) · [`Interpretation`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L90-L91) · [`RelationalExpansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L104-L108) · [`RelationalExpansion.pull_eq_iff`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L125-L136) · [`RelationalExpansion.Precompact`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L138-L138)

### §2 · `degree-bound`

A finite number of admissible labels on A bounds its degree in a Ramsey expansion.

[`Expansion.degreeLE_of_precompactRamsey`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L60-L81)

### §2 · `no-expansion`

No precompact Ramsey expansion. Finite relational languages are a special case.

[`noPrecompactExpansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L146-L149) · [`RelationalExpansion.precompact_of_finiteLanguage`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Expansion.lean#L140-L142) · [`noFiniteLanguageExpansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean#L42-L44)

### §3 · `sec:trees`

The pair domain, strict and tied comparisons, and the two triangle rules

[`Valid`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L44-L44) · [`Pair`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L45-L45) · [`before`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L48-L48) · [`tied`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L47-L47) · [`TwoMin`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L49-L50) · [`TwoMax`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L51-L52) · [`Good`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Basic.lean#L54-L64) · [`FiniteObject`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L67-L71)

### Observation 2 · `obs:bounds`

Heredity, locality on at most six vertices and the explicit finite obstruction family

[`Good.of_emb`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L20-L38) · [`good_iff_sixLocal`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L51-L95) · [`SmallRel`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L103-L103) · [`forbidden`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L106-L109) · [`finiteBounds`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Bounds.lean#L115-L133)

### §3 · `levels`

Levels as principal initial segments. The order and its functorial action on embeddings.

[`lower`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L7-L7) · [`Level`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L9-L11) · [`level`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L15-L15) · [`levelOrder`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L41-L51) · [`level_le_iff`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L53-L54) · [`levelMap`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L59-L67) · [`levelMap_apply`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L69-L80) · [`levelMap_comp`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Levels.lean#L82-L86)

### §3 · `templates`

Binary words by support, first and last differences, and the full two-tree templates

[`Side`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L7-L7) · [`Word`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L8-L8) · [`Leaf`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L9-L9) · [`sideLT`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L10-L11) · [`SplitAt`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L14-L15) · [`tree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L90-L93) · [`T`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L95-L95) · [`goodTree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L146-L212) · [`treeLevels`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L228-L243)

### Lemma 3 · `lem:extend`

Extend along an embedding, inducing a prescribed increasing map of levels.

[`levelImage`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Words.lean#L245-L247) · [`realizes_insert`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L73-L139) · [`extendWithLevels`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L187-L223)

### §3 · `universality`

Every finite member embeds into a full template. Conversely every induced substructure belongs to the class.

[`embedWithLevels`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L225-L232) · [`embedFull`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Extend.lean#L239-L245) · [`good_iff_template`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean#L8-L13)

### Proposition 4 · `prop:strong`

Amalgamate over the specified embeddings without additional identifications.

[`extendIntoRatAvoid`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/OrderExtension.lean#L102-L105) · [`rationalStrongAmalgamation`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Amalgam.lean#L109-L157) · [`strongAmalgamation`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Amalgam.lean#L160-L189) · [`FiniteStrongAP`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Main.lean#L15-L18)

### §4 · `sec:colour`

The colouring on an arbitrary finite ambient structure and the infinite degree of the fixed pair

[`treeObject`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L86-L86) · [`pairEmbedding`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L94-L118) · [`pairObstruction`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L128-L149) · [`pairInfiniteDegree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Ramsey.lean#L151-L158)

### §4 · `colouring`

The dot product modulo m and its pullback along an arbitrary embedding of full templates

[`wordBit`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L46-L47) · [`colour`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L49-L50) · [`pullbackColour`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L52-L53) · [`imagePosition`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L19-L20) · [`image_split`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L22-L34)

### Proposition 5 · `prop:colours`

One red leaf sees all m colours on blue leaves in the copy, for every m ≥ 2.

[`allColoursOneRow`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L106-L109)

### §4 · `growth`

A signed rectangle identity forces one member of each paired set of rows to gain a colour.

[`Suffix`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L10-L11) · [`palette`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L59-L62) · [`palette_mono`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L70-L75) · [`palette_zero`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L77-L86) · [`mem_palette_top`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L88-L96) · [`Rectangle`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L98-L101) · [`pullback_rectangle`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Colour.lean#L64-L104) · [`gainPair`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L116-L144) · [`fullRow`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Palette.lean#L173-L218)

### §5 · `sec:conclusion`

The explicit rational limit, its age and ultrahomogeneity in the exact first-order language

[`Limit`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L107-L107) · [`KLang`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L113-L114) · [`age_eq`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FirstOrder.lean#L116-L126) · [`rationalExtension`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Limit.lean#L8-L16) · [`limitHomogeneous`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Limit.lean#L18-L34) · [`isFraisseLimit`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Limit.lean#L36-L37) · [`matchEmbeddings`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Limit.lean#L49-L62) · [`matchTuples`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Limit.lean#L64-L98)

### §5 · `acl`

Every point outside a finite parameter set has infinite orbit. Real algebraic closure is trivial.

[`Orbit`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Orbits.lean#L6-L7) · [`infiniteOrbitOutside`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/AlgebraicClosure.lean#L35-L69) · [`realAlgebraicClosure`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/AlgebraicClosure.lean#L100-L102) · [`trivialAlgebraicClosure`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/AlgebraicClosure.lean#L104-L122)

### §5 · `five-parameters`

A nearest leaf and the endpoints of at most two bounding levels determine the one-type.

[`Nearest`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Orbits.lean#L58-L59) · [`SameCut`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Orbits.lean#L43-L44) · [`orbit_iff_cut`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Orbits.lean#L126-L215) · [`cutWitnesses`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Orbits.lean#L258-L305) · [`fiveParameters`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Orbits.lean#L331-L364) · [`fiveParameterTypes`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Types.lean#L24-L33)

### §5 · `types-models`

Agreement on all formulas over at most five of the parameters suffices in every model.

[`SameTupleType`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ModelTypes.lean#L16-L18) · [`SameTypeOver`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ModelTypes.lean#L101-L104) · [`realizeTupleType`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ModelTypes.lean#L63-L97) · [`transferOrbitBound`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ModelTypes.lean#L106-L168) · [`fiveParameterTypes_models`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ModelTypes.lean#L196-L203)

### §5 · `vc-minimal`

Open and closed balls, sides and singletons form a directed family.

[`ball`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L11-L12) · [`sideSet`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L14-L14) · [`BallFamily`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L51-L55) · [`directedBalls`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L57-L78) · [`ballFormula`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L156-L162) · [`realize_ballFormula`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L164-L185) · [`BallAtom`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L189-L193) · [`atomFormula`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L195-L198)

### §5 · `boolean`

Directed instances with independent parameter tuples and Boolean generation for arbitrary unary formulas in models of the complete theory

[`ballNormalForm`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L301-L303) · [`unaryBoolean`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L328-L340) · [`directedBalls_twoTuples`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L446-L485) · [`unaryBoolean_models`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Balls.lean#L430-L442)

### §5 · `transitive`

Remember the equivalence classes and orient the comparison by the first pair. Swapping the classes reverses the order.

[`SwapSym`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L10-L13) · [`SwapLang`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L15-L15) · [`SwapRel.reduct`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L76-L81) · [`SwapRel.recover_reduct`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L88-L105) · [`swapTree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L291-L291) · [`swapReflectionAut`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L749-L752) · [`swapTransitive`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L805-L813)

### §5 · `transitive-age`

Six-locality, finite bounds, age and homogeneity of the transitive version

[`SwapGood`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L350-L351) · [`swapSixLocal`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L548-L578) · [`swapFiniteBounds`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L599-L625) · [`swapAge`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L818-L829) · [`swapHomogeneous`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L796-L803) · [`swapIsFraisseLimit`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L831-L832)

### §5 · `transitive-expansion`

A Ramsey expansion must separate the singleton labels of opposite classes. Recover the named structure on the limit.

[`swapTypesSeparate`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L628-L652) · [`swapNamedBySingletonTypes`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L961-L975) · [`RealizedSingletonLabels`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L983-L986) · [`swapRecoverLimit`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L990-L1011)

### §5 · `transitive-degree`

A direct colouring obstruction for the transitive version

[`swapPairObstruction`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L436-L446) · [`swapInfiniteDegree`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L448-L455) · [`swapNoExpansion`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L457-L460)

### §5 · `transitive-types`

The five-parameter bound and trivial real algebraic closure for the transitive version

[`swapFiveParameters`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L863-L880) · [`swapFiveParameterTypes_models`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ModelTypes.lean#L205-L212) · [`swapTrivialAlgebraicClosure`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Swap.lean#L891-L924)

### §5.1 · `arity`

Three-local tuple orbits, the pointwise topology and the stabilizer comparison

[`threeLocal`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/ArityBase.lean#L41-L59) · [`foAutTopology`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Stabilizers.lean#L10-L13) · [`finiteFixBasis`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Stabilizers.lean#L30-L65) · [`TopAutIso.stabilizerSandwich`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Stabilizers.lean#L106-L126)

### §5.1 · `arity-obstruction`

Four blocks witness failure of reconstruction by any homogeneous relational structure of arity at most three.

[`FourBlocksProperty`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Arity.lean#L8-L13) · [`fourBlocks`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FourBlocks.lean#L450-L505) · [`noTernaryTopIso`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Arity.lean#L80-L84)

### §5.2 · `averaging`

Finite Ramsey for chains and transitivity on embeddings with the same level map

[`chainRamsey`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/FiniteRamsey.lean#L103-L140) · [`sameLevels_transitive`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Convex.lean#L13-L18)

### Observation 6 · `obs:convex`

The convex Ramsey property. The implication to amenability uses Moore’s theorem externally.

[`convexRamsey`](https://github.com/shulda/ramsey_counterexample_lean/blob/main/TwoTrees/Convex.lean#L88-L173)
