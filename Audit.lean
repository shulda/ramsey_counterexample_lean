import TwoTrees
open TwoTrees
#check good_iff_sixLocal
#check finiteBounds
#check goodTree
#check treeLevels
#check extendWithLevels
#check embedFull
#check extendIntoRatAvoid
#check strongAmalgamation
#check allColoursOneRow
#check pairInfiniteDegree
#check noPrecompactExpansion
#print axioms good_iff_sixLocal
#print axioms finiteBounds
#print axioms goodTree
#print axioms treeLevels
#print axioms extendWithLevels
#print axioms embedFull
#print axioms extendIntoRatAvoid
#print axioms strongAmalgamation
#print axioms allColoursOneRow
#print axioms pairInfiniteDegree
#print axioms noPrecompactExpansion

-- Main theorem and stage II.
#check mainTheorem
#check noFiniteLanguageExpansion
#check age_eq
#check isFraisseLimit
#check matchEmbeddings
#check matchTuples
#check chainRamsey
#check convexRamsey
#print axioms mainTheorem
#print axioms noFiniteLanguageExpansion
#print axioms age_eq
#print axioms isFraisseLimit
#print axioms matchEmbeddings
#print axioms matchTuples
#print axioms chainRamsey
#print axioms convexRamsey

-- Stage III.
#check orbit_iff_cut
#check fiveParameters
#check fiveParameterTypes
#check infiniteOrbitOutside
#check trivialAlgebraicClosure
#check directedBalls
#check unaryBoolean
#check directedBalls_twoTuples
#check unaryBoolean_models
#print axioms orbit_iff_cut
#print axioms fiveParameters
#print axioms fiveParameterTypes
#print axioms infiniteOrbitOutside
#print axioms trivialAlgebraicClosure
#print axioms directedBalls
#print axioms realize_ballFormula
#print axioms unaryBoolean
#print axioms directedBalls_models
#print axioms directedBalls_twoTuples
#print axioms unaryBoolean_models

#check SwapRel.recover_reduct
#check swapSixLocal
#check swapFiniteBounds
#check swapIsFraisseLimit
#check swapTransitive
#check swapNamedBySingletonTypes
#check swapInfiniteDegree
#check swapNoExpansion
#check swapFiveParameters
#check swapTrivialAlgebraicClosure
#print axioms SwapRel.recover_reduct
#print axioms swapSixLocal
#print axioms swapFiniteBounds
#print axioms swapIsFraisseLimit
#print axioms swapTransitive
#print axioms swapNamedBySingletonTypes
#print axioms swapInfiniteDegree
#print axioms swapNoExpansion
#print axioms swapFiveParameters
#print axioms swapTrivialAlgebraicClosure

-- Stage IV: general part.
#check threeLocal
#check finiteFixBasis
#check TopAutIso.stabilizerSandwich
#check noTernaryContinuousMulEquiv_of_fourBlocks
#print axioms threeLocal
#print axioms finiteFixBasis
#print axioms TopAutIso.stabilizerSandwich
#print axioms noTernaryContinuousMulEquiv_of_fourBlocks

-- Concrete four-block witness and unconditional arity obstruction.
#check fourBlocks
#check noTernaryTopIso
#print axioms fourBlocks
#print axioms noTernaryTopIso

-- The explicit size, expansion semantics, global naming and complete types.
#check treeZero_card
#check RelationalExpansion.pull_eq_iff
#check swapRecoverLimit
#check realizeTupleType
#check fiveParameterTypes_models
#check swapFiveParameterTypes_models
#print axioms treeZero_card
#print axioms RelationalExpansion.pull_eq_iff
#print axioms swapRecoverLimit
#print axioms realizeTupleType
#print axioms fiveParameterTypes_models
#print axioms swapFiveParameterTypes_models
