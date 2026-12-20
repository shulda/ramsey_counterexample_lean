import TwoTrees
open TwoTrees
example : Fintype.card (Leaf (Fin 0)) = 2 := by decide
example : Fintype.card (Leaf (Fin 1)) = 4 := by decide
example : SplitAt .red (∅ : Word (Fin 1)) (flip 0 ∅) 0 := flip_split _ _ _
example : SplitAt .blue (∅ : Word (Fin 1)) (flip 0 ∅) 0 := flip_split _ _ _
example : Good (T 0) := goodTree _
example : Good (T 1) := goodTree _
private def swapLeaf (red blue : Bool) (x : Leaf (Fin 1)) : Leaf (Fin 1) :=
  (x.1, if (match x.1 with | .red => red | .blue => blue) then flip 0 x.2 else x.2)

private theorem swapLeaf_involutive (red blue : Bool) :
    Function.Involutive (swapLeaf red blue) := by
  rintro ⟨c, x⟩
  have h : flip 0 (flip 0 x) = x := flip_involutive 0 x
  cases c <;> cases red <;> cases blue <;> simp [swapLeaf, h]

private theorem cmpT1 (a b c d : Leaf (Fin 1)) :
    (T 1).cmp a b c d ↔ Valid (T 1) a b ∧ Valid (T 1) c d := by
  constructor
  · exact (goodTree (Fin 1)).valid _ _ _ _
  · rintro ⟨hab, hcd⟩
    obtain ⟨hab, hab'⟩ := tree_valid_iff.mp hab
    obtain ⟨hcd, hcd'⟩ := tree_valid_iff.mp hcd
    obtain ⟨i, hi⟩ := split_exists _ hab'
    obtain ⟨j, hj⟩ := split_exists _ hcd'
    exact (tree_cmp_of_splits hab hcd hi hj).mpr (le_of_eq (Subsingleton.elim i j))

private def swapT1 (red blue : Bool) : Emb (T 1) (T 1) where
  toEmbedding := ⟨swapLeaf red blue, (swapLeaf_involutive red blue).injective⟩
  red_iff _ := Iff.rfl
  cmp_iff a b c d := by
    rw [cmpT1, cmpT1]
    simp only [Valid, (swapLeaf_involutive red blue).injective.ne_iff]
    rfl

example (red blue : Bool) : Rectangle (pullbackColour 2 (swapT1 red blue)) :=
  pullback_rectangle 2 _
example (red blue : Bool) :
    ∃ x, ∀ d : ZMod 2, ∃ y, colour 2 (redWord (swapT1 red blue) x) (blueWord (swapT1 red blue) y) = d :=
  allColoursOneRow 2 (by decide) _
example :
    (pullbackColour 3 (swapT1 false false) ∅ {0} -
      pullbackColour 3 (swapT1 false false) ∅ ∅) -
    (pullbackColour 3 (swapT1 false false) {0} {0} -
      pullbackColour 3 (swapT1 false false) {0} ∅) = -1 := by decide
example :
    (pullbackColour 3 (swapT1 false true) ∅ {0} -
      pullbackColour 3 (swapT1 false true) ∅ ∅) -
    (pullbackColour 3 (swapT1 false true) {0} {0} -
      pullbackColour 3 (swapT1 false true) {0} ∅) = 1 := by decide
example : ∃ x, ∀ d : ZMod 4, ∃ y : Word (Fin 5), colour 4 x y = d :=
  allColoursOneRow 4 (by decide) (Emb.id (T 5))

example (ε : ℝ) (hε : 0 < ε) :=
  convexRamsey (goodTree (Fin 0)) (goodTree (Fin 1)) ε hε

example (ε : ℝ) (hε : 0 < ε) :=
  convexRamsey (goodTree (Fin 2)) (goodTree (Fin 0)) ε hε

example := chainRamsey (Fin 0) (Fin 1) (Fin 1)
example := chainRamsey (Fin 3) (Fin 1) (Fin 2)

private theorem emptyPairZero : IsEmpty (Pair (T 0)) := by
  constructor
  intro p
  exact (tree_valid_iff.mp p.property).2 (Subsingleton.elim _ _)

example : IsEmpty (Level (T 0)) :=
  ⟨fun l => emptyPairZero.false (repr l)⟩

example {I : Type} [LinearOrder I] (x y z : Leaf I) :
    ¬ (tree I).cmp x x y z := fun h => ((goodTree I).valid _ _ _ _ h).1.1 rfl

example (v : Limit) : {w | Orbit ∅ v w}.Infinite :=
  infiniteOrbitOutside ∅ (by simp)

example (v : Limit) : Orbit {v} v v :=
  ⟨FirstOrder.Language.Equiv.refl Lang Limit,fun _ _ => rfl,rfl⟩

-- The arity obstruction also applies when the supporting set consists of
-- precisely the two distinguished leaves (no old split levels).
example : FourBlocksProperty := fourBlocks

example : ∃ g g' : Fin 4 → Aut,
    ¬ ∃ η : Aut,
      η (g 0 (.red, ∅)) = g' 0 (.red, ∅) ∧
      η (g 1 (.red, ∅)) = g' 1 (.red, ∅) ∧
      η (g 2 (.blue, ∅)) = g' 2 (.blue, ∅) ∧
      η (g 3 (.blue, ∅)) = g' 3 (.blue, ∅) := by
  obtain ⟨g,g',_,h⟩ := fourBlocks {(.red,∅),(.blue,∅)}
    (r := (.red,∅)) (b := (.blue,∅)) (by simp) (by simp) rfl rfl
  exact ⟨g,g',h⟩
