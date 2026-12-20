import TwoTrees
open TwoTrees

example : Nat.card (treeObject 0).Carrier = 2 := treeZero_card
example (t : ℕ) : ¬ DegreeLE (treeObject 0) t := pairInfiniteDegree t

-- A composite modulus. Every embedded T_5 contains a red leaf seeing all four colours.
example {N : ℕ} (f : Emb (T 5) (T N)) :
    ∃ x, ∀ d : ZMod 4, ∃ y, colour 4 (redWord f x) (blueWord f y) = d :=
  allColoursOneRow 4 (by decide) f

example {D : ℕ → Type} (X : RelationalExpansion D) (h : X.Precompact) :
    ¬ X.toExpansion.expanded.Ramsey :=
  noPrecompactExpansion X h
