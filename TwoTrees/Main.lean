import TwoTrees.Amalgam
import TwoTrees.Expansion

namespace TwoTrees

/-- The age of the finite templates, in the unary/quaternary language, is
exactly the class given by the six-point local constraints. -/
theorem good_iff_template {V : Type} [Finite V] (A : Rel V) :
    Good A ↔ ∃ n, Nonempty (Emb A (T n)) := by
  constructor
  · exact embedFull
  · rintro ⟨n,⟨f⟩⟩
    exact (goodTree (Fin n)).of_emb f

def FiniteStrongAP : Prop :=
  ∀ (A B C : FiniteObject) (e : Emb A.rel B.rel) (f : Emb A.rel C.rel),
    ∃ (D : FiniteObject) (g : Emb B.rel D.rel) (k : Emb C.rel D.rel),
      g.comp e = k.comp f ∧ ∀ x y, g x = k y → ∃ a, x = e a ∧ y = f a

theorem finiteStrongAP : FiniteStrongAP := by
  intro A B C e f
  obtain ⟨Y,hY,D,hD,g,k,h⟩ := strongAmalgamation A.good B.good C.good e f
  let : Fintype Y := hY
  exact ⟨⟨Y,D,inferInstance,hD⟩,g,k,h⟩

theorem treeZero_card : Nat.card (treeObject 0).Carrier = 2 := by
  change Nat.card (Leaf (Fin 0)) = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- Main counterexample: explicit finite forbiddances, strong amalgamation,
and a fixed two-vertex pattern with infinite Ramsey degree. -/
theorem mainTheorem :
    (∀ (V : Type) (A : Rel V), Good A ↔ ∀ F ∈ forbidden, ¬ Nonempty (Emb F.snd A)) ∧
    (∀ (V W : Type) (A : Rel V) (B : Rel W), Good B → Emb A B → Good A) ∧
    FiniteStrongAP ∧ Nat.card (treeObject 0).Carrier = 2 ∧
    (∀ t, ¬ DegreeLE (treeObject 0) t) :=
  ⟨fun _ _ => finiteBounds, fun _ _ _ _ h f => h.of_emb f,
    finiteStrongAP, treeZero_card, pairInfiniteDegree⟩

/-- The same class has no Ramsey expansion in any finite relational language. -/
theorem noFiniteLanguageExpansion {D : ℕ → Type*} [Finite (Σ k,D k)]
    (X : RelationalExpansion D) : ¬ X.toExpansion.expanded.Ramsey :=
  noPrecompactExpansion X X.precompact_of_finiteLanguage

end TwoTrees
