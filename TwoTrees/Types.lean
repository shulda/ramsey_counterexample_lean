import TwoTrees.AlgebraicClosure

open FirstOrder
namespace TwoTrees

/-- Atomic agreement over parameters, expressed with all tuples and equality,
including repeated variables. -/
def AtomAgreement (S : Finset Limit) (v w : Limit) : Prop :=
  let f : Option ↑S → Limit := fun x => x.elim v Subtype.val
  let g : Option ↑S → Limit := fun x => x.elim w Subtype.val
  (∀ a b, f a = f b ↔ g a = g b) ∧
  (∀ a, (f a).1 = (g a).1) ∧
  (∀ a b c d, (tree ℚ).cmp (f a) (f b) (f c) (f d) ↔
    (tree ℚ).cmp (g a) (g b) (g c) (g d))

theorem atomAgreement_orbit {S : Finset Limit} {v w : Limit} (h : AtomAgreement S v w) :
    Orbit S v w := by
  obtain ⟨eq,side,cmp⟩ := h
  obtain ⟨σ,hσ⟩ := matchTuples _ _ eq side cmp
  exact ⟨σ,fun a ha => hσ (some ⟨a,ha⟩),hσ none⟩

/-- A one-type over any finite set is determined by atomic data over at most
five of its parameters. The conclusion quantifies over actual FO formulas. -/
theorem fiveParameterTypes (S : Finset Limit) (v : Limit) :
    ∃ B : Finset Limit, B ⊆ S ∧ B.card ≤ 5 ∧
      ∀ w, AtomAgreement B v w →
        ∀ (n : ℕ) (b : Fin n → Limit) (φ : Lang.Formula (Option (Fin n))),
          (∀ i, b i ∈ S) →
          (v ∈ unaryRealization φ b ↔ w ∈ unaryRealization φ b) := by
  obtain ⟨B,hB,hcard,H⟩ := fiveParameters S v
  refine ⟨B,hB,hcard,?_⟩
  intro w hw n b φ hb
  exact unaryRealization_invariant φ b S hb ((H w).mp (atomAgreement_orbit hw))

end TwoTrees
