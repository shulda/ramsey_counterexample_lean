import TwoTrees.Stabilizers
import TwoTrees.FourBlocks

open FirstOrder
namespace TwoTrees
universe u v w

def FourBlocksProperty : Prop :=
  ∀ (A : Finset Limit) {r b : Limit}, r ∈ A → b ∈ A → r.1 = .red → b.1 = .blue →
    ∃ g g' : Fin 4 → Aut,
      (∀ J : Finset (Fin 4), J.card ≤ 3 → ∃ γ : Aut, ∀ i ∈ J, ∀ a ∈ A, γ (g i a) = g' i a) ∧
      ¬ ∃ η : Aut, η (g 0 r) = g' 0 r ∧ η (g 1 r) = g' 1 r ∧
        η (g 2 b) = g' 2 b ∧ η (g 3 b) = g' 3 b

theorem noTernaryTopIso_of_fourBlocks (four : FourBlocksProperty)
    {K : Language.{u,v}} {N : Type w} [K.Structure N] [K.IsRelational]
    (hN : K.IsUltrahomogeneous N) (harity : ∀ n, Nonempty (K.Relations n) → n ≤ 3) :
    ¬ Nonempty (TopAutIso Lang Limit K N) := by
  classical
  rintro ⟨e⟩
  let r : Limit := (.red,∅)
  let b : Limit := (.blue,∅)
  obtain ⟨A,d,hA,hforward,hback⟩ := e.stabilizerSandwich {r,b}
  have hr := hA (Finset.mem_insert_self r {b})
  have hb := hA (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  obtain ⟨g,g',hlocal,hn⟩ := four A hr hb rfl rfl
  let f : Fin 4 × ↑d → N := fun x => e.toEquiv (g x.1) x.2.val
  let f' : Fin 4 × ↑d → N := fun x => e.toEquiv (g' x.1) x.2.val
  have move (γ : Aut) (i : Fin 4) (h : ∀ a ∈ A, γ (g i a) = g' i a) :
      ∀ a ∈ d, e.toEquiv γ (e.toEquiv (g i) a) = e.toEquiv (g' i) a := by
    intro a ha
    let δ := ((g' i).symm.comp γ).comp (g i)
    have hδ : Fixes A δ := by
      intro x hx
      change (g' i).symm (γ (g i x)) = x
      rw [h x hx,Language.Equiv.symm_apply_apply]
    have hfix := hforward δ hδ a ha
    change e.toEquiv (((g' i).symm.comp γ).comp (g i)) a = a at hfix
    rw [e.comp_eq,e.comp_eq,e.inverse] at hfix
    simp only [Language.Equiv.comp_apply] at hfix
    exact ((e.toEquiv (g' i)).symm.injective (hfix.trans ((e.toEquiv (g' i)).symm_apply_apply a).symm)) 
  have loc : ∀ S : Finset (Fin 4 × ↑d), S.card ≤ 3 →
      ∃ σ : N ≃[K] N, ∀ x ∈ S, σ (f x) = f' x := by
    intro S hS
    let J := S.image Prod.fst
    have hc : J.card ≤ 3 := Finset.card_image_le.trans hS
    obtain ⟨γ,hγ⟩ := hlocal J hc
    refine ⟨e.toEquiv γ,?_⟩
    intro x hx
    exact move γ x.1 (hγ x.1 (Finset.mem_image_of_mem _ hx)) x.2.val x.2.property
  obtain ⟨σ,hσ⟩ := threeLocal hN harity f f' loc
  let η := e.toEquiv.symm σ
  have hη : e.toEquiv η = σ := e.toEquiv.apply_symm_apply σ
  have moveBack (i : Fin 4) : ∀ a ∈ ({r,b} : Finset Limit), η (g i a) = g' i a := by
    let δ := ((g' i).symm.comp η).comp (g i)
    have hδ : Fixes d (e.toEquiv δ) := by
      intro x hx
      change e.toEquiv (((g' i).symm.comp η).comp (g i)) x = x
      rw [e.comp_eq,e.comp_eq,e.inverse,hη]
      simp only [Language.Equiv.comp_apply]
      have h := hσ (i,⟨x,hx⟩)
      change σ (e.toEquiv (g i) x) = e.toEquiv (g' i) x at h
      rw [h,Language.Equiv.symm_apply_apply]
    intro a ha
    have h := hback δ hδ a ha
    exact (g' i).symm.injective (h.trans ((g' i).symm_apply_apply a).symm)
  exact hn ⟨η,moveBack 0 r (by simp),moveBack 1 r (by simp),
    moveBack 2 b (by simp),moveBack 3 b (by simp)⟩

theorem noTernaryContinuousMulEquiv_of_fourBlocks (four : FourBlocksProperty)
    {K : Language.{u,v}} {N : Type w} [K.Structure N] [K.IsRelational]
    (hN : K.IsUltrahomogeneous N) (harity : ∀ n, Nonempty (K.Relations n) → n ≤ 3) :
    ¬ Nonempty (Aut ≃ₜ* (N ≃[K] N)) := by
  rintro ⟨e⟩
  exact noTernaryTopIso_of_fourBlocks four hN harity ⟨TopAutIso.ofContinuousMulEquiv e⟩

/-- No homogeneous relational structure of arity at most three has a
topologically isomorphic automorphism group, on any carrier and in any
(possibly infinite) relational language. -/
theorem noTernaryTopIso
    {K : Language.{u,v}} {N : Type w} [K.Structure N] [K.IsRelational]
    (hN : K.IsUltrahomogeneous N) (harity : ∀ n, Nonempty (K.Relations n) → n ≤ 3) :
    ¬ Nonempty (Aut ≃ₜ* (N ≃[K] N)) :=
  noTernaryContinuousMulEquiv_of_fourBlocks fourBlocks hN harity

end TwoTrees
