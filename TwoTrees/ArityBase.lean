import TwoTrees.Limit

open FirstOrder
namespace TwoTrees
universe u v w z

theorem genericMatchTuples {L : Language.{u,v}} {M : Type w} [L.Structure M] [L.IsRelational]
    (hM : L.IsUltrahomogeneous M) {J : Type z} [Finite J] (f g : J → M)
    (heq : ∀ a b, f a = f b ↔ g a = g b)
    (hr : ∀ {n} (r : L.Relations n) (x : Fin n → J),
      Language.Structure.RelMap r (f ∘ x) ↔ Language.Structure.RelMap r (g ∘ x)) :
    ∃ σ : M ≃[L] M, ∀ a, σ (f a) = g a := by
  classical
  let S : L.Substructure M := ⟨Set.range f,fun r => isEmptyElim r⟩
  let pick (x : S) : J := Classical.choose x.property
  have hp (x : S) : f (pick x) = x.val := Classical.choose_spec x.property
  let k : S ↪[L] M :=
    { toEmbedding := ⟨fun x => g (pick x), by
        intro a b h
        apply Subtype.ext
        rw [← hp a,← hp b]
        exact (heq _ _).mpr h⟩
      map_fun' r := isEmptyElim r
      map_rel' r x := by
        have h := hr r (pick ∘ x)
        have eq : f ∘ (pick ∘ x) = Subtype.val ∘ x := by
          funext i
          exact hp (x i)
        change Language.Structure.RelMap r (g ∘ (pick ∘ x)) ↔
          Language.Structure.RelMap r (Subtype.val ∘ x)
        rw [← eq]
        exact h.symm }
  have : Finite S := Finite.Set.finite_range f
  obtain ⟨σ,hσ⟩ := hM S Language.Substructure.FG.of_finite k
  refine ⟨σ,?_⟩
  intro a
  let x : S := ⟨f a,⟨a,rfl⟩⟩
  have eq := congrArg (fun z : S ↪[L] M => z x) hσ
  exact eq.symm.trans ((heq _ _).mp (hp x))

theorem threeLocal {L : Language.{u,v}} {M : Type w} [L.Structure M] [L.IsRelational]
    (hM : L.IsUltrahomogeneous M) (harity : ∀ n, Nonempty (L.Relations n) → n ≤ 3)
    {J : Type z} [Finite J] (f g : J → M)
    (hloc : ∀ S : Finset J, S.card ≤ 3 → ∃ σ : M ≃[L] M, ∀ a ∈ S, σ (f a) = g a) :
    ∃ σ : M ≃[L] M, ∀ a, σ (f a) = g a := by
  classical
  apply genericMatchTuples hM f g
  · intro a b
    obtain ⟨σ,hσ⟩ := hloc {a,b} (by have := Finset.card_insert_le a {b}; simp at this; omega)
    rw [← hσ a (by simp),← hσ b (by simp)]
    exact σ.injective.eq_iff.symm
  · intro n r x
    let S := Finset.univ.image x
    have hc : S.card ≤ 3 := (Finset.card_image_le).trans (by simpa using harity n ⟨r⟩)
    obtain ⟨σ,hσ⟩ := hloc S hc
    have eq : σ.toFun ∘ (f ∘ x) = g ∘ x := by
      funext i
      exact hσ (x i) (Finset.mem_image_of_mem x (Finset.mem_univ _))
    exact (by rw [← eq]; exact (σ.map_rel' r _).symm)

end TwoTrees
