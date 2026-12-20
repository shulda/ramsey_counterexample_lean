import TwoTrees.FirstOrder

open FirstOrder
namespace TwoTrees
universe u v
variable {V : Type u} {W : Type v} {A : Rel V} {B : Rel W}

theorem rationalExtension [Finite W] (hA : Good A) (hB : Good B)
    (e : Emb A B) (f : Emb A (tree ℚ)) :
    ∃ g : Emb B (tree ℚ), g.comp e = f := by
  classical
  let : LinearOrder (Level A) := levelOrder A hA
  let : LinearOrder (Level B) := levelOrder B hB
  obtain ⟨h,hh,_⟩ := extendIntoRatAvoid (levelMap hA hB e) (levelImage hA f) ∅
  obtain ⟨g,hg,_⟩ := extendWithLevels hA hB e f h hh
  exact ⟨g,hg⟩

theorem limitHomogeneous : Lang.IsUltrahomogeneous Limit := by
  classical
  apply (Language.isUltrahomogeneous_iff_IsExtensionPair
    (Language.Structure.cg_iff_countable.mpr inferInstance)).mpr
  apply Language.isExtensionPair_iff_exists_embedding_closure_singleton_sup.mpr
  intro S hS f m
  let B : Lang.Substructure Limit := Language.Substructure.closure Lang {m} ⊔ S
  have hB : B.FG := (Language.Substructure.fg_closure_singleton m).sup hS
  have : Finite B := hB.finite
  let e : S ↪[Lang] B := Language.Substructure.inclusion le_sup_right
  have gs : Good (decode S) := (goodTree ℚ).of_emb (ofFO S.subtype)
  have gb : Good (decode B) := (goodTree ℚ).of_emb (ofFO B.subtype)
  obtain ⟨g,hg⟩ := rationalExtension gs gb (ofFO e) (ofFO f)
  refine ⟨toFODecoded g,?_⟩
  apply Language.Embedding.ext
  intro x
  exact (congrArg (fun z : Emb (decode S) (tree ℚ) => z x) hg).symm

theorem isFraisseLimit : Lang.IsFraisseLimit KLang Limit :=
  ⟨limitHomogeneous,age_eq⟩

abbrev Aut := Limit ≃[Lang] Limit

theorem aut_red (g : Aut) (a : Limit) : (g a).1 = a.1 := by
  apply (side_eq_iff _ _).mp
  exact (ofFO g.toEmbedding).red_iff a

theorem aut_cmp (g : Aut) (a b c d : Limit) :
    (tree ℚ).cmp (g a) (g b) (g c) (g d) ↔ (tree ℚ).cmp a b c d :=
  (ofFO g.toEmbedding).cmp_iff _ _ _ _

theorem matchEmbeddings [Finite V] (f g : Emb A (tree ℚ)) :
    ∃ σ : Aut, ∀ a, σ (f a) = g a := by
  classical
  let : Lang.Structure V := encode A
  let f' : V ↪[Lang] Limit := toFO f
  let g' : V ↪[Lang] Limit := toFO g
  let h : f'.toHom.range ↪[Lang] Limit := g'.comp f'.equivRange.symm.toEmbedding
  have : Finite f'.toHom.range := Finite.of_equiv V f'.equivRange.toEquiv
  obtain ⟨σ,hσ⟩ := limitHomogeneous f'.toHom.range Language.Substructure.FG.of_finite h
  refine ⟨σ,?_⟩
  intro a
  have eq := congrArg (fun z : f'.toHom.range ↪[Lang] Limit => z (f'.equivRange a)) hσ
  have hh : σ (toFO f a) = toFO g a := by simpa [h,f',g'] using eq.symm
  exact hh

theorem matchTuples {J : Type u} [Finite J] (f g : J → Limit)
    (heq : ∀ a b, f a = f b ↔ g a = g b)
    (hs : ∀ a, (f a).1 = (g a).1)
    (hr : ∀ a b c d, (tree ℚ).cmp (f a) (f b) (f c) (f d) ↔
      (tree ℚ).cmp (g a) (g b) (g c) (g d)) :
    ∃ σ : Aut, ∀ a, σ (f a) = g a := by
  classical
  let R := Set.range f
  let A := pull (tree ℚ) (fun x : R => x.val)
  let e : Emb A (tree ℚ) := pullEmb _ ⟨_,Subtype.val_injective⟩
  let pick (x : R) := Classical.choose x.property
  have hp (x : R) : f (pick x) = x.val := Classical.choose_spec x.property
  let k : Emb A (tree ℚ) :=
    { toEmbedding := ⟨fun x => g (pick x), by
        intro a b h
        apply Subtype.ext
        rw [← hp a,← hp b]
        exact (heq _ _).mpr h⟩
      red_iff := by
        intro x
        change (g (pick x)).1 = .red ↔ x.val.1 = .red
        rw [← hp x,hs]
      cmp_iff := by
        intro a b c d
        change (tree ℚ).cmp (g (pick a)) (g (pick b)) (g (pick c)) (g (pick d)) ↔
          (tree ℚ).cmp a.val b.val c.val d.val
        rw [← hp a,← hp b,← hp c,← hp d]
        exact (hr _ _ _ _).symm }
  obtain ⟨σ,hσ⟩ := matchEmbeddings e k
  refine ⟨σ,?_⟩
  intro a
  let x : R := ⟨f a,⟨a,rfl⟩⟩
  have eq : σ (f a) = g (pick x) := hσ x
  rw [eq]
  exact (heq _ _).mp (hp x)

end TwoTrees
