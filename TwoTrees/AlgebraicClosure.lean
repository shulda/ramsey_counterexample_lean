import TwoTrees.Orbits

open FirstOrder

namespace TwoTrees

private def flipLeaf (v : Limit) (q : ℚ) : Limit :=
  (v.1, flip q v.2)

private theorem flipLeaf_injective (v : Limit) : Function.Injective (flipLeaf v) := by
  intro i j h
  by_contra hij
  have he := Finset.ext_iff.mp (congrArg Prod.snd h) i
  have hi := (flip_split v.1 i v.2).1
  have hj : i ∈ flip j v.2 ↔ i ∈ v.2 := by simp [flip, Finset.mem_symmDiff, hij]
  exact hi (hj.symm.trans he.symm)

private theorem late_flip_split {v a : Limit} {q : ℚ}
    (h : ∀ s ∈ v.2 ∪ a.2, sideLT v.1 s q)
    (p : Valid (tree ℚ) v a) : SplitAt v.1 (flip q v.2) a.2 (dist p) := by
  have hp := dist_spec p
  have hm : dist p ∈ v.2 ∪ a.2 := by
    by_contra hh
    rw [Finset.mem_union, not_or] at hh
    exact hp.1 (iff_of_false hh.1 hh.2)
  have hs := h (dist p) hm
  have hbit (j : ℚ) (hj : sideLT v.1 j q) : j ∈ flip q v.2 ↔ j ∈ v.2 := by
    exact (flip_split v.1 q v.2).symm.2 j hj
  refine ⟨?_, ?_⟩
  · rw [hbit _ hs]
    exact hp.1
  · intro j hj
    exact (hbit j (sideLT_trans hj hs)).trans (hp.2 j hj)

theorem infiniteOrbitOutside (S : Finset Limit) {v : Limit} (hv : v ∉ S) :
    {w | Orbit S v w}.Infinite := by
  classical
  let support := (insert v S).biUnion Prod.snd
  let late : Set ℚ := {q | ∀ r ∈ support, sideLT v.1 r q}
  have hlate : late.Infinite := by
    cases hc : v.1
    · obtain ⟨u, hu⟩ := support.finite_toSet.bddAbove
      exact (Set.Ioi_infinite u).mono fun q hq r hr =>
        show sideLT v.1 r q by simpa [hc, sideLT] using lt_of_le_of_lt (hu hr) hq
    · obtain ⟨l, hl⟩ := support.finite_toSet.bddBelow
      exact (Set.Iio_infinite l).mono fun q hq r hr =>
        show sideLT v.1 r q by simpa [hc, sideLT] using lt_of_lt_of_le hq (hl hr)
  have hi : Set.InjOn (flipLeaf v) late := (flipLeaf_injective v).injOn
  apply (hlate.image hi).mono
  rintro w ⟨q, hq, rfl⟩
  change Orbit S v (flipLeaf v q)
  by_cases hn : ∃ a ∈ S, Valid (tree ℚ) v a
  · obtain ⟨a, p, ha⟩ := existsNearest S v hn
    have h : ∀ r ∈ v.2 ∪ a.2, sideLT v.1 r q := by
      intro r hr
      apply hq
      rcases Finset.mem_union.mp hr with hr | hr
      · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_self _ _, hr⟩
      · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_of_mem ha.1, hr⟩
    have hs := late_flip_split h p
    have p' : Valid (tree ℚ) (flipLeaf v q) a :=
      tree_valid_iff.mpr ⟨(tree_valid_iff.mp p).1, hs.ne⟩
    have he := (dist_spec p').unique hs
    apply (orbit_iff_cut hv ha _).mpr
    exact ⟨p', by rw [he]; exact fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  · have hno (a : Limit) (ha : a ∈ S) : a.1 ≠ v.1 := by
      intro he
      exact hn ⟨a, ha, ⟨fun h => hv (h ▸ ha), (side_eq_iff _ _).mpr he.symm⟩⟩
    exact orbit_no_same hv hno rfl

/-- A set invariant under the pointwise stabilizer of a finite parameter set. -/
def OrbitInvariant (S : Finset Limit) (X : Set Limit) : Prop :=
  ∀ ⦃v w⦄, Orbit S v w → (v ∈ X ↔ w ∈ X)

theorem finite_invariant_subset {S : Finset Limit} {X : Set Limit}
    (hfin : X.Finite) (hX : OrbitInvariant S X) : X ⊆ S := by
  intro v hv
  by_contra hout
  exact infiniteOrbitOutside S hout (hfin.subset fun w hw => (hX hw).mp hv)

/-- A unary formula with distinguished variable `none` and parameters assigned at `some i`. -/
def unaryRealization {J : Type*} (φ : Lang.Formula (Option J)) (b : J → Limit) : Set Limit :=
  {x | φ.Realize (fun i => i.elim x b)}

theorem unaryRealization_invariant {J : Type*} (φ : Lang.Formula (Option J))
    (b : J → Limit) (S : Finset Limit) (hS : ∀ i, b i ∈ S) :
    OrbitInvariant S (unaryRealization φ b) := by
  rintro x _ ⟨g, hg, rfl⟩
  have h := g.toElementaryEmbedding.map_formula φ (fun i => i.elim x b)
  have he : (⇑g.toElementaryEmbedding ∘ fun i => i.elim x b) =
      fun i : Option J => i.elim (g x) b := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hg (b i) (hS i)
  rw [he] at h
  exact h.symm

/-- Real algebraic closure, using unary formulas with finitely many assigned parameters. -/
def realAlgebraicClosure (P : Set Limit) : Set Limit :=
  {x | ∃ (n : ℕ) (b : Fin n → Limit) (φ : Lang.Formula (Option (Fin n))),
    (∀ i, b i ∈ P) ∧ (unaryRealization φ b).Finite ∧ x ∈ unaryRealization φ b}

theorem trivialAlgebraicClosure (P : Set Limit) : realAlgebraicClosure P = P := by
  classical
  ext x
  constructor
  · rintro ⟨n, b, φ, hb, hfin, hx⟩
    let S := Finset.univ.image b
    have hS (i : Fin n) : b i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h := finite_invariant_subset hfin (unaryRealization_invariant φ b S hS) hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hb i
  · intro hx
    let φ : Lang.Formula (Option (Fin 1)) :=
      (Language.Term.var none).equal (Language.Term.var (some 0))
    have he : unaryRealization φ (fun _ => x) = {x} := by
      ext y
      change φ.Realize _ ↔ y = x
      simp [φ, Language.Formula.realize_equal, Language.Term.realize_var]
    exact ⟨1, fun _ => x, φ, fun _ => hx, he ▸ Set.finite_singleton x,
      he ▸ Set.mem_singleton x⟩

end TwoTrees
