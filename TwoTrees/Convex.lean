import TwoTrees.Extend
import TwoTrees.FiniteRamsey
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace TwoTrees

universe u v
variable {V : Type u} {W : Type v} {A : Rel V} {B : Rel W} {N : ℕ}

theorem sameLevels_transitive (hA : Good A) (f g : Emb A (T N))
    (h : ∀ l, levelImage hA f l = levelImage hA g l) :
    ∃ σ : Emb (T N) (T N), Function.Bijective σ ∧ σ.comp f = g := by
  obtain ⟨σ, hσ, _⟩ :=
    extendWithLevels hA (goodTree _) f g (treeLevels _).toOrderEmbedding h
  exact ⟨σ, Finite.injective_iff_bijective.mp σ.injective, hσ⟩

private noncomputable def inverseEmb {V : Type*} [Finite V] {A : Rel V}
    (f : Emb A A) : Emb A A :=
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  { toEmbedding := e.symm.toEmbedding
    red_iff x := by
      change A.red (e.symm x) ↔ A.red x
      exact (f.red_iff (e.symm x)).symm.trans (by
        change A.red (e (e.symm x)) ↔ A.red x
        rw [e.apply_symm_apply])
    cmp_iff a b c d := by
      change A.cmp (e.symm a) (e.symm b) (e.symm c) (e.symm d) ↔ A.cmp a b c d
      exact (f.cmp_iff (e.symm a) (e.symm b) (e.symm c) (e.symm d)).symm.trans (by
        change A.cmp (e (e.symm a)) (e (e.symm b)) (e (e.symm c)) (e (e.symm d)) ↔ _
        simp) }

private noncomputable def rightComposeEquiv {V : Type*} [Finite V] {A : Rel V}
    (f : Emb A A) : Emb A A ≃ Emb A A where
  toFun g := g.comp f
  invFun g := g.comp (inverseEmb f)
  left_inv g := by
    apply Emb.ext
    intro x
    change g (f (inverseEmb f x)) = g x
    exact congrArg g
      ((Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)).apply_symm_apply x)
  right_inv g := by
    apply Emb.ext
    intro x
    change g (inverseEmb f (f x)) = g x
    exact congrArg g
      ((Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)).symm_apply_apply x)

private noncomputable def unitBin (k : ℕ) (x : ℝ) (hx : x ≤ 1) : Fin (k + 1) :=
  ⟨⌊(k : ℝ) * x⌋₊, by
    have h := Nat.floor_le_floor (mul_le_of_le_one_right (Nat.cast_nonneg k) hx)
    rw [Nat.floor_natCast] at h
    omega⟩

private theorem abs_sub_lt_of_same_bin (k : ℕ) {ε x y : ℝ}
    (hk : 0 < (k : ℝ)) (hε : 1 < (k : ℝ) * ε)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : unitBin k x hx' = unitBin k y hy') : |x - y| < ε := by
  have he : ⌊(k : ℝ) * x⌋₊ = ⌊(k : ℝ) * y⌋₊ := congrArg Fin.val h
  have hxlow := Nat.floor_le (mul_nonneg hk.le hx)
  have hxhigh := Nat.lt_floor_add_one ((k : ℝ) * x)
  have hylow := Nat.floor_le (mul_nonneg hk.le hy)
  have hyhigh := Nat.lt_floor_add_one ((k : ℝ) * y)
  rw [he] at hxlow hxhigh
  rw [abs_lt]
  constructor <;> apply (mul_lt_mul_iff_right₀ hk).mp <;> linarith

private theorem sum_weighted_fibers {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (f : X → Y) (hf : ∀ x ∈ s, f x ∈ t) (q : X → ℝ)
    (h : Y → ℝ) :
    (∑ y ∈ t, (∑ x ∈ s with f x = y, q x) * h y) = ∑ x ∈ s, q x * h (f x) := by
  calc
    (∑ y ∈ t, (∑ x ∈ s with f x = y, q x) * h y) =
        ∑ y ∈ t, ∑ x ∈ s with f x = y, q x * h (f x) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to hf _

/-- A finite tree admits a finitely supported distribution whose averages on all
copies of the source within the intermediate structure differ by less than ε. -/
theorem convexRamsey [Finite V] [Finite W] (hA : Good A) (hB : Good B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ χ : Emb A (T N) → Set.Icc (0 : ℝ) 1,
      ∃ s : Finset (Emb B (T N)), ∃ p : Emb B (T N) → ℝ,
        (∀ g, 0 ≤ p g) ∧ (∀ g ∉ s, p g = 0) ∧ (∑ g ∈ s, p g) = 1 ∧
        ∀ f f' : Emb A B,
          |(∑ g ∈ s, p g * (χ (g.comp f) : ℝ)) -
            (∑ g ∈ s, p g * (χ (g.comp f') : ℝ))| < ε := by
  classical
  let : LinearOrder (Level A) := levelOrder A hA
  let : LinearOrder (Level B) := levelOrder B hB
  let : Fintype (Level A) := Fintype.ofFinite _
  let : Fintype (Level B) := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hkpos : 0 < (k : ℝ) := (inv_pos.mpr hε).trans hk
  have hkε : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (by simpa [one_div] using hk)
  obtain ⟨N, hN⟩ := chainRamsey (Level A) (Level B) (Fin (k + 1))
  refine ⟨N, ?_⟩
  intro χ
  let G := Emb (T N) (T N)
  have : Finite G := Finite.of_injective (fun σ : G => (σ : Leaf (Fin N) → Leaf (Fin N)))
    (fun _ _ h => Emb.ext (congrFun h))
  let : Fintype G := Fintype.ofFinite _
  have : Nonempty G := ⟨Emb.id (T N)⟩
  let q : ℝ := Fintype.card G
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let avg (u : Emb A (T N)) : ℝ := (∑ σ : G, (χ (σ.comp u) : ℝ)) / q
  have avg_nonneg (u : Emb A (T N)) : 0 ≤ avg u :=
    div_nonneg (Finset.sum_nonneg fun σ _ => (χ (σ.comp u)).property.1) hq.le
  have avg_le_one (u : Emb A (T N)) : avg u ≤ 1 := by
    apply (div_le_one hq).mpr
    calc
      (∑ σ : G, (χ (σ.comp u) : ℝ)) ≤ ∑ _σ : G, (1 : ℝ) :=
        Finset.sum_le_sum (fun σ _ => (χ (σ.comp u)).property.2)
      _ = q := by simp [q]
  have avg_eq (u v : Emb A (T N)) (h : ∀ l, levelImage hA u l = levelImage hA v l) :
      avg u = avg v := by
    obtain ⟨σ, _, hσ⟩ := sameLevels_transitive hA u v h
    rw [← hσ]
    change (∑ τ : G, (χ (τ.comp u) : ℝ)) / q =
      (∑ τ : G, (χ (τ.comp (σ.comp u)) : ℝ)) / q
    congr 1
    exact ((rightComposeEquiv σ).sum_comp (fun τ : G => (χ (τ.comp u) : ℝ))).symm
  choose realize hrealize using (embedWithLevels hA (I := Fin N))
  let d (i : Level A ↪o Fin N) := unitBin k (avg (realize i)) (avg_le_one _)
  obtain ⟨j, hj⟩ := hN d
  obtain ⟨g₀, hg₀⟩ := embedWithLevels hB j
  let copies (σ : G) : Emb B (T N) := σ.comp g₀
  let s := Finset.univ.image copies
  have hs (σ : G) (_ : σ ∈ Finset.univ) : copies σ ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let p (g : Emb B (T N)) : ℝ := ∑ σ : G with copies σ = g, 1 / q
  have hp (f : Emb A B) : ∑ g ∈ s, p g * (χ (g.comp f) : ℝ) = avg (g₀.comp f) := by
    calc
      (∑ g ∈ s, p g * (χ (g.comp f) : ℝ)) =
          ∑ σ : G, (1 / q) * (χ ((copies σ).comp f) : ℝ) :=
        sum_weighted_fibers Finset.univ s copies hs (fun _ => 1 / q) _
      _ = avg (g₀.comp f) := by
        unfold avg
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro σ _
        change (1 / q) * (χ ((σ.comp g₀).comp f) : ℝ) =
          (χ (σ.comp (g₀.comp f)) : ℝ) / q
        rw [one_div, mul_comm, div_eq_mul_inv]
        rfl
  refine ⟨s, p, fun g => Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one hq.le, ?_, ?_, ?_⟩
  · intro g hg
    have he : (Finset.univ.filter fun σ : G => copies σ = g) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact hg ((Finset.mem_filter.mp hσ).2 ▸ hs σ (Finset.mem_univ _))
    simp [p, he]
  · have hh := sum_weighted_fibers Finset.univ s copies hs (fun _ => 1 / q) (fun _ => 1)
    simpa [p, q, div_self hq.ne'] using hh
  · intro f f'
    have hlevel (f : Emb A B) (l : Level A) :
        levelImage hA (g₀.comp f) l = ((levelMap hA hB f).trans j) l := by
      change treeLevels _ (levelMap hA (goodTree _) (g₀.comp f) l) =
        j (levelMap hA hB f l)
      rw [levelMap_comp]
      exact hg₀ _
    have havg (f : Emb A B) : avg (g₀.comp f) = avg (realize ((levelMap hA hB f).trans j)) :=
      avg_eq _ _ (fun l => (hlevel f l).trans (hrealize _ l).symm)
    rw [hp, hp, havg, havg]
    exact abs_sub_lt_of_same_bin k hkpos hkε (avg_nonneg _) (avg_le_one _)
      (avg_nonneg _) (avg_le_one _) (hj (levelMap hA hB f) (levelMap hA hB f'))

end TwoTrees
