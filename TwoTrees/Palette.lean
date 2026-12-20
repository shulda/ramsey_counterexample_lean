import TwoTrees.Words
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace TwoTrees

variable {n m : ℕ}

def Suffix (k : ℕ) (x y : Word (Fin n)) : Prop :=
  ∀ j : Fin n, k ≤ j.val → (j ∈ y ↔ j ∈ x)

theorem suffix_self (k : ℕ) (x : Word (Fin n)) : Suffix k x x :=
  fun _ _ => Iff.rfl

theorem suffix_mono {k l : ℕ} (h : k ≤ l) {x y : Word (Fin n)} :
    Suffix k x y → Suffix l x y :=
  fun hs j hj => hs j (h.trans hj)

theorem suffix_flip_of_ne {i j : Fin n} (h : j ≠ i) (x : Word (Fin n)) :
    j ∈ flip i x ↔ j ∈ x := by
  simp [flip, Finset.mem_symmDiff, h]

theorem suffix_flip_disjoint (i : Fin n) (x y : Word (Fin n)) :
    Suffix i.val x y → ¬ Suffix i.val (flip i x) y := by
  intro hx hx'
  exact (flip_split .red i x).1 ((hx i le_rfl).symm.trans (hx' i le_rfl))

theorem suffix_succ_iff (i : Fin n) (x y : Word (Fin n)) :
    Suffix (i.val + 1) x y ↔ Suffix i.val x y ∨ Suffix i.val (flip i x) y := by
  constructor
  · intro hs
    by_cases h : i ∈ y ↔ i ∈ x
    · left
      intro j hj
      by_cases e : j = i
      · simpa [e] using h
      · exact hs j (by
          have hv : j.val ≠ i.val := fun eq => e (Fin.ext eq)
          omega)
    · right
      intro j hj
      by_cases e : j = i
      · subst j
        have hn := (flip_split .red i x).1
        tauto
      · rw [suffix_flip_of_ne e]
        apply hs j
        have hv : j.val ≠ i.val := fun eq => e (Fin.ext eq)
        omega
  · rintro (h | h)
    · exact suffix_mono (Nat.le_succ _) h
    · intro j hj
      have e : j ≠ i := by
        rintro rfl
        omega
      exact (h j (by omega)).trans (suffix_flip_of_ne e x)

noncomputable def palette (c : Word (Fin n) → Word (Fin n) → ZMod m)
    (k : ℕ) (x : Word (Fin n)) : Finset (ZMod m) := by
  classical
  exact (Finset.univ.filter (Suffix k x)).image (c x)

theorem mem_palette {c : Word (Fin n) → Word (Fin n) → ZMod m}
    {k : ℕ} {x : Word (Fin n)} {a : ZMod m} :
    a ∈ palette c k x ↔ ∃ y, Suffix k x y ∧ c x y = a := by
  classical
  simp [palette, Finset.mem_image]

theorem palette_mono (c : Word (Fin n) → Word (Fin n) → ZMod m)
    {k l : ℕ} (h : k ≤ l) (x : Word (Fin n)) :
    palette c k x ⊆ palette c l x := by
  intro a ha
  obtain ⟨y, hy, hya⟩ := mem_palette.mp ha
  exact mem_palette.mpr ⟨y, suffix_mono h hy, hya⟩

theorem palette_zero (c : Word (Fin n) → Word (Fin n) → ZMod m) (x : Word (Fin n)) :
    palette c 0 x = {c x x} := by
  ext a
  rw [mem_palette, Finset.mem_singleton]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : y = x := Finset.ext fun j => hy j (Nat.zero_le _)
    rw [e]
  · rintro rfl
    exact ⟨x, suffix_self 0 x, rfl⟩

theorem mem_palette_top {c : Word (Fin n) → Word (Fin n) → ZMod m}
    {x : Word (Fin n)} {a : ZMod m} :
    a ∈ palette c n x ↔ ∃ y, c x y = a := by
  rw [mem_palette]
  constructor
  · rintro ⟨y, _, h⟩
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact ⟨y, fun j hj => (Nat.not_le_of_lt j.isLt hj).elim, h⟩

def Rectangle (c : Word (Fin n) → Word (Fin n) → ZMod m) : Prop :=
  ∀ (i : Fin n) (x : Word (Fin n)), ∃ δ : ZMod m, (δ = 1 ∨ δ = -1) ∧
    ∀ y, Suffix i.val x y → ∀ z, Suffix i.val (flip i x) z →
      (c x z - c x y) - (c (flip i x) z - c (flip i x) y) = δ

private theorem full_of_add_closed [NeZero m] {s : Finset (ZMod m)} {δ : ZMod m}
    (hδ : δ = 1 ∨ δ = -1) (hs : s.Nonempty)
    (hstep : ∀ a ∈ s, a + δ ∈ s) (b : ZMod m) : b ∈ s := by
  obtain ⟨a, ha⟩ := hs
  have iter (k : ℕ) : a + (k : ZMod m) * δ ∈ s := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
        simpa [Nat.cast_succ, add_mul, add_assoc] using hstep _ ih
  rcases hδ with rfl | rfl
  · simpa [ZMod.natCast_zmod_val] using iter (b - a).val
  · simpa [ZMod.natCast_zmod_val] using iter (a - b).val

theorem gainPair [NeZero m] {c : Word (Fin n) → Word (Fin n) → ZMod m}
    (hc : Rectangle c) (hproper : ∀ x, ∃ d : ZMod m, d ∉ palette c n x)
    (i : Fin n) (x : Word (Fin n)) :
    (palette c i.val x).card < (palette c (i.val + 1) x).card ∨
    (palette c i.val (flip i x)).card < (palette c (i.val + 1) (flip i x)).card := by
  by_contra! hgain
  have hp := palette_mono c (Nat.le_succ i.val)
  have heq := Finset.eq_of_subset_of_card_le (hp x) hgain.1
  have heq' := Finset.eq_of_subset_of_card_le (hp (flip i x)) hgain.2
  obtain ⟨δ, hδ, hrect⟩ := hc i x
  have hstep (a : ZMod m) (ha : a ∈ palette c i.val x) :
      a + δ ∈ palette c i.val x := by
    obtain ⟨y, hy, rfl⟩ := mem_palette.mp ha
    have hy' : Suffix (i.val + 1) (flip i x) y := by
      apply (suffix_succ_iff i (flip i x) y).mpr
      exact Or.inr (by rwa [flip_involutive])
    have ha' : c (flip i x) y ∈ palette c i.val (flip i x) := by
      rw [heq']
      exact mem_palette.mpr ⟨y, hy', rfl⟩
    obtain ⟨z, hz, hz_eq⟩ := mem_palette.mp ha'
    rw [heq]
    refine mem_palette.mpr ⟨z, (suffix_succ_iff i x z).mpr (Or.inr hz), ?_⟩
    have h := hrect y hy z hz
    rw [hz_eq, sub_self, sub_zero, sub_eq_iff_eq_add] at h
    simpa [add_comm] using h
  have hs : (palette c i.val x).Nonempty :=
    ⟨c x x, mem_palette.mpr ⟨x, suffix_self _ _, rfl⟩⟩
  obtain ⟨d, hd⟩ := hproper x
  exact hd (palette_mono c (Nat.le_of_lt i.isLt) x (full_of_add_closed hδ hs hstep d))

private noncomputable def paletteSum
    (c : Word (Fin n) → Word (Fin n) → ZMod m) (k : ℕ) : ℕ :=
  ∑ x, (palette c k x).card

private theorem paletteSum_succ [NeZero m] {c : Word (Fin n) → Word (Fin n) → ZMod m}
    (hc : Rectangle c) (hproper : ∀ x, ∃ d : ZMod m, d ∉ palette c n x) (i : Fin n) :
    paletteSum c i.val + paletteSum c i.val + Fintype.card (Word (Fin n)) ≤
      paletteSum c (i.val + 1) + paletteSum c (i.val + 1) := by
  have pointwise (x : Word (Fin n)) :
      (palette c i.val x).card + (palette c i.val (flip i x)).card + 1 ≤
        (palette c (i.val + 1) x).card + (palette c (i.val + 1) (flip i x)).card := by
    have h : (palette c i.val x).card ≤ (palette c (i.val + 1) x).card :=
      Finset.card_le_card (palette_mono c (Nat.le_succ i.val) x)
    have h' : (palette c i.val (flip i x)).card ≤
        (palette c (i.val + 1) (flip i x)).card :=
      Finset.card_le_card (palette_mono c (Nat.le_succ i.val) (flip i x))
    rcases gainPair hc hproper i x with hgain | hgain <;> omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Word (Fin n))))
    (fun x _ => pointwise x)
  let e : Word (Fin n) ≃ Word (Fin n) := (flip_involutive i).toPerm (flip i)
  have hreindex (k : ℕ) :
      (∑ x : Word (Fin n), (palette c k (flip i x)).card) = paletteSum c k :=
    e.sum_comp (fun x => (palette c k x).card)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, hreindex] at hsum
  exact hsum

theorem fullRow (m : ℕ) (hm : 2 ≤ m)
    {c : Word (Fin (2 * m - 3)) → Word (Fin (2 * m - 3)) → ZMod m}
    (hc : Rectangle c) : ∃ x, ∀ d : ZMod m, ∃ y, c x y = d := by
  classical
  have : NeZero m := ⟨by omega⟩
  let n := 2 * m - 3
  let w := Fintype.card (Word (Fin n))
  have : Nonempty (Word (Fin n)) := ⟨∅⟩
  have hw : 0 < w := Fintype.card_pos
  by_contra! h
  have hproper (x : Word (Fin n)) : ∃ d : ZMod m, d ∉ palette c n x := by
    obtain ⟨d, hd⟩ := h x
    exact ⟨d, fun hh => by
      obtain ⟨y, hy⟩ := mem_palette_top.mp hh
      exact hd y hy⟩
  have lower (k : ℕ) (hk : k ≤ n) : (k + 2) * w ≤ paletteSum c k + paletteSum c k := by
    induction k with
    | zero =>
        have hs : paletteSum c 0 = w := by simp [paletteSum, palette_zero, w, n]
        simp [hs, two_mul]
    | succ k ih =>
        have hi := paletteSum_succ hc hproper (⟨k, by omega⟩ : Fin n)
        have hj := ih (by omega)
        have he : (k + 1 + 2) * w = (k + 2) * w + w := by
          rw [show k + 1 + 2 = k + 2 + 1 by omega, Nat.add_mul, one_mul]
        rw [he]
        exact (Nat.add_le_add_right hj w).trans hi
  have card_bound (x : Word (Fin n)) : (palette c n x).card ≤ m - 1 := by
    obtain ⟨d, hd⟩ := hproper x
    have hs : palette c n x ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun he => hd (he ▸ Finset.mem_univ d)⟩
    have hh := Finset.card_lt_card hs
    rw [Finset.card_univ, ZMod.card] at hh
    omega
  have upper : paletteSum c n ≤ (m - 1) * w := by
    calc
      paletteSum c n ≤ ∑ _x : Word (Fin n), (m - 1) :=
        Finset.sum_le_sum (fun x _ => card_bound x)
      _ = (m - 1) * w := by simp [w, Nat.mul_comm]
  have htotal : (n + 2) * w ≤ ((m - 1) + (m - 1)) * w := by
    rw [Nat.add_mul (m - 1) (m - 1) w]
    exact (lower n le_rfl).trans (Nat.add_le_add upper upper)
  have := Nat.le_of_mul_le_mul_right htotal hw
  dsimp [n] at this
  omega

end TwoTrees
