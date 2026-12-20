import TwoTrees.Palette

open scoped BigOperators

namespace TwoTrees

variable {n N : ℕ}

def imageWord (f : Emb (T n) (T N)) (c : Side) (x : Word (Fin n)) :
    Word (Fin N) := (f (c, x)).2

abbrev redWord (f : Emb (T n) (T N)) := imageWord f .red
abbrev blueWord (f : Emb (T n) (T N)) := imageWord f .blue

theorem image_side (f : Emb (T n) (T N)) (c : Side) (x : Word (Fin n)) :
    (f (c, x)).1 = c :=
  (side_eq_iff _ _).mp (f.red_iff (c, x))

noncomputable def imagePosition (f : Emb (T n) (T N)) : Fin n ↪o Fin N :=
  (treeLevels (Fin n)).symm.toOrderEmbedding.trans (levelImage (goodTree (Fin n)) f)

theorem image_split (f : Emb (T n) (T N)) {c : Side} {x y : Word (Fin n)} {i : Fin n}
    (hi : SplitAt c x y i) : SplitAt c (imageWord f c x) (imageWord f c y) (imagePosition f i) := by
  let p : Pair (T n) := ⟨((c, x), (c, y)), tree_valid_iff.mpr ⟨rfl, hi.ne⟩⟩
  have hp : split p = i := (split_spec p).unique hi
  have hl : treeLevels (Fin n) (level p) = i := by
    change splitLevel (level p) = i
    rw [splitLevel_level, hp]
  have hpos : imagePosition f i = split (f.mapPair p) := by
    change levelImage (goodTree (Fin n)) f ((treeLevels (Fin n)).symm i) = _
    rw [← hl, OrderIso.symm_apply_apply, levelImage_apply]
  have h := split_spec (f.mapPair p)
  change SplitAt (f (c, x)).1 (imageWord f c x) (imageWord f c y) (split (f.mapPair p)) at h
  rwa [image_side, ← hpos] at h

theorem suffix_blue_split (i : Fin n) {x y z : Word (Fin n)}
    (hy : Suffix i.val x y) (hz : Suffix i.val (flip i x) z) : SplitAt .blue y z i := by
  refine ⟨?_, ?_⟩
  · intro h
    exact (flip_split .blue i x).1
      ((hy i le_rfl).symm.trans (h.trans (hz i le_rfl)))
  · intro j hj
    change i < j at hj
    exact (hy j hj.le).trans (((flip_split .blue i x).2 j hj).trans (hz j hj.le).symm)

def wordBit (m : ℕ) (j : Fin N) (x : Word (Fin N)) : ZMod m :=
  if j ∈ x then 1 else 0

def colour (m : ℕ) (u v : Word (Fin N)) : ZMod m :=
  ∑ j : Fin N, wordBit m j u * wordBit m j v

def pullbackColour (m : ℕ) (f : Emb (T n) (T N)) (x y : Word (Fin n)) : ZMod m :=
  colour m (redWord f x) (blueWord f y)

private theorem wordBit_congr (m : ℕ) {j : Fin N} {x y : Word (Fin N)}
    (h : j ∈ x ↔ j ∈ y) : wordBit m j x = wordBit m j y := by
  simp only [wordBit, h]

private theorem wordBit_sub_sign (m : ℕ) {j : Fin N} {x y : Word (Fin N)}
    (h : ¬ (j ∈ x ↔ j ∈ y)) :
    wordBit m j x - wordBit m j y = 1 ∨ wordBit m j x - wordBit m j y = -1 := by
  by_cases hx : j ∈ x <;> by_cases hy : j ∈ y <;> simp_all [wordBit]

theorem pullback_rectangle (m : ℕ) (f : Emb (T n) (T N)) : Rectangle (pullbackColour m f) := by
  intro i x
  let x' := flip i x
  let s := imagePosition f i
  have hu : SplitAt .red (redWord f x) (redWord f x') s :=
    image_split f (flip_split .red i x)
  have hv : SplitAt .blue (blueWord f x) (blueWord f x') s :=
    image_split f (flip_split .blue i x)
  let a := wordBit m s (redWord f x) - wordBit m s (redWord f x')
  let b := wordBit m s (blueWord f x') - wordBit m s (blueWord f x)
  refine ⟨a * b, ?_, ?_⟩
  · have ha : a = 1 ∨ a = -1 := wordBit_sub_sign m hu.1
    have hb : b = 1 ∨ b = -1 := wordBit_sub_sign m hv.symm.1
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  · intro y hy z hz
    have hyz : SplitAt .blue (blueWord f y) (blueWord f z) s :=
      image_split f (suffix_blue_split i hy hz)
    have hyx : s ∈ blueWord f y ↔ s ∈ blueWord f x := by
      have hyx' := (image_split f (suffix_blue_split i hy (suffix_self i.val x'))).1
      have hv' := hv.1
      tauto
    have hzx : s ∈ blueWord f z ↔ s ∈ blueWord f x' := by
      have hzx' := (image_split f (suffix_blue_split i (suffix_self i.val x) hz)).1
      have hv' := hv.1
      tauto
    calc
      (pullbackColour m f x z - pullbackColour m f x y) -
          (pullbackColour m f x' z - pullbackColour m f x' y) =
          ∑ j : Fin N, (wordBit m j (redWord f x) - wordBit m j (redWord f x')) *
            (wordBit m j (blueWord f z) - wordBit m j (blueWord f y)) := by
          simp only [pullbackColour, colour, sub_mul, mul_sub, Finset.sum_sub_distrib]
          ring
      _ = a * b := by
        rw [Finset.sum_eq_single s]
        · rw [wordBit_congr m hzx, wordBit_congr m hyx]
        · intro j _ hj
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · rw [wordBit_congr m (hu.2 j hlt), sub_self, zero_mul]
          · rw [wordBit_congr m (hyz.2 j hgt), sub_self, mul_zero]
        · intro hs
          exact (hs (Finset.mem_univ s)).elim

theorem allColoursOneRow (m : ℕ) (hm : 2 ≤ m)
    (f : Emb (T (2 * m - 3)) (T N)) :
    ∃ x, ∀ d : ZMod m, ∃ y, colour m (redWord f x) (blueWord f y) = d :=
  fullRow m hm (pullback_rectangle m f)

end TwoTrees
