import TwoTrees.Levels
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff

namespace TwoTrees
universe u v
inductive Side | red | blue deriving DecidableEq, Fintype
abbrev Word (I : Type u) := Finset I
abbrev Leaf (I : Type u) := Side × Word I
def sideLT {I : Type u} [LT I] (c : Side) (i j : I) : Prop :=
  match c with | .red => i < j | .blue => j < i

variable {I : Type u} [LinearOrder I]
def SplitAt (c : Side) (x y : Word I) (i : I) : Prop :=
  (¬ (i ∈ x ↔ i ∈ y)) ∧ ∀ j, sideLT c j i → (j ∈ x ↔ j ∈ y)

theorem sideLT_trans {c : Side} {i j k : I} :
    sideLT c i j → sideLT c j k → sideLT c i k := by
  cases c <;> simp only [sideLT] <;> exact fun h g => lt_trans (by assumption) (by assumption)

theorem sideLT_trichotomy (c : Side) (i j : I) :
    sideLT c i j ∨ i = j ∨ sideLT c j i := by
  cases c <;> simp only [sideLT]
  · exact lt_trichotomy i j
  · rcases lt_trichotomy i j with h|h|h <;> tauto

namespace SplitAt
variable {c : Side} {x y z : Word I} {i j : I}
theorem symm (h : SplitAt c x y i) : SplitAt c y x i :=
  ⟨fun k => h.1 k.symm, fun t ht => (h.2 t ht).symm⟩
theorem ne (h : SplitAt c x y i) : x ≠ y := by
  rintro rfl
  exact h.1 Iff.rfl
theorem unique (h : SplitAt c x y i) (g : SplitAt c x y j) : i = j := by
  rcases sideLT_trichotomy c i j with k|k|k
  · exact False.elim (h.1 (g.2 i k))
  · exact k
  · exact False.elim (g.1 (h.2 j k))
theorem chain (h : SplitAt c x y i) (g : SplitAt c y z j)
    (k : sideLT c i j) : SplitAt c x z i := by
  refine ⟨fun hz => h.1 (hz.trans (g.2 i k).symm), ?_⟩
  intro t ht
  exact (h.2 t ht).trans (g.2 t (sideLT_trans ht k))
theorem later (h : SplitAt c x y i) (g : SplitAt c y z i)
    (k : SplitAt c x z j) : sideLT c i j := by
  rcases sideLT_trichotomy c i j with l|l|l
  · exact l
  · subst j
    exfalso
    exact k.1 (by have := h.1; have := g.1; tauto)
  · exact False.elim (k.1 ((h.2 j l).trans (g.2 j l)))
end SplitAt

theorem split_exists (c : Side) {x y : Word I} (h : x ≠ y) : ∃ i, SplitAt c x y i := by
  classical
  let s := symmDiff x y
  have hs : s.Nonempty := by
    by_contra hn
    apply h
    ext i
    have hm : i ∉ s := fun hi => hn ⟨i,hi⟩
    simp [s, Finset.mem_symmDiff] at hm
    tauto
  have mm (i : I) : i ∈ s ↔ ¬ (i ∈ x ↔ i ∈ y) := by
    simp only [s, Finset.mem_symmDiff]
    tauto
  cases c
  · refine ⟨s.min' hs, (mm _).mp (Finset.min'_mem _ _), ?_⟩
    intro j hj
    by_contra h'
    exact (not_lt_of_ge (Finset.min'_le s j ((mm _).mpr h'))) hj
  · refine ⟨s.max' hs, (mm _).mp (Finset.max'_mem _ _), ?_⟩
    intro j hj
    by_contra h'
    exact (not_lt_of_ge (Finset.le_max' s j ((mm _).mpr h'))) hj

def flip (i : I) (x : Word I) : Word I := symmDiff x {i}
theorem flip_split (c : Side) (i : I) (x : Word I) : SplitAt c x (flip i x) i := by
  constructor
  · simp [flip, Finset.mem_symmDiff]
  · intro j hj
    have hn : j ≠ i := by rintro rfl; cases c <;> exact (lt_irrefl _) hj
    simp [flip, Finset.mem_symmDiff, hn]

theorem flip_involutive (i : I) : Function.Involutive (flip i) := by
  intro x
  ext j
  by_cases h : j = i <;> simp [flip, h]

def tree (I : Type u) [LinearOrder I] : Rel (Leaf I) where
  red a := a.1 = .red
  cmp a b c d := a.1 = b.1 ∧ c.1 = d.1 ∧
    ∃ i j, SplitAt a.1 a.2 b.2 i ∧ SplitAt c.1 c.2 d.2 j ∧ i ≤ j

abbrev T (n : ℕ) := tree (Fin n)

theorem side_eq_iff (a b : Side) : (a = .red ↔ b = .red) ↔ a = b := by
  cases a <;> cases b <;> simp

theorem tree_valid_iff {a b : Leaf I} :
    Valid (tree I) a b ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  simp only [Valid, tree, side_eq_iff, ne_eq, Prod.mk.injEq]
  tauto

noncomputable def split (p : Pair (tree I)) : I :=
  Classical.choose (split_exists p.val.1.1 (tree_valid_iff.mp p.property).2)
theorem split_spec (p : Pair (tree I)) :
    SplitAt p.val.1.1 p.val.1.2 p.val.2.2 (split p) :=
  Classical.choose_spec (split_exists _ (tree_valid_iff.mp p.property).2)

theorem tree_cmp_iff (p q : Pair (tree I)) :
    compare (tree I) p.val q.val ↔ split p ≤ split q := by
  change (_ ∧ _ ∧ ∃ i j, _ ∧ _ ∧ i ≤ j) ↔ _
  constructor
  · rintro ⟨_,_,i,j,hi,hj,h⟩
    rwa [← (split_spec p).unique hi, ← (split_spec q).unique hj] at h
  · intro h
    exact ⟨(tree_valid_iff.mp p.property).1,(tree_valid_iff.mp q.property).1,
      split p,split q,split_spec p,split_spec q,h⟩

theorem tree_cmp_of_splits {a b c d : Leaf I} {i j : I}
    (hab : a.1 = b.1) (hcd : c.1 = d.1)
    (hi : SplitAt a.1 a.2 b.2 i) (hj : SplitAt c.1 c.2 d.2 j) :
    (tree I).cmp a b c d ↔ i ≤ j := by
  constructor
  · rintro ⟨_,_,s,t,hs,ht,h⟩
    rwa [← hi.unique hs, ← hj.unique ht] at h
  · intro h
    exact ⟨hab,hcd,i,j,hi,hj,h⟩

theorem split_triple {c : Side} {x y z : Word I} {i j k : I}
    (h : SplitAt c x y i) (g : SplitAt c x z j) (f : SplitAt c y z k) :
    (i = j ∧ sideLT c i k) ∨ (j = k ∧ sideLT c j i) ∨
      (k = i ∧ sideLT c k j) := by
  rcases sideLT_trichotomy c i j with l|l|l
  · have eq := (h.symm.chain g l).unique f
    exact Or.inr (Or.inr ⟨eq.symm, eq ▸ l⟩)
  · subst j
    exact Or.inl ⟨rfl,h.symm.later g f⟩
  · have eq := (g.symm.chain h l).symm.unique f
    exact Or.inr (Or.inl ⟨eq, l⟩)

set_option maxHeartbeats 1000000 in
theorem goodTree (I : Type u) [LinearOrder I] : Good (tree I) := by
  classical
  constructor
  · intro a b c d h
    obtain ⟨hab,hcd,i,j,hi,hj,_⟩ := h
    exact ⟨tree_valid_iff.mpr ⟨hab,hi.ne⟩,tree_valid_iff.mpr ⟨hcd,hj.ne⟩⟩
  · intro a b c d
    constructor <;> intro h
    · obtain ⟨hab,hcd,i,j,hi,hj,h⟩ := h
      exact ⟨hab.symm,hcd,i,j,hab ▸ hi.symm,hj,h⟩
    · obtain ⟨hab,hcd,i,j,hi,hj,h⟩ := h
      exact ⟨hab.symm,hcd,i,j,hab ▸ hi.symm,hj,h⟩
  · intro a b c d
    constructor <;> intro h
    · obtain ⟨hab,hcd,i,j,hi,hj,h⟩ := h
      exact ⟨hab,hcd.symm,i,j,hi,hcd ▸ hj.symm,h⟩
    · obtain ⟨hab,hcd,i,j,hi,hj,h⟩ := h
      exact ⟨hab,hcd.symm,i,j,hi,hcd ▸ hj.symm,h⟩
  · intro a b h
    obtain ⟨hs,hn⟩ := tree_valid_iff.mp h
    obtain ⟨i,hi⟩ := split_exists a.1 hn
    exact ⟨hs,hs,i,i,hi,hi,le_rfl⟩
  · intro a b c d e f h g
    obtain ⟨hab,hcd,i,j,hi,hj,h⟩ := h
    obtain ⟨_,hef,s,t,hs,ht,g⟩ := g
    rw [hj.unique hs] at h
    exact ⟨hab,hef,i,t,hi,ht,h.trans g⟩
  · intro a b c d hab hcd
    obtain ⟨hs,hn⟩ := tree_valid_iff.mp hab
    obtain ⟨ht,hm⟩ := tree_valid_iff.mp hcd
    obtain ⟨i,hi⟩ := split_exists a.1 hn
    obtain ⟨j,hj⟩ := split_exists c.1 hm
    exact (le_total i j).imp (fun h => ⟨hs,ht,i,j,hi,hj,h⟩) (fun h => ⟨ht,hs,j,i,hj,hi,h⟩)
  · intro a b c hab hac hbc hr
    obtain ⟨as,ans⟩ := tree_valid_iff.mp hab
    obtain ⟨cs,cns⟩ := tree_valid_iff.mp hac
    have bs := as.symm.trans cs
    have bn : b.2 ≠ c.2 := fun h => hbc (Prod.ext bs h)
    obtain ⟨i,hi⟩ := split_exists a.1 ans
    obtain ⟨j,hj⟩ := split_exists a.1 cns
    obtain ⟨k,hk⟩ := split_exists a.1 bn
    have hk' : SplitAt b.1 b.2 c.2 k := as ▸ hk
    have h := split_triple hi hj hk
    change a.1 = .red at hr
    simp only [hr,sideLT] at h
    simp only [TwoMin,tied,before,compare,
      tree_cmp_of_splits as cs hi hj, tree_cmp_of_splits cs as hj hi,
      tree_cmp_of_splits as bs hi hk', tree_cmp_of_splits bs as hk' hi,
      tree_cmp_of_splits cs bs hj hk', tree_cmp_of_splits bs cs hk' hj]
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> simp_all [h.le, h.not_ge]
  · intro a b c hab hac hbc hr
    obtain ⟨as,ans⟩ := tree_valid_iff.mp hab
    obtain ⟨cs,cns⟩ := tree_valid_iff.mp hac
    have bs := as.symm.trans cs
    have bn : b.2 ≠ c.2 := fun h => hbc (Prod.ext bs h)
    obtain ⟨i,hi⟩ := split_exists a.1 ans
    obtain ⟨j,hj⟩ := split_exists a.1 cns
    obtain ⟨k,hk⟩ := split_exists a.1 bn
    have hk' : SplitAt b.1 b.2 c.2 k := as ▸ hk
    have h := split_triple hi hj hk
    have hb : a.1 = .blue := by cases h' : a.1 <;> simp_all [tree]
    simp only [hb,sideLT] at h
    simp only [TwoMax,tied,before,compare,tree_cmp_of_splits as cs hi hj,
      tree_cmp_of_splits cs as hj hi, tree_cmp_of_splits as bs hi hk',
      tree_cmp_of_splits bs as hk' hi, tree_cmp_of_splits cs bs hj hk',
      tree_cmp_of_splits bs cs hk' hj]
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> simp_all [h.le, h.not_ge]

noncomputable def splitLevel (l : Level (tree I)) : I := split (repr l)

theorem splitLevel_le_iff (l k : Level (tree I)) :
    splitLevel l ≤ splitLevel k ↔ l ≤ k := by
  unfold splitLevel
  rw [← tree_cmp_iff, ← level_le_iff (goodTree I), level_repr, level_repr]

@[simp] theorem splitLevel_level (p : Pair (tree I)) : splitLevel (level p) = split p := by
  apply le_antisymm
  · change split (repr (level p)) ≤ split p
    rw [← tree_cmp_iff, ← level_le_iff (goodTree I), level_repr]
  · change split p ≤ split (repr (level p))
    rw [← tree_cmp_iff, ← level_le_iff (goodTree I), level_repr]

noncomputable def treeLevels (I : Type u) [LinearOrder I] :
    Level (tree I) ≃o I := by
  let e : Level (tree I) ↪o I := OrderEmbedding.ofMapLEIff splitLevel splitLevel_le_iff
  apply OrderIso.ofSurjective e
  intro i
  let p : Pair (tree I) := ⟨((.red,∅),(.red, {i})), tree_valid_iff.mpr ⟨rfl, by simp⟩⟩
  refine ⟨level p, ?_⟩
  change splitLevel (level p) = i
  rw [splitLevel_level]
  exact (split_spec p).unique (by
    change SplitAt .red ∅ {i} i
    constructor
    · simp
    · intro j hj
      have hn : j ≠ i := ne_of_lt hj
      simp [hn])

noncomputable def levelImage {V : Type v} {A : Rel V} (hA : Good A) (f : Emb A (tree I)) :
    Level A ↪o I :=
  (levelMap hA (goodTree I) f).trans (treeLevels I).toOrderEmbedding

@[simp] theorem levelImage_apply {V : Type v} {A : Rel V} (hA : Good A) (f : Emb A (tree I))
    (p : Pair A) : levelImage hA f (level p) = split (f.mapPair p) := by
  change splitLevel (levelMap hA (goodTree I) f (level p)) = _
  rw [levelMap_apply,splitLevel_level]

end TwoTrees
