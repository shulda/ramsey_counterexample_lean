import TwoTrees.AlgebraicClosure
import TwoTrees.Expansion

open FirstOrder

namespace TwoTrees

universe u v w

inductive SwapSym : ℕ → Type
  | same : SwapSym 2
  | le : SwapSym 4
  | lt : SwapSym 4

def SwapLang : Language := ⟨fun _ => Empty, SwapSym⟩
instance : SwapLang.IsRelational := fun _ => ⟨Empty.elim⟩

structure SwapRel (V : Type u) where
  same : V → V → Prop
  le : V → V → V → V → Prop
  lt : V → V → V → V → Prop

structure SwapEmb {V : Type u} {W : Type v} (A : SwapRel V) (B : SwapRel W)
    extends V ↪ W where
  same_iff : ∀ a b, B.same (toFun a) (toFun b) ↔ A.same a b
  le_iff : ∀ a b c d, B.le (toFun a) (toFun b) (toFun c) (toFun d) ↔ A.le a b c d
  lt_iff : ∀ a b c d, B.lt (toFun a) (toFun b) (toFun c) (toFun d) ↔ A.lt a b c d

namespace SwapEmb

variable {V : Type u} {W : Type v} {X : Type w}
  {A : SwapRel V} {B : SwapRel W} {C : SwapRel X}

instance : CoeFun (SwapEmb A B) (fun _ => V → W) := ⟨fun f => f.toFun⟩

@[ext] theorem ext {f g : SwapEmb A B} (h : ∀ a, f a = g a) : f = g := by
  cases f
  cases g
  congr
  exact Function.Embedding.ext h

def id (A : SwapRel V) : SwapEmb A A where
  toEmbedding := Function.Embedding.refl V
  same_iff _ _ := Iff.rfl
  le_iff _ _ _ _ := Iff.rfl
  lt_iff _ _ _ _ := Iff.rfl

def comp (g : SwapEmb B C) (f : SwapEmb A B) : SwapEmb A C where
  toEmbedding := f.toEmbedding.trans g.toEmbedding
  same_iff a b := (g.same_iff (f a) (f b)).trans (f.same_iff _ _)
  le_iff a b c d := (g.le_iff (f a) (f b) (f c) (f d)).trans (f.le_iff _ _ _ _)
  lt_iff a b c d := (g.lt_iff (f a) (f b) (f c) (f d)).trans (f.lt_iff _ _ _ _)

@[simp] theorem comp_apply (g : SwapEmb B C) (f : SwapEmb A B) (a : V) :
    g.comp f a = g (f a) := rfl

end SwapEmb

namespace SwapRel

variable {V : Type u} {W : Type v}

def pull (B : SwapRel W) (f : V → W) : SwapRel V where
  same a b := B.same (f a) (f b)
  le a b c d := B.le (f a) (f b) (f c) (f d)
  lt a b c d := B.lt (f a) (f b) (f c) (f d)

def pullEmb (B : SwapRel W) (f : V ↪ W) : SwapEmb (B.pull f) B where
  toEmbedding := f
  same_iff _ _ := Iff.rfl
  le_iff _ _ _ _ := Iff.rfl
  lt_iff _ _ _ _ := Iff.rfl

def valid (B : SwapRel V) (a b : V) : Prop := a ≠ b ∧ B.same a b

def reduct (A : Rel V) : SwapRel V where
  same a b := A.red a ↔ A.red b
  le a b c d := Valid A a b ∧ Valid A c d ∧
    ((A.red a ∧ A.cmp a b c d) ∨ (¬ A.red a ∧ A.cmp c d a b))
  lt a b c d := Valid A a b ∧ Valid A c d ∧
    ((A.red a ∧ before A (a,b) (c,d)) ∨ (¬ A.red a ∧ before A (c,d) (a,b)))

def recoverNamed (B : SwapRel V) (red : V → Prop) : Rel V where
  red := red
  cmp a b c d := B.valid a b ∧ B.valid c d ∧
    ((red a ∧ B.le a b c d) ∨ (¬ red a ∧ ¬ B.lt a b c d))

@[simp] theorem recover_reduct (A : Rel V) (hA : Good A) :
    (reduct A).recoverNamed A.red = A := by
  have cmp (a b c d : V) :
      ((reduct A).recoverNamed A.red).cmp a b c d ↔ A.cmp a b c d := by
    change Valid A a b ∧ Valid A c d ∧
      ((A.red a ∧ (reduct A).le a b c d) ∨ (¬ A.red a ∧ ¬ (reduct A).lt a b c d)) ↔ _
    by_cases hab : Valid A a b
    · by_cases hcd : Valid A c d
      · have ht := hA.total a b c d hab hcd
        simp only [reduct, hab, hcd, before, compare, true_and]
        tauto
      · exact iff_of_false (fun h => hcd h.2.1) (fun h => hcd (hA.valid _ _ _ _ h).2)
    · exact iff_of_false (fun h => hab h.1) (fun h => hab (hA.valid _ _ _ _ h).1)
  have hc : ((reduct A).recoverNamed A.red).cmp = A.cmp := by
    funext a b c d
    exact propext (cmp a b c d)
  cases A
  exact congrArg (Rel.mk _) hc

theorem reduct_pull (A : Rel W) (f : V ↪ W) : reduct (TwoTrees.pull A f) = (reduct A).pull f := by
  unfold reduct pull
  congr 1 <;> (funext a b c d; simp [Valid, TwoTrees.pull, before, compare, f.injective.ne_iff])

end SwapRel

namespace Emb

variable {V : Type u} {W : Type v} {A : Rel V} {B : Rel W}

theorem toEmbedding_apply_swap (f : Emb A B) (a : V) :
    f.toEmbedding a = f a := rfl

def reduct (f : Emb A B) : SwapEmb (SwapRel.reduct A) (SwapRel.reduct B) where
  toEmbedding := f.toEmbedding
  same_iff a b := by
    change (B.red (f a) ↔ B.red (f b)) ↔ _
    simp only [SwapRel.reduct, f.red_iff]
  le_iff a b c d := by
    simp only [SwapRel.reduct, f.valid_iff, f.red_iff, f.cmp_iff]
  lt_iff a b c d := by
    simp only [SwapRel.reduct, before, compare, f.valid_iff, f.red_iff, f.cmp_iff]

end Emb

namespace SwapEmb

variable {V : Type u} {W : Type v} {A : SwapRel V} {B : SwapRel W}

theorem toEmbedding_apply (f : SwapEmb A B) (a : V) :
    f.toEmbedding a = f a := rfl

def recover (f : SwapEmb A B) {red : V → Prop} {red' : W → Prop}
    (h : ∀ a, red' (f a) ↔ red a) :
    Emb (A.recoverNamed red) (B.recoverNamed red') where
  toEmbedding := f.toEmbedding
  red_iff := h
  cmp_iff a b c d := by
    have hn (a b : V) : f a ≠ f b ↔ a ≠ b := f.toEmbedding.injective.ne_iff
    simp only [SwapRel.recoverNamed, SwapRel.valid, f.same_iff, f.le_iff,
      f.lt_iff, h, hn]

@[simp] theorem recover_apply (f : SwapEmb A B) {red : V → Prop} {red' : W → Prop}
    (h : ∀ a, red' (f a) ↔ red a) (a : V) : f.recover h a = f a := rfl

def named {A : Rel V} {B : Rel W} (f : SwapEmb (SwapRel.reduct A) (SwapRel.reduct B))
    (hA : Good A) (hB : Good B) (h : ∀ a, B.red (f a) ↔ A.red a) : Emb A B :=
  { toEmbedding := f.toEmbedding
    red_iff := h
    cmp_iff := by
      intro a b c d
      have hc := (f.recover h).cmp_iff a b c d
      change ((SwapRel.reduct B).recoverNamed B.red).cmp (f a) (f b) (f c) (f d) ↔
        ((SwapRel.reduct A).recoverNamed A.red).cmp a b c d at hc
      simpa only [SwapRel.recover_reduct A hA, SwapRel.recover_reduct B hB] using hc }

theorem sign {A : Rel V} {B : Rel W} (f : SwapEmb (SwapRel.reduct A) (SwapRel.reduct B)) :
    (∀ a, B.red (f a) ↔ A.red a) ∨ (∀ a, B.red (f a) ↔ ¬ A.red a) := by
  classical
  by_cases he : Nonempty V
  · obtain ⟨a⟩ := he
    by_cases hs : B.red (f a) ↔ A.red a
    · left
      intro b
      have hb : (B.red (f a) ↔ B.red (f b)) ↔ (A.red a ↔ A.red b) := f.same_iff a b
      tauto
    · right
      intro b
      have hb : (B.red (f a) ↔ B.red (f b)) ↔ (A.red a ↔ A.red b) := f.same_iff a b
      tauto
  · exact Or.inl (fun a => (he ⟨a⟩).elim)

end SwapEmb

def Side.other : Side → Side
  | .red => .blue
  | .blue => .red

@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

theorem Side.other_red (s : Side) : s.other = .red ↔ s ≠ .red := by cases s <;> simp [Side.other]

def sideSwap : Equiv.Perm Side := ⟨Side.other, Side.other, Side.other_other, Side.other_other⟩

def reflectLeaves {I : Type u} {J : Type v} (e : I ≃ J) : Leaf I ≃ Leaf J :=
  sideSwap.prodCongr (Equiv.finsetCongr e)

variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]

private theorem split_reflect (e : I ≃ J) (he : ∀ i j, e i ≤ e j ↔ j ≤ i)
    {s : Side} {x y : Word I} {i : I} (h : SplitAt s x y i) :
    SplitAt s.other (x.map e.toEmbedding) (y.map e.toEmbedding) (e i) := by
  have mem (k : I) (z : Word I) : e k ∈ z.map e.toEmbedding ↔ k ∈ z :=
    Finset.mem_map' e.toEmbedding
  constructor
  · simpa only [mem] using h.1
  · intro j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    have hl (a b : I) : e a < e b ↔ b < a := by
      simp only [lt_iff_le_not_ge, he]
    have hk : sideLT s k i := by
      cases s <;> simpa only [sideLT, Side.other, hl] using hj
    simpa only [mem] using h.2 k hk

def reverseNamed {V : Type w} (A : Rel V) : Rel V :=
  ⟨fun a => ¬ A.red a, fun a b c d => A.cmp c d a b⟩

theorem reverse_valid {V : Type w} (A : Rel V) (a b : V) :
    Valid (reverseNamed A) a b ↔ Valid A a b := by
  simp [Valid, reverseNamed, not_iff_not]

theorem reduct_reverse {V : Type w} (A : Rel V) :
    SwapRel.reduct (reverseNamed A) = SwapRel.reduct A := by
  classical
  have hs : (SwapRel.reduct (reverseNamed A)).same = (SwapRel.reduct A).same := by
    funext a b
    exact propext (not_iff_not)
  have hl : (SwapRel.reduct (reverseNamed A)).le = (SwapRel.reduct A).le := by
    funext a b c d
    apply propext
    simp only [SwapRel.reduct, Valid, reverseNamed, not_iff_not, not_not, or_comm]
  have ht : (SwapRel.reduct (reverseNamed A)).lt = (SwapRel.reduct A).lt := by
    funext a b c d
    apply propext
    simp only [SwapRel.reduct, Valid, before, compare, reverseNamed, not_iff_not, not_not, or_comm]
  exact (congrArg (fun s => SwapRel.mk s _ _) hs).trans
    ((congrArg (fun l => SwapRel.mk _ l _) hl).trans
      (congrArg (fun t => SwapRel.mk _ _ t) ht))

private theorem cmp_reflect (e : I ≃ J) (he : ∀ i j, e i ≤ e j ↔ j ≤ i)
    (a b c d : Leaf I) :
    (tree J).cmp (reflectLeaves e a) (reflectLeaves e b) (reflectLeaves e c) (reflectLeaves e d) ↔
      (tree I).cmp c d a b := by
  have forward (a b c d : Leaf I)
      (h : (tree I).cmp c d a b) :
      (tree J).cmp (reflectLeaves e a) (reflectLeaves e b) (reflectLeaves e c) (reflectLeaves e d) := by
    obtain ⟨hcd, hab, j, i, hj, hi, hji⟩ := h
    exact ⟨congrArg Side.other hab, congrArg Side.other hcd, e i, e j,
      split_reflect e he hi, split_reflect e he hj, (he _ _).mpr hji⟩
  have backward (a b c d : Leaf I)
      (h : (tree J).cmp (reflectLeaves e a) (reflectLeaves e b)
        (reflectLeaves e c) (reflectLeaves e d)) : (tree I).cmp c d a b := by
    obtain ⟨hab, hcd, i, j, hi, hj, hij⟩ := h
    have he' (i j : J) : e.symm i ≤ e.symm j ↔ j ≤ i := by
      obtain ⟨k, rfl⟩ := e.surjective i
      obtain ⟨l, rfl⟩ := e.surjective j
      simp only [Equiv.symm_apply_apply, he]
    have hmap (x : Word I) : (x.map e.toEmbedding).map e.symm.toEmbedding = x :=
      (Equiv.finsetCongr e).symm_apply_apply x
    have hi' := split_reflect e.symm he' hi
    have hj' := split_reflect e.symm he' hj
    change SplitAt a.1.other.other ((a.2.map e.toEmbedding).map e.symm.toEmbedding)
      ((b.2.map e.toEmbedding).map e.symm.toEmbedding) (e.symm i) at hi'
    change SplitAt c.1.other.other ((c.2.map e.toEmbedding).map e.symm.toEmbedding)
      ((d.2.map e.toEmbedding).map e.symm.toEmbedding) (e.symm j) at hj'
    simp only [Side.other_other, hmap] at hi' hj'
    exact ⟨sideSwap.injective hcd, sideSwap.injective hab, e.symm j, e.symm i,
      hj', hi', (he' _ _).mpr hij⟩
  exact ⟨backward a b c d, forward a b c d⟩

def reflectNamed (e : I ≃ J) (he : ∀ i j, e i ≤ e j ↔ j ≤ i) :
    Emb (reverseNamed (tree I)) (tree J) where
  toEmbedding := (reflectLeaves e).toEmbedding
  red_iff a := Side.other_red a.1
  cmp_iff := cmp_reflect e he

def reflectSwap (e : I ≃ J) (he : ∀ i j, e i ≤ e j ↔ j ≤ i) :
    SwapEmb (SwapRel.reduct (tree I)) (SwapRel.reduct (tree J)) :=
  { toEmbedding := (reflectLeaves e).toEmbedding
    same_iff a b := by
      change (SwapRel.reduct (tree J)).same (reflectLeaves e a) (reflectLeaves e b) ↔ _
      rw [← reduct_reverse (tree I)]
      exact (reflectNamed e he).reduct.same_iff a b
    le_iff a b c d := by
      change (SwapRel.reduct (tree J)).le (reflectLeaves e a) (reflectLeaves e b)
        (reflectLeaves e c) (reflectLeaves e d) ↔ _
      rw [← reduct_reverse (tree I)]
      exact (reflectNamed e he).reduct.le_iff a b c d
    lt_iff a b c d := by
      change (SwapRel.reduct (tree J)).lt (reflectLeaves e a) (reflectLeaves e b)
        (reflectLeaves e c) (reflectLeaves e d) ↔ _
      rw [← reduct_reverse (tree I)]
      exact (reflectNamed e he).reduct.lt_iff a b c d }

abbrev swapTree (I : Type u) [LinearOrder I] := SwapRel.reduct (tree I)

def rationalReflection : SwapEmb (swapTree ℚ) (swapTree ℚ) :=
  reflectSwap (Equiv.neg ℚ) (fun _ _ => neg_le_neg_iff)

def finiteReflection (n : ℕ) : SwapEmb (swapTree (Fin n)) (swapTree (Fin n)) :=
  reflectSwap Fin.revPerm (fun _ _ => Fin.rev_le_rev)

theorem rationalReflection_involutive : Function.Involutive rationalReflection := by
  intro a
  apply Prod.ext
  · exact Side.other_other a.1
  · change (a.2.map (Equiv.neg ℚ).toEmbedding).map (Equiv.neg ℚ).toEmbedding = a.2
    exact (Equiv.finsetCongr (Equiv.neg ℚ)).symm_apply_apply a.2

theorem finiteReflection_involutive (n : ℕ) : Function.Involutive (finiteReflection n) := by
  intro a
  apply Prod.ext
  · exact Side.other_other a.1
  · exact (Equiv.finsetCongr Fin.revPerm).symm_apply_apply a.2

theorem rationalReflection_red (a : Limit) :
    (tree ℚ).red (rationalReflection a) ↔ ¬ (tree ℚ).red a :=
  Side.other_red a.1

theorem finiteReflection_red (n : ℕ) (a : Leaf (Fin n)) :
    (T n).red (finiteReflection n a) ↔ ¬ (T n).red a :=
  Side.other_red a.1

theorem swap_sign_of_naming {V : Type u} {W : Type v} {A : SwapRel V} {B : Rel W}
    {red : V → Prop} (h : ∀ a b, A.same a b ↔ (red a ↔ red b))
    (f : SwapEmb A (SwapRel.reduct B)) :
    (∀ a, B.red (f a) ↔ red a) ∨ (∀ a, B.red (f a) ↔ ¬ red a) := by
  classical
  by_cases he : Nonempty V
  · obtain ⟨a⟩ := he
    by_cases hs : B.red (f a) ↔ red a
    · left
      intro b
      have hb := (f.same_iff a b).trans (h a b)
      change (B.red (f a) ↔ B.red (f b)) ↔ (red a ↔ red b) at hb
      tauto
    · right
      intro b
      have hb := (f.same_iff a b).trans (h a b)
      change (B.red (f a) ↔ B.red (f b)) ↔ (red a ↔ red b) at hb
      tauto
  · exact Or.inl (fun a => (he ⟨a⟩).elim)

theorem swap_nameEmbedding {V : Type u} {A : SwapRel V}
    {red : V → Prop} (hn : ∀ a b, A.same a b ↔ (red a ↔ red b))
    (f : SwapEmb A (swapTree ℚ)) :
    ∃ g : SwapEmb A (swapTree ℚ), ∀ a, (tree ℚ).red (g a) ↔ red a := by
  rcases swap_sign_of_naming hn f with h | h
  · exact ⟨f, h⟩
  · exact ⟨rationalReflection.comp f, fun a =>
      (rationalReflection_red (f a)).trans ((not_congr (h a)).trans (Classical.not_not))⟩

/-- Finite structures arising as a nameless reduct. -/
def SwapGood {V : Type u} (A : SwapRel V) : Prop :=
  ∃ A' : Rel V, Good A' ∧ SwapRel.reduct A' = A

structure SwapObject where
  Carrier : Type
  rel : SwapRel Carrier
  finite : Finite Carrier
  good : SwapGood rel

instance (A : SwapObject) : Finite A.Carrier := A.finite

def swapEmbeddings : EmbeddingSystem SwapObject where
  Hom A B := SwapEmb A.rel B.rel
  id A := SwapEmb.id A.rel
  comp := SwapEmb.comp
  id_comp _ := SwapEmb.ext (fun _ => rfl)
  comp_id _ := SwapEmb.ext (fun _ => rfl)
  assoc _ _ _ := SwapEmb.ext (fun _ => rfl)

def swapObject (n : ℕ) : SwapObject :=
  ⟨Leaf (Fin n), swapTree (Fin n), inferInstance, ⟨T n, goodTree _, rfl⟩⟩

private noncomputable def orientPair (C : FiniteObject)
    (e : SwapEmb (swapTree (Fin 0)) (SwapRel.reduct C.rel)) : Emb (T 0) C.rel := by
  classical
  by_cases h : C.rel.red (e (.red, ∅))
  · exact e.named (goodTree _) C.good (by
      rcases e.sign with hs | hs
      · exact hs
      · exact ((hs (.red, ∅)).mp h rfl).elim)
  · let e' := e.comp (finiteReflection 0)
    have hblue : C.rel.red (e (.blue, ∅)) := by
      have he := e.same_iff (.red, ∅) (.blue, ∅)
      have he' : ¬ (C.rel.red (e (.red, ∅)) ↔ C.rel.red (e (.blue, ∅))) := by
        simpa [SwapRel.reduct, tree] using he
      tauto
    have hr : C.rel.red (e' (.red, ∅)) := by
      have he : finiteReflection 0 (.red, ∅) = (.blue, ∅) :=
        Prod.ext rfl (Subsingleton.elim _ _)
      simpa only [e', SwapEmb.comp_apply, he] using hblue
    exact e'.named (goodTree _) C.good (by
      rcases e'.sign with hs | hs
      · exact hs
      · exact ((hs (.red, ∅)).mp hr rfl).elim)

private theorem orientPair_of_named (C : FiniteObject) (e : Emb (T 0) C.rel) :
    orientPair C e.reduct = e := by
  classical
  have hr : C.rel.red (e.reduct (.red, ∅)) := (e.red_iff _).mpr rfl
  unfold orientPair
  rw [dite_eq_left hr]
  exact Emb.ext (fun _ => rfl)

private theorem swapPairObstruction_named (m : ℕ) (hm : 2 ≤ m) (C : FiniteObject) :
    ∃ χ : SwapEmb (swapTree (Fin 0)) (SwapRel.reduct C.rel) → Fin m,
      ∀ f : SwapEmb (swapTree (Fin (2 * m - 3))) (SwapRel.reduct C.rel), ∀ d : Fin m,
        ∃ e : SwapEmb (swapTree (Fin 0)) (swapTree (Fin (2 * m - 3))), χ (f.comp e) = d := by
  obtain ⟨χ, hχ⟩ := pairObstruction m hm C
  change (Emb (T 0) C.rel → Fin m) at χ
  refine ⟨fun e => χ (orientPair C e), ?_⟩
  intro f d
  let n := 2 * m - 3
  rcases f.sign with hf | hf
  · let f' := f.named (goodTree _) C.good hf
    obtain ⟨e, he⟩ := hχ f' d
    change Emb (T 0) (T n) at e
    refine ⟨Emb.reduct e, ?_⟩
    have hfe : f.comp (Emb.reduct e) = (Emb.comp f' e).reduct := SwapEmb.ext (fun _ => rfl)
    rw [hfe]
    change χ (orientPair C (f'.comp e).reduct) = d
    rw [orientPair_of_named]
    exact he
  · let g := f.comp (finiteReflection n)
    have hg (a : Leaf (Fin n)) : C.rel.red (g a) ↔ (T n).red a := by
      exact (hf (finiteReflection n a)).trans ((not_congr (finiteReflection_red n a)).trans not_not)
    let f' := g.named (goodTree _) C.good hg
    obtain ⟨e, he⟩ := hχ f' d
    change Emb (T 0) (T n) at e
    refine ⟨(finiteReflection n).comp (Emb.reduct e), ?_⟩
    have hfe : f.comp ((finiteReflection n).comp (Emb.reduct e)) = (Emb.comp f' e).reduct :=
      SwapEmb.ext (fun _ => rfl)
    rw [hfe]
    change χ (orientPair C (f'.comp e).reduct) = d
    rw [orientPair_of_named]
    exact he

theorem swapPairObstruction (m : ℕ) (hm : 2 ≤ m) (C : SwapObject) :
    ∃ χ : swapEmbeddings.Hom (swapObject 0) C → Fin m,
      ∀ f : swapEmbeddings.Hom (swapObject (2 * m - 3)) C, ∀ d : Fin m,
        ∃ e : swapEmbeddings.Hom (swapObject 0) (swapObject (2 * m - 3)),
          χ (swapEmbeddings.comp f e) = d := by
  obtain ⟨A, hA, hr⟩ := C.good
  change ∃ χ : SwapEmb (swapTree (Fin 0)) C.rel → Fin m,
    ∀ f : SwapEmb (swapTree (Fin (2 * m - 3))) C.rel, ∀ d : Fin m,
      ∃ e : SwapEmb (swapTree (Fin 0)) (swapTree (Fin (2 * m - 3))), χ (f.comp e) = d
  rw [← hr]
  exact swapPairObstruction_named m hm ⟨C.Carrier, A, C.finite, hA⟩

theorem swapInfiniteDegree (t : ℕ) : ¬ swapEmbeddings.DegreeLE (swapObject 0) t := by
  intro h
  let m := max 2 (t + 1)
  have hm : 2 ≤ m := le_max_left ..
  obtain ⟨C, hC⟩ := h (swapObject (2 * m - 3)) m (by omega)
  obtain ⟨χ, hχ⟩ := swapPairObstruction m hm C
  exact swapEmbeddings.not_arrow_of_allColours
    (lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right ..)) χ hχ hC

theorem swapNoExpansion (X : Expansion swapEmbeddings) (hX : ∀ A, Finite (X.E A)) :
    ¬ X.expanded.Ramsey :=
  let : Finite (X.E (swapObject 0)) := hX _
  X.not_ramsey_of_infiniteDegree (swapObject 0) swapInfiniteDegree

theorem swapRel_ext {V : Type u} {A B : SwapRel V}
    (hs : ∀ a b, A.same a b ↔ B.same a b)
    (hl : ∀ a b c d, A.le a b c d ↔ B.le a b c d)
    (ht : ∀ a b c d, A.lt a b c d ↔ B.lt a b c d) : A = B := by
  cases A
  cases B
  exact congrArg₂ (fun s p => SwapRel.mk s p.1 p.2)
    (by funext a b; exact propext (hs a b))
    (congrArg₂ Prod.mk (by funext a b c d; exact propext (hl a b c d))
      (by funext a b c d; exact propext (ht a b c d)))

theorem SwapEmb.source_eq {V : Type u} {W : Type v} {A B : SwapRel V} {C : SwapRel W}
    (f : SwapEmb A C) (g : SwapEmb B C) (h : ∀ a, f a = g a) : A = B := by
  apply swapRel_ext
  · intro a b
    rw [← f.same_iff, ← g.same_iff]
    simp only [h]
  · intro a b c d
    rw [← f.le_iff, ← g.le_iff]
    simp only [h]
  · intro a b c d
    rw [← f.lt_iff, ← g.lt_iff]
    simp only [h]

theorem SwapGood.of_emb {V : Type u} {W : Type v} {A : SwapRel V} {B : SwapRel W}
    (hB : SwapGood B) (f : SwapEmb A B) : SwapGood A := by
  obtain ⟨B', hB', rfl⟩ := hB
  refine ⟨pull B' f.toEmbedding, hB'.of_emb (pullEmb _ f.toEmbedding), ?_⟩
  rw [SwapRel.reduct_pull]
  exact (SwapRel.pullEmb _ f.toEmbedding).source_eq f (fun _ => rfl)

theorem swapGood_iff_emb {V : Type u} [Finite V] (A : SwapRel V) :
    SwapGood A ↔ Nonempty (SwapEmb A (swapTree ℚ)) := by
  constructor
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨h⟩ := finiteLevelsIntoRat hA'
    obtain ⟨f, _⟩ := embedWithLevels hA' h
    exact ⟨f.reduct⟩
  · rintro ⟨f⟩
    exact (show SwapGood (swapTree ℚ) from ⟨tree ℚ, goodTree ℚ, rfl⟩).of_emb f

def swapInduced {V : Type u} (A : SwapRel V) (s : Finset V) : SwapRel s :=
  A.pull (incl s)

private theorem localSamePattern {V : Type u} {A : SwapRel V}
    (h : ∀ s : Finset V, s.card ≤ 6 → SwapGood (swapInduced A s)) (a b c : V) :
    ∃ (p q r : Prop), (A.same a b ↔ (p ↔ q)) ∧ (A.same b c ↔ (q ↔ r)) ∧
      (A.same a c ↔ (p ↔ r)) := by
  classical
  let s := ([a,b,c] : List V).toFinset
  obtain ⟨B, _, hB⟩ := h s ((List.toFinset_card_le _).trans (by simp))
  let a' : s := ⟨a, by simp [s]⟩
  let b' : s := ⟨b, by simp [s]⟩
  let c' : s := ⟨c, by simp [s]⟩
  refine ⟨B.red a', B.red b', B.red c', ?_⟩
  have hs (x y : s) := congrArg (fun R : SwapRel s => R.same x y) hB
  exact ⟨(Iff.of_eq (hs a' b')).symm, (Iff.of_eq (hs b' c')).symm,
    (Iff.of_eq (hs a' c')).symm⟩

private theorem namedLocal {V : Type u} {A : SwapRel V} {red : V → Prop}
    (hn : ∀ a b, A.same a b ↔ (red a ↔ red b)) (s : Finset V)
    (h : SwapGood (swapInduced A s)) :
    Good (induced (A.recoverNamed red) s) ∧
      SwapRel.reduct (induced (A.recoverNamed red) s) = swapInduced A s := by
  obtain ⟨f⟩ := (swapGood_iff_emb _).mp h
  have hns (a b : s) : (swapInduced A s).same a b ↔ (red a ↔ red b) := hn a b
  obtain ⟨g, hg⟩ := swap_nameEmbedding hns f
  have heq : (swapInduced A s).recoverNamed (fun a => red a) =
      induced (A.recoverNamed red) s := by
    unfold swapInduced induced SwapRel.recoverNamed pull
    congr 1
    funext a b c d
    simp only [SwapRel.valid, SwapRel.pull, (incl s).injective.ne_iff]
    rfl
  let e : Emb (induced (A.recoverNamed red) s) (tree ℚ) :=
    { toEmbedding := g.toEmbedding
      red_iff := hg
      cmp_iff := by
        intro a b c d
        have hc := (g.recover hg).cmp_iff a b c d
        change ((swapTree ℚ).recoverNamed (tree ℚ).red).cmp (g a) (g b) (g c) (g d) ↔
          ((swapInduced A s).recoverNamed (fun a => red a)).cmp a b c d at hc
        rw [SwapRel.recover_reduct _ (goodTree ℚ), heq] at hc
        exact hc }
  exact ⟨(goodTree ℚ).of_emb e, e.reduct.source_eq g (fun _ => rfl)⟩

theorem swapSixLocal {V : Type u} {A : SwapRel V} :
    SwapGood A ↔ ∀ s : Finset V, s.card ≤ 6 → SwapGood (swapInduced A s) := by
  classical
  constructor
  · intro h s _
    exact h.of_emb (SwapRel.pullEmb A (incl s))
  · intro h
    have hex : ∃ red : V → Prop, ∀ a b, A.same a b ↔ (red a ↔ red b) := by
      by_cases hV : Nonempty V
      · obtain ⟨o⟩ := hV
        refine ⟨A.same o, fun a b => ?_⟩
        obtain ⟨p,q,r,h₁,h₂,h₃⟩ := localSamePattern h o a b
        tauto
      · exact ⟨fun _ => False, fun a _ => (hV ⟨a⟩).elim⟩
    obtain ⟨red, hn⟩ := hex
    refine ⟨A.recoverNamed red, good_iff_sixLocal.mpr (fun s hs => (namedLocal hn s (h s hs)).1),
      ?_⟩
    apply swapRel_ext
    · exact fun a b => (hn a b).symm
    · intro a b c d
      let s := ([a,b,c,d] : List V).toFinset
      have hh := (namedLocal hn s (h s ((List.toFinset_card_le _).trans (by simp)))).2
      rw [induced, SwapRel.reduct_pull] at hh
      exact Iff.of_eq (congrArg (fun R : SwapRel s => R.le
        ⟨a, by simp [s]⟩ ⟨b, by simp [s]⟩ ⟨c, by simp [s]⟩ ⟨d, by simp [s]⟩) hh)
    · intro a b c d
      let s := ([a,b,c,d] : List V).toFinset
      have hh := (namedLocal hn s (h s ((List.toFinset_card_le _).trans (by simp)))).2
      rw [induced, SwapRel.reduct_pull] at hh
      exact Iff.of_eq (congrArg (fun R : SwapRel s => R.lt
        ⟨a, by simp [s]⟩ ⟨b, by simp [s]⟩ ⟨c, by simp [s]⟩ ⟨d, by simp [s]⟩) hh)

instance {V : Type u} [Finite V] : Finite (SwapRel V) :=
  Finite.of_injective (fun A : SwapRel V => (A.same, A.le, A.lt)) (by
    intro A B he
    cases A
    cases B
    cases he
    rfl)

abbrev SmallSwap := Σ k : Fin 7, SwapRel (Fin k.val)

noncomputable def swapForbidden : Finset SmallSwap := by
  classical
  letI : Fintype SmallSwap := Fintype.ofFinite _
  exact Finset.univ.filter (fun F => ¬ SwapGood F.2)

@[simp] theorem mem_swapForbidden (F : SmallSwap) : F ∈ swapForbidden ↔ ¬ SwapGood F.2 := by
  classical
  simp [swapForbidden]

theorem swapFiniteBounds {V : Type u} (A : SwapRel V) :
    SwapGood A ↔ ∀ F ∈ swapForbidden, ¬ Nonempty (SwapEmb F.2 A) := by
  constructor
  · rintro h F hF ⟨e⟩
    exact (mem_swapForbidden F).mp hF (h.of_emb e)
  · intro h
    apply swapSixLocal.mpr
    intro s hs
    let i := s.equivFin.symm
    let F : SmallSwap := ⟨⟨s.card, by omega⟩, (swapInduced A s).pull i⟩
    have hg : SwapGood F.2 := by
      by_contra hn
      exact h F ((mem_swapForbidden F).mpr hn)
        ⟨(SwapRel.pullEmb A (incl s)).comp (SwapRel.pullEmb (swapInduced A s) i.toEmbedding)⟩
    refine hg.of_emb
      { toEmbedding := s.equivFin.toEmbedding
        same_iff a b := ?_
        le_iff a b c d := ?_
        lt_iff a b c d := ?_ }
    · change (swapInduced A s).same (i (i.symm a)) (i (i.symm b)) ↔ _
      simp
    · change (swapInduced A s).le (i (i.symm a)) (i (i.symm b))
        (i (i.symm c)) (i (i.symm d)) ↔ _
      simp
    · change (swapInduced A s).lt (i (i.symm a)) (i (i.symm b))
        (i (i.symm c)) (i (i.symm d)) ↔ _
      simp

/-- Opposite-class images of a marked point induce distinct expansion types. -/
theorem swapTypesSeparate (X : Expansion swapEmbeddings) (hR : X.expanded.Ramsey)
    (A : SwapObject) (B : X.Object) (a : A.Carrier) (e e' : swapEmbeddings.Hom A B.1)
    (hopp : ¬ B.1.rel.same (e.toFun a) (e'.toFun a)) :
    X.pull e B.2 ≠ X.pull e' B.2 := by
  classical
  intro hsame
  let Aplus : X.Object := ⟨A, X.pull e B.2⟩
  let e₁ : X.Lift Aplus B := ⟨e, rfl⟩
  let e₂ : X.Lift Aplus B := ⟨e', hsame.symm⟩
  obtain ⟨C, hC⟩ := hR Aplus B 2 (by decide)
  obtain ⟨A', _, hr⟩ := C.1.good
  let χ (j : X.Lift Aplus C) : Fin 2 := if A'.red (j.val.toFun a) then 0 else 1
  obtain ⟨g, colors, hc, hcolors⟩ := hC χ
  have he := Finset.card_le_one.mp hc _ (hcolors e₁) _ (hcolors e₂)
  apply hopp
  let f : SwapEmb B.1.rel C.1.rel := g.val
  change B.1.rel.same (e.toFun a) (e'.toFun a)
  apply (f.same_iff _ _).mp
  apply (Iff.of_eq (congrArg (fun R : SwapRel C.1.Carrier =>
    R.same (f (e.toFun a)) (f (e'.toFun a))) hr)).mp
  change A'.red (f (e.toFun a)) ↔ A'.red (f (e'.toFun a))
  change (if A'.red (f (e.toFun a)) then (0 : Fin 2) else 1) =
    (if A'.red (f (e'.toFun a)) then (0 : Fin 2) else 1) at he
  by_cases h₁ : A'.red (f (e.toFun a)) <;> by_cases h₂ : A'.red (f (e'.toFun a)) <;>
    simp_all

namespace SwapRel

variable {V : Type u} {W : Type v}

@[instance_reducible] def encode (A : SwapRel V) : SwapLang.Structure V where
  funMap f := f.elim
  RelMap r x := match r with
    | .same => A.same (x 0) (x 1)
    | .le => A.le (x 0) (x 1) (x 2) (x 3)
    | .lt => A.lt (x 0) (x 1) (x 2) (x 3)

def decode (V : Type u) [SwapLang.Structure V] : SwapRel V where
  same a b := Language.Structure.RelMap (L := SwapLang) SwapSym.same ![a,b]
  le a b c d := Language.Structure.RelMap (L := SwapLang) SwapSym.le ![a,b,c,d]
  lt a b c d := Language.Structure.RelMap (L := SwapLang) SwapSym.lt ![a,b,c,d]

@[simp] theorem decode_encode (A : SwapRel V) : @decode V (encode A) = A := by cases A; rfl

theorem encode_decode [s : SwapLang.Structure V] : encode (decode V) = s := by
  apply Language.Structure.ext
  · funext n f
    exact f.elim
  · funext n r x
    cases r with
    | same =>
      change Language.Structure.RelMap (L := SwapLang) SwapSym.same ![x 0,x 1] = _
      congr 1
      funext i
      fin_cases i <;> rfl
    | le =>
      change Language.Structure.RelMap (L := SwapLang) SwapSym.le ![x 0,x 1,x 2,x 3] = _
      congr 1
      funext i
      fin_cases i <;> rfl
    | lt =>
      change Language.Structure.RelMap (L := SwapLang) SwapSym.lt ![x 0,x 1,x 2,x 3] = _
      congr 1
      funext i
      fin_cases i <;> rfl

end SwapRel

namespace SwapEmb

variable {V : Type u} {W : Type v}

def ofFO [SwapLang.Structure V] [SwapLang.Structure W] (f : V ↪[SwapLang] W) :
    SwapEmb (SwapRel.decode V) (SwapRel.decode W) where
  toEmbedding := f.toEmbedding
  same_iff a b := by
    have h := f.map_rel' SwapSym.same ![a,b]
    have he : f.toFun ∘ ![a,b] = ![f a,f b] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h
  le_iff a b c d := by
    have h := f.map_rel' SwapSym.le ![a,b,c,d]
    have he : f.toFun ∘ ![a,b,c,d] = ![f a,f b,f c,f d] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h
  lt_iff a b c d := by
    have h := f.map_rel' SwapSym.lt ![a,b,c,d]
    have he : f.toFun ∘ ![a,b,c,d] = ![f a,f b,f c,f d] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    exact h

def toFO {A : SwapRel V} {B : SwapRel W} (f : SwapEmb A B) :
    @Language.Embedding SwapLang V W A.encode B.encode := by
  letI : SwapLang.Structure V := A.encode
  letI : SwapLang.Structure W := B.encode
  exact {
    toEmbedding := f.toEmbedding
    map_fun' r := r.elim
    map_rel' r x := by
      cases r with
      | same => exact f.same_iff _ _
      | le => exact f.le_iff _ _ _ _
      | lt => exact f.lt_iff _ _ _ _ }

end SwapEmb

instance : SwapLang.Structure Limit := (swapTree ℚ).encode

abbrev SwapAut := Limit ≃[SwapLang] Limit

def autToSwap (g : Aut) : SwapAut where
  toEquiv := g.toEquiv
  map_fun' f := f.elim
  map_rel' r x := ((TwoTrees.ofFO g.toEmbedding).reduct.toFO).map_rel' r x

def swapReflectionAut : SwapAut where
  toEquiv := reflectLeaves (Equiv.neg ℚ)
  map_fun' f := f.elim
  map_rel' r x := rationalReflection.toFO.map_rel' r x

theorem swapAut_red (g : SwapAut) :
    (∀ a, (tree ℚ).red (g a) ↔ (tree ℚ).red a) ∨
      (∀ a, (tree ℚ).red (g a) ↔ ¬ (tree ℚ).red a) := by
  let f : SwapEmb (swapTree ℚ) (swapTree ℚ) := SwapEmb.ofFO g.toEmbedding
  exact f.sign

theorem swapMatchEmbeddings {V : Type u} [Finite V] {A : SwapRel V}
    (f g : SwapEmb A (swapTree ℚ)) :
    ∃ σ : SwapAut, ∀ a, σ (f a) = g a := by
  let A' := pull (tree ℚ) f.toEmbedding
  have hA := (goodTree ℚ).of_emb (pullEmb (tree ℚ) f.toEmbedding)
  have he : SwapRel.reduct A' = A :=
    (pullEmb (tree ℚ) f.toEmbedding).reduct.source_eq f (fun _ => rfl)
  let f' : Emb A' (tree ℚ) := pullEmb (tree ℚ) f.toEmbedding
  have gsign := swap_sign_of_naming (A := A) (red := A'.red)
    (fun a b => Iff.of_eq (congrArg (fun R : SwapRel V => R.same a b) he.symm)) g
  have extend (k : SwapEmb A (swapTree ℚ)) (hk : ∀ a, (tree ℚ).red (k a) ↔ A'.red a) :
      ∃ σ : SwapAut, ∀ a, σ (f a) = k a := by
    let e : Emb A' (tree ℚ) :=
      { toEmbedding := k.toEmbedding
        red_iff := hk
        cmp_iff := by
          intro a b c d
          have hc := (k.recover hk).cmp_iff a b c d
          change ((swapTree ℚ).recoverNamed (tree ℚ).red).cmp (k a) (k b) (k c) (k d) ↔
            (A.recoverNamed A'.red).cmp a b c d at hc
          have hr := congrArg (fun R : SwapRel V => (R.recoverNamed A'.red).cmp a b c d) he.symm
          have hr' := congrArg (fun R : Rel V => R.cmp a b c d) (SwapRel.recover_reduct _ hA)
          have hc' := hc.trans (Iff.of_eq (hr.trans hr'))
          rw [SwapRel.recover_reduct _ (goodTree ℚ)] at hc'
          exact hc'  }
    obtain ⟨σ, hσ⟩ := matchEmbeddings f' e
    exact ⟨autToSwap σ, hσ⟩
  rcases gsign with hp | hm
  · exact extend g hp
  · obtain ⟨σ, hσ⟩ := extend (rationalReflection.comp g) (fun a =>
      (rationalReflection_red _).trans ((not_congr (hm a)).trans not_not))
    refine ⟨swapReflectionAut.comp σ, ?_⟩
    intro a
    rw [Language.Equiv.comp_apply, hσ]
    exact rationalReflection_involutive (g a)

theorem swapHomogeneous : SwapLang.IsUltrahomogeneous Limit := by
  intro S hS f
  let : Finite S := hS.finite
  obtain ⟨σ, hσ⟩ := swapMatchEmbeddings (SwapEmb.ofFO S.subtype) (SwapEmb.ofFO f)
  refine ⟨σ, ?_⟩
  apply Language.Embedding.ext
  intro a
  exact (hσ a).symm

theorem swapTransitive (a b : Limit) : ∃ σ : SwapAut, σ a = b := by
  let A : SwapRel Unit := ⟨fun _ _ => True, fun _ _ _ _ => False, fun _ _ _ _ => False⟩
  let i (x : Limit) : SwapEmb A (swapTree ℚ) :=
    { toEmbedding := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
      same_iff _ _ := by simp [A, SwapRel.reduct]
      le_iff _ _ _ _ := by simp [A, SwapRel.reduct, Valid]
      lt_iff _ _ _ _ := by simp [A, SwapRel.reduct, Valid] }
  obtain ⟨σ, hσ⟩ := swapMatchEmbeddings (i a) (i b)
  exact ⟨σ, hσ ()⟩

def SwapKLang : Set (CategoryTheory.Bundled SwapLang.Structure) :=
  {M | Finite M ∧ SwapGood (SwapRel.decode M)}

theorem swapAge : SwapLang.age Limit = SwapKLang := by
  ext M
  constructor
  · rintro ⟨hfg, ⟨f⟩⟩
    exact ⟨hfg.finite, (show SwapGood (swapTree ℚ) from ⟨tree ℚ, goodTree ℚ, rfl⟩).of_emb
      (SwapEmb.ofFO f)⟩
  · rintro ⟨hfin, hg⟩
    let : Finite M := hfin
    obtain ⟨f⟩ := (swapGood_iff_emb _).mp hg
    have e := f.toFO
    rw [SwapRel.encode_decode] at e
    exact ⟨Language.Structure.FG.of_finite, ⟨e⟩⟩

theorem swapIsFraisseLimit : SwapLang.IsFraisseLimit SwapKLang Limit :=
  ⟨swapHomogeneous, swapAge⟩

def swapToAut (g : SwapAut) (h : ∀ a, (tree ℚ).red (g a) ↔ (tree ℚ).red a) : Aut where
  toEquiv := g.toEquiv
  map_fun' f := f.elim
  map_rel' r x := (TwoTrees.toFO ((SwapEmb.ofFO g.toEmbedding).named (goodTree ℚ)
      (goodTree ℚ) h)).map_rel' r x

def SwapOrbit (S : Finset Limit) (a b : Limit) : Prop :=
  ∃ g : SwapAut, (∀ x ∈ S, g x = x) ∧ g a = b

theorem orbit_to_swapOrbit {S : Finset Limit} {a b : Limit} :
    Orbit S a b → SwapOrbit S a b := by
  rintro ⟨g, hg, hab⟩
  exact ⟨autToSwap g, hg, hab⟩

theorem swapAut_preserves_red_of_fixes (g : SwapAut) {x : Limit} (h : g x = x) :
    ∀ a, (tree ℚ).red (g a) ↔ (tree ℚ).red a := by
  rcases swapAut_red g with hp | hm
  · exact hp
  · have hh := hm x
    rw [h] at hh
    exact (iff_not_self hh).elim

theorem swapOrbit_nonempty_iff {S : Finset Limit} (hS : S.Nonempty) (a b : Limit) :
    SwapOrbit S a b ↔ Orbit S a b := by
  refine ⟨?_, orbit_to_swapOrbit⟩
  rintro ⟨g, hg, hab⟩
  obtain ⟨x, hx⟩ := hS
  exact ⟨swapToAut g (swapAut_preserves_red_of_fixes g (hg x hx)), hg, hab⟩

theorem swapFiveParameters (S : Finset Limit) (a : Limit) :
    ∃ B : Finset Limit, B ⊆ S ∧ B.card ≤ 5 ∧
      ∀ b, SwapOrbit B a b ↔ SwapOrbit S a b := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨B, hBS, hBcard, hB⟩ := fiveParameters S a
    by_cases hBn : B.Nonempty
    · exact ⟨B, hBS, hBcard, fun b => (swapOrbit_nonempty_iff hBn a b).trans
        ((hB b).trans (swapOrbit_nonempty_iff hS a b).symm)⟩
    · have hBe := Finset.not_nonempty_iff_eq_empty.mp hBn
      obtain ⟨x, hx⟩ := hS
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, fun b => ?_⟩
      rw [swapOrbit_nonempty_iff (Finset.singleton_nonempty x),
        swapOrbit_nonempty_iff ⟨x, hx⟩]
      exact ⟨fun ho => (hB b).mp (orbit_mono (by simp [hBe]) ho),
        orbit_mono (Finset.singleton_subset_iff.mpr hx)⟩
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS
    exact ⟨∅, Finset.Subset.rfl, by simp, fun _ => Iff.rfl⟩

theorem swapInfiniteOrbitOutside (S : Finset Limit) {a : Limit} (ha : a ∉ S) :
    {b | SwapOrbit S a b}.Infinite :=
  (infiniteOrbitOutside S ha).mono (fun _ hb => orbit_to_swapOrbit hb)

def swapRealAlgebraicClosure (P : Set Limit) : Set Limit :=
  {x | ∃ (n : ℕ) (b : Fin n → Limit) (φ : SwapLang.Formula (Option (Fin n))),
    (∀ i, b i ∈ P) ∧ {a : Limit | φ.Realize (fun i => i.elim a b)}.Finite ∧
      φ.Realize (fun i => i.elim x b)}

theorem swapTrivialAlgebraicClosure (P : Set Limit) : swapRealAlgebraicClosure P = P := by
  classical
  ext x
  constructor
  · rintro ⟨n, b, φ, hb, hfin, hx⟩
    let S := Finset.univ.image b
    have hS (i : Fin n) : b i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hxS : x ∈ S := by
      by_contra hout
      apply swapInfiniteOrbitOutside S hout
      apply hfin.subset
      rintro y ⟨g, hg, rfl⟩
      have hh := g.toElementaryEmbedding.map_formula φ (fun i => i.elim x b)
      have he : (⇑g.toElementaryEmbedding ∘ fun i => i.elim x b) =
          fun i : Option (Fin n) => i.elim (g x) b := by
        funext i
        cases i with
        | none => rfl
        | some i => exact hg (b i) (hS i)
      rw [he] at hh
      exact hh.mpr hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    exact hb i
  · intro hx
    let φ : SwapLang.Formula (Option (Fin 1)) :=
      (Language.Term.var none).equal (Language.Term.var (some 0))
    have he : {a : Limit | φ.Realize (fun i => i.elim a (fun _ => x))} = {x} := by
      ext y
      change φ.Realize _ ↔ y = x
      simp [φ, Language.Formula.realize_equal, Language.Term.realize_var]
    refine ⟨1, fun _ => x, φ, fun _ => hx, he ▸ Set.finite_singleton x, ?_⟩
    change x ∈ {a : Limit | φ.Realize (fun i => i.elim a (fun _ => x))}
    rw [he]
    exact Set.mem_singleton x

private def namedSingleton : Rel Unit :=
  pull (T 0) (fun _ => (.red, ∅))

def swapSingleton : SwapObject :=
  ⟨Unit, SwapRel.reduct namedSingleton, inferInstance,
    ⟨namedSingleton, (goodTree _).of_emb (pullEmb (T 0)
      ⟨fun _ => (.red, ∅), fun _ _ _ => Subsingleton.elim _ _⟩), rfl⟩⟩

def swapSingletonEmbedding (B : SwapObject) (b : B.Carrier) :
    SwapEmb swapSingleton.rel B.rel where
  toEmbedding := ⟨fun _ => b, fun a c _ => @Subsingleton.elim Unit inferInstance a c⟩
  same_iff a c := by
    cases a
    cases c
    obtain ⟨B', _, hB⟩ := B.good
    rw [← hB]
    simp [SwapRel.reduct, swapSingleton]
  le_iff a c d e := by
    cases a
    cases c
    cases d
    cases e
    obtain ⟨B', _, hB⟩ := B.good
    rw [← hB]
    simp [SwapRel.reduct, swapSingleton, Valid]
  lt_iff a c d e := by
    cases a
    cases c
    cases d
    cases e
    obtain ⟨B', _, hB⟩ := B.good
    rw [← hB]
    simp [SwapRel.reduct, swapSingleton, Valid]

/-- Every naming is recovered on an expanded object by the singleton types of one class. -/
theorem swapNamedBySingletonTypes (X : Expansion swapEmbeddings) (hR : X.expanded.Ramsey)
    (B : X.Object) (A : Rel B.1.Carrier) (hA : SwapRel.reduct A = B.1.rel) :
    ∃ redTypes : Set (X.E swapSingleton), ∀ b,
      X.pull (swapSingletonEmbedding B.1 b) B.2 ∈ redTypes ↔ A.red b := by
  classical
  let redTypes : Set (X.E swapSingleton) :=
    {t | ∃ b, A.red b ∧ X.pull (swapSingletonEmbedding B.1 b) B.2 = t}
  refine ⟨redTypes, fun b => ⟨?_, fun hb => ⟨b, hb, rfl⟩⟩⟩
  rintro ⟨a, ha, hp⟩
  by_contra hb
  have hn : ¬ B.1.rel.same a b := by
    rw [← hA]
    exact fun h => hb (h.mp ha)
  exact (swapTypesSeparate X hR swapSingleton B () (swapSingletonEmbedding B.1 a)
    (swapSingletonEmbedding B.1 b) hn) hp

def swapRestriction (s : Finset Limit) : SwapObject :=
  ⟨s,swapInduced (swapTree ℚ) s,inferInstance,
    (swapGood_iff_emb _).mpr ⟨SwapRel.pullEmb (swapTree ℚ) (incl s)⟩⟩

/-- Singleton labels on the limit which are realized jointly on every finite
substructure. This condition holds for the age of any expansion of the limit. -/
def RealizedSingletonLabels (X : Expansion swapEmbeddings)
    (t : Limit → X.E swapSingleton) : Prop :=
  ∀ s : Finset Limit, ∃ J : X.E (swapRestriction s), ∀ b : ↑s,
    X.pull (swapSingletonEmbedding (swapRestriction s) b) J = t b.val

/-- One global set of singleton types names the red class and recovers the
original comparison on the whole limit. No precompactness is needed. -/
theorem swapRecoverLimit (X : Expansion swapEmbeddings) (hR : X.expanded.Ramsey)
    (t : Limit → X.E swapSingleton) (ht : RealizedSingletonLabels X t) :
    ∃ U : Set (X.E swapSingleton),
      (swapTree ℚ).recoverNamed (fun a => t a ∈ U) = tree ℚ := by
  classical
  let U := {u | ∃ a : Limit, (tree ℚ).red a ∧ t a = u}
  have eq : (fun a => t a ∈ U) = (tree ℚ).red := by
    funext b
    apply propext
    refine ⟨?_,fun hb => ⟨b,hb,rfl⟩⟩
    rintro ⟨a,ha,h⟩
    let s : Finset Limit := {a,b}
    let i : ↑s := ⟨a,by simp [s]⟩
    let j : ↑s := ⟨b,by simp [s]⟩
    obtain ⟨J,hJ⟩ := ht s
    by_contra hb
    exact swapTypesSeparate X hR swapSingleton ⟨swapRestriction s,J⟩ ()
      (swapSingletonEmbedding _ i) (swapSingletonEmbedding _ j)
      (fun he => hb (he.mp ha)) ((hJ i).trans (h.trans (hJ j).symm))
  refine ⟨U,?_⟩
  rw [eq]
  exact SwapRel.recover_reduct _ (goodTree ℚ)

end TwoTrees
