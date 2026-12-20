import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic

namespace TwoTrees
universe u v w
structure Rel (V : Type u) where
  red : V → Prop
  cmp : V → V → V → V → Prop

structure Emb {V : Type u} {W : Type v} (A : Rel V) (B : Rel W) extends V ↪ W where
  red_iff : ∀ a, B.red (toFun a) ↔ A.red a
  cmp_iff : ∀ a b c d, B.cmp (toFun a) (toFun b) (toFun c) (toFun d) ↔ A.cmp a b c d

namespace Emb
variable {V : Type u} {W : Type v} {X : Type w} {A : Rel V} {B : Rel W} {C : Rel X}
instance : CoeFun (Emb A B) (fun _ => V → W) := ⟨fun f => f.toFun⟩
theorem injective (f : Emb A B) : Function.Injective f := f.toEmbedding.injective
@[ext] theorem ext {f g : Emb A B} (h : ∀ a, f a = g a) : f = g := by
  cases f; cases g; congr
  apply Function.Embedding.ext
  exact h
def id (A : Rel V) : Emb A A where
  toEmbedding := Function.Embedding.refl V
  red_iff _ := Iff.rfl
  cmp_iff _ _ _ _ := Iff.rfl
def comp (g : Emb B C) (f : Emb A B) : Emb A C where
  toEmbedding := f.toEmbedding.trans g.toEmbedding
  red_iff a := (g.red_iff (f a)).trans (f.red_iff a)
  cmp_iff a b c d := (g.cmp_iff (f a) (f b) (f c) (f d)).trans (f.cmp_iff a b c d)
@[simp] theorem comp_apply (g : Emb B C) (f : Emb A B) (a : V) : g.comp f a = g (f a) := rfl
@[simp] theorem id_apply (a : V) : Emb.id A a = a := rfl
end Emb

def pull {V : Type u} {W : Type v} (A : Rel W) (f : V → W) : Rel V :=
  ⟨fun a => A.red (f a), fun a b c d => A.cmp (f a) (f b) (f c) (f d)⟩

def pullEmb {V : Type u} {W : Type v} (A : Rel W) (f : V ↪ W) : Emb (pull A f) A where
  toEmbedding := f
  red_iff _ := Iff.rfl
  cmp_iff _ _ _ _ := Iff.rfl

def Valid {V : Type u} (A : Rel V) (a b : V) : Prop := a ≠ b ∧ (A.red a ↔ A.red b)
def Pair {V : Type u} (A : Rel V) := { p : V × V // Valid A p.1 p.2 }
def compare {V : Type u} (A : Rel V) (p q : V × V) : Prop := A.cmp p.1 p.2 q.1 q.2
def tied {V : Type u} (A : Rel V) (p q : V × V) : Prop := compare A p q ∧ compare A q p
def before {V : Type u} (A : Rel V) (p q : V × V) : Prop := compare A p q ∧ ¬ compare A q p
def TwoMin {V : Type u} (A : Rel V) (p q r : V × V) : Prop :=
  (tied A p q ∧ before A p r) ∨ (tied A q r ∧ before A q p) ∨ (tied A r p ∧ before A r q)
def TwoMax {V : Type u} (A : Rel V) (p q r : V × V) : Prop :=
  (tied A p q ∧ before A r p) ∨ (tied A q r ∧ before A p q) ∨ (tied A r p ∧ before A q r)

structure Good {V : Type u} (A : Rel V) : Prop where
  valid : ∀ a b c d, A.cmp a b c d → Valid A a b ∧ Valid A c d
  swap_left : ∀ a b c d, A.cmp b a c d ↔ A.cmp a b c d
  swap_right : ∀ a b c d, A.cmp a b d c ↔ A.cmp a b c d
  refl : ∀ a b, Valid A a b → A.cmp a b a b
  trans : ∀ a b c d e f, A.cmp a b c d → A.cmp c d e f → A.cmp a b e f
  total : ∀ a b c d, Valid A a b → Valid A c d → A.cmp a b c d ∨ A.cmp c d a b
  triangle_red : ∀ a b c, Valid A a b → Valid A a c → b ≠ c → A.red a →
    TwoMin A (a,b) (a,c) (b,c)
  triangle_blue : ∀ a b c, Valid A a b → Valid A a c → b ≠ c → ¬ A.red a →
    TwoMax A (a,b) (a,c) (b,c)

namespace Emb
variable {V : Type u} {W : Type v} {A : Rel V} {B : Rel W}
theorem valid_iff (f : Emb A B) (a b : V) : Valid B (f a) (f b) ↔ Valid A a b := by
  simp only [Valid, f.red_iff, f.injective.ne_iff]
def mapPair (f : Emb A B) (p : Pair A) : Pair B :=
  ⟨(f p.val.1, f p.val.2), (f.valid_iff _ _).mpr p.property⟩
end Emb

end TwoTrees
