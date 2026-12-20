import TwoTrees.Basic

namespace TwoTrees
universe u v w
variable {V : Type u} {W : Type v} {X : Type w} {A : Rel V} {B : Rel W} {C : Rel X}

def lower (A : Rel V) (p : Pair A) : Set (Pair A) := {q | compare A q.val p.val}

structure Level (A : Rel V) where
  cut : Set (Pair A)
  realized : ∃ p, lower A p = cut

@[ext] theorem Level.ext {l k : Level A} (h : l.cut = k.cut) : l = k := by cases l; cases k; congr

def level (p : Pair A) : Level A := ⟨lower A p, ⟨p,rfl⟩⟩

theorem level_surj : Function.Surjective (level (A := A)) := by
  intro l
  obtain ⟨p,h⟩ := l.realized
  exact ⟨p, Level.ext h⟩

instance [Finite V] : Finite (Level A) := by
  classical
  let : Finite (Pair A) := inferInstanceAs (Finite {p : V × V // Valid A p.1 p.2})
  exact Finite.of_surjective level level_surj

theorem lower_subset_iff (hA : Good A) (p q : Pair A) :
    lower A p ⊆ lower A q ↔ compare A p.val q.val := by
  constructor
  · intro h
    exact h (hA.refl _ _ p.property)
  · intro h r hr
    exact hA.trans _ _ _ _ _ _ hr h

instance : PartialOrder (Level A) where
  le l k := l.cut ⊆ k.cut
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h k := Level.ext (Set.Subset.antisymm h k)

@[instance_reducible] noncomputable def levelOrder (A : Rel V) (hA : Good A) : LinearOrder (Level A) := by
  classical
  exact {
    (inferInstance : PartialOrder (Level A)) with
    le_total := by
      intro l k
      obtain ⟨p,rfl⟩ := level_surj l
      obtain ⟨q,rfl⟩ := level_surj k
      exact (hA.total _ _ _ _ p.property q.property).imp
        (lower_subset_iff hA p q).mpr (lower_subset_iff hA q p).mpr
    toDecidableLE := Classical.decRel _ }

theorem level_le_iff (hA : Good A) (p q : Pair A) :
    level p ≤ level q ↔ compare A p.val q.val := lower_subset_iff hA p q

noncomputable def repr (l : Level A) : Pair A := Classical.choose (level_surj l)
@[simp] theorem level_repr (l : Level A) : level (repr l) = l := Classical.choose_spec (level_surj l)

noncomputable def levelMap (hA : Good A) (hB : Good B) (f : Emb A B) : Level A ↪o Level B :=
  OrderEmbedding.ofMapLEIff (fun l => level (f.mapPair (repr l))) (by
    intro l k
    rw [level_le_iff hB]
    change B.cmp (f (repr l).val.1) (f (repr l).val.2) (f (repr k).val.1) (f (repr k).val.2) ↔ _
    rw [f.cmp_iff]
    change compare A (repr l).val (repr k).val ↔ _
    rw [← level_le_iff hA]
    simp)

@[simp] theorem levelMap_apply (hA : Good A) (hB : Good B) (f : Emb A B) (p : Pair A) :
    levelMap hA hB f (level p) = level (f.mapPair p) := by
  change level (f.mapPair (repr (level p))) = level (f.mapPair p)
  apply le_antisymm
  · rw [level_le_iff hB]
    change B.cmp (f (repr (level p)).val.1) (f (repr (level p)).val.2) (f p.val.1) (f p.val.2)
    rw [f.cmp_iff]
    exact (level_le_iff hA _ _).mp (by simp)
  · rw [level_le_iff hB]
    change B.cmp (f p.val.1) (f p.val.2) (f (repr (level p)).val.1) (f (repr (level p)).val.2)
    rw [f.cmp_iff]
    exact (level_le_iff hA _ _).mp (by simp)

theorem levelMap_comp (hA : Good A) (hB : Good B) (hC : Good C) (f : Emb A B) (g : Emb B C) (l : Level A) :
    levelMap hA hC (g.comp f) l = levelMap hB hC g (levelMap hA hB f l) := by
  obtain ⟨p,rfl⟩ := level_surj l
  simp only [levelMap_apply]
  rfl

theorem levelMap_id (hA : Good A) (l : Level A) :
    levelMap hA hA (Emb.id A) l = l := by
  obtain ⟨p,rfl⟩ := level_surj l
  rw [levelMap_apply]
  rfl

theorem levelMap_unique (hA : Good A) (hB : Good B) (f : Emb A B)
    (g : Level A ↪o Level B) (hg : ∀ p : Pair A, g (level p) = level (f.mapPair p)) :
    g = levelMap hA hB f := by
  ext l
  obtain ⟨p,rfl⟩ := level_surj l
  rw [levelMap_apply,hg]

end TwoTrees
