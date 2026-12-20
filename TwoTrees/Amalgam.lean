import TwoTrees.OrderExtension
import TwoTrees.Bounds

namespace TwoTrees
universe u v w
variable {V : Type u} {W : Type v} {X : Type w}
variable {A : Rel V} {B : Rel W} {C : Rel X}

theorem finiteLevelsIntoRat [Finite V] (hA : Good A) :
    Nonempty (Level A ↪o ℚ) := by
  classical
  let : LinearOrder (Level A) := levelOrder A hA
  let : Fintype (Level A) := Fintype.ofFinite _
  let e : Fin (Fintype.card (Level A)) ↪o ℚ :=
    OrderEmbedding.ofMapLEIff (fun i => (i.val : ℚ)) (by intro a b; norm_cast)
  exact ⟨(finiteOrderIso (Level A)).toOrderEmbedding.trans e⟩

theorem finiteSetExtremes (F : Finset ℚ) :
    ∃ lo hi : ℚ, lo < hi ∧ ∀ x ∈ F, lo < x ∧ x < hi := by
  classical
  by_cases h : F.Nonempty
  · refine ⟨F.min' h - 1,F.max' h + 1,?_,?_⟩
    · have h' := Finset.min'_le F _ (Finset.max'_mem F h)
      linarith
    · intro x hx
      have h1 := Finset.min'_le F x hx
      have h2 := Finset.le_max' F x hx
      constructor <;> linarith
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact ⟨0,1,by norm_num,by simp [he]⟩

def mark (lo hi : ℚ) (b : Bool) (x : Leaf ℚ) : Leaf ℚ :=
  (x.1, if b then insert (if x.1 = .red then hi else lo) x.2 else x.2)

theorem mark_split {lo hi : ℚ} {F : Finset ℚ}
    (hF : ∀ x ∈ F, lo < x ∧ x < hi) {a b : Leaf ℚ} {i : ℚ}
    (ha : a.2 ⊆ F) (hb : b.2 ⊆ F) (hs : a.1 = b.1)
    (h : SplitAt a.1 a.2 b.2 i) (ma mb : Bool) :
    SplitAt a.1 (mark lo hi ma a).2 (mark lo hi mb b).2 i := by
  have hiF : i ∈ F := by
    by_contra hn
    exact h.1 (iff_of_false (fun hx => hn (ha hx)) (fun hx => hn (hb hx)))
  have ht := hF i hiF
  have eqbit (x : Leaf ℚ) (mx : Bool) (j : ℚ)
      (hc : x.1 = a.1) (hj : j ≠ (if a.1 = .red then hi else lo)) :
      j ∈ (mark lo hi mx x).2 ↔ j ∈ x.2 := by
    cases mx <;> simp [mark,hc,hj]
  have hne (j : ℚ) (hj : j = i ∨ sideLT a.1 j i) :
      j ≠ (if a.1 = .red then hi else lo) := by
    cases hc : a.1 <;> simp only [reduceCtorEq,ite_true,ite_false] <;>
      rcases hj with rfl|hj
    · linarith
    · simp only [hc,sideLT] at hj; linarith
    · linarith
    · simp only [hc,sideLT] at hj; linarith
  refine ⟨?_,?_⟩
  · rw [eqbit _ _ _ rfl (hne i (Or.inl rfl)),eqbit _ _ _ hs.symm (hne i (Or.inl rfl))]
    exact h.1
  · intro j hj
    rw [eqbit _ _ _ rfl (hne j (Or.inr hj)),eqbit _ _ _ hs.symm (hne j (Or.inr hj))]
    exact h.2 j hj

noncomputable def markedEmbedding (hA : Good A) (f : Emb A (tree ℚ))
    (F : Finset ℚ) (hF : ∀ a, (f a).2 ⊆ F)
    (lo hi : ℚ) (hends : ∀ x ∈ F, lo < x ∧ x < hi)
    (m : V → Bool) : Emb A (tree ℚ) where
  toEmbedding := ⟨fun a => mark lo hi (m a) (f a), by
    intro a b h
    have hc : (f a).1 = (f b).1 := by
      have hh := congrArg Prod.fst h
      exact hh
    by_contra hn
    have p : Valid A a b := ⟨hn,(f.valid_iff a b).mp ⟨
      fun eq => hn (f.injective eq),(side_eq_iff _ _).mpr hc⟩ |>.2⟩
    let q := f.mapPair (mkPair a b p)
    have H := mark_split hends (hF a) (hF b) hc (split_spec q) (m a) (m b)
    exact H.ne (congrArg Prod.snd h)⟩
  red_iff a := f.red_iff a
  cmp_iff a b c d := by
    classical
    by_cases hab : Valid A a b <;> by_cases hcd : Valid A c d
    · let p := f.mapPair (mkPair a b hab)
      let q := f.mapPair (mkPair c d hcd)
      have hs := (tree_valid_iff.mp p.property).1
      have ht := (tree_valid_iff.mp q.property).1
      have hp := mark_split hends (hF a) (hF b) hs (split_spec p) (m a) (m b)
      have hq := mark_split hends (hF c) (hF d) ht (split_spec q) (m c) (m d)
      exact (tree_cmp_of_splits (a := mark lo hi (m a) (f a)) (b := mark lo hi (m b) (f b)) (c := mark lo hi (m c) (f c)) (d := mark lo hi (m d) (f d)) hs ht hp hq).trans ((tree_cmp_iff p q).symm.trans (f.cmp_iff _ _ _ _))
    all_goals
      have noValid (x y : V) (hn : ¬ Valid A x y) :
          ¬ Valid (tree ℚ) (mark lo hi (m x) (f x)) (mark lo hi (m y) (f y)) := by
        intro h
        have ⟨he,hne⟩ := tree_valid_iff.mp h
        have hc : (f x).1 = (f y).1 := he
        apply hne
        have eq : x = y := by
          by_contra hh
          exact hn ((f.valid_iff x y).mp (tree_valid_iff.mpr ⟨hc,fun hword => hh (f.injective (Prod.ext hc hword))⟩))
        subst y
        rfl
      constructor
      · intro h
        obtain ⟨h1,h2⟩ := (goodTree ℚ).valid _ _ _ _ h
        first | exact False.elim (noValid a b hab h1) | exact False.elim (noValid c d hcd h2)
      · intro h
        obtain ⟨h1,h2⟩ := hA.valid a b c d h
        contradiction

theorem rationalStrongAmalgamation [Finite V] [Finite W] [Finite X]
    (hA : Good A) (hB : Good B) (hC : Good C) (e : Emb A B) (f : Emb A C) :
    ∃ g : Emb B (tree ℚ), ∃ k : Emb C (tree ℚ), g.comp e = k.comp f ∧
      ∀ x y, g x = k y → ∃ a, x = e a ∧ y = f a := by
  classical
  let : Fintype W := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let : LinearOrder (Level A) := levelOrder A hA
  let : LinearOrder (Level B) := levelOrder B hB
  let : LinearOrder (Level C) := levelOrder C hC
  obtain ⟨hB'⟩ := finiteLevelsIntoRat hB
  let hA' := (levelMap hA hB e).trans hB'
  let : Fintype (Level B) := Fintype.ofFinite _
  obtain ⟨hC',compat,_⟩ := extendIntoRatAvoid (levelMap hA hC f) hA' (Finset.univ.image hB')
  obtain ⟨base,base_eq⟩ := embedWithLevels hA hA'
  obtain ⟨g,g_eq,_⟩ := extendWithLevels hA hB e base hB' (fun l => (base_eq l).symm)
  obtain ⟨k,k_eq,_⟩ := extendWithLevels hA hC f base hC' (fun l => (compat l).trans (base_eq l).symm)
  let F : Finset ℚ := (Finset.univ.biUnion (fun x => (g x).2)) ∪
    (Finset.univ.biUnion (fun y => (k y).2))
  have hg (x : W) : (g x).2 ⊆ F := by intro i hi; simp only [F,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]; exact Or.inl ⟨x,hi⟩
  have hk (y : X) : (k y).2 ⊆ F := by intro i hi; simp only [F,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]; exact Or.inr ⟨y,hi⟩
  obtain ⟨lo,hi,_,hF⟩ := finiteSetExtremes F
  let g' := markedEmbedding hB g F hg lo hi hF (fun _ => false)
  let k' := markedEmbedding hC k F hk lo hi hF (fun y => decide (y ∉ Set.range f))
  have kg (a : V) : k' (f a) = g' (e a) := by
    have H : f a ∈ Set.range f := ⟨a,rfl⟩
    have he := congrArg (fun z : Emb A (tree ℚ) => z a) g_eq
    have hf := congrArg (fun z : Emb A (tree ℚ) => z a) k_eq
    change g (e a) = base a at he
    change k (f a) = base a at hf
    change mark lo hi (decide (f a ∉ Set.range f)) (k (f a)) = mark lo hi false (g (e a))
    rw [show decide (f a ∉ Set.range f) = false from decide_eq_false (not_not_intro H),he,hf]
  refine ⟨g',k',Emb.ext (fun a => (kg a).symm),?_⟩
  intro x y he
  have hy : y ∈ Set.range f := by
    by_contra hn
    let tag := if (k y).1 = .red then hi else lo
    have htag : tag ∈ (k' y).2 := by
      change tag ∈ (mark lo hi (decide (y ∉ Set.range f)) (k y)).2
      rw [show decide (y ∉ Set.range f) = true from decide_eq_true hn]
      exact Finset.mem_insert_self _ _
    have htag' : tag ∈ (g x).2 := by rw [← he] at htag; exact htag
    have HH := hF tag (hg x htag')
    unfold tag at HH
    split at HH
    · exact lt_irrefl _ HH.2
    · exact lt_irrefl _ HH.1
  obtain ⟨a,rfl⟩ := hy
  exact ⟨a,g'.injective (he.trans (kg a)),rfl⟩

/-- A finite induced substructure of the rational tree provides the strong amalgam. -/
theorem strongAmalgamation [Finite V] [Finite W] [Finite X]
    (hA : Good A) (hB : Good B) (hC : Good C) (e : Emb A B) (f : Emb A C) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rel Y), Good D ∧
      ∃ g : Emb B D, ∃ k : Emb C D, g.comp e = k.comp f ∧
        ∀ x y, g x = k y → ∃ a, x = e a ∧ y = f a := by
  classical
  let : Fintype W := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  obtain ⟨g,k,hcompat,hstrong⟩ := rationalStrongAmalgamation hA hB hC e f
  let S : Finset (Leaf ℚ) := (Finset.univ.image g) ∪ (Finset.univ.image k)
  let D := pull (tree ℚ) (fun y : ↑S => y.val)
  let i : Emb D (tree ℚ) := pullEmb (tree ℚ) ⟨_,Subtype.val_injective⟩
  let g' : Emb B D :=
    { toEmbedding := ⟨fun x => ⟨g x,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
        fun a b h => g.injective (congrArg Subtype.val h)⟩
      red_iff := g.red_iff
      cmp_iff := g.cmp_iff }
  let k' : Emb C D :=
    { toEmbedding := ⟨fun y => ⟨k y,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
        fun a b h => k.injective (congrArg Subtype.val h)⟩
      red_iff := k.red_iff
      cmp_iff := k.cmp_iff }
  refine ⟨↑S,inferInstance,D,?_,g',k',?_,?_⟩
  · exact (goodTree ℚ).of_emb i
  · apply Emb.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun z : Emb A (tree ℚ) => z a) hcompat
  · intro x y h
    exact hstrong x y (congrArg Subtype.val h)

end TwoTrees
