import TwoTrees.Words

namespace TwoTrees
universe u v w
variable {V : Type u} {W : Type v} {I : Type w} [LinearOrder I]
variable {A : Rel V} {B : Rel W}

noncomputable def sideOf (A : Rel V) (x : V) : Side := by
  classical
  exact if A.red x then .red else .blue

@[simp] theorem sideOf_red (A : Rel V) (x : V) : sideOf A x = .red ↔ A.red x := by
  classical
  simp [sideOf]

theorem sideOf_eq {x y : V} : sideOf A x = sideOf A y ↔ (A.red x ↔ A.red y) := by
  rw [← side_eq_iff,sideOf_red,sideOf_red]

theorem valid_symm {x y : V} (h : Valid A x y) : Valid A y x := ⟨h.1.symm,h.2.symm⟩

def mkPair (x y : V) (h : Valid A x y) : Pair A := ⟨(x,y),h⟩

theorem level_swap (hA : Good A) {x y : V} (h : Valid A x y) :
    level (mkPair x y h) = level (mkPair y x (valid_symm h)) := by
  apply le_antisymm <;> rw [level_le_iff hA] <;> change A.cmp _ _ _ _
  · rw [hA.swap_right]
    exact hA.refl _ _ h
  · rw [hA.swap_left]
    exact hA.refl _ _ h

abbrev target (h : Level A ↪o I) {a b : V} (p : Valid A a b) := h (level (mkPair a b p))

theorem target_symm (hA : Good A) (h : Level A ↪o I) {a b : V} (p : Valid A a b) :
    target h p = target h (valid_symm p) := congrArg h (level_swap hA p)

theorem target_le (hA : Good A) (h : Level A ↪o I) {a b c d : V}
    (p : Valid A a b) (q : Valid A c d) :
    target h p ≤ target h q ↔ A.cmp a b c d := by
  rw [h.le_iff_le,level_le_iff hA]
  rfl

theorem target_triangle (hA : Good A) (h : Level A ↪o I) {a b c : V}
    (p : Valid A a b) (q : Valid A a c) (r : Valid A b c) :
    (target h p = target h q ∧ sideLT (sideOf A a) (target h p) (target h r)) ∨
    (target h q = target h r ∧ sideLT (sideOf A a) (target h q) (target h p)) ∨
    (target h r = target h p ∧ sideLT (sideOf A a) (target h r) (target h q)) := by
  classical
  have pq := target_le hA h p q
  have qp := target_le hA h q p
  have pr := target_le hA h p r
  have rp := target_le hA h r p
  have qr := target_le hA h q r
  have rq := target_le hA h r q
  by_cases ha : A.red a
  · have H := hA.triangle_red a b c p q r.1 ha
    simp only [TwoMin,tied,before,compare,← pq,← qp,← pr,← rp,← qr,← rq] at H
    simp only [sideOf,ite_eq_left ha,sideLT]
    rcases H with ⟨⟨h1,h2⟩,h3,h4⟩|⟨⟨h1,h2⟩,h3,h4⟩|⟨⟨h1,h2⟩,h3,h4⟩
    · exact Or.inl ⟨le_antisymm h1 h2,lt_of_not_ge h4⟩
    · exact Or.inr (Or.inl ⟨le_antisymm h1 h2,lt_of_not_ge h4⟩)
    · exact Or.inr (Or.inr ⟨le_antisymm h1 h2,lt_of_not_ge h4⟩)
  · have H := hA.triangle_blue a b c p q r.1 ha
    simp only [TwoMax,tied,before,compare,← pq,← qp,← pr,← rp,← qr,← rq] at H
    simp only [sideOf,ite_eq_right ha,sideLT]
    rcases H with ⟨⟨h1,h2⟩,h3,h4⟩|⟨⟨h1,h2⟩,h3,h4⟩|⟨⟨h1,h2⟩,h3,h4⟩
    · exact Or.inl ⟨le_antisymm h1 h2,lt_of_not_ge h4⟩
    · exact Or.inr (Or.inl ⟨le_antisymm h1 h2,lt_of_not_ge h4⟩)
    · exact Or.inr (Or.inr ⟨le_antisymm h1 h2,lt_of_not_ge h4⟩)

def RealizesOn (h : Level A ↪o I) (S : Finset V) (w : V → Word I) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ p : Valid A a b, SplitAt (sideOf A a) (w a) (w b) (target h p)

theorem realizes_insert [DecidableEq V] (hA : Good A) (h : Level A ↪o I) (S : Finset V)
    (w : V → Word I) (H : RealizesOn h S w) (v : V) (hv : v ∉ S) :
    ∃ w' : V → Word I, (∀ a ∈ S, w' a = w a) ∧ RealizesOn h (insert v S) w' := by
  classical
  let P := S.filter (fun a => Valid A v a)
  have old : ∀ a ∈ S, a ≠ v := fun a ha he => hv (he ▸ ha)
  have extWord (x : Word I) (hx : ∀ b ∈ S, ∀ p : Valid A v b,
      SplitAt (sideOf A v) x (w b) (target h p)) :
      ∃ w' : V → Word I, (∀ a ∈ S, w' a = w a) ∧ RealizesOn h (insert v S) w' := by
    let w' := Function.update w v x
    have same : ∀ a ∈ S, w' a = w a := by
      intro a ha
      simp [w',old a ha]
    refine ⟨w',same,?_⟩
    intro a ha b hb p
    rcases Finset.mem_insert.mp ha with ha|ha <;> rcases Finset.mem_insert.mp hb with hb|hb
    · subst a; subst b
      exact False.elim (p.1 rfl)
    · subst a
      rw [same b hb]
      simpa [w'] using hx b hb p
    · subst b
      rw [same a ha]
      have hp := hx a ha (valid_symm p)
      have hs := sideOf_eq.mpr p.2
      rw [← hs,← target_symm hA h p] at hp
      simpa [w'] using hp.symm
    · rw [same a ha,same b hb]
      exact H a ha b hb p
  by_cases hP : P.Nonempty
  · have Hvalid (a : ↑P) : Valid A v a.val := (Finset.mem_filter.mp a.property).2
    let dist : ↑P → I := fun a => target h (Hvalid a)
    have hu : (Finset.univ : Finset ↑P).Nonempty := by
      obtain ⟨a,ha⟩ := hP
      exact ⟨⟨a,ha⟩,Finset.mem_univ _⟩
    have best : ∃ a : ↑P, ∀ b : ↑P, ¬ sideLT (sideOf A v) (dist a) (dist b) := by
      cases hc : sideOf A v
      · obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ dist hu
        exact ⟨a,fun b => not_lt_of_ge (ha b (Finset.mem_univ _))⟩
      · obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ dist hu
        exact ⟨a,fun b => not_lt_of_ge (ha b (Finset.mem_univ _))⟩
    obtain ⟨a,ha⟩ := best
    apply extWord (flip (dist a) (w a.val))
    intro b hb p
    let b' : ↑P := ⟨b,Finset.mem_filter.mpr ⟨hb,p⟩⟩
    have hav := Hvalid a
    have hs : sideOf A v = sideOf A a.val := sideOf_eq.mpr hav.2
    have haS := (Finset.mem_filter.mp a.property).1
    by_cases hab : a.val = b
    · subst b
      exact (flip_split _ _ _).symm
    · have pab : Valid A a.val b := ⟨hab,hav.2.symm.trans p.2⟩
      have oldSplit := H a.val haS b hb pab
      rw [← hs] at oldSplit
      have tri := target_triangle hA h hav p pab
      have hbest : ¬ sideLT (sideOf A v) (target h hav) (target h p) := ha b'
      have newSplit := (flip_split (sideOf A v) (dist a) (w a.val)).symm
      change SplitAt _ _ _ (target h hav) at newSplit
      rcases tri with ⟨eq,hlt⟩|⟨eq,hlt⟩|⟨eq,hlt⟩
      · rw [← eq]
        exact newSplit.chain oldSplit hlt
      · rw [eq]
        exact (oldSplit.symm.chain newSplit.symm (eq ▸ hlt)).symm
      · exact False.elim (hbest (eq ▸ hlt))
  · apply extWord ∅
    intro b hb p
    exact False.elim (hP ⟨b,Finset.mem_filter.mpr ⟨hb,p⟩⟩)

theorem realizes_extend [DecidableEq V] (hA : Good A) (h : Level A ↪o I)
    (S F : Finset V) (w : V → Word I) (hw : RealizesOn h S w) :
    ∃ w' : V → Word I, (∀ a ∈ S, w' a = w a) ∧ RealizesOn h (F ∪ S) w' := by
  induction F using Finset.induction_on with
  | empty => exact ⟨w,fun _ _ => rfl,by simpa using hw⟩
  | @insert b F hb ih =>
    obtain ⟨w',same,hw'⟩ := ih
    rw [Finset.insert_union]
    by_cases hmem : b ∈ F ∪ S
    · exact ⟨w',same,by rwa [Finset.insert_eq_of_mem hmem]⟩
    · obtain ⟨w'',same',hw''⟩ := realizes_insert hA h (F ∪ S) w' hw' b hmem
      exact ⟨w'',fun a ha => (same' a (Finset.mem_union_right _ ha)).trans (same a ha),hw''⟩

noncomputable def embeddingOfRealizes [Fintype V] (hA : Good A) (h : Level A ↪o I)
    (w : V → Word I) (hw : RealizesOn h Finset.univ w) : Emb A (tree I) where
  toEmbedding := ⟨fun a => (sideOf A a,w a), by
    intro a b eq
    by_contra hn
    have hs := congrArg Prod.fst eq
    have hword := congrArg Prod.snd eq
    exact (hw a (Finset.mem_univ _) b (Finset.mem_univ _) ⟨hn,sideOf_eq.mp hs⟩).ne hword⟩
  red_iff a := sideOf_red A a
  cmp_iff a b c d := by
    classical
    by_cases hab : Valid A a b <;> by_cases hcd : Valid A c d
    · exact (tree_cmp_of_splits (sideOf_eq.mpr hab.2) (sideOf_eq.mpr hcd.2)
        (hw a (Finset.mem_univ _) b (Finset.mem_univ _) hab)
        (hw c (Finset.mem_univ _) d (Finset.mem_univ _) hcd)).trans (target_le hA h hab hcd)
    all_goals
      constructor
      · rintro ⟨hs,ht,i,j,hi,hj,_⟩
        have va : Valid A a b := ⟨fun eq => hi.ne (congrArg w eq),sideOf_eq.mp hs⟩
        have vc : Valid A c d := ⟨fun eq => hj.ne (congrArg w eq),sideOf_eq.mp ht⟩
        contradiction
      · intro H
        obtain ⟨va,vc⟩ := hA.valid a b c d H
        contradiction

theorem embeddingOfRealizes_levels [Fintype V] (hA : Good A) (h : Level A ↪o I)
    (w : V → Word I) (hw : RealizesOn h Finset.univ w) (l : Level A) :
    levelImage hA (embeddingOfRealizes hA h w hw) l = h l := by
  obtain ⟨p,rfl⟩ := level_surj l
  rw [levelImage_apply]
  exact (split_spec ((embeddingOfRealizes hA h w hw).mapPair p)).unique
    (hw _ (Finset.mem_univ _) _ (Finset.mem_univ _) p.property)

theorem extendWithLevels [Finite W] (hA : Good A) (hB : Good B)
    (e : Emb A B) (f : Emb A (tree I)) (h : Level B ↪o I)
    (compat : ∀ l, h (levelMap hA hB e l) = levelImage hA f l) :
    ∃ g : Emb B (tree I), g.comp e = f ∧ ∀ l, levelImage hB g l = h l := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let S : Finset W := Finset.univ.filter (fun b => ∃ a : V, e a = b)
  let w : W → Word I := fun b =>
    if H : ∃ a : V, e a = b then (f (Classical.choose H)).2 else ∅
  have he (a : V) : e a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,rfl⟩
  have ww (a : V) : w (e a) = (f a).2 := by
    have H : ∃ a' : V, e a' = e a := ⟨a,rfl⟩
    simp only [w,dite_eq_left H]
    rw [e.injective (Classical.choose_spec H)]
  have hs (a : V) : sideOf B (e a) = (f a).1 := by
    apply (side_eq_iff _ _).mp
    rw [sideOf_red,e.red_iff]
    exact (f.red_iff a).symm
  have hw : RealizesOn h S w := by
    intro a ha b hb p
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨y,rfl⟩ := (Finset.mem_filter.mp hb).2
    rw [ww,ww,hs]
    let q : Pair A := mkPair x y ((e.valid_iff x y).mp p)
    have H : target h p = split (f.mapPair q) := by
      have hh := compat (level q)
      rw [levelMap_apply,levelImage_apply] at hh
      exact hh
    rw [H]
    exact split_spec (f.mapPair q)
  obtain ⟨w',same,hw'⟩ := realizes_extend hB h S Finset.univ w hw
  have full : RealizesOn h Finset.univ w' := by simpa using hw'
  refine ⟨embeddingOfRealizes hB h w' full, ?_, embeddingOfRealizes_levels hB h w' full⟩
  apply Emb.ext
  intro a
  change (sideOf B (e a),w' (e a)) = f a
  exact Prod.ext (hs a) ((same _ (he a)).trans (ww a))

theorem embedWithLevels [Finite V] (hA : Good A) (h : Level A ↪o I) :
    ∃ f : Emb A (tree I), ∀ l, levelImage hA f l = h l := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have he : RealizesOn h ∅ (fun _ => ∅) := by simp [RealizesOn]
  obtain ⟨w,_,hw⟩ := realizes_extend hA h ∅ Finset.univ _ he
  have full : RealizesOn h Finset.univ w := by simpa using hw
  exact ⟨embeddingOfRealizes hA h w full,embeddingOfRealizes_levels hA h w full⟩

noncomputable def finiteOrderIso (L : Type u) [LinearOrder L] [Fintype L] :
    L ≃o Fin (Fintype.card L) :=
  (((Finset.univ : Finset L).orderIsoOfFin Finset.card_univ).trans
    ((Set.orderIsoOfEq _ _ Finset.coe_univ).trans OrderIso.Set.univ)).symm

theorem embedFull [Finite V] (hA : Good A) :
    ∃ n : ℕ, Nonempty (Emb A (T n)) := by
  classical
  let : LinearOrder (Level A) := levelOrder A hA
  let : Fintype (Level A) := Fintype.ofFinite _
  obtain ⟨f,_⟩ := embedWithLevels hA (finiteOrderIso (Level A)).toOrderEmbedding
  exact ⟨_,⟨f⟩⟩

end TwoTrees
