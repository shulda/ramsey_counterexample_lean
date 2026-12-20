import TwoTrees.AlgebraicClosure

open FirstOrder

namespace TwoTrees

private def Earlier (c : Side) (q : ℚ) (closed : Bool) (j : ℚ) : Prop :=
  sideLT c j q ∨ closed = false ∧ j = q

/-- Agreement on every coordinate before the boundary, including the boundary for an open ball. -/
def ball (a : Limit) (q : ℚ) (closed : Bool) : Set Limit :=
  {x | x.1 = a.1 ∧ ∀ j, Earlier a.1 q closed j → (j ∈ x.2 ↔ j ∈ a.2)}

def sideSet (c : Side) : Set Limit := {x | x.1 = c}

theorem center_mem_ball (a : Limit) (q : ℚ) (closed : Bool) : a ∈ ball a q closed :=
  ⟨rfl, fun _ _ => Iff.rfl⟩

private theorem earlier_mono {c : Side} {q r : ℚ} (h : sideLT c q r) (b d : Bool) :
    ∀ j, Earlier c q b j → Earlier c r d j := by
  rintro j (hs | ⟨_, rfl⟩)
  · exact Or.inl (sideLT_trans hs h)
  · exact Or.inl h

theorem recenter_ball {a x : Limit} {q : ℚ} {closed : Bool} (hx : x ∈ ball a q closed) :
    ball a q closed = ball x q closed := by
  ext y
  change _ ∧ _ ↔ (y.1 = x.1) ∧ _
  rw [hx.1]
  constructor <;> rintro ⟨hy, h⟩ <;> refine ⟨hy, fun j hj => ?_⟩
  · exact (h j hj).trans (hx.2 j hj).symm
  · exact (h j hj).trans (hx.2 j hj)

private theorem subset_ball_of_earlier {a : Limit} {q r : ℚ} {b d : Bool}
    (h : ∀ j, Earlier a.1 q b j → Earlier a.1 r d j) :
    ball a r d ⊆ ball a q b :=
  fun _ hx => ⟨hx.1, fun j hj => hx.2 j (h j hj)⟩

private theorem common_center_nested (a : Limit) (q r : ℚ) (b d : Bool) :
    ball a q b ⊆ ball a r d ∨ ball a r d ⊆ ball a q b := by
  rcases sideLT_trichotomy a.1 q r with h | rfl | h
  · exact Or.inr (subset_ball_of_earlier (earlier_mono h b d))
  · cases b <;> cases d
    · exact Or.inl Set.Subset.rfl
    · exact Or.inl (subset_ball_of_earlier (fun _ h => Or.inl (h.resolve_right (by simp))))
    · exact Or.inr (subset_ball_of_earlier (fun _ h => Or.inl (h.resolve_right (by simp))))
    · exact Or.inl Set.Subset.rfl
  · exact Or.inl (subset_ball_of_earlier (earlier_mono h d b))

/-- The two sorts, singletons, and all open and closed balls form a directed family. -/
inductive BallFamily : Set Limit → Prop
  | sphere (a : Limit) (q : ℚ) (closed : Bool) : BallFamily (ball a q closed)
  | side (c : Side) : BallFamily (sideSet c)
  | point (a : Limit) : BallFamily {a}
  | empty : BallFamily ∅

theorem directedBalls {U V : Set Limit} (hU : BallFamily U) (hV : BallFamily V) :
    U ⊆ V ∨ V ⊆ U ∨ Disjoint U V := by
  by_cases h : Disjoint U V
  · exact Or.inr (Or.inr h)
  · obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp h
    cases hU <;> cases hV
    · rw [recenter_ball hx, recenter_ball hy]
      rcases common_center_nested x _ _ _ _ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inl (fun y hy' => hy'.1.trans (hx.1.symm.trans hy))
    · exact Or.inr (Or.inl (Set.singleton_subset_iff.mpr (hy ▸ hx)))
    · exact hy.elim
    · exact Or.inr (Or.inl (fun _ hx' => hx'.1.trans (hy.1.symm.trans hx)))
    · exact Or.inl (fun _ hx' => hx'.trans (hx.symm.trans hy))
    · exact Or.inr (Or.inl (Set.singleton_subset_iff.mpr (hy ▸ hx)))
    · exact hy.elim
    · exact Or.inl (Set.singleton_subset_iff.mpr (hx ▸ hy))
    · exact Or.inl (Set.singleton_subset_iff.mpr (hx ▸ hy))
    · exact Or.inl (Set.singleton_subset_iff.mpr (hx ▸ hy))
    · exact hy.elim
    all_goals exact hx.elim

theorem mem_ball_valid {a x : Limit} {q : ℚ} {closed : Bool}
    (p : Valid (tree ℚ) x a) :
    x ∈ ball a q closed ↔
      (if closed then ¬ sideLT a.1 (dist p) q else sideLT a.1 q (dist p)) := by
  have he := (tree_valid_iff.mp p).1
  have hs := dist_spec p
  rw [he] at hs
  constructor
  · intro hm
    cases closed
    · simp only [Bool.false_eq_true, ite_false]
      rcases sideLT_trichotomy a.1 q (dist p) with hl | hq | hl
      · exact hl
      · exact (hs.1 (hm.2 _ (Or.inr ⟨rfl, hq.symm⟩))).elim
      · exact (hs.1 (hm.2 _ (Or.inl hl))).elim
    · simp only [ite_true]
      exact fun h => hs.1 (hm.2 _ (Or.inl h))
  · intro h
    refine ⟨he, ?_⟩
    intro j hj
    cases closed
    · simp only [Bool.false_eq_true, ite_false] at h
      rcases hj with hj | ⟨_, rfl⟩
      · exact hs.2 j (sideLT_trans hj h)
      · exact hs.2 _ h
    · simp only [ite_true] at h
      have hj' : sideLT a.1 j q := by simpa [Earlier] using hj
      rcases sideLT_trichotomy a.1 j (dist p) with hl | rfl | hl
      · exact hs.2 _ hl
      · exact (h hj').elim
      · exact (h (sideLT_trans hl hj')).elim

private def atomEq {J : Type*} (x y : J) : Lang.Formula J :=
  (Language.Term.var x).equal (Language.Term.var y)

private def atomRed {J : Type*} (a : J) : Lang.Formula J :=
  Language.Relations.formula (L := Lang) Sym.unary (fun _ => Language.Term.var a)

private def atomCmp {J : Type*} (a b c d : J) : Lang.Formula J :=
  Language.Relations.formula (L := Lang) Sym.compare
    ![Language.Term.var a, Language.Term.var b, Language.Term.var c, Language.Term.var d]

private def atomValid {J : Type*} (a b : J) : Lang.Formula J :=
  (atomEq a b).not ⊓ (atomRed a).iff (atomRed b)

private theorem realize_atomEq {J : Type*} (v : J → Limit) (a b : J) :
    (atomEq a b).Realize v ↔ v a = v b := by
  simp [atomEq, Language.Formula.realize_equal, Language.Term.realize_var]

private theorem realize_atomRed {J : Type*} (v : J → Limit) (a : J) :
    (atomRed a).Realize v ↔ (v a).1 = .red := by
  exact (Language.Formula.realize_rel (L := Lang) (R := Sym.unary)).trans Iff.rfl

private theorem realize_atomCmp {J : Type*} (v : J → Limit) (a b c d : J) :
    (atomCmp a b c d).Realize v ↔ (tree ℚ).cmp (v a) (v b) (v c) (v d) := by
  exact (Language.Formula.realize_rel (L := Lang) (R := Sym.compare)).trans Iff.rfl

private theorem realize_atomValid {J : Type*} (v : J → Limit) (a b : J) :
    (atomValid a b).Realize v ↔ Valid (tree ℚ) (v a) (v b) := by
  simp [atomValid, Language.Formula.realize_inf, Language.Formula.realize_not,
    Language.Formula.realize_iff, realize_atomEq, realize_atomRed, Valid, tree]

def sideFormula {J : Type*} (c : Side) (x : J) : Lang.Formula J :=
  match c with
  | .red => atomRed x
  | .blue => (atomRed x).not

theorem realize_sideFormula {J : Type*} (v : J → Limit) (c : Side) (x : J) :
    (sideFormula c x).Realize v ↔ v x ∈ sideSet c := by
  cases c
  · exact realize_atomRed v x
  · simp only [sideFormula, Language.Formula.realize_not, realize_atomRed]
    change (¬ (v x).1 = .red) ↔ (v x).1 = .blue
    cases (v x).1 <;> simp

/-- Formula for a ball whose radius is the split of the two witness parameters. -/
def ballFormula {J : Type*} (closed : Bool) (x a p r : J) : Lang.Formula J :=
  let before := atomCmp x a p r
  let after := atomCmp p r x a
  atomValid p r ⊓
    (atomEq x a ⊔ (atomValid x a ⊓
      ((sideFormula .red a ⊓ (if closed then after else before.not)) ⊔
       (sideFormula .blue a ⊓ (if closed then before else after.not)))))

theorem realize_ballFormula {J : Type*} (v : J → Limit) (closed : Bool) (x a p r : J) :
    (ballFormula closed x a p r).Realize v ↔
      ∃ h : Valid (tree ℚ) (v p) (v r), v x ∈ ball (v a) (dist h) closed := by
  by_cases hr : Valid (tree ℚ) (v p) (v r)
  · rw [show (∃ h : Valid (tree ℚ) (v p) (v r), v x ∈ ball (v a) (dist h) closed) ↔
        v x ∈ ball (v a) (dist hr) closed from ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩]
    by_cases hxa : v x = v a
    · simp only [ballFormula, Language.Formula.realize_inf, Language.Formula.realize_sup,
        realize_atomEq, realize_atomValid, hxa, hr, true_and, true_or, true_iff]
      exact center_mem_ball _ _ _
    · by_cases hv : Valid (tree ℚ) (v x) (v a)
      · have hc : ∀ c, v a ∈ sideSet c ↔ (v a).1 = c := fun _ => Iff.rfl
        cases closed <;> cases ha : (v a).1 <;>
          simp [ballFormula, Language.Formula.realize_inf, Language.Formula.realize_sup,
          Language.Formula.realize_not, realize_atomEq, realize_atomValid, realize_sideFormula,
          realize_atomCmp, dist_cmp hv hr, dist_cmp hr hv, mem_ball_valid hv, hc, hxa, hr, hv, ha,
          sideLT]
      · simp only [ballFormula, Language.Formula.realize_inf, Language.Formula.realize_sup,
          realize_atomEq, realize_atomValid, hr, true_and, hxa, hv, false_and, false_or, false_iff]
        intro hm
        exact hv ⟨hxa, (side_eq_iff _ _).mpr hm.1⟩
  · simp [ballFormula, Language.Formula.realize_inf, realize_atomValid, hr]


/-- The finite list of instances available for a tuple indexed by `J`. -/
inductive BallAtom (J : Type*) where
  | side (c : Side)
  | point (a : J)
  | sphere (closed : Bool) (a p r : J)
  deriving Fintype

def atomFormula {J : Type*} : BallAtom J → Lang.Formula (Option J)
  | .side c => sideFormula c none
  | .point a => atomEq none (some a)
  | .sphere closed a p r => ballFormula closed none (some a) (some p) (some r)

theorem atomFormula_ballFamily {J : Type*} (b : J → Limit) (a : BallAtom J) :
    BallFamily (unaryRealization (atomFormula a) b) := by
  classical
  cases a with
  | side c =>
      have he : unaryRealization (atomFormula (.side c)) b = sideSet c := by
        ext x
        exact realize_sideFormula (fun i => i.elim x b) c none
      rw [he]
      exact BallFamily.side c
  | point a =>
      have he : unaryRealization (atomFormula (.point a)) b = {b a} := by
        ext x
        exact realize_atomEq (fun i => i.elim x b) none (some a)
      rw [he]
      exact BallFamily.point _
  | sphere closed a p r =>
      by_cases h : Valid (tree ℚ) (b p) (b r)
      · have he : unaryRealization (atomFormula (.sphere closed a p r)) b =
            ball (b a) (dist h) closed := by
          ext x
          have hb := realize_ballFormula (fun i => i.elim x b) closed none (some a) (some p) (some r)
          exact hb.trans ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨h, hx⟩⟩
        rw [he]
        exact BallFamily.sphere _ _ _
      · have he : unaryRealization (atomFormula (.sphere closed a p r)) b = ∅ := by
          ext x
          have hb := realize_ballFormula (fun i => i.elim x b) closed none (some a) (some p) (some r)
          exact hb.trans ⟨fun ⟨hv, _⟩ => (h hv).elim, False.elim⟩
        rw [he]
        exact BallFamily.empty

private theorem same_atoms_orbit {J : Type*} [Fintype J] (b : J → Limit) {x y : Limit}
    (h : ∀ a : BallAtom J, x ∈ unaryRealization (atomFormula a) b ↔
      y ∈ unaryRealization (atomFormula a) b) :
    Orbit (Finset.univ.image b) x y := by
  classical
  let S := Finset.univ.image b
  have hside : y.1 = x.1 := by
    have h' := h (.side x.1)
    change (sideFormula x.1 none).Realize (fun i => i.elim x b) ↔
      (sideFormula x.1 none).Realize (fun i => i.elim y b) at h'
    rw [realize_sideFormula, realize_sideFormula] at h'
    exact h'.mp rfl
  have hpoint (i : J) : x = b i ↔ y = b i := by
    have h' := h (.point i)
    change (atomEq none (some i)).Realize (fun j => j.elim x b) ↔
      (atomEq none (some i)).Realize (fun j => j.elim y b) at h'
    rwa [realize_atomEq, realize_atomEq] at h'
  change Orbit S x y
  by_cases hx : x ∈ S
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨FirstOrder.Language.Equiv.refl Lang Limit, fun _ _ => rfl, ((hpoint i).mp rfl).symm⟩
  · by_cases hnear : ∃ a ∈ S, Valid (tree ℚ) x a
    · obtain ⟨a, p, ha⟩ := existsNearest S x hnear
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha.1
      have hy : y ≠ a := fun e => p.1 ((hpoint i).mpr (e.trans hi.symm) |>.trans hi)
      have hs := (tree_valid_iff.mp p).1
      have q : Valid (tree ℚ) y a := ⟨hy, (side_eq_iff _ _).mpr (hside.trans hs)⟩
      apply (orbit_iff_cut hx ha y).mpr
      refine ⟨q, ?_⟩
      intro d hd
      obtain ⟨l, hl, r, hr, hsplit, rfl⟩ := mem_supportLevels.mp hd
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hr
      have compare_ball (closed : Bool) :
          x ∈ ball a (dist hsplit) closed ↔ y ∈ ball a (dist hsplit) closed := by
        rw [← hi]
        have e₁ := realize_ballFormula (fun j => j.elim x b) closed none (some i) (some k) (some k')
        have e₂ := realize_ballFormula (fun j => j.elim y b) closed none (some i) (some k) (some k')
        exact (e₁.trans ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨hsplit, hw⟩⟩).symm.trans
          ((h (.sphere closed i k k')).trans (e₂.trans ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨hsplit, hw⟩⟩))
      have hc := (mem_ball_valid p).symm.trans ((compare_ball true).trans (mem_ball_valid q))
      have ho := (mem_ball_valid p).symm.trans ((compare_ball false).trans (mem_ball_valid q))
      cases hside' : a.1 <;> simp [hside', sideLT] at hc ho
      · exact ⟨by simpa using ho.not, hc⟩
      · exact ⟨hc, by simpa using ho.not⟩
    · apply orbit_no_same hx _ hside
      intro a ha he
      exact hnear ⟨a, ha, ⟨fun eq => hx (eq ▸ ha), (side_eq_iff _ _).mpr he.symm⟩⟩

abbrev BallPattern (J : Type*) := BallAtom J → Bool

private noncomputable def ballPattern {J : Type*} (b : J → Limit) (x : Limit) :
    BallPattern J := by
  classical
  exact fun a => decide (x ∈ unaryRealization (atomFormula a) b)

private theorem ballPattern_eq {J : Type*} (b : J → Limit) {x y : Limit} :
    ballPattern b x = ballPattern b y ↔
      ∀ a : BallAtom J, x ∈ unaryRealization (atomFormula a) b ↔
        y ∈ unaryRealization (atomFormula a) b := by
  classical
  rw [funext_iff]
  simp [ballPattern, decide_eq_decide]

noncomputable def ballCell {J : Type*} [Fintype J] (p : BallPattern J) :
    Lang.Formula (Option J) :=
  Language.Formula.iInf fun a : BallAtom J =>
    if p a then atomFormula a else (atomFormula a).not

noncomputable def ballNormalForm {J : Type*} [Fintype J] (s : BallPattern J → Bool) :
    Lang.Formula (Option J) :=
  Language.Formula.iSup fun p : {p : BallPattern J // s p = true} => ballCell p.val

private theorem realize_ballCell {J : Type*} [Fintype J] (b : J → Limit) (x : Limit)
    (p : BallPattern J) : x ∈ unaryRealization (ballCell p) b ↔ ballPattern b x = p := by
  classical
  change (ballCell p).Realize (fun i => i.elim x b) ↔ _
  rw [ballCell, Language.Formula.realize_iInf, funext_iff]
  apply forall_congr'
  intro a
  change (if p a then atomFormula a else (atomFormula a).not).Realize _ ↔
    decide ((atomFormula a).Realize (fun i => i.elim x b)) = p a
  cases p a <;> simp [Language.Formula.realize_not]

theorem realize_ballNormalForm {J : Type*} [Fintype J] (b : J → Limit) (x : Limit)
    (s : BallPattern J → Bool) :
    x ∈ unaryRealization (ballNormalForm s) b ↔ s (ballPattern b x) = true := by
  change (ballNormalForm s).Realize (fun i => i.elim x b) ↔ _
  rw [ballNormalForm, Language.Formula.realize_iSup]
  constructor
  · rintro ⟨⟨p, hp⟩, h⟩
    rwa [(realize_ballCell b x p).mp h]
  · intro h
    exact ⟨⟨ballPattern b x, h⟩, (realize_ballCell b x _).mpr rfl⟩

/-- Every invariant unary set is a union of cells of a fixed finite family of ball instances. -/
theorem unaryBoolean {J : Type*} [Fintype J] (b : J → Limit) {X : Set Limit}
    (hX : OrbitInvariant (Finset.univ.image b) X) :
    ∃ s : BallPattern J → Bool, X = unaryRealization (ballNormalForm s) b := by
  classical
  let s (p : BallPattern J) := decide (∃ x ∈ X, ballPattern b x = p)
  refine ⟨s, ?_⟩
  ext x
  rw [realize_ballNormalForm]
  simp only [s, decide_eq_true_eq]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact (hX (same_atoms_orbit b (ballPattern_eq b |>.mp he))).mp hy


private noncomputable def forallUnary {J : Type*} (φ : Lang.Formula (Option J)) :
    Lang.Formula J :=
  Language.Formula.iAlls Unit (φ.relabel (fun j => j.elim (Sum.inr ()) Sum.inl))

private theorem realize_forallUnary {J M : Type*} [Lang.Structure M]
    (φ : Lang.Formula (Option J)) (b : J → M) :
    (forallUnary φ).Realize b ↔ ∀ x : M, φ.Realize (fun i => i.elim x b) := by
  rw [forallUnary, Language.Formula.realize_iAlls]
  constructor
  · intro h x
    have hh := Language.Formula.realize_relabel.mp (h fun _ => x)
    convert hh using 1
    funext j
    cases j <;> rfl
  · intro h x
    apply Language.Formula.realize_relabel.mpr
    convert h (x ()) using 1
    funext j
    cases j <;> rfl

private theorem transfer_forall {J : Type*} [Finite J] (φ : Lang.Formula J)
    (hφ : ∀ b : J → Limit, φ.Realize b) (M : Type*) [Lang.Structure M]
    [M ⊨ Lang.completeTheory Limit] : ∀ b : J → M, φ.Realize b := by
  let ψ : Lang.Sentence := Language.Formula.iAlls J (φ.relabel (Sum.inr : J → Empty ⊕ J))
  have hψ : Limit ⊨ ψ := by
    change Language.Formula.Realize ψ (default : Empty → Limit)
    apply (Language.Formula.realize_iAlls (v := (default : Empty → Limit))).mpr
    intro b
    exact Language.Formula.realize_relabel.mpr (hφ b)
  have hM : M ⊨ ψ :=
    (Lang.completeTheory Limit).realize_sentence_of_mem (Language.mem_completeTheory.mpr hψ)
  change Language.Formula.Realize ψ (default : Empty → M) at hM
  intro b
  have hr := (Language.Formula.realize_iAlls (v := (default : Empty → M))).mp hM b
  have hh := Language.Formula.realize_relabel.mp hr
  exact hh

private noncomputable def directedSentencePart {J : Type*}
    (φ ψ : Lang.Formula (Option J)) : Lang.Formula J :=
  forallUnary (φ.imp ψ) ⊔ forallUnary (ψ.imp φ) ⊔ forallUnary (φ ⊓ ψ).not

private theorem realize_directedSentencePart {J M : Type*} [Lang.Structure M]
    (φ ψ : Lang.Formula (Option J)) (b : J → M) :
    (directedSentencePart φ ψ).Realize b ↔
      let U : Set M := {x | φ.Realize (fun i => i.elim x b)}
      let V : Set M := {x | ψ.Realize (fun i => i.elim x b)}
      U ⊆ V ∨ V ⊆ U ∨ Disjoint U V := by
  classical
  simp only [directedSentencePart, Language.Formula.realize_sup, realize_forallUnary,
    Language.Formula.realize_not, Language.Formula.realize_inf, Language.Formula.realize_imp,
    Set.disjoint_left]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (fun x hx => h x hx)
    · exact Or.inr (Or.inl (fun x hx => h x hx))
    · exact Or.inr (Or.inr (fun x hx hy => h x ⟨hx, hy⟩))
  · rintro (h | h | h)
    · exact Or.inl (Or.inl (fun _ hx => h hx))
    · exact Or.inl (Or.inr (fun _ hx => h hx))
    · exact Or.inr (fun x hh => h hh.1 hh.2)

/-- The ball formulas define a directed family in every model of the complete theory. -/
theorem directedBalls_models {J : Type*} [Finite J] (a a' : BallAtom J)
    (M : Type*) [Lang.Structure M] [M ⊨ Lang.completeTheory Limit] (b : J → M) :
    let U : Set M := {x | (atomFormula a).Realize (fun i => i.elim x b)}
    let V : Set M := {x | (atomFormula a').Realize (fun i => i.elim x b)}
    U ⊆ V ∨ V ⊆ U ∨ Disjoint U V :=
  (realize_directedSentencePart _ _ _).mp
    (transfer_forall (directedSentencePart (atomFormula a) (atomFormula a'))
      (fun p => (realize_directedSentencePart _ _ _).mpr
        (directedBalls (atomFormula_ballFamily p a) (atomFormula_ballFamily p a'))) M b)

/-- A finite disjunction of equivalences witnessing uniformity over the parameter tuple. -/
noncomputable def normalFormCover {J : Type*} [Fintype J] (φ : Lang.Formula (Option J)) :
    Lang.Formula J :=
  Language.Formula.iSup fun s : BallPattern J → Bool =>
    forallUnary (φ.iff (ballNormalForm s))

private theorem realize_normalFormCover {J M : Type*} [Fintype J] [Lang.Structure M]
    (φ : Lang.Formula (Option J)) (b : J → M) :
    (normalFormCover φ).Realize b ↔ ∃ s : BallPattern J → Bool, ∀ x : M,
      (φ.Realize (fun i => i.elim x b) ↔ (ballNormalForm s).Realize (fun i => i.elim x b)) := by
  simp only [normalFormCover, Language.Formula.realize_iSup, realize_forallUnary,
    Language.Formula.realize_iff]

/-- Every unary formula admits a Boolean combination of the ball instances in every model
of the complete theory, with a fixed finite list of candidate combinations. -/
theorem unaryBoolean_models {J : Type*} [Fintype J] (φ : Lang.Formula (Option J))
    (M : Type*) [Lang.Structure M] [M ⊨ Lang.completeTheory Limit] (b : J → M) :
    ∃ s : BallPattern J → Bool, ∀ x : M,
      (φ.Realize (fun i => i.elim x b) ↔ (ballNormalForm s).Realize (fun i => i.elim x b)) := by
  classical
  apply (realize_normalFormCover φ b).mp
  apply transfer_forall (normalFormCover φ) _ M b
  intro p
  apply (realize_normalFormCover φ p).mpr
  obtain ⟨s, hs⟩ := unaryBoolean p
    (unaryRealization_invariant φ p (Finset.univ.image p)
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨s, fun x => Set.ext_iff.mp hs x⟩

/-- Directedness across two independent parameter tuples (possibly of different
lengths), as required for the formula family in VC-minimality. -/
theorem directedBalls_twoTuples {J K : Type} [Finite J] [Finite K]
    (a : BallAtom J) (a' : BallAtom K)
    (M : Type) [Lang.Structure M] [M ⊨ Lang.completeTheory Limit]
    (b : J → M) (b' : K → M) :
    let U : Set M := {x | (atomFormula a).Realize (fun i => i.elim x b)}
    let V : Set M := {x | (atomFormula a').Realize (fun i => i.elim x b')}
    U ⊆ V ∨ V ⊆ U ∨ Disjoint U V := by
  let i : Option J → Option (J ⊕ K) := Option.map Sum.inl
  let j : Option K → Option (J ⊕ K) := Option.map Sum.inr
  let φ := (atomFormula a).relabel i
  let ψ := (atomFormula a').relabel j
  have he {N : Type} [Lang.Structure N] (p : J ⊕ K → N) (x : N) :
      φ.Realize (fun z => z.elim x p) ↔
        (atomFormula a).Realize (fun z => z.elim x (p ∘ Sum.inl)) := by
    rw [Language.Formula.realize_relabel]
    have h : (fun z : Option (J ⊕ K) => z.elim x p) ∘ i = (fun z => z.elim x (p ∘ Sum.inl)) := by funext z; cases z <;> rfl
    rw [h]
  have he' {N : Type} [Lang.Structure N] (p : J ⊕ K → N) (x : N) :
      ψ.Realize (fun z => z.elim x p) ↔
        (atomFormula a').Realize (fun z => z.elim x (p ∘ Sum.inr)) := by
    rw [Language.Formula.realize_relabel]
    have h : (fun z : Option (J ⊕ K) => z.elim x p) ∘ j = (fun z => z.elim x (p ∘ Sum.inr)) := by funext z; cases z <;> rfl
    rw [h]
  have H := transfer_forall (directedSentencePart φ ψ)
    (fun p => (realize_directedSentencePart _ _ _).mpr (by
      have h := directedBalls (atomFormula_ballFamily (p ∘ Sum.inl) a)
        (atomFormula_ballFamily (p ∘ Sum.inr) a')
      have h1 : {x | φ.Realize (fun z => z.elim x p)} = unaryRealization (atomFormula a) (p ∘ Sum.inl) :=
        Set.ext (he p)
      have h2 : {x | ψ.Realize (fun z => z.elim x p)} = unaryRealization (atomFormula a') (p ∘ Sum.inr) :=
        Set.ext (he' p)
      rw [h1,h2]
      exact h)) M (Sum.elim b b')
  have hh := (realize_directedSentencePart _ _ _).mp H
  have h1 : {x | φ.Realize (fun z => z.elim x (Sum.elim b b'))} =
      {x | (atomFormula a).Realize (fun z => z.elim x b)} := Set.ext (he _)
  have h2 : {x | ψ.Realize (fun z => z.elim x (Sum.elim b b'))} =
      {x | (atomFormula a').Realize (fun z => z.elim x b')} := Set.ext (he' _)
  rw [h1,h2] at hh
  exact hh

end TwoTrees
