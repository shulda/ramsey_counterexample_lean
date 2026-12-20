import TwoTrees.Limit

open FirstOrder
namespace TwoTrees

def Orbit (S : Finset Limit) (v w : Limit) : Prop :=
  ∃ g : Aut, (∀ a ∈ S, g a = a) ∧ g v = w

theorem orbit_mono {S T : Finset Limit} {v w : Limit} (h : S ⊆ T) :
    Orbit T v w → Orbit S v w := by
  rintro ⟨g,hg,hw⟩
  exact ⟨g,fun a ha => hg a (h ha),hw⟩

noncomputable def dist {a b : Limit} (p : Valid (tree ℚ) a b) : ℚ := split (mkPair a b p)

theorem dist_spec {a b : Limit} (p : Valid (tree ℚ) a b) :
    SplitAt a.1 a.2 b.2 (dist p) := split_spec (mkPair a b p)

theorem dist_symm {a b : Limit} (p : Valid (tree ℚ) a b) :
    dist p = dist (valid_symm p) := by
  apply (dist_spec p).unique
  rw [(tree_valid_iff.mp p).1]
  exact (dist_spec (valid_symm p)).symm

theorem dist_cmp {a b c d : Limit} (p : Valid (tree ℚ) a b) (q : Valid (tree ℚ) c d) :
    (tree ℚ).cmp a b c d ↔ dist p ≤ dist q := tree_cmp_iff (mkPair a b p) (mkPair c d q)

noncomputable def supportLevels (S : Finset Limit) : Finset ℚ := by
  classical
  exact Finset.univ.image (fun p : {p : ↑S × ↑S // Valid (tree ℚ) p.1.val p.2.val} => dist p.property)

@[simp] theorem mem_supportLevels {S : Finset Limit} {q : ℚ} :
    q ∈ supportLevels S ↔ ∃ a ∈ S, ∃ b ∈ S, ∃ p : Valid (tree ℚ) a b, dist p = q := by
  classical
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    exact ⟨p.val.1.val,p.val.1.property,p.val.2.val,p.val.2.property,p.property,hp⟩
  · rintro ⟨a,ha,b,hb,p,rfl⟩
    let z : {p : ↑S × ↑S // Valid (tree ℚ) p.1.val p.2.val} := ⟨(⟨a,ha⟩,⟨b,hb⟩),p⟩
    exact Finset.mem_image_of_mem (fun p : {p : ↑S × ↑S // Valid (tree ℚ) p.1.val p.2.val} => dist p.property) (Finset.mem_univ z)

def SameCut (D : Finset ℚ) (s t : ℚ) : Prop :=
  ∀ d ∈ D, (s ≤ d ↔ t ≤ d) ∧ (d ≤ s ↔ d ≤ t)

theorem sameCut_eq {D : Finset ℚ} {s t d : ℚ} (h : SameCut D s t) (hd : d ∈ D) :
    (s = d ↔ t = d) := by
  have H := h d hd
  constructor <;> intro he
  · exact le_antisymm (H.1.mp he.le) (H.2.mp he.ge)
  · exact le_antisymm (H.1.mpr he.le) (H.2.mpr he.ge)

theorem sameCut_sideLT {D : Finset ℚ} {s t d : ℚ} (h : SameCut D s t) (hd : d ∈ D) (c : Side) :
    (sideLT c s d ↔ sideLT c t d) ∧ (sideLT c d s ↔ sideLT c d t) := by
  have H := h d hd
  cases c <;> simp only [sideLT,lt_iff_not_ge] <;> tauto

def Nearest (S : Finset Limit) (v a : Limit) (p : Valid (tree ℚ) v a) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, ∀ q : Valid (tree ℚ) v b, ¬ sideLT v.1 (dist p) (dist q)

theorem existsNearest (S : Finset Limit) (v : Limit)
    (H : ∃ a ∈ S, Valid (tree ℚ) v a) :
    ∃ a, ∃ p : Valid (tree ℚ) v a, Nearest S v a p := by
  classical
  let P := S.filter (Valid (tree ℚ) v)
  have hp : P.Nonempty := by
    obtain ⟨a,ha,hv⟩ := H
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hv⟩⟩
  let F (a : ↑P) := dist (Finset.mem_filter.mp a.property).2
  have hu : (Finset.univ : Finset ↑P).Nonempty := by
    obtain ⟨a,ha⟩ := hp
    exact ⟨⟨a,ha⟩,Finset.mem_univ _⟩
  have best : ∃ a : ↑P, ∀ b : ↑P, ¬ sideLT v.1 (F a) (F b) := by
    cases hc : v.1
    · obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ F hu
      exact ⟨a,fun b => by exact not_lt_of_ge (ha b (Finset.mem_univ _))⟩
    · obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ F hu
      exact ⟨a,fun b => by exact not_lt_of_ge (ha b (Finset.mem_univ _))⟩
  obtain ⟨a,ha⟩ := best
  refine ⟨a.val,(Finset.mem_filter.mp a.property).2,(Finset.mem_filter.mp a.property).1,?_⟩
  intro b hb q
  exact ha ⟨b,Finset.mem_filter.mpr ⟨hb,q⟩⟩

theorem nearest_splits {S : Finset Limit} {v a b : Limit}
    {p : Valid (tree ℚ) v a} (hn : Nearest S v a p) (hb : b ∈ S)
    (q : Valid (tree ℚ) a b) (hv : v ∉ S) :
    ∃ r : Valid (tree ℚ) v b, dist p ≠ dist q ∧
      (sideLT v.1 (dist p) (dist q) ∧ dist r = dist p ∨
       sideLT v.1 (dist q) (dist p) ∧ dist r = dist q) := by
  have hs := (tree_valid_iff.mp p).1
  have ht := (tree_valid_iff.mp q).1
  have r : Valid (tree ℚ) v b := ⟨fun h => hv (h ▸ hb), (side_eq_iff _ _).mpr (hs.trans ht)⟩
  have hq := dist_spec q
  rw [← hs] at hq
  have tri := split_triple (dist_spec p) (dist_spec r) hq
  rcases tri with ⟨h,hlt⟩|⟨h,hlt⟩|⟨h,hlt⟩
  · exact ⟨r,fun eq => by rw [eq] at hlt; cases hc : v.1 <;> simp [hc,sideLT] at hlt,Or.inl ⟨hlt,h.symm⟩⟩
  · exact ⟨r,fun eq => by rw [h,← eq] at hlt; cases hc : v.1 <;> simp [hc,sideLT] at hlt,
      Or.inr ⟨h ▸ hlt,h⟩⟩
  · exact False.elim (hn.2 b hb r (h ▸ hlt))

/-- The order map changing a single cut and fixing the witnessed levels. -/
noncomputable def moveCut (s t : ℚ) (d : ℚ) : ℚ := if d = s then t else d

theorem moveCut_fixed {D : Finset ℚ} {s t d : ℚ} (h : SameCut D s t) (hd : d ∈ D) :
    moveCut s t d = d := by
  unfold moveCut
  split
  · rename_i hds
    exact (sameCut_eq h hd).mp hds.symm
  · rfl

theorem moveCut_self (s t : ℚ) : moveCut s t s = t := by simp [moveCut]

theorem moveCut_le {D : Finset ℚ} {s t x y : ℚ} (h : SameCut D s t)
    (hx : x = s ∨ x ∈ D) (hy : y = s ∨ y ∈ D) :
    moveCut s t x ≤ moveCut s t y ↔ x ≤ y := by
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · simp
  · rw [moveCut_self,moveCut_fixed h hy]
    exact (h _ hy).1.symm
  · rw [moveCut_self,moveCut_fixed h hx]
    exact (h _ hx).2.symm
  · rw [moveCut_fixed h hx,moveCut_fixed h hy]

theorem orbit_iff_cut {S : Finset Limit} {v a : Limit} (hv : v ∉ S)
    {p : Valid (tree ℚ) v a} (hn : Nearest S v a p) (w : Limit) :
    Orbit S v w ↔ ∃ q : Valid (tree ℚ) w a, SameCut (supportLevels S) (dist p) (dist q) := by
  classical
  constructor
  · rintro ⟨g,hg,rfl⟩
    have q : Valid (tree ℚ) (g v) a := by
      rw [← hg a hn.1]
      exact ((ofFO g.toEmbedding).valid_iff _ _).mpr p
    refine ⟨q,?_⟩
    intro d hd
    obtain ⟨b,hb,c,hc,r,rfl⟩ := mem_supportLevels.mp hd
    rw [← dist_cmp p r,← dist_cmp q r,← dist_cmp r p,← dist_cmp r q]
    have h1 := aut_cmp g v a b c
    have h2 := aut_cmp g b c v a
    rw [hg a hn.1,hg b hb,hg c hc] at h1 h2
    exact ⟨h1.symm,h2.symm⟩
  · rintro ⟨q,hcut⟩
    have hside : w.1 = v.1 := (tree_valid_iff.mp q).1.trans (tree_valid_iff.mp p).1.symm
    have wa : w ≠ a := q.1
    have hw : w ∉ S := by
      intro hwS
      have hD : dist q ∈ supportLevels S := mem_supportLevels.mpr ⟨w,hwS,a,hn.1,q,rfl⟩
      have he := (sameCut_eq hcut hD).mpr rfl
      obtain ⟨r,hne,_⟩ := nearest_splits hn hwS (valid_symm q) hv
      exact hne (he.trans (dist_symm q))
    let i : Option ↑S → Limit := fun x => x.elim v Subtype.val
    let j : Option ↑S → Limit := fun x => x.elim w Subtype.val
    have sides (x : Option ↑S) : (i x).1 = (j x).1 := by cases x <;> simp [i,j,hside]
    have eqs (x y : Option ↑S) : i x = i y ↔ j x = j y := by
      cases x <;> cases y
      · simp
      · rename_i b
        exact iff_of_false (fun h => hv ((show v = b.val from h) ▸ b.property)) (fun h => hw ((show w = b.val from h) ▸ b.property))
      · rename_i b
        exact iff_of_false (fun h => hv ((show b.val = v from h) ▸ b.property)) (fun h => hw ((show b.val = w from h) ▸ b.property))
      · rfl
    have valid (x y : Option ↑S) : Valid (tree ℚ) (i x) (i y) ↔ Valid (tree ℚ) (j x) (j y) := by
      simp only [Valid,tree,ne_eq,eqs,sides]
    have near_pair (b : ↑S) (r : Valid (tree ℚ) v b.val) (r' : Valid (tree ℚ) w b.val) :
        (dist r = dist p ∨ dist r ∈ supportLevels S) ∧ moveCut (dist p) (dist q) (dist r) = dist r' := by
      by_cases he : b.val = a
      · subst a
        exact ⟨Or.inl rfl,moveCut_self _ _⟩
      · have hb : Valid (tree ℚ) a b.val := ⟨Ne.symm he,p.2.symm.trans r.2⟩
        have hD : dist hb ∈ supportLevels S := mem_supportLevels.mpr ⟨a,hn.1,b.val,b.property,hb,rfl⟩
        obtain ⟨_,hne,hspl⟩ := nearest_splits hn b.property hb hv
        have hcomp := sameCut_sideLT hcut hD v.1
        have hh := dist_spec hb
        rw [← (tree_valid_iff.mp p).1] at hh
        have h1 := dist_spec q
        rw [hside] at h1
        rcases hspl with ⟨hlt,heq⟩|⟨hlt,heq⟩
        · have hh' := h1.chain hh (hcomp.1.mp hlt)
          rw [← hside] at hh'
          have eq' := (dist_spec r').unique hh'
          exact ⟨Or.inl heq,by rw [heq,moveCut_self,eq']⟩
        · have hh' := (hh.symm.chain h1.symm (hcomp.2.mp hlt)).symm
          rw [← hside] at hh'
          have eq' := (dist_spec r').unique hh'
          exact ⟨Or.inr (heq ▸ hD),by rw [heq,moveCut_fixed hcut hD,eq']⟩
    have pairMap (x y : Option ↑S) (r : Valid (tree ℚ) (i x) (i y))
        (r' : Valid (tree ℚ) (j x) (j y)) :
        (dist r = dist p ∨ dist r ∈ supportLevels S) ∧ moveCut (dist p) (dist q) (dist r) = dist r' := by
      cases x <;> cases y
      · exact False.elim (r.1 rfl)
      · exact near_pair _ r r'
      · rw [dist_symm r,dist_symm r']
        exact near_pair _ (valid_symm r) (valid_symm r')
      · have hD : dist r ∈ supportLevels S := mem_supportLevels.mpr ⟨_,Subtype.property _,_,Subtype.property _,r,rfl⟩
        exact ⟨Or.inr hD,moveCut_fixed hcut hD⟩
    have cmps (x y z l : Option ↑S) : (tree ℚ).cmp (i x) (i y) (i z) (i l) ↔
        (tree ℚ).cmp (j x) (j y) (j z) (j l) := by
      by_cases hxy : Valid (tree ℚ) (i x) (i y) <;> by_cases hzl : Valid (tree ℚ) (i z) (i l)
      · let hxy' := (valid x y).mp hxy
        let hzl' := (valid z l).mp hzl
        rw [dist_cmp hxy hzl,dist_cmp hxy' hzl',← (pairMap x y hxy hxy').2,← (pairMap z l hzl hzl').2]
        exact (moveCut_le hcut (pairMap x y hxy hxy').1 (pairMap z l hzl hzl').1).symm
      all_goals
        constructor
        · intro H
          obtain ⟨H1,H2⟩ := (goodTree ℚ).valid _ _ _ _ H
          contradiction
        · intro H
          obtain ⟨H1,H2⟩ := (goodTree ℚ).valid _ _ _ _ H
          have H1' := (valid x y).mpr H1
          have H2' := (valid z l).mpr H2
          contradiction
    obtain ⟨g,hg⟩ := matchTuples i j eqs sides cmps
    exact ⟨g,fun b hb => hg (some ⟨b,hb⟩),hg none⟩

theorem orbit_no_same {S : Finset Limit} {v w : Limit} (hv : v ∉ S)
    (H : ∀ a ∈ S, a.1 ≠ v.1) (hs : w.1 = v.1) : Orbit S v w := by
  classical
  have hw : w ∉ S := fun h => H w h hs
  let i : Option ↑S → Limit := fun x => x.elim v Subtype.val
  let j : Option ↑S → Limit := fun x => x.elim w Subtype.val
  have eqs (x y : Option ↑S) : i x = i y ↔ j x = j y := by
    cases x <;> cases y
    · simp
    · rename_i b
      exact iff_of_false (fun h => hv ((show v = b.val from h) ▸ b.property))
        (fun h => hw ((show w = b.val from h) ▸ b.property))
    · rename_i b
      exact iff_of_false (fun h => hv ((show b.val = v from h) ▸ b.property))
        (fun h => hw ((show b.val = w from h) ▸ b.property))
    · rfl
  have sides (x : Option ↑S) : (i x).1 = (j x).1 := by cases x <;> simp [i,j,hs]
  have noNew (x y : Option ↑S) (p : Valid (tree ℚ) (i x) (i y)) : i x = j x ∧ i y = j y := by
    cases x <;> cases y
    · exact False.elim (p.1 rfl)
    · rename_i b
      exact False.elim (H b.val b.property (tree_valid_iff.mp p).1.symm)
    · rename_i b
      exact False.elim (H b.val b.property (tree_valid_iff.mp p).1)
    · exact ⟨rfl,rfl⟩
  have valid (x y : Option ↑S) : Valid (tree ℚ) (i x) (i y) ↔ Valid (tree ℚ) (j x) (j y) := by
    simp only [Valid,tree,ne_eq,eqs,sides]
  have cmps (x y z l : Option ↑S) : (tree ℚ).cmp (i x) (i y) (i z) (i l) ↔
      (tree ℚ).cmp (j x) (j y) (j z) (j l) := by
    constructor <;> intro H'
    · obtain ⟨p,q⟩ := (goodTree ℚ).valid _ _ _ _ H'
      obtain ⟨h1,h2⟩ := noNew x y p
      obtain ⟨h3,h4⟩ := noNew z l q
      rwa [← h1,← h2,← h3,← h4]
    · obtain ⟨p,q⟩ := (goodTree ℚ).valid _ _ _ _ H'
      obtain ⟨h1,h2⟩ := noNew x y ((valid _ _).mpr p)
      obtain ⟨h3,h4⟩ := noNew z l ((valid _ _).mpr q)
      rwa [h1,h2,h3,h4]
  obtain ⟨g,hg⟩ := matchTuples i j eqs sides cmps
  exact ⟨g,fun b hb => hg (some ⟨b,hb⟩),hg none⟩

theorem cutWitnesses (D : Finset ℚ) (s : ℚ) :
    ∃ E : Finset ℚ, E ⊆ D ∧ E.card ≤ 2 ∧ ∀ t, SameCut E s t → SameCut D s t := by
  classical
  by_cases hs : s ∈ D
  · refine ⟨{s},by simpa,by simp,?_⟩
    intro t ht
    have eq := (sameCut_eq ht (Finset.mem_singleton_self s)).mp rfl
    subst t
    intro d hd
    exact ⟨Iff.rfl,Iff.rfl⟩
  · let L := D.filter (· < s)
    let R := D.filter (s < ·)
    let l : Finset ℚ := if h : L.Nonempty then {L.max' h} else ∅
    let r : Finset ℚ := if h : R.Nonempty then {R.min' h} else ∅
    have hl : l ⊆ D ∧ l.card ≤ 1 := by
      unfold l
      split
      · rename_i h
        have hmem := (Finset.mem_filter.mp (Finset.max'_mem L h)).1
        exact ⟨by simpa using hmem,by simp⟩
      · simp
    have hr : r ⊆ D ∧ r.card ≤ 1 := by
      unfold r
      split
      · rename_i h
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem R h)).1
        exact ⟨by simpa using hmem,by simp⟩
      · simp
    refine ⟨l ∪ r,Finset.union_subset hl.1 hr.1,by have := Finset.card_union_le l r; omega,?_⟩
    intro t ht d hd
    have hdne : d ≠ s := fun eq => hs (eq ▸ hd)
    rcases lt_or_gt_of_ne hdne with hlt|hlt
    · have hL : L.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨hd,hlt⟩⟩
      have hm : L.max' hL ∈ l ∪ r := by apply Finset.mem_union_left; simp [l,hL]
      have hms := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
      have hmt : L.max' hL < t := by
        have H := (ht _ hm).1
        exact lt_of_not_ge (fun h => hms.not_ge (H.mpr h))
      have hdt := (Finset.le_max' L d (Finset.mem_filter.mpr ⟨hd,hlt⟩)).trans_lt hmt
      exact ⟨iff_of_false hlt.not_ge hdt.not_ge,iff_of_true hlt.le hdt.le⟩
    · have hR : R.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨hd,hlt⟩⟩
      have hm : R.min' hR ∈ l ∪ r := by apply Finset.mem_union_right; simp [r,hR]
      have hms := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
      have hmt : t < R.min' hR := by
        have H := (ht _ hm).2
        exact lt_of_not_ge (fun h => hms.not_ge (H.mpr h))
      have hdt := hmt.trans_le (Finset.min'_le R d (Finset.mem_filter.mpr ⟨hd,hlt⟩))
      exact ⟨iff_of_true hlt.le hdt.le,iff_of_false hlt.not_ge hdt.not_ge⟩

theorem witnessSupport (S : Finset Limit) (D : Finset ℚ) (hD : D ⊆ supportLevels S) :
    ∃ B : Finset Limit, B ⊆ S ∧ B.card ≤ 2 * D.card ∧ D ⊆ supportLevels B := by
  classical
  have H (d : ↑D) := mem_supportLevels.mp (hD d.property)
  choose a ha b hb p hp using H
  let B : Finset Limit := D.attach.biUnion (fun d => {a d,b d})
  have hcard : B.card ≤ ∑ d ∈ D.attach, (2 : ℕ) := Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun d _ => by
      have h := Finset.card_insert_le (a d) {b d}
      simpa using h))
  have hcard' : B.card ≤ 2 * D.card := by simpa [Nat.mul_comm] using hcard
  refine ⟨B,?_,hcard',?_⟩
  · intro x hx
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ha d
    · exact hb d
  · intro d hd
    let e : ↑D := ⟨d,hd⟩
    have haB : a e ∈ B := Finset.mem_biUnion.mpr ⟨e,Finset.mem_attach _ _,by simp⟩
    have hbB : b e ∈ B := Finset.mem_biUnion.mpr ⟨e,Finset.mem_attach _ _,by simp⟩
    exact mem_supportLevels.mpr ⟨_,haB,_,hbB,p e,hp e⟩

theorem fiveParameters (S : Finset Limit) (v : Limit) :
    ∃ B : Finset Limit, B ⊆ S ∧ B.card ≤ 5 ∧ ∀ w, Orbit B v w ↔ Orbit S v w := by
  classical
  by_cases hv : v ∈ S
  · refine ⟨{v},by simpa,by simp,?_⟩
    intro w
    constructor
    · rintro ⟨g,hg,hw⟩
      have he := hg v (Finset.mem_singleton_self _)
      exact ⟨Language.Equiv.refl Lang Limit,fun _ _ => rfl,he.symm.trans hw⟩
    · exact orbit_mono (by simpa)
  · by_cases H : ∃ a ∈ S, Valid (tree ℚ) v a
    · obtain ⟨a,p,hn⟩ := existsNearest S v H
      obtain ⟨E,hE,hEc,hcut⟩ := cutWitnesses (supportLevels S) (dist p)
      obtain ⟨B,hB,hBc,hBD⟩ := witnessSupport S E hE
      have hsub : insert a B ⊆ S := Finset.insert_subset hn.1 hB
      have hnear : Nearest (insert a B) v a p :=
        ⟨Finset.mem_insert_self _ _,fun b hb q => hn.2 b (hsub hb) q⟩
      refine ⟨insert a B,hsub,by have := Finset.card_insert_le a B; omega,?_⟩
      intro w
      constructor
      · intro horbit
        obtain ⟨q,hq⟩ := (orbit_iff_cut (fun h => hv (hsub h)) hnear w).mp horbit
        apply (orbit_iff_cut hv hn w).mpr
        refine ⟨q,hcut _ (fun d hd => hq d ?_)⟩
        obtain ⟨x,hx,y,hy,r,hr⟩ := mem_supportLevels.mp (hBD hd)
        exact mem_supportLevels.mpr ⟨x,Finset.mem_insert_of_mem hx,y,Finset.mem_insert_of_mem hy,r,hr⟩
      · exact orbit_mono hsub
    · refine ⟨∅,by simp,by simp,?_⟩
      intro w
      constructor
      · rintro ⟨g,_,rfl⟩
        exact orbit_no_same hv (fun a ha hs => H ⟨a,ha,⟨fun h => hv (h ▸ ha),(side_eq_iff _ _).mpr hs.symm⟩⟩) (aut_red g v)
      · exact orbit_mono (by simp)

end TwoTrees
