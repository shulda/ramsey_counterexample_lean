import TwoTrees.Orbits

namespace TwoTrees

-- Copy the original coordinates into (0, 1) and (4, 5).
private def place (M : ℚ) (hM : 0 < M) (high : Bool) : ℚ ↪o ℚ := by
  let t : ℚ := if high then 9 / 2 else 1 / 2
  refine OrderEmbedding.ofStrictMono (fun q : ℚ => q / (2 * M) + t) ?_
  intro x y h
  have h2M : 0 < 2 * M := by positivity
  exact add_lt_add_left ((div_lt_div_iff_of_pos_right h2M).mpr h) t

private theorem place_low_bounds {M q : ℚ} (hM : 0 < M) (hq : -M < q ∧ q < M) :
    0 < place M hM false q ∧ place M hM false q < 1 := by
  change 0 < q / (2 * M) + 1 / 2 ∧ q / (2 * M) + 1 / 2 < 1
  have h2M : 0 < 2 * M := by positivity
  have hl : -(1 / 2 : ℚ) < q / (2 * M) := (lt_div_iff₀ h2M).mpr (by linarith [hq.1])
  have hu : q / (2 * M) < 1 / 2 := (div_lt_iff₀ h2M).mpr (by linarith [hq.2])
  constructor <;> linarith

private theorem place_high_bounds {M q : ℚ} (hM : 0 < M) (hq : -M < q ∧ q < M) :
    4 < place M hM true q ∧ place M hM true q < 5 := by
  change 4 < q / (2 * M) + 9 / 2 ∧ q / (2 * M) + 9 / 2 < 5
  have h2M : 0 < 2 * M := by positivity
  have hl : -(1 / 2 : ℚ) < q / (2 * M) := (lt_div_iff₀ h2M).mpr (by linarith [hq.1])
  have hu : q / (2 * M) < 1 / 2 := (div_lt_iff₀ h2M).mpr (by linarith [hq.2])
  constructor <;> linarith

private theorem split_map (f : ℚ ↪o ℚ) {c : Side} {x y : Word ℚ} {q : ℚ}
    (h : SplitAt c x y q) : SplitAt c (x.map f.toEmbedding) (y.map f.toEmbedding) (f q) := by
  have hm (r : ℚ) (s : Word ℚ) : f r ∈ s.map f.toEmbedding ↔ r ∈ s :=
    Finset.mem_map' f.toEmbedding
  refine ⟨?_, ?_⟩
  · rw [hm, hm]
    exact h.1
  · intro j hj
    by_cases hj' : j ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hj'
      rw [hm, hm]
      exact h.2 k (by cases c <;> simpa [sideLT, f.lt_iff_lt] using hj)
    · have hnot (s : Word ℚ) : j ∉ s.map f.toEmbedding := by
        intro hm'
        obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hm'
        exact hj' ⟨k, hk⟩
      exact iff_of_false (hnot _) (hnot _)

private theorem split_insert_same {c : Side} {x y : Word ℚ} {q r : ℚ}
    (hs : SplitAt c x y q) (hne : q ≠ r) :
    SplitAt c (insert r x) (insert r y) q := by
  refine ⟨?_, ?_⟩
  · simpa [Finset.mem_insert, hne] using hs.1
  · intro j hj
    by_cases e : j = r
    · simp [e]
    · simpa [Finset.mem_insert, e] using hs.2 j hj

private def addOptional (flag : Bool) (r : ℚ) (x : Word ℚ) : Word ℚ :=
  if flag then insert r x else x

private theorem split_insert_late {c : Side} {x y : Word ℚ} {q r : ℚ}
    (hs : SplitAt c x y q) (hl : sideLT c q r) (b d : Bool) :
    SplitAt c (addOptional b r x) (addOptional d r y) q := by
  have hne : q ≠ r := by rintro rfl; cases c <;> exact (lt_irrefl _) hl
  have hh (j : ℚ) (hj : sideLT c j q) : j ≠ r := by
    rintro rfl
    have hh := sideLT_trans hj hl
    cases c <;> exact (lt_irrefl _) hh
  constructor
  · cases b <;> cases d <;> simpa [addOptional, Finset.mem_insert, hne] using hs.1
  · intro j hj
    cases b <;> cases d <;> simpa [addOptional, Finset.mem_insert, hh j hj] using hs.2 j hj

private theorem split_add_fresh (c : Side) {x : Word ℚ} {r : ℚ} (hr : r ∉ x) :
    SplitAt c x (insert r x) r := by
  refine ⟨by simp [hr], ?_⟩
  intro j hj
  have hne : j ≠ r := by rintro rfl; cases c <;> exact (lt_irrefl _) hj
  simp [Finset.mem_insert, hne]

private def sentinel : Side → ℚ
  | .red => -1
  | .blue => 6

private def originalWord (M : ℚ) (hM : 0 < M) (high : Bool) (a : Limit) : Word ℚ :=
  addOptional high (sentinel a.1) (a.2.map (place M hM high).toEmbedding)

private def rightHalf (i : Fin 4) : Bool := decide (2 ≤ i.val)

private def extraPos (swap high : Bool) : ℚ :=
  if swap = high then 2 else 3

private noncomputable def extraFlag (r b : Limit) (i : Fin 4) (a : Limit) : Bool :=
  if i = 1 then decide (a = r) else if i = 3 then decide (a = b) else false

private noncomputable def block (M : ℚ) (hM : 0 < M) (r b : Limit)
    (swap : Bool) (i : Fin 4) (a : Limit) : Limit :=
  (a.1, addOptional (extraFlag r b i a) (extraPos swap (rightHalf i))
    (originalWord M hM (rightHalf i) a))

private theorem extra_pos_bounds (swap high : Bool) :
    1 < extraPos swap high ∧ extraPos swap high < 4 := by
  unfold extraPos
  split <;> norm_num

private theorem originalWord_low {M : ℚ} {hM : 0 < M} {a : Limit}
    (ha : ∀ q ∈ a.2, -M < q ∧ q < M) {j : ℚ}
    (hj : j ∈ originalWord M hM false a) : 0 < j ∧ j < 1 := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hj
  exact place_low_bounds hM (ha q hq)

private theorem originalWord_high {M : ℚ} {hM : 0 < M} {a : Limit}
    (ha : ∀ q ∈ a.2, -M < q ∧ q < M) {j : ℚ}
    (hj : j ∈ originalWord M hM true a) : j = sentinel a.1 ∨ (4 < j ∧ j < 5) := by
  rcases Finset.mem_insert.mp hj with he | hj
  · exact Or.inl he
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hj
    exact Or.inr (place_high_bounds hM (ha q hq))

private theorem originalWord_fresh {M : ℚ} {hM : 0 < M} {a : Limit}
    (ha : ∀ q ∈ a.2, -M < q ∧ q < M) (swap high : Bool) :
    extraPos swap high ∉ originalWord M hM high a := by
  intro hm
  have hb := extra_pos_bounds swap high
  cases high
  · linarith [(originalWord_low ha hm).2]
  · have hh := originalWord_high ha hm
    rcases hh with hh | hh
    · cases h : a.1 <;> simp [h, sentinel] at hh <;> linarith
    · linarith [hh.1]

private theorem originalWord_split {M : ℚ} {hM : 0 < M} {x y : Limit}
    (p : Valid (tree ℚ) x y) (hq : -M < dist p ∧ dist p < M) (high : Bool) :
    SplitAt x.1 (originalWord M hM high x) (originalWord M hM high y)
      (place M hM high (dist p)) := by
  have hs := split_map (place M hM high) (dist_spec p)
  cases high
  · exact hs
  · have hh : place M hM true (dist p) ≠ sentinel x.1 := by
      have hh := place_high_bounds hM hq
      cases x.1 <;> simp only [sentinel] <;> linarith
    simpa only [originalWord, addOptional, ite_true, ← (tree_valid_iff.mp p).1] using
      split_insert_same hs hh

private theorem dist_bounds {M : ℚ} {x y : Limit}
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) (hy : ∀ q ∈ y.2, -M < q ∧ q < M)
    (p : Valid (tree ℚ) x y) : -M < dist p ∧ dist p < M := by
  have he := (dist_spec p).1
  by_cases hh : dist p ∈ x.2
  · exact hx _ hh
  · have hy' : dist p ∈ y.2 := by_contra fun hn => he (iff_of_false hh hn)
    exact hy _ hy'

private theorem extraFlag_side {r b : Limit} (hr : r.1 = .red) (hb : b.1 = .blue)
    {i : Fin 4} {x : Limit} (h : extraFlag r b i x = true) :
    x.1 = if rightHalf i then .blue else .red := by
  classical
  by_cases hi : i = 1
  · subst i
    have he : x = r := by simpa [extraFlag] using h
    subst x
    exact hr
  · by_cases hi' : i = 3
    · subst i
      have he : x = b := by simpa [extraFlag] using h
      subst x
      exact hb
    · simp [extraFlag, hi, hi'] at h

private theorem block_internal_split {M : ℚ} {hM : 0 < M} {r b x y : Limit}
    (hr : r.1 = .red) (hb : b.1 = .blue) (swap : Bool) (i j : Fin 4)
    (hij : rightHalf i = rightHalf j) (p : Valid (tree ℚ) x y)
    (hq : -M < dist p ∧ dist p < M) :
    SplitAt x.1 (block M hM r b swap i x).2 (block M hM r b swap j y).2
      (place M hM (rightHalf i) (dist p)) := by
  have hside := (tree_valid_iff.mp p).1
  let high := rightHalf i
  have hs := originalWord_split (hM := hM) p hq high
  change SplitAt x.1
    (addOptional (extraFlag r b i x) (extraPos swap (rightHalf i))
      (originalWord M hM (rightHalf i) x))
    (addOptional (extraFlag r b j y) (extraPos swap (rightHalf j))
      (originalWord M hM (rightHalf j) y)) _
  rw [← hij]
  by_cases h : x.1 = if high then .blue else .red
  · apply split_insert_late hs
    have hpos := extra_pos_bounds swap high
    change sideLT x.1 (place M hM high (dist p)) (extraPos swap high)
    cases he : high
    · have hq' := place_low_bounds hM hq
      rw [he] at h hpos
      rw [h]
      exact hq'.2.trans hpos.1
    · have hq' := place_high_bounds hM hq
      rw [he] at h hpos
      rw [h]
      exact hpos.2.trans hq'.1
  · have hi : extraFlag r b i x = false := by
      by_contra hc
      exact h (extraFlag_side hr hb (by simpa using hc))
    have hj : extraFlag r b j y = false := by
      by_contra hc
      have hh := extraFlag_side hr hb (by simpa using hc)
      rw [← hij] at hh
      exact h (hside.trans hh)
    simpa [hi, hj, addOptional] using hs


private theorem block_low_bounds {M : ℚ} {hM : 0 < M} {r b x : Limit}
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) {swap : Bool} {i : Fin 4} (hi : rightHalf i = false)
    {q : ℚ} (hq : q ∈ (block M hM r b swap i x).2) : -1 < q ∧ q < 6 := by
  change q ∈ addOptional _ _ _ at hq
  rw [hi] at hq
  have hh : q = extraPos swap false ∨ q ∈ originalWord M hM false x := by
    cases hf : extraFlag r b i x
    · exact Or.inr (by simpa [addOptional, hf] using hq)
    · exact Finset.mem_insert.mp (by simpa [addOptional, hf] using hq)
  rcases hh with rfl | hh
  · have := extra_pos_bounds swap false
    constructor <;> linarith
  · have := originalWord_low hx hh
    constructor <;> linarith

private theorem block_high_bounds {M : ℚ} {hM : 0 < M} {r b x : Limit}
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) {swap : Bool} {i : Fin 4} (hi : rightHalf i = true)
    {q : ℚ} (hq : q ∈ (block M hM r b swap i x).2) : q = sentinel x.1 ∨ (-1 < q ∧ q < 6) := by
  change q ∈ addOptional _ _ _ at hq
  rw [hi] at hq
  have hh : q = extraPos swap true ∨ q ∈ originalWord M hM true x := by
    cases hf : extraFlag r b i x
    · exact Or.inr (by simpa [addOptional, hf] using hq)
    · exact Finset.mem_insert.mp (by simpa [addOptional, hf] using hq)
  rcases hh with rfl | hh
  · have := extra_pos_bounds swap true
    exact Or.inr ⟨by linarith, by linarith⟩
  · rcases originalWord_high hx hh with hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨by linarith, by linarith⟩

private theorem sentinel_mem_block {M : ℚ} {hM : 0 < M} {r b x : Limit}
    {swap : Bool} {i : Fin 4} (hi : rightHalf i = true) :
    sentinel x.1 ∈ (block M hM r b swap i x).2 := by
  change sentinel x.1 ∈ addOptional _ _ _
  rw [hi]
  cases extraFlag r b i x <;> simp [addOptional, originalWord]

private theorem block_cross_split {M : ℚ} {hM : 0 < M} {r b x y : Limit}
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) (hy : ∀ q ∈ y.2, -M < q ∧ q < M)
    {swap : Bool} {i j : Fin 4} (hi : rightHalf i = false) (hj : rightHalf j = true)
    (hside : x.1 = y.1) :
    SplitAt x.1 (block M hM r b swap i x).2 (block M hM r b swap j y).2 (sentinel x.1) := by
  have hins (q : ℚ) (hq : sideLT x.1 q (sentinel x.1)) (h : -1 < q ∧ q < 6) : False := by
    cases he : x.1 <;> simp [he, sideLT, sentinel] at hq <;> linarith
  refine ⟨?_, ?_⟩
  · intro he
    have hm := he.mpr (hside.symm ▸ sentinel_mem_block hj)
    have h := block_low_bounds hx hi hm
    cases hc : x.1 <;> simp [hc,sentinel] at h
  · intro q hq
    refine iff_of_false (fun h => hins q hq (block_low_bounds hx hi h)) ?_
    intro h
    rcases block_high_bounds hy hj h with h | h
    · rw [← hside] at h
      rw [h] at hq
      cases hc : x.1 <;> simp [hc, sideLT] at hq
    · exact hins q hq h

private theorem block_parallel_split {M : ℚ} {hM : 0 < M} {r b x : Limit}
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) (swap : Bool) (i j : Fin 4)
    (hij : rightHalf i = rightHalf j) (hf : extraFlag r b i x ≠ extraFlag r b j x) :
    SplitAt x.1 (block M hM r b swap i x).2 (block M hM r b swap j x).2
      (extraPos swap (rightHalf i)) := by
  change SplitAt x.1 (addOptional _ _ _) (addOptional _ _ _) _
  rw [← hij]
  have h := split_add_fresh x.1 (originalWord_fresh (hM := hM) hx swap (rightHalf i))
  cases hi : extraFlag r b i x <;> cases hj : extraFlag r b j x
  · exact (hf (hi.trans hj.symm)).elim
  · simpa only [addOptional, hi, hj, ite_true, Bool.false_eq_true, ite_false] using h
  · simpa only [addOptional, hi, hj, ite_true, Bool.false_eq_true, ite_false] using h.symm
  · exact (hf (hi.trans hj.symm)).elim

private theorem different_flag_indices {r b x : Limit} {i j : Fin 4}
    (hij : rightHalf i = rightHalf j) (hf : extraFlag r b i x ≠ extraFlag r b j x) :
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∨ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by
  have hne : i ≠ j := fun he => hf (congrArg (fun k => extraFlag r b k x) he)
  revert hij hne
  fin_cases i <;> fin_cases j <;> decide

-- Each movable split requires both blocks of its own sort.
private inductive BlockChange (J : Finset (Fin 4)) : ℚ → ℚ → Prop where
  | fixed (q : ℚ) (hq : q ≤ 1 ∨ 4 ≤ q) : BlockChange J q q
  | red (h₀ : 0 ∈ J) (h₁ : 1 ∈ J) : BlockChange J 2 3
  | blue (h₂ : 2 ∈ J) (h₃ : 3 ∈ J) : BlockChange J 3 2

private theorem compare_blockChange {J : Finset (Fin 4)} (hJ : J.card ≤ 3)
    {x x' y y' : ℚ} (hx : BlockChange J x x') (hy : BlockChange J y y') :
    x ≤ y ↔ x' ≤ y' := by
  have noFour (h₀ : 0 ∈ J) (h₁ : 1 ∈ J) (h₂ : 2 ∈ J) (h₃ : 3 ∈ J) : False := by
    have hu : Finset.univ ⊆ J := by
      intro i _
      fin_cases i <;> assumption
    have hc := Finset.card_le_card hu
    simp at hc
    omega
  cases hx with
  | fixed q hq =>
    cases hy with
    | fixed => exact Iff.rfl
    | red => rcases hq with h | h <;> constructor <;> intro hh <;> linarith
    | blue => rcases hq with h | h <;> constructor <;> intro hh <;> linarith
  | red h₀ h₁ =>
    cases hy with
    | fixed q hq => rcases hq with h | h <;> constructor <;> intro hh <;> linarith
    | red => simp
    | blue h₂ h₃ => exact (noFour h₀ h₁ h₂ h₃).elim
  | blue h₂ h₃ =>
    cases hy with
    | fixed q hq => rcases hq with h | h <;> constructor <;> intro hh <;> linarith
    | red h₀ h₁ => exact (noFour h₀ h₁ h₂ h₃).elim
    | blue => simp

private theorem block_pair {M : ℚ} {hM : 0 < M} {r b x y : Limit}
    (hr : r.1 = .red) (hb : b.1 = .blue)
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) (hy : ∀ q ∈ y.2, -M < q ∧ q < M)
    {J : Finset (Fin 4)} {i j : Fin 4} (hi : i ∈ J) (hj : j ∈ J) (hc : x.1 = y.1) :
    (∀ swap, block M hM r b swap i x = block M hM r b swap j y) ∨
      ∃ s t : ℚ, BlockChange J s t ∧
        SplitAt x.1 (block M hM r b false i x).2 (block M hM r b false j y).2 s ∧
        SplitAt x.1 (block M hM r b true i x).2 (block M hM r b true j y).2 t := by
  classical
  by_cases hh : rightHalf i = rightHalf j
  · by_cases he : x = y
    · subst y
      by_cases hflags : extraFlag r b i x = extraFlag r b j x
      · exact Or.inl (fun _ => by simp [block,hh,hflags])
      · right
        have hpar (swap : Bool) := block_parallel_split (hM := hM) hx swap i j hh hflags
        rcases different_flag_indices hh hflags with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨2, 3, BlockChange.red hi hj, hpar false, hpar true⟩
        · exact ⟨2, 3, BlockChange.red hj hi, hpar false, hpar true⟩
        · exact ⟨3, 2, BlockChange.blue hi hj, hpar false, hpar true⟩
        · exact ⟨3, 2, BlockChange.blue hj hi, hpar false, hpar true⟩
    · right
      have p : Valid (tree ℚ) x y := ⟨he, (side_eq_iff _ _).mpr hc⟩
      have hd := dist_bounds hx hy p
      let q := place M hM (rightHalf i) (dist p)
      have hq : q ≤ 1 ∨ 4 ≤ q := by
        cases hh' : rightHalf i
        · exact Or.inl (by simpa [q, hh'] using (place_low_bounds hM hd).2.le)
        · exact Or.inr (by simpa [q, hh'] using (place_high_bounds hM hd).1.le)
      exact ⟨q, q, BlockChange.fixed q hq, block_internal_split hr hb false i j hh p hd,
        block_internal_split hr hb true i j hh p hd⟩
  · right
    have hq : sentinel x.1 ≤ 1 ∨ 4 ≤ sentinel x.1 := by cases x.1 <;> norm_num [sentinel]
    have hs (swap : Bool) :
        SplitAt x.1 (block M hM r b swap i x).2 (block M hM r b swap j y).2 (sentinel x.1) := by
      cases hi' : rightHalf i <;> cases hj' : rightHalf j
      · exact (hh (hi'.trans hj'.symm)).elim
      · exact block_cross_split hx hy hi' hj' hc
      · simpa [← hc] using (block_cross_split (r := r) (b := b) (swap := swap) hy hx hj' hi' hc.symm).symm
      · exact (hh (hi'.trans hj'.symm)).elim
    exact ⟨_, _, BlockChange.fixed _ hq, hs false, hs true⟩


private theorem block_eq_on_triples {M : ℚ} {hM : 0 < M} {r b x y : Limit}
    (hr : r.1 = .red) (hb : b.1 = .blue)
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) (hy : ∀ q ∈ y.2, -M < q ∧ q < M)
    {J : Finset (Fin 4)} {i j : Fin 4} (hi : i ∈ J) (hj : j ∈ J) :
    block M hM r b false i x = block M hM r b false j y ↔
      block M hM r b true i x = block M hM r b true j y := by
  by_cases hs : x.1 = y.1
  · rcases block_pair (hM := hM) hr hb hx hy hi hj hs with he | ⟨_, _, _, hs₀, hs₁⟩
    · exact ⟨fun _ => he true, fun _ => he false⟩
    · exact iff_of_false (fun h => hs₀.ne (congrArg Prod.snd h))
        (fun h => hs₁.ne (congrArg Prod.snd h))
  · have hn (swap : Bool) : block M hM r b swap i x ≠ block M hM r b swap j y := by
      intro h
      have hh := congrArg Prod.fst h
      exact hs hh
    exact iff_of_false (hn false) (hn true)

private theorem block_cmp_on_triples {M : ℚ} {hM : 0 < M} {r b x y z w : Limit}
    (hr : r.1 = .red) (hb : b.1 = .blue)
    (hx : ∀ q ∈ x.2, -M < q ∧ q < M) (hy : ∀ q ∈ y.2, -M < q ∧ q < M)
    (hz : ∀ q ∈ z.2, -M < q ∧ q < M) (hw : ∀ q ∈ w.2, -M < q ∧ q < M)
    {J : Finset (Fin 4)} (hJ : J.card ≤ 3) {i j k l : Fin 4}
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J) :
    (tree ℚ).cmp (block M hM r b false i x) (block M hM r b false j y)
        (block M hM r b false k z) (block M hM r b false l w) ↔
      (tree ℚ).cmp (block M hM r b true i x) (block M hM r b true j y)
        (block M hM r b true k z) (block M hM r b true l w) := by
  by_cases hxy : x.1 = y.1
  · by_cases hzw : z.1 = w.1
    · rcases block_pair (hM := hM) hr hb hx hy hi hj hxy with he | ⟨s, s', hs, hs₀, hs₁⟩
      · exact iff_of_false (fun h => ((goodTree ℚ).valid _ _ _ _ h).1.1 (he false))
          (fun h => ((goodTree ℚ).valid _ _ _ _ h).1.1 (he true))
      · rcases block_pair (hM := hM) hr hb hz hw hk hl hzw with he | ⟨t, t', ht, ht₀, ht₁⟩
        · exact iff_of_false (fun h => ((goodTree ℚ).valid _ _ _ _ h).2.1 (he false))
            (fun h => ((goodTree ℚ).valid _ _ _ _ h).2.1 (he true))
        · rw [tree_cmp_of_splits (a := block M hM r b false i x) (b := block M hM r b false j y)
                (c := block M hM r b false k z) (d := block M hM r b false l w) hxy hzw hs₀ ht₀,
              tree_cmp_of_splits (a := block M hM r b true i x) (b := block M hM r b true j y)
                (c := block M hM r b true k z) (d := block M hM r b true l w) hxy hzw hs₁ ht₁]
          exact compare_blockChange hJ hs ht
    · exact iff_of_false (fun h => hzw h.2.1) (fun h => hzw h.2.1)
  · exact iff_of_false (fun h => hxy h.1) (fun h => hxy h.1)

private theorem block_automorphism {M : ℚ} {hM : 0 < M} {r b : Limit}
    (hr : r.1 = .red) (hb : b.1 = .blue) (A : Finset Limit)
    (hbound : ∀ a ∈ A, ∀ q ∈ a.2, -M < q ∧ q < M) (swap : Bool) (i : Fin 4) :
    ∃ g : Aut, ∀ a ∈ A, g a = block M hM r b swap i a := by
  classical
  let f (a : ↑A) := block M hM r b swap i a.val
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hc' := congrArg Prod.fst he
    have hc : x.val.1 = y.val.1 := hc'
    have p : Valid (tree ℚ) x.val y.val := ⟨hn, (side_eq_iff _ _).mpr hc⟩
    have hd := dist_bounds (hbound _ x.property) (hbound _ y.property) p
    have hs := block_internal_split (hM := hM) hr hb swap i i rfl p hd
    exact hs.ne (congrArg Prod.snd he)
  have hv (x y : ↑A) : Valid (tree ℚ) (f x) (f y) ↔ Valid (tree ℚ) x.val y.val :=
    and_congr (hf.ne_iff.trans Subtype.val_injective.ne_iff.symm) Iff.rfl
  have hcmp (x y z w : ↑A) :
      (tree ℚ).cmp x.val y.val z.val w.val ↔ (tree ℚ).cmp (f x) (f y) (f z) (f w) := by
    by_cases hp : Valid (tree ℚ) x.val y.val
    · by_cases hq : Valid (tree ℚ) z.val w.val
      · have hp' := (tree_valid_iff.mp hp).1
        have hq' := (tree_valid_iff.mp hq).1
        have hs := block_internal_split (hM := hM) hr hb swap i i rfl hp
          (dist_bounds (hbound _ x.property) (hbound _ y.property) hp)
        have ht := block_internal_split (hM := hM) hr hb swap i i rfl hq
          (dist_bounds (hbound _ z.property) (hbound _ w.property) hq)
        change _ ↔ (tree ℚ).cmp (block M hM r b swap i x.val) (block M hM r b swap i y.val)
          (block M hM r b swap i z.val) (block M hM r b swap i w.val)
        rw [dist_cmp hp hq, tree_cmp_of_splits (a := f x) (b := f y) (c := f z) (d := f w)
          hp' hq' hs ht, (place M hM (rightHalf i)).le_iff_le]
      · exact iff_of_false (fun h => hq ((goodTree ℚ).valid _ _ _ _ h).2)
          (fun h => hq ((hv z w).mp ((goodTree ℚ).valid _ _ _ _ h).2))
    · exact iff_of_false (fun h => hp ((goodTree ℚ).valid _ _ _ _ h).1)
        (fun h => hp ((hv x y).mp ((goodTree ℚ).valid _ _ _ _ h).1))
  obtain ⟨g, hg⟩ := matchTuples (fun a : ↑A => a.val) f
    (fun x y => Subtype.val_injective.eq_iff.trans hf.eq_iff.symm) (fun _ => rfl) hcmp
  exact ⟨g, fun a ha => hg ⟨a, ha⟩⟩

/-- Any three blocks can be matched simultaneously, but matching all four distinguished
points would reverse the comparison of the two movable split levels. -/
theorem fourBlocks (A : Finset Limit) {r b : Limit} (hr : r ∈ A) (hb : b ∈ A)
    (hred : r.1 = .red) (hblue : b.1 = .blue) :
    ∃ g g' : Fin 4 → Aut,
      (∀ J : Finset (Fin 4), J.card ≤ 3 → ∃ γ : Aut, ∀ i ∈ J, ∀ a ∈ A, γ (g i a) = g' i a) ∧
      ¬ ∃ η : Aut, η (g 0 r) = g' 0 r ∧ η (g 1 r) = g' 1 r ∧
        η (g 2 b) = g' 2 b ∧ η (g 3 b) = g' 3 b := by
  classical
  let D := A.biUnion Prod.snd
  obtain ⟨l, hl⟩ := D.finite_toSet.bddBelow
  obtain ⟨u, hu⟩ := D.finite_toSet.bddAbove
  let M := max |l| |u| + 1
  have hM : 0 < M := by positivity
  have hd (x : Limit) (hx : x ∈ A) (q : ℚ) (hq : q ∈ x.2) : -M < q ∧ q < M := by
    have hm : q ∈ D := Finset.mem_biUnion.mpr ⟨x, hx, hq⟩
    have h₁ : l ≤ q := hl hm
    have h₂ : q ≤ u := hu hm
    have h₃ : |l| ≤ max |l| |u| := le_max_left _ _
    have h₄ : |u| ≤ max |l| |u| := le_max_right _ _
    dsimp [M]
    exact ⟨by linarith [neg_abs_le l], by linarith [le_abs_self u]⟩
  let F := block M hM r b
  choose g hg using (block_automorphism (hM := hM) hred hblue A hd)
  refine ⟨g false, g true, ?_, ?_⟩
  · intro J hJ
    let x (i : ↑J × ↑A) := F false i.1.val i.2.val
    let y (i : ↑J × ↑A) := F true i.1.val i.2.val
    have he (i j : ↑J × ↑A) : x i = x j ↔ y i = y j :=
      block_eq_on_triples hred hblue (hd _ i.2.property) (hd _ j.2.property)
        i.1.property j.1.property
    have hc (i j k l : ↑J × ↑A) : (tree ℚ).cmp (x i) (x j) (x k) (x l) ↔
        (tree ℚ).cmp (y i) (y j) (y k) (y l) :=
      block_cmp_on_triples hred hblue (hd _ i.2.property) (hd _ j.2.property)
        (hd _ k.2.property) (hd _ l.2.property) hJ i.1.property j.1.property
        k.1.property l.1.property
    obtain ⟨γ,hγ⟩ := matchTuples x y he (fun _ => rfl) hc
    refine ⟨γ, ?_⟩
    intro i hi a ha
    rw [hg false i a ha, hg true i a ha]
    exact hγ (⟨i,hi⟩,⟨a,ha⟩)
  · have hs (swap : Bool) : SplitAt r.1 (F swap 0 r).2 (F swap 1 r).2 (extraPos swap false) :=
      block_parallel_split (hd r hr) swap 0 1 (by decide) (by simp [extraFlag])
    have ht (swap : Bool) : SplitAt b.1 (F swap 2 b).2 (F swap 3 b).2 (extraPos swap true) :=
      block_parallel_split (hd b hb) swap 2 3 (by decide) (by simp [extraFlag])
    have before :
        (tree ℚ).cmp (F false 0 r) (F false 1 r) (F false 2 b) (F false 3 b) := by
      exact (tree_cmp_of_splits (a := F false 0 r) (b := F false 1 r)
        (c := F false 2 b) (d := F false 3 b) rfl rfl (hs false) (ht false)).mpr (by decide)
    have after :
        ¬ (tree ℚ).cmp (F true 0 r) (F true 1 r) (F true 2 b) (F true 3 b) := by
      exact (tree_cmp_of_splits (a := F true 0 r) (b := F true 1 r)
        (c := F true 2 b) (d := F true 3 b) rfl rfl (hs true) (ht true)).not.mpr (by decide)
    rintro ⟨η, h₀, h₁, h₂, h₃⟩
    have h := (aut_cmp η (g false 0 r) (g false 1 r) (g false 2 b) (g false 3 b)).mpr (by
      rwa [hg false 0 r hr, hg false 1 r hr, hg false 2 b hb, hg false 3 b hb])
    rw [h₀, h₁, h₂, h₃, hg true 0 r hr, hg true 1 r hr, hg true 2 b hb, hg true 3 b hb] at h
    exact after h

end TwoTrees
