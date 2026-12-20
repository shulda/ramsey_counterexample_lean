import TwoTrees.Extend

namespace TwoTrees
universe u v w
variable {L : Type u} [LinearOrder L] {J : Type v} [LinearOrder J]
  [DenselyOrdered J] [NoMinOrder J] [NoMaxOrder J] [Nonempty J]

def IncreasingOn (S : Finset L) (f : L → J) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b

theorem order_insert [DecidableEq L] (S : Finset L) (f : L → J) (H : IncreasingOn S f)
    (a : L) (ha : a ∉ S) (F : Finset J) :
    ∃ f' : L → J, (∀ x ∈ S, f' x = f x) ∧ f' a ∉ F ∧ IncreasingOn (insert a S) f' := by
  classical
  let left := S.filter (· < a)
  let right := S.filter (a < ·)
  have pick : ∃ t : J, t ∉ F ∧
      (∀ x ∈ S, x < a → f x < t) ∧ (∀ x ∈ S, a < x → t < f x) := by
    by_cases hl : left.Nonempty <;> by_cases hr : right.Nonempty
    · obtain ⟨l,hl',hlmax⟩ := Finset.exists_max_image left f hl
      obtain ⟨r,hr',hrmin⟩ := Finset.exists_min_image right f hr
      have ⟨hls,hla⟩ := Finset.mem_filter.mp hl'
      have ⟨hrs,har⟩ := Finset.mem_filter.mp hr'
      obtain ⟨t,ht,htF⟩ := (Set.Ioo_infinite (H l hls r hrs (hla.trans har))).exists_notMem_finset F
      exact ⟨t,htF,fun x hx hxa => (hlmax x (Finset.mem_filter.mpr ⟨hx,hxa⟩)).trans_lt ht.1,
        fun x hx hax => ht.2.trans_le (hrmin x (Finset.mem_filter.mpr ⟨hx,hax⟩))⟩
    · obtain ⟨l,_,hlmax⟩ := Finset.exists_max_image left f hl
      obtain ⟨t,ht,htF⟩ := (Set.Ioi_infinite (f l)).exists_notMem_finset F
      exact ⟨t,htF,fun x hx hxa => (hlmax x (Finset.mem_filter.mpr ⟨hx,hxa⟩)).trans_lt ht,
        fun x hx hax => False.elim (hr ⟨x,Finset.mem_filter.mpr ⟨hx,hax⟩⟩)⟩
    · obtain ⟨r,_,hrmin⟩ := Finset.exists_min_image right f hr
      obtain ⟨t,ht,htF⟩ := (Set.Iio_infinite (f r)).exists_notMem_finset F
      exact ⟨t,htF,fun x hx hxa => False.elim (hl ⟨x,Finset.mem_filter.mpr ⟨hx,hxa⟩⟩),
        fun x hx hax => ht.trans_le (hrmin x (Finset.mem_filter.mpr ⟨hx,hax⟩))⟩
    · obtain ⟨t,_,htF⟩ := (Set.Ioi_infinite (Classical.choice (inferInstance : Nonempty J))).exists_notMem_finset F
      exact ⟨t,htF,fun x hx hxa => False.elim (hl ⟨x,Finset.mem_filter.mpr ⟨hx,hxa⟩⟩),
        fun x hx hax => False.elim (hr ⟨x,Finset.mem_filter.mpr ⟨hx,hax⟩⟩)⟩
  obtain ⟨t,hF,hl,hr⟩ := pick
  let f' := Function.update f a t
  have same (x : L) (hx : x ∈ S) : f' x = f x :=
    Function.update_of_ne (show x ≠ a from fun he => ha (he ▸ hx)) _ _
  have f'a : f' a = t := Function.update_self _ _ _
  refine ⟨f',same,by rw [f'a]; exact hF,?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with hx|hx <;> rcases Finset.mem_insert.mp hy with hy|hy
  · subst x; subst y; exact False.elim (lt_irrefl _ hxy)
  · subst x; rw [f'a,same y hy]; exact hr y hy hxy
  · subst y; rw [f'a,same x hx]; exact hl x hx hxy
  · rw [same x hx,same y hy]; exact H x hx y hy hxy

theorem increasing_extend (S R : Finset L) (f : L → J) (H : IncreasingOn S f) (F : Finset J) :
    ∃ f' : L → J, (∀ a ∈ S, f' a = f a) ∧ IncreasingOn (R ∪ S) f' ∧
      (∀ a ∈ R, a ∉ S → f' a ∉ F) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨f,fun _ _ => rfl,by simpa using H,by simp⟩
  | @insert a R ha ih =>
    obtain ⟨f',same,H',avoid⟩ := ih
    rw [Finset.insert_union]
    by_cases h : a ∈ S
    · refine ⟨f',same,?_,?_⟩
      · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ h)]; exact H'
      · intro x hx hn
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact False.elim (hn h)
        · exact avoid x hx hn
    · have hn : a ∉ R ∪ S := by simp [ha,h]
      obtain ⟨f'',same',haF,H''⟩ := order_insert (R ∪ S) f' H' a hn F
      refine ⟨f'',fun x hx => (same' x (Finset.mem_union_right _ hx)).trans (same x hx),H'',?_⟩
      intro x hx hnx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact haF
      · rw [same' x (Finset.mem_union_left _ hx)]
        exact avoid x hx hnx

theorem extendIntoDenseAvoid {D : Type w} [LinearOrder D] [Finite L]
    (u : D ↪o L) (v : D ↪o J) (F : Finset J) :
    ∃ h : L ↪o J, (∀ d, h (u d) = v d) ∧ (∀ a, a ∉ Set.range u → h a ∉ F) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter (fun a => a ∈ Set.range u)
  let f : L → J := fun a => if ha : a ∈ Set.range u then v (Classical.choose ha) else Classical.choice inferInstance
  have f_eq (d : D) : f (u d) = v d := by
    have H : u d ∈ Set.range u := ⟨d,rfl⟩
    simp only [f,dite_eq_left H]
    rw [u.injective (Classical.choose_spec H)]
  have hs : IncreasingOn S f := by
    intro a ha b hb hab
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨y,rfl⟩ := (Finset.mem_filter.mp hb).2
    rw [f_eq,f_eq]
    exact v.strictMono (u.lt_iff_lt.mp hab)
  obtain ⟨f',same,h',avoid⟩ := increasing_extend S Finset.univ f hs F
  have hm : StrictMono f' := by
    intro a b hab
    exact h' a (by simp) b (by simp) hab
  let h : L ↪o J := OrderEmbedding.ofMapLEIff f' (fun a b => hm.le_iff_le)
  refine ⟨h,fun d => (same (u d) (by simp [S])).trans (f_eq d),?_⟩
  intro a ha
  exact avoid a (Finset.mem_univ _) (fun hm => ha (Finset.mem_filter.mp hm).2)

theorem extendIntoRatAvoid {D : Type w} [LinearOrder D] [Finite L]
    (u : D ↪o L) (v : D ↪o ℚ) (F : Finset ℚ) :
    ∃ h : L ↪o ℚ, (∀ d, h (u d) = v d) ∧ (∀ a, a ∉ Set.range u → h a ∉ F) :=
  extendIntoDenseAvoid u v F

end TwoTrees
