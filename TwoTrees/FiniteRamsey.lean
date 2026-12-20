import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open scoped BigOperators

namespace TwoTrees

private def SetRamsey {D : Type*} (a : ℕ) (goal : D → ℕ) (N : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] (s : Finset α), N ≤ s.card → ∀ c : Finset α → D,
    ∃ d, ∃ t ⊆ s, t.card = goal d ∧ ∀ u ⊆ t, u.card = a → c u = d

private theorem finiteSetRamsey {D : Type*} [Fintype D] [Nonempty D] (a : ℕ) :
    ∀ goal : D → ℕ, ∃ N, SetRamsey a goal N := by
  classical
  induction a with
  | zero =>
      intro goal
      refine ⟨∑ d, goal d, ?_⟩
      intro α _ s hs c
      let d := c ∅
      have hd : goal d ≤ ∑ e, goal e :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
      obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hd.trans hs)
      refine ⟨d, t, hts, ht, ?_⟩
      intro u _ hu
      rw [Finset.card_eq_zero.mp hu]
  | succ a ih =>
      -- Unequal target sizes let us lower the target in the colour of a vertex link.
      have step (k : ℕ) : ∀ goal : D → ℕ, (∑ d, goal d) = k →
          ∃ N, SetRamsey (a + 1) goal N := by
        induction k using Nat.strong_induction_on with
        | ind k ihk =>
            intro goal hgoal
            by_cases hsmall : ∃ d, goal d ≤ a
            · obtain ⟨d, hd⟩ := hsmall
              refine ⟨goal d, ?_⟩
              intro α _ s hs c
              obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs
              refine ⟨d, t, hts, ht, ?_⟩
              intro u hut hu
              have hc := Finset.card_le_card hut
              omega
            · push Not at hsmall
              let smaller (d e : D) : ℕ := if e = d then goal e - 1 else goal e
              have hdecrease (d : D) : (∑ e, smaller d e) < k := by
                rw [← hgoal]
                apply Finset.sum_lt_sum
                · intro e _
                  by_cases he : e = d <;> simp [smaller, he]
                · refine ⟨d, Finset.mem_univ d, ?_⟩
                  simp only [smaller, ite_eq_left rfl]
                  have := hsmall d
                  omega
              choose bound hbound using fun d => ihk _
                (hdecrease d) (smaller d) rfl
              -- The link must be large enough for every possible colour.
              obtain ⟨M, hM⟩ := ih (fun _ => ∑ d, bound d)
              refine ⟨M + 1, ?_⟩
              intro α _ s hs c
              obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
              have hs' : M ≤ (s.erase x).card := by
                have := Finset.card_erase_add_one hx
                omega
              obtain ⟨d, v, hv, hcard, hlink⟩ :=
                hM (s.erase x) hs' (fun u => c (insert x u))
              have hbound' : bound d ≤ v.card := by
                rw [hcard]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
              obtain ⟨e, t, ht, htcard, hmono⟩ := hbound d v hbound' c
              have hts : t ⊆ s := ht.trans (hv.trans (Finset.erase_subset _ _))
              by_cases he : e = d
              · subst e
                have hxt : x ∉ t := fun h =>
                  (Finset.mem_erase.mp (hv (ht h))).1 rfl
                refine ⟨d, insert x t, Finset.insert_subset hx hts, ?_, ?_⟩
                · rw [Finset.card_insert_of_notMem hxt, htcard]
                  simp only [smaller, ite_eq_left rfl]
                  have := hsmall d
                  omega
                · intro u hu huc
                  by_cases hxu : x ∈ u
                  · have hut : u.erase x ⊆ t := by
                      intro y hy
                      exact (Finset.mem_insert.mp (hu (Finset.mem_erase.mp hy).2)).resolve_left
                        (Finset.mem_erase.mp hy).1
                    have huc' : (u.erase x).card = a := by
                      have := Finset.card_erase_add_one hxu
                      omega
                    simpa [Finset.insert_erase hxu] using hlink (u.erase x) (hut.trans ht) huc'
                  · apply hmono u _ huc
                    intro y hy
                    exact (Finset.mem_insert.mp (hu hy)).resolve_left (fun eq => hxu (eq ▸ hy))
              · exact ⟨e, t, hts, by simpa [smaller, he] using htcard, hmono⟩
      intro goal
      exact step _ goal rfl

private noncomputable def chainEnumeration (L : Type*) [LinearOrder L] [Fintype L] :
    L ≃o Fin (Fintype.card L) :=
  (((Finset.univ : Finset L).orderIsoOfFin Finset.card_univ).trans
    ((Set.orderIsoOfEq _ _ Finset.coe_univ).trans OrderIso.Set.univ)).symm

theorem chainRamsey (A B D : Type*) [LinearOrder A] [LinearOrder B]
    [Fintype A] [Fintype B] [Fintype D] [Nonempty D] :
    ∃ N, ∀ c : (A ↪o Fin N) → D,
      ∃ j : B ↪o Fin N, ∀ i i' : A ↪o B, c (i.trans j) = c (i'.trans j) := by
  classical
  obtain ⟨N, hN⟩ := finiteSetRamsey (D := D) (Fintype.card A) (fun _ => Fintype.card B)
  refine ⟨N, ?_⟩
  intro c
  let extend (s : Finset (Fin N)) : D :=
    if hs : s.card = Fintype.card A then
      c ((chainEnumeration A).toOrderEmbedding.trans (s.orderEmbOfFin hs))
    else Classical.choice inferInstance
  have hex (f : A ↪o Fin N) :
      extend (Finset.univ.map f.toEmbedding) = c f := by
    have hc : (Finset.univ.map f.toEmbedding).card = Fintype.card A := by simp
    rw [show extend (Finset.univ.map f.toEmbedding) =
      c ((chainEnumeration A).toOrderEmbedding.trans
        ((Finset.univ.map f.toEmbedding).orderEmbOfFin hc)) by simp [extend, hc]]
    congr 1
    have hh := Finset.orderEmbOfFin_unique hc (f := fun i => f ((chainEnumeration A).symm i))
      (fun i => Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (f.strictMono.comp (chainEnumeration A).symm.strictMono)
    apply RelEmbedding.ext
    intro x
    change ((Finset.univ.map f.toEmbedding).orderEmbOfFin hc) (chainEnumeration A x) = _
    rw [← congrFun hh (chainEnumeration A x), OrderIso.symm_apply_apply]
  obtain ⟨d, t, _, ht, hmono⟩ := hN (Finset.univ : Finset (Fin N)) (by simp) extend
  let j := (chainEnumeration B).toOrderEmbedding.trans (t.orderEmbOfFin ht)
  refine ⟨j, ?_⟩
  have h (i : A ↪o B) : c (i.trans j) = d := by
    rw [← hex]
    apply hmono
    · intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
      exact t.orderEmbOfFin_mem ht _
    · simp
  intro i i'
  exact (h i).trans (h i').symm

end TwoTrees
