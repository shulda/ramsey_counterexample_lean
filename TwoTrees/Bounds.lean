import TwoTrees.Basic

namespace TwoTrees

universe u v
variable {V : Type u} {W : Type v} {A : Rel V} {B : Rel W}

namespace Emb

theorem twoMin_iff (f : Emb A B) (a b c d e g : V) :
    TwoMin B (f a, f b) (f c, f d) (f e, f g) ↔ TwoMin A (a,b) (c,d) (e,g) := by
  simp only [TwoMin, tied, before, compare, f.cmp_iff]

theorem twoMax_iff (f : Emb A B) (a b c d e g : V) :
    TwoMax B (f a, f b) (f c, f d) (f e, f g) ↔ TwoMax A (a,b) (c,d) (e,g) := by
  simp only [TwoMax, tied, before, compare, f.cmp_iff]

end Emb

theorem Good.of_emb (h : Good B) (f : Emb A B) : Good A where
  valid a b c d hp := by
    obtain ⟨hl, hr⟩ := h.valid _ _ _ _ ((f.cmp_iff _ _ _ _).mpr hp)
    exact ⟨(f.valid_iff _ _).mp hl, (f.valid_iff _ _).mp hr⟩
  swap_left a b c d := (f.cmp_iff _ _ _ _).symm.trans
    ((h.swap_left _ _ _ _).trans (f.cmp_iff _ _ _ _))
  swap_right a b c d := (f.cmp_iff _ _ _ _).symm.trans
    ((h.swap_right _ _ _ _).trans (f.cmp_iff _ _ _ _))
  refl a b hp := (f.cmp_iff _ _ _ _).mp (h.refl _ _ ((f.valid_iff _ _).mpr hp))
  trans a b c d e g hp hq := (f.cmp_iff _ _ _ _).mp
    (h.trans _ _ _ _ _ _ ((f.cmp_iff _ _ _ _).mpr hp) ((f.cmp_iff _ _ _ _).mpr hq))
  total a b c d hp hq := (h.total _ _ _ _ ((f.valid_iff _ _).mpr hp)
    ((f.valid_iff _ _).mpr hq)).imp (f.cmp_iff _ _ _ _).mp (f.cmp_iff _ _ _ _).mp
  triangle_red a b c hab hac hbc hr := (f.twoMin_iff _ _ _ _ _ _).mp
    (h.triangle_red _ _ _ ((f.valid_iff _ _).mpr hab) ((f.valid_iff _ _).mpr hac)
      (f.injective.ne hbc) ((f.red_iff _).mpr hr))
  triangle_blue a b c hab hac hbc hr := (f.twoMax_iff _ _ _ _ _ _).mp
    (h.triangle_blue _ _ _ ((f.valid_iff _ _).mpr hab) ((f.valid_iff _ _).mpr hac)
      (f.injective.ne hbc) (fun hred => hr ((f.red_iff _).mp hred)))

def incl (s : Finset V) : s ↪ V :=
  Function.Embedding.subtype (· ∈ s)

def induced (A : Rel V) (s : Finset V) : Rel s := pull A (incl s)

private theorem listGood (A : Rel V)
    (h : ∀ s : Finset V, s.card ≤ 6 → Good (induced A s))
    [DecidableEq V] (l : List V) (hl : l.length ≤ 6) :
    Good (induced A l.toFinset) :=
  h _ ((List.toFinset_card_le _).trans hl)

theorem good_iff_sixLocal :
    Good A ↔ ∀ s : Finset V, s.card ≤ 6 → Good (induced A s) := by
  classical
  constructor
  · intro h s _
    exact h.of_emb (pullEmb A (incl s))
  · intro h
    constructor
    · intro a b c d hp
      let g := listGood A h [a,b,c,d] (by simp)
      let f := pullEmb A (incl ([a,b,c,d] : List V).toFinset)
      obtain ⟨hl, hr⟩ := g.valid ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ ⟨d, by simp⟩ hp
      exact ⟨(f.valid_iff _ _).mpr hl, (f.valid_iff _ _).mpr hr⟩
    · intro a b c d
      exact (listGood A h [a,b,c,d] (by simp)).swap_left
        ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ ⟨d, by simp⟩
    · intro a b c d
      exact (listGood A h [a,b,c,d] (by simp)).swap_right
        ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ ⟨d, by simp⟩
    · intro a b hp
      let f := pullEmb A (incl ([a,b] : List V).toFinset)
      exact (listGood A h [a,b] (by simp)).refl
        ⟨a, by simp⟩ ⟨b, by simp⟩ ((f.valid_iff _ _).mp hp)
    · intro a b c d e f hp hq
      exact (listGood A h [a,b,c,d,e,f] (by simp)).trans
        ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ ⟨d, by simp⟩ ⟨e, by simp⟩ ⟨f, by simp⟩ hp hq
    · intro a b c d hp hq
      let f := pullEmb A (incl ([a,b,c,d] : List V).toFinset)
      exact (listGood A h [a,b,c,d] (by simp)).total
        ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩ ⟨d, by simp⟩
        ((f.valid_iff _ _).mp hp) ((f.valid_iff _ _).mp hq)
    · intro a b c hab hac hbc hr
      let f := pullEmb A (incl ([a,b,c] : List V).toFinset)
      exact (f.twoMin_iff _ _ _ _ _ _).mp
        ((listGood A h [a,b,c] (by simp)).triangle_red
          ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩
          ((f.valid_iff _ _).mp hab) ((f.valid_iff _ _).mp hac)
          (fun he => hbc (congrArg Subtype.val he)) hr)
    · intro a b c hab hac hbc hr
      let f := pullEmb A (incl ([a,b,c] : List V).toFinset)
      exact (f.twoMax_iff _ _ _ _ _ _).mp
        ((listGood A h [a,b,c] (by simp)).triangle_blue
          ⟨a, by simp⟩ ⟨b, by simp⟩ ⟨c, by simp⟩
          ((f.valid_iff _ _).mp hab) ((f.valid_iff _ _).mp hac)
          (fun he => hbc (congrArg Subtype.val he)) hr)

instance [Finite V] : Finite (Rel V) :=
  Finite.of_injective (fun A : Rel V => (A.red, A.cmp)) (by
    rintro ⟨red, cmp⟩ ⟨red', cmp'⟩ h
    exact congrArg₂ Rel.mk (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- All labelled structures of size at most six. -/
abbrev SmallRel := Σ k : Fin 7, Rel (Fin k.val)

/-- The finite list of all labelled structures of size at most six that fail `Good`. -/
noncomputable def forbidden : Finset SmallRel := by
  classical
  letI : Fintype SmallRel := Fintype.ofFinite _
  exact Finset.univ.filter (fun F => ¬ Good F.2)

@[simp] theorem mem_forbidden (F : SmallRel) : F ∈ forbidden ↔ ¬ Good F.2 := by
  classical
  simp [forbidden]

theorem finiteBounds : Good A ↔ ∀ F ∈ forbidden, ¬ Nonempty (Emb F.2 A) := by
  constructor
  · intro h F hF ⟨e⟩
    exact (mem_forbidden F).mp hF (h.of_emb e)
  · intro h
    apply good_iff_sixLocal.mpr
    intro s hs
    let i := s.equivFin.symm
    let F : SmallRel := ⟨⟨s.card, by omega⟩, pull (induced A s) i⟩
    have hg : Good F.2 := by
      by_contra hn
      exact h F ((mem_forbidden F).mpr hn)
        ⟨(pullEmb A (incl s)).comp (pullEmb (induced A s) i.toEmbedding)⟩
    exact hg.of_emb
      { toEmbedding := s.equivFin.toEmbedding
        red_iff a := by change A.red (i (i.symm a)) ↔ A.red a; simp
        cmp_iff a b c d := by
          change A.cmp (i (i.symm a)) (i (i.symm b)) (i (i.symm c)) (i (i.symm d)) ↔ _
          simp [induced, pull, incl] }

end TwoTrees
