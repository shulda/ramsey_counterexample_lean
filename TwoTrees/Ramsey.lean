import TwoTrees.Bounds
import TwoTrees.Extend
import TwoTrees.Colour

namespace TwoTrees

universe u v

/-- Objects and embeddings, with the composition convention `g.comp f = g ∘ f`. -/
structure EmbeddingSystem (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : ∀ A, Hom A A
  comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)

namespace EmbeddingSystem

variable {Obj : Type u} (S : EmbeddingSystem.{u,v} Obj)

/-- Every colouring admits a copy on which at most `t` colours occur. -/
def Arrow (A B C : Obj) (r t : ℕ) : Prop :=
  ∀ χ : S.Hom A C → Fin r, ∃ f : S.Hom B C, ∃ colors : Finset (Fin r),
    colors.card ≤ t ∧ ∀ e : S.Hom A B, χ (S.comp f e) ∈ colors

theorem arrow_iff_card_image (A B C : Obj) (r t : ℕ) :
    S.Arrow A B C r t ↔ ∀ χ : S.Hom A C → Fin r, ∃ f : S.Hom B C,
      Nat.card (Set.range (fun e : S.Hom A B => χ (S.comp f e))) ≤ t := by
  classical
  constructor
  · intro h χ
    obtain ⟨f, colors, hc, hcolors⟩ := h χ
    let i : Set.range (fun e : S.Hom A B => χ (S.comp f e)) ↪ colors :=
      Function.Embedding.subtypeMap (Function.Embedding.refl _) fun _ hx => by
        obtain ⟨e, rfl⟩ := hx
        exact hcolors e
    have hc' := Nat.card_le_card_of_injective i i.injective
    refine ⟨f, hc'.trans ?_⟩
    simpa [Nat.card_eq_fintype_card] using hc
  · intro h χ
    obtain ⟨f, hf⟩ := h χ
    let colors : Set (Fin r) := Set.range (fun e : S.Hom A B => χ (S.comp f e))
    exact ⟨f, colors.toFinset, by simpa [colors, Nat.card_eq_fintype_card] using hf,
      fun e => Set.mem_toFinset.mpr (Set.mem_range_self e)⟩

def DegreeLE (A : Obj) (t : ℕ) : Prop :=
  ∀ B r, 1 ≤ r → ∃ C, S.Arrow A B C r t

def Ramsey : Prop := ∀ A B r, 1 ≤ r → ∃ C, S.Arrow A B C r 1

theorem not_arrow_of_allColours {A B C : Obj} {r t : ℕ} (ht : t < r)
    (χ : S.Hom A C → Fin r) (surj : ∀ f : S.Hom B C, ∀ d : Fin r,
      ∃ e : S.Hom A B, χ (S.comp f e) = d) : ¬ S.Arrow A B C r t := by
  intro h
  obtain ⟨f, colors, hc, hχ⟩ := h χ
  have he : colors = Finset.univ := Finset.eq_univ_of_forall (fun d => by
    obtain ⟨e, rfl⟩ := surj f d
    exact hχ e)
  rw [he, Finset.card_univ, Fintype.card_fin] at hc
  exact (not_le_of_gt ht) hc

end EmbeddingSystem

/-- An object of the finite two-tree class, including the empty structure. -/
structure FiniteObject where
  Carrier : Type
  rel : Rel Carrier
  finite : Finite Carrier
  good : Good rel

instance (A : FiniteObject) : Finite A.Carrier := A.finite

def finiteEmbeddings : EmbeddingSystem FiniteObject where
  Hom A B := Emb A.rel B.rel
  id A := Emb.id A.rel
  comp g f := g.comp f
  id_comp _ := Emb.ext (fun _ => rfl)
  comp_id _ := Emb.ext (fun _ => rfl)
  assoc _ _ _ := Emb.ext (fun _ => rfl)

abbrev Arrow := finiteEmbeddings.Arrow
abbrev DegreeLE := finiteEmbeddings.DegreeLE

def treeObject (n : ℕ) : FiniteObject := ⟨Leaf (Fin n), T n, inferInstance, goodTree _⟩

private def pairFun {V : Type u} (a b : V) (x : Leaf (Fin 0)) : V :=
  match x.1 with
  | .red => a
  | .blue => b

/-- Each red-blue pair is the image of the distinguished pair of `T 0`. -/
def pairEmbedding {V : Type u} {A : Rel V} (hA : Good A) {a b : V}
    (ha : A.red a) (hb : ¬ A.red b) : Emb (T 0) A where
  toEmbedding :=
    { toFun := pairFun a b
      inj' := by
        have hne : a ≠ b := fun he => hb (he ▸ ha)
        rintro ⟨p,x⟩ ⟨q,y⟩ hpq
        have hxy : x = y := Subsingleton.elim _ _
        cases p <;> cases q
        · exact Prod.ext rfl hxy
        · exact (hne hpq).elim
        · exact (hne hpq.symm).elim
        · exact Prod.ext rfl hxy }
  red_iff x := by
    rcases x with ⟨p,x⟩
    cases p <;> simp [pairFun, tree, ha, hb]
  cmp_iff p q s t := by
    have hn : ¬ Valid (T 0) p q := fun h =>
      (tree_valid_iff.mp h).2 (Subsingleton.elim _ _)
    have hm : ¬ Valid A (pairFun a b p) (pairFun a b q) := by
      rcases p with ⟨p,x⟩
      rcases q with ⟨q,y⟩
      cases p <;> cases q <;> simp [Valid, pairFun, ha, hb]
    exact iff_of_false (fun h => hm (hA.valid _ _ _ _ h).1)
      (fun h => hn ((goodTree _).valid _ _ _ _ h).1)

@[simp] theorem pairEmbedding_red {V : Type u} {A : Rel V} (hA : Good A) {a b : V}
    (ha : A.red a) (hb : ¬ A.red b) :
    pairEmbedding hA ha hb (.red, ∅) = a := rfl

@[simp] theorem pairEmbedding_blue {V : Type u} {A : Rel V} (hA : Good A) {a b : V}
    (ha : A.red a) (hb : ¬ A.red b) :
    pairEmbedding hA ha hb (.blue, ∅) = b := rfl

theorem pairObstruction (m : ℕ) (hm : 2 ≤ m) (C : FiniteObject) :
    ∃ χ : finiteEmbeddings.Hom (treeObject 0) C → Fin m,
      ∀ f : finiteEmbeddings.Hom (treeObject (2 * m - 3)) C, ∀ d : Fin m,
        ∃ e : finiteEmbeddings.Hom (treeObject 0) (treeObject (2 * m - 3)),
          χ (finiteEmbeddings.comp f e) = d := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨N, ⟨g⟩⟩ := embedFull C.good
  let χ (e : Emb (T 0) C.rel) : Fin m :=
    (ZMod.finEquiv m).symm (colour m (g (e (.red, ∅))).2 (g (e (.blue, ∅))).2)
  refine ⟨χ, ?_⟩
  intro f d
  change Emb (T (2 * m - 3)) C.rel at f
  obtain ⟨x, hx⟩ := allColoursOneRow m hm (g.comp f)
  obtain ⟨y, hy⟩ := hx (ZMod.finEquiv m d)
  let e : Emb (T 0) (T (2 * m - 3)) :=
    pairEmbedding (goodTree _) (a := (.red, x)) (b := (.blue, y)) rfl (by simp [tree])
  refine ⟨e, ?_⟩
  change (ZMod.finEquiv m).symm
    (colour m (g (f (e (.red, ∅)))).2 (g (f (e (.blue, ∅)))).2) = d
  change (ZMod.finEquiv m).symm (colour m (redWord (g.comp f) x)
    (blueWord (g.comp f) y)) = d
  rw [hy, RingEquiv.symm_apply_apply]

theorem pairInfiniteDegree (t : ℕ) : ¬ DegreeLE (treeObject 0) t := by
  intro h
  let m := max 2 (t + 1)
  have hm : 2 ≤ m := le_max_left ..
  have ht : t < m := lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_right ..)
  obtain ⟨C, hC⟩ := h (treeObject (2 * m - 3)) m (by omega)
  obtain ⟨χ, hχ⟩ := pairObstruction m hm C
  exact finiteEmbeddings.not_arrow_of_allColours ht χ hχ hC

end TwoTrees
