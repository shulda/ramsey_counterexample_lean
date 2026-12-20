import TwoTrees.Ramsey

namespace TwoTrees

universe u v w

/-- Admissible expansions of each object and restriction along every embedding. -/
structure Expansion {Obj : Type u} (S : EmbeddingSystem.{u,v} Obj) where
  E : Obj → Type w
  nonempty : ∀ A, Nonempty (E A)
  pull : ∀ {A B}, S.Hom A B → E B → E A
  pull_id : ∀ {A} (a : E A), pull (S.id A) a = a
  pull_comp : ∀ {A B C} (g : S.Hom B C) (f : S.Hom A B) (c : E C),
    pull (S.comp g f) c = pull f (pull g c)

namespace Expansion

variable {Obj : Type u} {S : EmbeddingSystem.{u,v} Obj} (X : Expansion.{u,v,w} S)

abbrev Object := Σ A, X.E A

def Lift (A B : X.Object) :=
  { e : S.Hom A.1 B.1 // X.pull e B.2 = A.2 }

def expanded : EmbeddingSystem X.Object where
  Hom := X.Lift
  id A := ⟨S.id A.1, X.pull_id A.2⟩
  comp g f := ⟨S.comp g.val f.val, by rw [X.pull_comp, g.property, f.property]⟩
  id_comp f := Subtype.ext (S.id_comp f.val)
  comp_id f := Subtype.ext (S.comp_id f.val)
  assoc h g f := Subtype.ext (S.assoc h.val g.val f.val)

private theorem canonicalColours (A : Obj) (s : Finset (X.E A)) (B : X.Object)
    {r : ℕ} (hr : 1 ≤ r) (hR : X.expanded.Ramsey) :
    ∃ C : X.Object, ∀ χ : S.Hom A C.1 → Fin r, ∃ f : X.Lift B C,
      ∀ e e' : S.Hom A B.1, X.pull e B.2 ∈ s → X.pull e B.2 = X.pull e' B.2 →
        χ (S.comp f.val e) = χ (S.comp f.val e') := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨B, fun _ => ⟨X.expanded.id B, by simp⟩⟩
  | insert a s _ ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨C, hC⟩ := hR ⟨A,a⟩ D r hr
    refine ⟨C, fun χ => ?_⟩
    obtain ⟨g, colors, hc, hcolors⟩ := hC (fun e => χ e.val)
    obtain ⟨f, hf⟩ := hD (fun e => χ (S.comp g.val e))
    refine ⟨X.expanded.comp g f, fun e e' he he' => ?_⟩
    change χ (S.comp (S.comp g.val f.val) e) = χ (S.comp (S.comp g.val f.val) e')
    simp only [S.assoc]
    rcases Finset.mem_insert.mp he with ha | hs
    · have h₁ : X.pull (S.comp f.val e) D.2 = a := by
        rw [X.pull_comp, f.property, ha]
      have h₂ : X.pull (S.comp f.val e') D.2 = a := by
        rw [X.pull_comp, f.property, ← he', ha]
      exact (Finset.card_le_one.mp hc) _ (hcolors ⟨S.comp f.val e, h₁⟩)
        _ (hcolors ⟨S.comp f.val e', h₂⟩)
    · exact hf e e' hs he'

theorem degreeLE_of_precompactRamsey (hR : X.expanded.Ramsey)
    (A : Obj) [Finite (X.E A)] : S.DegreeLE A (Nat.card (X.E A)) := by
  classical
  let : Fintype (X.E A) := Fintype.ofFinite _
  intro B r hr
  let Bplus : X.Object := ⟨B, Classical.choice (X.nonempty B)⟩
  obtain ⟨C, hC⟩ := X.canonicalColours A Finset.univ Bplus hr hR
  refine ⟨C.1, fun χ => ?_⟩
  obtain ⟨f, hf⟩ := hC χ
  let color (a : X.E A) : Fin r :=
    if h : ∃ e : S.Hom A B, X.pull e Bplus.2 = a
    then χ (S.comp f.val (Classical.choose h))
    else ⟨0, hr⟩
  refine ⟨f.val, Finset.univ.image color, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using
      (Finset.card_image_le (s := Finset.univ) (f := color))
  · intro e
    let a := X.pull e Bplus.2
    have h : ∃ e : S.Hom A B, X.pull e Bplus.2 = a := ⟨e, rfl⟩
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    simp only [color, dite_eq_left h]
    exact hf _ _ (Finset.mem_univ _) (Classical.choose_spec h)

theorem not_ramsey_of_infiniteDegree (A : Obj) [Finite (X.E A)]
    (h : ∀ t, ¬ S.DegreeLE A t) : ¬ X.expanded.Ramsey :=
  fun hR => h _ (X.degreeLE_of_precompactRamsey hR A)

end Expansion

/-- The extra relations, indexed separately for each arity. -/
abbrev Interpretation (D : ℕ → Type w) (V : Type u) :=
  ∀ k, D k → (Fin k → V) → Prop

def pullInterpretation {D : ℕ → Type w} {V : Type u} {W : Type v} (f : V → W)
    (J : Interpretation D W) : Interpretation D V :=
  fun k d a => J k d (f ∘ a)

instance (D : ℕ → Type w) (V : Type u) [Finite V] [Finite (Σ k, D k)] :
    Finite (Interpretation D V) :=
  Finite.of_injective
    (fun J (d : Σ k, D k) (a : Fin d.1 → V) => J d.1 d.2 a)
    (by intro J J' h; funext k d a; exact congrFun (congrFun h ⟨k,d⟩) a)

/-- A relational expansion class on the labelled carriers. -/
structure RelationalExpansion (D : ℕ → Type w) where
  admissible : ∀ A : FiniteObject, Set (Interpretation D A.Carrier)
  nonempty : ∀ A, (admissible A).Nonempty
  closed : ∀ {A B : FiniteObject} (f : Emb A.rel B.rel) {J}, J ∈ admissible B →
    pullInterpretation f J ∈ admissible A

namespace RelationalExpansion

variable {D : ℕ → Type w} (X : RelationalExpansion D)

def toExpansion : Expansion finiteEmbeddings where
  E A := X.admissible A
  nonempty A := (X.nonempty A).to_subtype
  pull {A B} f J := by
    change Emb A.rel B.rel at f
    exact ⟨pullInterpretation f J.val, X.closed f J.property⟩
  pull_id _ := Subtype.ext (by rfl)
  pull_comp _ _ _ := Subtype.ext (by rfl)

/-- A lift is precisely an embedding of the base structures which preserves
and reflects every added relation on every tuple, including repeated entries. -/
theorem pull_eq_iff {A B : FiniteObject} (f : Emb A.rel B.rel)
    (I : X.admissible A) (J : X.admissible B) :
    X.toExpansion.pull f J = I ↔
      ∀ k (d : D k) (a : Fin k → A.Carrier), J.val k d (f ∘ a) ↔ I.val k d a := by
  change (⟨pullInterpretation f J.val, X.closed f J.property⟩ : X.admissible A) = I ↔ _
  rw [Subtype.ext_iff]
  constructor
  · intro h k d a
    exact Iff.of_eq (congrFun (congrFun (congrFun h k) d) a)
  · intro h
    funext k d a
    exact propext (h k d a)

def Precompact : Prop := ∀ A, Finite (X.toExpansion.E A)

theorem precompact_of_finiteLanguage [Finite (Σ k, D k)] : X.Precompact := by
  intro A
  exact inferInstanceAs (Finite {J // J ∈ X.admissible A})

end RelationalExpansion

theorem noPrecompactExpansion {D : ℕ → Type w} (X : RelationalExpansion D)
    (hX : X.Precompact) : ¬ X.toExpansion.expanded.Ramsey := by
  let : Finite (X.toExpansion.E (treeObject 0)) := hX (treeObject 0)
  exact X.toExpansion.not_ramsey_of_infiniteDegree (treeObject 0) pairInfiniteDegree

end TwoTrees
