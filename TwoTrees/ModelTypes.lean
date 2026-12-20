import TwoTrees.ArityBase
import TwoTrees.Swap

/-! Transfer the orbit bound to complete one-types over finite sets in
arbitrary models. Only the finite relational signature and homogeneity of
the reference model are used in the transfer. -/

open FirstOrder
namespace TwoTrees

section Transfer
variable {L : Language.{0,0}} {P : Type} [L.Structure P]
  {M : Type*} [L.Structure M] {N : Type*} [L.Structure N]
  {J : Type*}

def SameTupleType (L : Language.{0,0}) {M : Type*} [L.Structure M]
    {N : Type*} [L.Structure N] (f : J → M) (g : J → N) : Prop :=
  ∀ φ : L.Formula J, φ.Realize f ↔ φ.Realize g

theorem SameTupleType.restrict {f : J → M} {g : J → N}
    (h : SameTupleType L f g) {K : Type*} (i : K → J) :
    SameTupleType L (f ∘ i) (g ∘ i) := by
  intro φ
  simpa only [Language.Formula.realize_relabel] using h (φ.relabel i)

private abbrev AtomIndex (L : Language.{0,0}) (J : Type*) :=
  (J × J) ⊕ Σ r : (Σ n, L.Relations n), Fin r.1 → J

private def diagramAtom (L : Language.{0,0}) (J : Type*) :
    AtomIndex L J → L.Formula J
  | .inl (i,j) => (Language.Term.var i).equal (Language.Term.var j)
  | .inr ⟨⟨_,r⟩,a⟩ => r.formula (Language.Term.var ∘ a)

private theorem matchAtoms [L.IsRelational] (hP : L.IsUltrahomogeneous P)
    [Finite J] (f g : J → P)
    (h : ∀ i, (diagramAtom L J i).Realize f ↔ (diagramAtom L J i).Realize g) :
    ∃ σ : P ≃[L] P, ∀ j, σ (f j) = g j := by
  apply genericMatchTuples hP
  · intro a b
    simpa only [diagramAtom, Language.Formula.realize_equal, Language.Term.realize_var]
      using h (.inl (a,b))
  · intro n r a
    simpa only [diagramAtom, Language.Formula.realize_rel, Function.comp_def,
      Language.Term.realize_var] using h (.inr ⟨⟨n,r⟩,a⟩)

private theorem transfer [M ⊨ L.completeTheory P] [Finite J] (φ : L.Formula J)
    (hφ : ∀ b : J → P, φ.Realize b) (b : J → M) : φ.Realize b := by
  let ψ : L.Sentence := Language.Formula.iAlls J (φ.relabel (Sum.inr : J → Empty ⊕ J))
  have hψ : P ⊨ ψ := by
    change Language.Formula.Realize ψ (default : Empty → P)
    apply (Language.Formula.realize_iAlls (v := (default : Empty → P))).mpr
    intro a
    exact Language.Formula.realize_relabel.mpr (hφ a)
  have hM : M ⊨ ψ :=
    (L.completeTheory P).realize_sentence_of_mem (Language.mem_completeTheory.mpr hψ)
  change Language.Formula.Realize ψ (default : Empty → M) at hM
  have res := Language.Formula.realize_relabel.mp
    ((Language.Formula.realize_iAlls (v := (default : Empty → M))).mp hM b)
  exact res

/-- A finite tuple in any model of the complete theory has a representative
of its full first-order type in the homogeneous reference structure. -/
theorem realizeTupleType [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (hP : L.IsUltrahomogeneous P) [M ⊨ L.completeTheory P] [Finite J] (b : J → M) :
    ∃ a : J → P, SameTupleType L b a := by
  classical
  let δ : L.Formula J := Language.Formula.iInf fun i : AtomIndex L J =>
    if (diagramAtom L J i).Realize b then diagramAtom L J i else (diagramAtom L J i).not
  have hb : δ.Realize b := by
    apply Language.Formula.realize_iInf.mpr
    intro i
    split <;> simp_all only [Language.Formula.realize_not, not_false_eq_true]
  have hex : ∃ a : J → P, δ.Realize a := by
    by_contra! h
    exact Language.Formula.realize_not.mp
      (transfer (P := P) δ.not (fun a => Language.Formula.realize_not.mpr (h a)) b) hb
  obtain ⟨a,ha⟩ := hex
  have align (c : J → P) (hc : δ.Realize c) : ∃ σ : P ≃[L] P, ∀ j, σ (c j) = a j := by
    apply matchAtoms hP
    intro i
    have hc' := Language.Formula.realize_iInf.mp hc i
    have ha' := Language.Formula.realize_iInf.mp ha i
    by_cases h : (diagramAtom L J i).Realize b <;>
      simp only [h, ite_true, ite_false, Language.Formula.realize_not] at hc' ha' <;>
      exact by tauto
  have back (φ : L.Formula J) (hφ : φ.Realize a) : φ.Realize b := by
    refine Language.Formula.realize_imp.mp (transfer (P := P) (δ.imp φ) ?_ b) hb
    intro c
    apply Language.Formula.realize_imp.mpr
    intro hc
    obtain ⟨σ,hσ⟩ := align c hc
    have hs : ⇑σ.toElementaryEmbedding ∘ c = a := funext hσ
    exact (σ.toElementaryEmbedding.map_formula φ c).mp (hs.symm ▸ hφ)
  refine ⟨a,fun φ => ⟨?_,back φ⟩⟩
  intro hφ
  by_contra h
  exact Language.Formula.realize_not.mp (back φ.not (Language.Formula.realize_not.mpr h)) hφ

/-- The extra variable is indexed by `none`. Every element of the finite
parameter set has its own variable. -/
def SameTypeOver (L : Language.{0,0}) {M : Type*} [L.Structure M]
    (S : Finset M) (x y : M) : Prop :=
  SameTupleType L (fun i : Option ↑S => i.elim x Subtype.val)
    (fun i : Option ↑S => i.elim y Subtype.val)

theorem transferOrbitBound [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (hP : L.IsUltrahomogeneous P) (k : ℕ)
    (bound : ∀ (T : Finset P) (x : P), ∃ U : Finset P, U ⊆ T ∧ U.card ≤ k ∧
      ∀ y, (∃ g : P ≃[L] P, (∀ a ∈ U, g a = a) ∧ g x = y) →
        ∃ g : P ≃[L] P, (∀ a ∈ T, g a = a) ∧ g x = y)
    [M ⊨ L.completeTheory P] (S : Finset M) (x : M) :
    ∃ B : Finset M, B ⊆ S ∧ B.card ≤ k ∧ ∀ y, SameTypeOver L B x y → SameTypeOver L S x y := by
  classical
  let tuple (z : M) (i : Option ↑S) := i.elim z Subtype.val
  obtain ⟨f,hf⟩ := realizeTupleType hP (tuple x)
  let T : Finset P := Finset.univ.image (fun i : ↑S => f (some i))
  obtain ⟨U,hU,hk,hu⟩ := bound T (f none)
  have pick (u : ↑U) : ∃ i : ↑S, f (some i) = u.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hU u.property)
    exact ⟨i,hi⟩
  choose i hi using pick
  let B := Finset.univ.image (fun u : ↑U => (i u).val)
  have hB : B ⊆ S := by
    intro b hb
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
    exact (i u).property
  have hcard : B.card ≤ k := Finset.card_image_le.trans (by simpa using hk)
  refine ⟨B,hB,hcard,?_⟩
  intro y hxy
  obtain ⟨g,hg⟩ := realizeTupleType hP (tuple y)
  -- First align all parameters of the two realizations.
  have hag : SameTupleType L (g ∘ some) (f ∘ some) := fun φ =>
    ((hg.restrict some) φ).symm.trans ((hf.restrict some) φ)
  obtain ⟨σ,hσ⟩ := matchAtoms hP (g ∘ some) (f ∘ some) (fun d => hag (diagramAtom L _ d))
  let w := σ (g none)
  let g' := ⇑σ.toElementaryEmbedding ∘ g
  have hg' : SameTupleType L (tuple y) g' :=
    fun φ => (hg φ).trans (σ.toElementaryEmbedding.map_formula φ g).symm
  -- Transfer agreement on B back to the selected U in the reference model.
  let j (u : ↑U) : ↑B := ⟨(i u).val, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
  have ht : SameTupleType L (f ∘ Option.map i) (g' ∘ Option.map i) := by
    have H := SameTupleType.restrict hxy (Option.map j)
    intro φ
    refine ((hf.restrict (Option.map i)) φ).symm.trans (Iff.trans ?_
      ((hg'.restrict (Option.map i)) φ))
    have he (z : M) : tuple z ∘ Option.map i =
        (fun a : Option ↑B => a.elim z Subtype.val) ∘ Option.map j := by
      funext a
      cases a <;> rfl
    rw [he x, he y]
    exact H φ
  obtain ⟨τ,hτ⟩ := matchAtoms hP _ _ (fun d => ht (diagramAtom L _ d))
  have fixes : ∀ a ∈ U, τ a = a := by
    intro a ha
    let u : ↑U := ⟨a,ha⟩
    have e : τ (f (some (i u))) = σ (g (some (i u))) := hτ (some u)
    exact (congrArg τ (hi u).symm).trans (e.trans ((hσ (i u)).trans (hi u)))
  obtain ⟨ρ,hρ,hw⟩ := hu w ⟨τ,fixes,hτ none⟩
  have hfg : ⇑ρ.toElementaryEmbedding ∘ f = g' := by
    funext a
    cases a with
    | none => exact hw
    | some a =>
      exact (hρ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))).trans (hσ a).symm
  intro φ
  have h := ρ.toElementaryEmbedding.map_formula φ f
  rw [hfg] at h
  exact (hf φ).trans (h.symm.trans (hg' φ).symm)

end Transfer

instance : Finite (Σ n, Lang.Relations n) := by
  let r : Bool → Σ n, Lang.Relations n
    | false => ⟨1,Sym.unary⟩
    | true => ⟨4,Sym.compare⟩
  apply Finite.of_surjective r
  rintro ⟨n,s⟩
  change Sym n at s
  cases s
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

instance : Finite (Σ n, SwapLang.Relations n) := by
  let r : Option Bool → Σ n, SwapLang.Relations n
    | none => ⟨2,SwapSym.same⟩
    | some false => ⟨4,SwapSym.le⟩
    | some true => ⟨4,SwapSym.lt⟩
  apply Finite.of_surjective r
  rintro ⟨n,s⟩
  change SwapSym n at s
  cases s
  · exact ⟨none,rfl⟩
  · exact ⟨some false,rfl⟩
  · exact ⟨some true,rfl⟩

theorem fiveParameterTypes_models {M : Type*} [Lang.Structure M]
    [M ⊨ Lang.completeTheory Limit] (S : Finset M) (x : M) :
    ∃ B : Finset M, B ⊆ S ∧ B.card ≤ 5 ∧
      ∀ y, SameTypeOver Lang B x y → SameTypeOver Lang S x y := by
  apply transferOrbitBound limitHomogeneous
  intro T a
  obtain ⟨U,hU,hk,h⟩ := fiveParameters T a
  exact ⟨U,hU,hk,fun b => (h b).mp⟩

theorem swapFiveParameterTypes_models {M : Type*} [SwapLang.Structure M]
    [M ⊨ SwapLang.completeTheory Limit] (S : Finset M) (x : M) :
    ∃ B : Finset M, B ⊆ S ∧ B.card ≤ 5 ∧
      ∀ y, SameTypeOver SwapLang B x y → SameTypeOver SwapLang S x y := by
  apply transferOrbitBound swapHomogeneous
  intro T a
  obtain ⟨U,hU,hk,h⟩ := swapFiveParameters T a
  exact ⟨U,hU,hk,fun b => (h b).mp⟩

end TwoTrees
