import TwoTrees.ArityBase
import Mathlib.Topology.Constructions
import Mathlib.Topology.Algebra.Group.Basic

open FirstOrder Filter
open scoped Topology
namespace TwoTrees
universe u v w u' v' w'

@[instance_reducible] def foAutTopology (L : Language.{u,v}) (M : Type w) [L.Structure M] :
    TopologicalSpace (M ≃[L] M) :=
  letI : TopologicalSpace M := ⊥
  TopologicalSpace.induced (fun g : M ≃[L] M => fun a : M => g a) inferInstance

instance {L : Language.{u,v}} {M : Type w} [L.Structure M] :
    TopologicalSpace (M ≃[L] M) := foAutTopology L M

instance {L : Language.{u,v}} {M : Type w} [L.Structure M] : Group (M ≃[L] M) where
  one := Language.Equiv.refl L M
  mul := Language.Equiv.comp
  mul_assoc a b c := Language.Equiv.comp_assoc c b a
  one_mul := Language.Equiv.refl_comp
  mul_one := Language.Equiv.comp_refl
  inv := Language.Equiv.symm
  inv_mul_cancel := Language.Equiv.symm_comp_self

def Fixes {L : Language.{u,v}} {M : Type w} [L.Structure M]
    (S : Finset M) (g : M ≃[L] M) : Prop := ∀ a ∈ S, g a = a

theorem finiteFixBasis {L : Language.{u,v}} {M : Type w} [L.Structure M]
    (U : Set (M ≃[L] M)) :
    U ∈ 𝓝 (Language.Equiv.refl L M) ↔ ∃ S : Finset M, {g | Fixes S g} ⊆ U := by
  classical
  let : TopologicalSpace M := ⊥
  let : DiscreteTopology M := ⟨rfl⟩
  let eval : (M ≃[L] M) → (M → M) := fun g a => g a
  change U ∈ @nhds _ (TopologicalSpace.induced eval inferInstance) _ ↔ _
  rw [nhds_induced,Filter.mem_comap]
  have hpi : 𝓝 (eval (Language.Equiv.refl L M)) = Filter.pi (fun i : M => pure i) := by
    rw [nhds_pi]
    congr 1
    funext i
    rw [nhds_discrete]
    rfl
  rw [hpi]
  constructor
  · rintro ⟨t,ht,htU⟩
    obtain ⟨I,hI,C,hC,hsub⟩ := Filter.mem_pi.mp ht
    refine ⟨hI.toFinset,?_⟩
    intro g hg
    apply htU
    apply hsub
    intro i hi
    have hfix := hg i (hI.mem_toFinset.mpr hi)
    change g i ∈ C i
    rw [hfix]
    exact Filter.mem_pure.mp (hC i)
  · rintro ⟨S,hS⟩
    let C : M → Set M := fun i => {i}
    let t := (↑S : Set M).pi C
    refine ⟨t,Filter.mem_pi.mpr ⟨↑S,S.finite_toSet,C,fun i => Filter.mem_pure.mpr rfl,Set.Subset.rfl⟩,?_⟩
    intro g hg
    apply hS
    intro i hi
    exact hg i hi

/-- A topological isomorphism of first-order automorphism groups, using the
composition operation of first-order equivalences. -/
structure TopAutIso (L : Language.{u,v}) (M : Type w) [L.Structure M]
    (K : Language.{u',v'}) (N : Type w') [K.Structure N] where
  toEquiv : (M ≃[L] M) ≃ (N ≃[K] N)
  comp_eq : ∀ a b, toEquiv (a.comp b) = (toEquiv a).comp (toEquiv b)
  continuous_toFun : Continuous toEquiv
  continuous_invFun : Continuous toEquiv.symm

def TopAutIso.ofContinuousMulEquiv {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {K : Language.{u',v'}} {N : Type w'} [K.Structure N]
    (e : (M ≃[L] M) ≃ₜ* (N ≃[K] N)) : TopAutIso L M K N where
  toEquiv := e.toMulEquiv.toEquiv
  comp_eq a b := e.toMulEquiv.map_mul a b
  continuous_toFun := e.continuous_toFun
  continuous_invFun := e.continuous_invFun

namespace TopAutIso
variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {K : Language.{u',v'}} {N : Type w'} [K.Structure N] (e : TopAutIso L M K N)

theorem identity : e.toEquiv (Language.Equiv.refl L M) = Language.Equiv.refl K N := by
  obtain ⟨x,hx⟩ := e.toEquiv.surjective (Language.Equiv.refl K N)
  have h := e.comp_eq (Language.Equiv.refl L M) x
  rwa [Language.Equiv.refl_comp,hx,Language.Equiv.comp_refl,eq_comm] at h

theorem inverse (g : M ≃[L] M) : e.toEquiv g.symm = (e.toEquiv g).symm := by
  have h := e.comp_eq g.symm g
  have he : g.symm.comp g = Language.Equiv.refl L M := Language.Equiv.ext (fun x => g.symm_apply_apply x)
  rw [he,identity] at h
  apply Language.Equiv.ext
  intro x
  have h' := congrArg (fun z : N ≃[K] N => z ((e.toEquiv g).symm x)) h
  simpa using h'.symm

theorem symm_identity :
    e.toEquiv.symm (Language.Equiv.refl K N) = Language.Equiv.refl L M :=
  e.toEquiv.symm_apply_eq.mpr e.identity.symm

theorem stabilizerSandwich (R : Finset M) :
    ∃ (A : Finset M) (d : Finset N), R ⊆ A ∧
      (∀ g, Fixes A g → Fixes d (e.toEquiv g)) ∧
      (∀ g, Fixes d (e.toEquiv g) → Fixes R g) := by
  classical
  have hR : {g | Fixes R g} ∈ 𝓝 (Language.Equiv.refl L M) :=
    (finiteFixBasis _).mpr ⟨R,Set.Subset.rfl⟩
  -- Apply continuity at the identity to the stabilizer, then use the basis twice.
  have hU : e.toEquiv.symm ⁻¹' {g | Fixes R g} ∈ 𝓝 (Language.Equiv.refl K N) :=
    e.continuous_invFun.continuousAt.preimage_mem_nhds (by simpa only [e.symm_identity] using hR)
  obtain ⟨d,hd⟩ := (finiteFixBasis _).mp hU
  have hdN : {g | Fixes d g} ∈ 𝓝 (Language.Equiv.refl K N) :=
    (finiteFixBasis _).mpr ⟨d,Set.Subset.rfl⟩
  have hV : e.toEquiv ⁻¹' {g | Fixes d g} ∈ 𝓝 (Language.Equiv.refl L M) :=
    e.continuous_toFun.continuousAt.preimage_mem_nhds (by simpa only [e.identity] using hdN)
  obtain ⟨A,hA⟩ := (finiteFixBasis _).mp hV
  refine ⟨R ∪ A,d,Finset.subset_union_left,fun g hg => hA (fun x hx => hg x (Finset.mem_union_right _ hx)),?_⟩
  intro g hg
  have h := hd hg
  change Fixes R (e.toEquiv.symm (e.toEquiv g)) at h
  simpa using h

end TopAutIso
end TwoTrees
