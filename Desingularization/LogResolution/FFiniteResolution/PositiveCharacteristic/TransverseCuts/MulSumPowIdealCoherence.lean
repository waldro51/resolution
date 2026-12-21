module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.CoherentMinorsIdealStability

@[expose] public section

section CutOutByBoundary

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isResidueMap (hB : SubalgebraSpecProperties k) (ξ : Subalgebra k K) (hξ : IsLocalSubalgebra ξ) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra k K') (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ := by
  have : IsLocalRing ξ := hB.loc_iff.1 hξ
  refine ⟨IsLocalRing.ResidueField ξ, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k ξ (IsLocalRing.ResidueField ξ), ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨a, by simp⟩
  · intro f
    rw [hB.isU_iff]
    simp [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem isOpenIn_self (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun R hR => by
    obtain ⟨A, h1, h2, h3⟩ := hV.pt hX hR
    exact ⟨A, h1, h2, h3⟩⟩

theorem subset_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R :=
  (hI.at_pt (isOpenIn_self hV hX) hJ hR).1

theorem spanIn_eq_self_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : spanIn R (J R) = J R :=
  (hI.at_pt (isOpenIn_self hV hX) hJ hR).2.1

theorem coe_eq_spanIn_one (R : Subalgebra k K) : (R : Set K) = spanIn R {(1 : K)} := by
  ext x
  unfold spanIn
  rw [SetLike.mem_coe, SetLike.mem_coe, ← Submodule.one_eq_span, Submodule.mem_one]
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact y.2

theorem isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt (unitIdeal : IdealSheaf k K) R :=
  ⟨1, coe_eq_spanIn_one R⟩

theorem one_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, ← coe_eq_spanIn_one]; exact hπ hf⟩⟩

theorem isMonomialIdeal_of_one_mem {π J : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (hJ : J R ⊆ R)
    (hJs : spanIn R (J R) = J R) (h1 : (1 : K) ∈ J R) : IsMonomialIdeal π J R := by
  apply Set.Subset.antisymm
  · intro f hf
    have hf' : f ∈ spanIn R {(1 : K)} := by rw [← coe_eq_spanIn_one]; exact hJ hf
    exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_inter h1 (one_mem_monomials hπ))) hf'
  · intro f hf
    rw [← hJs]
    exact Submodule.span_mono Set.inter_subset_left hf

theorem one_mem_of_one_mem_radicalIn {R : Subalgebra k K} {S : Set K} (hS : spanIn R S = S) (h : (1 : K) ∈ radicalIn R S) :
    (1 : K) ∈ S := by
  obtain ⟨_, n, hn⟩ := h
  rw [one_pow, hS] at hn
  exact hn

theorem mem_radicalIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hR : x ∈ R) (h : x ∈ S) : x ∈ radicalIn R S :=
  ⟨hR, 1, by rw [pow_one]; exact Submodule.subset_span h⟩

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T :=
  fun _ ⟨hx, n, hn⟩ => ⟨hx, n, Submodule.span_mono h hn⟩

theorem isCutOutByBoundary_of_transverseCutWithBoundaryIdeals {π : IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E : Fin r → IdealSheaf k K} {c : ℕ}
    (h : TransverseCutWithBoundaryIdeals π ξ R E c) : IsCutOutByBoundary π ξ R r c := by
  obtain ⟨C, b, hr, hs, hcl, -⟩ := h
  exact ⟨C, b, hs, hr.symm, hcl⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end CutOutByBoundary

section MulSumPowIdealCoherence

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

theorem isStable_unitIdeal {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hStrictlyStableIdealProperties : StrictlyStableIdealProperties k) (A : LocalizedFrame k) :
    A.IsStable unitIdeal := by
  refine (hStrictlyStableIdealProperties A).1 unitIdeal (hI.ops A.F.idl A.F.idl).2.2.2.2 ?_ (hStrictlyStableIdealProperties A).2.2.2.1
  intro R hR f hf
  exact mem_radicalIn_of_mem (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf) (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isCoherentIdeal_addIdeal_sumIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {r : ℕ}
    (E : Fin r → IdealSheaf k K) (hE : ∀ i, IsCoherentIdeal X (E i)) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) :
    IsCoherentIdeal X (addIdeal (sumIdeal E) J) := by
  apply hI.loc
  intro R hR
  obtain ⟨affineChart, hA0, hRA0, hsub⟩ := hV.pt hX hR
  obtain ⟨T, -, hTA, hT0, hT⟩ := hJ affineChart hA0 hsub
  choose S _ hSA _ hS using fun i => hE i affineChart hA0 hsub
  refine ⟨affineChart, (⋃ i, S i) ∪ T, hA0, hRA0, ⟨Set.union_subset (Set.iUnion_subset hSA) hTA, fun R' hR' => ?_⟩, ?_⟩
  · have hS' : ∀ i, E i R' = spanIn R' (S i) := fun i => hS i R' hR'
    simp only [addIdeal, sumIdeal, hS', hT R' hR', spanIn, Submodule.span_union, Submodule.span_iUnion,
      Submodule.span_eq]
  · obtain ⟨f, hf, hf0⟩ := hT0
    exact ⟨f, Or.inr hf, hf0⟩

theorem one_mem_mulSumPowIdeal {J E I : IdealSheaf k K} {R : Subalgebra k K} (e b : ℕ) (h : (1 : K) ∈ J R) :
    (1 : K) ∈ mulSumPowIdeal J E I e b R := by
  have hp : (1 : K) ∈ powIdeal J (e + b) R := by
    have := Submodule.pow_mem_pow (Submodule.span R (J R)) (Submodule.subset_span h) (e + b)
    rw [one_pow] at this
    exact this
  have h2 : (1 : K) ∈ addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))) R :=
    Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inr hp)))
  exact Submodule.subset_span ⟨1, h, 1, h2, (mul_one 1).symm⟩

theorem isCosupportedIn_mulSumPowIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J E I π : IdealSheaf k K}
    (e b : ℕ) (hJ : IsCoherentIdeal X J) (hcos : IsCosupportedIn X J π) (hIi : IsCoherentIdeal X I)
    (hXi : IsCoherentIdeal X (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))))) :
    IsCosupportedIn X (mulSumPowIdeal J E I e b) π := by
  have hO := isOpenIn_self hV hX
  have hP : IsCoherentIdeal X (powIdeal J (e + b)) := (hI.ops hJ hJ).2.2.1 (e + b)
  have hPc : IsCosupportedIn X (powIdeal J (e + b)) π := (hI.ops_cos hO hJ hJ hcos).2.2.2.1 (e + b)
  have hM : IsCoherentIdeal X (mulIdeal (powIdeal J e) I) := (hI.ops ((hI.ops hJ hJ).2.2.1 e) hIi).1
  have hMP : IsCosupportedIn X (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b))) π :=
    (hI.ops_cos hO hP hM hPc).2.2.1
  have hX1 : IsCosupportedIn X (addIdeal E (addIdeal (mulIdeal (powIdeal J e) I) (powIdeal J (e + b)))) π :=
    fun R hR f hf => radicalIn_mono (fun x hx => Submodule.subset_span (Or.inr hx)) (hMP R hR hf)
  exact (hI.ops_cos hO hJ hXi hcos).1 hX1

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure

end MulSumPowIdealCoherence
