module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isAffineChart_mem_spec {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, GlobalPresentations.IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA, fun R' hR' => Set.mem_biUnion hA hR'⟩

theorem exists_finite_spanIn_eq {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = spanIn R S := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isAffineChart_mem_spec hW hR
  obtain ⟨S, hSf, hSA, hS0, hJS⟩ := hJ A hA hAW
  exact ⟨S, hSf, hSA.trans (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hRA), hS0, hJS R hRA⟩

theorem spanIn_idealSheaf_eq {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : spanIn R (J R) = J R := by
  obtain ⟨S, -, -, -, hS⟩ := exists_finite_spanIn_eq hW hJ hR
  rw [hS]
  exact congrArg (fun N : Submodule R K => (N : Set K)) (Submodule.span_eq _)

theorem one_mem_spanIn_of_one_mem_radicalIn {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ radicalIn R I) : (1 : K) ∈ spanIn R I := by
  obtain ⟨-, n, hn⟩ := h
  rwa [one_pow] at hn

theorem component_eq_top_of_rank_zero (G : TorusGrading k K 0) (l : Fin 0 → ℤ) : G.pc l = ⊤ := by
  have hl : l = 0 := Subsingleton.elim _ _
  subst hl
  rw [eq_top_iff]
  intro x _
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup _ 0)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using this

theorem isHomogeneousIdeal_of_rank_zero (G : TorusGrading k K 0) {W : BirationalSpace k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) : G.IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  exact ⟨S, hSA, fun f _ => ⟨0, by rw [component_eq_top_of_rank_zero]; trivial⟩, hS⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
