module

public import Desingularization.HenselianFunctions.OverconvergentEvaluation
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties

@[expose] public section

section SimpleRootPresentation

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.IsPresentedFunction

universe u

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem isAdmissible_evalPoint {e : ℕ} {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F} (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) :=
  Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs

noncomputable def integerInv (r : v.integer) (hr : v (r : K) = 1) : v.integer :=
  ⟨(r : K)⁻¹, by
    change v (r : K)⁻¹ ≤ 1
    rw [map_inv₀, hr, inv_one]⟩

theorem integerInv_mul (r : v.integer) (hr : v (r : K) = 1) : integerInv r hr * r = 1 := by
  have h0 : (r : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    exact zero_ne_one hr
  apply Subtype.ext
  change (r : K)⁻¹ * r = 1
  exact inv_mul_cancel₀ h0

theorem evalPoint_C {e : ℕ} (Q : v.integer →+* F) (s : Fin e → F) (r : v.integer) : Desingularization.HenselianFunctions.evalPoint Q s (C r) = Q r := by
  simp [Desingularization.HenselianFunctions.evalPoint]

end
end Desingularization.LogResolution.AdditiveWords.GaussExtension

end SimpleRootPresentation

open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isSmall_adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (hK : IsSmallFiniteTypeOverGround κg K) :
    IsSmall (adjoinTuple K a) := hK.2.adjoinTuple a

theorem eq_on_henselizationOver_of_eq_on (L : IntermediateField k Ω) (j j' : Ω →ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hj' : ∀ z, ‖j' z‖ = ‖z‖) (h : ∀ f ∈ L, j f = j' f) :
    ∀ x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L, j x = j' x := by
  intro x hx
  have hc : IsClosed {y : Ω | j y = j' y} :=
    isClosed_eq (AddMonoidHomClass.isometry_of_norm j hj).continuous
      (AddMonoidHomClass.isometry_of_norm j' hj').continuous
  exact hc.closure_subset_iff.2 (fun f hf => h f hf) (RelativeHenselization.mem_closure_of_mem_henselizationOver hx)

noncomputable def integerToAmbient (L : IntermediateField k Ω) : (Desingularization.restrict (normValuation Ω) L).integer →+* Ω :=
  (L.val : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype

end Desingularization.LogResolution.AdditiveWords.GaussExtension
