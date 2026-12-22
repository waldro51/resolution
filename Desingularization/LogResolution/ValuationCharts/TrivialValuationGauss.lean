module

public import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
public import Desingularization.LogResolution.ValuationCharts.GaussVariables
public import Desingularization.LogResolution.ValuationCharts.ProductCharts
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField

@[expose] public section

section TrivialValuationDerivations

open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem chartIsIntegrallyClosed_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ChartIsIntegrallyClosed k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.chartIntegrallyClosed_of_charP p hk

theorem dualDerivationsExistUnique_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : DualDerivationsExistUnique k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField

end TrivialValuationDerivations

section AlgebraicClosureAdjoin

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logValue_eq_add_mul_of_valuation_eq {f h a : Ω} (h0 : h ≠ 0) (ha : a ≠ 0) {n : ℤ} (hv : w f = w h * w a ^ n) :
    logValue w f = logValue w h + n * logValue w a := by
  have : logValue w f = logValue w (h * a ^ n) := by unfold logValue; rw [hv, map_mul, map_zpow₀]
  rw [this, logValue_mul h0 (zpow_ne_zero _ ha), logValue_zpow]

end Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues

end AlgebraicClosureAdjoin

section GaussExtensionRank

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem multiplicativelyIndependentValues_cons {K : IntermediateField k Ω} {a : Ω} (ha : a ≠ 0) {r : ℕ} {x0 : Fin r → Ω}
    (hx0K : ∀ i, x0 i ∈ K) (hx0 : Desingularization.MultiplicativelyIndependentValues w x0) (h1 : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) :
    Desingularization.MultiplicativelyIndependentValues w (Fin.cons a x0 : Fin (r + 1) → Ω) := by
  refine ⟨fun i => Fin.cases ha (fun j => hx0.1 j) i, fun c hc => ?_⟩
  rw [Fin.prod_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  set h : Ω := ∏ i, x0 i ^ c i.succ with hh
  have hhK : h ∈ K := prod_mem fun i _ => zpow_mem (hx0K i) _
  have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0.1 i)
  have hwh : ∏ i, w (x0 i) ^ c i.succ = w h := by simp [hh, map_prod, map_zpow₀]
  rw [hwh] at hc
  have hc0 : c 0 = 0 := by
    rcases lt_trichotomy (c 0) 0 with hn | hn | hn
    · exfalso
      refine h1 (-c 0).toNat (by omega) h hhK ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      have hwh0 : w h ≠ 0 := (Valuation.ne_zero_iff w).2 hh0
      rw [(mul_eq_one_iff_eq_inv₀ hwh0).1 hc, inv_inv]
    · exact hn
    · exfalso
      refine h1 (c 0).toNat (by omega) h⁻¹ (inv_mem hhK) ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg hn.le, map_inv₀]
      have hwh0 : w h ≠ 0 := (Valuation.ne_zero_iff w).2 hh0
      exact (mul_eq_one_iff_eq_inv₀ hwh0).1 hc
  rw [hc0, zpow_zero, one_mul, ← hwh] at hc
  have := hx0.2 (fun i => c i.succ) hc
  funext i
  refine Fin.cases hc0 (fun j => ?_) i
  exact congrFun this j

end Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues

end GaussExtensionRank

open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem fieldChartProperties_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : LocalUniformizationCharts.LogJacUniqueMultiplicative k Ω w ∧ LocalUniformizationCharts.ExistsMonomialLogJac k Ω w ∧ LocalUniformizationCharts.ExpNegEpsBounds k Ω w ∧ LocalUniformizationCharts.UniformlyCloseOfGroundClose k Ω w ∧
    LocalUniformizationCharts.ExistsUniquePointOfCoords k Ω w ∧ LocalUniformizationCharts.NearPointLipschitz k Ω w ∧ LocalUniformizationCharts.NearRestrictOfLE k Ω w ∧ LocalUniformizationCharts.ExistsExtendNearOfLE k Ω w ∧ LocalUniformizationCharts.ExistsFieldLiftNear k Ω w := by
  obtain ⟨p, hp, hc, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.logJacobian_and_point_properties_of_perfectField (w := w) p (LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP p hk) (LocalUniformizationCharts.monomialProperties_of_charP p hk) (LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk)
    (LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)) (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
