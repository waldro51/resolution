import Desingularization.LogResolution.StableChartRefinement.UnitBallPowerSeries

section ScaledFlowCoeff

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace RingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

def chartRingToField (f : C.R) : L := ⟨f, mem_of_mem_centerRing C f.2⟩

theorem chartRingToField_add (f g : C.R) : chartRingToField C (f + g) = chartRingToField C f + chartRingToField C g := rfl
theorem chartRingToField_mul (f g : C.R) : chartRingToField C (f * g) = chartRingToField C f * chartRingToField C g := rfl
theorem chartRingToField_zero : chartRingToField C 0 = 0 := rfl
theorem chartRingToField_algebraMap (r : k) : chartRingToField C (algebraMap k C.R r) = algebraMap k L r := rfl

noncomputable def scaledFlowCoeff (hα : ScaledCoeffsIntegral A C (z : Ω)) (e : ℕ) (f : C.R) : C.R :=
  ⟨(z : Ω) ^ e * A.coeff e (chartRingToField C f), hα.1 (chartRingToField C f) f.2 e⟩

variable (hα : ScaledCoeffsIntegral A C (z : Ω))

theorem coe_scaledFlowCoeff (e : ℕ) (f : C.R) : (scaledFlowCoeff A C z hα e f : Ω) = (z : Ω) ^ e * A.coeff e (chartRingToField C f) := rfl

theorem scaledFlowCoeff_zero_apply (f : C.R) : scaledFlowCoeff A C z hα 0 f = f := by
  apply Subtype.ext; rw [coe_scaledFlowCoeff, coeff_zero_apply, pow_zero, one_mul]; rfl

theorem scaledFlowCoeff_add (e : ℕ) (f g : C.R) : scaledFlowCoeff A C z hα e (f + g) = scaledFlowCoeff A C z hα e f + scaledFlowCoeff A C z hα e g := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_scaledFlowCoeff, coe_scaledFlowCoeff, coe_scaledFlowCoeff, chartRingToField_add, coeff_add, mul_add]

theorem scaledFlowCoeff_algebraMap (e : ℕ) (r : k) :
    scaledFlowCoeff A C z hα e (algebraMap k C.R r) = if e = 0 then algebraMap k C.R r else 0 := by
  apply Subtype.ext
  rw [coe_scaledFlowCoeff, chartRingToField_algebraMap, coeff_algebraMap]
  split_ifs with h
  · subst h; simp
  · simp

theorem scaledFlowCoeff_mul (e : ℕ) (f g : C.R) : scaledFlowCoeff A C z hα e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, scaledFlowCoeff A C z hα p.1 f * scaledFlowCoeff A C z hα p.2 g := by
  apply Subtype.ext
  rw [coe_scaledFlowCoeff, chartRingToField_mul, coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coe_scaledFlowCoeff, coe_scaledFlowCoeff, ← hp, pow_add]; ring

theorem scaledFlowCoeff_apply_zero (e : ℕ) : scaledFlowCoeff A C z hα e 0 = 0 := by
  have h := scaledFlowCoeff_add A C z hα e 0 0
  rw [add_zero] at h
  simpa using h

end RingFormIffBallForm
end Desingularization.LogResolution.PushedBall

end ScaledFlowCoeff

section MovedPoint

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace RingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsIntegral A C (z : Ω)) {π : C.R →ₐ[k] Ω} {c : Ω}

noncomputable def movedPoint (f : C.R) : Ω := ∑' e, π (scaledFlowCoeff A C z hα e f) * c ^ e

theorem summable_scaledFlowCoeff_mul_pow_of_isInUnitBall (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : Summable (fun e => π (scaledFlowCoeff A C z hα e f) * c ^ e) :=
  summable_mul_pow_of_norm_le_one _ (fun _ => norm_le_one_of_isInUnitBall C hπ _) hc

theorem movedPoint_eq_of_scaledFlowCoeff_eq_zero (f : C.R) (h : ∀ e, e ≠ 0 → scaledFlowCoeff A C z hα e f = 0) :
    movedPoint A C z hα (π := π) (c := c) f = π f := by
  unfold movedPoint
  rw [tsum_eq_single 0 (fun e he => by rw [h e he, map_zero, zero_mul]), scaledFlowCoeff_zero_apply, pow_zero, mul_one]

noncomputable def movedPointAlgHom (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) : C.R →ₐ[k] Ω where
  toFun := movedPoint A C z hα (π := π) (c := c)
  map_one' := by
    have h1 := movedPoint_eq_of_scaledFlowCoeff_eq_zero A C z hα (π := π) (c := c) 1 (fun e he => by
      have := scaledFlowCoeff_algebraMap A C z hα e 1
      rw [map_one, if_neg he] at this; exact this)
    rw [h1, map_one]
  map_mul' := fun f g => by
    simp only [movedPoint]
    rw [tsum_mul_pow_mul_tsum_mul_pow _ _ (fun e => norm_le_one_of_isInUnitBall C hπ _) (fun e => norm_le_one_of_isInUnitBall C hπ _) hc]
    congr 1; ext e; rw [scaledFlowCoeff_mul, map_sum]; simp only [map_mul]
  map_zero' := by
    have h1 := movedPoint_eq_of_scaledFlowCoeff_eq_zero A C z hα (π := π) (c := c) 0 (fun e _ => scaledFlowCoeff_apply_zero A C z hα e)
    rw [h1, map_zero]
  map_add' := fun f g => by
    simp only [movedPoint]
    rw [← (summable_scaledFlowCoeff_mul_pow_of_isInUnitBall A C z hα hπ hc f).tsum_add (summable_scaledFlowCoeff_mul_pow_of_isInUnitBall A C z hα hπ hc g)]
    congr 1; ext e; rw [scaledFlowCoeff_add, map_add, add_mul]
  commutes' := fun r => by
    have h1 := movedPoint_eq_of_scaledFlowCoeff_eq_zero A C z hα (π := π) (c := c) (algebraMap k C.R r) (fun e he => by
      have := scaledFlowCoeff_algebraMap A C z hα e r
      rw [if_neg he] at this; exact this)
    show movedPoint A C z hα (π := π) (c := c) (algebraMap k C.R r) = _
    rw [h1, AlgHom.commutes]

theorem movedPointAlgHom_apply (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : movedPointAlgHom A C z hα hπ hc f = movedPoint A C z hα (π := π) (c := c) f := rfl

end RingFormIffBallForm
end Desingularization.LogResolution.PushedBall

end MovedPoint
