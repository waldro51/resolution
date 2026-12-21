module

public import Desingularization.LogResolution.StableChartRefinement.StabilizingChartTheorem

@[expose] public section

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace RingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem normValuation_lt_iff (a b : Ω) : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem normValuation_lt_one_iff (a : Ω) : normValuation Ω a < 1 ↔ ‖a‖ < 1 := by
  rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : y ∈ L := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hy'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem norm_le_one_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : ‖y‖ ≤ 1 := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hy'
  have h1 : ‖g‖₊ ≤ 1 := hB.2.1 g hg
  have h2 : ‖h‖₊ = 1 := hh
  have h2' : ‖h‖ = 1 := by rw [← coe_nnnorm, h2, NNReal.coe_one]
  rw [norm_div, h2', div_one]
  exact_mod_cast h1

theorem norm_sub_lt_one_of_isInUnitBall {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (hπ : IsInUnitBall (normValuation Ω) S x π) (f : S) : ‖π f - f‖ < 1 := by
  obtain ⟨θ, h1, h2⟩ := hπ.1
  exact lt_of_le_of_lt (h2 f) h1

theorem norm_le_one_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[k] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (f : C.R) : ‖π f‖ ≤ 1 := by
  have h1 : ‖π f - f‖ < 1 := norm_sub_lt_one_of_isInUnitBall hπ f
  have h2 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C f.2
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le h2)

theorem norm_sub_lt_and_norm_eq_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[k] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (i : Fin C.r) (f : C.R) (hf : (f : Ω) = C.x i) :
    ‖π f - f‖ < ‖(f : Ω)‖ ∧ ‖π f‖ = ‖(f : Ω)‖ := by
  have h1 : ‖π f - f‖ < ‖(f : Ω)‖ := by
    have := (normValuation_lt_iff _ _).1 (hπ.2 i f hf); rw [← hf] at this; exact this
  refine ⟨h1, ?_⟩
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1) |>.trans (max_eq_right h1.le)

section
variable {L : IntermediateField k Ω} (A : FormalFlow L)

theorem coeff_add (e : ℕ) (f g : L) : A.coeff e (f + g) = A.coeff e f + A.coeff e g := by
  simp [FormalFlow.coeff, axisCoeff, map_add]

theorem coeff_mul (e : ℕ) (f g : L) :
    A.coeff e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, A.coeff p.1 f * A.coeff p.2 g := by
  simp only [FormalFlow.coeff, axisCoeff, map_mul, PowerSeries.coeff_mul]
  push_cast
  rfl

theorem coeff_algebraMap (e : ℕ) (r : k) :
    A.coeff e (algebraMap k L r) = if e = 0 then algebraMap k Ω r else 0 := by
  simp only [FormalFlow.coeff, axisCoeff]
  rw [AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with h <;> simp

theorem coeff_of_expansion_eq_C (e : ℕ) (f : L) (hf : A.τ f = PowerSeries.C f) :
    A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  simp only [FormalFlow.coeff, axisCoeff, hf, PowerSeries.coeff_C]
  split_ifs <;> simp

end

section
variable {c : Ω}

variable [CompleteSpace Ω]

end

end RingFormIffBallForm
end Desingularization.LogResolution.PushedBall
