module

public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
public import Desingularization.HenselianFunctions.HenselianFunctionAxioms
public import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
public import Desingularization.LogResolution.ValuationCharts.NewtonIteration
public import Desingularization.LogResolution.ValuationCharts.GaussTuples

@[expose] public section

open Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts
namespace NormValuationIdeal
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coe_normValuation (x : Ω) : ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem normValuation_eq_one_iff {x : Ω} : normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [← NNReal.coe_inj, coe_normValuation, NNReal.coe_one]

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (h : ‖y - x‖ < 1) : ‖y‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hx)

theorem norm_lt_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ < 1) (h : ‖y - x‖ < 1) : ‖y‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt h hx)

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  refine le_antisymm (norm_le_one_of_norm_sub_lt_one hx.le h) ?_
  by_contra hy
  push Not at hy
  have := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel, norm_sub_rev] at this
  have := lt_of_le_of_lt this (max_lt h hy)
  rw [hx] at this
  exact lt_irrefl _ this

abbrev normLtOneIdeal (R : Subalgebra k Ω) : Ideal R := Ideal.span {f : R | ‖(f : Ω)‖ < 1}

theorem norm_lt_one_of_mem_normLtOneIdeal {R : Subalgebra k Ω} (π : R →+* Ω) (h1 : ∀ f, ‖π f‖ ≤ 1)
    (h2 : ∀ f : R, ‖(f : Ω)‖ < 1 → ‖π f‖ < 1) {a : R} (ha : a ∈ normLtOneIdeal R) : ‖π a‖ < 1 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact h2 x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 r)) hx

theorem isAdmissible_of_norm_le_one {R : Subalgebra k Ω} (π : R →+* Ω) (h1 : ∀ f, ‖π f‖ ≤ 1)
    (h2 : ∀ f : R, ‖(f : Ω)‖ < 1 → ‖π f‖ < 1) : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal R) π :=
  ⟨h1, fun _ ha => norm_lt_one_of_mem_normLtOneIdeal π h1 h2 ha⟩

section
variable {A B : Type*} [CommRing A] [CommRing B]

theorem eval₂_toMvPolynomial (π : A →+* B) (y : Unit → B) (P : A[X]) :
    MvPolynomial.eval₂ π y (P.toMvPolynomial ()) = P.eval₂ π (y ()) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, MvPolynomial.eval₂_add, hp, hq]
  | monomial n a => simp [Polynomial.toMvPolynomial, Polynomial.aeval_monomial]

end

end NormValuationIdeal
end Desingularization.LogResolution.PushedBall
