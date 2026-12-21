module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra

@[expose] public section

section ApproximableLimitField

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace Approximation
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def IsApproximable (w : Valuation Ω ℝ≥0) (L : Set Ω) (y : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ L, w (y - x) < ε

variable {L : IntermediateField k Ω}

theorem isApproximable_of_mem {y : Ω} (hy : y ∈ L) : IsApproximable w L y := fun ε hε => ⟨y, hy, by simpa using hε⟩

theorem isApproximable_add {y y' : Ω} (hy : IsApproximable w L y) (hy' : IsApproximable w L y') : IsApproximable w L (y + y') := by
  intro ε hε
  obtain ⟨x, hx, h⟩ := hy ε hε
  obtain ⟨x', hx', h'⟩ := hy' ε hε
  refine ⟨x + x', add_mem hx hx', ?_⟩
  rw [show y + y' - (x + x') = (y - x) + (y' - x') by ring]
  exact Valuation.map_add_lt _ h h'

theorem isApproximable_mul {y y' : Ω} (hy : IsApproximable w L y) (hy' : IsApproximable w L y') : IsApproximable w L (y * y') := by
  intro ε hε
  set A : ℝ≥0 := max (w y) (w y') + 1 with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_left bot_le
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  set δ : ℝ≥0 := min 1 (ε / A) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hA0)
  obtain ⟨x, hx, h⟩ := hy δ hδ0
  obtain ⟨x', hx', h'⟩ := hy' δ hδ0
  refine ⟨x * x', mul_mem hx hx', ?_⟩
  have hyA : w y < A := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hyA' : w y' < A := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hδε : A * δ ≤ ε := by
    calc A * δ ≤ A * (ε / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le
      _ = ε := mul_div_cancel₀ _ hA0.ne'
  have e1 : w (y * (y' - x')) < ε := by
    rw [map_mul]
    calc w y * w (y' - x') ≤ A * w (y' - x') := mul_le_mul_of_nonneg_right hyA.le bot_le
      _ < A * δ := mul_lt_mul_of_pos_left h' hA0
      _ ≤ ε := hδε
  have e2 : w ((y - x) * y') < ε := by
    rw [map_mul]
    calc w (y - x) * w y' ≤ w (y - x) * A := mul_le_mul_of_nonneg_left hyA'.le bot_le
      _ = A * w (y - x) := mul_comm _ _
      _ < A * δ := mul_lt_mul_of_pos_left h hA0
      _ ≤ ε := hδε
  have e3 : w (-((y - x) * (y' - x'))) < ε := by
    rw [Valuation.map_neg, map_mul]
    calc w (y - x) * w (y' - x') < δ * δ := mul_lt_mul'' h h' bot_le bot_le
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (min_le_left _ _) bot_le
      _ = δ := one_mul _
      _ ≤ A * δ := le_mul_of_one_le_left bot_le hA1
      _ ≤ ε := hδε
  rw [show y * y' - x * x' = y * (y' - x') + (y - x) * y' + -((y - x) * (y' - x')) by ring]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ e1 e2) e3

theorem isApproximable_inv {y : Ω} (hy : IsApproximable w L y) : IsApproximable w L y⁻¹ := by
  intro ε hε
  by_cases hy0 : y = 0
  · exact ⟨0, L.zero_mem, by simpa [hy0] using hε⟩
  have hw0 : 0 < w y := by
    rw [pos_iff_ne_zero]; exact (map_ne_zero w).2 hy0
  set δ : ℝ≥0 := min (w y) (ε * (w y * w y)) with hδ
  have hδ0 : 0 < δ := lt_min hw0 (mul_pos hε (mul_pos hw0 hw0))
  obtain ⟨x, hx, h⟩ := hy δ hδ0
  have hxy : w x = w y := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [← Valuation.map_neg, neg_sub]; exact lt_of_lt_of_le h (min_le_left _ _)
  have hx0 : x ≠ 0 := by
    intro hx0; rw [hx0, map_zero] at hxy; exact hw0.ne' hxy.symm
  refine ⟨x⁻¹, inv_mem hx, ?_⟩
  rw [show y⁻¹ - x⁻¹ = (x - y) / (x * y) by field_simp, map_div₀, map_mul, hxy,
    ← Valuation.map_neg, neg_sub]
  rw [div_lt_iff₀ (mul_pos hw0 hw0)]
  exact lt_of_lt_of_le h (min_le_right _ _)

def limitField (w : Valuation Ω ℝ≥0) (L : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {y | IsApproximable w L y}
  mul_mem' := fun ha hb => isApproximable_mul ha hb
  one_mem' := isApproximable_of_mem L.one_mem
  add_mem' := fun ha hb => isApproximable_add ha hb
  zero_mem' := isApproximable_of_mem L.zero_mem
  algebraMap_mem' c := isApproximable_of_mem (L.algebraMap_mem c)
  inv_mem' _ ha := isApproximable_inv ha

theorem valuation_algebraMap_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (c : k) : w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact bot_le
  · rw [hw c hc]

end Approximation
end Desingularization.LogResolution.PushedBall

end ApproximableLimitField

section RationalSpecialization

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace Approximation
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def CoeffsIn (S : Set Ω) (p : Polynomial Ω) : Prop := ∀ i, p.coeff i ∈ S

section
variable {A : Subalgebra k Ω}

theorem coeffsIn_C {y : Ω} (hy : y ∈ A) : CoeffsIn A (C y) := fun i => by
  rw [coeff_C]; split_ifs
  · exact hy
  · exact A.zero_mem

theorem coeffsIn_one : CoeffsIn A (1 : Polynomial Ω) := by
  rw [← C_1]; exact coeffsIn_C A.one_mem

theorem coeffsIn_X : CoeffsIn A (X : Polynomial Ω) := fun i => by
  rw [coeff_X]; split_ifs
  · exact A.one_mem
  · exact A.zero_mem

theorem coeffsIn_add {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) : CoeffsIn A (p + q) := fun i => by
  rw [coeff_add]; exact add_mem (hp i) (hq i)

theorem coeffsIn_neg {p : Polynomial Ω} (hp : CoeffsIn A p) : CoeffsIn A (-p) := fun i => by
  rw [coeff_neg]; exact neg_mem (hp i)

theorem coeffsIn_sub {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) : CoeffsIn A (p - q) := by
  rw [sub_eq_add_neg]; exact coeffsIn_add hp (coeffsIn_neg hq)

theorem coeffsIn_mul {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) : CoeffsIn A (p * q) := fun i => by
  rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

end

section
variable {F : IntermediateField k Ω} {t : Ω} (hG : IsGaussVariable w F t) (ht1 : w t = 1)
include hG

include ht1

end

def IsRationalSpecialization (F : Set Ω) (t c f s : Ω) : Prop := ∃ n d : Polynomial Ω, CoeffsIn F n ∧ CoeffsIn F d ∧ d.eval t ≠ 0 ∧
  d.eval c ≠ 0 ∧ f = n.eval t / d.eval t ∧ s = n.eval c / d.eval c

section
variable {F : IntermediateField k Ω} {t c : Ω}

open Classical in
noncomputable def specialize (F : Set Ω) (t c f : Ω) : Ω := if h : ∃ s, IsRationalSpecialization F t c f s then h.choose else 0

end
end Approximation
end Desingularization.LogResolution.PushedBall

end RationalSpecialization
