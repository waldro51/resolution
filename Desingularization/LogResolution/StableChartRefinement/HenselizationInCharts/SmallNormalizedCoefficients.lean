module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.MonomialNormalizedCoefficients
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Polynomial.GaussNorm

@[expose] public section

section GaussNormProduct

open Polynomial
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace RingAlphaBetaBallCriterion
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem normAbsoluteValue_apply (x : Ω) : NormedField.toAbsoluteValue Ω x = ‖x‖ := rfl

theorem isNonarchimedean_normAbsoluteValue : IsNonarchimedean (NormedField.toAbsoluteValue Ω) :=
  IsUltrametricDist.isNonarchimedean_norm

theorem gaussNorm_X_sub_C (ρ : Ω) :
    (X - C ρ).gaussNorm (NormedField.toAbsoluteValue Ω) 1 = max 1 ‖ρ‖ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (X - C ρ).exists_eq_gaussNorm (NormedField.toAbsoluteValue Ω) 1
    rw [hi, one_pow, mul_one, normAbsoluteValue_apply]
    rcases i with _ | _ | i
    · simp
    · simp
    · rw [coeff_sub, coeff_X, coeff_C]; simp
  · apply max_le
    · have := (X - C ρ).le_gaussNorm (NormedField.toAbsoluteValue Ω) zero_le_one 1
      simpa [coeff_X, coeff_C, normAbsoluteValue_apply] using this
    · have := (X - C ρ).le_gaussNorm (NormedField.toAbsoluteValue Ω) zero_le_one 0
      simpa [coeff_X, coeff_C, normAbsoluteValue_apply] using this

theorem gaussNorm_prod_X_sub_C (m : Multiset Ω) :
    (m.map (fun ρ => X - C ρ)).prod.gaussNorm (NormedField.toAbsoluteValue Ω) 1
      = (m.map (fun ρ => max 1 ‖ρ‖)).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1,
      Polynomial.gaussNorm_C, normAbsoluteValue_apply, norm_one]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.gaussNorm_mul isNonarchimedean_normAbsoluteValue zero_lt_one, ih,
      gaussNorm_X_sub_C, Multiset.map_cons, Multiset.prod_cons]

theorem norm_eval_prod_X_sub_C (m : Multiset Ω) (c : Ω) :
    ‖((m.map (fun ρ => X - C ρ)).prod).eval c‖ = (m.map (fun ρ => ‖c - ρ‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [Multiset.prod_cons, eval_mul, norm_mul, ih]

theorem norm_eval_eq_one_of_roots [IsAlgClosed Ω] (G : Polynomial Ω) (hG : ∀ i, ‖G.coeff i‖ ≤ 1) (j : ℕ)
    (hj : ‖G.coeff j‖ = 1) (c : Ω) (hc : ‖c‖ = 1)
    (hroot : ∀ ρ ∈ G.roots, ‖ρ‖ ≤ 1 → ‖c - ρ‖ = 1) : ‖G.eval c‖ = 1 := by
  have hgN : G.gaussNorm (NormedField.toAbsoluteValue Ω) 1 = 1 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := G.exists_eq_gaussNorm (NormedField.toAbsoluteValue Ω) 1
      rw [hi, one_pow, mul_one, normAbsoluteValue_apply]; exact hG i
    · have := G.le_gaussNorm (NormedField.toAbsoluteValue Ω) zero_le_one j
      rwa [normAbsoluteValue_apply, hj, one_pow, mul_one] at this
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := G))
  have heq : (G.roots.map (fun ρ => ‖c - ρ‖)).prod
      = (G.roots.map (fun ρ => max 1 ‖ρ‖)).prod := by
    congr 1
    refine Multiset.map_congr rfl (fun ρ hρ => ?_)
    by_cases h : ‖ρ‖ ≤ 1
    · rw [hroot ρ hρ h, max_eq_left h]
    · rw [not_le] at h
      rw [max_eq_right h.le, ← norm_neg, neg_sub, sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg, hc]; exact ne_of_gt h), norm_neg, hc, max_eq_left h.le]
  rw [← hsplit, eval_mul, eval_C, norm_mul, norm_eval_prod_X_sub_C, heq]
  rw [← hsplit, Polynomial.gaussNorm_mul isNonarchimedean_normAbsoluteValue zero_lt_one, gaussNorm_prod_X_sub_C, Polynomial.gaussNorm_C,
    normAbsoluteValue_apply] at hgN
  exact hgN

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end GaussNormProduct

section NormalizedWitness

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

structure NormalizedBetaWitness where
  hSg : (A.Sg : Set Ω) ⊆ C.R
  hα : ScaledCoeffsMemCenterRing A C (z : Ω)
  g : L
  gR : C.R
  hg : (gR : Ω) = g
  μ : C.R
  hμ : C.IsMonomial (μ : Ω)
  hu : ∀ e, (z : Ω) ^ e * A.coeff e g / μ ∈ C.R
  b : L
  hbSg : (b : Ω) ∈ A.Sg
  hbM : C.IsMonomial (b : Ω)
  hnSg : ((g * b : L) : Ω) ∈ A.Sg

noncomputable section
namespace NormalizedBetaWitness
variable {A C z} (D : NormalizedBetaWitness A C z)

theorem denominator_ne_zero : (D.b : Ω) ≠ 0 := D.hbM.ne_zero
theorem normalizer_ne_zero : (D.μ : Ω) ≠ 0 := D.hμ.ne_zero

def witnessCoeffDivNormalizer (e : ℕ) : C.R := ⟨_, D.hu e⟩
def normalizedDenominatorCoeff (e : ℕ) : C.R := ⟨normalizedCoeff A (z : Ω) D.b e, (hasNormalizedCoeffsInChart_of_isMonomial A C (z : Ω) D.hα D.b D.hbM).2 e⟩
def denominatorInChart : C.R := ⟨D.b, D.hSg D.hbSg⟩
def numeratorInChart : C.R := ⟨((D.g * D.b : L) : Ω), D.hSg D.hnSg⟩
def numeratorCoeff (e : ℕ) : C.R := ⟨A.coeff e (D.g * D.b), D.hSg (A.Sg_co _ e D.hnSg)⟩
def denominatorCoeff (e : ℕ) : C.R := ⟨A.coeff e D.b, D.hSg (A.Sg_co _ e D.hbSg)⟩

noncomputable def normalizedNumeratorCoeff (e : ℕ) : Ω := (z : Ω) ^ e * A.coeff e (D.g * D.b) / (D.b * D.μ)

theorem normalizedNumeratorCoeff_eq_convolution (e : ℕ) : D.normalizedNumeratorCoeff e = convolution (fun e => (D.witnessCoeffDivNormalizer e : Ω)) (fun e => (D.normalizedDenominatorCoeff e : Ω)) e := by
  unfold normalizedNumeratorCoeff convolution witnessCoeffDivNormalizer normalizedDenominatorCoeff normalizedCoeff
  simp only
  rw [coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  rw [← hp, pow_add]
  field_simp

def normalizedNumeratorCoeffInChart (e : ℕ) : C.R := ⟨D.normalizedNumeratorCoeff e, by
  rw [normalizedNumeratorCoeff_eq_convolution]; exact convolution_mem C.R (fun e => (D.witnessCoeffDivNormalizer e).2) (fun e => (D.normalizedDenominatorCoeff e).2) e⟩

def witnessPolyCoeff (e : ℕ) : C.R := D.normalizedNumeratorCoeffInChart e - D.witnessCoeffDivNormalizer 0 * D.normalizedDenominatorCoeff e

theorem numeratorCoeff_mul_pow (e : ℕ) : D.numeratorCoeff e * z ^ e = D.denominatorInChart * D.μ * D.normalizedNumeratorCoeffInChart e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, numeratorCoeff, denominatorInChart, normalizedNumeratorCoeffInChart, normalizedNumeratorCoeff]
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  field_simp

theorem denominatorCoeff_mul_pow (e : ℕ) : D.denominatorCoeff e * z ^ e = D.denominatorInChart * D.normalizedDenominatorCoeff e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, denominatorCoeff, denominatorInChart, normalizedDenominatorCoeff, normalizedCoeff]
  have hb := D.denominator_ne_zero
  field_simp

theorem witnessInChart_eq : D.gR = D.μ * D.witnessCoeffDivNormalizer 0 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, witnessCoeffDivNormalizer, pow_zero, one_mul, coeff_zero_eq_self, D.hg]
  have hμ := D.normalizer_ne_zero
  field_simp

theorem numeratorInChart_eq : D.numeratorInChart = D.gR * D.denominatorInChart := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, numeratorInChart, denominatorInChart, D.hg, IntermediateField.coe_mul]

theorem normalizedDenominatorCoeff_zero : D.normalizedDenominatorCoeff 0 = 1 := by
  apply Subtype.ext
  simp only [normalizedDenominatorCoeff]
  rw [normalizedCoeff_apply_zero A _ _ D.denominator_ne_zero]
  rfl

end NormalizedBetaWitness
end
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end NormalizedWitness

section NormalizedWitnessBounds

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem summable_mul_pow_of_norm_le_geometric [CompleteSpace Ω] (s : ℕ → Ω) (K r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1)
    (hs : ∀ e, ‖s e‖ ≤ K * r ^ e) (c : Ω) (hc : ‖c‖ ≤ 1) : Summable (fun e => s e * c ^ e) := by
  refine Summable.of_norm_bounded (g := fun e => K * r ^ e)
    ((summable_geometric_of_lt_one hr0 hr).mul_left K) (fun e => ?_)
  rw [norm_mul, norm_pow]
  calc ‖s e‖ * ‖c‖ ^ e ≤ ‖s e‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hc
    _ ≤ K * r ^ e := by rw [mul_one]; exact hs e

variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z) {π : C.R →ₐ[k] Ω} (hπ : IsInUnitBall C.R C.x π)
include hπ

theorem norm_apply_denominatorInChart : ‖π D.denominatorInChart‖ = ‖(D.b : Ω)‖ := norm_apply_eq_of_isMonomial C hπ D.denominatorInChart D.hbM

theorem norm_apply_normalizer : ‖π D.μ‖ = ‖(D.μ : Ω)‖ := norm_apply_eq_of_isMonomial C hπ D.μ D.hμ

theorem norm_apply_normalizedNumeratorCoeffInChart_le (hz : ‖π z‖ = ‖(z : Ω)‖) (e : ℕ) :
    ‖π (D.normalizedNumeratorCoeffInChart e)‖ ≤ (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ * ‖(z : Ω)‖ ^ e := by
  have h := congrArg (fun x => ‖π x‖) (D.numeratorCoeff_mul_pow e)
  simp only [map_mul, map_pow, norm_mul, norm_pow, hz, D.norm_apply_denominatorInChart hπ, D.norm_apply_normalizer hπ] at h
  have hpos : 0 < ‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖ :=
    mul_pos (norm_pos_iff.2 D.denominator_ne_zero) (norm_pos_iff.2 D.normalizer_ne_zero)
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm, ← h]
  calc ‖π (D.numeratorCoeff e)‖ * ‖(z : Ω)‖ ^ e ≤ 1 * ‖(z : Ω)‖ ^ e := by gcongr; exact norm_apply_le_one_of_isInUnitBall C hπ _
    _ = ‖(z : Ω)‖ ^ e := one_mul _

theorem norm_apply_normalizedDenominatorCoeff_le (hz : ‖π z‖ = ‖(z : Ω)‖) (e : ℕ) :
    ‖π (D.normalizedDenominatorCoeff e)‖ ≤ (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ * ‖(z : Ω)‖ ^ e := by
  have h := congrArg (fun x => ‖π x‖) (D.denominatorCoeff_mul_pow e)
  simp only [map_mul, map_pow, norm_mul, norm_pow, hz, D.norm_apply_denominatorInChart hπ] at h
  have hb : 0 < ‖(D.b : Ω)‖ := norm_pos_iff.2 D.denominator_ne_zero
  have hμ : 0 < ‖(D.μ : Ω)‖ := norm_pos_iff.2 D.normalizer_ne_zero
  have hμ1 : ‖(D.μ : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C D.μ.2
  have h1 : ‖(D.b : Ω)‖ * ‖π (D.normalizedDenominatorCoeff e)‖ ≤ ‖(z : Ω)‖ ^ e := by
    rw [← h]
    calc ‖π (D.denominatorCoeff e)‖ * ‖(z : Ω)‖ ^ e ≤ 1 * ‖(z : Ω)‖ ^ e := by gcongr; exact norm_apply_le_one_of_isInUnitBall C hπ _
      _ = ‖(z : Ω)‖ ^ e := one_mul _
  have h2 : ‖π (D.normalizedDenominatorCoeff e)‖ ≤ ‖(z : Ω)‖ ^ e / ‖(D.b : Ω)‖ := by rw [le_div_iff₀ hb, mul_comm]; exact h1
  rw [mul_inv, mul_assoc]
  calc ‖π (D.normalizedDenominatorCoeff e)‖ ≤ ‖(z : Ω)‖ ^ e / ‖(D.b : Ω)‖ := h2
    _ = ‖(D.b : Ω)‖⁻¹ * (1 * ‖(z : Ω)‖ ^ e) := by ring
    _ ≤ ‖(D.b : Ω)‖⁻¹ * (‖(D.μ : Ω)‖⁻¹ * ‖(z : Ω)‖ ^ e) := by
        gcongr; exact one_le_inv₀ hμ |>.2 hμ1

theorem norm_apply_witnessPolyCoeff_le (hz : ‖π z‖ = ‖(z : Ω)‖) (e : ℕ) :
    ‖π (D.witnessPolyCoeff e)‖ ≤ (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ * ‖(z : Ω)‖ ^ e := by
  simp only [witnessPolyCoeff, map_sub, map_mul]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (D.norm_apply_normalizedNumeratorCoeffInChart_le hπ hz e) ?_)
  rw [norm_neg, norm_mul]
  calc ‖π (D.witnessCoeffDivNormalizer 0)‖ * ‖π (D.normalizedDenominatorCoeff e)‖ ≤ 1 * ‖π (D.normalizedDenominatorCoeff e)‖ := by gcongr; exact norm_apply_le_one_of_isInUnitBall C hπ _
    _ ≤ _ := by rw [one_mul]; exact D.norm_apply_normalizedDenominatorCoeff_le hπ hz e

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end NormalizedWitnessBounds

section NormalizedWitnessSummability

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z) {π : C.R →ₐ[k] Ω} (hπ : IsInUnitBall C.R C.x π)
  (hz : ‖π z‖ = ‖(z : Ω)‖) (hz1 : ‖(z : Ω)‖ < 1) {c : Ω} (hc : ‖c‖ = 1)
include hπ hz hz1 hc

theorem summable_normalizedNumeratorCoeffInChart_mul_pow : Summable (fun e => π (D.normalizedNumeratorCoeffInChart e) * c ^ e) :=
  summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 (D.norm_apply_normalizedNumeratorCoeffInChart_le hπ hz) c hc.le

theorem summable_normalizedDenominatorCoeff_mul_pow : Summable (fun e => π (D.normalizedDenominatorCoeff e) * c ^ e) :=
  summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 (D.norm_apply_normalizedDenominatorCoeff_le hπ hz) c hc.le

theorem summable_witnessPolyCoeff_mul_pow : Summable (fun e => π (D.witnessPolyCoeff e) * c ^ e) :=
  summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 (D.norm_apply_witnessPolyCoeff_le hπ hz) c hc.le

theorem apply_numeratorInChart_of_isFlowTranslate {π' : C.R →ₐ[k] Ω} {Z : Set Ω} (hmv : IsFlowTranslate k Ω A z c Z π π') :
    π' D.numeratorInChart = (π D.denominatorInChart * π D.μ) * ∑' e, π (D.normalizedNumeratorCoeffInChart e) * c ^ e := by
  obtain ⟨co, hco, hs⟩ := hmv.2 (D.g * D.b) D.numeratorInChart D.hnSg rfl
  have hfun : (fun e => π (co e) * (π z * c) ^ e) =
      fun e => (π D.denominatorInChart * π D.μ) * (π (D.normalizedNumeratorCoeffInChart e) * c ^ e) := by
    ext e
    have hce : co e = D.numeratorCoeff e := Subtype.ext (hco e)
    have h2 := congrArg π (D.numeratorCoeff_mul_pow e)
    simp only [map_mul, map_pow] at h2
    rw [hce, mul_pow, ← mul_assoc, h2]
    ring
  rw [hfun] at hs
  exact hs.unique ((D.summable_normalizedNumeratorCoeffInChart_mul_pow hπ hz hz1 hc).hasSum.mul_left _)

theorem apply_denominatorInChart_of_isFlowTranslate {π' : C.R →ₐ[k] Ω} {Z : Set Ω} (hmv : IsFlowTranslate k Ω A z c Z π π') :
    π' D.denominatorInChart = π D.denominatorInChart * ∑' e, π (D.normalizedDenominatorCoeff e) * c ^ e := by
  obtain ⟨co, hco, hs⟩ := hmv.2 D.b D.denominatorInChart D.hbSg rfl
  have hfun : (fun e => π (co e) * (π z * c) ^ e) =
      fun e => π D.denominatorInChart * (π (D.normalizedDenominatorCoeff e) * c ^ e) := by
    ext e
    have hce : co e = D.denominatorCoeff e := Subtype.ext (hco e)
    have h2 := congrArg π (D.denominatorCoeff_mul_pow e)
    simp only [map_mul, map_pow] at h2
    rw [hce, mul_pow, ← mul_assoc, h2]
    ring
  rw [hfun] at hs
  exact hs.unique ((D.summable_normalizedDenominatorCoeff_mul_pow hπ hz hz1 hc).hasSum.mul_left _)

theorem norm_tsum_witnessPolyCoeff_mul_pow_lt_one {π' : C.R →ₐ[k] Ω} {Z : Set Ω} (hmv : IsFlowTranslate k Ω A z c Z π π')
    (hball : ‖π' D.gR - π D.gR‖ < ‖(D.μ : Ω)‖) : ‖∑' e, π (D.witnessPolyCoeff e) * c ^ e‖ < 1 := by
  have e1 : π' D.numeratorInChart = π' D.gR * π' D.denominatorInChart := by rw [D.numeratorInChart_eq, map_mul]
  rw [D.apply_numeratorInChart_of_isFlowTranslate hπ hz hz1 hc hmv, D.apply_denominatorInChart_of_isFlowTranslate hπ hz hz1 hc hmv] at e1
  have hb0 : π D.denominatorInChart ≠ 0 := by
    rw [← norm_ne_zero_iff, D.norm_apply_denominatorInChart hπ]
    exact norm_ne_zero_iff.2 D.denominator_ne_zero
  set Sν := ∑' e, π (D.normalizedNumeratorCoeffInChart e) * c ^ e
  set Sδ := ∑' e, π (D.normalizedDenominatorCoeff e) * c ^ e
  have e2 : π D.μ * Sν = π' D.gR * Sδ := by
    apply mul_left_cancel₀ hb0
    rw [← mul_assoc, e1]
    ring
  have hSa : ∑' e, π (D.witnessPolyCoeff e) * c ^ e = Sν - π (D.witnessCoeffDivNormalizer 0) * Sδ := by
    rw [← tsum_mul_left, ← (D.summable_normalizedNumeratorCoeffInChart_mul_pow hπ hz hz1 hc).tsum_sub ((D.summable_normalizedDenominatorCoeff_mul_pow hπ hz hz1 hc).mul_left _)]
    congr 1
    ext e
    simp only [witnessPolyCoeff, map_sub, map_mul]
    ring
  have hg : π D.gR = π D.μ * π (D.witnessCoeffDivNormalizer 0) := by rw [D.witnessInChart_eq, map_mul]
  have e3 : π D.μ * ∑' e, π (D.witnessPolyCoeff e) * c ^ e = (π' D.gR - π D.gR) * Sδ := by
    rw [hSa, mul_sub, e2, hg]
    ring
  have hSδ : ‖Sδ‖ ≤ 1 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun e => ?_)
    rw [norm_mul, norm_pow, hc, one_pow, mul_one]
    exact norm_apply_le_one_of_isInUnitBall C hπ _
  have hμpos : 0 < ‖π D.μ‖ := by
    rw [D.norm_apply_normalizer hπ]
    exact norm_pos_iff.2 D.normalizer_ne_zero
  have h4 : ‖π D.μ‖ * ‖∑' e, π (D.witnessPolyCoeff e) * c ^ e‖ < ‖π D.μ‖ * 1 := by
    rw [← norm_mul, e3, norm_mul, mul_one, D.norm_apply_normalizer hπ]
    calc ‖π' D.gR - π D.gR‖ * ‖Sδ‖ ≤ ‖π' D.gR - π D.gR‖ * 1 := by gcongr
      _ < ‖(D.μ : Ω)‖ := by rw [mul_one]; exact hball
  exact lt_of_mul_lt_mul_left h4 hμpos.le

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end NormalizedWitnessSummability

section WitnessPolynomial

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z)

theorem witnessPolyCoeff_eq_sum (e : ℕ) : (D.witnessPolyCoeff e : Ω) = ∑ i ∈ Finset.range e, (D.witnessCoeffDivNormalizer (i + 1) : Ω) * D.normalizedDenominatorCoeff (e - (i + 1)) := by
  have h : (D.witnessPolyCoeff e : Ω) = D.normalizedNumeratorCoeff e - D.witnessCoeffDivNormalizer 0 * D.normalizedDenominatorCoeff e := rfl
  rw [h, normalizedNumeratorCoeff_eq_convolution, convolution_eq, Finset.sum_range_succ', Nat.sub_zero]; ring

theorem norm_witnessPolyCoeff_find_eq_one (hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1) : ‖(D.witnessPolyCoeff (Nat.find hE) : Ω)‖ = 1 := by
  classical
  have hspec := Nat.find_spec hE
  have hmin : ∀ m < Nat.find hE, ¬ (0 < m ∧ ‖(D.witnessCoeffDivNormalizer m : Ω)‖ = 1) := fun m hm => Nat.find_min hE hm
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hE = m + 1 := ⟨Nat.find hE - 1, by omega⟩
  rw [D.witnessPolyCoeff_eq_sum, hm, Finset.sum_range_succ, Nat.sub_self, D.normalizedDenominatorCoeff_zero, Subalgebra.coe_one, mul_one]
  have hu1 : ‖(D.witnessCoeffDivNormalizer (m + 1) : Ω)‖ = 1 := by rw [← hm]; exact hspec.2
  have hrest : ‖∑ i ∈ Finset.range m, (D.witnessCoeffDivNormalizer (i + 1) : Ω) * D.normalizedDenominatorCoeff (m + 1 - (i + 1))‖ < 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (⟨0, by simp [h0]⟩ : (Finset.range m).Nonempty) (fun i => (D.witnessCoeffDivNormalizer (i + 1) : Ω) * D.normalizedDenominatorCoeff (m + 1 - (i + 1)))
    refine lt_of_le_of_lt hle ?_
    rw [Finset.mem_range] at hi
    have hlt : ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ < 1 := by
      have h1 : ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C (D.witnessCoeffDivNormalizer (i + 1)).2
      have h2 : ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ ≠ 1 := fun h => hmin (i + 1) (by omega) ⟨Nat.succ_pos i, h⟩
      exact lt_of_le_of_ne h1 h2
    rw [norm_mul]
    calc ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ * ‖(D.normalizedDenominatorCoeff (m + 1 - (i + 1)) : Ω)‖ ≤ ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ * 1 := by
          gcongr; exact norm_le_one_of_mem_centerRing C (D.normalizedDenominatorCoeff _).2
      _ < 1 := by rw [mul_one]; exact hlt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu1]; exact ne_of_lt hrest), hu1]
  exact max_eq_right hrest.le

noncomputable def truncatedPoly (N : ℕ) : Polynomial Ω := ∑ e ∈ Finset.range (N + 1), Polynomial.C (D.witnessPolyCoeff e : Ω) * X ^ e

theorem truncatedPoly_coeff (N i : ℕ) : (D.truncatedPoly N).coeff i = if i < N + 1 then (D.witnessPolyCoeff i : Ω) else 0 := by
  unfold truncatedPoly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem truncatedPoly_eval (N : ℕ) (c : Ω) : (D.truncatedPoly N).eval c = ∑ e ∈ Finset.range (N + 1), (D.witnessPolyCoeff e : Ω) * c ^ e := by
  unfold truncatedPoly
  rw [eval_finset_sum]
  simp

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end WitnessPolynomial

section WitnessApproximation

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z)

theorem exists_finset_normalizer_le_norm_sub_witnessInChart [IsAlgClosed Ω] (hzM : C.IsMonomial (z : Ω)) (hz1 : ‖(z : Ω)‖ < 1)
    (hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1) :
    ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ∀ (Z : Set Ω) (π' : C.R →ₐ[k] Ω), IsFlowTranslate k Ω A z c Z π π' →
      ‖π' D.gR - π D.gR‖ < ‖(D.μ : Ω)‖ → False := by
  classical
  set E0 := Nat.find hE with hE0
  set K : ℝ := (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ with hK
  have hbμ : 0 < ‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖ := mul_pos (norm_pos_iff.2 D.denominator_ne_zero) (norm_pos_iff.2 D.normalizer_ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hbμ hz1
  set N := max E0 n with hN
  have hKz : K * ‖(z : Ω)‖ ^ (N + 1) < 1 := by
    have h1 : ‖(z : Ω)‖ ^ (N + 1) ≤ ‖(z : Ω)‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hz1.le (by omega)
    rw [hK, inv_mul_lt_iff₀ hbμ, mul_one]
    exact lt_of_le_of_lt h1 hn
  set G := D.truncatedPoly N with hG
  refine ⟨(G.roots.toFinset).filter (fun ρ => ‖ρ‖ ≤ 1), fun s hs => (Finset.mem_filter.1 hs).2, ?_⟩
  intro π hπ c hc hS Z π' hmv hball
  have hz : ‖π z‖ = ‖(z : Ω)‖ := norm_apply_eq_of_isMonomial C hπ z hzM
  have hG1 : ‖G.eval c‖ = 1 := by
    refine norm_eval_eq_one_of_roots G (fun i => ?_) E0 ?_ c hc
      (fun ρ hρ h1 => hS ρ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hρ, h1⟩))
    · rw [hG, truncatedPoly_coeff]; split_ifs
      · exact norm_le_one_of_mem_centerRing C (D.witnessPolyCoeff i).2
      · simp
    · rw [hG, truncatedPoly_coeff, if_pos (by omega)]; exact D.norm_witnessPolyCoeff_find_eq_one hE
  have hlt := D.norm_tsum_witnessPolyCoeff_mul_pow_lt_one hπ hz hz1 hc hmv hball
  let f2 : ℕ → Ω := fun e => if e < N + 1 then (D.witnessPolyCoeff e : Ω) * c ^ e else 0
  have hf2s : Summable f2 := summable_of_ne_finset_zero (s := Finset.range (N + 1))
    (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])
  have hGe : G.eval c = ∑' e, f2 e := by
    rw [hG, truncatedPoly_eval, tsum_eq_sum (s := Finset.range (N + 1))
      (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])]
    exact Finset.sum_congr rfl (fun e he => by simp only [f2, if_pos (Finset.mem_range.1 he)])
  set Bf := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun e => ‖π (D.witnessPolyCoeff e) - D.witnessPolyCoeff e‖) with hBf
  have hBf1 : Bf < 1 := (Finset.sup'_lt_iff _).2 (fun e _ => norm_sub_lt_one_of_isInUnitBall hπ _)
  have hdiff : ‖∑' e, π (D.witnessPolyCoeff e) * c ^ e - G.eval c‖ < 1 := by
    rw [hGe, ← (D.summable_witnessPolyCoeff_mul_pow hπ hz hz1 hc).tsum_sub hf2s]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (C := max Bf (K * ‖(z : Ω)‖ ^ (N + 1))) (le_max_of_le_right
        (mul_nonneg (inv_nonneg.2 hbμ.le) (pow_nonneg (norm_nonneg _) _))) (fun e => ?_)) (max_lt hBf1 hKz)
    simp only [f2]
    split_ifs with he
    · rw [← sub_mul, norm_mul, norm_pow, hc, one_pow, mul_one]
      exact le_max_of_le_left (Finset.le_sup' (fun e => ‖π (D.witnessPolyCoeff e) - D.witnessPolyCoeff e‖) (Finset.mem_range.2 he))
    · rw [sub_zero, norm_mul, norm_pow, hc, one_pow, mul_one]
      refine le_max_of_le_right ((D.norm_apply_witnessPolyCoeff_le hπ hz e).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz1.le (by omega))
        (inv_nonneg.2 hbμ.le)
  have : ‖G.eval c‖ < 1 := by
    have : G.eval c = (∑' e, π (D.witnessPolyCoeff e) * c ^ e) + -(∑' e, π (D.witnessPolyCoeff e) * c ^ e - G.eval c) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt (by rw [norm_neg]; exact hdiff))
  rw [hG1] at this
  exact lt_irrefl _ this

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end WitnessApproximation

section FlowTranslateObstruction

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem exists_finset_not_isFlowTranslate_of_existsScaledCoeff [IsAlgClosed Ω] (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz1 : ‖(z : Ω)‖ < 1)
    (hzM : C.IsMonomial (z : Ω)) (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominators A₀)
    (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) (hβ : ExistsScaledCoeffNormOne A C (z : Ω)) :
    ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' := by
  obtain ⟨f, e, he, hcase⟩ := hβ
  have den : ∀ y : Ω, y ∈ C.R → ∃ b : L, (b : Ω) ∈ A.Sg ∧ C.IsMonomial (b : Ω) ∧ y * b ∈ A₀ := by
    intro y hy
    obtain ⟨b, hbA, hbM, hyb⟩ := hDen.2 y hy
    exact ⟨⟨b, mem_of_mem_centerRing C (hDen.1 hbA)⟩, hA₀ hbA, hbM, hyb⟩
  rcases hcase with ⟨hfR, hf1⟩ | ⟨i, hfx, hf1⟩
  · obtain ⟨b, hbSg, hbM, hfb⟩ := den f hfR
    let D : NormalizedBetaWitness A C z :=
      { hSg := hSg, hα := hα, g := f, gR := ⟨f, hfR⟩, hg := rfl, μ := 1, hμ := ValuationChart.isMonomial_one C,
        hu := fun e => by rw [Subalgebra.coe_one, div_one]; exact hα.1 f hfR e,
        b := b, hbSg := hbSg, hbM := hbM, hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ hfb }
    have hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1 := ⟨e, he, by
      show ‖(z : Ω) ^ e * A.coeff e f / ((1 : C.R) : Ω)‖ = 1
      rw [Subalgebra.coe_one, div_one]; exact hf1⟩
    obtain ⟨S, hS1, hS⟩ := D.exists_finset_normalizer_le_norm_sub_witnessInChart hzM hz1 hE
    refine ⟨S, hS1, fun π hπ c hc hcS ⟨π', hπ', hmv⟩ => hS π hπ c hc hcS Z π' hmv ?_⟩
    show ‖π' ⟨f, hfR⟩ - π ⟨f, hfR⟩‖ < ‖((1 : C.R) : Ω)‖
    rw [Subalgebra.coe_one, norm_one]
    have h1 := norm_sub_lt_one_of_isInUnitBall hπ' ⟨f, hfR⟩
    have h2 := norm_sub_lt_one_of_isInUnitBall hπ ⟨f, hfR⟩
    have : π' ⟨f, hfR⟩ - π ⟨f, hfR⟩ = (π' ⟨f, hfR⟩ - f) + -(π ⟨f, hfR⟩ - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbSg, hbM, hfb⟩ := den (C.x i) hxR
    let xR : C.R := ⟨C.x i, hxR⟩
    let D : NormalizedBetaWitness A C z :=
      { hSg := hSg, hα := hα, g := f, gR := xR, hg := hfx.symm, μ := xR, hμ := ValuationChart.isMonomial_monomialCoords C i,
        hu := fun e => hα.2 i f hfx e,
        b := b, hbSg := hbSg, hbM := hbM, hnSg := by rw [IntermediateField.coe_mul, hfx]; exact hA₀ hfb }
    have hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1 := ⟨e, he, hf1⟩
    obtain ⟨S, hS1, hS⟩ := D.exists_finset_normalizer_le_norm_sub_witnessInChart hzM hz1 hE
    refine ⟨S, hS1, fun π hπ c hc hcS ⟨π', hπ', hmv⟩ => hS π hπ c hc hcS Z π' hmv ?_⟩
    show ‖π' xR - π xR‖ < ‖C.x i‖
    have h1 := hπ'.2 i xR rfl
    have h2 := hπ.2 i xR rfl
    have : π' xR - π xR = (π' xR - xR) + -(π xR - xR) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end FlowTranslateObstruction

section NullSequences

open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace RingAlphaBetaBallCriterion
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def TendsToZero (s : ℕ → Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N, ∀ e, N ≤ e → ‖s e‖ ≤ ε

theorem tendsToZero_of_norm_le_geometric (s : ℕ → Ω) (K r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (hs : ∀ e, ‖s e‖ ≤ K * r ^ e) :
    TendsToZero s := by
  intro ε hε
  have ht : Filter.Tendsto (fun e : ℕ => K * r ^ e) Filter.atTop (nhds (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul K
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  exact ⟨N, fun e he => (hs e).trans (hN e he)⟩

theorem exists_norm_le_lt_one_of_tendsToZero (s : ℕ → Ω) (hs : TendsToZero s) (hs1 : ∀ e, 0 < e → ‖s e‖ < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ e, 0 < e → ‖s e‖ ≤ θ := by
  obtain ⟨N, hN⟩ := hs (1 / 2) (by norm_num)
  let M : ℝ≥0 := (Finset.range N).sup (fun e => ‖s (e + 1)‖₊)
  have hM : M < 1 := by
    refine (Finset.sup_lt_iff (by simp)).2 (fun e _ => ?_)
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact hs1 _ (Nat.succ_pos e)
  have hM' : (M : ℝ) < 1 := by exact_mod_cast hM
  refine ⟨max (1 / 2) M, le_max_of_le_left (by norm_num), max_lt (by norm_num) hM', fun e he => ?_⟩
  by_cases h : N ≤ e
  · exact le_max_of_le_left (hN e h)
  · apply le_max_of_le_right
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    have h1 : ‖s (j + 1)‖₊ ≤ M :=
      Finset.le_sup (f := fun e => ‖s (e + 1)‖₊) (Finset.mem_range.2 (by omega))
    have h2 := NNReal.coe_le_coe.2 h1
    rwa [coe_nnnorm] at h2

theorem norm_le_one_and_tendsToZero_of_convolution_inverse {s t : ℕ → Ω} (hs0 : s 0 = 1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hsθ : ∀ e, 0 < e → ‖s e‖ ≤ θ) (hs : TendsToZero s)
    (hst : ∀ e, convolution s t e = if e = 0 then 1 else 0) : (∀ e, ‖t e‖ ≤ 1) ∧ TendsToZero t := by
  have hs1 : ∀ e, ‖s e‖ ≤ 1 := fun e => by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, hs0, norm_one]
    · exact (hsθ e h).trans hθ.le
  have ht1 : ∀ e, ‖t e‖ ≤ 1 := fun e =>
    (norm_lt_one_of_convolution_eq_single hs0 hs1 (fun e he => lt_of_le_of_lt (hsθ e he) hθ) hst e).1
  refine ⟨ht1, fun ε hε => ?_⟩
  obtain ⟨A₀, hA₀⟩ := hs ε hε
  set A := A₀ + 1
  have hA : ∀ a, A ≤ a → ‖s a‖ ≤ ε := fun a ha => hA₀ a (by omega)
  have hrec : ∀ e, 0 < e → t e = -∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1)) := by
    intro e he
    have h := hst e
    rw [convolution_eq, Finset.sum_range_succ', hs0, one_mul, Nat.sub_zero, if_neg (by omega)] at h
    linear_combination h
  have claim : ∀ j : ℕ, ∀ e, j * A ≤ e → ‖t e‖ ≤ max ε (θ ^ j) := by
    intro j
    induction j with
    | zero => intro e _; rw [pow_zero]; exact le_max_of_le_right (ht1 e)
    | succ j ih =>
      intro e he
      have hA1 : 1 ≤ A := Nat.succ_pos A₀
      have hAA : A ≤ (j + 1) * A := Nat.le_mul_of_pos_left A (Nat.succ_pos j)
      have hepos : 0 < e := by omega
      rw [hrec e hepos, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (le_max_of_le_left hε.le) (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      by_cases hi' : A ≤ i + 1
      · calc ‖s (i + 1)‖ * ‖t (e - (i + 1))‖ ≤ ε * 1 := by
              gcongr
              · exact hA _ hi'
              · exact ht1 _
          _ ≤ max ε (θ ^ (j + 1)) := by rw [mul_one]; exact le_max_left _ _
      · have h2 : j * A ≤ e - (i + 1) := by
          have : (j + 1) * A = j * A + A := by ring
          omega
        calc ‖s (i + 1)‖ * ‖t (e - (i + 1))‖ ≤ θ * max ε (θ ^ j) := by
              gcongr
              · exact hsθ _ (Nat.succ_pos i)
              · exact ih _ h2
          _ ≤ max ε (θ ^ (j + 1)) := by
              rw [mul_max_of_nonneg _ _ hθ0, pow_succ']
              exact max_le_max (by nlinarith) le_rfl
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hθ
  exact ⟨j * A, fun e he => (claim j e he).trans (max_le le_rfl hj.le)⟩

theorem tendsToZero_convolution {s t : ℕ → Ω} (Ks Kt : ℝ) (hKs : 0 ≤ Ks) (hKt : 0 ≤ Kt) (hsK : ∀ e, ‖s e‖ ≤ Ks)
    (htK : ∀ e, ‖t e‖ ≤ Kt) (hs : TendsToZero s) (ht : TendsToZero t) : TendsToZero (convolution s t) := by
  intro ε hε
  obtain ⟨A, hA⟩ := hs (ε / (Kt + 1)) (by positivity)
  obtain ⟨B, hB⟩ := ht (ε / (Ks + 1)) (by positivity)
  refine ⟨A + B, fun e he => ?_⟩
  unfold convolution
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul]
  by_cases h : A ≤ p.1
  · calc ‖s p.1‖ * ‖t p.2‖ ≤ ε / (Kt + 1) * Kt := by
          gcongr
          · exact hA _ h
          · exact htK _
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  · have h2 : B ≤ p.2 := by omega
    calc ‖s p.1‖ * ‖t p.2‖ ≤ Ks * (ε / (Ks + 1)) := by
          gcongr
          · exact hsK _
          · exact hB _ h2
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end NullSequences

section SmallNormalizedCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω) (C : ValuationChart (normValuation Ω) L)

def HasSmallNormalizedCoeffs (g : L) : Prop := HasNormalizedCoeffsInChart A z C g ∧ ∀ e, 0 < e → ‖normalizedCoeff A z g e‖ < 1

theorem HasSmallNormalizedCoeffs.mul {g h : L} (hg : HasSmallNormalizedCoeffs A z C g) (hh : HasSmallNormalizedCoeffs A z C h) : HasSmallNormalizedCoeffs A z C (g * h) := by
  refine ⟨hg.1.mul A z C hh.1, fun e he => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1.1 hh.1.1]
  exact norm_convolution_lt_one (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) (fun e => norm_le_one_of_mem_centerRing C (hh.1.2 e)) hg.2 hh.2 e he

theorem HasSmallNormalizedCoeffs.inv {g : L} (hg : HasSmallNormalizedCoeffs A z C g) : HasSmallNormalizedCoeffs A z C g⁻¹ := by
  refine ⟨hg.1.inv A z C, fun e he => ?_⟩
  exact (norm_lt_one_of_convolution_eq_single (normalizedCoeff_apply_zero A z g hg.1.1) (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) hg.2
    (convolution_normalizedCoeff_inv A z g hg.1.1) e).2 he

theorem HasSmallNormalizedCoeffs.one : HasSmallNormalizedCoeffs A z C 1 := by
  refine ⟨Desingularization.LogResolution.FormalFlows.RingAlphaBetaBallCriterion.HasNormalizedCoeffsInChart.one A z C, fun e he => ?_⟩
  rw [normalizedCoeff_one, if_neg (by omega), norm_zero]
  exact zero_lt_one

theorem HasSmallNormalizedCoeffs.pow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℕ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact HasSmallNormalizedCoeffs.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem HasSmallNormalizedCoeffs.zpow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℤ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]
    exact hg.pow A z C n
  · rw [zpow_negSucc]
    exact (hg.pow A z C _).inv A z C

theorem HasSmallNormalizedCoeffs.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, HasSmallNormalizedCoeffs A z C (F i)) :
    HasSmallNormalizedCoeffs A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasSmallNormalizedCoeffs.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem hasSmallNormalizedCoeffs_of_isMonomial (hα : ScaledCoeffsMemCenterRing A C z) (hβ : ¬ ExistsScaledCoeffNormOne A C z) (g : L) (hg : C.IsMonomial (g : Ω)) :
    HasSmallNormalizedCoeffs A z C g := by
  obtain ⟨e, he, hw, a, hga⟩ := hg
  let eL : L := ⟨e, mem_of_mem_centerRing C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hgL : g = eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have he1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he1
    exact zero_ne_one he1
  have hE : HasSmallNormalizedCoeffs A z C eL := by
    refine ⟨⟨he0, fun n => ?_⟩, fun n hn => ?_⟩
    · have h1 : z ^ n * A.coeff n eL ∈ C.R := hα.1 eL he n
      have h2 : e⁻¹ ∈ C.R := by
        refine (ValuationChart.isMonomial_of_valuation_eq_one C he hw).inv.mem_centerRing_of_valuation_eq_one ?_
        rw [map_inv₀, hw, inv_one]
      show z ^ n * A.coeff n eL / e ∈ C.R
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ h1 h2
    · show ‖z ^ n * A.coeff n eL / e‖ < 1
      rw [norm_div, he1, div_one]
      exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.1 eL he n))
        (fun h => hβ ⟨eL, n, hn, Or.inl ⟨he, h⟩⟩)
  have hX : ∀ i, HasSmallNormalizedCoeffs A z C (xL i) := fun i =>
    ⟨⟨C.valIndep.1 i, fun n => hα.2 i (xL i) rfl n⟩, fun n hn =>
      lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.2 i (xL i) rfl n))
        (fun h => hβ ⟨xL i, n, hn, Or.inr ⟨i, rfl, h⟩⟩)⟩
  rw [hgL]
  exact hE.mul A z C (HasSmallNormalizedCoeffs.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end SmallNormalizedCoefficients
