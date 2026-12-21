module

public import Desingularization.LogResolution.HahnFieldEmbeddings.SurfaceSubstitution
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables

@[expose] public section

section SecondScaleRatio

open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ChartDynamics.Specialization.normValuation_gaussVariable Y)
  simpa [normValuation_apply] using h

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := fun h => by
  have h1 := norm_gaussVariable Y
  rw [h, norm_zero] at h1
  exact (ne_of_lt (show (0 : ℝ) < Y.ru by exact_mod_cast Y.ru_pos)) h1

noncomputable def secondScaleRatio (Y : PushedValuationWithFamilies X) : Ω := ((X.ν₂ : K) : Ω) / Y.u

noncomputable def secondScaleRatioNorm (Y : PushedValuationWithFamilies X) : ℝ≥0 := Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊

theorem secondScaleRatioNorm_lt_one (Y : PushedValuationWithFamilies X) : secondScaleRatioNorm Y < 1 := by
  have h1 := X.ν_le.1
  have h2 := Y.ru_gt
  have h3 : ‖((X.ν₂ : K) : Ω)‖₊ < Y.ru := by
    by_contra h
    have h' := not_lt.1 h
    have h4 : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := by gcongr
    exact absurd (lt_of_lt_of_le h2 (h4.trans h1)) (lt_irrefl _)
  calc secondScaleRatioNorm Y = Y.ru⁻¹ * ‖((X.ν₂ : K) : Ω)‖₊ := rfl
    _ < Y.ru⁻¹ * Y.ru := mul_lt_mul_of_pos_left h3 (inv_pos.2 Y.ru_pos)
    _ = 1 := inv_mul_cancel₀ Y.ru_pos.ne'

theorem norm_secondScaleRatio (Y : PushedValuationWithFamilies X) : ‖secondScaleRatio Y‖ = secondScaleRatioNorm Y := by
  simp [secondScaleRatio, secondScaleRatioNorm, norm_gaussVariable, div_eq_inv_mul]

theorem norm_secondScaleRatio_le_one (Y : PushedValuationWithFamilies X) : ‖secondScaleRatio Y‖ ≤ 1 := by
  rw [norm_secondScaleRatio]
  exact_mod_cast (secondScaleRatioNorm_lt_one Y).le

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

end SecondScaleRatio

section SecondPointMapAtIdentity

open IntermediateField MvPolynomial
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def secondPointMapAtIdentity (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : centerSubring X.C₁ →+* Ω :=
  X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * (w i / Y.u))

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

end SecondPointMapAtIdentity

section GaussVariableAdjoin

open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_coeff_mul_prod_pow_le_norm_eval_of_mem_closure {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr : ∀ i, 0 < r i) (q : MvPolynomial (Fin m) Ω)
    (hq : ∀ d, q.coeff d ∈ closure (L : Set Ω)) (d : Fin m →₀ ℕ) :
    ‖q.coeff d‖ * ‖∏ i, b i ^ d i‖ ≤ ‖eval b q‖ := by
  classical
  have hbn := (norm_eq_and_le_of_isGaussTuple hG).1
  have hpos : ∀ e : Fin m →₀ ℕ, 0 < ‖∏ i, b i ^ e i‖ := fun e => by
    rw [norm_prod]
    exact Finset.prod_pos fun i _ => by rw [norm_pow, hbn]; exact pow_pos (by exact_mod_cast hr i) _
  by_cases h0 : q.coeff d = 0
  · rw [h0, norm_zero, zero_mul]; exact norm_nonneg _
  have hd : d ∈ q.support := mem_support_iff.2 h0
  set M := ‖q.coeff d‖ * ‖∏ i, b i ^ d i‖ with hMdef
  have hM : 0 < M := mul_pos (norm_pos_iff.2 h0) (hpos d)
  have hc : ∀ e, ∃ c ∈ L, ‖q.coeff e - c‖ * ‖∏ i, b i ^ e i‖ < M := fun e => by
    obtain ⟨c, hcL, hlt⟩ :=
      Metric.mem_closure_iff.1 (hq e) (M / ‖∏ i, b i ^ e i‖) (div_pos hM (hpos e))
    refine ⟨c, hcL, ?_⟩
    rw [dist_eq_norm] at hlt
    rwa [lt_div_iff₀ (hpos e)] at hlt
  choose c hcL hclt using hc
  let q' : MvPolynomial (Fin m) L := ∑ e ∈ q.support, monomial e (⟨c e, hcL e⟩ : L)
  have hq'd : ((q'.coeff d : L) : Ω) = c d := by
    simp only [q', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' q.support d, if_pos hd]
  have hev' : eval₂ (L.val : L →+* Ω) b q' = ∑ e ∈ q.support, c e * ∏ i, b i ^ e i := by
    simp only [q', eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    rfl
  have hev : eval b q = eval₂ (L.val : L →+* Ω) b q' +
      ∑ e ∈ q.support, (q.coeff e - c e) * ∏ i, b i ^ e i := by
    rw [hev', ← Finset.sum_add_distrib, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hsmall : ‖∑ e ∈ q.support, (q.coeff e - c e) * ∏ i, b i ^ e i‖ < M := by
    obtain ⟨i, hi, hle⟩ :=
      IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨d, hd⟩
        (fun e => (q.coeff e - c e) * ∏ i, b i ^ e i)
    exact hle.trans_lt (by rw [norm_mul]; exact hclt i)
  have hcd : ‖c d‖ = ‖q.coeff d‖ := by
    have h1 : ‖q.coeff d - c d‖ < ‖q.coeff d‖ := by
      have := hclt d
      rw [hMdef] at this
      exact lt_of_mul_lt_mul_right this (norm_nonneg _)
    exact Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.norm_eq_of_norm_sub_lt (by rwa [norm_sub_rev])
  have hG' := (norm_eq_and_le_of_isGaussTuple hG).2 q' d
  have hbig : M ≤ ‖eval₂ (L.val : L →+* Ω) b q'‖ := by
    rw [hMdef, ← hcd, ← hq'd]; exact hG'
  rw [hev, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_max_of_le_left hbig

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

end GaussVariableAdjoin
