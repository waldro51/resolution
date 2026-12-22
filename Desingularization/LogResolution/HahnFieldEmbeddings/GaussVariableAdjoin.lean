module

public import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
public import Desingularization.LogResolution.StableChartRefinement.GaussVariableNorm
public import Desingularization.LogResolution.StableChartRefinement.RestrictedPowerSeriesGaussNorm
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
public import Desingularization.LogResolution.StableChartRefinement.GroundSubfieldInCharts
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables

@[expose] public section

section SurfaceSubstitution

open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def centerSubringConstant (C : ValuationChart (normValuation Ω) K) (c : k) : centerSubring C :=
  ⟨algebraMap k K c, by
    show ((algebraMap k K c : K) : Ω) ∈ C.R
    simpa using C.R.algebraMap_mem c⟩

theorem coe_centerSubringConstant (C : ValuationChart (normValuation Ω) K) (c : k) : (((centerSubringConstant C c : centerSubring C) : K) : Ω) = algebraMap k Ω c := by
  simp [centerSubringConstant]

noncomputable def centerSubringAlgebraMap (C : ValuationChart (normValuation Ω) K) : k →+* centerSubring C where
  toFun := centerSubringConstant C
  map_one' := Subtype.ext (by simp [centerSubringConstant])
  map_mul' x y := Subtype.ext (by simp [centerSubringConstant])
  map_zero' := Subtype.ext (by simp [centerSubringConstant])
  map_add' x y := Subtype.ext (by simp [centerSubringConstant])

theorem centerSubringAlgebraMap_apply (C : ValuationChart (normValuation Ω) K) (c : k) : centerSubringAlgebraMap C c = centerSubringConstant C c := rfl

noncomputable def surfaceSubstitution (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) :
    MvPolynomial (Fin e) (centerSubring C) →+* MvPolynomial (Fin 2) (centerSubring C) :=
  eval₂Hom MvPolynomial.C fun i => Polynomial.eval₂ (MvPolynomial.C.comp (centerSubringAlgebraMap C)) (X 1) (c i) * X 0

theorem map_maximalIdealMvPolynomial_surfaceSubstitution_le (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) :
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e).map (surfaceSubstitution C c) ≤ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) 2 := by
  rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨r, hr, by simp [surfaceSubstitution]⟩

theorem evalPoint_comp_surfaceSubstitution (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) (t ω : Ω) :
    (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) ![t, ω]).comp (surfaceSubstitution C c) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) fun i => Polynomial.aeval ω (c i) * t := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [surfaceSubstitution, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp only [surfaceSubstitution, Desingularization.HenselianFunctions.evalPoint, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, eval₂_mul]
    rw [show eval₂ (restrictPoint K.val (centerSubring C)) ![t, ω] (Polynomial.eval₂ (MvPolynomial.C.comp (centerSubringAlgebraMap C)) (X 1) (c i)) =
      (eval₂Hom (restrictPoint K.val (centerSubring C)) ![t, ω]) (Polynomial.eval₂ (MvPolynomial.C.comp (centerSubringAlgebraMap C)) (X 1) (c i)) from rfl,
      Polynomial.hom_eval₂]
    congr 1
    rw [Polynomial.aeval_def]
    congr 1
    · ext x; simp [restrictPoint_apply, centerSubringAlgebraMap_apply, coe_centerSubringConstant]
    · simp

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem firstChart_centerRing_le_secondChart_centerRing (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1

def firstToSecondCenterSubring (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₁) : centerSubring X.C₂ := ⟨(b : K), firstChart_centerRing_le_secondChart_centerRing X b.2⟩

theorem secondPointMap_evalPoint_zero (X : ChartTower p K a FF ℓA) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) 0) = restrictPoint (X.Θ.act K.val 0) (centerSubring X.C₁) := by
  have hact := (X.h₂ true).act K.val 0 (fun f => rfl) (fun l => by simp)
  have e0 : (fun l => K.val (X.ν₂ : K) * (0 : Fin X.e → Ω) l) = (0 : Fin X.e → Ω) := by funext; simp
  rw [e0] at hact
  simpa using hact

theorem exists_hasSum_secondPointMap_polynomialPoint [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (c : Fin X.e → Polynomial k)
    (b : centerSubring X.C₁) :
    ∃ γ : (Fin 2 →₀ ℕ) → Ω, (∀ d, γ d ∈ closure (K : Set Ω)) ∧ Tendsto γ cofinite (𝓝 0) ∧
      ∀ t ω : Ω, ‖t‖ ≤ 1 → ‖ω‖ ≤ 1 →
        HasSum (fun d => γ d * ∏ i, ![t, ω] i ^ d i)
          (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => Polynomial.aeval ω (c i) * t) b) := by
  have hf := GroundSubfield.isPresentedFunctionWithResidue_secondChart X true b (firstToSecondCenterSubring X b) rfl
  have hg := IsPresentedFunction.comp_ringHom (g' := groundPolynomial (groundComapSubfield κg K) (centerSubring X.C₂) 2) (J := Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) 2) (surfaceSubstitution X.C₂ c)
    (fun x hx => map_maximalIdealMvPolynomial_surfaceSubstitution_le X.C₂ c (Ideal.mem_map_of_mem _ hx))
    (IsPresentedFunction.isGround_groundPolynomial_of_map_C (GroundSubfield.groundComapSubfield_le_centerSubring_secondChart X) le_rfl _ fun r => by rw [surfaceSubstitution, eval₂Hom_C]; rfl) hf
  obtain ⟨cc, h1, -, ht, hs⟩ := GroundSubfield.exists_hasSum_expansion_on_fiber (v := Desingularization.restrict (normValuation Ω) K) ((IsPresentedFunction.isGround_groundIn_iff (GroundSubfield.groundComapSubfield_le_centerSubring_secondChart X)).2 (GroundSubfield.isFFiniteSubfield_groundComapSubfield X)) hg
    (restrictPoint K.val (centerSubring X.C₂)) (isAdmissible_restrictPoint X.C₂).1 (fun r hr => (isAdmissible_restrictPoint X.C₂).2 r (Ideal.subset_span hr)) K.toSubfield
    (fun x => (x : K).2)
  refine ⟨cc, h1, ht, fun t ω ht1 hω1 => ?_⟩
  have h := hs ![t, ω] (fun i => by fin_cases i <;> simpa)
  rw [evalPoint_comp_surfaceSubstitution] at h
  exact h

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

end SurfaceSubstitution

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
