module

public import Desingularization.LogResolution.StableChartRefinement.DerivationExtensionFieldRange
public import Desingularization.LogResolution.StableChartRefinement.InfLogJacobianNormBound
public import Mathlib.Tactic.Linarith.NNRealPreprocessor

@[expose] public section

section DerivationContinuity

open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_closureAdjoinParameters_of_mem_closure (Y : PushedValuation X) {z : Ω} (hz : z ∈ closure (K : Set Ω)) : z ∈ closureAdjoinParameters Y :=
  closure_mono (fun _ hx => (le_sup_left : K ≤ adjoinParameters Y) hx) hz

theorem continuous_derivation_of_bounded {E : IntermediateField k Ω} (D : Derivation k E Ω) (M : ℝ≥0)
    (hD : ∀ g : E, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊) : Continuous fun g : E => D g := by
  refine (LipschitzWith.of_dist_le_mul (K := M) fun a b => ?_).continuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← map_sub]
  have := hD (a - b)
  exact_mod_cast this

theorem derivation_mem_closure_of_mem_closure {E : IntermediateField k Ω} (hKE : K ≤ E) (D : Derivation k E Ω) (M : ℝ≥0)
    (hD : ∀ g : E, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊) (hK : ∀ f : K, D ⟨f, hKE f.2⟩ ∈ K) (z : E)
    (hz : (z : Ω) ∈ closure (K : Set Ω)) : D z ∈ closure (K : Set Ω) := by
  set S : Set E := {g | (g : Ω) ∈ K}
  have hcl : z ∈ closure S := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : ((↑) : E → Ω) '' S = (K : Set Ω) := by
      ext w; constructor
      · rintro ⟨g, hg, rfl⟩; exact hg
      · intro hw; exact ⟨⟨w, hKE hw⟩, hw, rfl⟩
    show (z : Ω) ∈ closure _
    convert hz using 2
    exact h1
  have himg := image_closure_subset_closure_image (f := fun g : E => D g) (s := S) (continuous_derivation_of_bounded D M hD)
  have h2 : (fun g : E => D g) '' S ⊆ (K : Set Ω) := by
    rintro _ ⟨g, hg, rfl⟩
    have := hK ⟨g, hg⟩
    exact this
  exact closure_mono h2 (himg ⟨z, hcl, rfl⟩)

theorem derivation_prod_pow_eq_degree_mul {E : IntermediateField k Ω} (D : Derivation k E Ω) {e : ℕ} (s : Fin e → E) (κ : Ω)
    (hs : ∀ i, D (s i) = κ * s i) (d : Fin e →₀ ℕ) :
    D (∏ i, s i ^ d i) = (d.degree : Ω) * κ * ∏ i, ((s i : Ω)) ^ d i := by
  have hpow : ∀ i (m : ℕ), D (s i ^ m) = (m : Ω) * κ * (s i : Ω) ^ m := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, D.leibniz, ih, hs, Algebra.smul_def, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_pow]
      push_cast; ring
  have key : ∀ t : Finset (Fin e), D (∏ i ∈ t, s i ^ d i) =
      ((∑ i ∈ t, d i : ℕ) : Ω) * κ * ∏ i ∈ t, ((s i : Ω)) ^ d i := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, D.leibniz, ih, hpow, Algebra.smul_def, Algebra.smul_def,
        Finset.sum_insert hj, Finset.prod_insert hj]
      simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_pow, IntermediateField.coe_prod]
      push_cast; ring
  rw [key, Finsupp.degree_eq_sum]

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationContinuity

section DerivationOfThetaAtZero

open IntermediateField MvPolynomial Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev closureSubring (K : IntermediateField k Ω) : Subring Ω := K.toSubfield.topologicalClosure.toSubring

theorem fourthScale_mem_adjoinParameters (Y : PushedValuation X) : ((X.ν₄ : K) : Ω) ∈ adjoinParameters Y := (le_sup_left : K ≤ adjoinParameters Y) (X.ν₄ : K).2

theorem scaledParams_div_gaussVariable_mem_closureAdjoinParameters (Y : PushedValuation X) (i : Fin X.e) : Y.s' i / Y.u ∈ closureAdjoinParameters Y :=
  le_topologicalClosure _ ((adjoinParameters Y).div_mem (scaledParams_mem_adjoinParameters Y i) (gaussVariable_mem_adjoinParameters Y))

theorem scaledParameter_mem_closureAdjoinParameters (Y : PushedValuation X) (i : Fin X.e) : scaledParameter Y i ∈ closureAdjoinParameters Y :=
  le_topologicalClosure _ ((adjoinParameters Y).mul_mem (fourthScale_mem_adjoinParameters Y) ((adjoinParameters Y).div_mem (scaledParams_mem_adjoinParameters Y i) (gaussVariable_mem_adjoinParameters Y)))

theorem isNullSeriesValue_derivation_embedding_thetaAtZero (hT : PresentedFunctionTateExpansion.{u}) (Y : PushedValuation X) (D : Derivation k (closureAdjoinParameters Y) Ω) (M : ℝ≥0)
    (hDb : ∀ g : closureAdjoinParameters Y, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊) (hK : ∀ f : K, D ⟨f, le_closureAdjoinParameters Y f.2⟩ ∈ K)
    (hu : ∀ g : closureAdjoinParameters Y, (g : Ω) = Y.u → D g = 0) (hs : ∀ i (g : closureAdjoinParameters Y), (g : Ω) = Y.s' i → D g = 0)
    (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) (hQ : Y.Q f ∈ closureAdjoinParameters Y)
    (hP : thetaAtZero X (b : K) ∈ closureAdjoinParameters Y) :
    IsNullSeriesValue (closureSubring K) (scaledParameter Y) (D ⟨Y.Q f, hQ⟩) (D ⟨thetaAtZero X (b : K), hP⟩) := by
  obtain ⟨c, hct, hcK, hc0, hsum⟩ := exists_hasSum_fourthPointMap_expansion hT X b
  have hS := hsum (scaledParameter Y) (norm_scaledParameter_le_one Y)
  rw [show X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (scaledParameter Y)) b = Y.Q f from (Y.Q_eq b f hf).symm] at hS
  let cE : (Fin X.e →₀ ℕ) → closureAdjoinParameters Y := fun d => ⟨c d, mem_closureAdjoinParameters_of_mem_closure Y (hcK d)⟩
  let sE : Fin X.e → closureAdjoinParameters Y := fun i => ⟨scaledParameter Y i, scaledParameter_mem_closureAdjoinParameters Y i⟩
  let term : (Fin X.e →₀ ℕ) → closureAdjoinParameters Y := fun d => cE d * ∏ i, sE i ^ d i
  have hterm : ∀ d, ((term d : closureAdjoinParameters Y) : Ω) = c d * ∏ i, scaledParameter Y i ^ d i := fun d => by
    simp [term, cE, sE]
  have hSum : HasSum term ⟨Y.Q f, hQ⟩ := by
    have hind : Topology.IsInducing ((closureAdjoinParameters Y).val) := Topology.IsInducing.subtypeVal
    refine (hind.hasSum_iff term ⟨Y.Q f, hQ⟩).1 ?_
    have : ((closureAdjoinParameters Y).val ∘ term) = fun d => c d * ∏ i, scaledParameter Y i ^ d i := funext hterm
    rw [this]; exact hS
  have hDS := hSum.map D (continuous_derivation_of_bounded D M hDb)
  set ν : closureAdjoinParameters Y := ⟨((X.ν₄ : K) : Ω), le_closureAdjoinParameters Y (X.ν₄ : K).2⟩
  have hν0 : (ν : Ω) ≠ 0 := PushedPoint.fourthScale_ne_zero X
  set κ : Ω := D ν / (ν : Ω)
  have hκK : κ ∈ K := K.div_mem (hK (X.ν₄ : K)) (X.ν₄ : K).2
  have hw : ∀ i, D ⟨Y.s' i / Y.u, scaledParams_div_gaussVariable_mem_closureAdjoinParameters Y i⟩ = 0 := by
    intro i
    have hu0 : Y.u ≠ 0 := fun h => by
      have := (PushedFamilies.nnnorm_gaussVariable_scaledParams_familyParams Y).1; rw [h, nnnorm_zero] at this; exact Y.ru_pos.ne this
    have e1 : (⟨Y.s' i / Y.u, scaledParams_div_gaussVariable_mem_closureAdjoinParameters Y i⟩ : closureAdjoinParameters Y) * ⟨Y.u, le_topologicalClosure _ (gaussVariable_mem_adjoinParameters Y)⟩ =
        ⟨Y.s' i, le_topologicalClosure _ (scaledParams_mem_adjoinParameters Y i)⟩ := Subtype.ext (by simp [div_mul_cancel₀ _ hu0])
    have h2 := congrArg D e1
    rw [D.leibniz, hu ⟨Y.u, le_topologicalClosure _ (gaussVariable_mem_adjoinParameters Y)⟩ rfl, hs i ⟨Y.s' i, le_topologicalClosure _ (scaledParams_mem_adjoinParameters Y i)⟩ rfl,
      smul_zero, zero_add, Algebra.smul_def] at h2
    simp only [IntermediateField.algebraMap_apply] at h2
    exact (mul_eq_zero.1 h2).resolve_left hu0
  have hsE : ∀ i, D (sE i) = κ * (sE i : Ω) := by
    intro i
    have e2 : sE i = ν * ⟨Y.s' i / Y.u, scaledParams_div_gaussVariable_mem_closureAdjoinParameters Y i⟩ := Subtype.ext rfl
    rw [e2, D.leibniz, hw, smul_zero, zero_add, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_mul]
    simp only [κ]; field_simp
  let c' : (Fin X.e →₀ ℕ) → Ω := fun d => D (cE d) + (d.degree : Ω) * κ * c d
  have hDt : ∀ d, D (term d) = c' d * ∏ i, scaledParameter Y i ^ d i := by
    intro d
    simp only [term, c']
    rw [D.leibniz, derivation_prod_pow_eq_degree_mul D sE κ hsE d, Algebra.smul_def, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_prod, IntermediateField.coe_pow]
    simp only [cE, sE]
    ring
  refine ⟨c', ?_, fun d => ?_, ?_, ?_⟩
  · refine squeeze_zero_norm (a := fun d => (M + ‖κ‖) * ‖c d‖) (fun d => ?_) ?_
    · simp only [c']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · have h1 := hDb (cE d)
        have h1' : ‖D (cE d)‖ ≤ M * ‖c d‖ := by exact_mod_cast h1
        nlinarith [norm_nonneg κ, norm_nonneg (c d)]
      · rw [norm_mul, norm_mul]
        have h3 : ‖((d.degree : ℕ) : Ω)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one Ω _
        have h4 : ‖((d.degree : ℕ) : Ω)‖ * ‖κ‖ * ‖c d‖ ≤ 1 * ‖κ‖ * ‖c d‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (norm_nonneg _)
        nlinarith [norm_nonneg κ, norm_nonneg (c d), M.2]
    · have := (tendsto_zero_iff_norm_tendsto_zero.1 hct).const_mul (M + ‖κ‖)
      simpa using this
  · simp only [c']
    refine (closureSubring K).add_mem ?_ ((closureSubring K).mul_mem ((closureSubring K).mul_mem ?_ ?_) (hcK d))
    · exact derivation_mem_closure_of_mem_closure (le_closureAdjoinParameters Y) D M hDb hK (cE d) (hcK d)
    · exact natCast_mem (closureSubring K) _
    · exact Subfield.le_topologicalClosure _ hκK
  · have e0 : cE 0 = ⟨thetaAtZero X (b : K), hP⟩ := Subtype.ext hc0
    simp only [c', e0]
    simp [Finsupp.degree]
  · have : (fun d => c' d * monomialValue (scaledParameter Y) d) = (D ∘ term) := funext fun d => (hDt d).symm
    rw [this]; exact hDS

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationOfThetaAtZero

section InfLogJacobianNormEmbedding

open IntermediateField Matrix Filter Topology Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem infLogJacobianNorm_le_nnnorm_det_embedding (hD : DualDerivationsExistUnique k Ω (normValuation Ω)) (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (Y : PushedValuation X)
    (C'' : ValuationChart (normValuation Ω) K) (hLE : X.C₁.IsDominatedBy C'') {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < C''.infLogJacobianNorm) (hε1 : C''.infLogJacobianNorm ≤ 1)
    (hP : ∀ f : K, ‖thetaAtZero X f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : X.C₁.CoordinateIndex → Derivation k (closureAdjoinParameters Y) Ω)
    (hDr : ∀ i (f : K), Dr i ⟨f, le_closureAdjoinParameters Y f.2⟩ = d (chartIdxEquiv X.C₁ C'' i) f)
    (hb : ∀ i (g : closureAdjoinParameters Y), ‖Dr i g‖₊ * C''.infLogJacobianNorm ≤ ‖(g : Ω)‖₊)
    (hu : ∀ i (g : closureAdjoinParameters Y), (g : Ω) = Y.u → Dr i g = 0) (hs : ∀ i l (g : closureAdjoinParameters Y), (g : Ω) = Y.s' l → Dr i g = 0)
    (qt qn : X.C₁.CoordinateIndex → adjoinTuple K ![Y.u]) (hqt : ∀ j, (qt j : Ω) = X.C₁.coords j) (hqn : ∀ j, (qn j : Ω) = X.C₁.logNormalizer j) :
    X.C₁.infLogJacobianNorm ≤
      ‖det (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩ / Y.Q (qn j))‖₊ := by
  set ε : ℝ≥0 := C''.infLogJacobianNorm
  have hεpos : (0 : ℝ) < ε := hθ0.trans_lt hθε
  have hθ1 : θ < 1 := hθε.trans_le (by exact_mod_cast hε1)
  have hPE : ∀ f : K, thetaAtZero X f ∈ closureAdjoinParameters Y := fun f => mem_closureAdjoinParameters_of_mem_closure Y (thetaAtZero_mem_closure hT X f)
  have hbM : ∀ i (g : closureAdjoinParameters Y), ‖Dr i g‖₊ ≤ ε⁻¹ * ‖(g : Ω)‖₊ := by
    intro i g
    have hε0 : (0 : ℝ≥0) < ε := by exact_mod_cast hεpos
    rw [← div_eq_inv_mul, le_div_iff₀ hε0]; exact hb i g
  have hK : ∀ i (f : K), Dr i ⟨f, le_closureAdjoinParameters Y f.2⟩ ∈ K := fun i f => by
    rw [hDr]; exact ((hD K C'').2 d hd).2.2.1 _ f
  let bt : X.C₁.CoordinateIndex → centerSubring X.C₃ := fun j => ⟨coordInField X.C₁ j, LogNormalizer.firstChart_centerRing_le_thirdChart X (X.C₁.coords_mem j)⟩
  have hser : ∀ i j, IsNullSeriesValue (closureSubring K) (scaledParameter Y) (Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩)
      (Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩) := fun i j =>
    isNullSeriesValue_derivation_embedding_thetaAtZero hT Y (Dr i) ε⁻¹ (hbM i) (hK i) (hu i) (hs i) (bt j) (qt j) (hqt j) _ (hPE _)
  have hdet := isNullSeriesValue_det _ _ hser
  have hge := norm_le_norm_of_isNullSeriesValue hG K.toSubfield (radius Y) (by exact_mod_cast radius_pos Y) (by exact_mod_cast radius_le_one Y)
    (PushedPoint.isGaussTupleOver_of_isGaussTuple (isGaussTuple_scaledParameter Y)) (fun i => (norm_scaledParameter Y i).le) hdet
  have hA : (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩ / Y.Q (qn j)) =
      of fun i j => (Y.Q (qn j))⁻¹ * (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩) i j := by
    ext i j; simp [div_eq_inv_mul]
  have hA0 : (of fun i j => Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩ / thetaAtZero X (nuInField X.C₁ j)) =
      of fun i j => (thetaAtZero X (nuInField X.C₁ j))⁻¹ * (of fun i j => Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩) i j := by
    ext i j; simp [div_eq_inv_mul]
  have h0 := infLogJacobianNorm_le_nnnorm_det hD (le_closureAdjoinParameters Y) X.C₁ C'' hLE hd (thetaAtZero X) hPE θ hθ0 hθε hε1 hP Dr hDr hb
  rw [hA0, det_mul_row] at h0
  rw [hA, det_mul_row]
  have hnorm : ∀ j, ‖Y.Q (qn j)‖₊ = ‖thetaAtZero X (nuInField X.C₁ j)‖₊ := by
    intro j
    have h1 : ‖Y.Q (qn j)‖ = ‖X.C₁.logNormalizer j‖ :=
      norm_embedding_eq_of_isMonomial Y ⟨nuInField X.C₁ j, LogNormalizer.firstChart_centerRing_le_thirdChart X (LogNormalizer.logNormalizer_mem_centerRing X.C₁ j)⟩ (LogNormalizer.isMonomial_thirdChart_of_firstChart X (LogNormalizer.isMonomial_logNormalizer X.C₁ j)) (qn j) (hqn j)
    have h2 : ‖thetaAtZero X (nuInField X.C₁ j)‖ = ‖X.C₁.logNormalizer j‖ := Desingularization.HenselianFunctions.DualNumberJacobian.norm_eq_of_norm_sub_le_mul hθ1 (hP _)
    exact NNReal.eq (by simp [h1, h2])
  have hprod : ‖∏ j, (Y.Q (qn j))⁻¹‖₊ = ‖∏ j, (thetaAtZero X (nuInField X.C₁ j))⁻¹‖₊ := by
    simp only [nnnorm_prod, nnnorm_inv, hnorm]
  rw [nnnorm_mul, hprod]
  rw [nnnorm_mul] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
  have : ‖det (of fun i j => Dr i ⟨thetaAtZero X (coordInField X.C₁ j), hPE _⟩)‖ ≤
      ‖det (of fun i j => Dr i ⟨Y.Q (qt j), fieldRange_embedding_le_closureAdjoinParameters hT Y ⟨qt j, rfl⟩⟩)‖ := hge
  exact_mod_cast this

end Desingularization.LogResolution.PushedBall.DerivationExtension

end InfLogJacobianNormEmbedding

section DerivationOnClosureAndFieldRange

open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_derivation_closureAdjoinParameters_and_fieldRange (hT : PresentedFunctionTateExpansion.{u}) (Y : PushedValuation X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (D₀ : Derivation k K Ω) (M₁ : ℝ≥0) (hD₀ : ∀ f : K, ‖D₀ f‖₊ ≤ M₁ * ‖(f : Ω)‖₊) (lu : Ω) (hlu : ‖lu‖₊ ≤ M₁)
    (M : ℝ≥0) (hM : M₁ ≤ M) (lb : Fin m → Ω) (hlb : ∀ j, ‖lb j‖₊ ≤ M) :
    ∃ (D₂ : Derivation k (closureAdjoinParameters Y) Ω) (D : Derivation k Qb.fieldRange Ω),
      (∀ (f : K) (g : closureAdjoinParameters Y), (g : Ω) = f → D₂ g = D₀ f) ∧ (∀ g : closureAdjoinParameters Y, (g : Ω) = Y.u → D₂ g = lu * Y.u) ∧
      (∀ i (g : closureAdjoinParameters Y), (g : Ω) = Y.s' i → D₂ g = 0) ∧ (∀ g : closureAdjoinParameters Y, ‖D₂ g‖₊ ≤ M₁ * ‖(g : Ω)‖₊) ∧
      (∀ (g : Qb.fieldRange) (h : closureAdjoinParameters Y), (g : Ω) = h → (h : Ω) ∈ Y.Q.fieldRange → D g = D₂ h) ∧
      (∀ j (g : Qb.fieldRange), (g : Ω) = b j → D g = lb j * b j) ∧
      ∀ g : Qb.fieldRange, ‖D g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  obtain ⟨D₂, h1, h2, h3, h4⟩ := exists_derivation_closureAdjoinParameters_extend Y D₀ M₁ hD₀ lu hlu
  obtain ⟨D, h5, h6, h7⟩ := exists_derivation_fieldRange_extend_of_isGaussTuple hT Y b r hr hb Qb hQ hQb D₂ M
    (fun g => (h4 g).trans (mul_le_mul_of_nonneg_right hM bot_le)) lb hlb
  exact ⟨D₂, D, h1, h2, h3, h4, h5, h6, h7⟩

theorem gaussVariable_mem_fieldRange_embedding (Y : PushedValuation X) : Y.u ∈ Y.Q.fieldRange :=
  ⟨⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩

theorem gaussVariable_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := fun h => by
  have := (PushedFamilies.nnnorm_gaussVariable_scaledParams_familyParams Y).1
  rw [h, nnnorm_zero] at this
  exact Y.ru_pos.ne this

end Desingularization.LogResolution.PushedBall.DerivationExtension

end DerivationOnClosureAndFieldRange
