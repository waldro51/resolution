module

public import Desingularization.LogResolution.StableChartRefinement.GenericSolutionOfBounded
public import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
public import Desingularization.LogResolution.StableChartRefinement.CoordinateTuple
public import Desingularization.LogResolution.StableChartRefinement.GenericSolutionPredicates
public import Desingularization.HenselianFunctions.PowerSumSmallSolution
public import Desingularization.LogResolution.StableChartRefinement.GenericInverseSolution
public import Desingularization.LogResolution.StableChartRefinement.FullOfMonomialization
public import Desingularization.LogResolution.StableChartRefinement.LocalMonomialization

@[expose] public section

section TransitionAtBasePoint

section SeriesExpansionAtPoint

open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.SeriesExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem isAdmissible_span_restrict_lt_one (C : ValuationChart (normValuation Ω) K) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {r : centerSubring C | restrict (normValuation Ω) K (r : K) < 1}) (restrictPoint K.val (centerSubring C)) := by
  have hval : ∀ r : centerSubring C, restrictPoint K.val (centerSubring C) r = ((r : K) : Ω) := fun _ => rfl
  refine ⟨fun r => by rw [hval]; exact norm_le_one_of_mem_centerRing C r.2, fun r hr => ?_⟩
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rw [hval]
    have h1 : Desingularization.restrict (normValuation Ω) K (x : K) < 1 := hx
    have h2 := NNReal.coe_lt_coe.2 h1
    simpa [Desingularization.restrict, normValuation, NormedField.valuation_apply] using h2
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    have hx1 : ‖restrictPoint K.val (centerSubring C) x‖ ≤ 1 := by rw [hval]; exact norm_le_one_of_mem_centerRing C x.2
    calc ‖restrictPoint K.val (centerSubring C) x‖ * ‖restrictPoint K.val (centerSubring C) y‖ ≤ 1 * ‖restrictPoint K.val (centerSubring C) y‖ :=
          mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

theorem exists_tendsto_hasSum_evalPoint (hT : PresentedFunctionTateExpansion.{u}) {e : ℕ} {ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {C C' : ValuationChart (normValuation Ω) K}
    {ν : centerSubring C'} {T : (MvPolynomial (Fin e) (centerSubring C') →+* Ω) → (centerSubring C →+* Ω)} (h : IsHenselianLetterExtension ℓ C C' ν T) (b : centerSubring C) :
    ∃ c : (Fin e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ K.toSubfield.topologicalClosure) ∧
      ∀ σ : Fin e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (T (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C')) σ) b) := by
  let b' : centerSubring C' := ⟨(b : K), h.le.1.1 b.2⟩
  have hf := h.hf b b' rfl
  rw [PushedFamilies.maximalIdealMvPolynomial_eq_map_span] at hf
  obtain ⟨c, hc, hsum⟩ := hT (centerSubring C') (groundIn ℓ.gr (centerSubring C')) (Ideal.span {r : centerSubring C' | restrict (normValuation Ω) K (r : K) < 1}) Ω e
    (fun π => T π b) (MvPolynomial.C b') hf
  have hπ₀ := isAdmissible_span_restrict_lt_one C'
  let E := K.toSubfield.topologicalClosure
  refine ⟨c (restrictPoint K.val (centerSubring C')), (hsum _ hπ₀).2.1, fun d => ?_, fun σ hσ => (hsum _ hπ₀).2.2 σ hσ⟩
  exact PushedFamilies.apply_mem_of_isClosed_subfield (hc d) E (Subfield.isClosed_topologicalClosure _) _ hπ₀
    (fun z => Subfield.le_topologicalClosure _ (z : K).2)

theorem prod_mul_pow_eq_pow_degree_mul {e : ℕ} (ν : Ω) (s : Fin e → Ω) (d : Fin e →₀ ℕ) :
    ∏ i, (ν * s i) ^ d i = ν ^ d.degree * ∏ i, s i ^ d i := by
  rw [Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.SeriesExpansion

end SeriesExpansionAtPoint

section CoefficientComparison

open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

namespace SeriesExpansion

theorem norm_fourthScale_mul_normalizedParameter_le_one (Y : PushedValuation X) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * normalizedParameter Y i‖ ≤ 1 := by
  have h1 := X.ν_le.2.2
  have h2 : ‖((X.ν₄ : K) : Ω) * normalizedParameter Y i‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖((X.ν₄ : K) : Ω)‖₊ * ‖normalizedParameter Y i‖₊ ≤ ‖((X.ν₄ : K) : Ω)‖₊ * X.ρ :=
          mul_le_mul_of_nonneg_left (nnnorm_normalizedParameter_le_radius Y i) zero_le
      _ = X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_comm _ _
      _ ≤ 1 := h1
  exact_mod_cast h2

theorem coeff_mul_pow_degree_eq_of_hasSum_eq (hB : IsLargeHahnField k Ω) (hG : RestrictedPowerSeriesGaussNorm.{u}) (X : ChartTower p K a FF ℓA) (c₂ c₄ : (Fin X.e →₀ ℕ) → Ω)
    (ν₂ ν₄ : Ω) (hν₂ : ν₂ ∈ K) (hν₄ : ν₄ ∈ K) (h₂ : ‖ν₂‖ ≤ 1) (h₄ : ‖ν₄‖ ≤ 1)
    (ht₂ : Tendsto c₂ cofinite (𝓝 0)) (ht₄ : Tendsto c₄ cofinite (𝓝 0))
    (hm₂ : ∀ d, c₂ d ∈ K.toSubfield.topologicalClosure) (hm₄ : ∀ d, c₄ d ∈ K.toSubfield.topologicalClosure)
    (F₂ F₄ : (Fin X.e → Ω) → Ω)
    (hs₂ : ∀ s : Fin X.e → Ω, (∀ i, ‖ν₂ * s i‖ ≤ 1) → HasSum (fun d => c₂ d * ∏ i, (ν₂ * s i) ^ d i) (F₂ s))
    (hs₄ : ∀ s : Fin X.e → Ω, (∀ i, ‖ν₄ * s i‖ ≤ 1) → HasSum (fun d => c₄ d * ∏ i, (ν₄ * s i) ^ d i) (F₄ s))
    (hag : ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) → F₂ s = F₄ s) :
    ∀ d, c₂ d * ν₂ ^ d.degree = c₄ d * ν₄ ^ d.degree := by
  obtain ⟨s₀, hs₀⟩ := hB.gauss K (PushedPoint.isSmall X) X.e (fun _ => 1) (fun _ => one_pos)
  have hGO : IsGaussTupleOver (K.toSubfield : Set Ω) s₀ (1 : ℝ) := by
    simpa using PushedPoint.isGaussTupleOver_of_isGaussTuple hs₀
  have hn : ∀ i, ‖s₀ i‖ ≤ 1 := fun i => by simp [(AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hs₀).1 i]
  have hnu : ∀ (ν : Ω), ‖ν‖ ≤ 1 → ∀ i, ‖ν * s₀ i‖ ≤ 1 := fun ν hν i => by
    rw [norm_mul]; exact mul_le_one₀ hν (norm_nonneg _) (hn i)
  let γ : (Fin X.e →₀ ℕ) → Ω := fun d => c₂ d * ν₂ ^ d.degree - c₄ d * ν₄ ^ d.degree
  have hpow : ∀ (ν : Ω), ‖ν‖ ≤ 1 → ∀ (c : Ω) (m : ℕ), ‖c * ν ^ m‖ ≤ ‖c‖ := fun ν hν c m => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hν)
  have hγt : Tendsto γ cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun d => (norm_sub_le _ _).trans (add_le_add (hpow ν₂ h₂ _ _) (hpow ν₄ h₄ _ _))) ?_
    simpa using ht₂.norm.add ht₄.norm
  let E := K.toSubfield.topologicalClosure
  have hKE : ∀ z ∈ K, z ∈ E := fun z hz => Subfield.le_topologicalClosure _ hz
  have hγm : ∀ d, γ d ∈ E := fun d =>
    E.sub_mem (E.mul_mem (hm₂ d) (E.pow_mem (hKE _ hν₂) _)) (E.mul_mem (hm₄ d) (E.pow_mem (hKE _ hν₄) _))
  have hsum : HasSum (fun d => γ d * ∏ i, s₀ i ^ d i) 0 := by
    have := (hs₂ s₀ (hnu ν₂ h₂)).sub (hs₄ s₀ (hnu ν₄ h₄))
    rw [hag s₀ hn, sub_self] at this
    refine (funext fun d => ?_ : (fun d => γ d * ∏ i, s₀ i ^ d i) = _) ▸ this
    show (c₂ d * ν₂ ^ d.degree - c₄ d * ν₄ ^ d.degree) * _ = _
    rw [prod_mul_pow_eq_pow_degree_mul, prod_mul_pow_eq_pow_degree_mul]; ring
  obtain ⟨d₀, hd₀, hle⟩ := hG Ω K.toSubfield X.e s₀ 1 one_pos le_rfl hGO hn γ hγt hγm
  rw [hsum.tsum_eq, norm_zero] at hd₀
  intro d
  have := hle d
  simp only [one_pow, mul_one] at this hd₀
  have h0 : ‖γ d‖ = 0 := le_antisymm (this.trans hd₀.symm.le) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end SeriesExpansion
end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end CoefficientComparison

section TransitionAtBasePoint

open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem imageEqTransitionAtBasePoint_of_isLargeHahnField (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (Y : PushedValuation X) : ImageEqTransitionAtBasePoint Y := by
  intro b f hf
  let b₃ : centerSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
  rw [Y.Q_eq b₃ f hf]
  obtain ⟨c₂, ht₂, hm₂, hs₂⟩ := SeriesExpansion.exists_tendsto_hasSum_evalPoint hT (X.h₂ true) b
  obtain ⟨c₄, ht₄, hm₄, hs₄⟩ := SeriesExpansion.exists_tendsto_hasSum_evalPoint hT X.h₄ b₃
  have hiso : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) K.val := ChartPointTower.IsometricLetterExtension.isIsometricPoint_of_norm_apply_eq (fun _ => rfl)
  have hag : ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b =
        X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃ := by
    intro s hs
    have e₂ := congrArg (fun g => g b) ((X.h₂ true).act K.val s hiso hs)
    have e₄ := congrArg (fun g => g b₃) (X.h₄.act K.val s hiso hs)
    simp only [if_true] at e₂
    exact e₂.trans e₄.symm
  have hc := SeriesExpansion.coeff_mul_pow_degree_eq_of_hasSum_eq hB hG X c₂ c₄ ((X.ν₂ : K) : Ω) ((X.ν₄ : K) : Ω) (X.ν₂ : K).2 (X.ν₄ : K).2
    (norm_le_one_of_mem_centerRing X.C₂ X.ν₂.2) (norm_le_one_of_mem_centerRing X.C₄ X.ν₄.2) ht₂ ht₄ hm₂ hm₄
    (fun s => X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b)
    (fun s => X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃)
    (fun s hs => hs₂ _ hs) (fun s hs => hs₄ _ hs) hag
  have h2 := hs₂ _ (norm_secondScale_mul_normalizedParameter_le_one Y)
  have h4 := hs₄ _ (SeriesExpansion.norm_fourthScale_mul_normalizedParameter_le_one Y)
  have e : (fun d => c₂ d * ∏ i, (((X.ν₂ : K) : Ω) * normalizedParameter Y i) ^ d i) =
      fun d => c₄ d * ∏ i, (((X.ν₄ : K) : Ω) * normalizedParameter Y i) ^ d i := by
    funext d
    rw [SeriesExpansion.prod_mul_pow_eq_pow_degree_mul, SeriesExpansion.prod_mul_pow_eq_pow_degree_mul, ← mul_assoc, ← mul_assoc, hc d]
  rw [e] at h2
  exact h2.unique h4

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end TransitionAtBasePoint

end TransitionAtBasePoint

section BoundedSolutionsOfHahnField

section AdditiveSystemNormEstimates

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

namespace SolutionNorms

theorem polynomial_sum_eq_sum_range {Ω : Type u} [Field Ω] (p D : ℕ) (c : Ω → Ω) (hc : c 0 = 0) (P : Polynomial Ω)
    (hP : P.natDegree ≤ D) (x : Ω) :
    (P.sum fun i z => c z * x ^ p ^ i) = ∑ i ∈ Finset.range (D + 1), c (P.coeff i) * x ^ p ^ i :=
  Polynomial.sum_over_range' P (fun n => by simp [hc]) _ (Nat.lt_succ_of_le hP)

theorem additiveSystemValue_eq_sum {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (s s' : Fin e → Ω) : additiveSystemValue p ψ c s s' =
      ∑ j, (ψ (Sum.inl j)).sum (fun i z => c z * s j ^ p ^ i) +
        ∑ j, (ψ (Sum.inr j)).sum (fun i z => c z * s' j ^ p ^ i) := by
  unfold additiveSystemValue
  rw [Fintype.sum_sum_type]
  rfl

theorem norm_sum_mul_pow_pow_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {e p D : ℕ} (hp : 1 ≤ p)
    (c : Fin e → ℕ → Ω) (y : Fin e → Ω) (R : ℝ) (hR : 1 ≤ R) (hc : ∀ j i, ‖c j i‖ ≤ 1)
    (hy : ∀ j, ‖y j‖ ≤ R) :
    ‖∑ j, ∑ i ∈ Finset.range (D + 1), c j i * y j ^ p ^ i‖ ≤ R ^ p ^ D := by
  have h0 : 0 ≤ R ^ p ^ D := pow_nonneg (le_trans zero_le_one hR) _
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [norm_mul, norm_pow]
  calc ‖c j i‖ * ‖y j‖ ^ p ^ i ≤ 1 * R ^ p ^ i :=
        mul_le_mul (hc j i) (pow_le_pow_left₀ (norm_nonneg _) (hy j) _) (by positivity) zero_le_one
    _ ≤ R ^ p ^ D := by
        rw [one_mul]
        exact pow_le_pow_right₀ hR (Nat.pow_le_pow_right hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

end SolutionNorms

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

namespace SolutionNorms

theorem norm_le_one_of_isGaussTuple (hga : IsGaussTuple (normValuation Ω) K.val a 1) (i : Fin N) : ‖a i‖ ≤ 1 := by
  have h : normValuation Ω (a i) = 1 := by simpa using hga.1 i
  change ‖a i‖₊ = 1 at h
  have : ‖a i‖ = 1 := by rw [← coe_nnnorm, h]; rfl
  exact this.le

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTower p K a FF ℓA) :
    ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, ‖z‖ ≤ 1 :=
  Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.norm_le_one_of_mem_centerSubalgebraAdjoin hB (norm_le_one_of_isGaussTuple hga) X.C₂

theorem norm_le_one_of_mem_localHenselization [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTower p K a FF ℓA) :
    ∀ z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a), ‖z‖ ≤ 1 := fun _ hz => (NormValuationCompleteness.norm_le_one_and_exists_close_of_mem_localHenselization (norm_le_one_of_mem_centerSubalgebraAdjoin hB hga X) hz).1

theorem norm_normalizedParameter (Y : PushedValuation X) (j : Fin X.e) : ‖normalizedParameter Y j‖ = ((Y.ru⁻¹ : ℝ≥0) : ℝ) := by
  rw [← coe_nnnorm, nnnorm_normalizedParameter_eq]

theorem one_le_gaussRadius_inv (Y : PushedValuation X) : (1 : ℝ) ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := by
  have : (1 : ℝ≥0) ≤ Y.ru⁻¹ := (one_le_inv₀ Y.ru_pos).2 Y.ru_lt.le
  exact_mod_cast this

theorem nnnorm_le_of_norm_le (Y : PushedValuation X) {z : Ω} (h : ‖z‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ)) : ‖z‖₊ ≤ Y.ru⁻¹ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm]; exact h

end SolutionNorms
end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end AdditiveSystemNormEstimates

section BoundedSolutionsOfHahnField

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem existsBoundedSolution_of_isLargeHahnField [IsAlgClosed Ω] [Fact p.Prime] (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedValuation X) :
    ExistsBoundedSolution Y := by
  intro t
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  let α : Fin X.e → Fin X.e → ℕ → Ω := fun l j i => (X.ψ t l (Sum.inl j)).coeff i
  let β : Fin X.e → Ω := fun l =>
    ∑ j, ∑ i ∈ Finset.range (X.D + 1), (X.ψ t l (Sum.inr j)).coeff i * normalizedParameter Y j ^ p ^ i
  have hα : ∀ l j i, ‖α l j i‖ ≤ 1 := fun l j i => SolutionNorms.norm_le_one_of_mem_centerSubalgebraAdjoin hB hga X _ (X.ψ_mem t l _ i).1
  have hA : ‖(Matrix.of fun l j => α l j X.D).det‖ = 1 := (X.ψ_lead t).2
  have hβ : ∀ l, ‖β l‖ ≤ R ^ p ^ X.D := fun l =>
    SolutionNorms.norm_sum_mul_pow_pow_le (by omega) _ _ R (SolutionNorms.one_le_gaussRadius_inv Y) (fun j i => SolutionNorms.norm_le_one_of_mem_centerSubalgebraAdjoin hB hga X _ (X.ψ_mem t l _ i).1)
      (fun j => (SolutionNorms.norm_normalizedParameter Y j).le)
  obtain ⟨s, hs, hsR⟩ := Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions.exists_sum_mul_pow_pow_add_eq_zero_norm_le hp α β R (SolutionNorms.one_le_gaussRadius_inv Y) hα hA hβ
  refine ⟨s, fun l => ?_, fun i => SolutionNorms.nnnorm_le_of_norm_le Y (hsR i)⟩
  have e1 : ∀ j, ((X.ψ t l (Sum.inl j)).sum fun i z => id z * s j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), α l j i * s j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D id rfl _ (X.ψ_deg t l _) _
  have e2 : ∀ j, ((X.ψ t l (Sum.inr j)).sum fun i z => id z * normalizedParameter Y j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), (X.ψ t l (Sum.inr j)).coeff i * normalizedParameter Y j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D id rfl _ (X.ψ_deg t l _) _
  rw [SolutionNorms.additiveSystemValue_eq_sum, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j]
  exact hs l

theorem existsBoundedInverseSolution_of_isLargeHahnField [IsAlgClosed Ω] [Fact p.Prime] (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedValuation X) :
    ExistsBoundedInverseSolution Y := by
  intro t
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  let α : Fin X.e → Fin X.e → ℕ → Ω := fun l j i => (FF t).g.symm ((X.ψ t l (Sum.inr j)).coeff i)
  let β : Fin X.e → Ω := fun l =>
    ∑ j, ∑ i ∈ Finset.range (X.D + 1), (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff i) * normalizedParameter Y j ^ p ^ i
  have hα : ∀ l j i, ‖α l j i‖ ≤ 1 := fun l j i => SolutionNorms.norm_le_one_of_mem_localHenselization hB hga X _ (X.ψ_mem t l _ i).2
  have hM : (Matrix.of fun l j => α l j X.D) = 1 := by
    ext l j
    simp only [Matrix.of_apply, α, (X.ψ_lead t).1 l j, Matrix.one_apply]
    split_ifs <;> simp
  have hA : ‖(Matrix.of fun l j => α l j X.D).det‖ = 1 := by rw [hM, Matrix.det_one, norm_one]
  have hβ : ∀ l, ‖β l‖ ≤ R ^ p ^ X.D := fun l =>
    SolutionNorms.norm_sum_mul_pow_pow_le (by omega) _ _ R (SolutionNorms.one_le_gaussRadius_inv Y) (fun j i => SolutionNorms.norm_le_one_of_mem_localHenselization hB hga X _ (X.ψ_mem t l _ i).2)
      (fun j => (SolutionNorms.norm_normalizedParameter Y j).le)
  obtain ⟨σ, hs, hsR⟩ := Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions.exists_sum_mul_pow_pow_add_eq_zero_norm_le hp α β R (SolutionNorms.one_le_gaussRadius_inv Y) hα hA hβ
  refine ⟨σ, fun l => ?_, fun i => SolutionNorms.nnnorm_le_of_norm_le Y (hsR i)⟩
  have e1 : ∀ j, ((X.ψ t l (Sum.inl j)).sum fun i z => (FF t).g.symm z * normalizedParameter Y j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff i) * normalizedParameter Y j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D (fun z => (FF t).g.symm z) (map_zero _) _ (X.ψ_deg t l _) _
  have e2 : ∀ j, ((X.ψ t l (Sum.inr j)).sum fun i z => (FF t).g.symm z * σ j ^ p ^ i) =
      ∑ i ∈ Finset.range (X.D + 1), α l j i * σ j ^ p ^ i := fun j =>
    SolutionNorms.polynomial_sum_eq_sum_range p X.D (fun z => (FF t).g.symm z) (map_zero _) _ (X.ψ_deg t l _) _
  rw [SolutionNorms.additiveSystemValue_eq_sum, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j, add_comm]
  exact hs l

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end BoundedSolutionsOfHahnField

end BoundedSolutionsOfHahnField

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem automorphismAndInversePreserveGaussNorm_of_standingHypotheses (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : AutomorphismAndInversePreserveGaussNorm Y := by
  obtain ⟨hBig, hC⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hEK : HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) := H.hasLocalMonomialization_adjoinTuple
  have htr : IsSmall (adjoinTuple (adjoinTuple K₀ T) a) := X.isSmall.adjoinTuple a
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have h := H.ga.1 i
    have h1 : ‖a i‖₊ = 1 := h
    rw [← coe_nnnorm, h1]; rfl
  exact GenericSolutions.automorphismAndInversePreserveGaussNorm_of_solutions hBig htr ha Y (GenericSolutions.imageEqTransitionAtBasePoint_of_isLargeHahnField hBig presentedFunctionTateExpansion restrictedPowerSeriesGaussNorm Y)
    (GenericSolutions.extendsOfClose hBig hEK H.ga)
    (GenericSolutions.existsGenericSolution_of_existsBounded Y (GenericSolutions.existsBoundedSolution_of_isLargeHahnField hBig H.ga Y) (GenericSolutions.solutionIsGeneric_of_isLargeHahnField hBig H.ga Y))
    (GenericSolutions.existsGenericInverseSolution_of_existsBounded Y (GenericSolutions.existsBoundedInverseSolution_of_isLargeHahnField hBig H.ga Y) (GenericSolutions.inverseSolutionIsGeneric_of_isLargeHahnField hBig H.ga Y))
    (GenericSolutions.GaussBound.isGaussTuple_normalizedParameter Y)

theorem automorphismPreservesGaussNorm_of_standingHypotheses (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : AutomorphismPreservesGaussNorm Y :=
  automorphismPreservesGaussNorm_of_automorphismAndInverse (automorphismAndInversePreserveGaussNorm_of_standingHypotheses Y H)

end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
