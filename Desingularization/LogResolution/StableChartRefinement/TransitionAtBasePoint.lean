module

public import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
public import Desingularization.LogResolution.StableChartRefinement.CoordinateTuple

@[expose] public section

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
