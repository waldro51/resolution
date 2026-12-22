module

public import Desingularization.LogResolution.StableChartRefinement.RationalRankOfImage

@[expose] public section

section GaussVariableTranscendence

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem isGaussVariable_of_isGaussTuple {F : IntermediateField k Ω} {t : Ω} {ρ : ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val ![t] ![ρ]) (ht : t ≠ 0) :
    LocalMonomialization.IsGaussVariable (normValuation Ω) F t := by
  classical
  refine ⟨ht, fun G hGK i => ?_⟩
  let q : MvPolynomial (Fin 1) F := ∑ j ∈ G.support, monomial (Finsupp.single 0 j) ⟨G.coeff j, hGK j⟩
  have hq : eval₂ (F.val : F →+* Ω) ![t] q = G.eval t := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [q, eval₂_sum, eval₂_monomial, Finsupp.prod_single_index, pow_zero]
    rfl
  have hc : q.coeff (Finsupp.single 0 i) = ⟨G.coeff i, hGK i⟩ := by
    simp only [q, coeff_sum, coeff_monomial, (Finsupp.single_injective (0 : Fin 1)).eq_iff]
    rw [Finset.sum_ite_eq' G.support i]
    split_ifs with hi
    · rfl
    · exact Subtype.ext (by simp [Polynomial.notMem_support_iff.1 hi])
  have h := hG.2 q (Finsupp.single 0 i)
  rw [hq, hc] at h
  have hn : normValuation Ω t = ρ := by have := hG.1 0; simpa using this
  simpa [hn, Fin.prod_univ_one] using h

theorem adjoinTuple_single_eq_sup_adjoin (t : Ω) : adjoinTuple K ![t] = K ⊔ k⟮t⟯ := by
  show K ⊔ adjoin k (Set.range ![t]) = K ⊔ adjoin k {t}
  congr 2
  ext x; simp [eq_comm]

theorem isGaussTuple_gaussVariable (D : PushedPointData X L) : IsGaussTuple (normValuation Ω) K.val ![D.Y.u] ![D.Y.ru] :=
  isGaussTuple_mono ((le_of_pushedPointData D).trans (le_sup_left.trans le_sup_left)) D.hu

open Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues in
theorem transcendental_gaussVariable (D : PushedPointData X L) : Transcendental K D.Y.u :=
  transcendental_of_isGaussVariable (isGaussVariable_of_isGaussTuple (isGaussTuple_gaussVariable D) (gaussVariable_ne_zero D))

open Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues in
theorem transcendental_gaussVariable_and_rationalRank_eq [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (_hB : IsLargeHahnField k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    Transcendental K D.Y.u ∧ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K ![D.Y.u])) = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1 := by
  refine ⟨transcendental_gaussVariable D, ?_⟩
  have hL := isSmallFiniteTypeOverGround_adjoinTuple hK.1 ![D.Y.u]
  have hG := isGaussVariable_of_isGaussTuple (isGaussTuple_gaussVariable D) (gaussVariable_ne_zero D)
  rw [adjoinTuple_single_eq_sup_adjoin] at hL ⊢
  set a' := D.Y.u
  have ha : a' ≠ 0 := hG.1
  have hKL : K ≤ K ⊔ k⟮a'⟯ := le_sup_left
  have haL : a' ∈ K ⊔ k⟮a'⟯ := (le_sup_right : k⟮a'⟯ ≤ _) (mem_adjoin_simple_self k a')
  have h1 : ∀ m : ℕ, 0 < m → ∀ h ∈ K, normValuation Ω a' ^ m ≠ normValuation Ω h := fun m hm f hf e => by
    have hun : normValuation Ω a' = D.Y.ru := by ext; simpa using norm_gaussVariable D
    exact D.Y.indep m hm f hf (by rw [← hun]; exact e)
  obtain ⟨x0, hx0, hx0i⟩ := exists_multiplicativelyIndependentValues_norm_lt_one hK.1
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hyL, hy⟩ := exists_multiplicativelyIndependentValues_norm_lt_one hL
    refine card_le_of_logValue_mem_span (Fin.cons a' x0) hy fun j => ?_
    obtain ⟨h, hK', h0, n, hv⟩ := exists_valuation_eq_mul_zpow_of_mem_sup hG (hyL j).1 (hy.1 j)
    rw [logValue_eq_add_mul_of_valuation_eq h0 ha hv]
    refine add_mem (Submodule.span_mono ?_ (logValue_mem_span_of_multiplicativelyIndependentValues hK.1 rfl (fun i => (hx0 i).1) hx0i hK' h0)) ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp⟩
    · have hmem : logValue (normValuation Ω) a' ∈ Submodule.span ℚ
          (Set.range fun i => logValue (normValuation Ω) ((Fin.cons a' x0 : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1) → Ω) i)) :=
        Submodule.subset_span ⟨0, by simp⟩
      rw [← zsmul_eq_mul]; exact zsmul_mem hmem n
  · exact le_rationalRank_of_multiplicativelyIndependentValues hL (x := Fin.cons a' x0)
      (fun i => Fin.cases (by simpa using haL) (fun j => by simpa using hKL (hx0 j).1) i)
      (multiplicativelyIndependentValues_cons ha (fun i => (hx0 i).1) hx0i h1)

theorem trdeg_adjoinOverGround_embedding_fieldRange (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) [Desingularization.LogResolution.IsPerfectPrimeField k] :
    Algebra.trdeg (movedGround κg D.Y.Q) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange) = Algebra.trdeg κg (adjoinOverGround κg K) + 1 := by
  rw [trdeg_adjoinOverGround_movedGround (isSmallFiniteTypeOverGround_adjoinTuple hK.1 ![D.Y.u]) D.Y.Q, adjoinTuple_single_eq_sup_adjoin]
  exact trdeg_adjoinOverGround_sup_transcendental hK.1 (transcendental_gaussVariable D)

theorem isValuedFunctionFieldOverGround_embedding_fieldRange [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    IsValuedFunctionFieldOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange :=
  ⟨isSmallFiniteTypeOverGround_embedding_fieldRange D hK.1, D.Y.u, gaussVariable_mem_embedding_fieldRange D, gaussVariable_ne_zero D, by rw [norm_gaussVariable D]; exact_mod_cast D.Y.ru_lt⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall

end GaussVariableTranscendence

section NearnessTransitivity

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_sub_le_of_le_on_centerSubring (C : ValuationChart (normValuation Ω) K) (A B : K →ₐ[k] Ω) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ b : centerSubring C, ‖B (b : K) - A (b : K)‖ ≤ θ * ‖A (b : K)‖) : ∀ f : K, ‖B f - A f‖ ≤ θ * ‖A f‖ := by
  have := isFractionRing_centerSubring C
  intro f
  obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := centerSubring C) f
  have hb₂0 : (b₂ : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb₂ (Subtype.ext h0)
  change ‖B ((b₁ : K) / (b₂ : K)) - A ((b₁ : K) / (b₂ : K))‖ ≤ θ * ‖A ((b₁ : K) / (b₂ : K))‖
  rw [map_div₀, map_div₀]
  set a₁ := A (b₁ : K)
  set a₂ := A (b₂ : K)
  set β₁ := B (b₁ : K)
  set β₂ := B (b₂ : K)
  have ha₂ : a₂ ≠ 0 := (map_ne_zero _).2 hb₂0
  have hβ₂ : β₂ ≠ 0 := (map_ne_zero _).2 hb₂0
  have h1 := h b₁
  have h2 := h b₂
  have ha₂p : 0 < ‖a₂‖ := norm_pos_iff.2 ha₂
  have hn : ‖β₂‖ = ‖a₂‖ := norm_eq_of_norm_sub_lt (lt_of_le_of_lt h2 (by nlinarith))
  have e : β₁ / β₂ - a₁ / a₂ = ((β₁ - a₁) * a₂ - a₁ * (β₂ - a₂)) / (β₂ * a₂) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, hn, norm_div]
  rw [div_le_iff₀ (by positivity)]
  have h3 : ‖(β₁ - a₁) * a₂ - a₁ * (β₂ - a₂)‖ ≤ θ * ‖a₁‖ * ‖a₂‖ := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [norm_neg, norm_mul]
      calc ‖a₁‖ * ‖β₂ - a₂‖ ≤ ‖a₁‖ * (θ * ‖a₂‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = θ * ‖a₁‖ * ‖a₂‖ := by ring
  calc _ ≤ θ * ‖a₁‖ * ‖a₂‖ := h3
    _ = θ * (‖a₁‖ / ‖a₂‖) * (‖a₂‖ * ‖a₂‖) := by field_simp

theorem isNear_trans {P Q R : K →ₐ[k] Ω} (h1 : IsNear P Q) (h2 : IsNear Q R) : IsNear P R := by
  obtain ⟨θ₁, hθ₁, h1⟩ := h1
  obtain ⟨θ₂, hθ₂, h2⟩ := h2
  refine ⟨max θ₁ θ₂, max_lt hθ₁ hθ₂, fun f => ?_⟩
  have hQ : ‖Q f‖ = ‖P f‖ := by
    by_cases hf : P f = 0
    · have := h1 f
      rw [hf, norm_zero, mul_zero, sub_zero] at this
      rw [hf, norm_zero]
      exact le_antisymm this (norm_nonneg _)
    · exact norm_eq_of_norm_sub_lt (lt_of_le_of_lt (h1 f) (by
        have := norm_pos_iff.2 hf
        nlinarith [le_max_left θ₁ θ₂]))
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [← hQ] at *
    exact (h2 f).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (h1 f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end PushedPoint
end Desingularization.LogResolution.PushedBall

end NearnessTransitivity

section DominantConstantTerm

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem hasSum_eval_zero {e : ℕ} (c : (Fin e →₀ ℕ) → Ω) :
    HasSum (fun d => c d * ∏ i, (0 : Fin e → Ω) i ^ d i) (c 0) := by
  have : (fun d => c d * ∏ i, (0 : Fin e → Ω) i ^ d i) = fun d => if d = 0 then c 0 else 0 := by
    funext d
    split_ifs with hd
    · subst hd; simp
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero]
  rw [this]
  exact hasSum_ite_eq 0 (c 0)

theorem isNear_act_zero_of_dominant_constant_term (D : PushedPointData X L) (hdom : ∀ b : centerSubring X.C₃, ∃ c : (Fin X.e →₀ ℕ) → Ω,
      (∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, s i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) s) b)) ∧
      ∀ d, ‖c d‖ * (radius D : ℝ) ^ d.degree ≤ ‖c 0‖)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖ ≤ 1) : IsNear (X.Θ.act K.val 0) (X.Θ.act K.val s) := by
  have hru0 : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have hru1 : (D.Y.ru : ℝ) < 1 := by exact_mod_cast D.Y.ru_lt
  refine ⟨D.Y.ru, hru1, norm_sub_le_of_le_on_centerSubring X.C₃ _ _ hru0.le hru1 fun b => ?_⟩
  obtain ⟨c, hc, hd⟩ := hdom b
  have hν : ‖((X.ν₄ : K) : Ω)‖ = (radius D : ℝ) * D.Y.ru := by
    simp only [radius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm]; field_simp
  have hνs : ∀ i, ‖((X.ν₄ : K) : Ω) * s i‖ ≤ 1 := fun i => by
    rw [norm_mul]
    have := nnnorm_fourthScale_lt_gaussRadius D
    have h1 : ‖((X.ν₄ : K) : Ω)‖ ≤ 1 := by
      have : ‖((X.ν₄ : K) : Ω)‖ < D.Y.ru := by exact_mod_cast this
      linarith
    nlinarith [hs i, norm_nonneg ((X.ν₄ : K) : Ω), norm_nonneg (s i)]
  have hact : X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) =
      restrictPoint (X.Θ.act K.val s) (centerSubring X.C₃) := X.h₄.act K.val s (fun f => rfl) hs
  have h1 := hc _ hνs
  rw [hact] at h1
  have h0 := hasSum_eval_zero c
  have h0' := hc 0 (by simp)
  rw [fourthPointMap_evalPoint_zero] at h0'
  have e0 : X.Θ.act K.val 0 (b : K) = c 0 := h0'.unique h0
  have hsub := h1.sub h0
  change ‖X.Θ.act K.val s (b : K) - X.Θ.act K.val 0 (b : K)‖ ≤ _
  rw [show X.Θ.act K.val s (b : K) = restrictPoint (X.Θ.act K.val s) (centerSubring X.C₃) b from rfl, e0, ← hsub.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun d => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp; positivity
  · simp only [show ∏ i, (0 : Fin X.e → Ω) i ^ d i = 0 from by
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd0 (Finsupp.ext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi]), mul_zero, sub_zero]
    have hdeg : 1 ≤ d.degree := by
      by_contra h
      push Not at h
      exact hd0 ((Finsupp.degree_eq_zero_iff d).1 (by omega))
    rw [norm_mul, norm_prod]
    have hp : ∏ i, ‖(((X.ν₄ : K) : Ω) * s i) ^ d i‖ ≤ ((radius D : ℝ) * D.Y.ru) ^ d.degree := by
      rw [← prod_pow_eq_pow_degree]
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow, ← hν]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hs i)
    calc ‖c d‖ * ∏ i, ‖(((X.ν₄ : K) : Ω) * s i) ^ d i‖ ≤ ‖c d‖ * ((radius D : ℝ) * D.Y.ru) ^ d.degree :=
          mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (‖c d‖ * (radius D : ℝ) ^ d.degree) * (D.Y.ru : ℝ) ^ d.degree := by ring
      _ ≤ ‖c 0‖ * (D.Y.ru : ℝ) ^ 1 :=
          mul_le_mul (hd d) (pow_le_pow_of_le_one hru0.le hru1.le hdeg) (by positivity) (norm_nonneg _)
      _ = D.Y.ru * ‖c 0‖ := by ring

theorem exists_baseEmbedding_dominant_index_ne_zero [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) :
    ∃ b : centerSubring X.C₃, ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧
      HasSum (fun d => c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) (D.Q₀ (b : K)) ∧
      ∃ d₀, d₀ ≠ 0 ∧ c d₀ ≠ 0 ∧ ‖D.Q₀ (b : K)‖ = ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree ∧
        ∀ d, ‖c d‖ * (radius D : ℝ) ^ d.degree ≤ ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree := by
  by_contra H
  have hdom : ∀ b : centerSubring X.C₃, ∃ c : (Fin X.e →₀ ℕ) → Ω,
      (∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, s i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) s) b)) ∧
      ∀ d, ‖c d‖ * (radius D : ℝ) ^ d.degree ≤ ‖c 0‖ := by
    intro b
    obtain ⟨c, hc1, hc2, hc3, hc4, hs, d₀, h1, h2⟩ := exists_hasSum_baseEmbedding_dominant_term hT hG hL D b
    refine ⟨c, hc4, fun d => ?_⟩
    by_cases hd : d₀ = 0
    · subst hd; simpa using h2 d
    · by_cases hc : c d₀ = 0
      · have := h2 d; rw [hc, norm_zero, zero_mul] at this; exact this.trans (norm_nonneg _)
      · exact absurd ⟨b, c, hc1, hc2, hc3, hs, d₀, hd, hc, h1, h2⟩ H
  obtain ⟨s, hs1, hs2⟩ := X.notNull
  exact hs2 (isNear_trans (X.zero K.val (fun f => rfl)) (isNear_act_zero_of_dominant_constant_term D hdom s hs1))

end PushedPoint
end Desingularization.LogResolution.PushedBall

end DominantConstantTerm
