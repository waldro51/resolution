module

public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOverNormIdentity
public import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension

@[expose] public section

section ResidueTranscendenceDegree

section PrincipalUnitNorms

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem norm_eq_one_of_norm_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  rw [norm_eq_of_norm_sub_lt (b := 1) (by simpa using ha), norm_one]

theorem norm_mul_sub_one_lt_one {a b : Ω} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
  rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one ha, one_mul]
  exact hb

theorem norm_inv_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have h0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  rw [show a⁻¹ - 1 = -(a - 1) / a by field_simp; ring, norm_div, norm_neg, norm_eq_one_of_norm_sub_one_lt_one ha, div_one]
  exact ha

theorem norm_pow_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) (m : ℕ) : ‖a ^ m - 1‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih ha

theorem norm_zpow_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) (m : ℤ) : ‖a ^ m - 1‖ < 1 := by
  rcases m with m | m
  · simpa using norm_pow_sub_one_lt_one ha m
  · rw [zpow_negSucc]; exact norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one ha _)

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) {f : ι → Ω} (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖∏ i ∈ s, f i - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact norm_mul_sub_one_lt_one (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem norm_pow_sub_pow_lt_one {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) (m : ℕ) : ‖a ^ m - b ^ m‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a ^ (m + 1) - b ^ (m + 1) = (a ^ m - b ^ m) * a + b ^ m * (a - b) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖a ^ m - b ^ m‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact ih
    · rw [norm_mul, norm_pow]
      calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hab

theorem gaussRadius_pow_ne_norm (D : PushedPointData X L) {j : ℕ} (hj : 0 < j) {h : Ω} (hh : h ∈ K) : (D.Y.ru : ℝ) ^ j ≠ ‖h‖ := by
  intro e
  apply D.Y.indep j hj h hh
  apply NNReal.eq
  simpa using e

theorem aeval_mem_of_forall_mem {m : ℕ} {W : Fin m → Ω} (hW : ∀ i, W i ∈ K) (P : MvPolynomial (Fin m) k) :
    aeval W P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact K.algebraMap_mem c
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hW i)

end PushedPoint
end Desingularization.LogResolution.PushedBall

end PrincipalUnitNorms

section ScaledParams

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

theorem isGaussTuple_scaledParams (D : PushedPointData X L) : IsGaussTuple (normValuation Ω) K.val D.Y.s' (fun _ => 1) := by
  have hinj : Function.Injective (fun i : Fin X.e => Fin.natAdd 1 (Fin.castAdd X.e i)) :=
    fun i j h => Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h)
  have h1 := isGaussTuple_comp_of_injective D.hgauss hinj
  have e1 : (Fin.append ![D.Y.u] (Fin.append D.Y.s' D.Y.c) ∘ fun i : Fin X.e => Fin.natAdd 1 (Fin.castAdd X.e i)) =
      D.Y.s' := by funext i; simp
  have e2 : (Fin.append ![D.Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0) ∘ fun i : Fin X.e => Fin.natAdd 1 (Fin.castAdd X.e i)) =
      fun _ => 1 := by funext i; simp
  rw [e1, e2] at h1
  exact isGaussTuple_mono (le_of_pushedPointData D) h1

theorem norm_scaledParams (D : PushedPointData X L) (i : Fin X.e) : ‖D.Y.s' i‖ = 1 := by
  have := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_scaledParams D)).1 i; simpa using this

theorem eq_of_norm_mul_radius_pow_eq (D : PushedPointData X L) {c₁ c₂ : Ω} (h₁ : c₁ ∈ closure (K : Set Ω)) (h₂ : c₂ ∈ closure (K : Set Ω))
    (h₁0 : c₁ ≠ 0) (h₂0 : c₂ ≠ 0) {n₁ n₂ : ℕ}
    (heq : ‖c₁‖ * (radius D : ℝ) ^ n₁ = ‖c₂‖ * (radius D : ℝ) ^ n₂) : n₁ = n₂ := by
  obtain ⟨g₁, hg₁K, hg₁⟩ := exists_mem_norm_eq_of_mem_closure h₁ h₁0
  obtain ⟨g₂, hg₂K, hg₂⟩ := exists_mem_norm_eq_of_mem_closure h₂ h₂0
  have hν0 : ((X.ν₄ : K) : Ω) ≠ 0 := fourthScale_ne_zero X
  have hru : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have hrad : (radius D : ℝ) = ‖((X.ν₄ : K) : Ω)‖ / D.Y.ru := by
    simp only [radius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm]; ring
  rw [hrad, div_pow, div_pow] at heq
  have hA : 0 < ‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₁ := mul_pos (norm_pos_iff.2 h₁0) (pow_pos (norm_pos_iff.2 hν0) _)
  have hB : 0 < ‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₂ := mul_pos (norm_pos_iff.2 h₂0) (pow_pos (norm_pos_iff.2 hν0) _)
  have key : ‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₁ * (D.Y.ru : ℝ) ^ n₂ =
      ‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₂ * (D.Y.ru : ℝ) ^ n₁ := by
    field_simp at heq; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨j, rfl⟩ : ∃ j, n₂ = n₁ + (j + 1) := ⟨n₂ - n₁ - 1, by omega⟩
    apply gaussRadius_pow_ne_norm D (Nat.succ_pos j) (div_mem (mul_mem hg₂K (pow_mem (X.ν₄ : K).2 (n₁ + (j + 1))))
      (mul_mem hg₁K (pow_mem (X.ν₄ : K).2 n₁)))
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hg₁, hg₂, eq_div_iff hA.ne']
    have hp : (D.Y.ru : ℝ) ^ n₁ ≠ 0 := (pow_pos hru _).ne'
    have k2 : (‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₁ * (D.Y.ru : ℝ) ^ (j + 1)) * (D.Y.ru : ℝ) ^ n₁ =
        (‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ (n₁ + (j + 1))) * (D.Y.ru : ℝ) ^ n₁ := by
      rw [← key, pow_add]; ring
    have k3 := mul_right_cancel₀ hp k2
    rw [← k3, Nat.succ_eq_add_one]; ring
  · obtain ⟨j, rfl⟩ : ∃ j, n₁ = n₂ + (j + 1) := ⟨n₁ - n₂ - 1, by omega⟩
    apply gaussRadius_pow_ne_norm D (Nat.succ_pos j) (div_mem (mul_mem hg₁K (pow_mem (X.ν₄ : K).2 (n₂ + (j + 1))))
      (mul_mem hg₂K (pow_mem (X.ν₄ : K).2 n₂)))
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hg₁, hg₂, eq_div_iff hB.ne']
    have hp : (D.Y.ru : ℝ) ^ n₂ ≠ 0 := (pow_pos hru _).ne'
    have k2 : (‖c₂‖ * ‖((X.ν₄ : K) : Ω)‖ ^ n₂ * (D.Y.ru : ℝ) ^ (j + 1)) * (D.Y.ru : ℝ) ^ n₂ =
        (‖c₁‖ * ‖((X.ν₄ : K) : Ω)‖ ^ (n₂ + (j + 1))) * (D.Y.ru : ℝ) ^ n₂ := by
      rw [key, pow_add]; ring
    have k3 := mul_right_cancel₀ hp k2
    rw [← k3, Nat.succ_eq_add_one]; ring

end PushedPoint
end Desingularization.LogResolution.PushedBall

end ScaledParams

section HomogeneousResidue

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

theorem prod_mul_pow_eq_pow_degree_mul_prod {e : ℕ} (x : Ω) (t : Fin e → Ω) (d : Fin e →₀ ℕ) :
    ∏ i, (x * t i) ^ d i = x ^ d.degree * ∏ i, t i ^ d i := by
  rw [Finset.prod_congr rfl fun i _ => mul_pow x (t i) (d i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]

theorem exists_homogeneous_residue_eq_baseEmbedding_mul_pow [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) :
    ∃ (b : centerSubring X.C₃) (γ : Ω) (m₀ : ℕ) (H : MvPolynomial (Fin X.e) Ω),
      0 < m₀ ∧ γ ≠ 0 ∧ γ ∈ closureSubfield K ∧ (∃ h ∈ K, ‖h‖ = ‖γ‖) ∧ H.IsHomogeneous m₀ ∧ CoeffsMemClosure K H ∧
      ‖eval D.Y.s' H‖ = 1 ∧ ‖D.Q₀ (b : K) * D.Y.u ^ m₀ / γ‖ = 1 ∧
      ‖D.Q₀ (b : K) * D.Y.u ^ m₀ / γ - eval D.Y.s' H‖ < 1 := by
  classical
  obtain ⟨b, c, hc1, hc2, hc3, hs, d₀, hd₀, hcd₀, hM, hdom⟩ := exists_baseEmbedding_dominant_index_ne_zero hT hG hL D
  have hr0 : (0 : ℝ) < radius D := by exact_mod_cast radius_pos D
  have hr1 : (radius D : ℝ) ≤ 1 := by exact_mod_cast radius_le_one D
  have hm₀ : 0 < d₀.degree := Nat.pos_of_ne_zero fun h => hd₀ ((Finsupp.degree_eq_zero_iff d₀).1 h)
  have hMpos : 0 < ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree := mul_pos (norm_pos_iff.2 hcd₀) (pow_pos hr0 _)
  have hSfin : {d | ‖c d‖ * (radius D : ℝ) ^ d.degree = ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree}.Finite := by
    have h1 := Filter.eventually_cofinite.1 (hc2 (Metric.ball_mem_nhds 0 hMpos))
    refine h1.subset fun d hd => ?_
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, not_lt]
    have : ‖c d‖ * (radius D : ℝ) ^ d.degree ≤ ‖c d‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0.le hr1)
    rw [← hd]; exact this
  set Sf := hSfin.toFinset with hSfdef
  have hmemS : ∀ d, d ∈ Sf ↔ ‖c d‖ * (radius D : ℝ) ^ d.degree = ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree :=
    fun d => Set.Finite.mem_toFinset _
  have hcne : ∀ d ∈ Sf, c d ≠ 0 := fun d hd h0 => by
    rw [hmemS, h0, norm_zero, zero_mul] at hd; exact hMpos.ne hd
  have hdegS : ∀ d ∈ Sf, d.degree = d₀.degree := fun d hd =>
    eq_of_norm_mul_radius_pow_eq D (hc3 d) (hc3 d₀) (hcne d hd) hcd₀ ((hmemS d).1 hd)
  have hnormS : ∀ d ∈ Sf, ‖c d‖ = ‖c d₀‖ := fun d hd => by
    have h := (hmemS d).1 hd; rw [hdegS d hd] at h
    exact mul_right_cancel₀ (pow_pos hr0 _).ne' h
  have hd₀S : d₀ ∈ Sf := (hmemS d₀).2 rfl
  have hν0 : ((X.ν₄ : K) : Ω) ≠ 0 := fourthScale_ne_zero X
  have hνS : ((X.ν₄ : K) : Ω) ∈ closureSubfield K := mem_closureSubfield_of_mem (X.ν₄ : K).2
  have hγ0 : c d₀ * ((X.ν₄ : K) : Ω) ^ d₀.degree ≠ 0 := mul_ne_zero hcd₀ (pow_ne_zero _ hν0)
  have hγS : c d₀ * ((X.ν₄ : K) : Ω) ^ d₀.degree ∈ closureSubfield K := mul_mem (hc3 d₀) (pow_mem hνS _)
  set γ : Ω := c d₀ * ((X.ν₄ : K) : Ω) ^ d₀.degree with hγdef
  have hγK : ∃ h ∈ K, ‖h‖ = ‖γ‖ := by
    obtain ⟨g, hgK, hg⟩ := exists_mem_norm_eq_of_mem_closure (hc3 d₀) hcd₀
    exact ⟨g * ((X.ν₄ : K) : Ω) ^ d₀.degree, mul_mem hgK (pow_mem (X.ν₄ : K).2 _),
      by rw [norm_mul, norm_mul, hg]⟩
  let e : (Fin X.e →₀ ℕ) → Ω := fun d => c d * ((X.ν₄ : K) : Ω) ^ d₀.degree / γ
  let H : MvPolynomial (Fin X.e) Ω := ∑ d ∈ Sf, monomial d (e d)
  have hHc : ∀ d, H.coeff d = if d ∈ Sf then e d else 0 := fun d => by
    simp only [H, coeff_sum, coeff_monomial]; rw [Finset.sum_ite_eq' Sf d]
  have heS : ∀ d ∈ Sf, ‖e d‖ = 1 := fun d hd => by
    simp only [e, hγdef, norm_div, norm_mul, norm_pow, hnormS d hd]
    exact div_self (by rw [← norm_pow, ← norm_mul]; exact norm_ne_zero_iff.2 hγ0)
  have he0 : e d₀ = 1 := div_self hγ0
  have hHhom : H.IsHomogeneous d₀.degree :=
    IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (hdegS d hd)
  have hHS : CoeffsMemClosure K H := CoeffsMemClosure.sum _ fun d _ => CoeffsMemClosure.monomial (div_mem (mul_mem (hc3 d) (pow_mem hνS _)) hγS) d
  have hs'G : IsGaussTupleOver (K.toSubfield : Set Ω) D.Y.s' 1 := by simpa using isGaussTupleOver_of_isGaussTuple (isGaussTuple_scaledParams D)
  have hs1 : ∀ i, ‖D.Y.s' i‖ ≤ 1 := fun i => (norm_scaledParams D i).le
  have hHn : ‖eval D.Y.s' H‖ = 1 := by
    apply le_antisymm
    · by_cases hH0 : H = 0
      · rw [hH0, map_zero, norm_zero]; exact zero_le_one
      · obtain ⟨d, -, hle⟩ := exists_norm_eval_le_norm_coeff hs1 H hH0
        rw [hHc] at hle
        split_ifs at hle with h
        · exact hle.trans (heS d h).le
        · exact hle.trans (by rw [norm_zero]; exact zero_le_one)
    · have := norm_coeff_le_norm_eval_of_isGaussTupleOver hG hs'G hs1 H hHS d₀
      rwa [hHc, if_pos hd₀S, he0, norm_one] at this
  have hun : ‖D.Y.u‖ = D.Y.ru := norm_gaussVariable D
  have hru : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have hMγ : ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree * (D.Y.ru : ℝ) ^ d₀.degree = ‖γ‖ := by
    rw [hγdef, norm_mul, norm_pow, mul_assoc, ← mul_pow]
    congr 2
    simp only [radius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm]
    field_simp
  have hγn : 0 < ‖γ‖ := norm_pos_iff.2 hγ0
  have hy : ‖D.Q₀ (b : K) * D.Y.u ^ d₀.degree / γ‖ = 1 := by
    rw [norm_div, norm_mul, norm_pow, hM, hun, hMγ, div_self hγn.ne']
  let g : (Fin X.e →₀ ℕ) → Ω := fun d => if d ∈ Sf then 0 else c d
  have hfin0 : HasSum (fun d => if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0)
      (∑ d ∈ Sf, if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0) :=
    hasSum_sum_of_ne_finset_zero (fun d hd => if_neg hd)
  have hfin : HasSum (fun d => if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0)
      (∑ d ∈ Sf, c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) := by
    rwa [Finset.sum_congr rfl fun d hd => if_pos hd] at hfin0
  have hT := hs.sub hfin
  have hgf : (fun d => c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i -
      if d ∈ Sf then c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i else 0) =
      fun d => g d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i := by
    funext d; simp only [g]; split_ifs <;> ring
  rw [hgf] at hT
  have hσn : ∀ i, ‖((X.ν₄ : K) : Ω) * D.τ i‖ = radius D := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_fourthScale_mul_tau D)).1
  have hgt : Tendsto g cofinite (𝓝 0) := by
    refine squeeze_zero_norm (fun d => ?_) (by simpa using hc2.norm)
    simp only [g]; split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have hgc : ∀ d, g d ∈ closure (K.toSubfield : Set Ω) := fun d => by
    simp only [g]; split_ifs
    · exact subset_closure K.zero_mem
    · exact hc3 d
  obtain ⟨d₁, h1, -⟩ := hG Ω K.toSubfield X.e _ (radius D) hr0 hr1 (isGaussTupleOver_of_isGaussTuple (isGaussTuple_fourthScale_mul_tau D))
    (fun i => (hσn i).le) g hgt hgc
  rw [hT.tsum_eq] at h1
  have hTlt : ‖D.Q₀ (b : K) - ∑ d ∈ Sf, c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i‖ <
      ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree := by
    rw [h1]
    by_cases hd1 : d₁ ∈ Sf
    · simp only [g, if_pos hd1, norm_zero, zero_mul]; exact hMpos
    · simp only [g, if_neg hd1]
      exact lt_of_le_of_ne (hdom d₁) (fun h => hd1 ((hmemS d₁).2 h))
  have hsum : eval D.Y.s' H = ∑ d ∈ Sf, c d * (∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) * D.Y.u ^ d₀.degree / γ := by
    simp only [H, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hs' : ∀ i, D.Y.s' i = D.Y.u * D.τ i := D.hs'
    simp only [hs']
    rw [prod_mul_pow_eq_pow_degree_mul_prod, prod_mul_pow_eq_pow_degree_mul_prod, hdegS d hd]
    simp only [e]
    field_simp
  have hyy : D.Q₀ (b : K) * D.Y.u ^ d₀.degree / γ - eval D.Y.s' H =
      (D.Q₀ (b : K) - ∑ d ∈ Sf, c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) * D.Y.u ^ d₀.degree / γ := by
    rw [hsum, sub_mul, sub_div, Finset.sum_mul, Finset.sum_div]
  refine ⟨b, γ, d₀.degree, H, hm₀, hγ0, hγS, hγK, hHhom, hHS, hHn, hy, ?_⟩
  rw [hyy, norm_div, norm_mul, norm_pow, hun, div_lt_one hγn, ← hMγ]
  exact mul_lt_mul_of_pos_right hTlt (pow_pos hru _)

end PushedPoint
end Desingularization.LogResolution.PushedBall

end HomogeneousResidue

section ResidueInFieldRange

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

theorem exists_mem_fieldRange_residue_eq_mul_eval_pow [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    ∃ (ζ κ : Ω) (Nn m₀ : ℕ) (H : MvPolynomial (Fin X.e) Ω), ζ ∈ D.Y.Q.fieldRange ∧ ‖ζ‖ ≤ 1 ∧
      κ ∈ closureSubfield K ∧ ‖κ‖ = 1 ∧ 0 < Nn ∧ 0 < m₀ ∧ H.IsHomogeneous m₀ ∧ CoeffsMemClosure K H ∧ ‖eval D.Y.s' H‖ = 1 ∧
      ‖ζ - κ * (eval D.Y.s' H) ^ Nn‖ < 1 := by
  obtain ⟨b, γ, m₀, H, hm₀, hγ0, hγS, ⟨h₀, hh₀K, hh₀⟩, hHhom, hHS, hHn, hy, hyy⟩ := exists_homogeneous_residue_eq_baseEmbedding_mul_pow hT hG hL D
  have hxK : ∀ i, X.C₃.x i ∈ K := fun i => mem_of_mem_centerRing X.C₃ (X.C₃.x_mem i).1
  let x : Fin X.C₃.r → K := fun i => ⟨X.C₃.x i, hxK i⟩
  have hx : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) x := (multiplicativelyIndependentValues_restrict_iff x).2 X.C₃.valIndep
  have hmax : ∀ y : Fin (X.C₃.r + 1) → K, ¬ Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) K) y := fun y hy' => by
    have := le_rationalRank_of_multiplicativelyIndependentValues hK.1 (x := fun i => (y i : Ω)) (fun i => (y i).2) ((multiplicativelyIndependentValues_restrict_iff y).1 hy')
    rw [← X.C₃.r_eq] at this
    omega
  have hh₀0 : (⟨h₀, hh₀K⟩ : K) ≠ 0 := fun h => by
    have : h₀ = 0 := congrArg Subtype.val h
    rw [this, norm_zero] at hh₀
    exact (norm_pos_iff.2 hγ0).ne hh₀
  obtain ⟨Nn, α, hN, hα⟩ := exists_pow_nnnorm_eq_prod_of_maximal hx hmax ⟨h₀, hh₀K⟩ hh₀0
  let XαK : K := ∏ i, x i ^ α i
  have hXα : (XαK : Ω) = ∏ i, X.C₃.x i ^ α i := by
    show K.val XαK = _
    simp only [XαK, map_prod, map_zpow₀]
    rfl
  have hXα0 : (XαK : Ω) ≠ 0 := by
    rw [hXα]
    exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (X.C₃.valIndep.1 i)
  have hXαn : ‖(XαK : Ω)‖ = ‖γ‖ ^ Nn := by
    have h1 := congrArg (fun z : ℝ≥0 => (z : ℝ)) hα
    simp only [NNReal.coe_pow, coe_nnnorm, NNReal.coe_prod, NNReal.coe_zpow] at h1
    rw [hXα, norm_prod]
    simp only [norm_zpow]
    rw [← h1, hh₀]
  choose hxi ε hε heq using fun i => exists_baseEmbedding_monomialCoords_eq_mul D i
  have hQX : D.Q₀ XαK = (XαK : Ω) * ∏ i, ε i ^ α i := by
    simp only [XαK, map_prod, map_zpow₀]
    rw [hXα, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow, ← heq i]
  have hE : ‖(∏ i, ε i ^ α i) - 1‖ < 1 := norm_prod_sub_one_lt_one _ fun i _ => norm_zpow_sub_one_lt_one (hε i) _
  have hE0 : (∏ i, ε i ^ α i) ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one] at hE
    exact lt_irrefl _ hE
  set E := ∏ i, ε i ^ α i with hEdef
  set y := D.Q₀ (b : K) * D.Y.u ^ m₀ / γ with hydef
  set y₀ := eval D.Y.s' H with hy₀def
  set κ := γ ^ Nn / (XαK : Ω) with hκdef
  have hκS : κ ∈ closureSubfield K := div_mem (pow_mem hγS _) (mem_closureSubfield_of_mem XαK.2)
  have hκn : ‖κ‖ = 1 := by
    rw [hκdef, norm_div, norm_pow, hXαn, div_self (pow_pos (norm_pos_iff.2 hγ0) _).ne']
  set ζ := (D.Q₀ (b : K) * D.Y.u ^ m₀) ^ Nn / D.Q₀ XαK with hζdef
  have hζe : ζ = κ * y ^ Nn * E⁻¹ := by
    rw [hζdef, hQX, hκdef, hydef]
    field_simp
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hγ0)]
  have hζF : ζ ∈ D.Y.Q.fieldRange :=
    div_mem (pow_mem (mul_mem (baseEmbedding_mem_embedding_fieldRange D _) (pow_mem (gaussVariable_mem_embedding_fieldRange D) _)) _) (baseEmbedding_mem_embedding_fieldRange D _)
  have hEi : ‖E⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hE
  have hEin : ‖E⁻¹‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one hEi
  have hζn : ‖ζ‖ ≤ 1 := by
    rw [hζe, norm_mul, norm_mul, norm_pow, hκn, hy, hEin]
    simp
  have hclose : ‖ζ - κ * y₀ ^ Nn‖ < 1 := by
    rw [hζe, show κ * y ^ Nn * E⁻¹ - κ * y₀ ^ Nn = κ * (y ^ Nn * (E⁻¹ - 1) + (y ^ Nn - y₀ ^ Nn)) by ring,
      norm_mul, hκn, one_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow, hy, one_pow, one_mul]
      exact hEi
    · exact norm_pow_sub_pow_lt_one hy.le hHn.le hyy Nn
  exact ⟨ζ, κ, Nn, m₀, H, hζF, hζn, hκS, hκn, hN, hm₀, hHhom, hHS, hHn, hclose⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall

end ResidueInFieldRange

section ResidueTranscendenceDegree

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

omit [Algebra k Ω] in
theorem norm_eval₂_sub_lt_one {A : Type u} [CommRing A] (φ φ' : A →+* Ω) (h1 : ∀ c, ‖φ c‖ ≤ 1) (h2 : ∀ c, ‖φ' c‖ ≤ 1)
    (h3 : ∀ c, ‖φ c - φ' c‖ < 1) {m : ℕ} {x x' : Fin m → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hx' : ∀ i, ‖x' i‖ ≤ 1) (hxx : ∀ i, ‖x i - x' i‖ < 1) (P : MvPolynomial (Fin m) A) :
    ‖eval₂ φ x P‖ ≤ 1 ∧ ‖eval₂ φ' x' P‖ ≤ 1 ∧ ‖eval₂ φ x P - eval₂ φ' x' P‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C]; exact ⟨h1 c, h2 c, h3 c⟩
  | add P Q hP hQ =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.1 hQ.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.2.1 hQ.2.1), ?_⟩
    rw [show eval₂ φ x P + eval₂ φ x Q - (eval₂ φ' x' P + eval₂ φ' x' Q) =
      (eval₂ φ x P - eval₂ φ' x' P) + (eval₂ φ x Q - eval₂ φ' x' Q) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [eval₂_mul, eval₂_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hP.1 (norm_nonneg _) (hx i),
      by rw [norm_mul]; exact mul_le_one₀ hP.2.1 (norm_nonneg _) (hx' i), ?_⟩
    rw [show eval₂ φ x P * x i - eval₂ φ' x' P * x' i =
      (eval₂ φ x P - eval₂ φ' x' P) * x i + eval₂ φ' x' P * (x i - x' i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖eval₂ φ x P - eval₂ φ' x' P‖ * 1 := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hP.2.2
    · rw [norm_mul]
      calc _ ≤ 1 * ‖x i - x' i‖ := mul_le_mul_of_nonneg_right hP.2.1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hxx i

theorem residueTrdeg_add_one_le_fieldRange [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    Desingularization.residueTrdeg κg (Desingularization.restrict (normValuation Ω) (adjoinOverGround κg K)) + 1 ≤
      Desingularization.residueTrdeg (movedGround κg D.Y.Q) (Desingularization.restrict (normValuation Ω) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange)) := by
  have hQF := isSmallFiniteTypeOverGround_embedding_fieldRange D hK.1
  have hκu : ∀ c ∈ κg, c ∈ adjoinTuple K ![D.Y.u] := (isSmallFiniteTypeOverGround_adjoinTuple hK.1 ![D.Y.u]).mem_of_mem_ground
  obtain ⟨W, hWR, hWi⟩ := exists_algebraicIndependentResidues_mem_centerRing hK.1 X.thirdChart_isCenterOfFiniteType
  generalize Desingularization.residueTrdeg κg (Desingularization.restrict (normValuation Ω) (adjoinOverGround κg K)) = s at W hWR hWi ⊢
  obtain ⟨ζ, κ, Nn, m₀, H, hζF, hζn, hκS, hκn, hN, hm₀, hHhom, hHS, hHn, hclose⟩ := exists_mem_fieldRange_residue_eq_mul_eval_pow hB hT hG hL D hK
  have hWK : ∀ l, W l ∈ K := fun l => mem_of_mem_centerRing X.C₃ (hWR l)
  let wb : Fin s → centerSubring X.C₃ := fun l => ⟨⟨W l, hWK l⟩, hWR l⟩
  let W' : Fin (s + 1) → Ω := Fin.cons ζ fun l => D.Q₀ (wb l : K)
  let x' : Fin (s + 1) → Ω := Fin.cons (κ * (eval D.Y.s' H) ^ Nn) W
  have hz1 : ‖κ * (eval D.Y.s' H) ^ Nn‖ = 1 := by rw [norm_mul, norm_pow, hκn, hHn]; simp
  have hW'1 : ∀ i, ‖W' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζn
    · simpa [W'] using (norm_baseEmbedding_sub_lt_one_and_le_one D (wb l)).2
  have hx'1 : ∀ i, ‖x' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [x', hz1]
    · simpa [x'] using norm_le_one_of_mem_centerRing X.C₃ (hWR l)
  have hcl : ∀ i, ‖W' i - x' i‖ < 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W', x'] using hclose
    · simpa [W', x'] using (norm_baseEmbedding_sub_lt_one_and_le_one D (wb l)).1
  have hres : Desingularization.AlgebraicIndependentResidues (movedGround κg D.Y.Q) (normValuation Ω) W' := by
    intro P₁ hP₁
    obtain ⟨P, rfl⟩ := map_surjective ((groundEquivMap D.Y.Q hκu).toRingHom) (groundEquivMap D.Y.Q hκu).surjective P₁
    have hP : P ≠ 0 := fun h => hP₁ (by rw [h, map_zero])
    have hPc : ‖aeval W' (map (groundEquivMap D.Y.Q hκu).toRingHom P) - aeval x' P‖ < 1 := by
      rw [aeval_def, eval₂_map, aeval_def]
      exact (norm_eval₂_sub_lt_one (A := κg) _ _ (fun c : κg => (norm_embedding_sub_lt_one_of_mem_ground D ⟨c, hκu c c.2⟩ c.2).2) (fun c : κg => hK.1.norm_le_one c c.2)
        (fun c : κg => (norm_embedding_sub_lt_one_of_mem_ground D ⟨c, hκu c c.2⟩ c.2).1) hW'1 hx'1 hcl P).2.2
    set F := finSuccEquiv κg s P with hFdef
    have hF0 : F ≠ 0 := fun h => hP ((finSuccEquiv κg s).injective (by rw [← hFdef, h, map_zero]))
    set G : Polynomial Ω := F.map ((aeval W : MvPolynomial (Fin s) κg →ₐ[κg] Ω) : MvPolynomial (Fin s) κg →+* Ω)
    have hx'P : aeval x' P = G.eval (κ * (eval D.Y.s' H) ^ Nn) := by
      rw [Polynomial.eval_map, ← aeval_cons_eq_eval₂_finSuccEquiv]
    have hres3 : ∀ Q : MvPolynomial (Fin s) κg, Q ≠ 0 → ‖aeval W Q‖ = 1 := fun Q hQ => by
      have := hWi Q hQ
      have h2 : ‖aeval W Q‖₊ = 1 := this
      rw [← coe_nnnorm, h2]; simp
    have hGc : ∀ j, G.coeff j = aeval W (F.coeff j) := fun j => by simp [G, Polynomial.coeff_map]
    have hGK : ∀ j, G.coeff j ∈ K := fun j => by
      rw [hGc]; exact (mem_adjoinOverGround_iff hK.1 _).1 (aeval_mem_of_forall_mem (K := adjoinOverGround κg K) (fun l => (mem_adjoinOverGround_iff hK.1 _).2 (hWK l)) _)
    have hG1 : ∀ j, G.coeff j ≠ 0 → ‖G.coeff j‖ = 1 := fun j hj => by
      rw [hGc] at hj ⊢
      refine hres3 _ fun h0 => hj (by rw [h0, map_zero])
    have hG0 : G ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ : ∃ j, F.coeff j ≠ 0 := by
        by_contra hc; push Not at hc; exact hF0 (Polynomial.ext hc)
      have := hres3 _ hj
      rw [← hGc, h0, Polynomial.coeff_zero, norm_zero] at this
      exact zero_ne_one this
    have hs'G : IsGaussTupleOver (K.toSubfield : Set Ω) D.Y.s' 1 := by simpa using isGaussTupleOver_of_isGaussTuple (isGaussTuple_scaledParams D)
    have hval := norm_eval_mul_eval_pow_eq_one_of_isGaussTupleOver hG hs'G (fun i => (norm_scaledParams D i).le) H hm₀ hHhom hHS hHn hκS hκn hN G hGK hG1 hG0
    rw [← hx'P] at hval
    have h1 : ‖aeval W' (map (groundEquivMap D.Y.Q hκu).toRingHom P)‖ = 1 := by
      rw [← hval]; exact norm_eq_of_norm_sub_lt (by rw [hval]; exact hPc)
    show ‖aeval W' (map (groundEquivMap D.Y.Q hκu).toRingHom P)‖₊ = 1
    ext; simpa using h1
  have hmem : ∀ i, W' i ∈ D.Y.Q.fieldRange := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζF
    · simpa [W'] using baseEmbedding_mem_embedding_fieldRange D (wb l : K)
  exact le_residueTrdeg (isTrivialOn_of_isSmallFiniteTypeOverGround hQF) (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround hQF)) (essFiniteType_adjoinOverGround hQF) (fun i => (mem_adjoinOverGround_iff hQF _).2 (hmem i)) hres

end PushedPoint
end Desingularization.LogResolution.PushedBall

end ResidueTranscendenceDegree

end ResidueTranscendenceDegree

open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace PushedPoint

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem exists_lt_one_norm_baseEmbedding_sub_le [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (D : PushedPointData X L) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ b : centerSubring X.C₃, ‖D.Q₀ (b : K) - ((b : K) : Ω)‖ ≤ ρ := by
  have hle : X.C₃.R ≤ K.toSubalgebra := fun f hf => mem_of_mem_centerRing X.C₃ hf
  let Q : X.C₃.R →ₐ[k] Ω := D.Q₀.comp (Subalgebra.inclusion hle)
  let bb : X.C₃.R → centerSubring X.C₃ := fun f => ⟨⟨f, hle f.2⟩, f.2⟩
  obtain ⟨θ, hθ, hl⟩ := X.h₄.lnk _ (isAdmissible_evalPoint X.C₄ (norm_fourthScale_mul_tau_le_one D))
  obtain ⟨ρ, hρ, h⟩ := LocalUniformizationCharts.TrivialOnGroundField.uniformlyCloseOfLinked_of_isTrivialOn (isTrivialOn_normValuation_of_isLargeHahnField hB) κg K X.C₃ X.thirdChart_isCenterOfFiniteType Ω (normValuation Ω) X.C₃.R.val Q
    (fun f => ⟨X.C₃.valuation_le_one f.2, fun h => h⟩)
    (fun f => by
      have hc := (norm_baseEmbedding_sub_lt_one_and_le_one D (bb f)).1
      show ‖D.Q₀ (bb f : K) - ((bb f : K) : Ω)‖₊ < 1
      exact_mod_cast hc)
    ⟨θ.toNNReal, Real.toNNReal_lt_one.2 hθ, fun f hf => by
      have h1 := hl (bb f) (liftToFinerChart X (bb f)) (by rw [X.grΘ.1]; exact hf) rfl
      rw [← D.hQ₀] at h1
      have h2 : ‖D.Q₀ (bb f : K) - ((bb f : K) : Ω)‖ ≤ θ := by
        simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart] using h1
      show ‖D.Q₀ (bb f : K) - ((bb f : K) : Ω)‖₊ ≤ _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact h2.trans (Real.le_coe_toNNReal θ)⟩
  exact ⟨ρ, by exact_mod_cast hρ, fun b => by exact_mod_cast h ⟨((b : K) : Ω), b.2⟩⟩

theorem corank_fieldRange_lt [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    corank D.Y.pushedGround D.Y.Q.fieldRange < corank κg K := by
  have hQF := isSmallFiniteTypeOverGround_embedding_fieldRange D hK.1
  have := essFiniteType_adjoinOverGround hK.1
  obtain ⟨m, hm⟩ := Henselization.AbhyankarIndependence.exists_trdeg_eq_nat (adjoinOverGround κg K)
  have hQt : Algebra.trdeg (movedGround κg D.Y.Q) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange)
      = ((m + 1 : ℕ) : Cardinal) := by
    rw [trdeg_adjoinOverGround_embedding_fieldRange D hK, hm]; push_cast; rfl
  have hr1 := rationalRank_embedding_fieldRange_le hB hT hG hL D hK
  have hr2 := add_one_le_rationalRank_embedding_fieldRange hB D hK
  have hs := residueTrdeg_add_one_le_fieldRange hB hT hG hL D hK
  have hab := (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround hQF) _ (essFiniteType_adjoinOverGround hQF) (isTrivialOn_of_isSmallFiniteTypeOverGround hQF)).2.2
  rw [hQt, Nat.cast_le, rationalRank_adjoinOverGround hQF] at hab
  unfold corank
  rw [hQt, hm, Cardinal.toNat_natCast, Cardinal.toNat_natCast, rationalRank_adjoinOverGround hQF, rationalRank_adjoinOverGround hK.1]
  change m + 1 - _ - Desingularization.residueTrdeg (movedGround κg D.Y.Q) (Desingularization.restrict (normValuation Ω) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange)) <
    m - _ - Desingularization.residueTrdeg κg (Desingularization.restrict (normValuation Ω) (adjoinOverGround κg K))
  omega

end PushedPoint

end Desingularization.LogResolution.PushedBall
