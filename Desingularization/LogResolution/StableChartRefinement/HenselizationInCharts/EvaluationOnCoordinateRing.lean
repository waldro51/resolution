module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CoefficientBoundsOnCenterLocalization
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
public import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion

@[expose] public section

section TruncatedPolynomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def truncPolynomial (A : PowerSeriesFlow L) (f : L) (E : ℕ) : MvPolynomial (Fin 1) L :=
  ∑ i ∈ Finset.range E, MvPolynomial.monomial (Finsupp.single 0 i) (PowerSeries.coeff i (A.τ f))

theorem truncPolynomial_coeff (A : PowerSeriesFlow L) (f : L) {E e : ℕ} (he : e < E) :
    (truncPolynomial A f E).coeff (Finsupp.single 0 e) = PowerSeries.coeff e (A.τ f) := by
  classical
  unfold truncPolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_range.mpr he) h

theorem eval₂_truncPolynomial (A : PowerSeriesFlow L) (f : L) (E : ℕ) (b : Fin 1 → Ω) :
    MvPolynomial.eval₂ (L.val : L →+* Ω) b (truncPolynomial A f E) = ∑ i ∈ Finset.range E, A.coeff i f * b 0 ^ i := by
  unfold truncPolynomial
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
  rfl

variable [CompleteSpace Ω]

theorem nnnorm_coeff_mul_pow_le_nnnorm_evalSeries (A : PowerSeriesFlow L) {t M r s : ℝ≥0} (hr : r < 1) {b : Fin 1 → Ω}
    (hG : IsGaussPoint (normValuation Ω) L.val b (fun _ => s)) (hb : ‖b 0‖₊ ≤ t * r) {f : L} (hf : CoeffBounded A t M f) (e : ℕ) :
    ‖A.coeff e f‖₊ * s ^ e ≤ ‖evalSeries A (b 0) f‖₊ := by
  have hs := hasSum_evalSeries A hf hb hr
  have ht := (continuous_nnnorm.tendsto _).comp hs.tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop e] with E hE
  have h := hG.2 (truncPolynomial A f E) (Finsupp.single 0 e)
  rw [truncPolynomial_coeff A f hE, eval₂_truncPolynomial] at h
  simpa [normValuation_apply, Fin.prod_univ_one, PowerSeriesFlow.coeff, expansionCoeff] using h

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem prod_nnnorm_monomialCoords_le_logNormalizer (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : ∏ j, ‖C.x j‖₊ ≤ ‖C.logNormalizer i‖₊ := by
  have hle : ∀ j, ‖C.x j‖₊ ≤ 1 := fun j => (C.x_mem j).2.le
  rcases i with j | j
  · show _ ≤ ‖C.x j‖₊
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => hle i)
  · show _ ≤ ‖(1 : Ω)‖₊
    rw [nnnorm_one]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => hle i

theorem isNormNonincreasingOnDisc_of_isAffineModel (A : PowerSeriesFlow L) {κ : Subfield Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B) {s : ℝ≥0}
    (h : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A s ‖(n : Ω)‖₊ n) : A.IsNormNonincreasingOnDisc s := by
  intro f e
  obtain ⟨g, hg, d, hd, hfe⟩ := (hB.2.2 f).1 f.2
  by_cases hd0 : d = 0
  · have : f = 0 := by ext; simp [hfe, hd0]
    subst this
    simp [coeff_apply_zero]
  · have hgL := IsAffineModel.le_toSubalgebra hB hg
    have hdL := IsAffineModel.le_toSubalgebra hB hd
    refine coeffBounded_nnnorm_of_mul_eq A (d := ⟨d, hdL⟩) (n := ⟨g, hgL⟩) ?_ hd0 (h _ hd) (h _ hg) e
    ext
    simp [hfe, hd0]

variable [CompleteSpace Ω]

omit [CompleteSpace Ω] in
theorem expNegEpsBounds_and_existsFieldLiftNear [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) :
    ExpNegEpsBounds k Ω (normValuation Ω) ∧ ExistsFieldLiftNear k Ω (normValuation Ω) :=
  have h := logJacobian_and_point_properties_of_perfectField (k := k) (w := normValuation Ω) p (chartCoordsSpanPBasis_of_charP p hk) (monomialProperties_of_charP p hk) (existsUniqueDualDerivations_of_charP p hk) (localUniformizationIffMonomialCharts_of_charP p hk) (chartGroundedOfDenOverOrLE_of_charP p hk)
  ⟨h.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem isCompleteValuation_normValuation : Desingularization.LogResolution.ThickLocalUniformization.IsCompleteValuation (normValuation Ω) := Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport.isCompleteValuation_nnnormValuation Ω

omit [CompleteSpace Ω] in
theorem norm_algebraMap_eq_one (A : PowerSeriesFlow L) (c : k) (hc : c ≠ 0) : ‖algebraMap k Ω c‖ = 1 := by
  have h1 : ‖algebraMap k Ω c‖₊ ≤ 1 := nnnorm_le_one_of_mem_axisRing A (A.Sg.algebraMap_mem c)
  have h2 : ‖algebraMap k Ω c⁻¹‖₊ ≤ 1 := nnnorm_le_one_of_mem_axisRing A (A.Sg.algebraMap_mem _)
  have h0 : 0 < ‖algebraMap k Ω c‖₊ := nnnorm_pos.2 (by simpa using hc)
  rw [map_inv₀, nnnorm_inv, inv_le_one₀ h0] at h2
  exact congrArg NNReal.toReal (le_antisymm h1 h2)

omit [CompleteSpace Ω] in
theorem mem_axisRing_of_mem_subfield (A : PowerSeriesFlow L) {κ : Subfield Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κ (normValuation Ω) L B)
    (hS : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B) : ∀ c ∈ κ, c ∈ A.Sg := fun c hc => by
  have : c ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem (hB.ground_subset c hc)
  rw [← hS] at this
  exact this

theorem radius_pos [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk0 : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ)
    (hGs : ∀ r : ℝ≥0, 0 < r → ∃ b : Fin 1 → Ω, IsGaussPoint (normValuation Ω) L.val b (fun _ => r)) (hF : IsThick (normValuation Ω) L)
    (hE : HasLocalMonomialization κ (normValuation Ω) L) : 0 < A.radius := by
  have hk := norm_algebraMap_eq_one A
  obtain ⟨B, hB, hBS⟩ := hA
  obtain ⟨C, hCG, hC2, -⟩ := hE B hB ∅ (by simp)
  have heps : 0 < C.infLogJacobianNorm := ((expNegEpsBounds_and_existsFieldLiftNear p hk0).1 κ L hE C hCG).2.2.1 hF
  have hBR : B ≤ C.R := hC2.1
  obtain ⟨B'', hB'', hR⟩ := id hCG
  have hK : C.R ≤ L.toSubalgebra := by
    intro x hx
    have : x ∈ centerLocalization (normValuation Ω) B'' := by rw [← hR]; exact hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := this
    exact (IntermediateField.div_mem L (IsAffineModel.le_toSubalgebra hB'' hg : g ∈ L) (IsAffineModel.le_toSubalgebra hB'' hh : h ∈ L) : g / h ∈ L)
  obtain ⟨t, ht0, ht1, htB⟩ := exists_coeffBounded_of_mem_centerLocalization A hk (mem_axisRing_of_mem_subfield A hB hBS) hB''
  have hRB : ∀ f : C.R, CoeffBounded A t 1 ⟨f, hK f.2⟩ := fun f => htB _ (by rw [← hR]; exact f.2)
  set eps := C.infLogJacobianNorm with heps_def
  set δ : ℝ≥0 := min (eps ^ 2) eps / 2 with hδ_def
  have hmin : 0 < min (eps ^ 2) eps := lt_min (pow_pos heps 2) heps
  have hδpos : 0 < δ := by rw [hδ_def]; exact div_pos hmin two_pos
  have hδ2 : δ < eps ^ 2 := (NNReal.half_lt_self hmin.ne').trans_le (min_le_left _ _)
  have hδ1 : δ ≤ eps := (NNReal.half_le_self _).trans (min_le_right _ _)
  set μ : ℝ≥0 := ∏ j, ‖C.x j‖₊ with hμ_def
  have hμ : 0 < μ := Finset.prod_pos fun j _ => nnnorm_pos.mpr (C.valIndep.1 j)
  set r : ℝ≥0 := min (δ * μ) (1 / 2) with hr_def
  have hr0 : 0 < r := lt_min (mul_pos hδpos hμ) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrδ : r ≤ δ * μ := min_le_left _ _
  have htr : 0 < t * r := mul_pos ht0 hr0
  obtain ⟨b, hb⟩ := hGs (t * r) htr
  have hbn : ‖b 0‖₊ = t * r := hb.1 0
  let Q := evalSeriesAlgHom A C.R hK t r (b 0) hbn.le hr1 hRB
  have hQ : ∀ f : C.R, ‖Q f - (f : Ω)‖₊ ≤ r := fun f => by
    show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r
    simpa using nnnorm_evalSeries_sub_le A (hRB f) hbn.le hr1
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsNear (normValuation Ω) C ((L.val).comp (Subalgebra.inclusion hK)) Q δ := by
    refine ⟨⟨r, hr1, fun f => hQ f⟩, fun i f n hf hn => ?_⟩
    · show ‖Q f - (f : Ω)‖₊ ≤ δ * ‖(n : Ω)‖₊
      rw [hn]
      calc ‖Q f - (f : Ω)‖₊ ≤ δ * μ := (hQ f).trans hrδ
        _ ≤ δ * ‖C.logNormalizer i‖₊ := by gcongr; exact prod_nnnorm_monomialCoords_le_logNormalizer C i
  obtain ⟨Q', hQ'1, hQ'2⟩ := (expNegEpsBounds_and_existsFieldLiftNear p hk0).2 κ L hE C hCG hK Ω (normValuation Ω) isCompleteValuation_normValuation L.val Q δ (fun f => rfl) hNear hδ2
  have hfixB : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A (t * r) ‖(n : Ω)‖₊ n := by
    intro n hn
    have hnR : (n : Ω) ∈ C.R := hBR hn
    have hbd : CoeffBounded A t 1 n := by simpa using hRB ⟨n, hnR⟩
    have e1 : Q' n = evalSeries A (b 0) n := by
      have := hQ'1 ⟨n, hnR⟩
      simpa [Q, evalSeriesAlgHom_apply] using this
    have h2 := hQ'2 n
    rw [e1] at h2
    change ‖evalSeries A (b 0) n - (n : Ω)‖₊ * eps ≤ δ * ‖(n : Ω)‖₊ at h2
    have h3 : ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ ‖(n : Ω)‖₊ := by
      refine le_of_mul_le_mul_right (h2.trans ?_) heps
      rw [mul_comm]
      gcongr
    have h4 : ‖evalSeries A (b 0) n‖₊ ≤ ‖(n : Ω)‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (evalSeries A (b 0) n - (n : Ω)) (n : Ω)
      rw [sub_add_cancel] at this
      exact this.trans (max_le h3 le_rfl)
    exact fun e => (nnnorm_coeff_mul_pow_le_nnnorm_evalSeries A hr1 hb hbn.le hbd e).trans h4
  have hfix : A.IsNormNonincreasingOnDisc (t * r) := isNormNonincreasingOnDisc_of_isAffineModel A hB hfixB
  have hle1 : t * r ≤ 1 := mul_le_one' ht1 hr1.le
  exact lt_min A.cap_pos (lt_of_lt_of_le htr (le_csSup (bddAbove_invariantRadii A) ⟨hle1, hfix⟩))

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end TruncatedPolynomial

section CommonRadius

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem coeffBounded_of_mem_centerLocalization_of_adjoin (A : PowerSeriesFlow L) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {κ : Subfield Ω} {B'' : Subalgebra k Ω}
    (hB'' : IsAffineModel κ (normValuation Ω) L B'') (s : Set Ω) (hs : Algebra.adjoin k s = B'') {t : ℝ≥0}
    (ht : ∀ x ∈ s, ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩) : ∀ f : L, (f : Ω) ∈ centerLocalization (normValuation Ω) B'' → CoeffBounded A t 1 f := by
  have hsL : ∀ x ∈ B'', x ∈ L := fun x hx => IsAffineModel.le_toSubalgebra hB'' hx
  have hk1 := nnnorm_algebraMap_le_one hk
  have step2 : ∀ x ∈ B'', ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩ := by
    intro x hx
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ht x hx
    | algebraMap c =>
      intro hL
      have : (⟨algebraMap k Ω c, hL⟩ : L) = algebraMap k L c := by ext; simp
      rw [this]; exact coeffBounded_algebraMap A t c (hk1 c)
    | add x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have : (⟨x + y, hL⟩ : L) = ⟨x, hxL⟩ + ⟨y, hyL⟩ := by ext; simp
      rw [this]; exact coeffBounded_add A (ihx hxL) (ihy hyL)
    | mul x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have : (⟨x * y, hL⟩ : L) = ⟨x, hxL⟩ * ⟨y, hyL⟩ := by ext; simp
      rw [this]; simpa using coeffBounded_mul A (ihx hxL) (ihy hyL)
  intro f hf
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf
  rw [normValuation_apply] at hh1
  have hgL := hsL g hg
  have hhL := hsL h hh
  have hinv := coeffBounded_inv A (step2 h hh hhL) (by simpa using hh1) (hk1 1)
  have : f = ⟨g, hgL⟩ * (⟨h, hhL⟩ : L)⁻¹ := by ext; simp [hfe, div_eq_mul_inv]
  rw [this]; simpa using coeffBounded_mul A (step2 g hg hgL) hinv

theorem exists_common_radius_gt (s : Finset Ω) (P : ℝ≥0 → Ω → Prop) (mono : ∀ t t' x, t' ≤ t → P t x → P t' x)
    (a b : ℝ≥0) (hab : a < b) (h : ∀ x ∈ s, ∃ t, a < t ∧ P t x) : ∃ t, a < t ∧ ∀ x ∈ s, P t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, hab, by simp⟩
  | insert c s hc ih =>
    obtain ⟨t₁, h1, h1''⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨t₂, h2, h2''⟩ := h c (Finset.mem_insert_self c s)
    refine ⟨min t₁ t₂, lt_min h1 h2, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mono _ _ _ (min_le_right _ _) h2''
    · exact mono _ _ _ (min_le_left _ _) (h1'' x hx)

theorem exists_lt_coeffBounded_of_not_isTightAt (A : PowerSeriesFlow L) {n : L} (hn : (n : Ω) ∈ A.Sg) (hn0 : (n : Ω) ≠ 0) (hth1 : A.radius < 1)
    (hnt : ¬ A.IsTightAt A.radius) : ∃ t₁, A.radius < t₁ ∧ CoeffBounded A t₁ ‖(n : Ω)‖₊ n := by
  have hnpos : 0 < ‖(n : Ω)‖₊ := nnnorm_pos.mpr hn0
  have hstrict : ∀ e, 1 ≤ e → ‖A.coeff e n‖₊ * A.radius ^ e < ‖(n : Ω)‖₊ := by
    intro e he
    refine lt_of_le_of_ne (isNormNonincreasingOnDisc_radius A n e) fun heq => hnt ⟨n, e, he, hn0, heq⟩
  obtain ⟨th', h1, h2⟩ := exists_between hth1
  obtain ⟨E, hE⟩ := exists_pow_lt_of_lt_one hnpos h2
  have hev : ∀ᶠ x in nhds A.radius, x < th' ∧ ∀ e ∈ Finset.range E, ‖A.coeff e n‖₊ * x ^ e ≤ ‖(n : Ω)‖₊ := by
    refine (gt_mem_nhds h1).and ((Filter.eventually_all_finset _).mpr fun e _ => ?_)
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact Filter.Eventually.of_forall fun x => by simp [coeff_zero_apply]
    · have hc : ContinuousAt (fun x : ℝ≥0 => ‖A.coeff e n‖₊ * x ^ e) A.radius :=
        (continuous_const.mul (continuous_pow e)).continuousAt
      exact (hc.eventually (gt_mem_nhds (hstrict e he))).mono fun x hx => hx.le
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨th', h1⟩
  obtain ⟨t₁, ht1, ht2⟩ := exists_between hu
  have hmem := hsub ⟨ht1.le, ht2⟩
  refine ⟨t₁, ht1, fun e => ?_⟩
  by_cases heE : e < E
  · exact hmem.2 e (Finset.mem_range.mpr heE)
  · rw [not_lt] at heE
    have hco : ‖A.coeff e n‖₊ ≤ 1 := by simpa using coeffBounded_of_mem_axisRing A hn e
    calc ‖A.coeff e n‖₊ * t₁ ^ e ≤ 1 * th' ^ e := mul_le_mul' hco (pow_le_pow_left₀ zero_le hmem.1.le e)
      _ ≤ th' ^ E := by rw [one_mul]; exact pow_le_pow_of_le_one zero_le h2.le heE
      _ ≤ _ := hE.le

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end CommonRadius

section TightRadius

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem exists_coeffBounded_of_not_isTightAt (A : PowerSeriesFlow L) (f : L) (hth1 : A.radius < 1) (hnt : ¬ A.IsTightAt A.radius) :
    ∃ t₁, A.radius < t₁ ∧ CoeffBounded A t₁ ‖(f : Ω)‖₊ f := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem hx
    rw [← hS] at this; exact this
  obtain ⟨g, hg, d, hd, hfe⟩ := (hB.2.2 f).1 f.2
  have h0 : ∀ t, CoeffBounded A t ‖((0 : L) : Ω)‖₊ 0 := fun t e => by simp [coeff_apply_zero]
  by_cases hz : g = 0 ∨ d = 0
  · have : f = 0 := by ext; rcases hz with hz | hz <;> simp [hfe, hz]
    subst this
    exact ⟨1, hth1, h0 1⟩
  · push Not at hz
    have hgL := IsAffineModel.le_toSubalgebra hB hg
    have hdL := IsAffineModel.le_toSubalgebra hB hd
    obtain ⟨t₁, h1, hb1⟩ := exists_lt_coeffBounded_of_not_isTightAt A (n := ⟨g, hgL⟩) (hBS g hg) hz.1 hth1 hnt
    obtain ⟨t₂, h2, hb2⟩ := exists_lt_coeffBounded_of_not_isTightAt A (n := ⟨d, hdL⟩) (hBS d hd) hz.2 hth1 hnt
    refine ⟨min t₁ t₂, lt_min h1 h2, ?_⟩
    refine coeffBounded_nnnorm_of_mul_eq A (d := ⟨d, hdL⟩) (n := ⟨g, hgL⟩) ?_ hz.2 (coeffBounded_mono A hb2 (min_le_right _ _))
      (coeffBounded_mono A hb1 (min_le_left _ _))
    ext; simp [hfe, hz.2]

variable [CompleteSpace Ω]

theorem isTightAt_radius_or_radius_eq_radiusCap [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk0 : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (A : PowerSeriesFlow L) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ)
    (hGs : ∀ r : ℝ≥0, 0 < r → ∃ b : Fin 1 → Ω, IsGaussPoint (normValuation Ω) L.val b (fun _ => r))
    (hE1 : ∀ C : ValuationChart (normValuation Ω) L, C.IsCenterOfFiniteType κ → C.infLogJacobianNorm = 1)
    (hE : HasLocalMonomialization κ (normValuation Ω) L) : A.IsTightAt A.radius ∨ A.radius = A.cap := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnt, hcap⟩ := hcon
  have hthc : A.radius < A.cap := lt_of_le_of_ne (radius_le_radiusCap A) hcap
  have hth1 : A.radius < 1 := hthc.trans A.cap_lt
  have hths : A.radius = sSup (invariantRadii A) := by
    unfold PowerSeriesFlow.radius at hcap ⊢
    rcases min_choice A.cap (sSup (invariantRadii A)) with h | h
    · exact absurd h hcap
    · exact h
  have hk := norm_algebraMap_eq_one A
  obtain ⟨B, hB, hBS⟩ := hA
  obtain ⟨C, hCG, hCB, -⟩ := hE B hB ∅ (by simp)
  have heps := hE1 C hCG
  have hBR : B ≤ C.R := hCB.1
  obtain ⟨B'', hB'', hR⟩ := id hCG
  have hK : C.R ≤ L.toSubalgebra := by
    intro x hx
    have : x ∈ centerLocalization (normValuation Ω) B'' := by rw [← hR]; exact hx
    obtain ⟨g, hg, h, hh, -, rfl⟩ := this
    exact (IntermediateField.div_mem L (IsAffineModel.le_toSubalgebra hB'' hg : g ∈ L) (IsAffineModel.le_toSubalgebra hB'' hh : h ∈ L) : g / h ∈ L)
  obtain ⟨s, hs⟩ := hB''.exists_finset_eq_adjoin_union
  replace hs := hs.symm
  have hxR : ∀ j, C.x j ∈ L := fun j => hK (C.x_mem j).1
  let G : Finset Ω := s ∪ Finset.univ.image C.x
  have hGL : ∀ x ∈ G, x ∈ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact IsAffineModel.le_toSubalgebra hB'' (hs ▸ Algebra.subset_adjoin (Or.inr hx))
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hxR j
  obtain ⟨t₀, ht0, hG0⟩ := exists_common_radius_gt G (fun t x => ∀ hL : x ∈ L, CoeffBounded A t ‖x‖₊ ⟨x, hL⟩)
    (fun t t' x h hP hL => coeffBounded_mono A (hP hL) h) A.radius 1 hth1
    (fun x hx => by
      obtain ⟨t, h1, h2⟩ := exists_coeffBounded_of_not_isTightAt A ⟨x, hGL x hx⟩ hth1 hnt
      exact ⟨t, h1, fun hL => h2⟩)
  obtain ⟨t₁, ht1, ht11, hG⟩ : ∃ t₁, A.radius < t₁ ∧ t₁ ≤ 1 ∧ ∀ x ∈ G, ∀ hL : x ∈ L, CoeffBounded A t₁ ‖x‖₊ ⟨x, hL⟩ :=
    ⟨min t₀ 1, lt_min ht0 hth1, min_le_right _ _, fun x hx hL => coeffBounded_mono A (hG0 x hx hL) (min_le_left _ _)⟩
  have hgen : ∀ x ∈ (κ : Set Ω) ∪ ↑s, ∀ hL : x ∈ L, CoeffBounded A t₁ 1 ⟨x, hL⟩ := by
    intro x hx hL e
    rcases hx with hx | hx
    · exact coeffBounded_mono A (coeffBounded_of_mem_axisRing A (f := ⟨x, hL⟩) (mem_axisRing_of_mem_subfield A hB hBS x hx)) ht11 e
    have hx1 : ‖x‖₊ ≤ 1 := hB''.2.1 x (hs ▸ Algebra.subset_adjoin (Or.inr hx))
    exact (hG x (Finset.mem_union_left _ hx) hL e).trans hx1
  have hRB0 := coeffBounded_of_mem_centerLocalization_of_adjoin A hk hB'' _ hs hgen
  have hRB : ∀ f : C.R, CoeffBounded A t₁ 1 ⟨f, hK f.2⟩ := fun f => hRB0 _ (by rw [← hR]; exact f.2)
  obtain ⟨t, htl, htr0⟩ := exists_between (lt_min ht1 hth1)
  have htr : t < t₁ := htr0.trans_le (min_le_left _ _)
  have hle1 : t ≤ 1 := (htr0.trans_le (min_le_right _ _)).le
  have ht1pos : 0 < t₁ := lt_of_le_of_lt zero_le ht1
  set r : ℝ≥0 := t / t₁ with hr_def
  have hr1 : r < 1 := (div_lt_one ht1pos).mpr htr
  have htr' : t₁ * r = t := by rw [hr_def, mul_div_cancel₀ _ ht1pos.ne']
  have htpos : 0 < t := lt_of_le_of_lt zero_le htl
  obtain ⟨b, hb⟩ := hGs t htpos
  have hbn : ‖b 0‖₊ = t₁ * r := by rw [htr']; exact hb.1 0
  let Q := evalSeriesAlgHom A C.R hK t₁ r (b 0) hbn.le hr1 hRB
  have hQ : ∀ f : C.R, ‖Q f - (f : Ω)‖₊ ≤ r := fun f => by
    show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r
    simpa using nnnorm_evalSeries_sub_le A (hRB f) hbn.le hr1
  have hNear : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsNear (normValuation Ω) C ((L.val).comp (Subalgebra.inclusion hK)) Q r := by
    refine ⟨⟨r, hr1, fun f => hQ f⟩, fun i f n hf hn => ?_⟩
    · show ‖Q f - (f : Ω)‖₊ ≤ r * ‖(n : Ω)‖₊
      rcases i with j | j
      · have hfx : (f : Ω) = C.x j := hf
        have hnx : (n : Ω) = C.x j := hn
        have hbd := hG (C.x j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (hxR j)
        have hfe : (⟨f, hK f.2⟩ : L) = ⟨C.x j, hxR j⟩ := Subtype.ext hfx
        show ‖evalSeries A (b 0) ⟨f, hK f.2⟩ - (f : Ω)‖₊ ≤ r * ‖(n : Ω)‖₊
        rw [hfe, hnx, hfx]
        have := nnnorm_evalSeries_sub_le A hbd hbn.le hr1
        simpa [mul_comm] using this
      · have hn1 : (n : Ω) = 1 := hn
        rw [hn1, nnnorm_one, mul_one]
        exact hQ f
  obtain ⟨Q', hQ'1, hQ'2⟩ := (expNegEpsBounds_and_existsFieldLiftNear p hk0).2 κ L hE C hCG hK Ω (normValuation Ω) isCompleteValuation_normValuation L.val Q r (fun f => rfl) hNear
    (by rw [heps, one_pow]; exact hr1)
  have hfixB : ∀ n : L, (n : Ω) ∈ B → CoeffBounded A t ‖(n : Ω)‖₊ n := by
    intro n hn
    have hnR : (n : Ω) ∈ C.R := hBR hn
    have hbd : CoeffBounded A t₁ 1 n := by simpa using hRB ⟨n, hnR⟩
    have e1 : Q' n = evalSeries A (b 0) n := by
      have := hQ'1 ⟨n, hnR⟩
      simpa [Q, evalSeriesAlgHom_apply] using this
    have h2 := hQ'2 n
    rw [e1, heps, mul_one] at h2
    change ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ r * ‖(n : Ω)‖₊ at h2
    have h3 : ‖evalSeries A (b 0) n - (n : Ω)‖₊ ≤ ‖(n : Ω)‖₊ :=
      h2.trans (mul_le_of_le_one_left zero_le hr1.le)
    have h4 : ‖evalSeries A (b 0) n‖₊ ≤ ‖(n : Ω)‖₊ := by
      have := IsUltrametricDist.nnnorm_add_le_max (evalSeries A (b 0) n - (n : Ω)) (n : Ω)
      rw [sub_add_cancel] at this
      exact this.trans (max_le h3 le_rfl)
    exact fun e => (nnnorm_coeff_mul_pow_le_nnnorm_evalSeries A hr1 hb hbn.le hbd e).trans h4
  have hfix : A.IsNormNonincreasingOnDisc t := isNormNonincreasingOnDisc_of_isAffineModel A hB hfixB
  exact absurd (hths ▸ le_csSup (bddAbove_invariantRadii A) ⟨hle1, hfix⟩) (not_le.mpr htl)

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end TightRadius

section EvaluationOnCoordinateRing

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def truncPolynomialAt (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) (E : ℕ) : MvPolynomial (Fin N) L :=
  ∑ i ∈ Finset.range E, MvPolynomial.monomial (Finsupp.single j i) (PowerSeries.coeff i (A.τ f) * z' ^ i)

theorem truncPolynomialAt_coeff (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) {E e : ℕ} (he : e < E) :
    (truncPolynomialAt A z' j f E).coeff (Finsupp.single j e) = PowerSeries.coeff e (A.τ f) * z' ^ e := by
  classical
  unfold truncPolynomialAt
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Finsupp.single_injective j h)
  · intro h
    exact absurd (Finset.mem_range.mpr he) h

theorem eval₂_truncPolynomialAt (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) (E : ℕ) (a : Fin N → Ω) :
    MvPolynomial.eval₂ (L.val : L →+* Ω) a (truncPolynomialAt A z' j f E) =
      ∑ i ∈ Finset.range E, A.coeff i f * ((z' : Ω) * a j) ^ i := by
  unfold truncPolynomialAt
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
  simp [PowerSeriesFlow.coeff, expansionCoeff, mul_pow]
  ring

variable [CompleteSpace Ω]

theorem coeff_mul_pow_le_nnnorm_evalSeries (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
    {t M r : ℝ≥0} (hr : r < 1) (hb : ‖(z' : Ω) * a j‖₊ ≤ t * r) {f : L} (hf : CoeffBounded A t M f) (e : ℕ) :
    ‖A.coeff e f‖₊ * ‖(z' : Ω)‖₊ ^ e ≤ ‖evalSeries A ((z' : Ω) * a j) f‖₊ := by
  have hs := hasSum_evalSeries A hf hb hr
  have ht := (continuous_nnnorm.tendsto _).comp hs.tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop e] with E hE
  have h := hG.2 (truncPolynomialAt A z' j f E) (Finsupp.single j e)
  rw [truncPolynomialAt_coeff A z' j f hE, eval₂_truncPolynomialAt] at h
  simpa [normValuation_apply, PowerSeriesFlow.coeff, expansionCoeff, mul_pow] using h

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

include hG in
theorem nnnorm_mul_coord_eq : ‖(z' : Ω) * a j‖₊ = ‖(z' : Ω)‖₊ := by
  have : ‖a j‖₊ = 1 := hG.1 j
  rw [nnnorm_mul, this, mul_one]

include hz in
theorem nnnorm_param_lt_one : ‖(z' : Ω)‖₊ < 1 := hz.trans_lt ((radius_le_radiusCap A).trans_lt A.cap_lt)

include hG hz in
theorem nnnorm_mul_coord_le_one_mul : ‖(z' : Ω) * a j‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by rw [nnnorm_mul_coord_eq hG, one_mul]

include hG hz in
theorem evalSeries_mul_of_mem_axisRing {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) :
    evalSeries A ((z' : Ω) * a j) (f * g) = evalSeries A ((z' : Ω) * a j) f * evalSeries A ((z' : Ω) * a j) g :=
  evalSeries_mul A (coeffBounded_of_mem_axisRing A hf) (coeffBounded_of_mem_axisRing A hg) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)

include hG hz in
theorem evalSeries_add_of_mem_axisRing {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) :
    evalSeries A ((z' : Ω) * a j) (f + g) = evalSeries A ((z' : Ω) * a j) f + evalSeries A ((z' : Ω) * a j) g :=
  evalSeries_add A (coeffBounded_of_mem_axisRing A hf) (coeffBounded_of_mem_axisRing A hg) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)

include hG hz in
theorem nnnorm_evalSeries_of_mem_axisRing {f : L} (hf : (f : Ω) ∈ A.Sg) : ‖evalSeries A ((z' : Ω) * a j) f‖₊ = ‖(f : Ω)‖₊ := by
  refine le_antisymm ?_ ?_
  · refine nnnorm_le_of_hasSum_of_le (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)) _ fun e => ?_
    rw [nnnorm_mul, nnnorm_pow, nnnorm_mul_coord_eq hG]
    exact isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz f e
  · simpa [coeff_zero_apply] using coeff_mul_pow_le_nnnorm_evalSeries A hG z' j (nnnorm_param_lt_one A z' hz) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (coeffBounded_of_mem_axisRing A hf) 0

theorem exists_num_den_mem_axisRing (f : L) : ∃ n d : L, (n : Ω) ∈ A.Sg ∧ (d : Ω) ∈ A.Sg ∧ (d : Ω) ≠ 0 ∧ f * d = n := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem hx
    rw [← hS] at this
    exact this
  obtain ⟨g, hg, h, hh, hfe⟩ := (hB.2.2 f).1 f.2
  by_cases h0 : h = 0
  · refine ⟨0, 1, by simp, by simp, by simp, ?_⟩
    ext
    simp [hfe, h0]
  · refine ⟨⟨g, IsAffineModel.le_toSubalgebra hB hg⟩, ⟨h, IsAffineModel.le_toSubalgebra hB hh⟩, hBS g hg, hBS h hh, h0, ?_⟩
    ext
    simp [hfe, h0]

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end EvaluationOnCoordinateRing
