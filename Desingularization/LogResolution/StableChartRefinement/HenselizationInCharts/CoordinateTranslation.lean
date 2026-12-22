module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationFamily
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
public import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion

@[expose] public section

section GaussOfRadius

open IntermediateField Cardinal Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem coe_normValuation (x : Ω) : ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem normValuation_le_iff {x : Ω} {a : ℝ≥0} : normValuation Ω x ≤ a ↔ ‖x‖ ≤ a := by
  rw [← NNReal.coe_le_coe, coe_normValuation]

theorem normValuation_lt_iff {x : Ω} {a : ℝ≥0} : normValuation Ω x < a ↔ ‖x‖ < a := by
  rw [← NNReal.coe_lt_coe, coe_normValuation]

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_sub_le_max_norm_sub (x y z : Ω) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  simpa using IsUltrametricDist.norm_add_le_max (x - y) (y - z)

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := y - x) h.ne'
  rw [add_sub_cancel] at this
  rw [this, max_eq_left h.le]

def IsCenterRingShift (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (P : C.R →ₐ[k] Ω) (b : Ω) (β : ℝ) (Q : C.R →ₐ[k] Ω) : Prop :=
  (∀ f, ‖Q f - P f‖ ≤ β) ∧ ∀ i, Q (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) = P (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) + if i = Sum.inr (Sum.inl j) then b else 0

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
  (C : ValuationChart (normValuation Ω) K) (j : Fin C.c)
include hk p

theorem exists_polynomial_approx_of_isCenterRingShift (N : ℕ) (f : C.R) : ∃ F : Polynomial C.R, F.coeff 0 = f ∧ ∀ (P Q : C.R →ₐ[k] Ω) (b : Ω) (β : ℝ), β < 1 →
    (∀ f, ‖P f‖ ≤ 1) → IsCenterRingShift C j P b β Q → ‖Q f - F.eval₂ (P : C.R →+* Ω) b‖ ≤ β ^ p ^ N := by
  classical
  induction N generalizing f with
  | zero => exact ⟨Polynomial.C f, by simp, fun P Q b β _ _ h => by simpa using h.1 f⟩
  | succ N ih =>
    obtain ⟨a, ha⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.exists_pMonomial_expansion_coordInRing (p := p) C hk f
    choose F hF0 hF using fun I => ih (a I)
    let T : C.CoordinateIndex → Polynomial C.R := fun i => Polynomial.C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) + if i = Sum.inr (Sum.inl j) then X else 0
    refine ⟨∑ I, (∏ i, T i ^ (I i : ℕ)) * F I ^ p, ?_, fun P Q b β hβ hP h => ?_⟩
    · have hT : ∀ i, (T i).eval 0 = Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i := fun i => by simp only [T]; split_ifs <;> simp
      have hF' : ∀ I, (F I).eval 0 = a I := fun I => by rw [← coeff_zero_eq_eval_zero, hF0]
      rw [coeff_zero_eq_eval_zero, ha]
      simp [eval_finsetSum, eval_prod, hT, hF', pMonomial]
    · have hβ0 : 0 ≤ β := (norm_nonneg _).trans (h.1 0)
      have hQ : ∀ f, ‖Q f‖ ≤ 1 := fun f => by
        have := IsUltrametricDist.norm_add_le_max (Q f - P f) (P f)
        rw [sub_add_cancel] at this
        exact this.trans (max_le ((h.1 f).trans hβ.le) (hP f))
      have hT : ∀ i, (T i).eval₂ (P : C.R →+* Ω) b = Q (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) := fun i => by
        rw [h.2 i]; simp only [T]; split_ifs <;> simp
      have e : Q f - (∑ I, (∏ i, T i ^ (I i : ℕ)) * F I ^ p).eval₂ (P : C.R →+* Ω) b =
          ∑ I, Q (pMonomial p (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C) I) * (Q (a I) - (F I).eval₂ (P : C.R →+* Ω) b) ^ p := by
        conv_lhs => rw [ha]
        rw [← coe_eval₂RingHom, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [map_mul, map_pow, map_prod, coe_eval₂RingHom, hT, pMonomial, sub_pow_char]
        ring
      rw [e]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
      rw [norm_mul, norm_pow, pow_succ, pow_mul]
      calc _ ≤ 1 * (β ^ p ^ N) ^ p := mul_le_mul (hQ _) (pow_le_pow_left₀ (norm_nonneg _) (hF I P Q b β hβ hP h) p)
              (by positivity) zero_le_one
        _ = _ := one_mul _

omit hk [CharP Ω p] in
theorem exists_pow_pow_lt {β ε : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (hε : 0 < ε) : ∃ N, β ^ p ^ N < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  exact ⟨n, (pow_le_pow_of_le_one h0 h1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans_lt hn⟩

theorem exists_isCenterRingShift_unique [PerfectField k] [CompleteSpace Ω] (P : C.R →ₐ[k] Ω) (hP : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsCentred (normValuation Ω) C P) (b : Ω) (hb : ‖b‖ < 1) :
    ∃ Q, IsCenterRingShift C j P b ‖b‖ Q ∧ ∀ Q' β, β < 1 → IsCenterRingShift C j P b β Q' → Q' = Q := by
  classical
  have hS := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP (k := k) (w := normValuation Ω) p hk
  have hc : IsCompleteValuation (normValuation Ω) := ValuationTransport.isCompleteValuation_nnnormValuation Ω
  have ht : ∀ i (f : C.R), (f : Ω) = C.coords i → f = Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i := fun i f h => Subtype.ext h
  obtain ⟨Q, ⟨hQ, hU⟩, huq⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUniquePointOfCoords_of_chartCoordsSpanPBasis p hS K C Ω (normValuation Ω) hc P hP
    (fun i => P (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) + if i = Sum.inr (Sum.inl j) then b else 0) (fun i f h => by
      rw [ht i f h, add_sub_cancel_left]; split_ifs
      · exact normValuation_lt_iff.2 hb
      · simp)
  refine ⟨Q, ⟨fun f => ?_, fun i => hQ i _ rfl⟩, fun Q' β hβ h => huq Q' ⟨fun i f e => by rw [ht i f e, h.2 i], ?_⟩⟩
  · refine normValuation_le_iff.1 ((Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.nearPointLipschitz_of_chartCoordsSpanPBasis p hS (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.monomialProperties_of_charP p hk) K C Ω (normValuation Ω) P Q ‖b‖₊ hP ⟨hU, fun i f n e en => ?_⟩ hb.le).1 f)
    rw [hQ i f e, ht i f e, add_sub_cancel_left]
    split_ifs with hi
    · subst hi
      have : n = 1 := Subtype.ext en
      rw [this, map_one, map_one, mul_one]
      exact le_rfl
    · simp
  · exact ⟨β.toNNReal, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hβ zero_lt_one,
      fun f => normValuation_le_iff.2 ((h.1 f).trans (Real.le_coe_toNNReal β))⟩

omit hk p in
theorem norm_eval₂_le_of_norm_coeff_mul_pow_le {R : Type*} [CommRing R] (P : R →+* Ω) (F : Polynomial R) (b : Ω) {s M : ℝ} (hb : ‖b‖ ≤ s) (hM : 0 ≤ M)
    (h : ∀ e, ‖P (F.coeff e)‖ * s ^ e ≤ M) : ‖F.eval₂ P b‖ ≤ M := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun e _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb e) (norm_nonneg _)).trans (h e)

omit hk p in
def IsGaussOfRadius {R : Type*} [CommRing R] (P : R →+* Ω) (b : Ω) (s : ℝ) : Prop :=
  ‖b‖ = s ∧ ∀ (F : Polynomial R) e, ‖P (F.coeff e)‖ * s ^ e ≤ ‖F.eval₂ P b‖

omit hk p in
theorem isGaussOfRadius_of_isGaussTuple {P : K →ₐ[k] Ω} {b : Ω} {r : ℝ≥0} (h : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) P ![b] (fun _ => r)) : IsGaussOfRadius (P : K →+* Ω) b r := by
  refine ⟨congrArg NNReal.toReal (h.1 0), fun F e => ?_⟩
  have e1 : (F.toMvPolynomial (0 : Fin 1)).coeff (Finsupp.single 0 e) = F.coeff e := by
    induction F using Polynomial.induction_on' with
    | add F G hF hG => rw [map_add, MvPolynomial.coeff_add, hF, hG, coeff_add]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, coeff_X_pow, Finsupp.single_left_inj, eq_comm]
  have e2 : MvPolynomial.eval₂ (P : K →+* Ω) ![b] (F.toMvPolynomial 0) = F.eval₂ (P : K →+* Ω) b := by
    clear e1
    induction F using Polynomial.induction_on' with
    | add F G hF hG => rw [map_add, MvPolynomial.eval₂_add, hF, hG, eval₂_add]
    | monomial n c => rw [← C_mul_X_pow_eq_monomial]; simp
  have h2 := h.2 (F.toMvPolynomial 0) (Finsupp.single 0 e)
  rw [e1, e2, ← NNReal.coe_le_coe] at h2
  simpa [coe_normValuation] using h2

omit hk p in
theorem IsGaussOfRadius.comp {R S : Type*} [CommRing R] [CommRing S] {P : S →+* Ω} {b : Ω} {s : ℝ} (h : IsGaussOfRadius P b s) (φ : R →+* S) :
    IsGaussOfRadius (P.comp φ) b s :=
  ⟨h.1, fun F e => by simpa [eval₂_map] using h.2 (F.map φ) e⟩

omit hk p in
theorem norm_coeff_mul_pow_le_of_isGaussOfRadius {P Q : C.R →ₐ[k] Ω} {b : Ω} {s M : ℝ} (hG : IsGaussOfRadius (P : C.R →+* Ω) b s) {f : C.R} {F : Polynomial C.R}
    (h0 : F.coeff 0 = f) (h1 : ‖Q f - F.eval₂ (P : C.R →+* Ω) b‖ ≤ M) (h2 : ‖Q f - P f‖ ≤ M) (e : ℕ) :
    ‖P ((F - Polynomial.C f).coeff e)‖ * s ^ e ≤ M := by
  refine (hG.2 _ e).trans ?_
  rw [eval₂_sub, eval₂_C]
  exact (norm_sub_le_max_norm_sub _ (Q f) _).trans (max_le (by rwa [norm_sub_rev]) h2)

theorem norm_sub_le_of_isCenterRingShift {P Q P' Q' : C.R →ₐ[k] Ω} {b b' : Ω} {s : ℝ} (hs : s < 1) (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖)
    (hP' : ∀ f : C.R, ‖P' f‖ = ‖(f : Ω)‖) (hG : IsGaussOfRadius (P : C.R →+* Ω) b s) (hb' : ‖b'‖ ≤ s)
    (h : IsCenterRingShift C j P b s Q) (h' : IsCenterRingShift C j P' b' s Q') (f : C.R) : ‖Q' f - P' f‖ ≤ ‖Q f - P f‖ := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hb'
  have h1 : ∀ g : C.R, ‖(g : Ω)‖ ≤ 1 := fun g => normValuation_le_iff.1 (C.valuation_le_one g.2)
  refine le_of_forall_gt fun M hM => ?_
  obtain ⟨M', hM1, hM2⟩ := exists_between hM
  obtain ⟨N, hN⟩ := exists_pow_pow_lt p hs0 hs ((norm_nonneg _).trans_lt hM1)
  obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
  have a1 := (hF P Q b s hs (fun g => (hP g).trans_le (h1 g)) h).trans hN.le
  have a2 := (hF P' Q' b' s hs (fun g => (hP' g).trans_le (h1 g)) h').trans hN.le
  have a3 := norm_eval₂_le_of_norm_coeff_mul_pow_le (P' : C.R →+* Ω) (F - Polynomial.C f) b' hb' ((norm_nonneg _).trans hM1.le) fun e => by
    have := norm_coeff_mul_pow_le_of_isGaussOfRadius C hG h0 a1 hM1.le e
    rwa [hP, ← hP'] at this
  rw [eval₂_sub, eval₂_C] at a3
  exact ((norm_sub_le_max_norm_sub _ _ _).trans (max_le a2 a3)).trans_lt hM2

theorem norm_le_norm_of_isCenterRingShift {P Q : C.R →ₐ[k] Ω} {b : Ω} {s : ℝ} (hs : s < 1) (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖)
    (hG : IsGaussOfRadius (P : C.R →+* Ω) b s) (h : IsCenterRingShift C j P b s Q) (f : C.R) : ‖(f : Ω)‖ ≤ ‖Q f‖ := by
  by_cases hf : (f : Ω) = 0
  · simp [hf]
  have hs0 : 0 ≤ s := hG.1 ▸ norm_nonneg b
  obtain ⟨N, hN⟩ := exists_pow_pow_lt p hs0 hs (norm_pos_iff.2 hf)
  obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
  have a1 := (hF P Q b s hs (fun g => (hP g).trans_le (normValuation_le_iff.1 (C.valuation_le_one g.2))) h).trans_lt hN
  have a2 := hG.2 F 0
  rw [h0, pow_zero, mul_one] at a2
  have a3 : ‖(f : Ω)‖ ≤ ‖F.eval₂ (P : C.R →+* Ω) b‖ := (hP f).symm.trans_le a2
  rw [norm_eq_of_norm_sub_lt (a1.trans_le a3)]
  exact a3

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies

end GaussOfRadius

section CenterRingRestriction

open IntermediateField Cardinal Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem norm_div_sub_div_le {n d n' d' : Ω} {θ : ℝ} (hθ : θ < 1) (hd : d ≠ 0) (h1 : ‖n' - n‖ ≤ θ * ‖n‖) (h2 : ‖d' - d‖ ≤ θ * ‖d‖) :
    ‖n' / d' - n / d‖ ≤ θ * ‖n / d‖ := by
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have e : ‖d'‖ = ‖d‖ := norm_eq_of_norm_sub_lt (h2.trans_lt (by nlinarith))
  have hd' : d' ≠ 0 := by rw [← norm_pos_iff, e]; exact hd0
  have : n' / d' - n / d = ((n' - n) * d - n * (d' - d)) / (d' * d) := by field_simp; ring
  rw [this, norm_div, norm_mul, e, norm_div, div_le_iff₀ (by positivity)]
  have e2 : θ * (‖n‖ / ‖d‖) * (‖d‖ * ‖d‖) = θ * ‖n‖ * ‖d‖ := by field_simp
  rw [e2]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul_of_nonneg_right h1 hd0.le
  · nlinarith [norm_nonneg n]

theorem norm_sum_lt {α : Type*} (s : Finset α) (f : α → Ω) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem exists_lt_one_le_mul_and_le_mul {x n y d : ℝ} (hx : x < n ∨ (x ≤ 0 ∧ 0 ≤ n)) (hy : y < d) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ x ≤ θ * n ∧ y ≤ θ * d := by
  have hd : 0 < d := hy0.trans_lt hy
  rcases hx with hx | hx
  · have hn : 0 < n := hx0.trans_lt hx
    refine ⟨max (x / n) (y / d), le_max_of_le_left (by positivity), max_lt ((div_lt_one hn).2 hx) ((div_lt_one hd).2 hy),
      (div_le_iff₀ hn).1 (le_max_left _ _), (div_le_iff₀ hd).1 (le_max_right _ _)⟩
  · exact ⟨y / d, by positivity, (div_lt_one hd).2 hy, hx.1.trans (by have := hx.2; positivity), (div_le_iff₀ hd).1 le_rfl⟩

variable (C : ValuationChart (normValuation Ω) K)

def toField (f : C.R) : K := ⟨f, C.mem_of_mem_centerRing f.2⟩
theorem centerRing_le_toSubalgebra : C.R ≤ K.toSubalgebra := fun _ hf => C.mem_of_mem_centerRing hf
def restrictToCenterRing (P : K →ₐ[k] Ω) : C.R →ₐ[k] Ω := P.comp (Subalgebra.inclusion (centerRing_le_toSubalgebra C))
theorem restrictToCenterRing_apply (P : K →ₐ[k] Ω) (f : C.R) : restrictToCenterRing C P f = P (toField C f) := rfl

theorem exists_eq_toField_div (f : K) : ∃ n d : C.R, (d : Ω) ≠ 0 ∧ f = toField C n / toField C d := by
  obtain ⟨g, hg, h, hh, h0, e⟩ := C.exists_eq_div f.2
  exact ⟨⟨g, hg⟩, ⟨h, hh⟩, h0, Subtype.ext (by simpa [toField] using e)⟩

theorem exists_restrictToCenterRing_eq (Q : C.R →ₐ[k] Ω) (hQ : ∀ f : C.R, (f : Ω) ≠ 0 → Q f ≠ 0) : ∃ Q' : K →ₐ[k] Ω, restrictToCenterRing C Q' = Q := by
  letI : Algebra C.R K := (Subalgebra.inclusion (centerRing_le_toSubalgebra C)).toRingHom.toAlgebra
  have ha : ∀ f : C.R, algebraMap C.R K f = toField C f := fun _ => rfl
  haveI : IsScalarTower k C.R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul C.R K := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective (centerRing_le_toSubalgebra C))
  haveI : IsFractionRing C.R K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨n, d, -, e⟩ := exists_eq_toField_div C z; exact ⟨n, d, e⟩
  have hi : Function.Injective Q := (injective_iff_map_eq_zero Q).2 fun f h => by
    by_contra h0; exact hQ f (fun e => h0 (Subtype.ext e)) h
  exact ⟨IsFractionRing.liftAlgHom hi, AlgHom.ext fun f => IsFractionRing.lift_algebraMap hi f⟩

theorem eq_of_restrictToCenterRing_eq {Q Q' : K →ₐ[k] Ω} (h : restrictToCenterRing C Q = restrictToCenterRing C Q') : Q = Q' := by
  ext f
  obtain ⟨n, d, -, rfl⟩ := exists_eq_toField_div C f
  rw [map_div₀, map_div₀, ← restrictToCenterRing_apply, ← restrictToCenterRing_apply, h]; rfl

theorem norm_restrictToCenterRing_apply {P : K →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (f : C.R) : ‖restrictToCenterRing C P f‖ = ‖(f : Ω)‖ :=
  congrArg NNReal.toReal (hP (toField C f))

theorem isCentred_of_norm_eq {P : C.R →ₐ[k] Ω} (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖) : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsCentred (normValuation Ω) C P := fun f =>
  ⟨normValuation_le_iff.2 ((hP f).trans_le (normValuation_le_iff.1 (C.valuation_le_one f.2))), fun h => normValuation_lt_iff.2 ((hP f).trans_lt (normValuation_lt_iff.1 h))⟩

theorem sameGraded_of_norm_sub_lt {P Q : K →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P)
    (h : ∀ f : C.R, (f : Ω) ≠ 0 → ‖restrictToCenterRing C Q f - restrictToCenterRing C P f‖ < ‖(f : Ω)‖) : Desingularization.AbsorbingWords.SameGraded P Q := by
  intro f hf
  obtain ⟨n, d, hd, rfl⟩ := exists_eq_toField_div C f
  have hn : (n : Ω) ≠ 0 := fun e => hf (by rw [show toField C n = 0 from Subtype.ext e, zero_div])
  obtain ⟨θ, -, h1, h2, h3⟩ := exists_lt_one_le_mul_and_le_mul (Or.inl (h n hn)) (h d hd) (norm_nonneg _) (norm_nonneg _)
  rw [← norm_restrictToCenterRing_apply C hP] at h2 h3
  have hd' : restrictToCenterRing C P d ≠ 0 := by rw [← norm_pos_iff, norm_restrictToCenterRing_apply C hP]; exact norm_pos_iff.2 hd
  have hn' : restrictToCenterRing C P n ≠ 0 := by rw [← norm_pos_iff, norm_restrictToCenterRing_apply C hP]; exact norm_pos_iff.2 hn
  rw [map_div₀, map_div₀]
  refine (norm_div_sub_div_le h1 hd' h2 h3).trans_lt ?_
  have : 0 < ‖restrictToCenterRing C P n / restrictToCenterRing C P d‖ := norm_pos_iff.2 (div_ne_zero hn' hd')
  exact (mul_lt_iff_lt_one_left this).2 h1

variable (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (j : Fin C.c)
include hk

theorem norm_toField_sub_lt_of_isCenterRingShift {Q : K →ₐ[k] Ω} {b : Ω} {r : ℝ} (hr : r < 1) (hG : IsGaussOfRadius (K.val : K →+* Ω) b r)
    (h : IsCenterRingShift C j (restrictToCenterRing C K.val) b r (restrictToCenterRing C Q)) (hiso : ∀ f : K, ‖Q f‖ = ‖(f : Ω)‖) (f : C.R) (hf : (f : Ω) ≠ 0)
    (F : Polynomial C.R) (h0 : F.coeff 0 = f) (hF : ‖Q (toField C f) - F.eval₂ (restrictToCenterRing C K.val : C.R →+* Ω) b‖ < ‖(f : Ω)‖)
    (hc : ∀ e, ‖((F.coeff e : C.R) : Ω)‖ * r ^ e ≤ ‖(f : Ω)‖) : ‖Q (toField C f) - f‖ < ‖(f : Ω)‖ := by
  classical
  have hf0 : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hf
  have hr0 : 0 ≤ r := hG.1 ▸ norm_nonneg b
  let S := (Finset.range (F.natDegree + 1)).filter fun e => ‖((F.coeff e : C.R) : Ω)‖ * r ^ e = ‖(f : Ω)‖
  have hS0 : 0 ∈ S := by simp [S, h0]
  set m := S.max' ⟨0, hS0⟩ with hm
  have hmS : m ∈ S := S.max'_mem _
  have hmle : m < F.natDegree + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hmS).1
  have hmeq := (Finset.mem_filter.1 hmS).2
  have htail : ‖F.eval₂ (restrictToCenterRing C K.val : C.R →+* Ω) b - ∑ e ∈ Finset.range (m + 1), ((F.coeff e : C.R) : Ω) * b ^ e‖ <
      ‖(f : Ω)‖ := by
    rw [eval₂_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hmle)]
    erw [add_sub_cancel_left]
    refine norm_sum_lt _ _ hf0 fun e he => ?_
    rw [norm_mul, norm_pow, hG.1]
    refine lt_of_le_of_ne (hc e) fun e1 => ?_
    have := S.le_max' e (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_Ico.1 he).2, e1⟩)
    have := (Finset.mem_Ico.1 he).1
    omega
  have happ := (norm_sub_le_max_norm_sub _ _ _).trans_lt (max_lt hF htail)
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0] at happ; simpa [h0] using happ
  exfalso
  let fK := toField C f
  have hfK : fK ≠ 0 := fun e => hf (congrArg Subtype.val e)
  let q : Polynomial K := ∑ e ∈ Finset.range (m + 1), monomial e (toField C (F.coeff e) / fK)
  have hqc : q.coeff m = toField C (F.coeff m) / fK := by simp [q, Finsupp.single_apply]
  have hqn : ‖((q.coeff m : K) : Ω)‖ * r ^ m = 1 := by
    rw [hqc]; push_cast; rw [norm_div, div_mul_eq_mul_div]; exact (div_eq_one_iff_eq hf0.ne').2 hmeq
  have hqd : q.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)))
    fun e => by rw [e] at hqn; simp at hqn
  have hqv : ‖Q fK / f - q.eval₂ (K.val : K →+* Ω) b‖ < 1 := by
    have : q.eval₂ (K.val : K →+* Ω) b = (∑ e ∈ Finset.range (m + 1), ((F.coeff e : C.R) : Ω) * b ^ e) / f := by
      simp only [q, eval₂_finsetSum, eval₂_monomial, Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [fK, toField, div_mul_eq_mul_div]
    rw [this, ← sub_div, norm_div, div_lt_one hf0]; exact happ
  obtain ⟨n, hn, α, hα⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C f (C.mem_of_mem_centerRing f.2) hf
  have hx0 : laurentMonomial C.x α ≠ 0 := laurentMonomial_ne_zero C.monomialCoords_ne_zero α
  let μ : K := ∏ i, toField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C (Sum.inl i)) ^ α i
  have hμ : (μ : Ω) = laurentMonomial C.x α := by
    show K.val μ = _
    simp only [μ, map_prod, map_zpow₀]; rfl
  have hQμ : Q μ = μ := by
    have : ∀ i, Q (toField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C (Sum.inl i))) = toField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C (Sum.inl i)) := fun i => by
      have := h.2 (Sum.inl i); simpa [restrictToCenterRing_apply] using this
    rw [hμ]; simp only [μ, map_prod, map_zpow₀, this]; rfl
  let φ : K := fK ^ n / μ
  have hφ : ‖(φ : Ω)‖ = 1 := by
    have := congrArg NNReal.toReal hα
    simp only [NNReal.coe_pow, coe_normValuation] at this
    simp only [φ]; push_cast
    rw [norm_div, norm_pow, hμ]; exact (div_eq_one_iff_eq (norm_ne_zero_iff.2 hx0)).2 this
  obtain ⟨G, hGm, hGc, hGv⟩ := C.res_int φ φ.2 (normValuation_le_iff.2 hφ.le)
  let GK : Polynomial K := ∑ e ∈ Finset.range (G.natDegree + 1), monomial e (toField C ⟨G.coeff e, hGc e⟩)
  have hGK : GK.map (K.val : K →+* Ω) = G := by
    conv_rhs => rw [G.as_sum_range]
    simp [GK, Polynomial.map_sum, toField]
  have hinj : Function.Injective (K.val : K →+* Ω) := (K.val : K →+* Ω).injective
  have hGKm : GK.Monic := monic_of_injective hinj (hGK ▸ hGm)
  have hQφ : Q φ = φ * (Q fK / f) ^ n := by
    have e0 : (φ : Ω) = (f : Ω) ^ n / laurentMonomial C.x α := by rw [← hμ]; simp only [φ]; push_cast; rfl
    rw [e0]; simp only [φ, map_div₀, map_pow, hQμ, hμ]; rw [div_pow]; field_simp
  have hQ1 : ‖Q fK / f‖ = 1 := by rw [norm_div, hiso]; exact div_self hf0.ne'
  set y := q.eval₂ (K.val : K →+* Ω) b with hy
  have hy1 : ‖y‖ ≤ 1 := by
    have := norm_sub_le_max_norm_sub y (Q fK / f) 0
    rw [sub_zero, sub_zero, norm_sub_rev] at this; exact this.trans (max_le hqv.le hQ1.le)
  have powc : ∀ {u v : Ω}, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ e : ℕ, ‖u ^ e - v ^ e‖ ≤ ‖u - v‖ := fun {u v} hu hv e => by
    induction e with
    | zero => simp
    | succ e ih =>
      have : u ^ (e + 1) - v ^ (e + 1) = u * (u ^ e - v ^ e) + (u - v) * v ^ e := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
      · nlinarith [norm_nonneg (u ^ e - v ^ e), norm_nonneg u]
      · rw [norm_pow]; nlinarith [norm_nonneg (u - v), pow_le_one₀ (norm_nonneg v) hv (n := e)]
  have hz : ‖(φ : Ω) * y ^ n - Q φ‖ < 1 := by
    rw [hQφ, ← mul_sub, norm_mul, hφ, one_mul]
    exact (powc hy1 hQ1.le n).trans_lt (by rwa [norm_sub_rev])
  have hz1 : ‖(φ : Ω) * y ^ n‖ ≤ 1 := by rw [norm_mul, hφ, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1
  have hv1 : ‖Q (GK.eval φ)‖ < 1 := by
    rw [hiso]
    have : ((GK.eval φ : K) : Ω) = G.eval (φ : Ω) := by
      rw [← hGK, eval_map]; exact (eval₂_at_apply (K.val : K →+* Ω) φ).symm
    rw [this]; exact normValuation_lt_iff.1 hGv
  have hv2 : ‖GK.eval₂ (K.val : K →+* Ω) (φ * y ^ n) - Q (GK.eval φ)‖ < 1 := by
    simp only [GK, eval₂_finsetSum, eval₂_monomial, eval_finsetSum, eval_monomial, map_sum, map_mul, map_pow]
    rw [← Finset.sum_sub_distrib]
    refine norm_sum_lt _ _ one_pos fun e _ => ?_
    set g : C.R := ⟨G.coeff e, hGc e⟩
    have a1 : ‖Q (toField C g) - g‖ < 1 := (h.1 g).trans_lt hr
    have a2 : ‖(g : Ω)‖ ≤ 1 := normValuation_le_iff.1 (C.valuation_le_one g.2)
    have a3 : ‖Q φ‖ ≤ 1 := (hiso φ).trans_le hφ.le
    have e1 : (K.val : K →+* Ω) (toField C g) * (φ * y ^ n) ^ e - Q (toField C g) * Q φ ^ e =
        g * ((φ * y ^ n) ^ e - Q φ ^ e) - (Q (toField C g) - g) * Q φ ^ e := by
      have : (K.val : K →+* Ω) (toField C g) = g := rfl
      rw [this]; ring
    rw [e1]
    refine (norm_sub_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
    · have := (powc hz1 a3 e).trans_lt hz
      nlinarith [norm_nonneg (g : Ω), norm_nonneg (((φ : Ω) * y ^ n) ^ e - Q φ ^ e)]
    · rw [norm_pow]; nlinarith [norm_nonneg (Q (toField C g) - g), pow_le_one₀ (norm_nonneg _) a3 (n := e), pow_nonneg (norm_nonneg (Q φ)) e]
  let I : Polynomial K := Polynomial.C φ * q ^ n
  have hφ0 : φ ≠ 0 := fun e => by rw [e] at hφ; simp at hφ
  have hId : I.natDegree = n * m := by rw [natDegree_C_mul hφ0, natDegree_pow, hqd]
  have hIl : I.leadingCoeff = φ * q.coeff m ^ n := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff, hqd]
  have hH := hG.2 (GK.comp I) (GK.comp I).natDegree
  rw [coeff_natDegree, leadingCoeff_comp (by rw [hId]; positivity), hGKm.leadingCoeff, one_mul, natDegree_comp, hId, hIl,
    eval₂_comp] at hH
  have e2 : I.eval₂ (K.val : K →+* Ω) b = φ * y ^ n := by simp [I, eval₂_mul, eval₂_pow, hy]
  have e3 : ‖(K.val : K →+* Ω) ((φ * q.coeff m ^ n) ^ GK.natDegree)‖ * r ^ (GK.natDegree * (n * m)) = 1 := by
    have : (K.val : K →+* Ω) ((φ * q.coeff m ^ n) ^ GK.natDegree) = ((φ : Ω) * ((q.coeff m : K) : Ω) ^ n) ^ GK.natDegree := by
      simp
    rw [this, norm_pow, norm_mul, hφ, one_mul, norm_pow, mul_comm GK.natDegree, pow_mul, ← mul_pow, mul_comm n, pow_mul,
      ← mul_pow, hqn, one_pow, one_pow]
  rw [e2, e3] at hH
  have := norm_sub_le_max_norm_sub (GK.eval₂ (K.val : K →+* Ω) (φ * y ^ n)) (Q (GK.eval φ)) 0
  rw [sub_zero, sub_zero] at this
  exact absurd (hH.trans this) (not_le.2 (max_lt hv2 hv1))

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies

end CenterRingRestriction

section SeparatingRadius

open IntermediateField Cardinal Polynomial Filter Topology
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (j : Fin C.c)

def ShiftsOfRadiusAreGradedTrivial (s : ℝ) : Prop := ∀ (P Q : C.R →ₐ[k] Ω) (b : Ω), (∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖) → ‖b‖ ≤ s → IsCenterRingShift C j P b s Q →
  ∀ f : C.R, (f : Ω) ≠ 0 → ‖Q f - P f‖ < ‖(f : Ω)‖

theorem IsCenterRingShift.mono {P Q : C.R →ₐ[k] Ω} {b : Ω} {β β' : ℝ} (h : IsCenterRingShift C j P b β Q) (hβ : β ≤ β') : IsCenterRingShift C j P b β' Q :=
  ⟨fun f => (h.1 f).trans hβ, h.2⟩

theorem isGaussOfRadius_restrictToCenterRing {P : K →ₐ[k] Ω} {b : Ω} {s : ℝ} (h : IsGaussOfRadius (P : K →+* Ω) b s) : IsGaussOfRadius (restrictToCenterRing C P : C.R →+* Ω) b s :=
  h.comp (Subalgebra.inclusion (centerRing_le_toSubalgebra C) : C.R →+* K)

theorem norm_restrictToCenterRing_val (f : C.R) : ‖restrictToCenterRing C K.val f‖ = ‖(f : Ω)‖ := rfl

theorem exists_isGaussOfRadius {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (hK : #K < c) {s : ℝ} (hs : 0 < s) : ∃ b, IsGaussOfRadius (K.val : K →+* Ω) b s := by
  obtain ⟨b, hb⟩ := hB.gauss K hK 1 (fun _ => ⟨s, hs.le⟩) fun _ => hs
  have : b = ![b 0] := by funext i; fin_cases i; rfl
  rw [this] at hb
  exact ⟨b 0, isGaussOfRadius_of_isGaussTuple hb⟩

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) [PerfectField k]
  [CompleteSpace Ω]
include hk p

theorem isCenterRingShift_norm_radius {P Q : C.R →ₐ[k] Ω} (hP : ∀ f : C.R, ‖P f‖ = ‖(f : Ω)‖) {b : Ω} {β : ℝ} (hb : ‖b‖ < 1) (hβ : β < 1)
    (h : IsCenterRingShift C j P b β Q) : IsCenterRingShift C j P b ‖b‖ Q := by
  obtain ⟨Q₀, h0, hu⟩ := exists_isCenterRingShift_unique p hk C j P (isCentred_of_norm_eq C hP) b hb
  rwa [hu Q β hβ h]

theorem exists_isCenterRingShift {b : Ω} {s : ℝ} (hs : s < 1) (hG : IsGaussOfRadius (K.val : K →+* Ω) b s) :
    ∃ Q : K →ₐ[k] Ω, IsCenterRingShift C j (restrictToCenterRing C K.val) b s (restrictToCenterRing C Q) := by
  obtain ⟨Q₀, h0, -⟩ := exists_isCenterRingShift_unique p hk C j (restrictToCenterRing C K.val) (isCentred_of_norm_eq C (norm_restrictToCenterRing_val C)) b (hG.1.trans_lt hs)
  rw [hG.1] at h0
  obtain ⟨Q, rfl⟩ := exists_restrictToCenterRing_eq C Q₀ fun f hf => by
    rw [← norm_pos_iff]; exact (norm_pos_iff.2 hf).trans_le (norm_le_norm_of_isCenterRingShift p hk C j hs (norm_restrictToCenterRing_val C) (isGaussOfRadius_restrictToCenterRing C hG) h0 f)
  exact ⟨Q, h0⟩

omit [PerfectField k] [CompleteSpace Ω] in
theorem shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift {b : Ω} {s : ℝ} (hs : s < 1) (hG : IsGaussOfRadius (K.val : K →+* Ω) b s) {Q : C.R →ₐ[k] Ω}
    (h : IsCenterRingShift C j (restrictToCenterRing C K.val) b s Q) (hQ : ∀ f : C.R, (f : Ω) ≠ 0 → ‖Q f - f‖ < ‖(f : Ω)‖) : ShiftsOfRadiusAreGradedTrivial C j s :=
  fun _ _ _ hP hb h' f hf => (norm_sub_le_of_isCenterRingShift p hk C j hs (norm_restrictToCenterRing_val C) hP (isGaussOfRadius_restrictToCenterRing C hG) hb h h' f).trans_lt (hQ f hf)

theorem norm_sub_lt_of_norm_coords_sub_le {g : Subfield Ω} (hE : HasLocalMonomialization g (normValuation Ω) K) (C' : ValuationChart (normValuation Ω) K) (hG : C'.IsCenterOfFiniteType g) (hle : C'.infLogJacobianNorm ≤ 1)
    (Q : K →ₐ[k] Ω) (δ : ℝ≥0) (hδ : δ < C'.infLogJacobianNorm ^ 2) (θ : ℝ) (hθ : θ < 1) (h1 : ∀ f : C'.R, ‖Q (toField C' f) - f‖ ≤ θ)
    (h2 : ∀ i, ‖Q (toField C' (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C' i)) - C'.coords i‖ ≤ δ * ‖C'.logNormalizer i‖) (f : K) (hf : f ≠ 0) : ‖Q f - f‖ < ‖(f : Ω)‖ := by
  have hLogJacobianPointProps := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.logJacobian_and_point_properties_of_perfectField p (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP (w := normValuation Ω) p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.monomialProperties_of_charP p hk)
    (letI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)).2.2.2.2.2.2.2.2
  obtain ⟨Q', hQ', hb⟩ := hLogJacobianPointProps g K hE C' hG (centerRing_le_toSubalgebra C') Ω (normValuation Ω) (ValuationTransport.isCompleteValuation_nnnormValuation Ω) K.val (restrictToCenterRing C' Q) δ (fun _ => rfl)
    ⟨⟨θ.toNNReal, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hθ zero_lt_one,
      fun f => normValuation_le_iff.2 ((h1 f).trans (Real.le_coe_toNNReal θ))⟩, fun i f n e en => by
        have : f = Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C' i := Subtype.ext e
        subst this
        refine normValuation_le_iff.2 ((h2 i).trans (le_of_eq ?_))
        rw [← en]; rfl⟩ hδ
  have e : Q' = Q := eq_of_restrictToCenterRing_eq C' (AlgHom.ext hQ')
  have h := hb f
  rw [e, ← NNReal.coe_le_coe] at h
  simp only [NNReal.coe_mul, coe_normValuation] at h
  have h0 : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 fun e => hf (Subtype.ext e)
  have a1 : (δ : ℝ) < C'.infLogJacobianNorm ^ 2 := by exact_mod_cast hδ
  have a2 : (C'.infLogJacobianNorm : ℝ) ≤ 1 := by exact_mod_cast hle
  have a3 : (0 : ℝ) ≤ C'.infLogJacobianNorm := NNReal.coe_nonneg _
  have a4 : (0 : ℝ) ≤ δ := NNReal.coe_nonneg _
  have h' : ‖Q f - f‖ * C'.infLogJacobianNorm ≤ δ * ‖(f : Ω)‖ := h
  by_contra hn
  have := not_lt.1 hn
  have a5 : (δ : ℝ) < C'.infLogJacobianNorm := by nlinarith
  nlinarith

theorem existsSeparatingRadius : ExistsSeparatingRadius k Ω := by
  classical
  intro c hB g K hK hE hT C hCG j
  have hC4 := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.logJacobian_and_point_properties_of_perfectField p (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP (w := normValuation Ω) p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.monomialProperties_of_charP p hk)
    (letI := Desingularization.PerfectBaseField.of_perfectField k; Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUniqueDualDerivations_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_charP p hk) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)
  obtain ⟨hE1, -, hE3, hE4⟩ := hC4.2.2.1 g K hE C hCG
  haveI : CharP K p := (RingHom.charP_iff_charP K.val.toRingHom p).2 inferInstance
  let y := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C (Sum.inr (Sum.inl j))
  have hy1 : ‖(y : Ω)‖ < 1 := normValuation_lt_iff.1 (C.y_mem j).2
  have hy0 : (y : Ω) ≠ 0 := fun e => FrobeniusComponents.ne_zero_of_isPBasis (p := p) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_coordInField (p := p) C))
    ((Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C).symm (Sum.inr (Sum.inl j))) (Subtype.ext (by
      rw [Function.comp_apply, Equiv.apply_symm_apply]; exact e))
  let A : Set ℝ := {s | 0 < s ∧ s < 1 ∧ ShiftsOfRadiusAreGradedTrivial C j s}
  have hub : ∀ s ∈ A, s ≤ ‖(y : Ω)‖ := fun s hs => by
    obtain ⟨b, hG⟩ := exists_isGaussOfRadius hB hK hs.1
    obtain ⟨Q, h⟩ := exists_isCenterRingShift C j p hk hs.2.1 hG
    have := hs.2.2 _ _ b (norm_restrictToCenterRing_val C) hG.1.le h y hy0
    rw [h.2, if_pos rfl, add_sub_cancel_left, hG.1] at this
    exact this.le
  have hdown : ∀ s ∈ A, ∀ s', s' ≤ s → ShiftsOfRadiusAreGradedTrivial C j s' := fun s hs s' h P Q b hP hb h' =>
    hs.2.2 P Q b hP (hb.trans h) (h'.mono C j h)
  have hne : A.Nonempty := by
    have e0 : (0 : ℝ≥0) < C.infLogJacobianNorm ^ 2 := pow_pos (hE3 hT) 2
    obtain ⟨δ, h0, hδ⟩ := exists_between e0
    have hδ1 : (δ : ℝ) < 1 := by exact_mod_cast hδ.trans_le (pow_le_one₀ zero_le' hE1)
    obtain ⟨b, hG⟩ := exists_isGaussOfRadius hB hK (s := δ) (by exact_mod_cast h0)
    obtain ⟨Q, h⟩ := exists_isCenterRingShift C j p hk hδ1 hG
    refine ⟨δ, by exact_mod_cast h0, hδ1, shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift C j p hk hδ1 hG h fun f hf => ?_⟩
    refine norm_sub_lt_of_norm_coords_sub_le p hk hE C hCG hE1 Q δ hδ δ hδ1 h.1 (fun i => ?_) (toField C f) fun e => hf (congrArg Subtype.val e)
    have := h.2 i
    rw [restrictToCenterRing_apply] at this
    rw [this]
    erw [add_sub_cancel_left]
    split_ifs with hi
    · subst hi; simp [ValuationChart.logNormalizer, hG.1]
    · rw [norm_zero]; positivity
  set r := sSup A with hr
  have hbd : BddAbove A := ⟨_, hub⟩
  have hr0 : 0 < r := by obtain ⟨s, hs⟩ := hne; exact hs.1.trans_le (le_csSup hbd hs)
  have hr1 : r < 1 := (csSup_le hne hub).trans_lt hy1
  have hlt : ∀ s, s < r → ShiftsOfRadiusAreGradedTrivial C j s := fun s hs => by
    obtain ⟨s', h1, h2⟩ := exists_lt_of_lt_csSup hne hs; exact hdown s' h1 s h2.le
  obtain ⟨b, hG⟩ := exists_isGaussOfRadius hB hK hr0
  obtain ⟨Q, hQ⟩ := exists_isCenterRingShift C j p hk hr1 hG
  have hone : ∀ f : C.R, ‖(f : Ω)‖ ≤ 1 := fun f => normValuation_le_iff.1 (C.valuation_le_one f.2)
  have weak : ∀ f : C.R, (f : Ω) ≠ 0 → ∃ F : Polynomial C.R, F.coeff 0 = f ∧
      ‖Q (toField C f) - F.eval₂ (restrictToCenterRing C K.val : C.R →+* Ω) b‖ < ‖(f : Ω)‖ ∧
      ∀ e, ‖((F.coeff e : C.R) : Ω)‖ * r ^ e ≤ ‖(f : Ω)‖ := fun f hf => by
    obtain ⟨N, hN⟩ := exists_pow_pow_lt p hr0.le hr1 (norm_pos_iff.2 hf)
    obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
    refine ⟨F, h0, (hF _ _ b r hr1 hone hQ).trans_lt hN, fun e => ?_⟩
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [h0]
    have hc : Tendsto (fun s : ℝ => ‖((F.coeff e : C.R) : Ω)‖ * s ^ e) (𝓝[<] r) (𝓝 (‖((F.coeff e : C.R) : Ω)‖ * r ^ e)) :=
      ((continuous_const.mul (continuous_pow e)).tendsto r).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hr0] with s hs
    obtain ⟨b', hG'⟩ := exists_isGaussOfRadius hB hK hs.1
    obtain ⟨Q', h'⟩ := exists_isCenterRingShift C j p hk (hs.2.trans hr1) hG'
    have := norm_coeff_mul_pow_le_of_isGaussOfRadius C (isGaussOfRadius_restrictToCenterRing C hG') h0 (((hF _ _ b' r hr1 hone (h'.mono C j hs.2.le))).trans hN.le)
      (hlt s hs.2 _ _ b' (norm_restrictToCenterRing_val C) hG'.1.le h' f hf).le e
    rwa [coeff_sub, coeff_C_ne_zero he.ne', sub_zero] at this
  have hisoR : ∀ f : C.R, ‖Q (toField C f)‖ = ‖(f : Ω)‖ := fun f => by
    by_cases hf : (f : Ω) = 0
    · rw [show toField C f = 0 from Subtype.ext hf, map_zero, hf]
    refine le_antisymm ?_ (norm_le_norm_of_isCenterRingShift p hk C j hr1 (norm_restrictToCenterRing_val C) (isGaussOfRadius_restrictToCenterRing C hG) hQ f)
    obtain ⟨F, -, h1, h2⟩ := weak f hf
    have := norm_sub_le_max_norm_sub (Q (toField C f)) (F.eval₂ (restrictToCenterRing C K.val : C.R →+* Ω) b) 0
    rw [sub_zero, sub_zero] at this
    exact this.trans (max_le h1.le (norm_eval₂_le_of_norm_coeff_mul_pow_le _ F b hG.1.le (norm_nonneg _) h2))
  have hiso : ∀ f : K, ‖Q f‖ = ‖(f : Ω)‖ := fun f => by
    obtain ⟨n, d, -, rfl⟩ := exists_eq_toField_div C f
    rw [map_div₀, norm_div, hisoR, hisoR]; push_cast; rw [norm_div]; rfl
  have hgood : ShiftsOfRadiusAreGradedTrivial C j r := shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift C j p hk hr1 hG hQ fun f hf => by
    obtain ⟨F, h0, h1, h2⟩ := weak f hf
    exact norm_toField_sub_lt_of_isCenterRingShift C hk j hr1 hG hQ hiso f hf F h0 h1 h2
  refine ⟨⟨r, hr0.le⟩, hr0, hr1, fun P b' hP hb' => ?_, fun P b' Q' hP hG' hS hN => ?_⟩
  · have hb : ‖b'‖ ≤ r := hb'
    obtain ⟨Q₀, h0, -⟩ := exists_isCenterRingShift_unique p hk C j (restrictToCenterRing C P) (isCentred_of_norm_eq C (norm_restrictToCenterRing_apply C hP)) b' (hb.trans_lt hr1)
    have hs := hgood _ _ b' (norm_restrictToCenterRing_apply C hP) hb (h0.mono C j hb)
    obtain ⟨Q', rfl⟩ := exists_restrictToCenterRing_eq C Q₀ fun f hf e => by
      have := hs f hf; rw [e, zero_sub, norm_neg, norm_restrictToCenterRing_apply C hP] at this; exact lt_irrefl _ this
    refine ⟨Q', ⟨⟨r, hr1, fun f hf => (h0.1 ⟨f, hf⟩).trans hb⟩, fun i f e => ?_⟩, sameGraded_of_norm_sub_lt C hP hs⟩
    have : f = toField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C i) := Subtype.ext e
    rw [this]; exact h0.2 i
  · obtain ⟨θ₀, hθ₀, hN⟩ := hN
    obtain ⟨⟨β, hβ, hS1⟩, hS2⟩ := hS
    have hG1 := isGaussOfRadius_of_isGaussTuple hG'
    have hsh : IsCenterRingShift C j (restrictToCenterRing C P) b' r (restrictToCenterRing C Q') := by
      have := isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_apply C hP) (hG1.1.trans_lt hr1) hβ
        (Q := restrictToCenterRing C Q') ⟨fun f => hS1 (toField C f) f.2, fun i => hS2 i _ rfl⟩
      rwa [hG1.1] at this
    set θ := max θ₀ r with hθ
    have hθ1 : θ < 1 := max_lt hθ₀ hr1
    have hθ0 : 0 < θ := hr0.trans_le (le_max_right _ _)
    have hnear : ∀ f : C.R, ‖restrictToCenterRing C Q f - restrictToCenterRing C K.val f‖ ≤ θ * ‖(f : Ω)‖ := fun f =>
      (norm_sub_le_of_isCenterRingShift p hk C j hr1 (norm_restrictToCenterRing_apply C hP) (norm_restrictToCenterRing_val C) (isGaussOfRadius_restrictToCenterRing C hG1) hG.1.le hsh hQ f).trans ((hN (toField C f)).trans (by
        rw [← restrictToCenterRing_apply, norm_restrictToCenterRing_apply C hP]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    obtain ⟨θ', hθ', hθ'1⟩ := exists_between hθ1
    obtain ⟨δ, rfl⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = θ' := ⟨θ'.toNNReal, Real.coe_toNNReal _ (hθ0.trans hθ').le⟩
    set θ' : ℝ := (δ : ℝ)
    obtain ⟨C', hLE, hC'⟩ := hE4 hT (NNReal.sqrt δ) (by
      rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact hθ'1)
    have hG'' : C'.IsCenterOfFiniteType g := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk g K C').2 C hCG hLE
    have hδ : δ < C'.infLogJacobianNorm ^ 2 := by
      rwa [← NNReal.sqrt_sq C'.infLogJacobianNorm, NNReal.sqrt_lt_sqrt] at hC'
    obtain ⟨r₁, hr₁, hr₁1⟩ := exists_between hr1
    have ev1 : ∀ f : C.R, ∀ᶠ s in 𝓝 r, ∀ b' (Q' : K →ₐ[k] Ω), ‖b'‖ ≤ s → IsCenterRingShift C j (restrictToCenterRing C K.val) b' s (restrictToCenterRing C Q') →
        ‖Q' (toField C f) - f‖ ≤ θ' * ‖(f : Ω)‖ := fun f => by
      by_cases hf : (f : Ω) = 0
      · exact Eventually.of_forall fun s b' Q' _ _ => by rw [show toField C f = 0 from Subtype.ext hf, hf]; simp
      have hf0 := norm_pos_iff.2 hf
      obtain ⟨N, hN⟩ := exists_pow_pow_lt p (hr0.trans hr₁).le hr₁1 (mul_pos hθ0 hf0)
      obtain ⟨F, h0, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
      have hc := norm_coeff_mul_pow_le_of_isGaussOfRadius C (isGaussOfRadius_restrictToCenterRing C hG) h0 ((hF _ _ b r₁ hr₁1 hone (hQ.mono C j hr₁.le)).trans hN.le) (hnear f)
      set G := F - Polynomial.C f
      have lt1 : θ * ‖(f : Ω)‖ < θ' * ‖(f : Ω)‖ := mul_lt_mul_of_pos_right hθ' hf0
      have e1 : ∀ᶠ s in 𝓝 r, ∀ e ∈ Finset.range (G.natDegree + 1), ‖((G.coeff e : C.R) : Ω)‖ * s ^ e < θ' * ‖(f : Ω)‖ :=
        (eventually_all_finset _).2 fun e _ =>
          ((continuous_const.mul (continuous_pow e)).tendsto r).eventually (gt_mem_nhds ((hc e).trans_lt lt1))
      filter_upwards [e1, gt_mem_nhds hr₁] with s h1 h2 b' Q' hb' h'
      have a1 := (hF _ _ b' r₁ hr₁1 hone (h'.mono C j h2.le)).trans (hN.le.trans lt1.le)
      have a2 := norm_eval₂_le_of_norm_coeff_mul_pow_le (restrictToCenterRing C K.val : C.R →+* Ω) G b' hb' (M := θ' * ‖(f : Ω)‖) ((mul_pos hθ0 hf0).le.trans lt1.le)
        fun e => by
          by_cases he : e ∈ Finset.range (G.natDegree + 1)
          · exact (h1 e he).le
          · rw [coeff_eq_zero_of_natDegree_lt (by simpa using he), map_zero, norm_zero, zero_mul]
            exact (mul_pos hθ0 hf0).le.trans lt1.le
      rw [eval₂_sub, eval₂_C] at a2
      exact (norm_sub_le_max_norm_sub _ _ _).trans (max_le a1 a2)
    have ev2 : ∀ f : K, ∀ᶠ s in 𝓝 r, ∀ b' (Q' : K →ₐ[k] Ω), ‖b'‖ ≤ s → IsCenterRingShift C j (restrictToCenterRing C K.val) b' s (restrictToCenterRing C Q') →
        ‖Q' f - f‖ ≤ θ' * ‖(f : Ω)‖ := fun f => by
      obtain ⟨n, d, hd, rfl⟩ := exists_eq_toField_div C f
      filter_upwards [ev1 n, ev1 d] with s h1 h2 b' Q' hb' h'
      rw [map_div₀]; push_cast
      exact norm_div_sub_div_le hθ'1 hd (h1 b' Q' hb' h') (h2 b' Q' hb' h')
    obtain ⟨B, hBa, hBR⟩ := hG''
    obtain ⟨S, hS⟩ := hBa.exists_finset_eq_adjoin_union
    have hSubsetB : ∀ z ∈ S, z ∈ B := fun z hz => hS ▸ Algebra.subset_adjoin (Or.inr hz)
    have e1 := (eventually_all_finset S.attach).2 fun z _ => ev2 ⟨z.1, hBa.le_toSubalgebra (hSubsetB _ z.2)⟩
    have e2 := eventually_all.2 fun i => ev2 (toField C' (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInRing C' i))
    obtain ⟨s, ⟨h1, h2, h3⟩, hs⟩ := (((e1.and (e2.and (gt_mem_nhds hr1))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi r))).and
      self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hr0.trans hs
    obtain ⟨b₁, hG₁⟩ := exists_isGaussOfRadius hB hK hs0
    obtain ⟨Q₁, hQ₁⟩ := exists_isCenterRingShift C j p hk h3 hG₁
    set θ₂ := max θ' s
    have hθ₂ : θ₂ < 1 := max_lt hθ'1 h3
    have hB1 : ∀ z ∈ B, ‖z‖ ≤ 1 := fun z hz => normValuation_le_iff.1 (hBa.2.1 z hz)
    have onB : ∀ z (hz : z ∈ B), ‖Q₁ ⟨z, hBa.le_toSubalgebra hz⟩ - z‖ ≤ θ₂ := by
      intro z hz
      have hz' := hz
      rw [hS] at hz'
      induction hz' using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · obtain ⟨B₀, hB₀, hR₀⟩ := hCG
          have : x ∈ C.R := by rw [← SetLike.mem_coe, hR₀]; exact le_centerSubalgebra B₀ (hB₀.ground_subset x hx)
          exact (hQ₁.1 ⟨x, this⟩).trans (le_max_right _ _)
        · refine (h1 ⟨x, hx⟩ (Finset.mem_attach _ _) b₁ Q₁ hG₁.1.le hQ₁).trans (le_max_of_le_left ?_)
          nlinarith [hB1 x hz, hθ0.trans hθ']
      | algebraMap c => rw [show (⟨_, hBa.le_toSubalgebra hz⟩ : K) = algebraMap k K c from rfl, AlgHom.commutes]; simp [θ₂, hs0.le]
      | add x y hx hy ihx ihy =>
        have hx' : x ∈ B := hS ▸ hx
        have hy' : y ∈ B := hS ▸ hy
        rw [show (⟨x + y, hBa.le_toSubalgebra hz⟩ : K) = ⟨x, hBa.le_toSubalgebra hx'⟩ + ⟨y, hBa.le_toSubalgebra hy'⟩ from rfl, map_add, add_sub_add_comm]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ihx hx') (ihy hy'))
      | mul x y hx hy ihx ihy =>
        have hx' : x ∈ B := hS ▸ hx
        have hy' : y ∈ B := hS ▸ hy
        rw [show (⟨x * y, hBa.le_toSubalgebra hz⟩ : K) = ⟨x, hBa.le_toSubalgebra hx'⟩ * ⟨y, hBa.le_toSubalgebra hy'⟩ from rfl, map_mul]
        set X := Q₁ ⟨x, hBa.le_toSubalgebra hx'⟩
        set Y := Q₁ ⟨y, hBa.le_toSubalgebra hy'⟩
        have hY : ‖Y‖ ≤ 1 := by
          have := norm_sub_le_max_norm_sub Y y 0
          rw [sub_zero, sub_zero] at this; exact this.trans (max_le ((ihy hy').trans hθ₂.le) (hB1 y hy'))
        rw [show X * Y - x * y = (X - x) * Y + x * (Y - y) by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
        · nlinarith [ihx hx', norm_nonneg (X - x), norm_nonneg Y]
        · nlinarith [ihy hy', norm_nonneg (Y - y), norm_nonneg x, hB1 x hx']
    have hA : s ∈ A := ⟨hs0, h3, shiftsOfRadiusAreGradedTrivial_of_isCenterRingShift C j p hk h3 hG₁ hQ₁ fun f hf => norm_sub_lt_of_norm_coords_sub_le p hk hE C' ⟨B, hBa, hBR⟩
      (hC4.2.2.1 g K hE C' ⟨B, hBa, hBR⟩).1 Q₁ _ hδ θ₂ hθ₂ (fun f => by
        have : (f : Ω) ∈ centerLocalization (normValuation Ω) B := hBR ▸ f.2
        obtain ⟨n, hn, d, hd, h1, e⟩ := this
        have hd1 : ‖d‖ = 1 := congrArg NNReal.toReal h1
        have hd0 : d ≠ 0 := by rw [← norm_pos_iff, hd1]; exact one_pos
        have eY : ‖Q₁ ⟨d, hBa.le_toSubalgebra hd⟩‖ = 1 := by rw [← hd1]; exact norm_eq_of_norm_sub_lt (hd1 ▸ (onB d hd).trans_lt hθ₂)
        have hY0 : Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ ≠ 0 := by rw [← norm_pos_iff, eY]; exact one_pos
        rw [show toField C' f = ⟨n, hBa.le_toSubalgebra hn⟩ / ⟨d, hBa.le_toSubalgebra hd⟩ from Subtype.ext (by simpa [toField] using e), map_div₀, e,
          show Q₁ ⟨n, hBa.le_toSubalgebra hn⟩ / Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ - n / d =
            ((Q₁ ⟨n, hBa.le_toSubalgebra hn⟩ - n) * d - n * (Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ - d)) / (Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ * d) by field_simp; ring,
          norm_div, norm_mul, eY, hd1, mul_one, div_one]
        refine (norm_sub_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
        · rw [hd1, mul_one]; exact onB n hn
        · nlinarith [onB d hd, norm_nonneg (Q₁ ⟨d, hBa.le_toSubalgebra hd⟩ - d), norm_nonneg n, hB1 n hn])
      (fun i => (h2 i b₁ Q₁ hG₁.1.le hQ₁).trans (mul_le_mul_of_nonneg_left (by
        rcases i with i | i
        · exact le_rfl
        · exact (normValuation_le_iff.1 (C'.valuation_le_one (C'.coords_mem (Sum.inr i)))).trans (by simp [ValuationChart.logNormalizer])) (hθ0.trans hθ').le))
      (toField C f) fun e => hf (congrArg Subtype.val e)⟩
    exact absurd (le_csSup hbd hA) (not_le.2 hs)

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies

end SeparatingRadius

open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K L : IntermediateField k Ω} {m : ℕ} {z : Fin m → Ω}

theorem le_of_eq_adjoinTuple (hL : L = adjoinTuple K z) : K ≤ L := hL ▸ le_sup_left

theorem mem_of_eq_adjoinTuple (hL : L = adjoinTuple K z) (i : Fin m) : z i ∈ L :=
  hL ▸ (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin _ _ ⟨i, rfl⟩)

noncomputable def aevalTuple (hL : L = adjoinTuple K z) : MvPolynomial (Fin m) K →ₐ[k] L :=
  aevalTower (inclusion (le_of_eq_adjoinTuple hL)) fun i => ⟨z i, mem_of_eq_adjoinTuple hL i⟩

theorem map_aevalTuple (hL : L = adjoinTuple K z) (P : L →ₐ[k] Ω) (F : MvPolynomial (Fin m) K) :
    P (aevalTuple hL F) = eval₂ (P.comp (inclusion (le_of_eq_adjoinTuple hL)) : K →+* Ω) (fun i => P ⟨z i, mem_of_eq_adjoinTuple hL i⟩) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [aevalTuple]
  | add F G hF hG => simp [hF, hG, eval₂_add]
  | mul_X F i hF => rw [map_mul, map_mul, hF, eval₂_mul]; simp [aevalTuple]

theorem coe_aevalTuple (hL : L = adjoinTuple K z) (F : MvPolynomial (Fin m) K) :
    (aevalTuple hL F : Ω) = eval₂ (K.val : K →+* Ω) z F :=
  map_aevalTuple hL L.val F

theorem exists_eq_aevalTuple_div (hL : L = adjoinTuple K z) (f : L) : ∃ F G, aevalTuple hL G ≠ 0 ∧ f = aevalTuple hL F / aevalTuple hL G := by
  have hf : (f : Ω) ∈ K ⊔ adjoin k (Set.range z) := hL ▸ f.2
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup (K := K) (S := Set.range z)] at hf
  obtain ⟨F, G, e⟩ := (IntermediateField.mem_adjoin_range_iff K z (f : Ω)).1 hf
  by_cases h : aevalTuple hL G = 0
  · have : aeval z G = 0 := by
      have := congrArg Subtype.val h
      rwa [coe_aevalTuple] at this
    exact ⟨0, 1, by simp, Subtype.ext (by simp [e, this])⟩
  · exact ⟨F, G, h, Subtype.ext (by push_cast; rw [coe_aevalTuple, coe_aevalTuple]; exact e)⟩

theorem algHom_ext_adjoinTuple (hL : L = adjoinTuple K z) {P Q : L →ₐ[k] Ω}
    (h1 : P.comp (inclusion (le_of_eq_adjoinTuple hL)) = Q.comp (inclusion (le_of_eq_adjoinTuple hL)))
    (h2 : ∀ i, P ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = Q ⟨z i, mem_of_eq_adjoinTuple hL i⟩) : P = Q := by
  ext f
  obtain ⟨F, G, -, rfl⟩ := exists_eq_aevalTuple_div hL f
  rw [map_div₀, map_div₀, map_aevalTuple, map_aevalTuple, map_aevalTuple, map_aevalTuple, h1, funext h2]

theorem norm_coeff_mul_prod_pow_le_norm_eval₂ {rz : Fin m → ℝ≥0} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz) (F : MvPolynomial (Fin m) K)
    (d : Fin m →₀ ℕ) :
    ‖((F.coeff d : K) : Ω)‖ * ∏ i, (rz i : ℝ) ^ d i ≤ ‖eval₂ (K.val : K →+* Ω) z F‖ := by
  have := hG.2 F d
  rw [← NNReal.coe_le_coe] at this
  simpa [coe_normValuation] using this

theorem eval₂_sub_eval₂_eq_sum (P Q : K →+* Ω) (y : Fin m → Ω) (F : MvPolynomial (Fin m) K) :
    eval₂ Q y F - eval₂ P y F = ∑ d ∈ F.support, (Q (F.coeff d) - P (F.coeff d)) * ∏ i, y i ^ d i := by
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]; simp only [sub_mul]

theorem exists_extend_sameGraded (hL : L = adjoinTuple K z) {rz : Fin m → ℝ≥0} (hr : ∀ i, 0 < rz i)
    (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz)
    (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (Q : K →ₐ[k] Ω) (h : Desingularization.AbsorbingWords.SameGraded (P.comp (inclusion (le_of_eq_adjoinTuple hL))) Q) :
    ∃ Q' : L →ₐ[k] Ω, Q'.comp (inclusion (le_of_eq_adjoinTuple hL)) = Q ∧
      (∀ i, Q' ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = P ⟨z i, mem_of_eq_adjoinTuple hL i⟩) ∧ Desingularization.AbsorbingWords.SameGraded P Q' := by
  have hn : ∀ f : L, ‖P f‖ = ‖(f : Ω)‖ := fun f => congrArg NNReal.toReal (hP f)
  have hz : ∀ i, ‖P ⟨z i, mem_of_eq_adjoinTuple hL i⟩‖ = rz i :=
    fun i => (hn _).trans (congrArg NNReal.toReal (hG.1 i))
  have hpos : ∀ d : Fin m →₀ ℕ, 0 < ∏ i, (rz i : ℝ) ^ d i :=
    fun d => Finset.prod_pos fun i _ => pow_pos (hr i) _
  let ψ : MvPolynomial (Fin m) K →ₐ[k] Ω := aevalTower Q fun i => P ⟨z i, mem_of_eq_adjoinTuple hL i⟩
  have hψ : ∀ F, ψ F = eval₂ (Q : K →+* Ω) (fun i => P ⟨z i, mem_of_eq_adjoinTuple hL i⟩) F := fun _ => rfl
  have hi : ∀ F, F ≠ 0 → 0 < ‖(aevalTuple hL F : Ω)‖ := fun F hF => by
    obtain ⟨d, hd⟩ := ne_zero_iff.1 hF
    rw [coe_aevalTuple]
    exact (mul_pos (norm_pos_iff.2 fun e => hd (Subtype.ext e)) (hpos d)).trans_le (norm_coeff_mul_prod_pow_le_norm_eval₂ hG F d)
  have key : ∀ F, F ≠ 0 → ‖ψ F - P (aevalTuple hL F)‖ < ‖P (aevalTuple hL F)‖ := fun F hF => by
    rw [hn, hψ, map_aevalTuple, eval₂_sub_eval₂_eq_sum]
    refine norm_sum_lt _ _ (hi F hF) fun d hd => ?_
    rw [norm_mul, norm_prod, coe_aevalTuple]
    simp only [norm_pow, hz]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (hpos d)) (norm_coeff_mul_prod_pow_le_norm_eval₂ hG F d)
    exact (h _ (mem_support_iff.1 hd)).trans_le (hn _).le
  letI : Algebra (MvPolynomial (Fin m) K) L := (aevalTuple hL).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin m) K) L :=
    IsScalarTower.of_algebraMap_eq fun c => ((aevalTuple hL).commutes c).symm
  have hinj : Function.Injective (aevalTuple hL) := (injective_iff_map_eq_zero _).2 fun F e => by
    by_contra hF
    have := hi F hF
    rw [e] at this
    simp at this
  haveI : FaithfulSMul (MvPolynomial (Fin m) K) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (MvPolynomial (Fin m) K) L := IsFractionRing.of_field _ _ fun f => by
    obtain ⟨F, G, -, e⟩ := exists_eq_aevalTuple_div hL f
    exact ⟨F, G, e⟩
  have hψi : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun F e => by
    by_contra hF
    have := key F hF
    rw [e, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  have hl : ∀ F, IsFractionRing.liftAlgHom (K := L) hψi (aevalTuple hL F) = ψ F :=
    fun F => IsFractionRing.lift_algebraMap hψi F
  refine ⟨IsFractionRing.liftAlgHom hψi, AlgHom.ext fun f => ?_, fun i => ?_, fun f hf => ?_⟩
  · have := hl (C f); simpa [aevalTuple, ψ] using this
  · have := hl (X i); simpa [aevalTuple, ψ] using this
  · obtain ⟨F, G, hG0, rfl⟩ := exists_eq_aevalTuple_div hL f
    have hF : F ≠ 0 := fun e => hf (by rw [e, map_zero, zero_div])
    have hG' : G ≠ 0 := fun e => hG0 (by rw [e, map_zero])
    obtain ⟨θ, -, h1, h2, h3⟩ := exists_lt_one_le_mul_and_le_mul (Or.inl (key F hF)) (key G hG') (norm_nonneg _) (norm_nonneg _)
    have a : ∀ F, F ≠ 0 → P (aevalTuple hL F) ≠ 0 := fun F hF => by
      rw [← norm_pos_iff, hn]; exact hi F hF
    rw [map_div₀, map_div₀, hl, hl]
    exact (norm_div_sub_div_le h1 (a G hG') h2 h3).trans_lt
      ((mul_lt_iff_lt_one_left (norm_pos_iff.2 (div_ne_zero (a F hF) (a G hG')))).2 h1)

theorem isGaussTuple_comp_injective {n : ℕ} {y : Fin n → Ω} {ry : Fin n → ℝ≥0} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val y ry)
    (e : Fin m → Fin n) (he : Function.Injective e) : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (y ∘ e) (ry ∘ e) := by
  refine ⟨fun i => hG.1 (e i), fun F d => ?_⟩
  have := hG.2 (rename e F) (d.mapDomain e)
  rw [coeff_rename_mapDomain e he, eval₂_rename] at this
  refine le_of_eq_of_le ?_ this
  congr 1
  rw [← Finsupp.prod_fintype (d.mapDomain e) (fun i n => ry i ^ n) (fun _ => pow_zero _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

variable (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (r : ℝ≥0) (hL : L = adjoinTuple K z) (i₀ : Fin m)

noncomputable def restrictAdjoinToCenterRing (P : L →ₐ[k] Ω) : C.R →ₐ[k] Ω := restrictToCenterRing C (P.comp (inclusion (le_of_eq_adjoinTuple hL)))

def IsTranslateByCoord (P : L →ₐ[k] Ω) (s : Ω) (Q : L →ₐ[k] Ω) : Prop :=
  IsCenterRingShift C j (restrictAdjoinToCenterRing C hL P) (P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ * s) r (restrictAdjoinToCenterRing C hL Q) ∧
    ∀ i, Q ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = P ⟨z i, mem_of_eq_adjoinTuple hL i⟩

open Classical in
noncomputable def shiftAction (P : L →ₐ[k] Ω) (s : Ω) : L →ₐ[k] Ω :=
  if h : ∃ Q, IsTranslateByCoord C j r hL i₀ P s Q ∧ Desingularization.AbsorbingWords.SameGraded P Q then h.choose else P

theorem preservesValuation_comp_inclusion {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) :
    PreservesValuation (normValuation Ω) (P.comp (inclusion (le_of_eq_adjoinTuple hL))) := fun f => hP _

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
  [PerfectField k]
  [CompleteSpace Ω] (hR : IsSeparatingRadius C j r) {rz : Fin m → ℝ≥0} (h0 : rz i₀ = r) (hr : ∀ i, 0 < rz i)
  (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz)

include hG h0 in
theorem norm_coord_mul_le {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) :
    ‖P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ * s‖ ≤ r := by
  have : ‖P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩‖ = r :=
    congrArg NNReal.toReal ((hP _).trans ((hG.1 i₀).trans h0))
  rw [norm_mul, this]
  exact mul_le_of_le_one_right (NNReal.coe_nonneg r) hs

include p hk hR hG h0 in
theorem isTranslateByCoord_unique {P Q Q' : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1)
    (h : IsTranslateByCoord C j r hL i₀ P s Q) (h' : IsTranslateByCoord C j r hL i₀ P s Q') : Q = Q' := by
  have hr1 : (r : ℝ) < 1 := hR.2.1
  obtain ⟨Q₀, -, hu⟩ := exists_isCenterRingShift_unique p hk C j (restrictAdjoinToCenterRing C hL P) (isCentred_of_norm_eq C (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL hP))) _
    ((norm_coord_mul_le r hL i₀ h0 hG hP hs).trans_lt hr1)
  exact algHom_ext_adjoinTuple hL (eq_of_restrictToCenterRing_eq C ((hu _ _ hr1 h.1).trans (hu _ _ hr1 h'.1).symm))
    fun i => (h.2 i).trans (h'.2 i).symm

include p hk hR hG h0 hr in
theorem isTranslateByCoord_shiftAction {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) :
    IsTranslateByCoord C j r hL i₀ P s (shiftAction C j r hL i₀ P s) ∧ Desingularization.AbsorbingWords.SameGraded P (shiftAction C j r hL i₀ P s) := by
  have hb := norm_coord_mul_le r hL i₀ h0 hG hP hs
  have h : ∃ Q, IsTranslateByCoord C j r hL i₀ P s Q ∧ Desingularization.AbsorbingWords.SameGraded P Q := by
    obtain ⟨Q₀, ⟨⟨β, hβ, h1⟩, h2⟩, h3⟩ :=
      hR.2.2.1 _ _ (preservesValuation_comp_inclusion hL hP) (show ‖_‖₊ ≤ r from hb)
    obtain ⟨Q, rfl, e2, e3⟩ := exists_extend_sameGraded hL hr hG P hP Q₀ h3
    exact ⟨Q, ⟨(isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL hP)) (hb.trans_lt hR.2.1) hβ
      ⟨fun f => h1 (toField C f) f.2, fun i => h2 i _ rfl⟩).mono C j hb, e2⟩, e3⟩
  rw [shiftAction, dif_pos h]
  exact h.choose_spec

theorem IsTranslateByCoord.comp {P Q Q' : L →ₐ[k] Ω} {s t : Ω} (h : IsTranslateByCoord C j r hL i₀ P t Q)
    (h' : IsTranslateByCoord C j r hL i₀ Q s Q') : IsTranslateByCoord C j r hL i₀ P (s + t) Q' := by
  refine ⟨⟨fun f => (norm_sub_le_max_norm_sub _ _ _).trans (max_le (h'.1.1 f) (h.1.1 f)), fun i => ?_⟩,
    fun i => (h'.2 i).trans (h.2 i)⟩
  rw [h'.1.2, h.1.2, h.2]
  split_ifs <;> ring

theorem isTranslateByCoord_zero (P : L →ₐ[k] Ω) : IsTranslateByCoord C j r hL i₀ P 0 P :=
  ⟨⟨fun f => by simp, fun i => by simp⟩, fun _ => rfl⟩

theorem IsTranslateByCoord.map {P Q : L →ₐ[k] Ω} {s : Ω} (h : IsTranslateByCoord C j r hL i₀ P s Q) (J : Ω →ₐ[k] Ω)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) : IsTranslateByCoord C j r hL i₀ (J.comp P) (J s) (J.comp Q) := by
  refine ⟨⟨fun f => ?_, fun i => ?_⟩, fun i => congrArg J (h.2 i)⟩
  · have := h.1.1 f
    rw [← hJ, map_sub] at this
    exact this
  · have := congrArg J (h.1.2 i)
    rw [map_add] at this
    refine this.trans ?_
    congr 1
    split_ifs <;> simp

theorem preservesValuation_of_sameGraded {P Q : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (h : Desingularization.AbsorbingWords.SameGraded P Q) : PreservesValuation (normValuation Ω) Q := fun f =>
  NNReal.eq ((h.norm_eq f).trans (congrArg NNReal.toReal (hP f)))

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
