import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationFamily
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion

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
      simp [eval_finset_sum, eval_prod, hT, hF', pMonomial]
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
  have hqc : q.coeff m = toField C (F.coeff m) / fK := by simp [q, coeff_monomial]
  have hqn : ‖((q.coeff m : K) : Ω)‖ * r ^ m = 1 := by
    rw [hqc]; push_cast; rw [norm_div, div_mul_eq_mul_div]; exact (div_eq_one_iff_eq hf0.ne').2 hmeq
  have hqd : q.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)))
    fun e => by rw [e] at hqn; simp at hqn
  have hqv : ‖Q fK / f - q.eval₂ (K.val : K →+* Ω) b‖ < 1 := by
    have : q.eval₂ (K.val : K →+* Ω) b = (∑ e ∈ Finset.range (m + 1), ((F.coeff e : C.R) : Ω) * b ^ e) / f := by
      simp only [q, eval₂_finset_sum, eval₂_monomial, Finset.sum_div]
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
    simp only [GK, eval₂_finset_sum, eval₂_monomial, eval_finset_sum, eval_monomial, map_sum, map_mul, map_pow]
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
