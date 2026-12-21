module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IsometricAutomorphisms

@[expose] public section

section InvariantRadii

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def invariantRadii (A : PowerSeriesFlow L) : Set ℝ≥0 := {t | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t}

theorem isNormNonincreasingOnDisc_mono (A : PowerSeriesFlow L) {s t : ℝ≥0} (h : A.IsNormNonincreasingOnDisc t) (hst : s ≤ t) : A.IsNormNonincreasingOnDisc s := by
  intro f e
  calc ‖A.coeff e f‖₊ * s ^ e ≤ ‖A.coeff e f‖₊ * t ^ e := by gcongr
    _ ≤ _ := h f e

theorem isNormNonincreasingOnDisc_zero (A : PowerSeriesFlow L) : A.IsNormNonincreasingOnDisc 0 := by
  intro f e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, mul_one]
    simp [PowerSeriesFlow.coeff, expansionCoeff, A.τ0]
  · simp [zero_pow he.ne']

theorem zero_mem_invariantRadii (A : PowerSeriesFlow L) : (0 : ℝ≥0) ∈ invariantRadii A := ⟨zero_le, isNormNonincreasingOnDisc_zero A⟩

theorem invariantRadii_nonempty (A : PowerSeriesFlow L) : (invariantRadii A).Nonempty := ⟨0, zero_mem_invariantRadii A⟩

theorem bddAbove_invariantRadii (A : PowerSeriesFlow L) : BddAbove (invariantRadii A) := ⟨1, fun _ h => h.1⟩

theorem isNormNonincreasingOnDisc_sSup_invariantRadii (A : PowerSeriesFlow L) : A.IsNormNonincreasingOnDisc (sSup (invariantRadii A)) := by
  intro f e
  have hmono : Monotone (fun x : ℝ≥0 => ‖A.coeff e f‖₊ * x ^ e) := by
    intro a b hab; dsimp only; gcongr
  have hc : ContinuousAt (fun x : ℝ≥0 => ‖A.coeff e f‖₊ * x ^ e) (sSup (invariantRadii A)) := by
    exact (continuous_const.mul (continuous_pow e)).continuousAt
  rw [hmono.map_csSup_of_continuousAt hc (invariantRadii_nonempty A) (bddAbove_invariantRadii A)]
  apply csSup_le ((invariantRadii_nonempty A).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact ht.2 f e

theorem radius_le_sSup_invariantRadii (A : PowerSeriesFlow L) : A.radius ≤ sSup (invariantRadii A) := min_le_right _ _

theorem radius_le_radiusCap (A : PowerSeriesFlow L) : A.radius ≤ A.cap := min_le_left _ _

theorem isNormNonincreasingOnDisc_radius (A : PowerSeriesFlow L) : A.IsNormNonincreasingOnDisc A.radius := isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_sSup_invariantRadii A) (radius_le_sSup_invariantRadii A)

theorem radius_le_of_not_isNormNonincreasingOnDisc (A : PowerSeriesFlow L) {t : ℝ≥0} (h : ¬ A.IsNormNonincreasingOnDisc t) : A.radius ≤ t := by
  refine (radius_le_sSup_invariantRadii A).trans (csSup_le (invariantRadii_nonempty A) fun s hs => ?_)
  by_contra hlt
  exact h (isNormNonincreasingOnDisc_mono A hs.2 ((not_le.mp hlt).le))

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def coeffElem (A : PowerSeriesFlow L) (e : ℕ) (f : L) : L := PowerSeries.coeff e (A.τ f)

theorem coe_coeffElem (A : PowerSeriesFlow L) (e : ℕ) (f : L) : ((coeffElem A e f : L) : Ω) = A.coeff e f := rfl

theorem nnnorm_coeff_mul_pow_le_of_isTransport {A : PowerSeriesFlow L} {L' : IntermediateField k Ω} {Q : L →ₐ[k] Ω} {hQ : Q.fieldRange = L'}
    {A' : PowerSeriesFlow L'} (hT : A.IsTransport Q hQ A') (f : L) (e : ℕ)
    (hf : ‖Q f‖ = ‖(f : Ω)‖) (hc : ‖Q (coeffElem A e f)‖ = ‖A.coeff e f‖) {t : ℝ≥0} (h : A'.IsNormNonincreasingOnDisc t) :
    ‖A.coeff e f‖₊ * t ^ e ≤ ‖(f : Ω)‖₊ := by
  have hm : Q f ∈ L' := hQ ▸ (AlgHom.mem_fieldRange.mpr ⟨f, rfl⟩)
  have h1 := h ⟨Q f, hm⟩ e
  have h2 : A'.coeff e ⟨Q f, hm⟩ = Q (coeffElem A e f) := hT.2 f ⟨Q f, hm⟩ e rfl
  rw [h2] at h1
  have e1 : ‖Q (coeffElem A e f)‖₊ = ‖A.coeff e f‖₊ := NNReal.eq (by simpa using hc)
  have e2 : ‖((⟨Q f, hm⟩ : L') : Ω)‖₊ = ‖(f : Ω)‖₊ := NNReal.eq (by simpa using hf)
  rwa [e1, e2] at h1

theorem exists_finset_radius_lt_mul_of_norm_eq (A : PowerSeriesFlow L) (hth : 0 < A.radius) (g : ℝ≥0) (hg : 1 < g) :
    ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : PowerSeriesFlow L'),
      A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g := by
  classical
  have hlt : A.radius < A.radius * g := lt_mul_of_one_lt_right hth hg
  by_cases hcap : A.radius = A.cap
  · refine ⟨∅, fun Q L' hQ A' hT _ => ?_⟩
    calc A'.radius ≤ A'.cap := radius_le_radiusCap A'
      _ = A.radius := by rw [hT.1, hcap]
      _ < A.radius * g := hlt
  · have hths : A.radius = sSup (invariantRadii A) := by
      unfold PowerSeriesFlow.radius at hcap ⊢
      rcases min_choice A.cap (sSup (invariantRadii A)) with h | h
      · exact absurd h hcap
      · exact h
    have h1 : A.radius < 1 := lt_of_le_of_lt (radius_le_radiusCap A) A.cap_lt
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h1 hlt)
    have hnf : ¬ A.IsNormNonincreasingOnDisc t := by
      intro hf
      have : t ≤ sSup (invariantRadii A) := le_csSup (bddAbove_invariantRadii A) ⟨(ht2.trans_le (min_le_left _ _)).le, hf⟩
      exact absurd (hths ▸ this) (not_le.mpr ht1)
    simp only [PowerSeriesFlow.IsNormNonincreasingOnDisc, not_forall, not_le] at hnf
    obtain ⟨f, e, hfe⟩ := hnf
    refine ⟨{f, coeffElem A e f}, fun Q L' hQ A' hT hS => ?_⟩
    have hf := hS f (by simp)
    have hc := hS (coeffElem A e f) (by simp)
    have hnf' : ¬ A'.IsNormNonincreasingOnDisc t := fun h => absurd (nnnorm_coeff_mul_pow_le_of_isTransport hT f e hf hc h) (not_le.mpr hfe)
    calc A'.radius ≤ t := radius_le_of_not_isNormNonincreasingOnDisc A' hnf'
      _ < A.radius * g := ht2.trans_le (min_le_right _ _)

theorem exists_finset_radius_le_self_of_norm_eq (A : PowerSeriesFlow L) (hT : A.IsTightAt A.radius) :
    ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : PowerSeriesFlow L'),
      A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius := by
  classical
  obtain ⟨f, e, he, hf0, heq⟩ := hT
  refine ⟨{f, coeffElem A e f}, fun Q L' hQ A' hTr hS => ?_⟩
  have hf := hS f (by simp)
  have hc := hS (coeffElem A e f) (by simp)
  have hfpos : 0 < ‖(f : Ω)‖₊ := nnnorm_pos.mpr hf0
  refine (radius_le_sSup_invariantRadii A').trans (csSup_le (invariantRadii_nonempty A') fun t ht => ?_)
  have h := nnnorm_coeff_mul_pow_le_of_isTransport hTr f e hf hc ht.2
  rw [← heq] at h
  have hcpos : 0 < ‖A.coeff e f‖₊ := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_mul] at heq
    exact absurd heq.symm hfpos.ne'
  have := le_of_mul_le_mul_left h hcpos
  exact (pow_le_pow_iff_left₀ (zero_le) (zero_le) he.ne').mp this

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end InvariantRadii

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem coeff_add (A : PowerSeriesFlow L) (e : ℕ) (f g : L) : A.coeff e (f + g) = A.coeff e f + A.coeff e g := by
  simp [PowerSeriesFlow.coeff, expansionCoeff, map_add]

theorem coeff_mul (A : PowerSeriesFlow L) (e : ℕ) (f g : L) :
    A.coeff e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, A.coeff p.1 f * A.coeff p.2 g := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff, map_mul, PowerSeries.coeff_mul]
  push_cast
  rfl

theorem coeff_algebraMap (A : PowerSeriesFlow L) (e : ℕ) (c : k) :
    A.coeff e (algebraMap k L c) = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff, AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem coeff_zero_apply (A : PowerSeriesFlow L) (f : L) : A.coeff 0 f = f := by
  simp [PowerSeriesFlow.coeff, expansionCoeff, A.τ0]

theorem nnnorm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (x : ι → Ω) (C : ℝ≥0) (h : ∀ i ∈ s, ‖x i‖₊ ≤ C) :
    ‖∑ i ∈ s, x i‖₊ ≤ C :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le h

theorem nnnorm_le_of_hasSum_of_le {x : ℕ → Ω} {s : Ω} (hs : HasSum x s) (C : ℝ≥0) (h : ∀ i, ‖x i‖₊ ≤ C) :
    ‖s‖₊ ≤ C := by
  have ht := ((continuous_nnnorm.tendsto s).comp hs.tendsto_sum_nat)
  exact le_of_tendsto' ht fun n => nnnorm_sum_le_of_forall_le _ _ C fun i _ => h i

def CoeffBounded (A : PowerSeriesFlow L) (t M : ℝ≥0) (f : L) : Prop := ∀ e, ‖A.coeff e f‖₊ * t ^ e ≤ M

theorem nnnorm_sum_mul_le_of_forall_le {ι : Type*} (s : Finset ι) (x : ι → Ω) (a C : ℝ≥0)
    (h : ∀ i ∈ s, ‖x i‖₊ * a ≤ C) : ‖∑ i ∈ s, x i‖₊ * a ≤ C := by
  by_cases ha : a = 0
  · rw [ha, mul_zero]; exact zero_le
  · have ha' : 0 < a := pos_iff_ne_zero.mpr ha
    rw [← le_div_iff₀ ha']
    exact nnnorm_sum_le_of_forall_le _ _ _ fun i hi => (le_div_iff₀ ha').mpr (h i hi)

theorem coeffBounded_mul (A : PowerSeriesFlow L) {t M₁ M₂ : ℝ≥0} {f g : L} (hf : CoeffBounded A t M₁ f) (hg : CoeffBounded A t M₂ g) :
    CoeffBounded A t (M₁ * M₂) (f * g) := by
  intro e
  rw [coeff_mul]
  apply nnnorm_sum_mul_le_of_forall_le
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [nnnorm_mul, ← hp, pow_add]
  calc ‖A.coeff p.1 f‖₊ * ‖A.coeff p.2 g‖₊ * (t ^ p.1 * t ^ p.2)
      = (‖A.coeff p.1 f‖₊ * t ^ p.1) * (‖A.coeff p.2 g‖₊ * t ^ p.2) := by ring
    _ ≤ M₁ * M₂ := mul_le_mul' (hf _) (hg _)

theorem coeffBounded_add (A : PowerSeriesFlow L) {t M : ℝ≥0} {f g : L} (hf : CoeffBounded A t M f) (hg : CoeffBounded A t M g) :
    CoeffBounded A t M (f + g) := by
  intro e
  rw [coeff_add]
  calc ‖A.coeff e f + A.coeff e g‖₊ * t ^ e ≤ max ‖A.coeff e f‖₊ ‖A.coeff e g‖₊ * t ^ e := by
        gcongr; exact IsUltrametricDist.norm_add_le_max _ _
    _ = max (‖A.coeff e f‖₊ * t ^ e) (‖A.coeff e g‖₊ * t ^ e) := max_mul_of_nonneg _ _ zero_le
    _ ≤ M := max_le (hf e) (hg e)

theorem coeffBounded_algebraMap (A : PowerSeriesFlow L) (t : ℝ≥0) (c : k) (hc : ‖algebraMap k Ω c‖₊ ≤ 1) :
    CoeffBounded A t 1 (algebraMap k L c) := by
  intro e
  rw [coeff_algebraMap]
  split_ifs with he
  · simp [he, hc]
  · simp

theorem coeffBounded_mono (A : PowerSeriesFlow L) {t t' M : ℝ≥0} {f : L} (hf : CoeffBounded A t M f) (h : t' ≤ t) : CoeffBounded A t' M f :=
  fun e => le_trans (by gcongr) (hf e)

theorem coeffBounded_of_mul_eq_of_coeff_le (A : PowerSeriesFlow L) {t M : ℝ≥0} {q d n : L} (hqd : q * d = n) (hd0 : (d : Ω) ≠ 0)
    (hd : ∀ e, 1 ≤ e → ‖A.coeff e d‖₊ * t ^ e ≤ ‖(d : Ω)‖₊)
    (hn : ∀ e, ‖A.coeff e n‖₊ * t ^ e ≤ M * ‖(d : Ω)‖₊) : CoeffBounded A t M q := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  have hmem : ((e, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal e := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp
  have hsum := coeff_mul A e q d
  rw [hqd, ← Finset.add_sum_erase _ _ hmem] at hsum
  simp only [coeff_zero_apply] at hsum
  have hrest : ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0), A.coeff p.1 q * A.coeff p.2 d‖₊ * t ^ e
      ≤ M * ‖(d : Ω)‖₊ := by
    apply nnnorm_sum_mul_le_of_forall_le
    intro p hp
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hne, hpe⟩ := hp
    have h2 : 1 ≤ p.2 := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | h0
      · exfalso; apply hne; ext <;> simp_all
      · exact h0
    have h1 : p.1 < e := by omega
    rw [nnnorm_mul, ← hpe, pow_add]
    calc ‖A.coeff p.1 q‖₊ * ‖A.coeff p.2 d‖₊ * (t ^ p.1 * t ^ p.2)
        = (‖A.coeff p.1 q‖₊ * t ^ p.1) * (‖A.coeff p.2 d‖₊ * t ^ p.2) := by ring
      _ ≤ M * ‖(d : Ω)‖₊ := mul_le_mul' (ih p.1 h1) (hd p.2 h2)
  have heq : A.coeff e q * (d : Ω) = A.coeff e n - ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
      A.coeff p.1 q * A.coeff p.2 d := by rw [hsum]; ring
  have hCoeffMulBound : ‖A.coeff e q * (d : Ω)‖₊ * t ^ e ≤ M * ‖(d : Ω)‖₊ := by
    rw [heq]
    calc _ ≤ max ‖A.coeff e n‖₊ ‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
          A.coeff p.1 q * A.coeff p.2 d‖₊ * t ^ e := by
            gcongr
            rw [sub_eq_add_neg]
            exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (by rw [nnnorm_neg])
      _ = max (‖A.coeff e n‖₊ * t ^ e) (‖∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).erase (e, 0),
          A.coeff p.1 q * A.coeff p.2 d‖₊ * t ^ e) := max_mul_of_nonneg _ _ zero_le
      _ ≤ _ := max_le (hn e) hrest
  have hdpos : 0 < ‖(d : Ω)‖₊ := nnnorm_pos.mpr hd0
  rw [nnnorm_mul, mul_right_comm] at hCoeffMulBound
  exact le_of_mul_le_mul_right hCoeffMulBound hdpos

theorem coeffBounded_nnnorm_of_mul_eq (A : PowerSeriesFlow L) {t : ℝ≥0} {q d n : L} (hqd : q * d = n) (hd0 : (d : Ω) ≠ 0)
    (hd : CoeffBounded A t ‖(d : Ω)‖₊ d) (hn : CoeffBounded A t ‖(n : Ω)‖₊ n) : CoeffBounded A t ‖(q : Ω)‖₊ q := by
  refine coeffBounded_of_mul_eq_of_coeff_le A hqd hd0 (fun e _ => hd e) fun e => ?_
  have h' : (q : Ω) * d = n := by rw [← hqd]; push_cast; rfl
  rw [← nnnorm_mul, h']; exact hn e

theorem coeffBounded_inv (A : PowerSeriesFlow L) {t : ℝ≥0} {h : L} (hb : CoeffBounded A t 1 h) (h1 : ‖(h : Ω)‖₊ = 1)
    (hk : ‖algebraMap k Ω 1‖₊ ≤ 1) : CoeffBounded A t 1 h⁻¹ := by
  have hh0 : (h : Ω) ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have hL : h ≠ 0 := fun h' => hh0 (by simp [h'])
  refine coeffBounded_of_mul_eq_of_coeff_le A (n := algebraMap k L 1) (by simp [hL]) hh0 (fun e _ => h1 ▸ hb e) fun e => ?_
  rw [h1, mul_one]
  exact coeffBounded_algebraMap A t 1 hk e

theorem coeffBounded_one_mul_of_le_one (A : PowerSeriesFlow L) {t M s : ℝ≥0} {f : L} (hf : CoeffBounded A t M f) (h0 : ‖(f : Ω)‖₊ ≤ 1)
    (hs : s ≤ 1) (hMs : M * s ≤ 1) : CoeffBounded A (t * s) 1 f := by
  intro e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa [coeff_zero_apply] using h0
  · calc ‖A.coeff e f‖₊ * (t * s) ^ e = (‖A.coeff e f‖₊ * t ^ e) * s ^ e := by ring
      _ ≤ M * s ^ e := by gcongr; exact hf e
      _ ≤ M * s := by gcongr; exact pow_le_of_le_one zero_le hs he.ne'
      _ ≤ 1 := hMs

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
