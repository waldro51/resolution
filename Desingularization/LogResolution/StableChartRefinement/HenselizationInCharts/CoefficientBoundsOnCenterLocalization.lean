module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IsometricAutomorphisms

@[expose] public section

section BoundedCoefficients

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

end BoundedCoefficients

section SeriesEvaluation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def evalSeries (A : PowerSeriesFlow L) (β : Ω) (f : L) : Ω := ∑' e, A.coeff e f * β ^ e

theorem nnnorm_coeff_mul_pow_le (A : PowerSeriesFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f) (hb : ‖β‖₊ ≤ t * r)
    (e : ℕ) : ‖A.coeff e f * β ^ e‖₊ ≤ M * r ^ e := by
  rw [nnnorm_mul, nnnorm_pow]
  calc ‖A.coeff e f‖₊ * ‖β‖₊ ^ e ≤ ‖A.coeff e f‖₊ * (t * r) ^ e := by gcongr
    _ = (‖A.coeff e f‖₊ * t ^ e) * r ^ e := by ring
    _ ≤ M * r ^ e := by gcongr; exact hf e

theorem summable_norm_coeff_mul_pow (A : PowerSeriesFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : Summable (fun e => ‖A.coeff e f * β ^ e‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    ((summable_geometric_of_lt_one r.2 (by exact_mod_cast hr)).mul_left (M : ℝ))
  have h := nnnorm_coeff_mul_pow_le A hf hb e
  rw [← NNReal.coe_le_coe] at h
  simpa using h

variable [CompleteSpace Ω]

theorem hasSum_evalSeries (A : PowerSeriesFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : HasSum (fun e => A.coeff e f * β ^ e) (evalSeries A β f) :=
  (summable_norm_coeff_mul_pow A hf hb hr).of_norm.hasSum

theorem evalSeries_add (A : PowerSeriesFlow L) {t M r : ℝ≥0} {β : Ω} {f g : L} (hf : CoeffBounded A t M f) (hg : CoeffBounded A t M g)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : evalSeries A β (f + g) = evalSeries A β f + evalSeries A β g := by
  have h := (hasSum_evalSeries A hf hb hr).add (hasSum_evalSeries A hg hb hr)
  simp only [← add_mul, ← coeff_add] at h
  exact h.tsum_eq

theorem evalSeries_mul (A : PowerSeriesFlow L) {t M₁ M₂ r : ℝ≥0} {β : Ω} {f g : L} (hf : CoeffBounded A t M₁ f) (hg : CoeffBounded A t M₂ g)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : evalSeries A β (f * g) = evalSeries A β f * evalSeries A β g := by
  unfold evalSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow A hf hb hr)
    (summable_norm_coeff_mul_pow A hg hb hr)]
  congr 1; ext e
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem evalSeries_algebraMap (A : PowerSeriesFlow L) (β : Ω) (c : k) : evalSeries A β (algebraMap k L c) = algebraMap k Ω c := by
  unfold evalSeries
  rw [tsum_eq_single 0]
  · simp [coeff_algebraMap]
  · intro e he; simp [coeff_algebraMap, he]

theorem nnnorm_evalSeries_sub_le (A : PowerSeriesFlow L) {t M r : ℝ≥0} {β : Ω} {f : L} (hf : CoeffBounded A t M f)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) : ‖evalSeries A β f - f‖₊ ≤ M * r := by
  have hs := hasSum_evalSeries A hf hb hr
  have h1 : HasSum (fun e => A.coeff (e + 1) f * β ^ (e + 1)) (evalSeries A β f - f) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs
    simpa [coeff_zero_apply] using h
  refine nnnorm_le_of_hasSum_of_le h1 _ fun e => (nnnorm_coeff_mul_pow_le A hf hb (e + 1)).trans ?_
  gcongr
  exact pow_le_of_le_one zero_le hr.le (Nat.succ_ne_zero e)

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

noncomputable def evalSeriesAlgHom (A : PowerSeriesFlow L) (S : Subalgebra k Ω) (hS : S ≤ L.toSubalgebra) (t r : ℝ≥0) (β : Ω)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) (hB : ∀ f : S, CoeffBounded A t 1 ⟨f, hS f.2⟩) : S →ₐ[k] Ω where
  toFun f := evalSeries A β ⟨f, hS f.2⟩
  map_one' := by
    have h : (⟨((1 : S) : Ω), hS (1 : S).2⟩ : L) = algebraMap k L 1 := by ext; simp
    show evalSeries A β _ = 1
    rw [h, evalSeries_algebraMap, map_one]
  map_mul' f g := by
    have h : (⟨((f * g : S) : Ω), hS (f * g).2⟩ : L) = ⟨f, hS f.2⟩ * ⟨g, hS g.2⟩ := by ext; simp
    simp only [h]
    exact evalSeries_mul A (hB f) (hB g) hb hr
  map_zero' := by
    have h : (⟨((0 : S) : Ω), hS (0 : S).2⟩ : L) = algebraMap k L 0 := by ext; simp
    show evalSeries A β _ = 0
    rw [h, evalSeries_algebraMap, map_zero]
  map_add' f g := by
    have h : (⟨((f + g : S) : Ω), hS (f + g).2⟩ : L) = ⟨f, hS f.2⟩ + ⟨g, hS g.2⟩ := by ext; simp
    simp only [h]
    exact evalSeries_add A (hB f) (hB g) hb hr
  commutes' c := by
    have h : (⟨((algebraMap k S c : S) : Ω), hS (algebraMap k S c).2⟩ : L) = algebraMap k L c := by
      ext; simp
    simp only [h, evalSeries_algebraMap]

theorem evalSeriesAlgHom_apply (A : PowerSeriesFlow L) (S : Subalgebra k Ω) (hS : S ≤ L.toSubalgebra) (t r : ℝ≥0) (β : Ω)
    (hb : ‖β‖₊ ≤ t * r) (hr : r < 1) (hB : ∀ f : S, CoeffBounded A t 1 ⟨f, hS f.2⟩) (f : S) :
    evalSeriesAlgHom A S hS t r β hb hr hB f = evalSeries A β ⟨f, hS f.2⟩ := rfl

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end SeriesEvaluation

section CoefficientBoundsOnCenterLocalization

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem nnnorm_le_one_of_mem_centerLocalization {B : Subalgebra k Ω} (hB : ∀ f ∈ B, normValuation Ω f ≤ 1) {x : Ω} (hx : x ∈ centerLocalization (normValuation Ω) B) :
    ‖x‖₊ ≤ 1 := by
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hx
  rw [normValuation_apply] at hh
  rw [nnnorm_div, hh, div_one]
  exact hB g hg

theorem mem_centerLocalization_of_mem {B : Subalgebra k Ω} {x : Ω} (hx : x ∈ B) : x ∈ centerLocalization (normValuation Ω) B :=
  ⟨x, hx, 1, one_mem _, by simp, by simp⟩

theorem nnnorm_le_one_of_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) : ‖x‖₊ ≤ 1 := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hxc : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  exact nnnorm_le_one_of_mem_centerLocalization hB.2.1 hxc

theorem coeffBounded_of_mem_axisRing (A : PowerSeriesFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) : CoeffBounded A 1 1 f := fun e => by
  rw [one_pow, mul_one]; exact nnnorm_le_one_of_mem_axisRing A (A.Sg_co f e hf)

theorem nnnorm_algebraMap_le_one (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (c : k) :
    ‖algebraMap k Ω c‖₊ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h1 := hk c hc
    rw [← NNReal.coe_le_coe]; simp [h1]

theorem coeffBounded_of_mul_eq_of_mem_axisRing (A : PowerSeriesFlow L) {g n d : L} (hn : (n : Ω) ∈ A.Sg) (hd : (d : Ω) ∈ A.Sg) (hd0 : (d : Ω) ≠ 0)
    (hgd : g * d = n) (hg1 : ‖(g : Ω)‖₊ ≤ 1) : CoeffBounded A (‖(d : Ω)‖₊ ^ 2) 1 g := by
  have hdpos : 0 < ‖(d : Ω)‖₊ := nnnorm_pos.mpr hd0
  have hdle : ‖(d : Ω)‖₊ ≤ 1 := nnnorm_le_one_of_mem_axisRing A hd
  have h1 : CoeffBounded A ‖(d : Ω)‖₊ (1 / ‖(d : Ω)‖₊) g := by
    refine coeffBounded_of_mul_eq_of_coeff_le A hgd hd0 (fun e he => ?_) (fun e => ?_)
    · calc ‖A.coeff e d‖₊ * ‖(d : Ω)‖₊ ^ e ≤ 1 * ‖(d : Ω)‖₊ ^ 1 :=
            mul_le_mul' (by simpa using coeffBounded_of_mem_axisRing A hd e) (pow_le_pow_of_le_one zero_le hdle he)
        _ = _ := by simp
    · rw [one_div, inv_mul_cancel₀ hdpos.ne']
      calc ‖A.coeff e n‖₊ * ‖(d : Ω)‖₊ ^ e ≤ 1 * 1 := by
            gcongr
            · simpa using coeffBounded_of_mem_axisRing A hn e
            · exact pow_le_one₀ zero_le hdle
        _ = 1 := one_mul 1
  have h2 := coeffBounded_one_mul_of_le_one A h1 hg1 hdle (by rw [one_div, inv_mul_cancel₀ hdpos.ne'])
  rwa [← pow_two] at h2

theorem coeff_apply_zero (A : PowerSeriesFlow L) (e : ℕ) : A.coeff e 0 = 0 := by simp [PowerSeriesFlow.coeff, expansionCoeff]

theorem coeffBounded_zero (A : PowerSeriesFlow L) (t : ℝ≥0) : CoeffBounded A t 1 0 := fun e => by simp [coeff_apply_zero]

theorem exists_common_radius (s : Finset Ω) (P : ℝ≥0 → Ω → Prop) (mono : ∀ t t' x, t' ≤ t → P t x → P t' x)
    (h : ∀ x ∈ s, ∃ t, 0 < t ∧ t ≤ 1 ∧ P t x) : ∃ t, 0 < t ∧ t ≤ 1 ∧ ∀ x ∈ s, P t x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t₁, h1, h1', h1''⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨t₂, h2, h2', h2''⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min t₁ t₂, lt_min h1 h2, min_le_of_left_le h1', fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mono _ _ _ (min_le_right _ _) h2''
    · exact mono _ _ _ (min_le_left _ _) (h1'' x hx)

theorem exists_coeffBounded_of_mem_centerLocalization (A : PowerSeriesFlow L) (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {κ : Subfield Ω} (hκ : ∀ c ∈ κ, c ∈ A.Sg) {B' : Subalgebra k Ω}
    (hB' : IsAffineModel κ (normValuation Ω) L B') : ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧
      ∀ f : L, (f : Ω) ∈ centerLocalization (normValuation Ω) B' → CoeffBounded A t 1 f := by
  classical
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have hxc : x ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem hx
    rw [← hS] at hxc; exact hxc
  obtain ⟨s, hs⟩ := hB'.exists_finset_eq_adjoin_union
  replace hs := hs.symm
  have hsL : ∀ x ∈ B', x ∈ L := fun x hx => IsAffineModel.le_toSubalgebra hB' hx
  have step1 : ∀ x ∈ s, ∃ t, 0 < t ∧ t ≤ 1 ∧ ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩ := by
    intro x hx
    have hxB' : x ∈ B' := hs ▸ Algebra.subset_adjoin (Or.inr hx)
    have hxL := hsL x hxB'
    obtain ⟨g, hg, h, hh, hx'⟩ := (hB.2.2 x).1 hxL
    by_cases h0 : h = 0
    · have hx0 : x = 0 := by rw [hx', h0, div_zero]
      refine ⟨1, one_pos, le_rfl, fun hL => ?_⟩
      have e0 : (⟨x, hL⟩ : L) = 0 := by ext; simp [hx0]
      rw [e0]; exact coeffBounded_zero A 1
    · have hgL := IsAffineModel.le_toSubalgebra hB hg
      have hhL := IsAffineModel.le_toSubalgebra hB hh
      refine ⟨‖h‖₊ ^ 2, pow_pos (nnnorm_pos.mpr h0) 2, pow_le_one₀ zero_le (nnnorm_le_one_of_mem_axisRing A (hBS h hh)),
        fun hL => ?_⟩
      refine coeffBounded_of_mul_eq_of_mem_axisRing A (n := ⟨g, hgL⟩) (d := ⟨h, hhL⟩) (hBS g hg) (hBS h hh) h0 ?_ (hB'.2.1 x hxB')
      ext; simp [hx', h0]
  obtain ⟨t, ht0, ht1, ht⟩ := exists_common_radius s (fun t x => ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩)
    (fun t t' x h hP hL => coeffBounded_mono A (hP hL) h) step1
  have hk1 := nnnorm_algebraMap_le_one hk
  have step2 : ∀ x ∈ B', ∀ hL : x ∈ L, CoeffBounded A t 1 ⟨x, hL⟩ := by
    intro x hx
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact fun hL => coeffBounded_mono A (coeffBounded_of_mem_axisRing A (f := ⟨x, hL⟩) (hκ x hx)) ht1
      · exact ht x hx
    | algebraMap c =>
      intro hL
      have hc : (⟨algebraMap k Ω c, hL⟩ : L) = algebraMap k L c := by ext; simp
      rw [hc]; exact coeffBounded_algebraMap A t c (hk1 c)
    | add x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have hsum : (⟨x + y, hL⟩ : L) = ⟨x, hxL⟩ + ⟨y, hyL⟩ := by ext; simp
      rw [hsum]; exact coeffBounded_add A (ihx hxL) (ihy hyL)
    | mul x y hx hy ihx ihy =>
      intro hL
      have hxL := hsL x (hs ▸ hx)
      have hyL := hsL y (hs ▸ hy)
      have hprod : (⟨x * y, hL⟩ : L) = ⟨x, hxL⟩ * ⟨y, hyL⟩ := by ext; simp
      rw [hprod]; simpa using coeffBounded_mul A (ihx hxL) (ihy hyL)
  refine ⟨t, ht0, ht1, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := hf
  rw [normValuation_apply] at hh1
  have hgL := hsL g hg
  have hhL := hsL h hh
  have hinv := coeffBounded_inv A (step2 h hh hhL) (by simpa using hh1) (hk1 1)
  have hfeq : f = ⟨g, hgL⟩ * (⟨h, hhL⟩ : L)⁻¹ := by ext; simp [hfe, div_eq_mul_inv]
  rw [hfeq]; simpa using coeffBounded_mul A (step2 g hg hgL) hinv

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end CoefficientBoundsOnCenterLocalization
