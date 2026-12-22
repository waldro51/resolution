module

public import Desingularization.LogResolution.ContractionFlows.UniversalLeaf
public import Desingularization.LogResolution.ContractionFlows.MapAlongIsometry
public import Desingularization.LogResolution.ContractionFlows.TaylorShiftSubstitution
public import Desingularization.LogResolution.ContractionFlows.CoeffWeightedTendstoZero
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

section SubstCoeffEstimates

section WeightedCoeffBounded

open Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def WeightedCoeffBounded (f : PowerSeries P) (r s : ℝ) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ s

lemma norm_coeff_le_one_of_coeffNormLeOne {f : PowerSeries P} (hf : CoeffNormLeOne f) (n : ℕ) : ‖PowerSeries.coeff n f‖ ≤ 1 :=
  hf (Finsupp.single () n)

lemma coeffWeightedTendstoZero_iff {f : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) :
    CoeffWeightedTendstoZero f r ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ‖PowerSeries.coeff n f‖ * r ^ n ≤ ε := by
  unfold CoeffWeightedTendstoZero
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (hN n hn).trans_lt (half_lt_self hε)

lemma norm_sum_mul_le {ι : Type*} (s : Finset ι) (t : ι → P) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖t i‖ * c ≤ C) : ‖∑ i ∈ s, t i‖ * c ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc ‖t a + ∑ i ∈ s, t i‖ * c ≤ max ‖t a‖ ‖∑ i ∈ s, t i‖ * c :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hc
      _ = max (‖t a‖ * c) (‖∑ i ∈ s, t i‖ * c) := max_mul_of_nonneg _ _ hc
      _ ≤ C := max_le h1 h2

lemma norm_coeff_mul_mul_pow_of_mem_antidiagonal (f g : PowerSeries P) {r : ℝ} {n : ℕ} (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g‖ * r ^ n =
      (‖PowerSeries.coeff x.1 f‖ * r ^ x.1) * (‖PowerSeries.coeff x.2 g‖ * r ^ x.2) := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, norm_mul, pow_add]; ring

lemma nonneg_of_weightedCoeffBounded {f : PowerSeries P} {r s : ℝ} (hf : WeightedCoeffBounded f r s) : 0 ≤ s :=
  le_trans (by positivity) (hf 0)

lemma weightedCoeffBounded_mul {f g : PowerSeries P} {r a b : ℝ} (hr : 0 ≤ r) (hf : WeightedCoeffBounded f r a) (hg : WeightedCoeffBounded g r b) :
    WeightedCoeffBounded (f * g) r (a * b) := by
  intro n
  have ha := nonneg_of_weightedCoeffBounded hf
  have hb := nonneg_of_weightedCoeffBounded hg
  rw [PowerSeries.coeff_mul]
  refine norm_sum_mul_le _ _ (by positivity) (by positivity) fun x hx => ?_
  rw [norm_coeff_mul_mul_pow_of_mem_antidiagonal f g x hx]
  exact mul_le_mul (hf _) (hg _) (by positivity) ha

lemma weightedCoeffBounded_one {r : ℝ} : WeightedCoeffBounded (1 : PowerSeries P) r 1 := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBounded_pow {f : PowerSeries P} {r a : ℝ} (hr : 0 ≤ r) (hf : WeightedCoeffBounded f r a) : ∀ k : ℕ, WeightedCoeffBounded (f ^ k) r (a ^ k)
  | 0 => by simpa using (weightedCoeffBounded_one (P := P) (r := r))
  | k + 1 => by rw [pow_succ, pow_succ]; exact weightedCoeffBounded_mul hr (weightedCoeffBounded_pow hr hf k) hf

lemma exists_weightedCoeffBounded_of_coeffWeightedTendstoZero {f : PowerSeries P} {r : ℝ} (h : CoeffWeightedTendstoZero f r) : ∃ A, WeightedCoeffBounded f r A := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

lemma coeffWeightedTendstoZero_mul {f g : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : CoeffWeightedTendstoZero f r) (hg : CoeffWeightedTendstoZero g r) :
    CoeffWeightedTendstoZero (f * g) r := by
  obtain ⟨A, hA⟩ := exists_weightedCoeffBounded_of_coeffWeightedTendstoZero hf
  obtain ⟨B, hB⟩ := exists_weightedCoeffBounded_of_coeffWeightedTendstoZero hg
  have hA0 := nonneg_of_weightedCoeffBounded hA
  have hB0 := nonneg_of_weightedCoeffBounded hB
  rw [coeffWeightedTendstoZero_iff hr] at hf hg ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / (B + 1)) (by positivity)
  obtain ⟨N2, hN2⟩ := hg (ε / (A + 1)) (by positivity)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine norm_sum_mul_le _ _ (by positivity) hε.le fun x hx => ?_
  rw [norm_coeff_mul_mul_pow_of_mem_antidiagonal f g x hx]
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h1 : N1 ≤ x.1
  · calc _ ≤ ε / (B + 1) * B := mul_le_mul (hN1 _ h1) (hB _) (by positivity) (by positivity)
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  · have h2 : N2 ≤ x.2 := by omega
    calc _ ≤ A * (ε / (A + 1)) := mul_le_mul (hA _) (hN2 _ h2) (by positivity) hA0
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

lemma coeffWeightedTendstoZero_one {r : ℝ} (hr : 0 ≤ r) : CoeffWeightedTendstoZero (1 : PowerSeries P) r := by
  rw [coeffWeightedTendstoZero_iff hr]
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  rw [PowerSeries.coeff_one, if_neg (by omega)]
  simpa using hε.le

lemma coeffWeightedTendstoZero_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, CoeffWeightedTendstoZero (f i) r) : CoeffWeightedTendstoZero (∏ i ∈ s, f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffWeightedTendstoZero_one (P := P) hr
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffWeightedTendstoZero_mul hr (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffWeightedTendstoZero_pow {f : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : CoeffWeightedTendstoZero f r) :
    ∀ k : ℕ, CoeffWeightedTendstoZero (f ^ k) r
  | 0 => by simpa using coeffWeightedTendstoZero_one (P := P) hr
  | k + 1 => by rw [pow_succ]; exact coeffWeightedTendstoZero_mul hr (coeffWeightedTendstoZero_pow hr hf k) hf

lemma weightedCoeffBounded_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, WeightedCoeffBounded (f i) r (a i)) : WeightedCoeffBounded (∏ i ∈ s, f i) r (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBounded_one (P := P) (r := r)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact weightedCoeffBounded_mul hr (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffWeightedTendstoZero_of_coeffNormLeOne {f : PowerSeries P} (hf : CoeffNormLeOne f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    CoeffWeightedTendstoZero f r :=
  squeeze_zero (fun n => by positivity) (fun n => by
    calc ‖PowerSeries.coeff n f‖ * r ^ n ≤ 1 * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_coeff_le_one_of_coeffNormLeOne hf n) (by positivity)
      _ = r ^ n := one_mul _) (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

lemma coeffWeightedTendstoZero_map_of_norm_eq {g : P →+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {f : PowerSeries P} {r : ℝ}
    (h : CoeffWeightedTendstoZero f r) : CoeffWeightedTendstoZero (PowerSeries.map g f) r := by
  unfold CoeffWeightedTendstoZero at *
  simpa only [PowerSeries.coeff_map, hg] using h

theorem exists_lt_one_weightedCoeff_le_of_artinSchreier {p : ℕ} [hp : Fact p.Prime] [CharP P p] {c : P} (hc : ‖c‖ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) {η h : PowerSeries P} (hη : CoeffWeightedTendstoZero η r) (hh : CoeffNormLeOne h)
    (hh0 : PowerSeries.constantCoeff h = 0) (he : η ^ p - PowerSeries.C c * η = h) :
    ∃ s, 0 < s ∧ s < 1 ∧ ∀ n, ‖PowerSeries.coeff n η‖ * r ^ n ≤ s := by
  set a : ℕ → ℝ := fun n => ‖PowerSeries.coeff n η‖ * r ^ n with ha_def
  obtain ⟨N, hN⟩ := (coeffWeightedTendstoZero_iff hr).1 hη (1 / 2) (by norm_num)
  have hlt : ∀ n, a n < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, hn1⟩ := hcon
    have hn1N : n1 < N := by
      by_contra hh'
      push Not at hh'
      have := hN n1 hh'
      simp only [a] at hn1
      linarith
    obtain ⟨n0, -, hn0⟩ := (Finset.range N).exists_max_image a ⟨n1, Finset.mem_range.2 hn1N⟩
    have hM1 : 1 ≤ a n0 := hn1.trans (hn0 n1 (Finset.mem_range.2 hn1N))
    have hmax : ∀ m, a m ≤ a n0 := fun m => by
      by_cases hm : m < N
      · exact hn0 m (Finset.mem_range.2 hm)
      · push Not at hm
        have := hN m hm
        simp only [a] at this ⊢
        linarith
    set k := n0 * p with hk
    have hcoef : PowerSeries.coeff k h =
        PowerSeries.coeff n0 η ^ p - c * PowerSeries.coeff k η := by
      rw [← he, map_sub, PowerSeries.coeff_C_mul, coeff_pow_char p k η, if_pos (dvd_mul_left p n0),
        hk, Nat.mul_div_cancel n0 hp.out.pos]
    have hX : ‖PowerSeries.coeff n0 η ^ p‖ * r ^ k = a n0 ^ p := by
      simp only [a]; rw [norm_pow, hk, pow_mul, ← mul_pow]
    have hY : ‖c * PowerSeries.coeff k η‖ * r ^ k < ‖PowerSeries.coeff n0 η ^ p‖ * r ^ k := by
      rw [hX, norm_mul, mul_assoc]
      calc ‖c‖ * (‖PowerSeries.coeff k η‖ * r ^ k) ≤ ‖c‖ * a n0 :=
            mul_le_mul_of_nonneg_left (hmax k) (norm_nonneg _)
        _ < a n0 := by nlinarith
        _ ≤ a n0 ^ p := le_self_pow₀ hM1 hp.out.ne_zero
    have hY' := lt_of_mul_lt_mul_right hY (by positivity)
    have hXle : ‖PowerSeries.coeff n0 η ^ p‖ ≤ ‖PowerSeries.coeff k h‖ := by
      rw [hcoef]
      have := IsUltrametricDist.norm_add_le_max (PowerSeries.coeff n0 η ^ p - c * PowerSeries.coeff k η)
        (c * PowerSeries.coeff k η)
      rw [sub_add_cancel] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · exact absurd h' (not_le.2 hY')
    have hbig : 1 ≤ ‖PowerSeries.coeff k h‖ * r ^ k := by
      calc (1 : ℝ) ≤ a n0 ^ p := one_le_pow₀ hM1
        _ = _ := hX.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hXle (by positivity)
    rcases Nat.eq_zero_or_pos n0 with h00 | h0pos
    · have hk0 : k = 0 := by rw [hk, h00, zero_mul]
      rw [hk0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0] at hbig
      norm_num at hbig
    · have hkpos : k ≠ 0 := by rw [hk]; exact (Nat.mul_pos h0pos hp.out.pos).ne'
      have : ‖PowerSeries.coeff k h‖ * r ^ k ≤ r :=
        calc _ ≤ 1 * r ^ k := mul_le_mul_of_nonneg_right (norm_coeff_le_one_of_coeffNormLeOne hh k) (by positivity)
          _ = r ^ k := one_mul _
          _ ≤ r := pow_le_of_le_one hr hr1.le hkpos
      linarith
  obtain ⟨i, -, hi⟩ := (Finset.range (N + 1)).exists_max_image a ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨max (a i) (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (hlt i) (by norm_num), fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact (hi n (Finset.mem_range.2 hn)).trans (le_max_left _ _)
  · exact (hN n (by omega)).trans (le_max_right _ _)

end
end Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound

end WeightedCoeffBounded

section SubstCoeffEstimates

open Filter MvPowerSeries
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma norm_finsum_mul_le {ι : Type*} (t : ι → P) (hfin : (Function.support t).Finite) {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (h : ∀ i, ‖t i‖ * c ≤ C) : ‖∑ᶠ i, t i‖ * c ≤ C := by
  rw [finsum_eq_sum t hfin]
  exact norm_sum_mul_le _ _ hc hC fun i _ => h i

lemma coeff_subst_eq_finsum {ζ : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (F : MvPowerSeries (Fin j) P) (n : ℕ) :
    PowerSeries.coeff n (subst ζ F : PowerSeries P) =
      ∑ᶠ d : Fin j →₀ ℕ, coeff d F • PowerSeries.coeff n (d.prod fun m e => ζ m ^ e) ∧
    (Function.support fun d : Fin j →₀ ℕ =>
      coeff d F • PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)).Finite := by
  have ha : HasSubst ζ := hasSubst_of_constantCoeff_zero hζ0
  have hc : ∀ f : PowerSeries P, PowerSeries.coeff n f = coeff (Finsupp.single () n) f :=
    fun f => by rw [PowerSeries.coeff_def (s := Finsupp.single () n) (by simp)]
  simp only [hc]
  exact ⟨coeff_subst ha F _, coeff_subst_finite ha F _⟩

lemma weightedCoeffBounded_finsuppProd_pow {ζ : Fin j → PowerSeries P} {r s : ℝ} (hr : 0 ≤ r) (hG : ∀ m, WeightedCoeffBounded (ζ m) r s)
    (d : Fin j →₀ ℕ) : WeightedCoeffBounded (d.prod fun m e => ζ m ^ e) r (s ^ d.degree) := by
  unfold Finsupp.prod
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact weightedCoeffBounded_prod _ _ _ hr fun m _ => weightedCoeffBounded_pow hr (hG m) _

lemma coeffWeightedTendstoZero_finsuppProd_pow {ζ : Fin j → PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hζ : ∀ m, CoeffWeightedTendstoZero (ζ m) r)
    (d : Fin j →₀ ℕ) : CoeffWeightedTendstoZero (d.prod fun m e => ζ m ^ e) r := by
  unfold Finsupp.prod
  exact coeffWeightedTendstoZero_prod _ _ hr fun m _ => coeffWeightedTendstoZero_pow hr (hζ m) _

theorem coeffWeightedTendstoZero_subst {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs : s < 1)
    {ζ : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (hζ : ∀ m, CoeffWeightedTendstoZero (ζ m) r) (hG : ∀ m n, ‖PowerSeries.coeff n (ζ m)‖ * r ^ n ≤ s)
    {F : MvPowerSeries (Fin j) P} (hF : CoeffNormLeOne F) :
    CoeffWeightedTendstoZero (subst ζ F : PowerSeries P) r ∧
      ∀ n, (0 < n ∨ constantCoeff F = 0) →
        ‖PowerSeries.coeff n (subst ζ F : PowerSeries P)‖ * r ^ n ≤ s := by
  have hGB : ∀ m, WeightedCoeffBounded (ζ m) r s := hG
  have hterm : ∀ (d : Fin j →₀ ℕ) n,
      ‖coeff d F • PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n ≤
        ‖PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n := fun d n => by
    rw [smul_eq_mul, norm_mul, mul_assoc]
    calc _ ≤ 1 * (‖PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n) :=
          mul_le_mul_of_nonneg_right (hF d) (by positivity)
      _ = _ := one_mul _
  constructor
  · rw [coeffWeightedTendstoZero_iff hr]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hs
    set T := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) K).toFinset
    have hev : ∀ᶠ n in atTop, ∀ d ∈ T,
        ‖PowerSeries.coeff n (d.prod fun m e => ζ m ^ e)‖ * r ^ n ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro d _
      obtain ⟨N, hN⟩ := (coeffWeightedTendstoZero_iff hr).1 (coeffWeightedTendstoZero_finsuppProd_pow hr hζ d) ε hε
      exact eventually_atTop.2 ⟨N, hN⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hc, hfin⟩ := coeff_subst_eq_finsum hζ0 F n
    rw [hc]
    refine norm_finsum_mul_le _ hfin (by positivity) hε.le fun d => (hterm d n).trans ?_
    by_cases hd : d.degree ≤ K
    · exact hN n hn d ((Set.Finite.mem_toFinset _).2 hd)
    · push Not at hd
      calc _ ≤ s ^ d.degree := weightedCoeffBounded_finsuppProd_pow hr hGB d n
        _ ≤ s ^ K := pow_le_pow_of_le_one hs0.le hs.le hd.le
        _ ≤ ε := hK.le
  · intro n hn
    obtain ⟨hc, hfin⟩ := coeff_subst_eq_finsum hζ0 F n
    rw [hc]
    refine norm_finsum_mul_le _ hfin (by positivity) hs0.le fun d => ?_
    by_cases hd : d = 0
    · subst hd
      rcases hn with hn | h0
      · simp [Finsupp.prod_zero_index, PowerSeries.coeff_one, hn.ne']
        exact hs0.le
      · rw [coeff_zero_eq_constantCoeff_apply, h0]
        simpa using hs0.le
    · refine (hterm d n).trans ?_
      calc _ ≤ s ^ d.degree := weightedCoeffBounded_finsuppProd_pow hr hGB d n
        _ ≤ s := pow_le_of_le_one hs0.le hs.le fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)

theorem coeffWeightedTendstoZero_powerSeries_subst {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {θ ξ : PowerSeries P} (hθ : CoeffNormLeOne θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hξ : CoeffWeightedTendstoZero ξ r) :
    CoeffWeightedTendstoZero (PowerSeries.subst θ ξ) r ∧ ∀ s : ℝ, 0 ≤ s → (∀ n, ‖PowerSeries.coeff n ξ‖ * r ^ n ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (PowerSeries.subst θ ξ)‖ * r ^ n ≤ s := by
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero' hθ0
  have hθG : WeightedCoeffBounded θ r r := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ0]; simpa using hr
    · calc _ ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right (norm_coeff_le_one_of_coeffNormLeOne hθ n) (by positivity)
        _ = r ^ n := one_mul _
        _ ≤ r := pow_le_of_le_one hr hr1.le hn.ne'
  have hpow : ∀ k, WeightedCoeffBounded (θ ^ k) r (r ^ k) := weightedCoeffBounded_pow hr hθG
  have hterm : ∀ k n, ‖PowerSeries.coeff k ξ • PowerSeries.coeff n (θ ^ k)‖ * r ^ n ≤
      ‖PowerSeries.coeff k ξ‖ * r ^ k := fun k n => by
    rw [smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpow k n) (norm_nonneg _)
  have hθd : CoeffWeightedTendstoZero θ r := coeffWeightedTendstoZero_of_coeffNormLeOne hθ hr hr1
  refine ⟨?_, fun s hs hξs n => ?_⟩
  · rw [coeffWeightedTendstoZero_iff hr] at hξ ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hξ ε hε
    have hev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K,
        ‖PowerSeries.coeff n (θ ^ k)‖ * r ^ n ≤ ε / (‖PowerSeries.coeff k ξ‖ + 1) := by
      rw [Filter.eventually_all_finset]
      intro k _
      obtain ⟨N, hN⟩ := (coeffWeightedTendstoZero_iff hr).1 (coeffWeightedTendstoZero_pow hr hθd k)
        (ε / (‖PowerSeries.coeff k ξ‖ + 1)) (by positivity)
      exact eventually_atTop.2 ⟨N, hN⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    rw [PowerSeries.coeff_subst' ha]
    refine norm_finsum_mul_le _ (PowerSeries.coeff_subst_finite' ha ξ n) (by positivity) hε.le
      fun k => ?_
    by_cases hk : K ≤ k
    · exact (hterm k n).trans (hK k hk)
    · push Not at hk
      rw [smul_eq_mul, norm_mul, mul_assoc]
      have h1 := hN n hn k (Finset.mem_range.2 hk)
      calc _ ≤ ‖PowerSeries.coeff k ξ‖ * (ε / (‖PowerSeries.coeff k ξ‖ + 1)) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (PowerSeries.coeff k ξ)]
  · rw [PowerSeries.coeff_subst' ha]
    exact norm_finsum_mul_le _ (PowerSeries.coeff_subst_finite' ha ξ n) (by positivity) hs
      fun k => (hterm k n).trans (hξs k)

end
end Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound

end SubstCoeffEstimates

end SubstCoeffEstimates

section CoeffWeightedTendstoZeroSubst

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem coeffWeightedTendstoZero_of_coeffNormLeOne {f : PowerSeries P} (hf : CoeffNormLeOne f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    CoeffWeightedTendstoZero f r :=
  Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.coeffWeightedTendstoZero_of_coeffNormLeOne hf h0 h1

theorem coeffWeightedTendstoZero_map {g : P →+* P} (hg : IsIsometric g) {f : PowerSeries P} {r : ℝ} (h : CoeffWeightedTendstoZero f r) :
    CoeffWeightedTendstoZero (PowerSeries.map g f) r :=
  coeffWeightedTendstoZero_map_of_norm_eq hg h

theorem coeffWeightedTendstoZero_subst_of_constantCoeff_eq_zero {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs : s < 1) {ζ : Fin j → PowerSeries P}
    (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0) (hζ : ∀ m, CoeffWeightedTendstoZero (ζ m) r)
    (hG : ∀ m n, ‖PowerSeries.coeff n (ζ m)‖ * r ^ n ≤ s) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F)
    (hF0 : constantCoeff F = 0) :
    CoeffWeightedTendstoZero (subst ζ F) r ∧ ∀ n, ‖PowerSeries.coeff n (subst ζ F : PowerSeries P)‖ * r ^ n ≤ s := by
  have key := Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.coeffWeightedTendstoZero_subst hr hs0 hs hζ0 hζ hG hF
  exact ⟨key.1, fun n => key.2 n (Or.inr hF0)⟩

theorem coeffWeightedTendstoZero_powerSeries_subst {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {θ ξ : PowerSeries P} (hθ : CoeffNormLeOne θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hξ : CoeffWeightedTendstoZero ξ r) {s : ℝ} (hs : 0 ≤ s) :
    CoeffWeightedTendstoZero (PowerSeries.subst θ ξ) r ∧ ((∀ n, ‖PowerSeries.coeff n ξ‖ * r ^ n ≤ s) →
      ∀ n, ‖PowerSeries.coeff n (PowerSeries.subst θ ξ)‖ * r ^ n ≤ s) := by
  have key := Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.coeffWeightedTendstoZero_powerSeries_subst hr hr1 hθ hθ0 hξ
  exact ⟨key.1, key.2 s hs⟩

theorem exists_lt_one_weightedCoeff_le_of_artinSchreier {p : ℕ} [Fact p.Prime] [CharP P p] {c : P} (hc : ‖c‖ < 1) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < 1) {η h : PowerSeries P} (hη : CoeffWeightedTendstoZero η r) (hh : CoeffNormLeOne h)
    (hh0 : PowerSeries.constantCoeff h = 0) (he : η ^ p - PowerSeries.C c * η = h) :
    ∃ s, 0 < s ∧ s < 1 ∧ ∀ n, ‖PowerSeries.coeff n η‖ * r ^ n ≤ s :=
  Desingularization.LogResolution.ArtinSchreierFlows.WeightedCoefficientBound.exists_lt_one_weightedCoeff_le_of_artinSchreier hc hr hr1 hη hh hh0 he

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end CoeffWeightedTendstoZeroSubst

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma subst_artinSchreierLevelMap_eq_iff_subst_artinSchreierSubst {p : ℕ} [Fact p.Prime] [CharP P p] {v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P} (hπ : ‖π‖ ≤ 1)
    (hv : ∀ m, CoeffNormLeOne (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    {ζ w : Fin j → PowerSeries P} (hζ0 : ∀ m, PowerSeries.constantCoeff (ζ m) = 0)
    (hw0 : ∀ m, PowerSeries.constantCoeff (w m) = 0) :
    (∀ m, (subst ζ (mvTaylorShiftSubConst z (artinSchreierLevelMap p v a π m)) : PowerSeries P) = w m) ↔
      ∀ n, (subst ζ (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries P) =
        subst w (mvTaylorShiftSubConst (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m)) (d n)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hASI : ∀ n, CoeffNormLeOne (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun n => ⟨coeffNormLeOne_artinSchreier a hπ n, constantCoeff_artinSchreier hp a π n⟩
  set y : Fin j → P := fun n => Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun n => (coeffNormLeOne_mvTaylorShiftSubConst hz (hASI n).1).2.2.2 (hASI n).2
  have E0 : ∀ m, mvTaylorShiftSubConst z (artinSchreierLevelMap p v a π m) = subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (mvTaylorShiftSubConst y (v m)) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (v m) := fun m => by
    have h := mvTaylorShiftSubConst_subst hz hASI (hv m).1
    rw [show (fun n => mvTaylorShiftSubConst z (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from
      funext (mvTaylorShiftSubConst_artinSchreierSubst hz a hπ)] at h
    exact h
  set x : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m) with hx
  have hxy : x = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y (v m) := funext fun m => (E0 m).2
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (coeffNormLeOne_mvTaylorShiftSubConst hz (coeffNormLeOne_artinSchreierConj hp (fun m => (hv m).1) a hπ m)).2.2.2
    (constantCoeff_artinSchreierConj hp (fun m => (hv m).2) a π m)
  have hrv : ∀ m, CoeffNormLeOne (mvTaylorShiftSubConst y (v m)) ∧ constantCoeff (mvTaylorShiftSubConst y (v m)) = 0 :=
    fun m => ⟨(coeffNormLeOne_mvTaylorShiftSubConst hyD (hv m).1).1, (coeffNormLeOne_mvTaylorShiftSubConst hyD (hv m).1).2.1⟩
  have hrd : ∀ m, CoeffNormLeOne (mvTaylorShiftSubConst x (d m)) ∧ constantCoeff (mvTaylorShiftSubConst x (d m)) = 0 :=
    fun m => ⟨(coeffNormLeOne_mvTaylorShiftSubConst hxD (hd m).1).1, (coeffNormLeOne_mvTaylorShiftSubConst hxD (hd m).1).2.1⟩
  have I1 : ∀ m, subst (fun n => mvTaylorShiftSubConst y (v n)) (mvTaylorShiftSubConst x (d m)) = X m ∧ y m = Desingularization.NonarchimedeanAnalysis.evalTsum x (d m) := fun m => by
    have h := mvTaylorShiftSubConst_subst hyD hv (hd m).1
    rw [hvd m, (mvTaylorShiftSubConst_X hyD m).1, (mvTaylorShiftSubConst_X hyD m).2, ← hxy] at h
    exact ⟨h.1.symm, h.2⟩
  have I2 : ∀ m, subst (fun n => mvTaylorShiftSubConst x (d n)) (mvTaylorShiftSubConst y (v m)) = X m := fun m => by
    have h := mvTaylorShiftSubConst_subst hxD hd (hv m).1
    rw [hdv m, (mvTaylorShiftSubConst_X hxD m).1, show (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum x (d n)) = y from funext fun n => (I1 n).2.symm] at h
    exact h.1.symm
  have hAζ : ∀ n, PowerSeries.constantCoeff (subst ζ (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries P) = 0 :=
    fun n => constantCoeff_subst_eq_zero hζ0 (hASI n).2
  have K : ∀ m, (subst ζ (mvTaylorShiftSubConst z (artinSchreierLevelMap p v a π m)) : PowerSeries P) =
      subst (fun n => (subst ζ (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries P)) (mvTaylorShiftSubConst y (v m)) := fun m => by
    rw [(E0 m).1, subst_subst (fun n => (hASI n).2) hζ0]
  constructor
  · intro h n
    rw [← funext h, funext K, ← subst_subst (fun m => (hrv m).2) hAζ, (I1 n).1, subst_X_of_constantCoeff_eq_zero hAζ]
  · intro h m
    rw [K m, funext h, ← subst_subst (fun n => (hrd n).2) hw0, I2 m, subst_X_of_constantCoeff_eq_zero hw0]

lemma map_symm_map (g : P ≃+* P) {σ : Type} (f : MvPowerSeries σ P) :
    map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma exists_mvTaylorShiftSubConst_transport_of_symmetry {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {g : P ≃+* P} (hg : IsIsometric g) {τl τ1 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτl : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τl) (hτ1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ1)
    (c1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τl (G m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (G l)) (τ1 m))
    {z z' : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hz' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z')
    (hτz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (z' l)) (τl m) = z m)
    {w0 V : Fin j → PowerSeries P} (hw0 : ∀ m, PowerSeries.constantCoeff (w0 m) = 0)
    (hV0 : ∀ m, PowerSeries.constantCoeff (V m) = 0)
    (hw : ∀ m, (subst w0 (mvTaylorShiftSubConst z (G m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (V l)) (mvTaylorShiftSubConst (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum z' (G l))) (τ1 m))) :
    ∃ F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, CoeffNormLeOne (F m) ∧ constantCoeff (F m) = 0) ∧
      ∀ m, (subst (fun l => PowerSeries.map (g.symm : P →+* P) (subst w0 (F l) : PowerSeries P))
        (mvTaylorShiftSubConst z' (G m)) : PowerSeries P) = V m := by
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  set y' : Fin j → P := fun l => (g : P →+* P) (z' l) with hy'def
  have hy' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y' := fun l => by simp only [y']; rw [hg']; exact hz' l
  have hτz' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y' (τl m) = z m := hτz
  set x₀ : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (G m) with hx₀def
  have hx₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x₀ := fun m => (coeffNormLeOne_mvTaylorShiftSubConst hz (hG m).1).2.2.2 (hG m).2
  set gx : Fin j → P := fun l => (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum z' (G l)) with hgxdef
  have hgx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc gx := fun l => by
    simp only [gx]; rw [hg']; exact (coeffNormLeOne_mvTaylorShiftSubConst hz' (hG l).1).2.2.2 (hG l).2
  have hw' : ∀ m, (subst w0 (mvTaylorShiftSubConst z (G m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (V l)) (mvTaylorShiftSubConst gx (τ1 m)) := hw
  have hgG : ∀ l, CoeffNormLeOne (map (g : P →+* P) (G l)) ∧ constantCoeff (map (g : P →+* P) (G l)) = 0 :=
    fun l => ⟨coeffNormLeOne_map hg' (hG l).1, constantCoeff_map_eq_zero _ (hG l).2⟩
  have RM : ∀ l, map (g : P →+* P) (mvTaylorShiftSubConst z' (G l)) = mvTaylorShiftSubConst y' (map (g : P →+* P) (G l)) ∧
      (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.evalTsum z' (G l)) = Desingularization.NonarchimedeanAnalysis.evalTsum y' (map (g : P →+* P) (G l)) :=
    fun l => mvTaylorShiftSubConst_map hg' hz' (hG l).1
  have hχ0 : ∀ l, constantCoeff (mvTaylorShiftSubConst y' (τl l)) = 0 := fun l => (coeffNormLeOne_mvTaylorShiftSubConst hy' (hτl.1 l).1).2.1
  have E1 : ∀ m, subst (fun l => mvTaylorShiftSubConst y' (τl l)) (mvTaylorShiftSubConst z (G m)) =
      subst (fun l => map (g : P →+* P) (mvTaylorShiftSubConst z' (G l))) (mvTaylorShiftSubConst gx (τ1 m)) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum gx (τ1 m) = x₀ m := by
    intro m
    have h1 := mvTaylorShiftSubConst_comp hy' hτl (hG m).1
    rw [show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum y' (τl m)) = z from funext hτz', c1 m,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hgG l).2)] at h1
    have h2 := mvTaylorShiftSubConst_subst hy' hgG (hτ1.1 m).1
    rw [show (fun l => mvTaylorShiftSubConst y' (map (g : P →+* P) (G l))) = fun l => map (g : P →+* P) (mvTaylorShiftSubConst z' (G l)) from
      funext fun l => (RM l).1.symm,
      show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum y' (map (g : P →+* P) (G l))) = gx from funext fun l => (RM l).2.symm] at h2
    exact ⟨h1.1.symm.trans h2.1, h2.2.symm.trans h1.2⟩
  obtain ⟨σl, hσl, hσl1, hσl2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτl
  have hχb : ∀ l, CoeffNormLeOne (mvTaylorShiftSubConst z (σl l)) ∧ constantCoeff (mvTaylorShiftSubConst z (σl l)) = 0 :=
    fun l => ⟨(coeffNormLeOne_mvTaylorShiftSubConst hz (hσl.1 l).1).1, (coeffNormLeOne_mvTaylorShiftSubConst hz (hσl.1 l).1).2.1⟩
  have Ev1 : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (σl m) = y' m := fun m => by
    have h := (mvTaylorShiftSubConst_comp hy' hτl (hσl.1 m).1).2
    rw [hσl1 m, (mvTaylorShiftSubConst_X hy' m).2, show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum y' (τl l)) = z from funext hτz'] at h
    exact h.symm
  have Inv1 : ∀ l, subst (fun m => mvTaylorShiftSubConst z (σl m)) (mvTaylorShiftSubConst y' (τl l)) = X l := fun l => by
    have h := (mvTaylorShiftSubConst_comp hz hσl (hτl.1 l).1).1
    rw [hσl2 l, (mvTaylorShiftSubConst_X hz l).1, show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (σl m)) = y' from funext Ev1] at h
    exact h.symm
  have hζ0 : ∀ l, PowerSeries.constantCoeff (subst w0 (mvTaylorShiftSubConst z (σl l)) : PowerSeries P) = 0 :=
    fun l => constantCoeff_subst_eq_zero hw0 (hχb l).2
  have Z1 : ∀ l, (subst (fun s => (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P)) (mvTaylorShiftSubConst y' (τl l)) : PowerSeries P)
      = w0 l := fun l => by
    rw [← subst_subst (fun s => (hχb s).2) hw0, Inv1 l, subst_X_of_constantCoeff_eq_zero hw0]
  have hgRc0 : ∀ l, constantCoeff (map (g : P →+* P) (mvTaylorShiftSubConst z' (G l))) = 0 :=
    fun l => constantCoeff_map_eq_zero _ (coeffNormLeOne_mvTaylorShiftSubConst hz' (hG l).1).2.1
  have hψ0 : ∀ m, constantCoeff (mvTaylorShiftSubConst gx (τ1 m)) = 0 := fun m => (coeffNormLeOne_mvTaylorShiftSubConst hgx (hτ1.1 m).1).2.1
  have Z2 : ∀ m, (subst w0 (mvTaylorShiftSubConst z (G m)) : PowerSeries P) = subst (fun l =>
      (subst (fun s => (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P)) (map (g : P →+* P) (mvTaylorShiftSubConst z' (G l))) :
        PowerSeries P)) (mvTaylorShiftSubConst gx (τ1 m)) := fun m => by
    calc (subst w0 (mvTaylorShiftSubConst z (G m)) : PowerSeries P) = subst (fun l => (subst (fun s =>
          (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P)) (mvTaylorShiftSubConst y' (τl l)) : PowerSeries P)) (mvTaylorShiftSubConst z (G m)) := by
          rw [funext Z1]
      _ = _ := by rw [← subst_subst hχ0 hζ0, (E1 m).1, subst_subst hgRc0 hζ0]
  obtain ⟨σ1, hσ1, hσ11, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ1
  have Inv2 : ∀ l, subst (fun m => mvTaylorShiftSubConst gx (τ1 m)) (mvTaylorShiftSubConst x₀ (σ1 l)) = X l := fun l => by
    have h := (mvTaylorShiftSubConst_comp hgx hτ1 (hσ1.1 l).1).1
    rw [hσ11 l, (mvTaylorShiftSubConst_X hgx l).1, show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum gx (τ1 m)) = x₀ from funext fun m => (E1 m).2] at h
    exact h.symm
  have hW0 : ∀ l, PowerSeries.constantCoeff (subst (fun s => (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (mvTaylorShiftSubConst z' (G l))) : PowerSeries P) = 0 := fun l => constantCoeff_subst_eq_zero hζ0 (hgRc0 l)
  have hgV0 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (g : P →+* P) (V l)) = 0 := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0 l, map_zero]
  have Cancel : ∀ l, (subst (fun s => (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (mvTaylorShiftSubConst z' (G l))) : PowerSeries P) = PowerSeries.map (g : P →+* P) (V l) := by
    intro l
    rw [← subst_X_of_constantCoeff_eq_zero hW0 l, ← Inv2 l, subst_subst hψ0 hW0, funext fun m => ((Z2 m).symm.trans (hw' m)), ← subst_subst hψ0 hgV0,
      Inv2 l, subst_X_of_constantCoeff_eq_zero hgV0]
  refine ⟨fun l => mvTaylorShiftSubConst z (σl l), hχb, fun m => ?_⟩
  have h1 : (map (g.symm : P →+* P) (subst (fun s => (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P))
      (map (g : P →+* P) (mvTaylorShiftSubConst z' (G m)))) : PowerSeries P) =
      subst (fun s => map (g.symm : P →+* P) (subst w0 (mvTaylorShiftSubConst z (σl s)) : PowerSeries P)) (mvTaylorShiftSubConst z' (G m)) := by
    rw [map_subst hζ0, map_symm_map]
  have h3 := congrArg (map (g.symm : P →+* P)) (Cancel m)
  exact h1.symm.trans (h3.trans (map_symm_map g (V m)))

lemma coeffWeightedTendstoZero_of_coeff_eq_of_pos {f g : PowerSeries P} {r : ℝ} (hf : CoeffWeightedTendstoZero f r)
    (h : ∀ n, 0 < n → PowerSeries.coeff n g = PowerSeries.coeff n f) : CoeffWeightedTendstoZero g r := by
  unfold CoeffWeightedTendstoZero at *
  refine hf.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  rw [h n hn]

lemma norm_coeff_mul_pow_le_of_coeffNormLeOne {f : PowerSeries P} (hf : CoeffNormLeOne f) (hf0 : PowerSeries.constantCoeff f = 0) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n f‖ * r ^ n ≤ r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hf0, hr]
  · calc ‖PowerSeries.coeff n f‖ * r ^ n ≤ 1 * r ^ n :=
          mul_le_mul_of_nonneg_right (WeightedCoefficientBound.norm_coeff_le_one_of_coeffNormLeOne hf n) (by positivity)
      _ ≤ r := by rw [one_mul]; exact pow_le_of_le_one hr hr1 hn.ne'

lemma exists_pow_char_sub_mul_eq {p : ℕ} [Fact p.Prime] [IsAlgClosed P] (c h : P) : ∃ y : P, y ^ p - c * y = h := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C h) (by
      rw [sub_sub, Polynomial.degree_sub_eq_left_of_degree_lt]
      · rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : p ≠ 0)
      · rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_linear_le (by exact_mod_cast (by omega : 1 < p)))
  refine ⟨y, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hy
  linear_combination hy

theorem artinSchreierSplitsOn_of_symmetry {p : ℕ} [Fact p.Prime] [CharP P p] [IsAlgClosed P] {v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}
    (hv : ∀ m, CoeffNormLeOne (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m) (hπ : ‖π‖ < 1) (hπ0 : π ≠ 0)
    {u : Fin j → PowerSeries P} (hu : ∀ m, CoeffNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0)
    {g : P ≃+* P} (hg : IsIsometric g) {τl τ1 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτl : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τl) (hτ1 : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ1)
    (c1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τl (artinSchreierLevelMap p v a π m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (artinSchreierLevelMap p v a π l)) (τ1 m))
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1) {z z' : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hz' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z')
    (hzx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p v a π m) = evalViaTaylorShift T₀ (u m)) (hzx' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p v a π m) = evalViaTaylorShift T₀' (u m))
    (hτz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (z' l)) (τl m) = z m)
    {θ : PowerSeries P} (hθ : CoeffNormLeOne θ) (hθ0 : PowerSeries.constantCoeff θ = 0)
    (hθu : ∀ m, PowerSeries.subst θ (taylorShiftSubConst T₀ (u m)) =
      subst (fun l => PowerSeries.map (g : P →+* P) (taylorShiftSubConst T₀' (u l))) (mvTaylorShiftSubConst (fun l => g (evalViaTaylorShift T₀' (u l))) (τ1 m)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ArtinSchreierSplitsOn p π (subst u (d a)) T₀ r → ArtinSchreierSplitsOn p π (subst u (d a)) T₀' r := by
  rintro ⟨Y, hY, hYd⟩
  have hYd' : CoeffWeightedTendstoZero Y r := hYd
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have := charP_mvPowerSeries (Q := P) p Unit
  have hπ1 : ‖π‖ ≤ 1 := hπ.le
  have hc : ‖π ^ (p - 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ (by have := (Fact.out : p.Prime).two_le; omega)
  have hHI : CoeffNormLeOne (subst u (d a) : PowerSeries P) := coeffNormLeOne_subst_of_constantCoeff_eq_zero (fun m => (hu m).2) (fun m => (hu m).1) (hd a).1
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => evalViaTaylorShift T₀ (u m)) := fun m => (coeffNormLeOne_taylorShiftSubConst h0 (hu m).1).2.2.2 (hu m).2
  have hru : ∀ m, CoeffNormLeOne (taylorShiftSubConst T₀ (u m)) ∧ PowerSeries.constantCoeff (taylorShiftSubConst T₀ (u m)) = 0 :=
    fun m => ⟨(coeffNormLeOne_taylorShiftSubConst h0 (hu m).1).1, (coeffNormLeOne_taylorShiftSubConst h0 (hu m).1).2.1⟩
  have hru' : ∀ m, CoeffNormLeOne (taylorShiftSubConst T₀' (u m)) ∧ PowerSeries.constantCoeff (taylorShiftSubConst T₀' (u m)) = 0 :=
    fun m => ⟨(coeffNormLeOne_taylorShiftSubConst h0' (hu m).1).1, (coeffNormLeOne_taylorShiftSubConst h0' (hu m).1).2.1⟩
  have RC := taylorShiftSubConst_mvSubst h0 hu (hd a).1
  have RC' := taylorShiftSubConst_mvSubst h0' hu (hd a).1
  have hY0 : PowerSeries.constantCoeff Y ^ p - π ^ (p - 1) * PowerSeries.constantCoeff Y =
      evalViaTaylorShift T₀ (subst u (d a) : PowerSeries P) := by
    rw [evalViaTaylorShift, ← hY]; simp
  have hη : (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) =
      taylorShiftSubConst T₀ (subst u (d a) : PowerSeries P) := by
    rw [taylorShiftSubConst, ← hY, ← hY0, _root_.sub_pow_char]
    simp only [map_sub, map_mul, map_pow]
    ring
  have hηd : CoeffWeightedTendstoZero (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) r :=
    coeffWeightedTendstoZero_of_coeff_eq_of_pos hYd' (fun n hn => by simp [PowerSeries.coeff_C, hn.ne'])
  have hη0 : PowerSeries.constantCoeff (Y - PowerSeries.C (PowerSeries.constantCoeff Y)) = 0 := by simp
  obtain ⟨sη, hsη0, hsη1, hsη⟩ := exists_lt_one_weightedCoeff_le_of_artinSchreier hc hr0.le hr1 hηd (coeffNormLeOne_taylorShiftSubConst h0 hHI).1 (coeffNormLeOne_taylorShiftSubConst h0 hHI).2.1 hη
  set η := Y - PowerSeries.C (PowerSeries.constantCoeff Y) with hηdef
  set x : Fin j → P := fun m => evalViaTaylorShift T₀ (u m) with hxdef
  have hrdx : ∀ m, CoeffNormLeOne (mvTaylorShiftSubConst x (d m)) ∧ constantCoeff (mvTaylorShiftSubConst x (d m)) = 0 :=
    fun m => ⟨(coeffNormLeOne_mvTaylorShiftSubConst hx (hd m).1).1, (coeffNormLeOne_mvTaylorShiftSubConst hx (hd m).1).2.1⟩
  set ξ : Fin j → PowerSeries P := fun m => if m = a then η else
    (subst (fun l => taylorShiftSubConst T₀ (u l)) (mvTaylorShiftSubConst x (d m)) : PowerSeries P) with hξdef
  have hξa : ξ a = η := if_pos rfl
  have hξo : ∀ m, m ≠ a → ξ m = (subst (fun l => taylorShiftSubConst T₀ (u l)) (mvTaylorShiftSubConst x (d m)) : PowerSeries P) :=
    fun m h => if_neg h
  have hξ0 : ∀ m, PowerSeries.constantCoeff (ξ m) = 0 := fun m => by
    by_cases h : m = a
    · rw [h, hξa]; exact hη0
    · rw [hξo m h]; exact constantCoeff_subst_eq_zero (fun l => (hru l).2) (hrdx m).2
  have hξI : ∀ m, m ≠ a → CoeffNormLeOne (ξ m) := fun m h => by
    rw [hξo m h]; exact coeffNormLeOne_subst_of_constantCoeff_eq_zero (fun l => (hru l).2) (fun l => (hru l).1) (hrdx m).1
  have L0 : ∀ m, (subst ξ (mvTaylorShiftSubConst z (artinSchreierLevelMap p v a π m)) : PowerSeries P) = taylorShiftSubConst T₀ (u m) := by
    refine (subst_artinSchreierLevelMap_eq_iff_subst_artinSchreierSubst hπ1 hv hd hvd hdv hz hξ0 (fun m => (hru m).2)).2 fun n => ?_
    rw [funext hzx, subst_artinSchreierSubst hξ0]
    split_ifs with h
    · rw [h, hξa]; exact hη.trans RC.1
    · exact hξo n h
  set w0 : Fin j → PowerSeries P := fun l => PowerSeries.subst θ (ξ l) with hw0def
  have hw00 : ∀ l, PowerSeries.constantCoeff (w0 l) = 0 := fun l => constantCoeff_subst_eq_zero (fun _ => hθ0) (hξ0 l)
  have hGG : ∀ m, CoeffNormLeOne (artinSchreierLevelMap p v a π m) ∧ constantCoeff (artinSchreierLevelMap p v a π m) = 0 :=
    fun m => ⟨coeffNormLeOne_artinSchreierConj hp (fun m => (hv m).1) a hπ1 m, constantCoeff_artinSchreierConj hp (fun m => (hv m).2) a π m⟩
  have hw : ∀ m, (subst w0 (mvTaylorShiftSubConst z (artinSchreierLevelMap p v a π m)) : PowerSeries P) =
      subst (fun l => PowerSeries.map (g : P →+* P) (taylorShiftSubConst T₀' (u l)))
        (mvTaylorShiftSubConst (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p v a π l))) (τ1 m)) := fun m => by
    have e : (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p v a π l))) = fun l => g (evalViaTaylorShift T₀' (u l)) :=
      funext fun l => by rw [hzx' l]
    rw [e, ← hθu m, ← L0 m]
    exact (subst_subst hξ0 (fun _ => hθ0) _).symm
  obtain ⟨F, hF, hL'⟩ := exists_mvTaylorShiftSubConst_transport_of_symmetry hGG hg hτl hτ1 c1 hz hz' hτz hw00 (fun m => (hru' m).2) hw
  have hξ'0 : ∀ l, PowerSeries.constantCoeff
      (PowerSeries.map (g.symm : P →+* P) (subst w0 (F l) : PowerSeries P)) = 0 := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show PowerSeries.constantCoeff (subst w0 (F l) : PowerSeries P) = 0 from constantCoeff_subst_eq_zero hw00 (hF l).2, map_zero]
  have hξ'eq : (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) =
      taylorShiftSubConst T₀' (subst u (d a) : PowerSeries P) := by
    have L1 := (subst_artinSchreierLevelMap_eq_iff_subst_artinSchreierSubst hπ1 hv hd hvd hdv hz' hξ'0 (fun m => (hru' m).2)).1 hL' a
    rw [funext hzx', subst_artinSchreierSubst hξ'0, if_pos rfl] at L1
    exact L1.trans RC'.1.symm
  have hs0 : 0 < max sη r := lt_max_of_lt_right hr0
  have hs1 : max sη r < 1 := max_lt hsη1 hr1
  have hwd : ∀ m, CoeffWeightedTendstoZero (w0 m) r ∧ ∀ n, ‖PowerSeries.coeff n (w0 m)‖ * r ^ n ≤ max sη r := fun m => by
    by_cases h : m = a
    · have H1 := coeffWeightedTendstoZero_powerSeries_subst hr0.le hr1 hθ hθ0 hηd hsη0.le
      have e : w0 m = PowerSeries.subst θ η := by rw [hw0def]; simp only []; rw [h, hξa]
      rw [e]
      exact ⟨H1.1, fun n => (H1.2 hsη n).trans (le_max_left _ _)⟩
    · have H1 := coeffWeightedTendstoZero_powerSeries_subst hr0.le hr1 hθ hθ0 (coeffWeightedTendstoZero_of_coeffNormLeOne (hξI m h) hr0.le hr1) hr0.le
      exact ⟨H1.1, fun n => (H1.2 (norm_coeff_mul_pow_le_of_coeffNormLeOne (hξI m h) (hξ0 m) hr0.le hr1.le) n).trans (le_max_right _ _)⟩
  have hdec := (coeffWeightedTendstoZero_subst_of_constantCoeff_eq_zero hr0.le hs0 hs1 hw00 (fun m => (hwd m).1) (fun m n => (hwd m).2 n)
    (hF a).1 (hF a).2).1
  have hgs : IsIsometric (g.symm : P →+* P) := fun y => by
    rw [← hg ((g.symm : P →+* P) y)]; simp
  have hξ'd := coeffWeightedTendstoZero_map hgs hdec
  obtain ⟨y₀, hy₀⟩ := exists_pow_char_sub_mul_eq (p := p) (π ^ (p - 1)) (evalViaTaylorShift T₀' (subst u (d a) : PowerSeries P))
  refine ⟨PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) + PowerSeries.C y₀, ?_, ?_⟩
  · have e : (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) + PowerSeries.C y₀) ^ p -
        PowerSeries.C (π ^ (p - 1)) *
          (PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P) + PowerSeries.C y₀) =
        ((PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) ^ p -
          PowerSeries.C (π ^ (p - 1)) * PowerSeries.map (g.symm : P →+* P) (subst w0 (F a) : PowerSeries P)) +
        PowerSeries.C (y₀ ^ p - π ^ (p - 1) * y₀) := by
      rw [_root_.add_pow_char]
      simp only [map_sub, map_mul, map_pow]
      ring
    rw [e, hξ'eq, hy₀, taylorShiftSubConst, sub_add_cancel]
  · exact coeffWeightedTendstoZero_of_coeff_eq_of_pos hξ'd (fun n hn => by simp [PowerSeries.coeff_C, hn.ne'])

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
