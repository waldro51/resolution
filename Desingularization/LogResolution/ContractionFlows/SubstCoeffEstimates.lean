module

public import Desingularization.LogResolution.ContractionFlows.CoeffWeightedTendstoZero
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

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
