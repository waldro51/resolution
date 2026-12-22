module

public import Desingularization.LogResolution.ContractionFlows.RootFactorization
public import Desingularization.LogResolution.ContractionFlows.PolynomialTruncation
public import Desingularization.LogResolution.ContractionFlows.PolynomialClosure

@[expose] public section

section PolynomialClosureSeries

open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

namespace CoefficientSeriesLimit
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

lemma norm_coeff_mul_pow_le_norm_eval₂ [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (W : P[X])
    (n : ℕ) : ‖W.coeff n‖ * ‖π‖ ^ n ≤ ‖W.eval₂ ι (ι π * T)‖ := by
  have e : W.eval₂ ι (ι π * T) = (W.comp (C π * X)).eval₂ ι T := by
    rw [eval₂_comp]; simp
  rw [e, hT.norm_eval₂_eq_gaussNorm hι]
  have hc : (W.comp (C π * X)).coeff n = W.coeff n * π ^ n := by
    rw [comp_C_mul_X_coeff]
  calc ‖W.coeff n‖ * ‖π‖ ^ n = ‖(W.comp (C π * X)).coeff n‖ := by rw [hc, norm_mul, norm_pow]
    _ ≤ _ := norm_coeff_le_gaussNorm _ n

lemma hasSum_coeff_mul_pow_eval (W : P[X]) (t : P) : HasSum (fun n => W.coeff n * t ^ n) (W.eval t) := by
  rw [eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn), zero_mul]

lemma exists_seq_eval₂_approx_of_mem_polynomialClosure {t z : Q} (hz : z ∈ polynomialClosure ι t) :
    ∃ W : ℕ → P[X], ∀ k, ‖z - (W k).eval₂ ι t‖ < 1 / ((k : ℝ) + 1) := by
  choose W hW using fun k : ℕ => exists_norm_sub_eval₂_lt_of_mem_polynomialClosure ι hz (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨W, hW⟩

variable [IsAlgClosed P]

lemma norm_coeff_sub_mul_pow_le_max (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (z : Q) (V W : P[X])
    (n : ℕ) : ‖V.coeff n - W.coeff n‖ * ‖π‖ ^ n ≤
      max ‖z - V.eval₂ ι (ι π * T)‖ ‖z - W.eval₂ ι (ι π * T)‖ := by
  have h := norm_coeff_mul_pow_le_norm_eval₂ hι hT π (W - V) n
  rw [coeff_sub, eval₂_sub] at h
  have e : W.eval₂ ι (ι π * T) - V.eval₂ ι (ι π * T) =
      (z - V.eval₂ ι (ι π * T)) - (z - W.eval₂ ι (ι π * T)) := by ring
  rw [e, ← norm_neg (W.coeff n - V.coeff n), neg_sub] at h
  refine h.trans ?_
  rw [sub_eq_add_neg (z - V.eval₂ ι (ι π * T))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])

lemma cauchySeq_coeff [CompleteSpace P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P)
    (hπ : 1 ≤ ‖π‖) {z : Q} {W : ℕ → P[X]}
    (hW : ∀ k, ‖z - (W k).eval₂ ι (ι π * T)‖ < 1 / ((k : ℝ) + 1)) (n : ℕ) :
    CauchySeq (fun k => (W k).coeff n) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have h1 := norm_coeff_sub_mul_pow_le_max hι hT π z (W k) (W N) n
  have hp : 1 ≤ ‖π‖ ^ n := one_le_pow₀ hπ
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hkN : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc ‖(W k).coeff n - (W N).coeff n‖ ≤ ‖(W k).coeff n - (W N).coeff n‖ * ‖π‖ ^ n :=
        le_mul_of_one_le_right (norm_nonneg _) hp
    _ ≤ _ := h1
    _ < 1 / ((N : ℝ) + 1) := max_lt ((hW k).trans_le hkN) (hW N)
    _ < ε := hN

lemma norm_lim_sub_coeff_mul_pow_le (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) {z : Q} {W : ℕ → P[X]}
    (hW : ∀ k, ‖z - (W k).eval₂ ι (ι π * T)‖ < 1 / ((k : ℝ) + 1)) {c : P} {n : ℕ}
    (hc : Tendsto (fun k => (W k).coeff n) atTop (𝓝 c)) (V : P[X]) :
    ‖c - V.coeff n‖ * ‖π‖ ^ n ≤ ‖z - V.eval₂ ι (ι π * T)‖ := by
  have hl : Tendsto (fun k => ‖(W k).coeff n - V.coeff n‖ * ‖π‖ ^ n) atTop
      (𝓝 (‖c - V.coeff n‖ * ‖π‖ ^ n)) := ((hc.sub_const _).norm).mul_const _
  have hr : Tendsto (fun k : ℕ => ‖z - V.eval₂ ι (ι π * T)‖ + 1 / ((k : ℝ) + 1)) atTop
      (𝓝 (‖z - V.eval₂ ι (ι π * T)‖ + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hr
  refine le_of_tendsto_of_tendsto' hl hr fun k => ?_
  refine (norm_coeff_sub_mul_pow_le_max hι hT π z (W k) V n).trans (max_le ?_ ?_)
  · exact (hW k).le.trans (le_add_of_nonneg_left (norm_nonneg _))
  · exact le_add_of_nonneg_right (by positivity)

end CoefficientSeriesLimit

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

theorem exists_series_of_mem_polynomialClosure [IsAlgClosed P] [CompleteSpace P] [CompleteSpace Q] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q}
    (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) {z : Q} (hz : z ∈ polynomialClosure ι (ι π * T)) :
    ∃ c : ℕ → P, (∀ n, ‖c n‖ * ‖π‖ ^ n ≤ ‖z‖) ∧ ∀ t : P, ‖t‖ < ‖π‖ →
      Summable (fun n => c n * t ^ n) ∧
      ∀ W : P[X], ‖∑' n, c n * t ^ n - W.eval t‖ ≤ ‖z - W.eval₂ ι (ι π * T)‖ := by
  obtain ⟨W, hW⟩ := CoefficientSeriesLimit.exists_seq_eval₂_approx_of_mem_polynomialClosure hz
  have hlim : ∀ n, Tendsto (fun k => (W k).coeff n) atTop
      (𝓝 (limUnder atTop fun k => (W k).coeff n)) :=
    fun n => (CoefficientSeriesLimit.cauchySeq_coeff hι hT π hπ hW n).tendsto_limUnder
  have key : ∀ (V : P[X]) n, ‖(limUnder atTop fun k => (W k).coeff n) - V.coeff n‖ * ‖π‖ ^ n ≤
      ‖z - V.eval₂ ι (ι π * T)‖ := fun V n => CoefficientSeriesLimit.norm_lim_sub_coeff_mul_pow_le hι hT π hW (hlim n) V
  have hb : ∀ n, ‖(limUnder atTop fun k => (W k).coeff n)‖ * ‖π‖ ^ n ≤ ‖z‖ := fun n => by
    simpa using key 0 n
  refine ⟨fun n => limUnder atTop fun k => (W k).coeff n, hb, fun t ht => ?_⟩
  have hπ0 : 0 < ‖π‖ := zero_lt_one.trans_le hπ
  have hsum : Summable (fun n => (limUnder atTop fun k => (W k).coeff n) * t ^ n) := by
    refine Summable.of_norm_bounded (g := fun n => ‖z‖ * (‖t‖ / ‖π‖) ^ n)
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hπ0).2 ht)).mul_left _)
      fun n => ?_
    rw [norm_mul, norm_pow, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc _ = (‖(limUnder atTop fun k => (W k).coeff n)‖ * ‖π‖ ^ n) * ‖t‖ ^ n := by ring
      _ ≤ ‖z‖ * ‖t‖ ^ n := mul_le_mul_of_nonneg_right (hb n) (by positivity)
  refine ⟨hsum, fun V => ?_⟩
  have hs := hsum.hasSum.sub (CoefficientSeriesLimit.hasSum_coeff_mul_pow_eval V t)
  rw [← hs.tsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun n => ?_
  rw [← sub_mul, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht.le n)
    (norm_nonneg _)).trans (key V n)

end

theorem eq_zero_of_forall_hasSum_zero {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (d : ℕ → P)
    {C : ℝ} (hd : ∀ n, ‖d n‖ ≤ C) (h : ∀ t : P, ‖t‖ < 1 → HasSum (fun n => d n * t ^ n) 0) :
    d = 0 := by
  classical
  by_contra hne
  have hex : ∃ n, d n ≠ 0 := by
    by_contra h'; push Not at h'; exact hne (funext h')
  have hn0 : d (Nat.find hex) ≠ 0 := Nat.find_spec hex
  have hlt : ∀ m < Nat.find hex, d m = 0 := fun m hm => by
    simpa using Nat.find_min hex hm
  have hC : 0 ≤ C := (norm_nonneg _).trans (hd 0)
  have ha : 0 < ‖d (Nat.find hex)‖ := norm_pos_iff.2 hn0
  have hr0 : 0 < min (1 / 2 : ℝ) (‖d (Nat.find hex)‖ / (2 * (C + 1))) :=
    lt_min (by norm_num) (by positivity)
  have hr1 : min (1 / 2 : ℝ) (‖d (Nat.find hex)‖ / (2 * (C + 1))) < 1 :=
    (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨t, ht⟩ := hP _ hr0.le
  have hs := (hasSum_nat_add_iff' (Nat.find hex + 1)).2 (h t (by rw [ht]; exact hr1))
  have hsum0 : ∑ i ∈ Finset.range (Nat.find hex + 1), d i * t ^ i =
      d (Nat.find hex) * t ^ Nat.find hex := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
      rw [hlt i (Finset.mem_range.1 hi), zero_mul]), zero_add]
  rw [hsum0, zero_sub] at hs
  set r := min (1 / 2 : ℝ) (‖d (Nat.find hex)‖ / (2 * (C + 1))) with hr
  set n0 := Nat.find hex
  set a := ‖d n0‖
  have hb : ‖d n0 * t ^ n0‖ ≤ C * r ^ (n0 + 1) := by
    rw [← norm_neg, ← hs.tsum_eq]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun n => ?_
    rw [norm_mul, norm_pow, ht]
    exact mul_le_mul (hd _) (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (by positivity) hC
  have hb' : a * r ^ n0 ≤ (C * r) * r ^ n0 := by
    rw [norm_mul, norm_pow, ht] at hb
    calc a * r ^ n0 ≤ C * r ^ (n0 + 1) := hb
      _ = (C * r) * r ^ n0 := by ring
  have h2 : a ≤ C * r := le_of_mul_le_mul_right hb' (by positivity)
  have h3 : C * r ≤ C * (a / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
  have h4 : C * (a / (2 * (C + 1))) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end PolynomialClosureSeries

section GaussPointEstimates

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.PolynomialClosureSolution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma hasSum_coeff_single_none_mul_pow (g : MvPowerSeries (Option (Fin j)) P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {b : P} (hb : ‖b‖ < 1) :
    HasSum (fun e : ℕ => MvPowerSeries.coeff (Finsupp.single none e) g * b ^ e)
      (Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) g) := by
  classical
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  set w : Option (Fin j) → P := fun o => Option.elim o b fun _ => 0 with hw
  have hw1 : ∀ o, ‖w o‖ < 1 := fun o => by cases o <;> simp [hw, hb]
  have hs := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hw1 hg).hasSum
  have hinj : Function.Injective (fun e : ℕ => (Finsupp.single none e : Option (Fin j) →₀ ℕ)) :=
    Finsupp.single_injective none
  have hz : ∀ I ∉ Set.range (fun e : ℕ => (Finsupp.single none e : Option (Fin j) →₀ ℕ)),
      MvPowerSeries.coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I = 0 := by
    intro I hI
    have : ∃ l, I (some l) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hI
      refine ⟨I none, Finsupp.ext fun o => ?_⟩
      cases o with
      | none => simp
      | some l => simp [hc l]
    obtain ⟨l, hl⟩ := this
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      apply Finset.prod_eq_zero (i := some l) (Finsupp.mem_support_iff.2 hl)
      simp [hw, zero_pow hl]
    rw [this, mul_zero]
  have := (hinj.hasSum_iff hz).2 hs
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  convert this using 1
  funext e
  simp only [Function.comp_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, hw, Option.elim]

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma norm_eq_one_of_isGaussPoint {T : Q} (hT : IsGaussPoint ι T) : ‖T‖ = 1 := by
  simpa using hT 0 (by simp)

lemma norm_eval₂_mul_le_pow_natDegree_mul (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) (V : P[X]) :
    ‖V.eval₂ ι (ι π * T)‖ ≤ ‖π‖ ^ V.natDegree * ‖V.eval₂ ι T‖ := by
  rw [hT.norm_eval₂_eq_gaussNorm hι]
  refine norm_eval₂_le_pow_mul_gaussNorm hι V hπ ?_
  rw [norm_mul, hι, norm_eq_one_of_isGaussPoint hT, mul_one]

lemma norm_eval₂_le_norm_eval₂_mul_of_isGaussPoint (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) (H : P[X])
    (hH : ∀ z ∈ H.roots, ‖π‖ < ‖z‖) : ‖H.eval₂ ι T‖ ≤ ‖H.eval₂ ι (ι π * T)‖ := by
  rw [hT.norm_eval₂_eq_gaussNorm hι]
  have := gaussNorm_mul_pow_natDegree_le_norm_eval₂ hι one_pos H (t := ι π * T) fun z hz => by
    have hz' := hH z hz
    have e : ‖ι π * T - ι z‖ = ‖z‖ := by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_neg, hι,
        norm_mul, hι, norm_eq_one_of_isGaussPoint hT, mul_one, max_eq_right hz'.le]
      rw [norm_neg, hι, norm_mul, hι, norm_eq_one_of_isGaussPoint hT, mul_one]; exact hz'.ne
    rw [e, one_mul, max_eq_right (hπ.trans hz'.le)]
  simpa using this

lemma gaussNorm_le_norm_eval₂_mul_of_isGaussPoint (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (π : P) (hπ : 1 ≤ ‖π‖) (V : P[X]) :
    gaussNorm V ≤ ‖V.eval₂ ι (ι π * T)‖ := by
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gaussNorm V
  rw [← hn]
  exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hπ)).trans (CoefficientSeriesLimit.norm_coeff_mul_pow_le_norm_eval₂ hι hT π V n)

variable [CompleteSpace Q]

lemma inv_eval₂_mem_polynomialClosure_of_norm_lt_roots (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} (H : P[X])
    (hr : ∀ z ∈ H.roots, ‖t‖ < ‖z‖) : (H.eval₂ ι t)⁻¹ ∈ polynomialClosure ι t := by
  have e := congrArg (fun W : P[X] => W.eval₂ ι t) (eq_C_leadingCoeff_mul_prod_roots H)
  simp only [eval₂_mul, eval₂_C, eval₂_prod_X_sub_C] at e
  rw [e, mul_inv]
  refine Subring.mul_mem _ ?_ ?_
  · rw [← map_inv₀]; exact map_mem_polynomialClosure ι t _
  · have := inv_prod_mem_polynomialClosure ι hι (t := t) (fun z => -z) (fun _ => 1) H.roots fun z hz => by
      have h1 := hr z hz
      refine ⟨neg_ne_zero.2 fun h0 => ?_, by rw [norm_one, one_mul, norm_neg]; exact h1⟩
      rw [h0, norm_zero] at h1
      exact (norm_nonneg _).not_gt h1
    convert this using 3
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [map_neg, map_one, one_mul]; ring

end

lemma norm_add_add_le_of_le_of_le_of_le {E : Type u} [NormedField E] [IsUltrametricDist E] {a b c : E} {C : ℝ} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) (hc : ‖c‖ ≤ C) : ‖a + b + c‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)

lemma norm_sub_le_of_le_of_le {E : Type u} [NormedField E] [IsUltrametricDist E] {a b : E} {C : ℝ} (ha : ‖a‖ ≤ C)
    (hb : ‖b‖ ≤ C) : ‖a - b‖ ≤ C := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rw [norm_neg]; exact hb))

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem evalTsum_tsum_eq_eval_of_polynomialClosure_solution (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (π πR : P) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1)
    (z : Fin j → Q) (hzS : ∀ l, z l ∈ polynomialClosure ι (ι πR * T)) (hz : ∀ l, ‖z l‖ ≤ ‖π‖)
    (Y : Fin j → P[X])
    (hzY : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (MvPowerSeries.map ι (β m)) = (Y m).eval₂ ι (ι πR * T))
    (c : Fin j → ℕ → P) (t : P) (ht : ‖t‖ ≤ 1) (hR : 1 ≤ ‖πR‖)
    (hc : ∀ l (W : P[X]), ‖∑' n, c l n * t ^ n - W.eval t‖ ≤ ‖z l - W.eval₂ ι (ι πR * T)‖)
    (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => ∑' n, c l n * t ^ n) (β m) = (Y m).eval t := by
  set ρ := ‖π‖ with hρ
  set T'' := ι πR * T with hT''
  set Zt : Fin j → P := fun l => ∑' n, c l n * t ^ n with hZt
  have hρ0 : 0 < ρ := norm_pos_iff.2 hπ0
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := B * ρ) hρ0.le hπ1 fun N => ?_
  set δ := ρ ^ (N + 2) with hδ
  have hδ0 : 0 < δ := pow_pos hρ0 _
  have hδρ : δ / ρ = ρ ^ (N + 1) := by
    rw [hδ, pow_succ, mul_div_assoc, div_self hρ0.ne', mul_one]
  have hδle : δ ≤ ρ := by
    rw [hδ]; exact pow_le_of_le_one hρ0.le hπ1.le (by omega)
  choose V hV using fun l => exists_norm_sub_eval₂_lt_of_mem_polynomialClosure ι (hzS l) hδ0
  have hVT : ∀ l, ‖(V l).eval₂ ι T''‖ ≤ ρ := fun l => by
    have : (V l).eval₂ ι T'' = z l - (z l - (V l).eval₂ ι T'') := by ring
    rw [this]; exact norm_sub_le_of_le_of_le (hz l) ((hV l).le.trans hδle)
  have hZV : ∀ l, ‖Zt l - (V l).eval t‖ ≤ δ := fun l => (hc l (V l)).trans (hV l).le
  have hZ : ∀ l, ‖Zt l‖ ≤ ρ := fun l => by
    have := hc l 0
    simp only [eval_zero, sub_zero, eval₂_zero] at this
    exact this.trans (hz l)
  have hVt : ∀ l, ‖(V l).eval t‖ ≤ ρ := fun l => by
    have : (V l).eval t = Zt l - (Zt l - (V l).eval t) := by ring
    rw [this]; exact norm_sub_le_of_le_of_le (hZ l) ((hZV l).trans hδle)
  obtain ⟨W, hW⟩ := exists_polynomial_truncation_norm_sub_le β hB0 hB V 1 N
  have e1 := hW Q ι hι T'' (by simp) ρ hρ0.le hπ1 (fun l => by simpa using hVT l) m
  simp only [eval₂_one, div_one, one_pow] at e1
  have e2 := hW P (RingHom.id P) (fun _ => rfl) t (by simp) ρ hρ0.le hπ1
    (fun l => by simpa using hVt l) m
  simp only [eval₂_one, div_one, one_pow, MvPowerSeries.map_id, RingHom.id_apply, eval₂_id] at e2
  have hBc : ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ B := fun I => by
    rw [norm_coeff_map hι]; exact hB m I
  have e3 := norm_evalTsum_sub_le_of_mem_polydisc hB0 hBc (π := ι π) ((map_ne_zero ι).2 hπ0) (by rw [hι]; exact hπ1)
    (x := fun l => (V l).eval₂ ι T'') (x' := z) (fun l => by rw [hι]; exact hVT l)
    (fun l => by rw [hι]; exact hz l) hδ0.le (fun l => by rw [norm_sub_rev]; exact (hV l).le)
  rw [hι, hδρ, hzY m] at e3
  have e4 := norm_evalTsum_sub_le_of_mem_polydisc hB0 (hB m) hπ0 hπ1 (x := Zt) (x' := fun l => (V l).eval t) hZ hVt hδ0.le hZV
  rw [hδρ] at e4
  have e5 : ‖(W m - Y m).eval t‖ ≤ B * ρ ^ (N + 1) := by
    have h1 := norm_eval₂_le_pow_mul_gaussNorm (ι := RingHom.id P) (fun _ => rfl) (W m - Y m) le_rfl ht
    rw [one_pow, one_mul, eval₂_id] at h1
    refine h1.trans ((gaussNorm_le_norm_eval₂_mul_of_isGaussPoint hι hT πR hR _).trans ?_)
    rw [eval₂_sub]
    have : (W m).eval₂ ι T'' - (Y m).eval₂ ι T'' =
        -(Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval₂ ι T'') (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T'') +
        (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval₂ ι T'') (MvPowerSeries.map ι (β m)) - (Y m).eval₂ ι T'') := by
      ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_neg]; exact e1) e3)
  have : Desingularization.NonarchimedeanAnalysis.evalTsum Zt (β m) - (Y m).eval t = (Desingularization.NonarchimedeanAnalysis.evalTsum Zt (β m) - Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval t) (β m)) +
      (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (V l).eval t) (β m) - (W m).eval t) + (W m - Y m).eval t := by
    rw [eval_sub]; ring
  rw [this, show B * ρ * ρ ^ N = B * ρ ^ (N + 1) by ring]
  exact norm_add_add_le_of_le_of_le_of_le e4 e2 e5

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.PolynomialClosureSolution

end GaussPointEstimates

section EquationRhsPolynomial

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.PolynomialClosureSolution

noncomputable def equationRhsPolynomial {P : Type u} [NormedField P] {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P)
    (i : Fin j) (lam : P) (q : ℕ) (m : Fin j) : P[X] :=
  C (MvPowerSeries.constantCoeff (β m)) + if m = i then C lam * X ^ q else 0

lemma equationRhsPolynomial_eval₂ {P Q : Type u} [NormedField P] [NormedField Q] (ι : P →+* Q) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P) (q : ℕ) (m : Fin j) (t : Q) :
    (equationRhsPolynomial β i lam q m).eval₂ ι t =
      ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * t ^ q else 0 := by
  unfold equationRhsPolynomial
  split_ifs <;> simp

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma norm_eval₂_mul_div_pow_le_mul_norm_div_pow (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (πR : P) (hR : 1 ≤ ‖πR‖) (H : P[X])
    (hH : H ≠ 0) (hr : ∀ z ∈ H.roots, ‖πR‖ < ‖z‖) (V : P[X]) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hV : ‖πR‖ ^ V.natDegree ≤ C) :
    ‖V.eval₂ ι (ι πR * T) / H.eval₂ ι (ι πR * T) ^ k‖ ≤ C * ‖V.eval₂ ι T / H.eval₂ ι T ^ k‖ := by
  have hH0 : 0 < ‖H.eval₂ ι T‖ := norm_pos_iff.2 (hT.eval₂_ne_zero hι hH)
  have hHR := norm_eval₂_le_norm_eval₂_mul_of_isGaussPoint hι hT πR hR H hr
  rw [norm_div, norm_div, norm_pow, norm_pow, mul_div_assoc']
  refine div_le_div₀ (mul_nonneg hC (norm_nonneg _)) ?_ (pow_pos hH0 _)
    (pow_le_pow_left₀ hH0.le hHR _)
  exact (norm_eval₂_mul_le_pow_natDegree_mul hι hT πR hR V).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))

variable [CompleteSpace Q]

theorem exists_solution_mem_polynomialClosure (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (i : Fin j)
    (lam : P) (hlam : ‖lam‖ ≤ B) (q : ℕ) (π₂ : P) (hπ0 : π₂ ≠ 0) (hπ1 : ‖π₂‖ < 1) (πR : P)
    (hT1 : ‖T‖ ≤ 1) (hRq : ‖πR‖ ^ q ≤ 2) (x : Fin j → Q) (hxS : ∀ m, x m ∈ polynomialClosure ι (ι πR * T))
    (hx : ∀ m, ‖x m‖ ≤ ‖π₂‖) {η : ℝ} (hη0 : 0 ≤ η)
    (hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) - (equationRhsPolynomial β i lam q m).eval₂ ι (ι πR * T)‖ ≤ η)
    (h1 : (2 * B) ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * η ≤ 1)
    (h2 : 2 * B * ((2 * B) ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)) ^ 2 * η
      ≤ 1 / 2) :
    ∃ z : Fin j → Q, (∀ m, z m ∈ polynomialClosure ι (ι πR * T)) ∧ (∀ m, ‖z m‖ ≤ ‖π₂‖) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (MvPowerSeries.map ι (β m)) = (equationRhsPolynomial β i lam q m).eval₂ ι (ι πR * T) := by
  set S := polynomialClosure ι (ι πR * T)
  have hcc : MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map ι (β m)) =
      ι (MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) := by
    rw [jacobian_map, MvPowerSeries.constantCoeff_map]
  have hy : ∀ m, ‖(equationRhsPolynomial β i lam q m).eval₂ ι (ι πR * T)‖ ≤ 2 * B := by
    intro m
    rw [equationRhsPolynomial_eval₂]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hι, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      linarith [hB m 0]
    · split_ifs
      · rw [norm_mul, hι, norm_pow, norm_mul, hι]
        calc ‖lam‖ * (‖πR‖ * ‖T‖) ^ q ≤ B * 2 := by
              refine mul_le_mul hlam ?_ (by positivity) (by linarith)
              calc (‖πR‖ * ‖T‖) ^ q ≤ ‖πR‖ ^ q := pow_le_pow_left₀ (by positivity)
                    (mul_le_of_le_one_right (norm_nonneg _) hT1) _
                _ ≤ 2 := hRq
          _ = 2 * B := by ring
      · rw [norm_zero]
        linarith
  have hB2 : ∀ m I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ 2 * B := fun m I => by
    rw [norm_coeff_map hι]
    linarith [hB m I]
  obtain ⟨z, hzS, hz, hzv, -⟩ := exists_evalTsum_eq_of_jacobian_hasConstantNorm (fun m => MvPowerSeries.map ι (β m)) (by linarith) hB2
    (hasConstantNorm_jacobian_map hι hJ) S (isClosed_polynomialClosure ι _)
    (fun m I => by rw [MvPowerSeries.coeff_map]; exact map_mem_polynomialClosure ι _ _)
    (by rw [hcc, ← map_inv₀]; exact map_mem_polynomialClosure ι _ _) (map_mem_polynomialClosure ι _ π₂)
    (by rw [← map_inv₀]; exact map_mem_polynomialClosure ι _ _) ((map_ne_zero ι).2 hπ0) (by rw [hι]; exact hπ1)
    hxS (fun m => eval₂_mem_polynomialClosure ι _ _) (fun m => by rw [hι]; exact hx m) hy hη0 hval
    (by rw [hcc, hι, hι]; exact h1) (by rw [hcc, hι, hι]; exact h2)
  exact ⟨z, hzS, fun m => by rw [← hι]; exact hz m, hzv⟩

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.PolynomialClosureSolution

end EquationRhsPolynomial

section GaussPointRationalApproximation

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

theorem isOverconvergent_of_rational_approx_at_gaussPoint {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {j : ℕ}
    (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hinjP : ∀ x x' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (β m)) → x = x')
    (hflowP : ∀ b : P, ‖b‖ < 1 →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l)‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l)) (β m) =
        MvPowerSeries.constantCoeff (β m) + if m = i then lam * b else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1)
    {ρ₀ : ℝ} (hρ₀0 : 0 ≤ ρ₀) (hρ₀ : ρ₀ < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : Q), IsGaussPoint ι T → ∀ (q : ℕ), 1 ≤ q → ∀ (a : Fin j → Q),
      (∀ m, ‖a m‖ ≤ ρ₀) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
        ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * T ^ q else 0) →
      ∀ (G : Fin j → P[X]) (H : P[X]), H ≠ 0 → (∀ z ∈ H.roots, 1 < ‖z‖) →
      (∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε₀) → Desingularization.LogResolution.ArtinSchreierFlows.IsOverconvergent φ := by
  classical
  obtain ⟨π₂, hπ₂⟩ := hP ((1 + ρ₀) / 2) (by linarith)
  set ρ₂ := ‖π₂‖ with hρ₂
  have hρ₂0 : 0 < ρ₂ := by rw [hπ₂]; linarith
  have hρ₀₂ : ρ₀ < ρ₂ := by rw [hπ₂]; linarith
  have hρ₂1 : ρ₂ < 1 := by rw [hπ₂]; linarith
  have hπ0 : π₂ ≠ 0 := norm_pos_iff.1 hρ₂0
  set J := ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ with hJdef
  have hJ0 : 0 < J := norm_pos_iff.2 hJ.1
  set L := (2 * B) ^ j / (ρ₂ ^ j * J) with hL
  have hL0 : 0 ≤ L := by positivity
  set d := 1 + L + 2 * B * L ^ 2 with hd
  have hd0 : 0 < d := by positivity
  set η₀ := 1 / (2 * d) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  set ε₀ := min ((ρ₂ - ρ₀) / 2) (η₀ * ρ₂ / (4 * B)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) (by positivity)
  refine ⟨ε₀, hε₀0, fun T hT q hq a ha hsol G H hH hroots happ => ?_⟩
  set η := 4 * B * ε₀ / ρ₂ with hη
  have hη0 : 0 ≤ η := by positivity
  have hηη₀ : η ≤ η₀ := by
    rw [hη, div_le_iff₀ hρ₂0]
    have := min_le_right ((ρ₂ - ρ₀) / 2) (η₀ * ρ₂ / (4 * B))
    rw [← hε₀, le_div_iff₀ (by linarith)] at this
    linarith
  have h1 : L * η ≤ 1 := by
    calc L * η ≤ L * η₀ := mul_le_mul_of_nonneg_left hηη₀ hL0
      _ ≤ 1 := by
        rw [hη₀, mul_one_div, div_le_one (by positivity)]
        nlinarith
  have h2 : 2 * B * L ^ 2 * η ≤ 1 / 2 := by
    calc 2 * B * L ^ 2 * η ≤ 2 * B * L ^ 2 * η₀ := mul_le_mul_of_nonneg_left hηη₀ (by positivity)
      _ ≤ 1 / 2 := by
        rw [hη₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  set ρ₁ := max ρ₀ ε₀ with hρ₁
  have hε₀ρ : ε₀ ≤ (ρ₂ - ρ₀) / 2 := min_le_left _ _
  have hρ₁2 : ρ₁ < ρ₂ := max_lt hρ₀₂ (by linarith)
  have hρ₁0 : 0 < ρ₁ := lt_max_of_lt_right hε₀0
  have HT0 : H.eval₂ ι T ≠ 0 := hT.eval₂_ne_zero hι hH
  set A : Fin j → Q := fun m => (G m).eval₂ ι T / H.eval₂ ι T with hAdef
  have hA : ∀ m, ‖A m‖ ≤ ρ₁ := fun m => by
    have : A m = a m - (a m - A m) := by ring
    rw [this]
    exact PolynomialClosureSolution.norm_sub_le_of_le_of_le ((ha m).trans (le_max_left _ _)) ((happ m).trans (le_max_right _ _))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε₀0 hρ₂1
  have hN1 : ρ₂ ^ (N + 1) ≤ ε₀ := (pow_le_pow_of_le_one hρ₂0.le hρ₂1.le (by omega)).trans hN.le
  obtain ⟨W, hW⟩ := exists_polynomial_truncation_norm_sub_le β (by linarith) hB G H N
  have tT := hW Q ι hι T HT0 ρ₂ hρ₂0.le hρ₂1 fun l => (hA l).trans hρ₁2.le
  have hBc : ∀ m I, ‖MvPowerSeries.coeff I (MvPowerSeries.map ι (β m))‖ ≤ B := fun m I => by
    rw [norm_coeff_map hι]; exact hB m I
  have hπι0 : ι π₂ ≠ 0 := (map_ne_zero ι).2 hπ0
  have hπι1 : ‖ι π₂‖ < 1 := by rw [hι]; exact hρ₂1
  have lipT : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum A (MvPowerSeries.map ι (β m)) - Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m))‖
      ≤ B * (ε₀ / ρ₂) := fun m => by
    have := norm_evalTsum_sub_le_of_mem_polydisc (by linarith) (hBc m) hπι0 hπι1 (x := A) (x' := a)
      (fun l => by rw [hι]; exact (hA l).trans hρ₁2.le)
      (fun l => by rw [hι]; exact (ha l).trans hρ₀₂.le) hε₀0.le
      (fun l => by rw [norm_sub_rev]; exact happ l)
    rwa [hι] at this
  have hfa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T := fun m => by
    rw [hsol m, PolynomialClosureSolution.equationRhsPolynomial_eval₂]
  set E : Fin j → P[X] := fun m => W m - PolynomialClosureSolution.equationRhsPolynomial β i lam q m * H ^ N with hE
  have hEt : ∀ t : Q, H.eval₂ ι t ≠ 0 → ∀ m, (E m).eval₂ ι t / H.eval₂ ι t ^ N =
      (W m).eval₂ ι t / H.eval₂ ι t ^ N - (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι t := by
    intro t ht m
    rw [hE, eval₂_sub, eval₂_mul, eval₂_pow, sub_div, mul_div_assoc, div_self (pow_ne_zero _ ht),
      mul_one]
  have hρ₂le : ε₀ ≤ ε₀ / ρ₂ := le_div_self hε₀0.le hρ₂0 hρ₂1.le
  have hET : ∀ m, ‖(E m).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤ B * ε₀ / ρ₂ := fun m => by
    rw [hEt T HT0 m, ← hfa m]
    have e : (W m).eval₂ ι T / H.eval₂ ι T ^ N - Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
        -(Desingularization.NonarchimedeanAnalysis.evalTsum A (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T / H.eval₂ ι T ^ N) +
        (Desingularization.NonarchimedeanAnalysis.evalTsum A (MvPowerSeries.map ι (β m)) - Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m))) := by ring
    rw [e, mul_div_assoc]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (lipT m))
    rw [norm_neg]
    exact (tT m).trans (mul_le_mul_of_nonneg_left (hN1.trans hρ₂le) (by linarith))
  set D := q + ∑ m, ((G m).natDegree + (E m).natDegree) with hD
  have hGD : ∀ m, (G m).natDegree ≤ D := fun m => by
    have := Finset.single_le_sum (f := fun m => (G m).natDegree + (E m).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    beta_reduce at this; omega
  have hED : ∀ m, (E m).natDegree ≤ D := fun m => by
    have := Finset.single_le_sum (f := fun m => (G m).natDegree + (E m).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    beta_reduce at this; omega
  have hqD : q ≤ D := by omega
  set cst := min 2 (ρ₂ / ρ₁) with hcst
  have hcst1 : 1 < cst := lt_min (by norm_num) ((one_lt_div hρ₁0).2 hρ₁2)
  have ev : ∀ᶠ x in 𝓝[>] (1 : ℝ), (x ^ D < cst ∧ ∀ z ∈ H.roots.toFinset, x < ‖z‖) ∧ x ∈ Set.Ioi 1 := by
    refine Filter.Eventually.and (Filter.Eventually.and ?_ ?_) eventually_mem_nhdsWithin
    · refine nhdsWithin_le_nhds ?_
      have ht := (continuous_pow D).tendsto (1 : ℝ)
      rw [one_pow] at ht
      exact ht.eventually_lt_const hcst1
    · refine nhdsWithin_le_nhds ((Filter.eventually_all_finset _).2 fun z hz => ?_)
      exact eventually_lt_nhds (hroots z (Multiset.mem_toFinset.1 hz))
  obtain ⟨R, ⟨hRD, hRr⟩, hR1⟩ := ev.exists
  obtain ⟨πR, hπR⟩ := hP R (by linarith [Set.mem_Ioi.1 hR1])
  have hR : 1 ≤ ‖πR‖ := by rw [hπR]; exact (Set.mem_Ioi.1 hR1).le
  have hr : ∀ z ∈ H.roots, ‖πR‖ < ‖z‖ := fun z hz => by
    rw [hπR]; exact hRr z (Multiset.mem_toFinset.2 hz)
  have hRpow : ∀ k ≤ D, ‖πR‖ ^ k ≤ cst := fun k hk => by
    refine (pow_le_pow_right₀ hR hk).trans ?_
    rw [hπR]; exact hRD.le
  set T'' := ι πR * T with hT''
  have hT''n : ‖T''‖ = ‖πR‖ := by rw [hT'', norm_mul, hι, PolynomialClosureSolution.norm_eq_one_of_isGaussPoint hT, mul_one]
  have HR0 : H.eval₂ ι T'' ≠ 0 := by
    rw [← norm_pos_iff]
    exact (norm_pos_iff.2 HT0).trans_le (PolynomialClosureSolution.norm_eval₂_le_norm_eval₂_mul_of_isGaussPoint hι hT πR hR H hr)
  set A'' : Fin j → Q := fun m => (G m).eval₂ ι T'' / H.eval₂ ι T'' with hA''
  have hA''n : ∀ m, ‖A'' m‖ ≤ ρ₂ := fun m => by
    have := PolynomialClosureSolution.norm_eval₂_mul_div_pow_le_mul_norm_div_pow hι hT πR hR H hH hr (G m) 1 (by linarith) (hRpow _ (hGD m))
    simp only [pow_one] at this
    refine this.trans ((mul_le_mul (min_le_right _ _) (hA m) (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_cancel₀ _ hρ₁0.ne']
  have tR := hW Q ι hι T'' HR0 ρ₂ hρ₂0.le hρ₂1 hA''n
  have hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum A'' (MvPowerSeries.map ι (β m)) -
      (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T''‖ ≤ η := fun m => by
    have hE2 := PolynomialClosureSolution.norm_eval₂_mul_div_pow_le_mul_norm_div_pow hι hT πR hR H hH hr (E m) N (by linarith) (hRpow _ (hED m))
    rw [hEt T'' HR0 m] at hE2
    have e : Desingularization.NonarchimedeanAnalysis.evalTsum A'' (MvPowerSeries.map ι (β m)) - (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T'' =
        (Desingularization.NonarchimedeanAnalysis.evalTsum A'' (MvPowerSeries.map ι (β m)) - (W m).eval₂ ι T'' / H.eval₂ ι T'' ^ N) +
        ((W m).eval₂ ι T'' / H.eval₂ ι T'' ^ N - (PolynomialClosureSolution.equationRhsPolynomial β i lam q m).eval₂ ι T'') := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have hBe := mul_pos (by linarith : (0:ℝ) < B) hε₀0
      have : B * ρ₂ ^ (N + 1) ≤ B * (ε₀ / ρ₂) :=
        mul_le_mul_of_nonneg_left (hN1.trans hρ₂le) (by linarith)
      refine (tR m).trans (this.trans ?_)
      rw [hη, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith) hρ₂0.le
    · refine hE2.trans ?_
      calc cst * ‖(E m).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤ 2 * (B * ε₀ / ρ₂) :=
            mul_le_mul (min_le_left _ _) (hET m) (norm_nonneg _) (by norm_num)
        _ ≤ η := by
            have hBe := mul_pos (by linarith : (0:ℝ) < B) hε₀0
            rw [hη, mul_div_assoc']
            exact div_le_div_of_nonneg_right (by nlinarith) hρ₂0.le
  have hxS : ∀ m, A'' m ∈ polynomialClosure ι T'' := fun m => by
    show (G m).eval₂ ι T'' / H.eval₂ ι T'' ∈ polynomialClosure ι T''
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ (eval₂_mem_polynomialClosure ι _ _)
      (PolynomialClosureSolution.inv_eval₂_mem_polynomialClosure_of_norm_lt_roots hι H fun z hz => by rw [hT''n]; exact hr z hz)
  have hRq : ‖πR‖ ^ q ≤ 2 := (hRpow q hqD).trans (min_le_left _ _)
  obtain ⟨z, hzS, hz, hzv⟩ := PolynomialClosureSolution.exists_solution_mem_polynomialClosure hι β hB1 hB hJ i lam hlam q π₂ hπ0 hρ₂1 πR
    (PolynomialClosureSolution.norm_eq_one_of_isGaussPoint hT).le hRq A'' hxS hA''n hη0 hval h1 h2
  choose cf hcf using fun l => exists_series_of_mem_polynomialClosure hι hT πR hR (hzS l)
  set Z : P → Fin j → P := fun t l => ∑' n, cf l n * t ^ n with hZ
  set U : P → Fin j → P := fun b l =>
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun o : Option (Fin j) => Option.elim o b fun _ => 0) (φ l) with hU
  have hZU : ∀ t : P, ‖t‖ < 1 → Z t = U (t ^ q) := by
    intro t ht
    have htR : ‖t‖ < ‖πR‖ := ht.trans_le hR
    have htq : ‖t ^ q‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
    have hZn : ∀ l, ‖Z t l‖ ≤ ρ₂ := fun l => by
      have := ((hcf l).2 t htR).2 0
      simp only [eval_zero, sub_zero, eval₂_zero] at this
      exact this.trans (hz l)
    refine hinjP _ _ (fun l => (hZn l).trans_lt hρ₂1) (hflowP _ htq).1 fun m => ?_
    rw [(hflowP _ htq).2 m]
    have := PolynomialClosureSolution.evalTsum_tsum_eq_eval_of_polynomialClosure_solution hι hT β (by linarith) hB π₂ πR hπ0 hρ₂1 z hzS hz (PolynomialClosureSolution.equationRhsPolynomial β i lam q) hzv cf t
      ht.le hR (fun l W => ((hcf l).2 t htR).2 W) m
    rw [this]
    have e := PolynomialClosureSolution.equationRhsPolynomial_eval₂ (RingHom.id P) β i lam q m t
    rw [eval₂_id] at e
    rw [e]
    split_ifs <;> simp
  have hq0 : 0 < q := by omega
  have hcoef : ∀ l e, MvPowerSeries.coeff (Finsupp.single none e) (φ l) = cf l (q * e) := by
    intro l
    set dd : ℕ → P := fun n => cf l n -
      (if q ∣ n then MvPowerSeries.coeff (Finsupp.single none (n / q)) (φ l) else 0) with hdd
    have hcn : ∀ n, ‖cf l n‖ ≤ 1 := fun n =>
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR)).trans
        (((hcf l).1 n).trans ((hz l).trans hρ₂1.le))
    have hd0 : dd = 0 := by
      refine eq_zero_of_forall_hasSum_zero hP dd (C := 1) (fun n => PolynomialClosureSolution.norm_sub_le_of_le_of_le (hcn n) ?_) fun t ht => ?_
      · split_ifs
        · exact hφ l _
        · rw [norm_zero]; norm_num
      · have htR : ‖t‖ < ‖πR‖ := ht.trans_le hR
        have htq : ‖t ^ q‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
        have s1 : HasSum (fun n => cf l n * t ^ n) (Z t l) := ((hcf l).2 t htR).1.hasSum
        have s2 := PolynomialClosureSolution.hasSum_coeff_single_none_mul_pow (φ l) ⟨1, hφ l⟩ htq
        have hinj : Function.Injective (fun e : ℕ => q * e) := fun x y h =>
          Nat.eq_of_mul_eq_mul_left hq0 h
        have s3 : HasSum (fun n => (if q ∣ n then
            MvPowerSeries.coeff (Finsupp.single none (n / q)) (φ l) else 0) * t ^ n) (U (t ^ q) l) := by
          refine (hinj.hasSum_iff ?_).1 ?_
          · intro n hn
            rw [if_neg, zero_mul]
            rintro ⟨k, rfl⟩
            exact hn ⟨k, rfl⟩
          · convert s2 using 1
            funext e
            simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left e hq0,
              pow_mul]
        have := s1.sub s3
        rw [congrFun (hZU t ht) l, sub_self] at this
        have e : (fun n => dd n * t ^ n) = fun n => cf l n * t ^ n -
            (if q ∣ n then MvPowerSeries.coeff (Finsupp.single none (n / q)) (φ l) else 0) * t ^ n := by
          funext n; rw [hdd, sub_mul]
        rw [e]; exact this
    intro e
    have := congrFun hd0 (q * e)
    simp only [hdd, Pi.zero_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left e hq0,
      sub_eq_zero] at this
    exact this.symm
  refine ⟨‖πR‖ ^ q, ρ₂, one_lt_pow₀ (by rw [hπR]; exact hR1) (by omega), hρ₂1, fun l e => ?_⟩
  rw [hcoef, ← pow_mul]
  exact ((hcf l).1 (q * e)).trans (hz l)

end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end GaussPointRationalApproximation
