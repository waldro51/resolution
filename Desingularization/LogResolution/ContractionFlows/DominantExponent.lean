module

public import Desingularization.LogResolution.ContractionFlows.CoeffWeightedTendstoZero
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

@[expose] public section

section FrobeniusPowSubChain

open PowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

theorem le_rpow_inv_of_pow_le {x A : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : N ≠ 0) (h : x ^ N ≤ A) :
    x ≤ A ^ ((N : ℝ)⁻¹) := by
  rw [← Real.pow_rpow_inv_natCast hx hN]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

noncomputable def frobeniusPowSubChain (f : ℕ → P) : ℕ → P
  | 0 => 0
  | j + 1 => frobeniusPowSubChain f j ^ p - f (j + 1)

theorem exists_norm_pow_add_frobeniusPowSubChain_le [IsAlgClosed P] (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {A : ℝ} (hA : 1 ≤ A)
    (f : ℕ → P) (hf : ∀ j, ‖f j‖ ≤ A) : ∃ c : P, ∀ j, ‖c ^ p ^ j + frobeniusPowSubChain p f j‖ ≤ A := by
  have hpos := hp.out.pos
  have ht : ∀ j, ∃ t : P, t ^ p ^ j = -frobeniusPowSubChain p f j := fun j =>
    IsAlgClosed.exists_pow_nat_eq _ (pow_pos hpos j)
  choose t ht using ht
  set ρ : ℕ → ℝ := fun j => A ^ (((p ^ j : ℕ) : ℝ)⁻¹) with hρdef
  have hρ : ∀ j, ρ j ^ (p ^ j) = A := fun j =>
    Real.rpow_inv_natCast_pow (by linarith) (pow_ne_zero _ hpos.ne')
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => Real.rpow_nonneg (by linarith) _
  have hρanti : Antitone ρ := by
    apply antitone_nat_of_succ_le
    intro j
    apply Real.rpow_le_rpow_of_exponent_le hA
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.pow_le_pow_right hpos (Nat.le_succ j)
  have hstep : ∀ j, ‖t (j + 1) - t j‖ ≤ ρ (j + 1) := by
    intro j
    apply le_rpow_inv_of_pow_le (norm_nonneg _) (pow_ne_zero _ hpos.ne')
    rw [← norm_pow, sub_pow_char_pow, ht, pow_succ, pow_mul, ht, neg_pow, neg_one_pow_char]
    simp only [frobeniusPowSubChain]
    have : -(frobeniusPowSubChain p f j ^ p - f (j + 1)) - -1 * frobeniusPowSubChain p f j ^ p = f (j + 1) := by ring
    rw [this]; exact hf _
  have hdist : ∀ i k, ‖t (i + k) - t i‖ ≤ ρ i := by
    intro i k
    induction k with
    | zero => simp [hρ0]
    | succ k ih =>
      have e : t (i + (k + 1)) - t i = (t (i + k + 1) - t (i + k)) + (t (i + k) - t i) := by
        rw [← add_assoc]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      exact (hstep _).trans (hρanti (by omega))
  obtain ⟨c, hc⟩ := hsph (Set.range fun j => (t j, ρ j)) (Set.range_nonempty _) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨t (max i j), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have := hdist i (max i j - i); rwa [Nat.add_sub_cancel' (le_max_left i j)] at this
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have := hdist j (max i j - j); rwa [Nat.add_sub_cancel' (le_max_right i j)] at this)
  refine ⟨c, fun j => ?_⟩
  have hcj : ‖c - t j‖ ≤ ρ j := by
    have := Set.mem_iInter₂.1 hc _ ⟨j, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have e : c ^ p ^ j + frobeniusPowSubChain p f j = (c - t j) ^ p ^ j := by
    rw [sub_pow_char_pow, ht]; ring
  rw [e, norm_pow, ← hρ j]
  exact pow_le_pow_left₀ (norm_nonneg _) hcj _

theorem artinSchreierSolutionCoeff_mul_prime_pow (F : ℕ → P) (c : ℕ → P) (K : ℕ → P)
    (hK : ∀ n, 0 < n → K n = if p ∣ n then F n else -c n) {m : ℕ} (hm : ¬ p ∣ m) (hm0 : 0 < m) :
    ∀ j, artinSchreierSolutionCoeff p K 0 (m * p ^ j) = c m ^ p ^ j + frobeniusPowSubChain p (fun j => F (m * p ^ j)) j := by
  intro j
  induction j with
  | zero =>
    simp only [pow_zero, mul_one, pow_one, frobeniusPowSubChain, add_zero]
    rw [artinSchreierSolutionCoeff_of_pos p K 0 hm0, if_neg hm, hK m hm0, if_neg hm]; ring
  | succ j ih =>
    have hpos : 0 < m * p ^ (j + 1) := Nat.mul_pos hm0 (pow_pos hp.out.pos _)
    have hdvd : p ∣ m * p ^ (j + 1) := Dvd.dvd.mul_left (dvd_pow_self p (Nat.succ_ne_zero j)) m
    rw [artinSchreierSolutionCoeff_of_pos p K 0 hpos, if_pos hdvd, hK _ hpos, if_pos hdvd]
    have hdiv : m * p ^ (j + 1) / p = m * p ^ j := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.out.pos]
    rw [hdiv, ih, _root_.add_pow_char, ← pow_mul, ← pow_succ]
    simp only [frobeniusPowSubChain]; ring

theorem exists_eq_C_add_pow_sub_self_add_of_norm_le [IsAlgClosed P] (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {A : ℝ} (hA : 1 ≤ A)
    (F : PowerSeries P) (hF : ∀ n, ‖coeff n F‖ ≤ A) :
    ∃ g G : PowerSeries P, F = C (constantCoeff F) + (g ^ p - g) + G ∧ (∀ n, ‖coeff n g‖ ≤ A) ∧
      (∀ n, ‖coeff n G‖ ≤ A) ∧ (∀ n, p ∣ n → coeff n G = 0) := by
  have hc : ∀ m, ∃ c : P, ∀ j, ‖c ^ p ^ j + frobeniusPowSubChain p (fun j => coeff (m * p ^ j) F) j‖ ≤ A :=
    fun m => exists_norm_pow_add_frobeniusPowSubChain_le p hsph hA _ fun j => hF _
  choose c hc using hc
  set Gc : ℕ → P := fun n => if p ∣ n then 0 else coeff n F + c n with hGc
  set K : ℕ → P := fun n => if n = 0 then 0 else coeff n F - Gc n with hKdef
  have hK : ∀ n, 0 < n → K n = if p ∣ n then coeff n F else -c n := by
    intro n hn
    simp only [K, Gc, if_neg hn.ne']
    split_ifs <;> ring
  have hcn : ∀ n, ‖c n‖ ≤ A := fun n => by simpa [frobeniusPowSubChain] using hc n 0
  refine ⟨mk (artinSchreierSolutionCoeff p K 0), mk Gc, ?_, ?_, ?_, ?_⟩
  · have e := mk_artinSchreierSolutionCoeff_pow_sub_self p K 0 (by simp [K, hp.out.ne_zero])
    rw [e]
    ext n
    simp only [map_add, coeff_C, coeff_mk, K, Gc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_neg hn.ne', if_neg hn.ne']; ring
  · intro n
    rw [coeff_mk]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [artinSchreierSolutionCoeff_zero, norm_zero]; linarith
    · obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.one_lt.ne'
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [mul_comm, artinSchreierSolutionCoeff_mul_prime_pow p (fun n => coeff n F) c K hK hm hm0 e]
      exact hc m e
  · intro n
    simp only [coeff_mk, Gc]
    split_ifs
    · rw [norm_zero]; linarith
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF n) (hcn n))
  · intro n hn
    simp [Gc, hn]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end FrobeniusPowSubChain

section TaylorShift

open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def CoeffBounded {P : Type u} [NormedField P] (f : PowerSeries P) : Prop := ∃ B, ∀ n, ‖coeff n f‖ ≤ B

section
variable {P : Type u} [Field P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem natCast_choose_eq_zero_of_not_dvd {k n : ℕ} (hn : ¬ p ∣ n) (hk : p ∣ k) : ((k.choose n : ℕ) : P) = 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := k) (k := n)
  have hpos : 0 < n % p := Nat.pos_of_ne_zero (fun h0 => hn (Nat.dvd_of_mod_eq_zero h0))
  rw [Nat.mod_eq_zero_of_dvd hk, Nat.choose_eq_zero_of_lt hpos, zero_mul] at h
  rw [CharP.natCast_eq_natCast' P p h]; simp

theorem natCast_choose_mul_eq (a b : ℕ) : (((p * a).choose (p * b) : ℕ) : P) = (a.choose b : P) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * a) (k := p * b)
  rw [CharP.natCast_eq_natCast' P p h]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem summable_of_norm_le_geometric [CompleteSpace P] {t : ℕ → P} {B ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ l, ‖t l‖ ≤ B * ρ ^ l) : Summable t := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm
  intro ε hε
  set B' := max B 0 + 1
  have hB' : 0 < B' := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hB') hρ
  apply (Set.finite_Iio N).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_Iio]
  by_contra hlt; push Not at hlt
  have : ‖t n‖ < ε := by
    calc ‖t n‖ ≤ B' * ρ ^ N :=
          (h n).trans (mul_le_mul (by simp [B']; linarith [le_max_left B 0])
            (pow_le_pow_of_le_one hρ0 hρ.le hlt) (by positivity) hB'.le)
      _ < ε := by rwa [lt_div_iff₀' hB'] at hN
  exact absurd hn (not_le.2 this)

theorem norm_choose_mul_coeff_mul_pow_le (c : P) (f : PowerSeries P) (m l : ℕ) :
    ‖(((l + m).choose m : ℕ) : P) * coeff (l + m) f * c ^ l‖ ≤ ‖coeff (l + m) f‖ * ‖c‖ ^ l := by
  rw [norm_mul, norm_mul, norm_pow]
  have := IsUltrametricDist.norm_natCast_le_one P ((l + m).choose m)
  have h0 : 0 ≤ ‖coeff (l + m) f‖ * ‖c‖ ^ l := by positivity
  nlinarith [norm_nonneg ((((l + m).choose m : ℕ) : P)), norm_nonneg (coeff (l + m) f),
    pow_nonneg (norm_nonneg c) l]

theorem summable_choose_mul_coeff_mul_pow [CompleteSpace P] {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : CoeffBounded f)
    (m : ℕ) : Summable fun l => (((l + m).choose m : ℕ) : P) * coeff (l + m) f * c ^ l := by
  obtain ⟨B, hB⟩ := hf
  exact summable_of_norm_le_geometric (norm_nonneg c) hc fun l =>
    (norm_choose_mul_coeff_mul_pow_le c f m l).trans (mul_le_mul_of_nonneg_right (hB _) (by positivity))

theorem norm_coeff_taylorShift_le {c : P} {f : PowerSeries P} {i : ℕ} {B s : ℝ} (hcs : ‖c‖ ≤ s)
    (hB : 0 ≤ B) (h : ∀ l, ‖coeff (l + i) f‖ * s ^ l ≤ B) : ‖coeff i (taylorShift c f)‖ ≤ B := by
  rw [taylorShift, coeff_mk]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun l => (norm_choose_mul_coeff_mul_pow_le c f i l).trans ((?_ : _ ≤ _).trans (h l))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcs l) (norm_nonneg _)

theorem coeffBounded_taylorShift {c : P} (hc : ‖c‖ ≤ 1) {f : PowerSeries P} (hf : CoeffBounded f) : CoeffBounded (taylorShift c f) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨max B 0, fun i => norm_coeff_taylorShift_le hc (le_max_right _ _) fun l => ?_⟩
  rw [one_pow, mul_one]; exact (hB _).trans (le_max_left _ _)

theorem taylorShift_zero (f : PowerSeries P) : taylorShift 0 f = f := by
  ext m
  rw [taylorShift, coeff_mk, tsum_eq_single 0 (fun l hl => by simp [zero_pow hl])]
  simp

theorem taylorShift_C (c a : P) : taylorShift c (C a) = C a := by
  ext m
  rw [taylorShift, coeff_mk, tsum_eq_single 0 (fun l hl => by
    rw [coeff_C, if_neg (by omega), mul_zero, zero_mul])]
  simp [coeff_C]

theorem taylorShift_C_mul (c a : P) (f : PowerSeries P) : taylorShift c (C a * f) = C a * taylorShift c f := by
  ext m
  simp only [taylorShift, coeff_mk, coeff_C_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun l => by ring

variable [CompleteSpace P]

theorem taylorShift_add {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : CoeffBounded f) (hg : CoeffBounded g) :
    taylorShift c (f + g) = taylorShift c f + taylorShift c g := by
  ext m
  simp only [taylorShift, coeff_mk, map_add]
  rw [← (summable_choose_mul_coeff_mul_pow hc hf m).tsum_add (summable_choose_mul_coeff_mul_pow hc hg m)]
  exact tsum_congr fun l => by ring

theorem taylorShift_sub {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : CoeffBounded f) (hg : CoeffBounded g) :
    taylorShift c (f - g) = taylorShift c f - taylorShift c g := by
  ext m
  simp only [taylorShift, coeff_mk, map_sub]
  rw [← (summable_choose_mul_coeff_mul_pow hc hf m).tsum_sub (summable_choose_mul_coeff_mul_pow hc hg m)]
  exact tsum_congr fun l => by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem natCast_pow_char (n : ℕ) : ((n : P)) ^ p = n := by
  have := map_natCast (frobenius P p) n; rwa [frobenius_def] at this

theorem taylorShift_pow_char {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : CoeffBounded f) :
    taylorShift c (f ^ p) = (taylorShift c f) ^ p := by
  have hp0 := hp.out.pos
  ext n
  rw [coeff_pow_char p]
  simp only [taylorShift, coeff_mk, coeff_pow_char p]
  split_ifs with hn
  · obtain ⟨n', rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ hp0]
    set t : ℕ → P := fun l => (((l + n').choose n' : ℕ) : P) * coeff (l + n') f * c ^ l with ht
    have hsum : Summable t := summable_choose_mul_coeff_mul_pow hc hf n'
    have hcont : Continuous (frobenius P p) := by
      have : (⇑(frobenius P p)) = fun x => x ^ p := funext fun x => frobenius_def p x
      rw [this]; exact continuous_pow p
    have e1 := hsum.map_tsum (frobenius P p) hcont
    simp only [frobenius_def] at e1
    rw [e1]
    have hinj : Function.Injective fun l : ℕ => p * l := fun a b h => Nat.eq_of_mul_eq_mul_left hp0 h
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun l => ?_
      simp only [t]
      rw [← mul_add, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp0, natCast_choose_mul_eq p,
        mul_pow, mul_pow, natCast_pow_char p, ← pow_mul, mul_comm l p]
    · intro l hl
      simp only [Function.mem_support] at hl
      have : p ∣ l + p * n' := by
        by_contra h; rw [if_neg h] at hl; simp at hl
      obtain ⟨q, hq⟩ := (Nat.dvd_add_left (dvd_mul_right p n')).1 this
      exact ⟨q, hq.symm⟩
  · have : ∀ l, (((l + n).choose n : ℕ) : P) * (if p ∣ l + n then coeff ((l + n) / p) f ^ p else 0) *
        c ^ l = 0 := by
      intro l
      split_ifs with h
      · rw [natCast_choose_eq_zero_of_not_dvd p hn h]; ring
      · ring
    simp only [this, tsum_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end TaylorShift

section ArtinSchreierSplitting

open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem CoeffBounded.add {f g : PowerSeries P} (hf : CoeffBounded f) (hg : CoeffBounded g) : CoeffBounded (f + g) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, fun n => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hA n) (hB n))⟩

theorem CoeffBounded.sub {f g : PowerSeries P} (hf : CoeffBounded f) (hg : CoeffBounded g) : CoeffBounded (f - g) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, fun n => by
    rw [map_sub]
    exact (norm_sub_le_max _ _).trans (max_le_max (hA n) (hB n))⟩

theorem coeffBounded_C (a : P) : CoeffBounded (C a : PowerSeries P) :=
  ⟨‖a‖, fun n => by rw [coeff_C]; split_ifs <;> simp⟩

theorem CoeffBounded.pow_char (p : ℕ) [Fact p.Prime] [CharP P p] {f : PowerSeries P} (hf : CoeffBounded f) :
    CoeffBounded (f ^ p) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨max 0 A ^ p, fun n => ?_⟩
  rw [coeff_pow_char p]
  split_ifs
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hA _).trans (le_max_right _ _)) p
  · rw [norm_zero]
    positivity

theorem CoeffWeightedTendstoZero.sub {f g : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : CoeffWeightedTendstoZero f r) (hg : CoeffWeightedTendstoZero g r) :
    CoeffWeightedTendstoZero (f - g) r := by
  have h := Filter.Tendsto.add (f := fun n => ‖coeff n f‖ * r ^ n) hf hg
  rw [add_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  rw [map_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem CoeffWeightedTendstoZero.add {f g : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : CoeffWeightedTendstoZero f r) (hg : CoeffWeightedTendstoZero g r) :
    CoeffWeightedTendstoZero (f + g) r := by
  have h := Filter.Tendsto.add (f := fun n => ‖coeff n f‖ * r ^ n) hf hg
  rw [add_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem CoeffWeightedTendstoZero.C_mul {f : PowerSeries P} {r : ℝ} (hf : CoeffWeightedTendstoZero f r) (a : P) : CoeffWeightedTendstoZero (C a * f) r := by
  have h := hf.const_mul ‖a‖
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [coeff_C_mul, norm_mul, mul_assoc]

theorem coeffWeightedTendstoZero_of_coeffBounded {f : PowerSeries P} (hf : CoeffBounded f) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    CoeffWeightedTendstoZero f r := by
  obtain ⟨A, hA⟩ := hf
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul (max A 0)
  rw [mul_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  exact mul_le_mul_of_nonneg_right ((hA n).trans (le_max_left _ _)) (by positivity)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem pow_sub_C_mul_eq_C_pow_mul (π : P) (u : PowerSeries P) :
    (C π * u) ^ p - C (π ^ (p - 1)) * (C π * u) = C (π ^ p) * (u ^ p - u) := by
  rw [mul_pow, ← map_pow, ← pow_sub_one_mul hp.out.ne_zero π, map_mul]
  ring

theorem artinSchreierSplitsOn_iff {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) (bG : CoeffBounded G) {c : P} (hc : ‖c‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ArtinSchreierSplitsOn p π H c r ↔ ∃ z, z ^ p - z = C F0 + taylorShift c G ∧ CoeffWeightedTendstoZero z r := by
  set w := taylorShift c g with hwdef
  have bw : CoeffBounded w := coeffBounded_taylorShift hc.le bg
  have bgp : CoeffBounded (g ^ p) := bg.pow_char p
  have hw : taylorShift c (C F0 + (g ^ p - g) + G) = C F0 + (w ^ p - w) + taylorShift c G := by
    rw [taylorShift_add hc ((coeffBounded_C F0).add (bgp.sub bg)) bG, taylorShift_add hc (coeffBounded_C F0) (bgp.sub bg),
      taylorShift_sub hc bgp bg, taylorShift_C, taylorShift_pow_char p hc bg]
  have hRH : taylorShift c H = C (π ^ p) * (C F0 + (w ^ p - w) + taylorShift c G) := by
    rw [hH, taylorShift_C_mul, hw]
  have hCp : (C (π ^ p) : PowerSeries P) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (C_injective)]
    exact pow_ne_zero _ hπ
  constructor
  · rintro ⟨y, hy, hdec⟩
    set u := C π⁻¹ * y with hu
    have hyu : y = C π * u := by
      rw [hu, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ, map_one, one_mul]
    rw [hyu, pow_sub_C_mul_eq_C_pow_mul p, hRH] at hy
    have hu2 := mul_left_cancel₀ hCp hy
    refine ⟨u - w, ?_, ?_⟩
    · rw [sub_pow_char p, ← sub_eq_zero]
      rw [← sub_eq_zero] at hu2
      rw [← hu2]
      ring
    · exact CoeffWeightedTendstoZero.sub hr0 (CoeffWeightedTendstoZero.C_mul hdec _) (coeffWeightedTendstoZero_of_coeffBounded bw hr0 hr1)
  · rintro ⟨z, hz, hdec⟩
    refine ⟨C π * (z + w), ?_, ?_⟩
    · rw [pow_sub_C_mul_eq_C_pow_mul p, hRH, add_pow_char p]
      congr 1
      linear_combination hz
    · exact CoeffWeightedTendstoZero.C_mul (CoeffWeightedTendstoZero.add hr0 hdec (coeffWeightedTendstoZero_of_coeffBounded bw hr0 hr1)) _

theorem exists_pow_sub_self_eq [IsAlgClosed P] (a : P) : ∃ z0 : P, z0 ^ p - z0 = a := by
  have hp1 := hp.out.one_lt
  have hdeg : (Polynomial.X ^ p - (Polynomial.X + Polynomial.C a) : Polynomial P).degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · rw [Polynomial.degree_X_pow]
      exact_mod_cast hp.out.ne_zero
    · rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt ?_
      rw [Polynomial.degree_X]
      refine max_lt (by exact_mod_cast hp1) ((Polynomial.degree_C_le).trans_lt ?_)
      exact_mod_cast hp.out.pos
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨z0, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_C] at hz0
  linear_combination hz0

theorem artinSchreierSplitsOn_of_small [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) (bG : CoeffBounded G) {c : P} (hc : ‖c‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h0 : Tendsto (fun n => ‖coeff n (taylorShift c G)‖ * r ^ n) atTop (𝓝 0))
    (h1 : ∀ n, 0 < n → ‖coeff n (taylorShift c G)‖ * r ^ n < 1) : ArtinSchreierSplitsOn p π H c r := by
  rw [artinSchreierSplitsOn_iff p hπ hH bg bG hc hr0 hr1]
  set Kf : ℕ → P := fun n => coeff n (C F0 + taylorShift c G) with hKf
  have hKn : ∀ n, 0 < n → Kf n = coeff n (taylorShift c G) := fun n hn => by
    simp [Kf, coeff_C, hn.ne']
  obtain ⟨z0, hz0⟩ := exists_pow_sub_self_eq p (Kf 0)
  refine ⟨mk (artinSchreierSolutionCoeff p Kf z0), ?_, ?_⟩
  · rw [mk_artinSchreierSolutionCoeff_pow_sub_self p Kf z0 hz0]
    ext n
    simp [Kf]
  · apply coeffWeightedTendstoZero_mk_artinSchreierSolutionCoeff p Kf z0 hr0
    · have e : (fun n => ‖Kf n‖ * r ^ n) =ᶠ[atTop] fun n => ‖coeff n (taylorShift c G)‖ * r ^ n :=
        Filter.eventually_atTop.2 ⟨1, fun n hn => by simp only; rw [hKn n hn]⟩
      exact h0.congr' e.symm
    · intro n hn
      rw [hKn n hn]
      exact h1 n hn

theorem not_artinSchreierSplitsOn_of_linear_dominant {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) (bG : CoeffBounded G) {c : P} (hc : ‖c‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {D s : ℝ} (hs : 0 < s) (hD : 1 < D)
    (h1 : ‖coeff 1 (taylorShift c G)‖ = D / s)
    (hpi : ∀ i, 0 < i → ‖coeff (p ^ i) (taylorShift c G)‖ ≤ D / s ^ p ^ i) (hr : s / D ≤ r) :
    ¬ ArtinSchreierSplitsOn p π H c r := by
  rw [artinSchreierSplitsOn_iff p hπ hH bg bG hc hr0 hr1]
  rintro ⟨z, hz, hdec⟩
  refine not_coeffWeightedTendstoZero_of_pow_sub_self_eq p hz hs hD ?_ ?_ hr hdec
  · simpa [coeff_C] using h1
  · intro i hi
    have : p ^ i ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    rw [map_add, coeff_C, if_neg this, zero_add]
    exact hpi i hi

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end ArtinSchreierSplitting

section ArtinSchreierSplittingInterval

open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem exists_lt_le_of_lt (a : ℕ → ℝ) (ε : ℝ) (S : ℕ → Prop) (h : ∀ n, S n → a n < ε) :
    ∀ N, ∃ δ < ε, ∀ n < N, S n → a n ≤ δ
  | 0 => ⟨ε - 1, by linarith, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | N + 1 => by
    classical
    obtain ⟨δ, hδ, hδN⟩ := exists_lt_le_of_lt a ε S h N
    refine ⟨max δ (if S N then a N else ε - 1), max_lt hδ (by split_ifs with h0; exacts [h N h0, by linarith]),
      fun n hn hn0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact (hδN n hn hn0).trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [if_pos hn0])

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem norm_tsum_eq_of_dominant {t : ℕ → P} {B ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hB : ∀ l, ‖t l‖ ≤ B * ρ ^ l) {i₀ : ℕ} (hdom : ∀ l, l ≠ i₀ → ‖t l‖ < ‖t i₀‖) :
    ‖∑' l, t l‖ = ‖t i₀‖ := by
  classical
  have hsum : Summable t := summable_of_norm_le_geometric hρ0 hρ hB
  set ε := ‖t i₀‖
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (hdom (i₀ + 1) (by omega))
  have htend : Tendsto (fun l => B * ρ ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul B
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδN⟩ := exists_lt_le_of_lt (fun l => ‖t l‖) ε (fun l => l ≠ i₀) (fun l hl => hdom l hl) N
  set δ' := max δ (ε / 2)
  have hδ' : δ' < ε := max_lt hδ (half_lt_self hε)
  have hall : ∀ l, l ≠ i₀ → ‖t l‖ ≤ δ' := by
    intro l hl
    by_cases h : l < N
    · exact (hδN l h hl).trans (le_max_left _ _)
    · have := hN l (not_lt.1 h)
      rw [Real.dist_eq, sub_zero] at this
      exact (hB l).trans ((le_abs_self _).trans this.le) |>.trans (le_max_right _ _)
  have hsum' : Summable fun l => if l = i₀ then 0 else t l := by
    apply summable_of_norm_le_geometric hρ0 hρ (B := B)
    intro l; split_ifs
    · rw [norm_zero]; exact (norm_nonneg _).trans (hB l)
    · exact hB l
  have hsplit : ∑' l, t l = t i₀ + ∑' l, (if l = i₀ then 0 else t l) := by
    have h1 := (hasSum_ite_eq i₀ (t i₀)).add hsum'.hasSum
    refine (HasSum.tsum_eq ?_)
    convert h1 using 1
    funext l; split_ifs with h <;> simp [h]
  rw [hsplit]
  have hrest : ‖∑' l, (if l = i₀ then 0 else t l)‖ ≤ δ' :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le ((norm_nonneg _).trans (hall (i₀ + 1) (by omega))) fun l => by
      split_ifs with h
      · rw [norm_zero]; exact (norm_nonneg _).trans (hall (i₀ + 1) (by omega))
      · exact hall l h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hrest.trans_lt hδ').ne',
    max_eq_left (hrest.trans hδ'.le)]

end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem artinSchreierSplitsOn_radii_eq_Ioo [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) {A : ℝ}
    (hA : ∀ n, ‖coeff n G‖ ≤ A) (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (hGp : ∀ n, p ∣ n → coeff n G = 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ}
    (hdom : ∀ n, n ≠ m → ‖coeff n G‖ * s ^ n < ‖coeff m G‖ * s ^ m)
    (hM : 1 < ‖coeff m G‖ * s ^ m) {c : P} (hc : ‖c‖ = s) :
    {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H c r} = Set.Ioo 0 (s / (‖coeff m G‖ * s ^ m)) := by
  set M := ‖coeff m G‖ * s ^ m with hMdef
  have bG : CoeffBounded G := ⟨A, hA⟩
  have hc1 : ‖c‖ < 1 := hc ▸ hs1
  have hM0 : 0 < M := lt_trans one_pos hM
  have hle : ∀ n, ‖coeff n G‖ * s ^ n ≤ M := fun n => by
    by_cases h : n = m
    · rw [h]
    · exact (hdom n h).le
  have hGm : coeff m G ≠ 0 := by
    intro h; rw [hMdef, h, norm_zero, zero_mul] at hM; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hGm (hGp 0 (dvd_zero p)))
  have hpm : ¬ p ∣ m := fun h => hGm (hGp m h)
  have hb : ∀ n, ‖coeff n (taylorShift c G)‖ ≤ M / s ^ n := by
    intro n
    refine norm_coeff_taylorShift_le hc.le (by positivity) fun l => ?_
    rw [le_div_iff₀ (pow_pos hs0 n), mul_assoc, ← pow_add]
    exact hle (l + n)
  have h1 : ‖coeff 1 (taylorShift c G)‖ = M / s := by
    rw [taylorShift, coeff_mk]
    have hterm : ∀ l, ‖(((l + 1).choose 1 : ℕ) : P) * coeff (l + 1) G * c ^ l‖ =
        ‖((l + 1 : ℕ) : P)‖ * ‖coeff (l + 1) G‖ * s ^ l := by
      intro l; rw [Nat.choose_one_right, norm_mul, norm_mul, norm_pow, hc]
    have hmm : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [norm_tsum_eq_of_dominant (norm_nonneg c) hc1 (B := A) (i₀ := m - 1)
      (fun l => (norm_choose_mul_coeff_mul_pow_le c G 1 l).trans (mul_le_mul_of_nonneg_right (hA _) (by positivity)))]
    · rw [hterm, hmm, hnat m hpm, one_mul, hMdef, eq_div_iff hs0.ne', mul_assoc, ← pow_succ, hmm]
    · intro l hl
      rw [hterm, hterm, hmm, hnat m hpm, one_mul]
      have hl1 : l + 1 ≠ m := fun h => hl (by omega)
      have e1 : M = ‖coeff m G‖ * s ^ (m - 1) * s := by rw [hMdef, mul_assoc, ← pow_succ, hmm]
      have h3 : ‖coeff (l + 1) G‖ * s ^ l * s < ‖coeff m G‖ * s ^ (m - 1) * s := by
        rw [← e1, mul_assoc, ← pow_succ]; exact hdom (l + 1) hl1
      have h2 := lt_of_mul_lt_mul_right h3 hs0.le
      calc ‖((l + 1 : ℕ) : P)‖ * ‖coeff (l + 1) G‖ * s ^ l ≤ 1 * ‖coeff (l + 1) G‖ * s ^ l := by
            gcongr; exact IsUltrametricDist.norm_natCast_le_one P _
        _ < ‖coeff m G‖ * s ^ (m - 1) := by rw [one_mul]; exact h2
  have hsM : s / M < s := div_lt_self hs0 hM
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hr0, hr1, hsp⟩
    refine ⟨hr0, ?_⟩
    by_contra hcon
    push Not at hcon
    exact not_artinSchreierSplitsOn_of_linear_dominant p hπ hH bg bG hc1 hr0.le hr1 hs0 hM h1
      (fun i _ => hb (p ^ i)) hcon hsp
  · rintro ⟨hr0, hrlt⟩
    have hr1 : r < 1 := hrlt.trans (hsM.trans hs1)
    refine ⟨hr0, hr1, ?_⟩
    have hq : M * (r / s) < 1 := by
      rw [lt_div_iff₀ hM0] at hrlt
      rw [mul_div_assoc', div_lt_one hs0]; linarith
    have hrs : r / s < 1 := by
      have : r < s := hrlt.trans hsM
      rwa [div_lt_one hs0]
    have hbd : ∀ n, ‖coeff n (taylorShift c G)‖ * r ^ n ≤ M * (r / s) ^ n := fun n => by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs0 n), mul_assoc, mul_comm (r ^ n),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hs0 n)).1 (hb n)) (by positivity)
    refine artinSchreierSplitsOn_of_small p hπ hH bg bG hc1 hr0.le hr1 ?_ ?_
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrs).const_mul M
      rw [mul_zero] at ht
      exact squeeze_zero (fun n => by positivity) hbd ht
    · intro n hn
      refine (hbd n).trans_lt (lt_of_le_of_lt ?_ hq)
      exact mul_le_mul_of_nonneg_left (by
        calc (r / s) ^ n ≤ (r / s) ^ 1 := pow_le_pow_of_le_one (by positivity) hrs.le hn
          _ = r / s := pow_one _) hM0.le

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end ArtinSchreierSplittingInterval

section DominantExponent

open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem eq_of_Ioo_zero_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Set.Ioo 0 a = Set.Ioo 0 b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hmem : a ∈ Set.Ioo 0 b := ⟨ha, hab⟩
    rw [← h] at hmem
    exact absurd hmem.2 (lt_irrefl a)
  · exact hab
  · have hmem : b ∈ Set.Ioo 0 a := ⟨hb, hab⟩
    rw [h] at hmem
    exact absurd hmem.2 (lt_irrefl b)

theorem eq_of_div_mul_pow_eq_div_mul_pow {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : s / (b * s ^ m) = s' / (b * s' ^ m)) : s = s' := by
  have e : ∀ t : ℝ, 0 < t → t / (b * t ^ m) = (b * t ^ (m - 1))⁻¹ := by
    intro t ht
    have ht' : t ^ m = t ^ (m - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [ht']
    field_simp
  rw [e s hs, e s' hs', inv_inj] at h
  have h2 := mul_left_cancel₀ hb.ne' h
  exact (pow_left_inj₀ hs.le hs'.le (by omega)).1 h2

theorem exists_dominant_exponent_interval (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {A : ℝ} (hA : ∀ n, b n ≤ A) (hbz : b 0 = 0)
    {m₀ : ℕ} (hm₀ : max (b 1) 1 < b m₀) :
    ∃ m, 2 ≤ m ∧ ∃ s₂ u : ℝ, 0 < s₂ ∧ s₂ < u ∧ u ≤ 1 ∧ ∀ s ∈ Set.Ioo s₂ u,
      (∀ n, n ≠ m → b n * s ^ n < b m * s ^ m) ∧ 1 < b m * s ^ m := by
  classical
  have hA0 : 0 ≤ A := (hb0 0).trans (hA 0)
  have hcont : Continuous fun s : ℝ => b m₀ * s ^ m₀ := continuous_const.mul (continuous_pow _)
  have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), max (b 1) 1 < b m₀ * s ^ m₀ :=
    (hcont.tendsto 1).eventually_const_lt (by simpa using hm₀)
  have h2 : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s := lt_mem_nhds one_pos
  obtain ⟨s₂, ⟨hs₂a, hs₂0⟩, hs₂1⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (1 : ℝ))
      (a := 1))).exists
  have hs₂1' : s₂ < 1 := hs₂1
  set V : ℕ → ℝ := fun n => b n * s₂ ^ n with hV
  have hVm₀ : max (b 1) 1 < V m₀ := hs₂a
  have hVpos : 0 < V m₀ := lt_of_le_of_lt (le_max_right _ _ |>.trans' zero_le_one) hVm₀
  have htail : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ {ε : ℝ}, 0 < ε → ∃ N, ∀ n ≥ N, A * ρ ^ n < ε := by
    intro ρ hρ0 hρ1 ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul A
    rw [mul_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  obtain ⟨N, hN⟩ := htail hs₂0.le hs₂1' hVpos
  set N' := max N (m₀ + 1)
  have hne : (Finset.range N').Nonempty := ⟨m₀, Finset.mem_range.2 (by omega)⟩
  obtain ⟨n₁, hn₁, hn₁max⟩ := Finset.exists_max_image (Finset.range N') V hne
  set M₂ := V n₁
  have hVtail : ∀ n, N' ≤ n → V n < V m₀ := fun n hn =>
    (mul_le_mul_of_nonneg_right (hA n) (by positivity)).trans_lt (hN n (by omega))
  have hglob : ∀ n, V n ≤ M₂ := by
    intro n
    by_cases h : n < N'
    · exact hn₁max n (Finset.mem_range.2 h)
    · exact (hVtail n (not_lt.1 h)).le.trans (hn₁max m₀ (Finset.mem_range.2 (by omega)))
  set T := (Finset.range N').filter (fun n => V n = M₂)
  have hT : T.Nonempty := ⟨n₁, Finset.mem_filter.2 ⟨hn₁, rfl⟩⟩
  set m := T.max' hT
  have hmT := Finset.mem_filter.1 (T.max'_mem hT)
  have hVm : V m = M₂ := hmT.2
  have hgt : ∀ n, m < n → V n < M₂ := by
    intro n hn
    by_cases h : n < N'
    · refine lt_of_le_of_ne (hglob n) fun he => ?_
      have hnT : n ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 h, he⟩
      exact absurd (T.le_max' n hnT) (not_le.2 hn)
    · exact (hVtail n (not_lt.1 h)).trans_le (hglob m₀)
  have hM₂ : max (b 1) 1 < M₂ := hVm₀.trans_le (hglob m₀)
  have hM₂pos : 0 < M₂ := lt_of_le_of_lt (zero_le_one.trans (le_max_right _ _)) hM₂
  have hm2 : 2 ≤ m := by
    by_contra hlt
    interval_cases h : m
    · rw [hV] at hVm
      simp [hbz] at hVm
      linarith
    · have hle : V 1 ≤ b 1 := by
        simp only [V, pow_one]
        exact mul_le_of_le_one_right (hb0 1) hs₂1'.le
      rw [hVm] at hle
      exact absurd (hle.trans (le_max_left _ _)) (not_le.2 hM₂)
  refine ⟨m, hm2, ?_⟩
  set bm := b m
  have hbm0 := hb0 m
  have hVm' : bm * s₂ ^ m = M₂ := hVm
  set s₃ := (s₂ + 1) / 2 with hs₃
  have hs₂₃ : s₂ < s₃ := by rw [hs₃]; linarith
  have hs₃1 : s₃ < 1 := by rw [hs₃]; linarith
  obtain ⟨N'', hN''⟩ := htail (by linarith : (0:ℝ) ≤ s₃) hs₃1 hM₂pos
  have E3 : ∀ᶠ s in 𝓝 s₂, ∀ n ∈ Finset.Ioo m N'', b n * s ^ n < bm * s ^ m := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hcn : Continuous fun s : ℝ => b n * s ^ n := continuous_const.mul (continuous_pow _)
    have hcm : Continuous fun s : ℝ => bm * s ^ m := continuous_const.mul (continuous_pow _)
    refine (hcn.tendsto s₂).eventually_lt (hcm.tendsto s₂) ?_
    have hg := hgt n (Finset.mem_Ioo.1 hn).1
    simp only [V] at hg
    rw [hVm']
    exact hg
  have E2 : ∀ᶠ s in 𝓝 s₂, s < s₃ := gt_mem_nhds hs₂₃
  have E1 : ∀ᶠ s in 𝓝[>] s₂, s₂ < s := self_mem_nhdsWithin
  have hS : {s | s₂ < s ∧ s < s₃ ∧ ∀ n ∈ Finset.Ioo m N'', b n * s ^ n < bm * s ^ m} ∈ 𝓝[>] s₂ :=
    E1.and ((E2.and E3).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hS
  refine ⟨s₂, min u 1, hs₂0, lt_min hu hs₂1', min_le_right _ _, fun s hs => ?_⟩
  have hs' := hsub ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  obtain ⟨h21, h23, h3⟩ := hs'
  have hs0 : 0 < s := hs₂0.trans h21
  have hmono : bm * s₂ ^ m ≤ bm * s ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₂0.le h21.le m) hbm0
  refine ⟨fun n hn => ?_, by linarith [hM₂.trans_le' (le_max_right (b 1) 1)]⟩
  rcases lt_or_gt_of_ne hn with hlt | hgt'
  · set q := s / s₂
    have hq : 1 < q := by rw [lt_div_iff₀ hs₂0]; linarith
    have hsq : s = s₂ * q := by rw [mul_div_cancel₀ _ hs₂0.ne']
    rw [hsq, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
    calc b n * s₂ ^ n * q ^ n ≤ M₂ * q ^ n :=
          mul_le_mul_of_nonneg_right (hglob n) (by positivity)
      _ < M₂ * q ^ m := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hq hlt) hM₂pos
      _ = bm * s₂ ^ m * q ^ m := by rw [hVm']
  · by_cases hN : n < N''
    · exact h3 n (Finset.mem_Ioo.2 ⟨hgt', hN⟩)
    · calc b n * s ^ n ≤ A * s₃ ^ n :=
            mul_le_mul (hA n) (pow_le_pow_left₀ hs0.le h23.le n) (by positivity) hA0
        _ < M₂ := hN'' n (not_lt.1 hN)
        _ = bm * s₂ ^ m := hVm'.symm
        _ ≤ bm * s ^ m := hmono

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem one_lt_norm_coeff_one_and_norm_coeff_le_norm_coeff_one [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) {A : ℝ}
    (hA : ∀ n, ‖coeff n G‖ ≤ A) (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (hGp : ∀ n, p ∣ n → coeff n G = 0) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hns : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ ArtinSchreierSplitsOn p π H 0 r)
    (hfin : {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
      R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H e₀ r}}.Finite) :
    1 < ‖coeff 1 G‖ ∧ ∀ n, ‖coeff n G‖ ≤ ‖coeff 1 G‖ := by
  set b : ℕ → ℝ := fun n => ‖coeff n G‖ with hbdef
  have bG : CoeffBounded G := ⟨A, hA⟩
  have hb0 : ∀ n, 0 ≤ b n := fun n => norm_nonneg _
  have hbz : b 0 = 0 := by simp [b, hGp 0 (dvd_zero p)]
  obtain ⟨r₀, hr0, hr1, hnsp⟩ := hns
  have hbig : ∃ m, 0 < m ∧ 1 ≤ b m * r₀ ^ m := by
    by_contra hcon
    push Not at hcon
    apply hnsp
    refine artinSchreierSplitsOn_of_small p hπ hH bg bG (by simp) hr0.le hr1 ?_ ?_
    · rw [taylorShift_zero]
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (max A 0)
      rw [mul_zero] at ht
      exact squeeze_zero (fun n => by positivity)
        (fun n => mul_le_mul_of_nonneg_right ((hA n).trans (le_max_left _ _)) (by positivity)) ht
    · intro n hn
      rw [taylorShift_zero]
      exact hcon n hn
  obtain ⟨m, hm, hm1⟩ := hbig
  have hbm : 1 < b m := by
    have hpow : r₀ ^ m < 1 := pow_lt_one₀ hr0.le hr1 hm.ne'
    by_contra h
    push Not at h
    have hlt := mul_lt_mul_of_nonneg_of_pos' h hpow (by positivity) one_pos
    linarith
  have hall : ∀ n, b n ≤ max (b 1) 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m₀, hm₀⟩ := hcon
    obtain ⟨k, hk2, s₂, u, hs₂0, hs₂u, hu1, hI⟩ := exists_dominant_exponent_interval b hb0 hA hbz hm₀
    have hbk : 0 < b k := by
      obtain ⟨_, h⟩ := hI ((s₂ + u) / 2) ⟨by linarith, by linarith⟩
      by_contra h0
      push Not at h0
      have hz : b k = 0 := le_antisymm h0 (hb0 k)
      rw [hz, zero_mul] at h
      linarith
    let Φ : ℝ → Set ℝ := fun s => Set.Ioo 0 (s / (b k * s ^ k))
    have hsub : Φ '' Set.Ioo s₂ u ⊆ {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
        R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H e₀ r}} := by
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : 0 < s := hs₂0.trans hs.1
      have hs1 : s < 1 := hs.2.trans_le hu1
      obtain ⟨c, hc⟩ := honto s hs0.le
      obtain ⟨hdom, hM⟩ := hI s hs
      exact ⟨c, hc ▸ hs1, (artinSchreierSplitsOn_radii_eq_Ioo p hπ hH bg hA hnat hGp hs0 hs1 hdom hM hc).symm⟩
    have hinj : Set.InjOn Φ (Set.Ioo s₂ u) := by
      intro s hs s' hs' h
      have hs0 : 0 < s := hs₂0.trans hs.1
      have hs0' : 0 < s' := hs₂0.trans hs'.1
      exact eq_of_div_mul_pow_eq_div_mul_pow hbk hk2 hs0 hs0' (eq_of_Ioo_zero_eq (by positivity) (by positivity) h)
    exact ((Set.Ioo_infinite hs₂u).image hinj) (hfin.subset hsub)
  have hb1 : 1 < b 1 := by
    have hlt := hbm.trans_le (hall m)
    rcases le_total (b 1) 1 with h | h
    · rw [max_eq_right h] at hlt
      linarith
    · rw [max_eq_left h] at hlt
      exact hlt
  exact ⟨hb1, fun n => (hall n).trans_eq (max_eq_left hb1.le)⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end DominantExponent
