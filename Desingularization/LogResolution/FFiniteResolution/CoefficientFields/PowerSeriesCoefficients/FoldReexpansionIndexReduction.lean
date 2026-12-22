module

public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TaylorShiftStrassmannIndex
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RootOfUnityAverage

@[expose] public section

section ResidueSubfield

open scoped NNReal
open Polynomial Finset
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSums

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem residue_eq_zero_iff_valuation_lt_one (x : w.valuationSubring) : IsLocalRing.residue w.valuationSubring x = 0 ↔ w (x : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

def residueSubfield (L : Subfield Ω) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {r | ∃ x : w.valuationSubring, (x : Ω) ∈ L ∧ IsLocalRing.residue _ x = r}
  mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, L.mul_mem hx hy, map_mul _ _ _⟩
  one_mem' := ⟨1, L.one_mem, map_one _⟩
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, L.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
  neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, L.neg_mem hx, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : w (x : Ω) < 1
    · rw [(residue_eq_zero_iff_valuation_lt_one w x).2 h, inv_zero]; exact ⟨0, L.zero_mem, map_zero _⟩
    · have h1 : w (x : Ω) = 1 := le_antisymm x.2 (not_lt.1 h)
      have h0 : (x : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨(x : Ω)⁻¹, by show w _ ≤ 1; rw [map_inv₀, h1, inv_one]⟩, L.inv_mem hx, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← map_one (IsLocalRing.residue _)]
      congr 1
      exact Subtype.ext (inv_mul_cancel₀ h0)

theorem one_le_valuation_sum_mul_pow_of_coeff_eq_one (L : Subfield Ω) {ζ a : Ω} (hζ : w ζ ≤ 1) (j : ℕ) (ha : a ∈ L) (hza : w (ζ ^ p ^ j - a) < 1)
    (hmin : ∀ i < j, ∀ b ∈ L, 1 ≤ w (ζ ^ p ^ i - b)) (c : ℕ → Ω) (hc : ∀ i, c i ∈ L ∧ w (c i) ≤ 1) (i0 : ℕ)
    (hi0 : i0 < p ^ j) (h1 : w (c i0) = 1) : 1 ≤ w (∑ i ∈ range (p ^ j), c i * ζ ^ i) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hp : p.Prime := Fact.out
  let ρ := IsLocalRing.residue w.valuationSubring
  haveI : CharP (IsLocalRing.ResidueField w.valuationSubring) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ρ, residue_eq_zero_iff_valuation_lt_one]; simp)
  haveI : CharP (residueSubfield w L) p := (residueSubfield w L).subtype.charP (residueSubfield w L).subtype.injective p
  haveI : ExpChar (residueSubfield w L) p := ExpChar.prime hp
  let z : w.valuationSubring := ⟨ζ, hζ⟩
  have hzp : ∀ n : ℕ, w (ζ ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hζ
  have ha1 : w a ≤ 1 := by
    rw [show a = ζ ^ p ^ j - (ζ ^ p ^ j - a) by ring]
    exact (w.map_sub _ _).trans (max_le (hzp _) hza.le)
  have hpow : (ρ z) ^ p ^ j ∈ (algebraMap (residueSubfield w L) (IsLocalRing.ResidueField w.valuationSubring)).range := by
    refine ⟨⟨ρ ⟨a, ha1⟩, ⟨a, ha1⟩, ha, rfl⟩, ?_⟩
    show ρ ⟨a, ha1⟩ = _
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff_valuation_lt_one]
    exact hza
  obtain ⟨m, y, hm⟩ := (minpoly.natSepDegree_eq_one_iff_eq_X_pow_sub_C p).1
    ((minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨j, hpow⟩)
  have hjm : j ≤ m := by
    by_contra h
    obtain ⟨b, hb, hby⟩ := y.2
    have h2 := minpoly.aeval (residueSubfield w L) (ρ z)
    rw [hm, map_sub, map_pow, aeval_X, aeval_C] at h2
    have h3 : ρ (z ^ p ^ m - b) = 0 := by rw [map_sub, map_pow, hby]; exact h2
    exact absurd ((residue_eq_zero_iff_valuation_lt_one w _).1 h3) (not_lt.2 (hmin m (not_le.1 h) b hb))
  let cb : ℕ → residueSubfield w L := fun i => ⟨ρ ⟨c i, (hc i).2⟩, ⟨c i, (hc i).2⟩, (hc i).1, rfl⟩
  let P : Polynomial (residueSubfield w L) := ∑ i ∈ range (p ^ j), monomial i (cb i)
  have hco : P.coeff i0 = cb i0 := by
    simp only [P, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_ite_eq' (range (p ^ j)) i0, if_pos (Finset.mem_range.2 hi0)]
  have hP0 : P ≠ 0 := fun h => by
    rw [h, coeff_zero] at hco
    have := (residue_eq_zero_iff_valuation_lt_one w ⟨c i0, (hc i0).2⟩).1 (congrArg Subtype.val hco.symm)
    exact absurd this (by simp [h1])
  have hev : aeval (ρ z) P = 0 := by
    have e : aeval (ρ z) P = ρ (∑ i ∈ range (p ^ j), (⟨c i, (hc i).2⟩ : w.valuationSubring) * z ^ i) := by
      simp only [P, map_sum, aeval_monomial, map_mul, map_pow]; rfl
    rw [e, residue_eq_zero_iff_valuation_lt_one]
    push_cast
    exact hlt
  have hd := minpoly.degree_le_of_ne_zero (residueSubfield w L) (ρ z) hP0 hev
  rw [hm, degree_X_pow_sub_C (pow_pos hp.pos m)] at hd
  have hd2 : P.degree < (p ^ j : ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
    exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  have := hd.trans_lt hd2
  have h5 : p ^ m < p ^ j := by exact_mod_cast this
  exact absurd h5 (not_lt.2 (Nat.pow_le_pow_right hp.pos hjm))

theorem valuation_coeff_le_valuation_eval_of_near (L : Subfield Ω) {ζ a : Ω} (hζ : w ζ ≤ 1) (j : ℕ) (ha : a ∈ L) (hza : w (ζ ^ p ^ j - a) < 1)
    (hmin : ∀ i < j, ∀ b ∈ L, 1 ≤ w (ζ ^ p ^ i - b)) (P : Polynomial Ω) (hd : P.natDegree < p ^ j)
    (hP : ∀ i, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ L, w (P.coeff i - b) < ε) {z : Ω} (hz : w (z - ζ) < 1) (i : ℕ) :
    w (P.coeff i) ≤ w (P.eval z) := by
  classical
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (range (p ^ j)) (fun i => w (P.coeff i))
    ⟨0, Finset.mem_range.2 (by omega)⟩
  have hall : ∀ i, w (P.coeff i) ≤ w (P.coeff i0) := fun i => by
    by_cases h : i < p ^ j
    · exact hmax i (Finset.mem_range.2 h)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_le
  refine (hall i).trans ?_
  rcases eq_or_lt_of_le (zero_le (a := w (P.coeff i0))) with h0 | h0
  · rw [← h0]; exact zero_le
  choose b hb hbb using fun i => hP i _ h0
  have hb0 : w (b i0) = w (P.coeff i0) := w.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap]; exact hbb i0)
  have hbn : b i0 ≠ 0 := fun h => by rw [h, map_zero] at hb0; exact h0.ne hb0
  have hble : ∀ i, w (b i) ≤ w (P.coeff i0) := fun i => by
    rw [show b i = P.coeff i - (P.coeff i - b i) by ring]
    exact (w.map_sub _ _).trans (max_le (hall i) (hbb i).le)
  have h1 := one_le_valuation_sum_mul_pow_of_coeff_eq_one w L hζ j ha hza hmin (fun i => b i / b i0)
    (fun i => ⟨L.div_mem (hb i) (hb i0), by rw [map_div₀, hb0]; exact div_le_one_of_le₀ (hble i) zero_le⟩) i0
    (Finset.mem_range.1 hi0) (by simp [div_self hbn])
  have h2 : w (P.coeff i0) ≤ w (∑ i ∈ range (p ^ j), b i * ζ ^ i) := by
    have e : ∑ i ∈ range (p ^ j), b i * ζ ^ i = b i0 * ∑ i ∈ range (p ^ j), b i / b i0 * ζ ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [e, map_mul, hb0]
    exact le_mul_of_one_le_right zero_le h1
  have hz1 : w z ≤ 1 := by
    rw [show z = (z - ζ) + ζ by ring]; exact (w.map_add _ _).trans (max_le hz.le hζ)
  have h3 : w (P.eval z - ∑ i ∈ range (p ^ j), b i * ζ ^ i) < w (P.coeff i0) := by
    rw [eval_eq_sum_range' hd, ← Finset.sum_sub_distrib]
    refine w.map_sum_lt h0.ne' fun i _ => ?_
    rw [show P.coeff i * z ^ i - b i * ζ ^ i = (P.coeff i - b i) * z ^ i + b i * (z ^ i - ζ ^ i) by ring]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz1)).trans_lt (hbb i)
    · rw [map_mul]
      exact (mul_le_mul' (hble i) (valuation_pow_sub_pow_le w hz1 hζ i)).trans_lt (mul_lt_of_lt_one_right h0 hz)
  rw [w.map_eq_of_sub_lt (h3.trans_le h2)]
  exact h2

theorem valuation_coeff_lt_of_forall_valuation_eq_one [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (c : ℕ → Ω) {B : ℝ≥0} (hB : 0 < B) (N0 : ℕ)
    (hN0 : ∀ n, N0 ≤ n → w (c n) < B) (h : ∀ ω : Ω, w ω = 1 → ∃ F, ValuationHasSum w (fun i => c i * ω ^ i) F ∧ w F < B) (i : ℕ) :
    w (c i) < B := by
  have hp : p.Prime := Fact.out
  set N := p * (N0 + i + 1) + 1 with hNdef
  have hN1 : (N : Ω) = 1 := by rw [hNdef]; push_cast; rw [CharP.cast_eq_zero Ω p]; ring
  haveI : NeZero (N : Ω) := ⟨by rw [hN1]; exact one_ne_zero⟩
  have hdN : N0 + i < N := by have := hp.one_lt; nlinarith
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (cyclotomic N Ω) (degree_cyclotomic_pos N Ω (by omega)).ne'
  have hζ : IsPrimitiveRoot ζ N := isRoot_cyclotomic_iff.1 hζr
  have hwζ : w ζ = 1 := by
    have := congrArg w hζ.pow_eq_one
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 this
  have hS : ∀ ω : Ω, w ω = 1 → w (∑ m ∈ range N, c m * ω ^ m) < B := fun ω hω => by
    obtain ⟨F, hF, hFB⟩ := h ω hω
    obtain ⟨M, hM⟩ := hF B hB
    have e : ∑ m ∈ range N, c m * ω ^ m = F - (F - ∑ m ∈ range (max M N), c m * ω ^ m) -
        ∑ m ∈ Ico N (max M N), c m * ω ^ m := by
      rw [Finset.sum_Ico_eq_sub _ (le_max_right M N)]; ring
    rw [e]
    refine (w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt hFB (hM _ (le_max_left _ _)))) ?_)
    refine w.map_sum_lt hB.ne' fun m hm => ?_
    rw [map_mul, map_pow, hω, one_pow, mul_one]
    exact hN0 m (by have := (Finset.mem_Ico.1 hm).1; omega)
  have e : c i = ∑ t ∈ range N, (ζ ^ t) ^ (N - i) * ∑ m ∈ range N, c m * (ζ ^ t) ^ m := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m ∈ range N, ∑ t ∈ range N, (ζ ^ t) ^ (N - i) * (c m * (ζ ^ t) ^ m) = if m = i then c i else 0 := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rw [Finset.sum_congr rfl (g := fun t => c m * (ζ ^ t) ^ (N - i + m)) (fun t _ => by rw [pow_add]; ring),
        ← Finset.mul_sum, RootOfUnityAverage.sum_range_pow_pow_eq_ite hζ]
      by_cases hmi : m = i
      · subst hmi
        rw [if_pos (by rw [Nat.sub_add_cancel (by omega)]), if_pos rfl, hN1, mul_one]
      · rw [if_neg, if_neg hmi, mul_zero]
        rintro ⟨d, hd⟩
        rcases d with _ | _ | d
        · omega
        · omega
        · have : N * (d + 1 + 1) = N * d + N + N := by ring
          omega
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range N) i, if_pos (Finset.mem_range.2 (by omega))]
  rw [e]
  refine w.map_sum_lt hB.ne' fun t _ => ?_
  have h1 : w (ζ ^ t) = 1 := by rw [map_pow, hwζ, one_pow]
  rw [map_mul, map_pow, h1, one_pow, one_mul]
  exact hS _ h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex

end ResidueSubfield

section UnitCoefficientSeriesValuation

open scoped NNReal
open Polynomial Finset
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSums

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_eval_le_of_coeff_le (P : Polynomial Ω) {θ : ℝ≥0} (h : ∀ i, w (P.coeff i) ≤ θ) {z : Ω} (hz : w z ≤ 1) : w (P.eval z) ≤ θ := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans (h i)

theorem valuation_eq_one_of_hasSum_of_unit_coeffs {uu : ℕ → Ω} (h0 : w (uu 0) = 1) (h1 : ∀ i, 1 ≤ i → w (uu i) < 1) {z s : Ω} (hz : w z ≤ 1)
    (hs : ValuationHasSum w (fun i => uu i * z ^ i) s) : w s = 1 := by
  obtain ⟨N, hN⟩ := hs 1 one_pos
  have h2 := hN (N + 1) (by omega)
  rw [Finset.sum_range_succ', pow_zero, mul_one] at h2
  have h3 : w (∑ i ∈ range N, uu (i + 1) * z ^ (i + 1)) < 1 := w.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans_lt (h1 _ (by omega))
  rw [← h0]
  refine w.map_eq_of_sub_lt ?_
  rw [h0, show s - uu 0 = (s - (∑ i ∈ range N, uu (i + 1) * z ^ (i + 1) + uu 0)) +
    ∑ i ∈ range N, uu (i + 1) * z ^ (i + 1) by ring]
  exact w.map_add_lt h2 h3

theorem valuation_lt_of_hasSum_choose_mul_of_factorization (p : ℕ) [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w) (Ψ uu : ℕ → Ω) (ψ0 : Ω)
    (hψ0 : ψ0 ≠ 0) (K q : ℕ) (hq : 0 < q) (Pk : ℕ → Polynomial Ω) {ζ a : Ω} (hζ : w ζ = 1) (hs : w (ζ ^ q - a) < 1)
    (hu0 : w (uu 0) = 1) (hu1 : ∀ i, 1 ≤ i → w (uu i) < 1) (hP1 : ∀ k i, w ((Pk k).coeff i) ≤ 1)
    (hd : ∀ k, (Pk k).natDegree < q) (hm : (Pk K).Monic) (k0 : ℕ) (hsm : ∀ k < k0, ∀ i, w ((Pk k).coeff i) < 1)
    (hid : ∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun i => Ψ i * z ^ i) (ψ0 * sU * ∑ k ∈ range (K + 1), (Pk k).eval z * (z ^ q - a) ^ k))
    {M : ℝ≥0} (hM : ∀ t, w (Ψ t) ≤ M) (hx : ∃ x : Ω, 0 < w x ∧ w x < 1) :
    ∀ i < k0, ∀ b : Ω, ValuationHasSum w (fun t => ((t.choose i : ℕ) : Ω) * (Ψ t * ζ ^ t)) b → w b < M := by
  classical
  intro i hi b hb
  have hψM : w ψ0 ≤ M := by
    set W := ∑ k ∈ range (K + 1), Pk k * (X ^ q - C a) ^ k with hW
    have hWm : W.Monic := RootOfUnityAverage.monic_sum_mul_X_pow_sub_C_pow q K Pk a hq hd hm
    obtain ⟨ω, hω, hWω⟩ : ∃ ω : Ω, w ω = 1 ∧ 1 ≤ w (W.eval ω) := by
      by_contra h
      push Not at h
      have := valuation_coeff_lt_of_forall_valuation_eq_one w p W.coeff one_pos (W.natDegree + 1)
        (fun n hn => by rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact one_pos)
        (fun ω hω => ⟨W.eval ω, fun ε hε => ⟨W.natDegree + 1, fun N hN => by
          rw [← eval_eq_sum_range' (by omega), sub_self, map_zero]; exact hε⟩, h ω hω⟩) W.natDegree
      rw [hWm.coeff_natDegree, map_one] at this
      exact lt_irrefl _ this
    obtain ⟨sU, h1, h2⟩ := hid ω hω.le
    have h3 := valuation_le_of_valuationHasSum w h2 (c := M) fun t => by rw [map_mul, map_pow, hω, one_pow, mul_one]; exact hM t
    have e : ∑ k ∈ range (K + 1), (Pk k).eval ω * (ω ^ q - a) ^ k = W.eval ω := by
      simp [hW, eval_finsetSum]
    rw [e, map_mul, map_mul, valuation_eq_one_of_hasSum_of_unit_coeffs w hu0 hu1 hω.le h1, mul_one] at h3
    exact (le_mul_of_one_le_right zero_le hWω).trans h3
  have hM0 : 0 < M := lt_of_lt_of_le (by simpa [zero_lt_iff] using hψ0) hψM
  have ht0 : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ t, N ≤ t → w (Ψ t) < ε := fun ε hε => by
    obtain ⟨sU, -, h2⟩ := hid 1 (by simp)
    obtain ⟨N, hN⟩ := eventually_valuation_lt_of_valuationHasSum w h2 ε hε
    exact ⟨N, fun t ht => by simpa using hN t ht⟩
  let A : ℕ → ℕ → Ω := fun n t => ((t.choose n : ℕ) : Ω) * (Ψ t * ζ ^ t)
  have hA : ∀ n t, w (A n t) ≤ w (Ψ t) := fun n t => by
    simp only [A]
    rw [map_mul, map_mul, map_pow, hζ, one_pow, mul_one]
    exact mul_le_of_le_one_left zero_le (valuation_natCast_le_one w _)
  have hex : ∀ n, ∃ s, ValuationHasSum w (A n) s := fun n => exists_valuationHasSum_of_tendsto_zero w hc fun ε hε => by
    obtain ⟨N, hN⟩ := ht0 ε hε
    exact ⟨N, fun t ht => (hA n t).trans_lt (hN t ht)⟩
  choose bb hbb using hex
  have hbM : ∀ n, w (bb n) ≤ M := fun n => valuation_le_of_valuationHasSum w (hbb n) fun t => (hA n t).trans (hM t)
  rw [valuationHasSum_unique w hb (hbb i)]
  let θ : ℝ≥0 := max (((range k0) ×ˢ (range q)).sup fun x => w ((Pk x.1).coeff x.2)) (w (ζ ^ q - a))
  have hθ1 : θ < 1 := max_lt ((Finset.sup_lt_iff one_pos).2 fun x hx =>
    hsm _ (Finset.mem_range.1 (Finset.mem_product.1 hx).1) _) hs
  have hθ : ∀ k < k0, ∀ n, w ((Pk k).coeff n) ≤ θ := fun k hk n => by
    by_cases hn : n < q
    · exact le_max_of_le_left (Finset.le_sup (f := fun x : ℕ × ℕ => w ((Pk x.1).coeff x.2))
        (b := (k, n)) (Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_range.2 hn⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hd k; omega), map_zero]; exact zero_le
  obtain ⟨x, hx0, hx1⟩ := hx
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pow_pos hx0 (i + 1)) hθ1
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq x (n := n + 1) (by omega)
  set ρ := w η with hρ
  have hρn : ρ ^ (n + 1) = w x := by rw [hρ, ← map_pow, hη]
  have hρ0 : 0 < ρ := by
    rw [pos_iff_ne_zero]; intro h; rw [h, zero_pow (by omega)] at hρn; exact hx0.ne hρn
  have hρ1 : ρ < 1 := by
    by_contra h
    exact absurd (hρn ▸ hx1) (not_lt.2 (one_le_pow₀ (not_lt.1 h)))
  have hθρ : θ < ρ ^ (i + 1) := by
    refine lt_of_pow_lt_pow_left₀ (n + 1) zero_le ?_
    rw [← pow_mul, mul_comm, pow_mul, hρn]
    exact (pow_le_pow_of_le_one zero_le hθ1.le (by omega)).trans_lt hn
  have hlt : ∀ m, i < m → ρ ^ m < ρ ^ i := fun m h => pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 h
  have key := valuation_coeff_lt_of_forall_valuation_eq_one w p (fun m => bb m * η ^ m) (B := M * ρ ^ i) (mul_pos hM0 (pow_pos hρ0 i)) (i + 1)
    (fun m hm => by
      rw [map_mul, map_pow]
      exact (mul_le_mul' (hbM m) le_rfl).trans_lt (mul_lt_mul_of_pos_left (hlt m hm) hM0)) (fun ω hω => ?_) i
  · rw [map_mul, map_pow] at key
    exact lt_of_mul_lt_mul_right key zero_le
  set y := η * ω with hy
  have hwy : w y = ρ := by rw [hy, map_mul, hω, mul_one]
  have hyi : ∀ m, w (y ^ m) ≤ 1 := fun m => by rw [map_pow, hwy]; exact pow_le_one₀ zero_le hρ1.le
  have hz1 : w (ζ * (y + 1)) ≤ 1 := by
    rw [map_mul, hζ, one_mul]; exact (w.map_add _ _).trans (max_le (hwy ▸ hρ1.le) (by simp))
  obtain ⟨sU, h1, h2⟩ := hid _ hz1
  refine ⟨ψ0 * sU * ∑ k ∈ range (K + 1), (Pk k).eval (ζ * (y + 1)) * ((ζ * (y + 1)) ^ q - a) ^ k, ?_, ?_⟩
  · have h3 := CoeffBoundedSeries.valuationHasSum_rowSums_of_columnSums w (fun m t => A m t * y ^ m) (fun ε hε => ?_) _ (fun m => valuationHasSum_mul_const w (hbb m) (hyi m)) _
      (fun t => ?_) h2
    · simpa only [hy, mul_pow, mul_assoc] using h3
    · obtain ⟨N1, g1⟩ := ht0 ε hε
      obtain ⟨N2, g2⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε hM0) hρ1
      refine ⟨max N1 N2, fun m t h => ?_⟩
      rw [map_mul]
      rcases h with h | h
      · rw [map_pow, hwy]
        rw [lt_div_iff₀ hM0, mul_comm] at g2
        exact (mul_le_mul' ((hA m t).trans (hM t))
          (pow_le_pow_of_le_one zero_le hρ1.le (le_of_max_le_right h))).trans_lt g2
      · exact ((mul_le_of_le_one_right zero_le (hyi m)).trans (hA m t)).trans_lt (g1 t (le_of_max_le_left h))
    · intro ε hε
      refine ⟨t + 1, fun N hN => ?_⟩
      have e : ∑ m ∈ range N, A m t * y ^ m = Ψ t * (ζ * (y + 1)) ^ t := by
        rw [← Finset.sum_subset (Finset.range_subset_range.2 hN) (fun m _ hm => by
          simp only [A]; rw [Nat.choose_eq_zero_of_lt (by simp at hm; omega)]; simp)]
        rw [mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp only [A]; ring
      rw [e, sub_self, map_zero]; exact hε
  · have hG : w ((ζ * (y + 1)) ^ q - a) ≤ ρ := by
      rw [show (ζ * (y + 1)) ^ q - a = ((ζ * (y + 1)) ^ q - ζ ^ q) + (ζ ^ q - a) by ring]
      refine (w.map_add _ _).trans (max_le ((valuation_pow_sub_pow_le w hz1 hζ.le q).trans_eq ?_) ?_)
      · rw [show ζ * (y + 1) - ζ = ζ * y by ring, map_mul, hζ, one_mul, hwy]
      · exact ((le_max_right _ _).trans hθρ.le).trans (pow_le_of_le_one zero_le hρ1.le (by omega))
    rw [map_mul, map_mul, valuation_eq_one_of_hasSum_of_unit_coeffs w hu0 hu1 hz1 h1, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' hψM le_rfl) (mul_lt_mul_of_pos_left ?_ hM0)
    refine w.map_sum_lt (pow_pos hρ0 i).ne' fun k _ => ?_
    rw [map_mul, map_pow]
    by_cases hk : k < k0
    · refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (hG.trans hρ1.le))).trans_lt ?_
      exact (valuation_eval_le_of_coeff_le w _ (hθ k hk) hz1).trans_lt (hθρ.trans (hlt _ (by omega)))
    · refine (mul_le_of_le_one_left zero_le (valuation_eval_le_of_coeff_le w _ (hP1 k) hz1)).trans_lt ?_
      exact (pow_le_pow_left₀ zero_le hG k).trans_lt (hlt k (by omega))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex

end UnitCoefficientSeriesValuation

section FoldReexpansionIndexReduction

open scoped NNReal
open Polynomial Finset
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation

variable (p : ℕ) [Fact p.Prime]

def FoldReexpansionIndex : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch → rc.fold = true →
    ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p → ∀ Ψζ : ℕ → Ω, (∀ t, Ψζ t ∈ adicCompletion w S1p.ambientSubring) →
    ValuationHasSum w (fun t => Ψζ t * rc.ζ ^ t) ψ →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) ψ0 →
    (∀ i, uu i ∈ adicCompletion w S1p.ambientSubring) → w (uu 0) = 1 → (∀ i, 1 ≤ i → w (uu i) < 1) →
    Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) →
    (∀ k i, (Pk k).coeff i ∈ adicCompletion w S1p.ambientSubring) → (∀ k, (Pk k).natDegree < p ^ rc.j1) → (Pk K).Monic →
    (∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
      ValuationHasSum w (fun i => Ψζ i * z ^ i) (ψ0 * sU * ∑ k ∈ range (K + 1), (Pk k).eval z * (z ^ p ^ rc.j1 - rc.a1) ^ k)) →
    (∀ k i, (hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j1))).eval rc.a1 = 0 ∨
      IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) ((hasseDeriv i ((Pk k).map (iterateFrobenius Ω p rc.j1))).eval rc.a1)) →
    (∀ k z, w (z - rc.ζ) < 1 → ∀ i, w ((Pk k).coeff i) ≤ w ((Pk k).eval z)) →
    ∃ (Ψ' : ℕ → Ω) (k : ℕ), (∀ i, Ψ' i ∈ adicCompletion w ch.ambientSubring) ∧ ValuationHasSum w (fun i => Ψ' i * nextCoord σ.toUniformizationState rc ^ i) ψ ∧
      IsStrassmannIndex w Ψ' (w (nextCoord σ.toUniformizationState rc)) k ∧ ∀ k' < k, w ((Pk k').eval rc.ζ) < 1

variable {p}

theorem reexpansionReductionOrderOfLink_true_of_foldReexpansionIndex (h : FoldReexpansionIndex.{u} p) : ReexpansionReductionOrderOfLink.{u} p true := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1 Ψζ psc J j0 s hL
  obtain ⟨hS1, -, hmem, -, hsum, hdom, -, hlink, hfo⟩ := hL
  have hζ : w rc.ζ = 1 := hHy.2.2.1.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1', hS1', -, -, -, hfd⟩ :=
    hHy.2.2.1.1
  obtain rfl : S1' = S1 := Option.some.inj (hS1'.symm.trans hS1)
  obtain ⟨S1p, hS1p, hRef, -, -, hal, -, hza, hmin, -⟩ := hfd hf
  obtain ⟨-, -, ψ0, uu, K, Pk, h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11⟩ := hfo hf S1p hS1p
  have hq : 0 < p ^ rc.j1 := pow_pos (Fact.out : p.Prime).pos _
  have e0 : (rc.a1 - 0 ^ p ^ rc.j1) / 1 ^ p ^ rc.j1 = rc.a1 := by
    rw [zero_pow hq.ne', one_pow, sub_zero, div_one]
  rw [e0] at h10 h11
  simp only [zero_add, one_mul] at h10
  have hg : ∀ k z, w (z - rc.ζ) < 1 → ∀ i, w ((Pk k).coeff i) ≤ w ((Pk k).eval z) := fun k z hz i =>
    valuation_coeff_le_valuation_eval_of_near w rc.l1.toSubfield hζ.le rc.j1 hal hza hmin (Pk k) (h7 k) (fun i ε hε => by
      obtain ⟨r, -, hr⟩ := h6 k i
      obtain ⟨N, hN⟩ := hr ε hε
      obtain ⟨x, -, hx⟩ := (show (r N : Ω) ∈ S1p.S.map rc.l1.val from (r N).2)
      exact ⟨r N, hx ▸ x.2, hN N le_rfl⟩) hz i
  obtain ⟨Ψ', k, g1, g2, g3, g4⟩ := h Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF ch hCh hf S1p hS1p Ψζ
    (fun t => ClosedBallIdeal.adicCompletion_mono w (fun x hx => StepCompletionInclusions.ambientSubring_subset_of_isDenRefinement hRef.1 hx) (hmem t)) hsum ψ0 uu K Pk
    h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 hg
  have hψ0 : ψ0 ≠ 0 := by
    rintro rfl
    obtain ⟨sU, -, h12⟩ := h10 rc.ζ hζ.le
    exact hψ (by simpa using ValuationSummation.valuationHasSum_unique w hsum h12)
  have hU0 : 0 < w (nextCoord σ.toUniformizationState rc) := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2
    rw [pos_iff_ne_zero]
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  refine ⟨Ψ', k, g1, g2, g3, valuation_lt_of_hasSum_choose_mul_of_factorization w p hΩ Ψζ uu ψ0 hψ0 K _ hq Pk hζ hza h3 h4
    (fun k i => TaylorShiftSummability.valuation_le_one_of_mem_adicCompletion S1p (h6 k i)) h7 h9 k
    (fun k' hk' i => (hg k' rc.ζ (by simp) i).trans_lt (g4 k' hk')) h10 (fun t => ?_)
    ⟨_, hU0, valuation_nextCoord_lt_one σ j a rc hHy.2.2⟩⟩
  have h1 := hlink t
  set Q := ∑ j ∈ (Finset.range (J + 1)).filter (fun j : ℕ => (j : ℤ) = j0 + rc.e * ((t : ℤ) - s)),
    psc j * (σ.U - rc.c) ^ j
  have hQ : w Q ≤ w (psc j0 * (σ.U - rc.c) ^ j0) :=
    w.map_sum_le fun j hj => hdom j (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))
  have h2 : w (Ψζ t * rc.ζ ^ t) ≤ w (psc j0 * (σ.U - rc.c) ^ j0) := by
    rw [show Ψζ t * rc.ζ ^ t = (Ψζ t * rc.ζ ^ t - Q) + Q by ring]
    exact (w.map_add _ _).trans (max_le h1.le hQ)
  rwa [map_mul, map_pow, hζ, one_pow, mul_one] at h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex

end FoldReexpansionIndexReduction

end
