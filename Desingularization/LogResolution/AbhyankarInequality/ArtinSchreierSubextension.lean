module

public import Desingularization.LogResolution.AbhyankarInequality.RootCoefficientBounds
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

section PowerApproximation

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PGroupGalois
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_lower_degree_eval_pow_of_derivative_coeff_lt_one (E : IntermediateField k Ω) {p : ℕ} (hp : 1 < p)
    (hnatp : ∀ n : ℕ, ¬ p ∣ n → w (n : Ω) = 1)
    (Q : Polynomial Ω) (hm : Q.Monic) (hQ : ∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) (θ : Ω)
    (hθ : w θ ≤ 1) (hev : w (Q.eval θ) < 1) (hall : ∀ i, w ((derivative Q).coeff i) < 1) :
    ∃ R : Polynomial Ω, R.Monic ∧ R.natDegree < Q.natDegree ∧
      (∀ i, R.coeff i ∈ E ∧ w (R.coeff i) ≤ 1) ∧ w (R.eval (θ ^ p)) < 1 := by
  have hp0 : p ≠ 0 := by omega
  have hsmall : ∀ n, ¬ p ∣ n → w (Q.coeff n) < 1 := by
    intro n hn
    cases n with
    | zero => exact absurd (dvd_zero p) hn
    | succ m =>
      have h := hall m
      rw [coeff_derivative, map_mul] at h
      have hc : ((m : Ω) + 1) = ((m + 1 : ℕ) : Ω) := by push_cast; ring
      rwa [hc, hnatp _ hn, mul_one] at h
  have hQd : 0 < Q.natDegree := natDegree_pos_of_valuation_eval_lt_one Q hm hev
  set d := Q.natDegree with hd
  have hpd : p ∣ d := by
    by_contra h
    have := hsmall d h
    rw [hd, hm.coeff_natDegree, map_one] at this
    exact lt_irrefl _ this
  set R := contract p Q with hR
  have hRc : ∀ n, R.coeff n = Q.coeff (n * p) := fun n => coeff_contract hp0 Q n
  obtain ⟨hRm, hRd⟩ := monic_and_natDegree_eq_of_coeff R (d / p)
    (by rw [hRc, Nat.div_mul_cancel hpd, hd, hm.coeff_natDegree])
    (fun i hi => by
      rw [hRc]
      apply coeff_eq_zero_of_natDegree_lt
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp hi)
  refine ⟨R, hRm, ?_, fun i => by rw [hRc]; exact hQ _, ?_⟩
  · rw [hRd]; exact Nat.div_lt_self hQd hp
  · have hDc : ∀ n, w ((Q - expand Ω p R).coeff n) < 1 := by
      intro n
      rw [coeff_sub, coeff_expand (by omega)]
      split_ifs with h
      · rw [hRc, Nat.div_mul_cancel h, sub_self, map_zero]; exact zero_lt_one
      · rw [sub_zero]; exact hsmall n h
    have h1 := valuation_eval_lt_one _ hDc hθ
    have he : R.eval (θ ^ p) = Q.eval θ - (Q - expand Ω p R).eval θ := by
      rw [eval_sub, expand_eval]; ring
    rw [he]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hev h1)

theorem exists_pow_pow_valuation_sub_lt_one [IsAlgClosed Ω] (E : IntermediateField k Ω) {p : ℕ} (hp : 1 < p)
    (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) (hnatp : ∀ n : ℕ, ¬ p ∣ n → w (n : Ω) = 1)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (u : Ω) (hu : w u ≤ 1) : ∀ d, ∀ Q : Polynomial Ω, Q.natDegree = d → Q.Monic →
      (∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) → ∀ j, w (Q.eval (u ^ p ^ j)) < 1 →
      ∃ j', ∃ c ∈ E, w (u ^ p ^ j' - c) < 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Q hd hm hQ j hev
    have hθ : w (u ^ p ^ j) ≤ 1 := by rw [map_pow]; exact pow_le_one' hu _
    have hDi := derivative_coeff_mem_and_valuation_le_one E hnat Q hQ
    by_cases hD : w ((derivative Q).eval (u ^ p ^ j)) < 1
    · by_cases hex : ∃ i, w ((derivative Q).coeff i) = 1
      · obtain ⟨R, hRm, hRd, hRi, hRe⟩ := exists_lower_degree_of_derivative_coeff_unit E hnat Q hm hQ _ hθ hev hD hex
        exact ih R.natDegree (hd ▸ hRd) R rfl hRm hRi j hRe
      · push Not at hex
        have hall : ∀ i, w ((derivative Q).coeff i) < 1 := fun i => lt_of_le_of_ne (hDi i).2 (hex i)
        obtain ⟨R, hRm, hRd, hRi, hRe⟩ := exists_lower_degree_eval_pow_of_derivative_coeff_lt_one E hp hnatp Q hm hQ _ hθ hev hall
        rw [← pow_mul, ← pow_succ] at hRe
        exact ih R.natDegree (hd ▸ hRd) R rfl hRm hRi (j + 1) hRe
    · have hD1 : w ((derivative Q).eval (u ^ p ^ j)) = 1 :=
        le_antisymm (valuation_eval_le_one _ (fun i => (hDi i).2) hθ) (not_lt.mp hD)
      exact ⟨j, exists_mem_valuation_sub_lt_one_of_approx_root E hnat hres Q hm hQ _ hθ hev hD1⟩

theorem valuation_root_minpoly_eq {E : IntermediateField k Ω} (hG : HasIsometricConjugates w E) {α : Ω} (hαi : IsIntegral E α) :
    ∀ r ∈ ((minpoly E α).map (algebraMap E Ω)).roots, w r = w α := by
  intro r hr
  have hm : ((minpoly E α).map (algebraMap E Ω)).Monic := (minpoly.monic hαi).map _
  have h := (mem_roots hm.ne_zero).mp hr
  rw [IsRoot, eval_map, ← aeval_def] at h
  exact hG α r hαi h

theorem exists_pow_valuation_sub_lt_of_isIntegral [IsAlgClosed Ω] (E : IntermediateField k Ω) (hG : HasIsometricConjugates w E) {p : ℕ}
    (hp : p.Prime) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) (hnatp : ∀ n : ℕ, ¬ p ∣ n → w (n : Ω) = 1)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (hdiv : ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (α : Ω) (hαi : IsIntegral E α) (hα0 : α ≠ 0) :
    ∃ m, ¬ ℓ ∣ m ∧ ∃ c ∈ E, w (α ^ m - c) < w c := by
  set P := (minpoly E α).map (algebraMap E Ω) with hP
  have hPm : P.Monic := (minpoly.monic hαi).map _
  have hroot := valuation_root_minpoly_eq hG hαi
  have hsp := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsp
  have hw0 : w (P.coeff 0) = w α ^ P.natDegree := by
    rw [hsp.coeff_zero_eq_prod_roots_of_monic hPm, map_mul, map_pow, w.map_neg, map_one, one_pow,
      one_mul, map_multiset_prod]
    have : P.roots.map w = Multiset.replicate P.roots.card (w α) :=
      Multiset.eq_replicate.mpr ⟨by simp, fun b hb => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hb; exact hroot r hr⟩
    rw [this, Multiset.prod_replicate, hcard]
  have hc0E : P.coeff 0 ∈ E := by rw [hP, coeff_map]; exact Subtype.mem _
  have hn0 : P.natDegree ≠ 0 := by
    rw [hP, natDegree_map]; exact (minpoly.natDegree_pos hαi).ne'
  obtain ⟨a, m₀, hm₀, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 ℓ hℓ.one_lt.ne'
  have hpℓ : ¬ p ∣ ℓ ^ a := fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨b, hbE, hb⟩ := hdiv _ hpℓ _ hc0E
  have hwb : w (α ^ m₀) = w b := by
    refine (pow_left_inj₀ zero_le zero_le (pow_ne_zero a hℓ.ne_zero)).mp ?_
    rw [hb, hw0, hn, map_pow, ← pow_mul, mul_comm]
  have hα0' : w (α ^ m₀) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ((w.ne_zero_iff).mpr hα0)
  have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hwb; exact hα0' hwb
  set u := α ^ m₀ / b with hu
  have hu1 : w u = 1 := by rw [hu, map_div₀, hwb, div_self]; rw [← hwb]; exact hα0'
  have hbi : IsIntegral E b⁻¹ := by
    have := isIntegral_algebraMap (R := E) (A := Ω) (x := (⟨b⁻¹, inv_mem hbE⟩ : E))
    simpa using this
  have hui : IsIntegral E u := by rw [hu, div_eq_mul_inv]; exact (hαi.pow m₀).mul hbi
  set Q₀ := (minpoly E u).map (algebraMap E Ω) with hQ₀
  have hQm : Q₀.Monic := (minpoly.monic hui).map _
  have hQi : ∀ i, Q₀.coeff i ∈ E ∧ w (Q₀.coeff i) ≤ 1 := by
    intro i
    refine ⟨by rw [hQ₀, coeff_map]; exact Subtype.mem _, ?_⟩
    exact valuation_coeff_le_one_of_monic_of_roots_le_one Q₀ hQm (fun r hr => by rw [valuation_root_minpoly_eq hG hui r hr, hu1]) i
  have hQe : w (Q₀.eval (u ^ p ^ 0)) < 1 := by
    rw [pow_zero, pow_one, hQ₀, eval_map, ← aeval_def, minpoly.aeval, map_zero]; exact zero_lt_one
  obtain ⟨j, c', hc'E, hc'⟩ := exists_pow_pow_valuation_sub_lt_one E hp.one_lt hnat hnatp hres u hu1.le _ Q₀ rfl hQm hQi 0 hQe
  have hwuj : w (u ^ p ^ j) = 1 := by rw [map_pow, hu1, one_pow]
  have hwc' : w c' = 1 := by
    rw [← hwuj]; apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap, hwuj]; exact hc'
  refine ⟨m₀ * p ^ j, ?_, c' * b ^ p ^ j, mul_mem hc'E (pow_mem hbE _), ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact hm₀ h
    · exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h))
  · have hαu : α ^ m₀ = u * b := by rw [hu, div_mul_cancel₀ _ hb0]
    have he : α ^ (m₀ * p ^ j) - c' * b ^ p ^ j = (u ^ p ^ j - c') * b ^ p ^ j := by
      rw [pow_mul, hαu, mul_pow]; ring
    have hbpos : 0 < w (b ^ p ^ j) := by
      rw [map_pow]; exact pow_pos (lt_of_le_of_ne zero_le (Ne.symm ((w.ne_zero_iff).mpr hb0))) _
    rw [he, map_mul, map_mul, hwc', one_mul]
    calc w (u ^ p ^ j - c') * w (b ^ p ^ j) < 1 * w (b ^ p ^ j) :=
          mul_lt_mul_of_pos_right hc' hbpos
      _ = w (b ^ p ^ j) := one_mul _

end Desingularization.LogResolution.Henselization.PGroupGalois

end PowerApproximation

section PGroupGalois

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PGroupGalois

theorem isPGroup_of_orderOf_ne_prime {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ g : G, orderOf g ≠ ℓ) : IsPGroup p G := by
  intro g
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.one_lt.ne'
  by_cases hm1 : m = 1
  · refine ⟨a, ?_⟩
    rw [← orderOf_dvd_iff_pow_eq_one, he, hm1, mul_one]
  · obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
    have hℓp : ℓ ≠ p := by rintro rfl; exact hm hℓm
    have hdvd : ℓ ∣ orderOf g := he ▸ dvd_mul_of_dvd_right hℓm _
    exact absurd (orderOf_pow_orderOf_div hn hdvd) (h ℓ hℓ hℓp _)

theorem exists_ne_zero_primitiveRoot_pow_mul_apply_eq {F K : Type*} [Field F] [Field K] [Algebra F K] (σ : K ≃ₐ[F] K) (ℓ : ℕ)
    (hσ : σ ^ ℓ = 1) (z : K) (hz : IsPrimitiveRoot z ℓ) (hzσ : σ z = z) (hℓ : (ℓ : K) ≠ 0)
    (θ : K) (hθ : σ θ ≠ θ) : ∃ α : K, α ≠ 0 ∧ ∃ j, 0 < j ∧ j < ℓ ∧ z ^ j * σ α = α := by
  classical
  set v : ℕ → K := fun j => ∑ i ∈ Finset.range ℓ, z ^ (j * i) * (σ ^ i) θ with hv
  have heig : ∀ j, z ^ j * σ (v j) = v j := by
    intro j
    set f : ℕ → K := fun i => z ^ (j * i) * (σ ^ i) θ with hf
    have hσv : z ^ j * σ (v j) = ∑ i ∈ Finset.range ℓ, f (i + 1) := by
      simp only [hv, map_sum, map_mul, map_pow, hzσ, Finset.mul_sum, hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ' σ i, AlgEquiv.mul_apply, mul_add, mul_one, pow_add]; ring
    have hfl : f ℓ = f 0 := by
      show z ^ (j * ℓ) * (σ ^ ℓ) θ = z ^ (j * 0) * (σ ^ 0) θ
      rw [hσ, mul_zero, pow_zero, pow_zero, mul_comm j ℓ, pow_mul, hz.pow_eq_one, one_pow]
    have h1 := Finset.sum_range_succ f ℓ
    have h2 := Finset.sum_range_succ' f ℓ
    rw [hσv]
    show _ = ∑ i ∈ Finset.range ℓ, f i
    linear_combination h2.symm.trans h1 + hfl
  have hsum : ∑ j ∈ Finset.range ℓ, v j = (ℓ : K) * θ := by
    simp only [hv]
    rw [Finset.sum_comm]
    have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; exact hℓ Nat.cast_zero)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [← Finset.sum_mul]
      have hzi : z ^ i ≠ 1 := hz.pow_ne_one_of_pos_of_lt hi0
        (Finset.mem_range.mp hi)
      have hg : ∑ j ∈ Finset.range ℓ, z ^ (j * i) = 0 := by
        have hgm := geom_sum_mul (z ^ i) ℓ
        rw [← pow_mul, mul_comm i ℓ, pow_mul, hz.pow_eq_one, one_pow, sub_self] at hgm
        have := (mul_eq_zero.mp hgm).resolve_right (sub_ne_zero.mpr hzi)
        rw [← this]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← pow_mul, mul_comm]
      rw [hg, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hℓpos) h
  by_contra hno
  push Not at hno
  have hzero : ∀ j, 0 < j → j < ℓ → v j = 0 := by
    intro j hj hjl
    by_contra hne
    exact hno (v j) hne j hj hjl (heig j)
  have hv0 : v 0 = (ℓ : K) * θ := by
    rw [← hsum, Finset.sum_eq_single 0]
    · intro j hj hj0; exact hzero j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact hℓ Nat.cast_zero))) h
  have hfix := heig 0
  rw [pow_zero, one_mul, hv0, map_mul, map_natCast] at hfix
  exact hθ (mul_left_cancel₀ hℓ hfix)

end Desingularization.LogResolution.Henselization.PGroupGalois

namespace Desingularization.LogResolution.Henselization.PGroupGalois
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_natCast_le_one (hw : IsTrivialOn k Ω w) (n : ℕ) : w (n : Ω) ≤ 1 := by
  rw [← map_natCast (algebraMap k Ω)]
  by_cases h : (n : k) = 0
  · rw [h, map_zero, map_zero]; exact zero_le_one
  · rw [hw _ h]

theorem valuation_natCast_eq_one_of_not_dvd {p : ℕ} [CharP k p] (hw : IsTrivialOn k Ω w) (n : ℕ) (hn : ¬ p ∣ n) : w (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap k Ω)]
  exact hw _ (fun h => hn ((CharP.cast_eq_zero_iff k p n).mp h))

theorem valuation_algEquiv_apply_eq (E : IntermediateField k Ω) (hG : HasIsometricConjugates w E) (M : IntermediateField E Ω)
    [FiniteDimensional E M] (σ : M ≃ₐ[E] M) (x : M) : w ((σ x : M) : Ω) = w (x : Ω) := by
  have hxi : IsIntegral E (x : Ω) := (IsIntegral.of_finite E x).algebraMap (B := Ω)
  apply hG _ _ hxi
  have h1 : minpoly E (x : Ω) = minpoly E x := minpoly.algebraMap_eq (algebraMap M Ω).injective x
  rw [h1]
  have h2 : aeval ((σ x : M) : Ω) (minpoly E x) = algebraMap M Ω (aeval (σ x) (minpoly E x)) :=
    aeval_algebraMap_apply Ω (σ x) (minpoly E x)
  rw [h2, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]

theorem valuation_sub_one_eq_one_of_pow_eq_one {η : Ω} {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hwℓ : w (ℓ : Ω) = 1) (hη : η ^ ℓ = 1)
    (hη1 : η ≠ 1) : w (η - 1) = 1 := by
  have hwη : w η = 1 := (pow_eq_one_iff_of_nonneg zero_le hℓ0).mp (by rw [← map_pow, hη, map_one])
  have hle : ∀ i, w (η ^ i - 1) ≤ w (η - 1) := by
    intro i
    rw [← geom_sum_mul, map_mul]
    have : w (∑ j ∈ Finset.range i, η ^ j) ≤ 1 :=
      w.map_sum_le (fun j _ => by rw [map_pow, hwη, one_pow])
    calc _ ≤ 1 * w (η - 1) := mul_le_mul_of_nonneg_right this zero_le
      _ = _ := one_mul _
  have hgeom : ∑ i ∈ Finset.range ℓ, η ^ i = 0 := by
    have h := geom_sum_mul η ℓ
    rw [hη, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hη1)
  have hsum : (ℓ : Ω) = - ∑ i ∈ Finset.range ℓ, (η ^ i - 1) := by
    rw [Finset.sum_sub_distrib, hgeom]; simp
  have h1 : w (ℓ : Ω) ≤ w (η - 1) := by
    rw [hsum, Valuation.map_neg]; exact w.map_sum_le (fun i _ => hle i)
  have h2 : w (η - 1) ≤ 1 := by
    calc w (η - 1) ≤ max (w η) (w 1) := w.map_sub _ _
      _ = 1 := by rw [hwη, map_one, max_self]
  exact le_antisymm h2 (hwℓ ▸ h1)

theorem exists_isPrimitiveRoot_mem [IsAlgClosed Ω] (E : IntermediateField k Ω) (hG : HasIsometricConjugates w E)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hwℓ : w (ℓ : Ω) = 1) : ∃ ζ ∈ E, IsPrimitiveRoot ζ ℓ := by
  have hℓΩ : (ℓ : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hwℓ; exact zero_ne_one hwℓ
  have : NeZero (ℓ : Ω) := ⟨hℓΩ⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω ℓ
  have hwζ : w ζ = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le hℓ0).mp (by rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨c, hcE, hc⟩ := hres (X ^ ℓ - C 1) (monic_X_pow_sub_C _ hℓ0)
    (fun i => by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      refine ⟨?_, ?_⟩ <;> split_ifs <;>
        simp)
    ζ (by simp [hζ.pow_eq_one])
    (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
        eval_pow, eval_X, eval_natCast, map_natCast]
      rw [map_mul, map_pow, hwζ, one_pow, mul_one]
      simpa using hwℓ)
  have hint : IsIntegral E ζ :=
    ⟨X ^ ℓ - C 1, monic_X_pow_sub_C _ hℓ0, by simp [hζ.pow_eq_one]⟩
  set f := minpoly E ζ with hf
  have hℓE : (ℓ : E) ≠ 0 := by
    intro h; apply hℓΩ; have := congrArg (algebraMap E Ω) h; simpa using this
  have hdvd : f ∣ X ^ ℓ - C 1 := minpoly.dvd E ζ (by simp [hζ.pow_eq_one])
  have hsep : f.Separable := (separable_X_pow_sub_C (1 : E) hℓE one_ne_zero).of_dvd hdvd
  have hf0 : f ≠ 0 := minpoly.ne_zero hint
  have hall : ∀ η ∈ (f.map (algebraMap E Ω)).roots, η = ζ := by
    intro η hη
    have hη0 : aeval η f = 0 := by
      rw [mem_roots_map hf0] at hη; simpa [aeval_def] using hη
    have hηℓ : η ^ ℓ = 1 := by
      obtain ⟨q, hq⟩ := hdvd
      have := congrArg (aeval η) hq
      rw [map_mul, hη0, zero_mul] at this
      simpa [sub_eq_zero] using this
    have hc' : (c : Ω) = algebraMap E Ω ⟨c, hcE⟩ := rfl
    have hwη : w (η - c) = w (ζ - c) := by
      refine hG (ζ - c) (η - c) (hint.sub (isIntegral_algebraMap (x := (⟨c, hcE⟩ : E)))) ?_
      rw [hc', minpoly.sub_algebraMap, aeval_comp]
      simpa using hη0
    by_contra hne
    have hζ0 : ζ ≠ 0 := hζ.ne_zero hℓ0
    have hu : (η * ζ⁻¹) ^ ℓ = 1 := by rw [mul_pow, inv_pow, hηℓ, hζ.pow_eq_one, inv_one, one_mul]
    have hu1 : η * ζ⁻¹ ≠ 1 := by
      intro h; apply hne; rw [mul_inv_eq_one₀ hζ0] at h; exact h
    have h1 := valuation_sub_one_eq_one_of_pow_eq_one hℓ0 hwℓ hu hu1
    have heq : η - ζ = ζ * (η * ζ⁻¹ - 1) := by field_simp
    have hw1 : w (η - ζ) = 1 := by rw [heq, map_mul, hwζ, h1, one_mul]
    have hlt : w (η - ζ) < 1 := by
      have : η - ζ = (η - c) - (ζ - c) := by ring
      rw [this]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (hwη ▸ hc) hc)
    exact absurd hw1 hlt.ne
  classical
  have hcard : (f.map (algebraMap E Ω)).roots.card = f.natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective f (algebraMap E Ω).injective
  have hnd := nodup_roots (hsep.map (f := algebraMap E Ω))
  have hcount : Multiset.count ζ (f.map (algebraMap E Ω)).roots =
      (f.map (algebraMap E Ω)).roots.card := Multiset.count_eq_card.mpr (fun η hη => (hall η hη).symm)
  have hle : f.natDegree ≤ 1 := by
    rw [← hcard, ← hcount]; exact (Multiset.nodup_iff_count_le_one.mp hnd) ζ
  have hpos := minpoly.natDegree_pos hint
  have hdeg : f.degree = 1 := by
    rw [degree_eq_natDegree hf0, show f.natDegree = 1 from le_antisymm hle hpos]; rfl
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one E ζ hdeg
  exact ⟨ζ, hy ▸ y.2, hζ⟩

theorem isPGroup_algEquiv [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] {p : ℕ} [hpf : Fact p.Prime] [CharP k p]
    (hw : IsTrivialOn k Ω w) (E : IntermediateField k Ω) (hG : HasIsometricConjugates w E)
    (hdiv : ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (M : IntermediateField E Ω) [FiniteDimensional E M] : IsPGroup p (M ≃ₐ[E] M) := by
  have hp := hpf.out
  refine isPGroup_of_orderOf_ne_prime hp fun ℓ hℓ hℓp σ hσ => ?_
  have hwℓ : w (ℓ : Ω) = 1 := valuation_natCast_eq_one_of_not_dvd hw ℓ (fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm)
  have hℓΩ : (ℓ : Ω) ≠ 0 := by intro h; rw [h, map_zero] at hwℓ; exact zero_ne_one hwℓ
  obtain ⟨ζ, hζE, hζ⟩ := exists_isPrimitiveRoot_mem E hG hres hℓ.ne_zero hwℓ
  have hζ' : IsPrimitiveRoot (⟨ζ, hζE⟩ : E) ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap E Ω) hζ (algebraMap E Ω).injective
  set z : M := algebraMap E M ⟨ζ, hζE⟩ with hz
  have hzσ : σ z = z := σ.commutes _
  have hzp : IsPrimitiveRoot z ℓ := hζ'.map_of_injective (algebraMap E M).injective
  have hℓM : (ℓ : M) ≠ 0 := by
    intro h; apply hℓΩ; have := congrArg (algebraMap M Ω) h; simpa using this
  have hσ1 : σ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hσ; exact hℓ.one_lt.ne hσ
  obtain ⟨θ, hθ⟩ : ∃ θ, σ θ ≠ θ := by
    by_contra h; push Not at h; exact hσ1 (AlgEquiv.ext h)
  obtain ⟨α, hα0, j, hj0, hjℓ, hαe⟩ :=
    exists_ne_zero_primitiveRoot_pow_mul_apply_eq σ ℓ (hσ ▸ pow_orderOf_eq_one σ) z hzp hzσ hℓM θ hθ
  have hαi : IsIntegral E (α : Ω) := (IsIntegral.of_finite E α).algebraMap (B := Ω)
  have hα0' : (α : Ω) ≠ 0 := by simpa using hα0
  obtain ⟨m, hmℓ, c, hcE, hc⟩ := exists_pow_valuation_sub_lt_of_isIntegral E hG hp (valuation_natCast_le_one hw) (valuation_natCast_eq_one_of_not_dvd hw) hres hdiv hℓ hℓp
    (α : Ω) hαi hα0'
  set β : M := α ^ m with hβ
  have hβe : z ^ (j * m) * σ β = β := by
    rw [hβ, map_pow, pow_mul, ← mul_pow, hαe]
  set cM : M := algebraMap E M ⟨c, hcE⟩ with hcM
  have hcMΩ : (cM : Ω) = c := rfl
  have hσc : σ cM = cM := σ.commutes _
  have hβc : w ((β : Ω) - c) < w c := by rw [hβ]; push_cast; exact hc
  have hσβc : w (((σ β : M) : Ω) - c) < w c := by
    have := valuation_algEquiv_apply_eq E hG M σ (β - cM)
    rw [map_sub, hσc] at this
    push_cast at this
    rw [hcMΩ] at this
    rw [this]; exact hβc
  have hwβ : w (β : Ω) = w c := Valuation.map_eq_of_sub_lt _ hβc
  have hwσβ : w ((σ β : M) : Ω) = w c := by rw [valuation_algEquiv_apply_eq E hG M σ β, hwβ]
  have hc0 : 0 < w c := lt_of_le_of_lt zero_le hβc
  have hdiff : w (((z : Ω) ^ (j * m) - 1) * ((σ β : M) : Ω)) < w c := by
    have : ((z : Ω) ^ (j * m) - 1) * ((σ β : M) : Ω) = ((β : Ω) - c) - (((σ β : M) : Ω) - c) := by
      have h := congrArg (fun x : M => (x : Ω)) hβe
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at h
      rw [← h]; ring
    rw [this]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hβc hσβc)
  rw [map_mul, hwσβ] at hdiff
  have hlt : w ((z : Ω) ^ (j * m) - 1) < 1 := by
    by_contra h; push Not at h
    exact absurd hdiff (not_lt.mpr (le_mul_of_one_le_left zero_le h))
  have hzΩ : (z : Ω) = ζ := rfl
  have hne : ζ ^ (j * m) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    rw [hζ.pow_eq_one_iff_dvd] at h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact absurd (Nat.le_of_dvd hj0 h) (not_le.mpr hjℓ)
    · exact hmℓ h
  have := valuation_sub_one_eq_one_of_pow_eq_one hℓ.ne_zero hwℓ
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (sub_ne_zero.mp hne)
  rw [hzΩ, this] at hlt
  exact lt_irrefl _ hlt

end Desingularization.LogResolution.Henselization.PGroupGalois

end PGroupGalois

section CyclicQuotientGenerator

namespace Desingularization.LogResolution.Henselization.PGroupGalois

theorem exists_generator_of_surjective_of_ker_isCoatom {G Q : Type*} [Group G] [Group Q] [Finite G] {p : ℕ} [hpf : Fact p.Prime]
    (hPG : IsPGroup p G) (ρ : G →* Q) (hsurj : Function.Surjective ρ) (N : Subgroup G)
    (hN : IsCoatom N) (hker : ρ.ker = N) :
    ∃ τ : Q, orderOf τ = p ∧ ∀ σ : Q, ∃ n, n < p ∧ τ ^ n = σ := by
  haveI : Finite Q := Finite.of_surjective ρ hsurj
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra h; push Not at h; exact hN.1 (eq_top_iff.mpr fun x _ => h x)
  have hρg : ρ g ≠ 1 := by
    intro h; exact hg (hker ▸ (MonoidHom.mem_ker.mpr h))
  have hPQ : IsPGroup p Q := hPG.of_surjective ρ hsurj
  have hd : p ∣ orderOf (ρ g) := hPQ.dvd_orderOf hρg
  set τ := ρ g ^ (orderOf (ρ g) / p) with hτ
  have hτo : orderOf τ = p := orderOf_pow_orderOf_div (orderOf_pos _).ne' hd
  have hτ1 : τ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hτo; exact hpf.out.one_lt.ne hτo
  have hall : ∀ σ : Q, σ ∈ Subgroup.zpowers τ := by
    have hle : N ≤ (Subgroup.zpowers τ).comap ρ := hker ▸ MonoidHom.ker_le_comap ρ _
    have hne : N ≠ (Subgroup.zpowers τ).comap ρ := by
      intro h
      obtain ⟨g', hg'⟩ := hsurj τ
      have : g' ∈ N := by rw [h, Subgroup.mem_comap, hg']; exact Subgroup.mem_zpowers τ
      rw [← hker, MonoidHom.mem_ker, hg'] at this
      exact hτ1 this
    have htop := hN.2 _ (lt_of_le_of_ne hle hne)
    intro σ
    obtain ⟨g'', rfl⟩ := hsurj σ
    have : g'' ∈ (Subgroup.zpowers τ).comap ρ := htop ▸ Subgroup.mem_top g''
    exact this
  refine ⟨τ, hτo, fun σ => ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hall σ)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
  have hnn : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ hp0.ne'
  refine ⟨(i % (p : ℤ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos i hp0
    omega
  · rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg hnn, ← hτo, zpow_mod_orderOf]

theorem sum_mul_sub_sum_mul_succ_eq_sum {R : Type*} [CommRing R] (q : ℕ) (hq : (q : R) + 1 = 0) (g : ℕ → R)
    (hg : g (q + 1) = g 0) :
    ∑ i ∈ Finset.range (q + 1), (i : R) * g i - ∑ i ∈ Finset.range (q + 1), (i : R) * g (i + 1) =
      ∑ i ∈ Finset.range (q + 1), g i := by
  rw [Finset.sum_range_succ' (fun i => (i : R) * g i),
    Finset.sum_range_succ (fun i => (i : R) * g (i + 1)),
    Finset.sum_range_succ' g, hg]
  have h : ∑ i ∈ Finset.range q, ((i + 1 : ℕ) : R) * g (i + 1) =
      ∑ i ∈ Finset.range q, (i : R) * g (i + 1) + ∑ i ∈ Finset.range q, g (i + 1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
  simp only [Nat.cast_zero, zero_mul, add_zero]
  linear_combination h - g 0 * hq

theorem exists_apply_eq_add_one_of_sum_pow_apply_eq_one {F K : Type*} [Field F] [Field K] [Algebra F K] {p : ℕ} [hpf : Fact p.Prime]
    [CharP K p] (τ : K ≃ₐ[F] K) (hτ : τ ^ p = 1) (θ : K)
    (hsum : ∑ n ∈ Finset.range p, (τ ^ n) θ = 1) :
    ∃ y : K, τ y = y + 1 ∧ τ (y ^ p - y) = y ^ p - y := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hpf.out.pos; omega⟩
  have hqc : (q : K) + 1 = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hq] at this; push_cast at this; exact this
  set g : ℕ → K := fun n => (τ ^ n) θ with hg
  have hgp : g (q + 1) = g 0 := by
    simp only [hg]; rw [← hq, hτ, pow_zero]
  set S : K := ∑ i ∈ Finset.range p, (i : K) * g i with hS
  have hτS : τ S = ∑ i ∈ Finset.range p, (i : K) * g (i + 1) := by
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_natCast]
    simp only [hg]; rw [pow_succ', AlgEquiv.mul_apply]
  have hdiff : S - τ S = 1 := by
    have key := sum_mul_sub_sum_mul_succ_eq_sum q hqc g hgp
    rw [← hq] at key
    rw [hτS, hS, key]; exact hsum
  refine ⟨-S, ?_, ?_⟩
  · rw [map_neg]; linear_combination hdiff
  · have h1 : τ (-S) = -S + 1 := by rw [map_neg]; linear_combination hdiff
    rw [map_sub, map_pow, h1, add_pow_char, one_pow]; ring

end Desingularization.LogResolution.Henselization.PGroupGalois

end CyclicQuotientGenerator

section ArtinSchreierSubextension

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.PGroupGalois

set_option maxHeartbeats 1600000 in
theorem containsArtinSchreierExtension_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [hpf : Fact p.Prime] [CharP k p]
    (hw : IsTrivialOn k Ω w) : LocalMonomialization.ContainsArtinSchreierExtension k Ω w p := by
  intro E L hG hEL hsep hne hdiv hres
  have hp := hpf.out
  obtain ⟨a, haL, haE⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hEL hne)
  have has : IsSeparable E a := hsep a haL
  have hai : IsIntegral E a := has.isIntegral
  set f := minpoly E a with hf
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField E Ω, M = IntermediateField.adjoin E (f.rootSet Ω) :=
    ⟨_, rfl⟩
  haveI hspl : IsSplittingField E M f := by
    rw [hM]; exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional E M := IsSplittingField.finiteDimensional M f
  haveI : IsGalois E M := IsGalois.of_separable_splitting_field (p := f) has
  have haM : a ∈ M := hM ▸ IntermediateField.subset_adjoin _ _
    ((mem_rootSet).mpr ⟨minpoly.ne_zero hai, minpoly.aeval E a⟩)
  set a' : M := ⟨a, haM⟩ with ha'
  obtain ⟨K, hK⟩ : ∃ K : IntermediateField E M, K = IntermediateField.adjoin E {a'} := ⟨_, rfl⟩
  have hPG : IsPGroup p (M ≃ₐ[E] M) := isPGroup_algEquiv hw E hG hdiv hres M
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (M ≃ₐ[E] M), H = K.fixingSubgroup := ⟨_, rfl⟩
  have hHtop : H ≠ ⊤ := by
    intro h
    have hKb : K = ⊥ := by
      rw [← IsGalois.fixedField_fixingSubgroup K, ← hH, h, IsGalois.fixedField_top]
    have : a' ∈ (⊥ : IntermediateField E M) := hKb ▸ hK ▸ IntermediateField.mem_adjoin_simple_self E a'
    obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp this
    apply haE
    have : (a : Ω) = ((algebraMap E M e : M) : Ω) := by rw [he]
    rw [this]; exact e.2
  have hKL : ∀ x : M, x ∈ IntermediateField.fixedField H → (x : Ω) ∈ L := by
    intro x hx
    rw [hH, IsGalois.fixedField_fixingSubgroup] at hx
    have hmap : (x : Ω) ∈ K.map M.val := by
      rw [← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, hx, rfl⟩
    rw [hK, IntermediateField.adjoin_map, Set.image_singleton] at hmap
    have hle : IntermediateField.adjoin E {M.val a'} ≤ IntermediateField.extendScalars hEL :=
      IntermediateField.adjoin_simple_le_iff.mpr (by
        rw [IntermediateField.mem_extendScalars]; exact haL)
    have := hle hmap
    rwa [IntermediateField.mem_extendScalars] at this
  obtain ⟨N, hNc, hHN⟩ := (eq_top_or_exists_le_coatom H).resolve_left hHtop
  haveI hNn : N.Normal := Subgroup.NormalizerCondition.normal_of_coatom N (Group.normalizerCondition_of_isNilpotent (h := hPG.isNilpotent)) hNc
  set F₀ : IntermediateField E M := IntermediateField.fixedField N with hF₀
  have hker : (AlgEquiv.restrictNormalHom F₀ : (M ≃ₐ[E] M) →* _).ker = N := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  obtain ⟨τ, hτo, hτall⟩ := exists_generator_of_surjective_of_ker_isCoatom hPG (AlgEquiv.restrictNormalHom F₀)
    (AlgEquiv.restrictNormalHom_surjective M) N hNc hker
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  haveI : CharP F₀ p := charP_of_injective_algebraMap (algebraMap E F₀).injective p
  obtain ⟨θ, hθ⟩ := Algebra.trace_surjective E F₀ 1
  have hsum1 : ∑ n ∈ Finset.range p, (τ ^ n) θ = 1 := by
    have h := trace_eq_sum_automorphisms (K := E) (L := F₀) θ
    rw [hθ, map_one] at h
    rw [h]
    refine Finset.sum_nbij (fun n => τ ^ n) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy hxy
      exact pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (hτo ▸ Finset.mem_range.mp hx))
        (Set.mem_Iio.mpr (hτo ▸ Finset.mem_range.mp hy)) hxy
    · intro σ _
      obtain ⟨n, hn, hσ⟩ := hτall σ
      exact ⟨n, by simpa using hn, hσ⟩
  have hτp : τ ^ p = 1 := hτo ▸ pow_orderOf_eq_one τ
  obtain ⟨y, hτy, hτz⟩ := exists_apply_eq_add_one_of_sum_pow_apply_eq_one τ hτp θ hsum1
  obtain ⟨z, hz⟩ : ∃ z : F₀, z = y ^ p - y := ⟨_, rfl⟩
  rw [← hz] at hτz
  have hpowz : ∀ n : ℕ, (τ ^ n) z = z := by
    intro n
    induction n with
    | zero => rw [pow_zero, AlgEquiv.one_apply]
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτz]
  have hzbot : z ∈ (⊥ : IntermediateField E F₀) := by
    refine (IsGalois.mem_bot_iff_fixed z).mpr fun σ => ?_
    obtain ⟨n, -, hn⟩ := hτall σ
    rw [← hn]; exact hpowz n
  obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hzbot
  have coeE : ∀ e : E, (((algebraMap E F₀ e : F₀) : M) : Ω) = (e : Ω) := by
    intro e
    rw [IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply,
      IntermediateField.algebraMap_apply]
  refine ⟨((y : M) : Ω), ?_, ?_, ?_⟩
  · have hyH : (y : M) ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact (IntermediateField.mem_fixedField_iff _ _).mp y.2 σ (hHN hσ)
    exact hKL _ hyH
  · intro hyE
    have hye : y = algebraMap E F₀ ⟨_, hyE⟩ := by
      apply Subtype.ext; apply Subtype.ext; rw [coeE]
    have h1 := hτy
    rw [hye, AlgEquiv.commutes] at h1
    have : (1 : F₀) = 0 := by linear_combination -h1
    exact one_ne_zero this
  · have hzΩ : (((z : F₀) : M) : Ω) = (e : Ω) := by rw [← he, coeE]
    have : ((y : M) : Ω) ^ p - ((y : M) : Ω) = (((z : F₀) : M) : Ω) := by
      rw [hz]; norm_cast
    rw [this, hzΩ]; exact e.2

end Desingularization.LogResolution.Henselization

end ArtinSchreierSubextension
