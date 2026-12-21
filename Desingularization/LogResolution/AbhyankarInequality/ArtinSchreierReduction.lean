module

public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

section ArtinSchreierImage

open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem eq_of_pow_pow_eq {j : ℕ} {a b : C} (h : a ^ p ^ j = b ^ p ^ j) : a = b := by
  have : (a - b) ^ p ^ j = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp this)

variable (p) in
noncomputable def pPowRoot (j : ℕ) (x : C) : C :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_pow (j : ℕ) (x : C) : pPowRoot p j x ^ p ^ j = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos j))

theorem pPowRoot_add (j : ℕ) (x y : C) : pPowRoot p j (x + y) = pPowRoot p j x + pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, add_pow_char_pow, pPowRoot_pow, pPowRoot_pow])

theorem pPowRoot_zero (j : ℕ) : pPowRoot p j (0 : C) = 0 :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, zero_pow (pow_ne_zero _ hp.out.ne_zero)])

theorem pPowRoot_sub (j : ℕ) (x y : C) : pPowRoot p j (x - y) = pPowRoot p j x - pPowRoot p j y :=
  eq_of_pow_pow_eq (by rw [pPowRoot_pow, sub_pow_char_pow, pPowRoot_pow, pPowRoot_pow])

theorem pPowRoot_succ_pow_char (j : ℕ) (x : C) : pPowRoot p (j + 1) (x ^ p) = pPowRoot p j x :=
  eq_of_pow_pow_eq (j := j + 1) (by rw [pPowRoot_pow, pow_succ, pow_mul, pPowRoot_pow])

variable (p) in
noncomputable def artinSchreierImage (C : Type u) [Field C] [CharP C p] : AddSubgroup C[X] :=
  ((frobenius C[X] p : C[X] →+* C[X]).toAddMonoidHom - AddMonoidHom.id C[X]).range

theorem mem_artinSchreierImage_iff {Q : C[X]} : Q ∈ artinSchreierImage p C ↔ ∃ R : C[X], R ^ p - R = Q := by
  simp [artinSchreierImage, frobenius_def]

theorem pow_sub_self_mem_artinSchreierImage (R : C[X]) : R ^ p - R ∈ artinSchreierImage p C := mem_artinSchreierImage_iff.mpr ⟨R, rfl⟩

theorem C_mem_artinSchreierImage (a : C) : Polynomial.C a ∈ artinSchreierImage p C := by
  have hdeg : degree (X ^ p - X - Polynomial.C a : C[X]) ≠ 0 := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    · exact_mod_cast hp.out.ne_zero
    · calc degree (X + Polynomial.C a) ≤ 1 := by
            refine (degree_add_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by norm_num)))
        _ < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  exact mem_artinSchreierImage_iff.mpr ⟨Polynomial.C x, by rw [← C_pow, ← C_sub, hx]⟩

theorem monomial_sub_monomial_mem_artinSchreierImage (i : ℕ) : ∀ (j : ℕ) (b : C), monomial (i * p ^ j) (b ^ p ^ j) - monomial i b ∈ artinSchreierImage p C := by
  intro j
  induction j with
  | zero => intro b; simp
  | succ j ih =>
    intro b
    have h1 : monomial (i * p ^ (j + 1)) (b ^ p ^ (j + 1)) = (monomial (i * p ^ j) (b ^ p ^ j)) ^ p := by
      rw [monomial_pow, pow_succ, ← mul_assoc, pow_mul]
    have := add_mem (pow_sub_self_mem_artinSchreierImage (p := p) (monomial (i * p ^ j) (b ^ p ^ j))) (ih b)
    rw [h1]; convert this using 1; abel

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

end ArtinSchreierImage

section ArtinSchreierReducedForm

open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

variable (p) in
noncomputable def rootSumCoeff (N i : ℕ) (S : C[X]) : C :=
  ∑ j ∈ Finset.range (N + 1), pPowRoot p j (S.coeff (i * p ^ j))

variable (p) in
open Classical in
noncomputable def reducedCoeff (N i : ℕ) (S : C[X]) : C := if p ∣ i ∨ N < i then 0 else rootSumCoeff p N i S

variable (p) in
noncomputable def artinSchreierReducedForm (N : ℕ) (S : C[X]) : C[X] :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i S) * X ^ i

theorem rootSumCoeff_add (N i : ℕ) (S T : C[X]) : rootSumCoeff p N i (S + T) = rootSumCoeff p N i S + rootSumCoeff p N i T := by
  simp [rootSumCoeff, coeff_add, pPowRoot_add, Finset.sum_add_distrib]

theorem rootSumCoeff_sub (N i : ℕ) (S T : C[X]) : rootSumCoeff p N i (S - T) = rootSumCoeff p N i S - rootSumCoeff p N i T := by
  simp [rootSumCoeff, coeff_sub, pPowRoot_sub, Finset.sum_sub_distrib]

theorem reducedCoeff_add (N i : ℕ) (S T : C[X]) : reducedCoeff p N i (S + T) = reducedCoeff p N i S + reducedCoeff p N i T := by
  unfold reducedCoeff; split_ifs <;> simp [rootSumCoeff_add]

theorem artinSchreierReducedForm_add (N : ℕ) (S T : C[X]) : artinSchreierReducedForm p N (S + T) = artinSchreierReducedForm p N S + artinSchreierReducedForm p N T := by
  simp only [artinSchreierReducedForm, ← Finset.sum_add_distrib, reducedCoeff_add, C_add, add_mul]

variable (p) in
noncomputable def artinSchreierReducedFormHom (N : ℕ) : C[X] →+ C[X] := AddMonoidHom.mk' (artinSchreierReducedForm p N) (artinSchreierReducedForm_add N)

theorem eq_and_eq_of_mul_pow_eq {i i' j j' : ℕ} (hi : ¬ p ∣ i) (hi' : ¬ p ∣ i') (h : i * p ^ j = i' * p ^ j') :
    i = i' ∧ j = j' := by
  have h0 : i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero p)
  have h0' : i' ≠ 0 := fun h0 => hi' (h0 ▸ dvd_zero p)
  have hpp : ∀ j, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.out.ne_zero
  have hv := congrArg (padicValNat p) h
  rw [padicValNat.mul h0 (hpp j), padicValNat.mul h0' (hpp j'), padicValNat.prime_pow,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hi, padicValNat.eq_zero_of_not_dvd hi'] at hv
  simp only [zero_add] at hv
  subst hv
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hpp j)) h, rfl⟩

theorem artinSchreierReducedForm_C (N : ℕ) (a : C) : artinSchreierReducedForm p N (Polynomial.C a) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold reducedCoeff; split_ifs with h
  · simp
  · have hi : i ≠ 0 := fun h0 => h (Or.inl (h0 ▸ dvd_zero p))
    have : rootSumCoeff p N i (Polynomial.C a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C, if_neg (mul_ne_zero hi (pow_ne_zero _ hp.out.ne_zero)), pPowRoot_zero]
    simp [this]

theorem artinSchreierReducedForm_monomial {N i₀ j₀ : ℕ} (hi₀ : ¬ p ∣ i₀) (hN : i₀ * p ^ j₀ ≤ N) (a : C) :
    artinSchreierReducedForm p N (monomial (i₀ * p ^ j₀) a) = monomial i₀ (pPowRoot p j₀ a) := by
  have hi0 : i₀ ≠ 0 := fun h0 => hi₀ (h0 ▸ dvd_zero p)
  have hle : i₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
  have hj : j₀ < N + 1 := by
    have h1 : j₀ < p ^ j₀ := Nat.lt_pow_self hp.out.one_lt
    have h2 : p ^ j₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi0)
    omega
  unfold artinSchreierReducedForm
  rw [Finset.sum_eq_single i₀]
  · have : reducedCoeff p N i₀ (monomial (i₀ * p ^ j₀) a) = pPowRoot p j₀ a := by
      unfold reducedCoeff; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hi₀, by omega⟩)]
      unfold rootSumCoeff
      rw [Finset.sum_eq_single j₀]
      · rw [coeff_monomial, if_pos rfl]
      · intro j _ hj'
        rw [coeff_monomial, if_neg, pPowRoot_zero]
        intro h
        exact hj' ((Nat.pow_right_injective hp.out.two_le)
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi0) h)).symm
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [this, C_mul_X_pow_eq_monomial]
  · intro i _ hne
    have : reducedCoeff p N i (monomial (i₀ * p ^ j₀) a) = 0 := by
      unfold reducedCoeff; split_ifs with h
      · rfl
      · rw [not_or] at h
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_monomial, if_neg, pPowRoot_zero]
        intro h'
        exact hne (eq_and_eq_of_mul_pow_eq hi₀ h.1 h').1.symm
    rw [this, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem sub_artinSchreierReducedForm_mem_artinSchreierImage (N : ℕ) (S : C[X]) (hS : S.natDegree ≤ N) : S - artinSchreierReducedForm p N S ∈ artinSchreierImage p C := by
  have hsum := as_sum_range' S (N + 1) (by omega)
  have hPhi : artinSchreierReducedForm p N S = ∑ n ∈ Finset.range (N + 1), artinSchreierReducedForm p N (monomial n (S.coeff n)) := by
    conv_lhs => rw [hsum]
    exact map_sum (artinSchreierReducedFormHom p N) _ _
  rw [hPhi]
  nth_rw 1 [hsum]
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun n hn => ?_
  have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
  by_cases h0 : n = 0
  · subst h0
    rw [monomial_zero_left, artinSchreierReducedForm_C, sub_zero]
    exact C_mem_artinSchreierImage _
  · obtain ⟨e, n', hn'', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
    rw [mul_comm (p ^ e) n'] at hn' ⊢
    rw [artinSchreierReducedForm_monomial hn'' hn']
    have := monomial_sub_monomial_mem_artinSchreierImage (p := p) n' e (pPowRoot p e (S.coeff (n' * p ^ e)))
    rwa [pPowRoot_pow] at this

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

end ArtinSchreierReducedForm

section ArtinSchreierReduction

open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem coeff_one_pow_eq_zero (S : C[X]) : (S ^ p).coeff 1 = 0 := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand hp.out.pos, if_neg hp.out.not_dvd_one, map_zero]

theorem coeff_pow_char_pow_succ (S : C[X]) (j : ℕ) : (S ^ p).coeff (p ^ (j + 1)) = S.coeff (p ^ j) ^ p := by
  rw [← map_frobenius_expand p, coeff_map, pow_succ, coeff_expand_mul hp.out.pos, frobenius_def]

theorem rootSumCoeff_one_pow_char (N : ℕ) (S : C[X]) (hS : S.coeff (p ^ N) = 0) : rootSumCoeff p N 1 (S ^ p) = rootSumCoeff p N 1 S := by
  unfold rootSumCoeff
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [one_mul, pow_zero, coeff_one_pow_eq_zero, pPowRoot_zero, add_zero, hS, coeff_pow_char_pow_succ, pPowRoot_succ_pow_char]

theorem natDegree_le_of_natDegree_pow_sub_self_le {N : ℕ} (R : C[X]) (h : (R ^ p - R).natDegree ≤ N) : R.natDegree ≤ N := by
  by_cases h0 : R.natDegree = 0
  · omega
  · have hR : R ≠ 0 := by rintro rfl; simp at h0
    have hpow : (R ^ p).natDegree = p * R.natDegree :=
      natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hR))
    have hlt : R.natDegree < (R ^ p).natDegree := by
      rw [hpow]; have := hp.out.two_le; nlinarith [Nat.pos_of_ne_zero h0]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt] at h
    omega

theorem exists_eq_sum_reducedCoeff_add_pow_sub_self (N : ℕ) (P : C[X]) (hP : P.natDegree ≤ N) (c : C) : ∃ R : C[X],
    P = (∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i (taylor c P)) * (X - Polynomial.C c) ^ i)
      + R ^ p - R := by
  obtain ⟨R, hR⟩ := mem_artinSchreierImage_iff.mp (sub_artinSchreierReducedForm_mem_artinSchreierImage (p := p) N (taylor c P) (by rwa [natDegree_taylor]))
  have hback : ∀ Q : C[X], (taylor c Q).comp (X - Polynomial.C c) = Q := by
    intro Q
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hQ : (artinSchreierReducedForm p N (taylor c P)).comp (X - Polynomial.C c) =
      ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i (taylor c P)) * (X - Polynomial.C c) ^ i := by
    simp only [artinSchreierReducedForm, sum_comp, mul_comp, C_comp, X_pow_comp]
  refine ⟨R.comp (X - Polynomial.C c), ?_⟩
  have h2 : taylor c P = artinSchreierReducedForm p N (taylor c P) + (R ^ p - R) := by rw [hR]; abel
  have h3 := congrArg (fun Q => Q.comp (X - Polynomial.C c)) h2
  simp only [hback, add_comp, sub_comp, pow_comp, hQ] at h3
  rw [add_sub_assoc]; exact h3

theorem natDegree_sum_C_mul_X_sub_C_pow_le (N : ℕ) (b : ℕ → C) (c : C) :
    (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i) * (X - Polynomial.C c) ^ i).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

theorem artinSchreierReduction_of_prime (p : ℕ) [hp : Fact p.Prime] : ArtinSchreierReduction.{u} p := by
  intro C _ _ _ P
  classical
  set N := P.natDegree + 1 with hN
  have hPN : P.natDegree ≤ N := by omega
  refine ⟨N, N, fun i c => reducedCoeff p N i (taylor c P),
    fun i => if p ∣ i ∨ N < i then 0 else
      ∑ j ∈ Finset.range (N + 1), (hasseDeriv (i * p ^ j) P) ^ (p ^ (N - j)), ?_, ?_, ?_, ?_⟩
  · intro i c
    simp only [reducedCoeff]
    split_ifs with h
    · simp [hp.out.ne_zero]
    · unfold rootSumCoeff
      rw [sum_pow_char_pow, eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e := pPowRoot_pow (p := p) j ((taylor c P).coeff (i * p ^ j))
      rw [eval_pow, ← taylor_coeff]
      conv_rhs => rw [← e]
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hjN]
  · intro i c h
    simp only [reducedCoeff, if_pos h]
  · intro c
    exact exists_eq_sum_reducedCoeff_add_pow_sub_self N P hPN c
  · intro c c'
    obtain ⟨R, hR⟩ := exists_eq_sum_reducedCoeff_add_pow_sub_self (p := p) N P hPN c
    set Q := ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i (taylor c P)) * (X - Polynomial.C c) ^ i
      with hQ
    refine ⟨fun j => pPowRoot p j ((taylor c' Q).coeff (p ^ j)), ?_, fun j => by rw [pPowRoot_pow, taylor_coeff]⟩
    have hRdeg : R.natDegree ≤ N := by
      refine natDegree_le_of_natDegree_pow_sub_self_le R ?_
      have : R ^ p - R = P - Q := by rw [hR]; abel
      rw [this]
      exact (natDegree_sub_le _ _).trans (max_le hPN (natDegree_sum_C_mul_X_sub_C_pow_le N _ c))
    have hcoeff : (taylor c' R).coeff (p ^ N) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_taylor]
      exact lt_of_le_of_lt hRdeg (Nat.lt_pow_self hp.out.one_lt)
    have htay : taylor c' P = taylor c' Q + (taylor c' R) ^ p - taylor c' R := by
      conv_lhs => rw [hR]
      rw [map_sub, map_add, taylor_pow]
    have hb : reducedCoeff p N 1 (taylor c' P) = rootSumCoeff p N 1 (taylor c' P) := by
      simp only [reducedCoeff]; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hp.out.not_dvd_one, by omega⟩)]
    show reducedCoeff p N 1 (taylor c' P) = _
    rw [hb, htay, rootSumCoeff_sub, rootSumCoeff_add, rootSumCoeff_one_pow_char N _ hcoeff, add_sub_cancel_right]
    simp only [rootSumCoeff, one_mul]

end Desingularization.LogResolution.Henselization

end ArtinSchreierReduction
