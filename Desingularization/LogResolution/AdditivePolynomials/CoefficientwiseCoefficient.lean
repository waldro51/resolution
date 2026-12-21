module

public import Desingularization.LogResolution.AdditivePolynomials.DerivationKernel
public import Desingularization.LogResolution.AdditivePolynomials.PowerCombinationApproximation
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

section BinomialPrimePower

namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Polynomial

theorem choose_mul_prime_pow_add_modEq_one (p : ℕ) [hp : Fact p.Prime] : ∀ (N a r : ℕ), r < p ^ N →
    (a * p ^ N + r).choose r ≡ 1 [MOD p]
  | 0, a, r, hr => by
    have : r = 0 := by simpa using hr
    subst this; simp [Nat.ModEq]
  | N + 1, a, r, hr => by
    have hp0 : 0 < p := hp.out.pos
    have e1 : (a * p ^ (N + 1) + r) % p = r % p := by
      rw [pow_succ, ← mul_assoc, add_comm, Nat.add_mul_mod_self_right]
    have e2 : (a * p ^ (N + 1) + r) / p = a * p ^ N + r / p := by
      rw [pow_succ, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ hp0, add_comm]
    have hr' : r / p < p ^ N := by
      rw [Nat.div_lt_iff_lt_mul hp0]; rwa [← pow_succ]
    have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a * p ^ (N + 1) + r) (k := r)
    rw [e1, e2, Nat.choose_self, one_mul] at this
    exact this.trans (choose_mul_prime_pow_add_modEq_one p N a (r / p) hr')

theorem cast_choose_mul_prime_pow_add_eq_one {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (N a r : ℕ)
    (hr : r < p ^ N) : (((a * p ^ N + r).choose r : ℕ) : R) = 1 := by
  have h := choose_mul_prime_pow_add_modEq_one p N a r hr
  rw [← Nat.cast_one, (CharP.natCast_eq_natCast R p)]
  exact h

section
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

theorem sum_filter_range_choose_mul_X_pow_mul_neg_add_pow (N : ℕ) (b : R) (k : ℕ) :
    ∑ n ∈ (Finset.range (p ^ N)).filter (· ≤ k),
        C ((k.choose n : ℕ) : R) * X ^ (k - n) * (-(C b + X)) ^ n =
      X ^ (p ^ N * (k / p ^ N)) * C ((-b) ^ (k % p ^ N)) := by
  classical
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos N
  set β : R[X] := -(C b + X)
  set F : (R[X])[X] := (C (X : R[X]) + X) ^ k
  have hF1 : ∀ n, F.coeff n = if n ≤ k then ((k.choose n : ℕ) : R[X]) * X ^ (k - n) else 0 := by
    intro n
    have : F = ∑ m ∈ Finset.range (k + 1), C (((k.choose m : ℕ) : R[X]) * X ^ (k - m)) * X ^ m := by
      simp only [F]
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [C_mul, ← C_pow, map_natCast]; ring
    rw [this, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hn; simp at hn; omega
    · refine Finset.sum_eq_zero fun m hm => ?_
      simp at hm
      have : n ≠ m := by omega
      simp [this]
  set G : (R[X])[X] := (C (X : R[X]) + X) ^ (k % q)
  have hF2 : F = (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) * G := by
    simp only [F, G]
    conv_lhs => rw [← Nat.div_add_mod k q]
    rw [pow_add, pow_mul, add_pow_char_pow, C_pow]
  obtain ⟨H, hH⟩ : (X : (R[X])[X]) ^ q ∣ (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) - C ((X : R[X]) ^ q) ^ (k / q) := by
    have := sub_dvd_pow_sub_pow (C ((X : R[X]) ^ q) + X ^ q) (C ((X : R[X]) ^ q)) (k / q)
    rwa [add_sub_cancel_left] at this
  have hFc : ∀ n < q, F.coeff n = X ^ (q * (k / q)) * G.coeff n := by
    intro n hn
    have hA : (C ((X : R[X]) ^ q) + X ^ q) ^ (k / q) = X ^ q * H + C ((X : R[X]) ^ (q * (k / q))) := by
      rw [sub_eq_iff_eq_add.1 hH, ← C_pow, ← pow_mul]
    have : F = C ((X : R[X]) ^ (q * (k / q))) * G + X ^ q * (H * G) := by
      rw [hF2, hA]; ring
    rw [this, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), add_zero]
  have hGdeg : G.natDegree < q := by
    have : G.natDegree ≤ k % q := by
      simp only [G]
      refine (natDegree_pow_le).trans ?_
      have : (C (X : R[X]) + X).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans ?_
        simp only [natDegree_C, zero_le, max_le_iff, true_and]; exact natDegree_X_le
      calc (k % q) * (C (X : R[X]) + X).natDegree ≤ (k % q) * 1 := Nat.mul_le_mul_left _ this
        _ = k % q := mul_one _
    exact lt_of_le_of_lt this (Nat.mod_lt _ hq0)
  have key : ∑ n ∈ Finset.range q, F.coeff n * β ^ n = X ^ (q * (k / q)) * G.eval β := by
    rw [Finset.sum_congr rfl fun n hn => by rw [hFc n (Finset.mem_range.1 hn)], eval_eq_sum_range' hGdeg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hGe : G.eval β = C ((-b) ^ (k % q)) := by
    simp only [G, eval_pow, eval_add, eval_C, eval_X, β, C_pow, C_neg]; ring
  rw [hGe] at key
  rw [← key, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hF1 n]
  split_ifs <;> simp

end
end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

end BinomialPrimePower

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {σ : Type*} {R : Type*} [CommRing R]

noncomputable def coeffwiseCoeff (n : ℕ) : MvPolynomial σ (PowerSeries R) →+ MvPolynomial σ R where
  toFun Q := (AddMonoidAlgebra.map (PowerSeries.coeff n).toAddMonoidHom Q : MvPolynomial σ R)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

@[simp] lemma coeff_coeffwiseCoeff (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) (β : σ →₀ ℕ) :
    (coeffwiseCoeff n Q).coeff β = PowerSeries.coeff n (Q.coeff β) := coeff_addMonoidAlgebraMap _ _ _

lemma coeffwiseCoeff_mul_map_C (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) (G : MvPolynomial σ R) :
    coeffwiseCoeff n (Q * map PowerSeries.C G) = coeffwiseCoeff n Q * G := by
  classical
  ext β
  rw [coeff_coeffwiseCoeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, PowerSeries.coeff_mul_C, coeff_coeffwiseCoeff]

lemma coeffwiseCoeff_C (n : ℕ) (t : PowerSeries R) : coeffwiseCoeff n (C t : MvPolynomial σ (PowerSeries R)) = C (PowerSeries.coeff n t) := by
  classical
  ext β
  rw [coeff_coeffwiseCoeff, coeff_C, coeff_C]
  split_ifs <;> simp

lemma coeffwiseCoeff_C_mul_map_C (n : ℕ) (t : PowerSeries R) (G : MvPolynomial σ R) :
    coeffwiseCoeff n (C t * map PowerSeries.C G) = C (PowerSeries.coeff n t) * G := by
  rw [coeffwiseCoeff_mul_map_C, coeffwiseCoeff_C]

lemma coeffwiseCoeff_map_C (n : ℕ) (G : MvPolynomial σ R) :
    coeffwiseCoeff n (map PowerSeries.C G) = if n = 0 then G else 0 := by
  have := coeffwiseCoeff_C_mul_map_C (σ := σ) n 1 G
  rw [map_one, one_mul] at this
  rw [this, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma coeffwiseCoeff_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (Q : MvPolynomial σ (PowerSeries R)) :
    coeffwiseCoeff n (map (PowerSeries.map f) Q) = map f (coeffwiseCoeff n Q) := by
  ext β
  rw [coeff_coeffwiseCoeff, coeff_map, coeff_map, coeff_coeffwiseCoeff, PowerSeries.coeff_map]

lemma coeffwiseCoeff_mem_of_mem_map (I : Ideal (MvPolynomial σ R)) (n : ℕ) {Q : MvPolynomial σ (PowerSeries R)}
    (hQ : Q ∈ I.map (map PowerSeries.C)) : coeffwiseCoeff n Q ∈ I := by
  have key : ∀ a, coeffwiseCoeff n (a * Q) ∈ I := by
    refine Submodule.span_induction (p := fun x _ => ∀ a, coeffwiseCoeff n (a * x) ∈ I) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨G, hG, rfl⟩ a
      rw [coeffwiseCoeff_mul_map_C]; exact I.mul_mem_left _ hG
    · intro a; rw [mul_zero, map_zero]; exact I.zero_mem
    · intro x y _ _ hx hy a; rw [mul_add, map_add]; exact I.add_mem (hx a) (hy a)
    · intro b x _ hx a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using key 1

end

section
variable {σ : Type*} {κ : Type u} [Field κ]

lemma mem_span_of_coeffwiseCoeff_mem (V : Submodule κ (MvPolynomial σ κ)) (Q : MvPolynomial σ (PowerSeries κ))
    (hQ : ∀ n, coeffwiseCoeff n Q ∈ V) :
    Q ∈ Submodule.span (PowerSeries κ) (map PowerSeries.C '' (V : Set (MvPolynomial σ κ))) := by
  classical
  set S : Set (σ →₀ ℕ) := ↑Q.support
  set W : Submodule κ (MvPolynomial σ κ) := V ⊓ restrictSupport κ S
  have : FiniteDimensional κ (restrictSupport κ S) :=
    Module.Finite.of_basis (basisRestrictSupport κ S)
  have : FiniteDimensional κ W := Submodule.finiteDimensional_of_le inf_le_right
  have hW : ∀ n, coeffwiseCoeff n Q ∈ W := by
    intro n
    refine ⟨hQ n, ?_⟩
    show coeffwiseCoeff n Q ∈ restrictSupport κ S
    rw [mem_restrictSupport_iff]
    intro β hβ
    rw [Finset.mem_coe, mem_support_iff, coeff_coeffwiseCoeff] at hβ
    rw [Finset.mem_coe, mem_support_iff]
    intro h0; rw [h0, map_zero] at hβ; exact hβ rfl
  let b := Module.finBasis κ W
  let lam : ℕ → Fin (Module.finrank κ W) → κ := fun n i => b.repr ⟨coeffwiseCoeff n Q, hW n⟩ i
  let f : Fin (Module.finrank κ W) → PowerSeries κ := fun i => PowerSeries.mk fun n => lam n i
  have hQe : Q = ∑ i, f i • map PowerSeries.C ((b i : W) : MvPolynomial σ κ) := by
    ext β n
    have h1 := congrArg (fun w : W => ((w : MvPolynomial σ κ).coeff β)) (b.sum_repr ⟨coeffwiseCoeff n Q, hW n⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, coeff_sum, coeff_smul, smul_eq_mul] at h1
    rw [← coeff_coeffwiseCoeff, ← h1, coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_smul, coeff_map, smul_eq_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
  rw [hQe]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨_, (b i).2.1, rfl⟩

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
