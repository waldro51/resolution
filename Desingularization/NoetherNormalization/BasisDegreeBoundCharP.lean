module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Desingularization.CompleteValuedFields.DenominatorTotalDegree

@[expose] public section

section TraceDegreeBound

section WeightedDegreeBound

open MvPolynomial Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ σ : Type*} [Field κ]

def IsWeightedDegreeBounded (N : ℕ) (Q : (MvPolynomial σ κ)[X]) : Prop :=
  ∀ i ≤ Q.natDegree, (Q.coeff i).totalDegree + i * N ≤ Q.natDegree * N

lemma exists_max_totalDegree_add_mul (N : ℕ) (Q : (MvPolynomial σ κ)[X]) (hQ : Q ≠ 0) :
    ∃ i0 ∈ Q.support, (∀ i ∈ Q.support, (Q.coeff i).totalDegree + i * N ≤
        (Q.coeff i0).totalDegree + i0 * N) ∧
      ∀ i ∈ Q.support, i0 < i → (Q.coeff i).totalDegree + i * N <
        (Q.coeff i0).totalDegree + i0 * N := by
  classical
  have hne : Q.support.Nonempty := Polynomial.support_nonempty.2 hQ
  obtain ⟨a, ha, hE⟩ := Finset.exists_mem_eq_sup _ hne (fun i => (Q.coeff i).totalDegree + i * N)
  set E := Q.support.sup (fun i => (Q.coeff i).totalDegree + i * N)
  have hS : (Q.support.filter (fun i => (Q.coeff i).totalDegree + i * N = E)).Nonempty :=
    ⟨a, Finset.mem_filter.2 ⟨ha, hE.symm⟩⟩
  set i0 := (Q.support.filter (fun i => (Q.coeff i).totalDegree + i * N = E)).max' hS
  have hi0 := Finset.max'_mem _ hS
  rw [Finset.mem_filter] at hi0
  refine ⟨i0, hi0.1, fun i hi => ?_, fun i hi hlt => ?_⟩
  · rw [hi0.2]; exact Finset.le_sup (f := fun i => (Q.coeff i).totalDegree + i * N) hi
  · rw [hi0.2]
    have hle : (Q.coeff i).totalDegree + i * N ≤ E :=
      Finset.le_sup (f := fun i => (Q.coeff i).totalDegree + i * N) hi
    refine lt_of_le_of_ne hle fun heq => ?_
    have : i ≤ i0 := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hi, heq⟩)
    omega

theorem isWeightedDegreeBounded_of_mul {N : ℕ} {Q Q' : (MvPolynomial σ κ)[X]} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (h : IsWeightedDegreeBounded N (Q * Q')) : IsWeightedDegreeBounded N Q := by
  classical
  by_contra hcon
  simp only [IsWeightedDegreeBounded, not_forall, not_le] at hcon
  obtain ⟨i1, hi1, hv⟩ := hcon
  obtain ⟨i0, hi0, hmax, hlt⟩ := exists_max_totalDegree_add_mul N Q hQ.ne_zero
  obtain ⟨j0, hj0, hmax', hlt'⟩ := exists_max_totalDegree_add_mul N Q' hQ'.ne_zero
  set r := Q.natDegree
  set r' := Q'.natDegree
  have hQi1 : Q.coeff i1 ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hv
    have := Nat.mul_le_mul_right N hi1; omega
  have hE : r * N < (Q.coeff i0).totalDegree + i0 * N :=
    lt_of_lt_of_le hv (hmax i1 (Polynomial.mem_support_iff.2 hQi1))
  have hE' : r' * N ≤ (Q'.coeff j0).totalDegree + j0 * N := by
    have := hmax' r' (Polynomial.mem_support_iff.2 (by rw [hQ'.coeff_natDegree]; exact one_ne_zero))
    rwa [hQ'.coeff_natDegree, totalDegree_one, zero_add] at this
  have hi0r : i0 ≤ r := Polynomial.le_natDegree_of_mem_supp _ hi0
  have hj0r : j0 ≤ r' := Polynomial.le_natDegree_of_mem_supp _ hj0
  have hdeg : (Q * Q').natDegree = r + r' := hQ.natDegree_mul hQ'
  set n := i0 + j0
  set T := (Q.coeff i0).totalDegree + (Q'.coeff j0).totalDegree
  have hnN : n * N = i0 * N + j0 * N := by rw [add_mul]
  have hTpos : 0 < T + n * N - (r + r') * N := by
    have : (r + r') * N = r * N + r' * N := by rw [add_mul]
    omega
  have hc := Polynomial.coeff_mul Q Q' n
  have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  rw [← Finset.add_sum_erase _ _ hmem] at hc
  set rest := ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (i0, j0),
    Q.coeff x.1 * Q'.coeff x.2
  have ht0 : (Q.coeff i0 * Q'.coeff j0).totalDegree = T :=
    totalDegree_mul_of_isDomain (Polynomial.mem_support_iff.1 hi0)
      (Polynomial.mem_support_iff.1 hj0)
  have hrest : rest.totalDegree < T := by
    refine lt_of_le_of_lt (totalDegree_finset_sum _ _) ?_
    have hT : 0 < T := by
      have := Nat.mul_le_mul_right N hi0r
      have := Nat.mul_le_mul_right N hj0r
      omega
    refine (Finset.sup_lt_iff hT).2 fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hq : Q.coeff x.1 = 0
    · rw [hq, zero_mul, totalDegree_zero]; exact hT
    by_cases hq' : Q'.coeff x.2 = 0
    · rw [hq', mul_zero, totalDegree_zero]; exact hT
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    have hxN : (x.1 + x.2) * N = x.1 * N + x.2 * N := by rw [add_mul]
    rw [hx] at hxN
    have hs1 := Polynomial.mem_support_iff.2 hq
    have hs2 := Polynomial.mem_support_iff.2 hq'
    rcases lt_trichotomy x.1 i0 with h1 | h1 | h1
    · have h2 : j0 < x.2 := by omega
      have a1 := hmax x.1 hs1
      have a2 := hlt' x.2 hs2 h2
      omega
    · exfalso; apply hne; ext
      · exact h1
      · simp only; omega
    · have a1 := hlt x.1 hs1 h1
      have a2 := hmax' x.2 hs2
      omega
  have hcdeg : ((Q * Q').coeff n).totalDegree = T := by
    rw [hc, totalDegree_add_eq_left_of_totalDegree_lt (by rw [ht0]; exact hrest), ht0]
  have hb := h n (by rw [hdeg]; omega)
  rw [hcdeg, hdeg] at hb
  omega

end Desingularization.FiniteGeneration.WeightedIntegrality

end WeightedDegreeBound

section Homogenization

open Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ σ : Type*} [Field κ]

def IsWeightedIntegral {L : Type*} [CommRing L] [Algebra (MvPolynomial σ κ) L] (N : ℕ) (a : L) : Prop :=
  ∃ (s : ℕ) (f : Fin s → MvPolynomial σ κ), (∀ i : Fin s, (f i).totalDegree ≤ (s - i) * N) ∧
    a ^ s + ∑ i, algebraMap _ L (f i) * a ^ (i : ℕ) = 0

noncomputable def homogenization : MvPolynomial (Option σ) κ →ₐ[κ] (MvPolynomial σ κ)[X] :=
  MvPolynomial.aeval (fun o => o.elim Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X))

lemma totalDegree_coeff_homogenization_le (P : MvPolynomial (Option σ) κ) (D : ℕ) :
    ((homogenization P).coeff D).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on generalizing D with
  | C a =>
    rw [homogenization, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · exact (MvPolynomial.totalDegree_C _).le.trans (Nat.zero_le _)
    · simp
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hP D) (hQ D))
  | mul_X P o hP =>
    rw [map_mul]
    rcases o with _ | i
    · have : homogenization (MvPolynomial.X (none : Option σ) : MvPolynomial (Option σ) κ) = Polynomial.X := by
        simp [homogenization]
      rw [this]
      rcases D with _ | D
      · simp
      · rw [Polynomial.coeff_mul_X]; exact (hP D).trans (Nat.le_succ D)
    · have : homogenization (MvPolynomial.X (some i) : MvPolynomial (Option σ) κ) =
          Polynomial.C (MvPolynomial.X i) * Polynomial.X := by simp [homogenization]
      rw [this, ← mul_assoc, mul_comm (homogenization P), mul_assoc]
      rcases D with _ | D
      · simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; have := hP D; omega

lemma C_mul_X_pow_mem_range_homogenization (f : MvPolynomial σ κ) (D : ℕ) (hf : f.totalDegree ≤ D) :
    Polynomial.C f * Polynomial.X ^ D ∈ (homogenization (σ := σ) (κ := κ)).range := by
  classical
  nth_rewrite 1 [f.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun α hα => ?_
  have hdeg : (α.sum fun _ e => e) ≤ D := (MvPolynomial.le_totalDegree hα).trans hf
  have hmon : MvPolynomial.monomial α (f.coeff α) =
      MvPolynomial.C (f.coeff α) * ∏ i ∈ α.support, MvPolynomial.X i ^ α i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  have key : Polynomial.C (MvPolynomial.monomial α (f.coeff α)) * (Polynomial.X : (MvPolynomial σ κ)[X]) ^ D =
      homogenization (MvPolynomial.C (f.coeff α) * (∏ i ∈ α.support, MvPolynomial.X (some i) ^ α i) *
        MvPolynomial.X none ^ (D - α.sum fun _ e => e)) := by
    simp only [homogenization, map_mul, map_prod, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hmon, map_mul, map_prod, Polynomial.algebraMap_apply]
    simp only [map_pow, MvPolynomial.algebraMap_eq]
    have hD : (Polynomial.X : (MvPolynomial σ κ)[X]) ^ D =
        Polynomial.X ^ (∑ i ∈ α.support, α i) * Polynomial.X ^ (D - α.sum fun _ e => e) := by
      rw [← pow_add, Finsupp.sum, Nat.add_sub_cancel' (by simpa [Finsupp.sum] using hdeg)]
    rw [hD]; ring
  rw [key]; exact ⟨_, rfl⟩

section
variable {L : Type*} [CommRing L] [Algebra (MvPolynomial σ κ) L]

variable (σ κ L) in
noncomputable def homogenizationRingHom : MvPolynomial (Option σ) κ →+* L[X] :=
  (Polynomial.mapRingHom (algebraMap (MvPolynomial σ κ) L)).comp (homogenization (σ := σ) (κ := κ)).toRingHom

lemma homogenizationRingHom_apply (P : MvPolynomial (Option σ) κ) :
    homogenizationRingHom κ σ L P = (homogenization P).map (algebraMap (MvPolynomial σ κ) L) := rfl

lemma isIntegral_of_isWeightedIntegral {N : ℕ} {a : L} (h : IsWeightedIntegral (κ := κ) (σ := σ) N a) :
    IsIntegral (homogenizationRingHom κ σ L).range (Polynomial.C a * Polynomial.X ^ N) := by
  obtain ⟨s, f, hf, heq⟩ := h
  have hmem : ∀ i : Fin s, Polynomial.C (algebraMap _ L (f i)) * Polynomial.X ^ ((s - i) * N) ∈
      (homogenizationRingHom κ σ L).range := by
    intro i
    obtain ⟨P, hP⟩ := C_mul_X_pow_mem_range_homogenization (f i) _ (hf i)
    refine ⟨P, ?_⟩
    rw [homogenizationRingHom_apply]
    change Polynomial.map _ (homogenization P) = _
    have hP' : homogenization P = _ := hP
    rw [hP']; simp
  let c : Fin s → (homogenizationRingHom κ σ L).range := fun i => ⟨_, hmem i⟩
  refine ⟨Polynomial.X ^ s + ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hterm : ∀ i : Fin s, algebraMap (homogenizationRingHom κ σ L).range L[X] (c i) *
      (Polynomial.C a * Polynomial.X ^ N) ^ (i : ℕ) =
      Polynomial.C (algebraMap _ L (f i) * a ^ (i : ℕ)) * Polynomial.X ^ (s * N) := by
    intro i
    change (Polynomial.C (algebraMap _ L (f i)) * Polynomial.X ^ ((s - i) * N)) * _ = _
    have hi : (s - i) * N + i * N = s * N := by
      rw [← add_mul, Nat.sub_add_cancel i.2.le]
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, map_mul, ← hi, pow_add]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← map_sum, mul_pow,
    ← Polynomial.C_pow, ← pow_mul, mul_comm N s, ← add_mul, ← map_add, heq, map_zero, zero_mul]

lemma isWeightedIntegral_of_isIntegral {N : ℕ} {a : L}
    (h : IsIntegral (homogenizationRingHom κ σ L).range (Polynomial.C a * Polynomial.X ^ N)) : IsWeightedIntegral (κ := κ) (σ := σ) N a := by
  classical
  obtain ⟨p, hp, hev⟩ := h
  set s := p.natDegree
  have hP : ∀ i, ∃ P, homogenizationRingHom κ σ L P = (p.coeff i : L[X]) := fun i => (p.coeff i).2
  choose P hP using hP
  refine ⟨s, fun i => (homogenization (P i)).coeff ((s - i) * N), fun i => totalDegree_coeff_homogenization_le _ _, ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hev
  have hc := congrArg (fun q : L[X] => q.coeff (s * N)) hev
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_zero] at hc
  have hterm : ∀ i ∈ Finset.range (s + 1), (algebraMap (homogenizationRingHom κ σ L).range L[X] (p.coeff i) *
      (Polynomial.C a * Polynomial.X ^ N) ^ i).coeff (s * N) =
      algebraMap _ L ((homogenization (P i)).coeff ((s - i) * N)) * a ^ i := by
    intro i hi
    have hi' : i ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    change ((p.coeff i : L[X]) * _).coeff _ = _
    rw [← hP i, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      if_pos (by rw [mul_comm N i]; exact Nat.mul_le_mul_right N hi'), Polynomial.coeff_mul_C, homogenizationRingHom_apply,
      Polynomial.coeff_map, mul_comm N i, ← Nat.sub_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ] at hc
  have hs : algebraMap _ L ((homogenization (P s)).coeff ((s - s) * N)) = 1 := by
    have h1 : (p.coeff s : L[X]) = 1 := by
      rw [show p.coeff s = 1 from hp]; rfl
    rw [Nat.sub_self, zero_mul, ← Polynomial.coeff_map, ← homogenizationRingHom_apply, hP s, h1, Polynomial.coeff_one_zero]
  rw [hs, one_mul, add_comm] at hc
  rw [← hc, Fin.sum_univ_eq_sum_range (fun i => algebraMap _ L ((homogenization (P i)).coeff ((s - i) * N)) * a ^ i)]

lemma isWeightedIntegral_mul {N M : ℕ} {a b : L} (ha : IsWeightedIntegral (σ := σ) (κ := κ) N a) (hb : IsWeightedIntegral (σ := σ) (κ := κ) M b) :
    IsWeightedIntegral (σ := σ) (κ := κ) (N + M) (a * b) := by
  apply isWeightedIntegral_of_isIntegral
  have := (isIntegral_of_isWeightedIntegral ha).mul (isIntegral_of_isWeightedIntegral hb)
  rwa [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add] at this

end

end Desingularization.FiniteGeneration.WeightedIntegrality

end Homogenization

section WeightEquationPolynomial

open Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ : Type*} [Field κ] {m : ℕ}

lemma isWeightedIntegral_mono {L : Type*} [CommRing L] [Algebra (MvPolynomial (Fin m) κ) L] {N N' : ℕ}
    (h : N ≤ N') {a : L}
    (ha : IsWeightedIntegral (κ := κ) (σ := Fin m) N a) : IsWeightedIntegral (κ := κ) (σ := Fin m) N' a := by
  obtain ⟨s, f, hf, heq⟩ := ha
  exact ⟨s, f, fun i => (hf i).trans (Nat.mul_le_mul_left _ h), heq⟩

noncomputable def weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) :
    (MvPolynomial (Fin m) κ)[X] :=
  Polynomial.X ^ s + ∑ i : Fin s, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)

lemma monic_weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) : (weightEquationPolynomial f).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)

lemma natDegree_weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) :
    (weightEquationPolynomial f).natDegree = s := by
  have h := monic_weightEquationPolynomial f
  rw [weightEquationPolynomial] at h ⊢
  exact Polynomial.natDegree_eq_of_degree_eq_some (by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by
      rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f), Polynomial.degree_X_pow])

lemma coeff_weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) (i : ℕ) (hi : i < s) :
    (weightEquationPolynomial f).coeff i = f ⟨i, hi⟩ := by
  classical
  rw [weightEquationPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hi.ne, zero_add,
    Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext h.symm)
  · simp

lemma isWeightedDegreeBounded_weightEquationPolynomial {N s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ)
    (hf : ∀ i : Fin s, (f i).totalDegree ≤ (s - i) * N) :
    IsWeightedDegreeBounded N (weightEquationPolynomial f) := by
  intro i hi
  rw [natDegree_weightEquationPolynomial] at hi ⊢
  rcases hi.lt_or_eq with hi | rfl
  · rw [coeff_weightEquationPolynomial f i hi]
    have := hf ⟨i, hi⟩
    simp only at this
    rw [Nat.sub_mul] at this
    have := Nat.mul_le_mul_right N hi.le
    omega
  · have := (monic_weightEquationPolynomial f).coeff_natDegree
    rw [natDegree_weightEquationPolynomial] at this
    rw [this, MvPolynomial.totalDegree_one, zero_add]

lemma aeval_weightEquationPolynomial {L : Type*} [CommRing L] [Algebra (MvPolynomial (Fin m) κ) L] {s : ℕ}
    (f : Fin s → MvPolynomial (Fin m) κ) (a : L) :
    Polynomial.aeval a (weightEquationPolynomial f) = a ^ s + ∑ i, algebraMap _ L (f i) * a ^ (i : ℕ) := by
  simp [weightEquationPolynomial, map_sum]

lemma exists_isWeightedIntegral_of_isIntegral {L : Type*} [CommRing L] [Algebra (MvPolynomial (Fin m) κ) L] {b : L}
    (hb : IsIntegral (MvPolynomial (Fin m) κ) b) :
    ∃ M, IsWeightedIntegral (κ := κ) (σ := Fin m) M b := by
  classical
  obtain ⟨p, hp, hev⟩ := hb
  set s := p.natDegree
  refine ⟨(Finset.range s).sup fun i => (p.coeff i).totalDegree, s,
    fun i => p.coeff i, fun i => ?_, ?_⟩
  · have h1 : (p.coeff i).totalDegree ≤ (Finset.range s).sup fun i => (p.coeff i).totalDegree :=
      Finset.le_sup (f := fun i => (p.coeff i).totalDegree) (Finset.mem_range.2 i.2)
    refine h1.trans (Nat.le_mul_of_pos_left _ ?_)
    have := i.2; omega
  · rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      hp.coeff_natDegree] at hev
    rw [← hev, add_comm, one_smul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap _ L (p.coeff i) * b ^ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]

end Desingularization.FiniteGeneration.WeightedIntegrality

end WeightEquationPolynomial

section TraceDegreeBound

open Polynomial IntermediateField

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ : Type*} [Field κ] {m : ℕ}

variable {K L : Type*} [Field K] [Field L] [Algebra (MvPolynomial (Fin m) κ) K] [IsFractionRing (MvPolynomial (Fin m) κ) K] [Algebra K L]
  [Algebra (MvPolynomial (Fin m) κ) L] [IsScalarTower (MvPolynomial (Fin m) κ) K L] [FiniteDimensional K L]

lemma exists_trace_totalDegree_le {N : ℕ} {y : L} (hy : IsWeightedIntegral (κ := κ) (σ := Fin m) N y) :
    ∃ g : (MvPolynomial (Fin m) κ), algebraMap (MvPolynomial (Fin m) κ) K g = Algebra.trace K L y ∧ g.totalDegree ≤ N := by
  obtain ⟨s, f, hf, heq⟩ := hy
  have hP : Polynomial.aeval y (weightEquationPolynomial f) = 0 := by rw [aeval_weightEquationPolynomial, heq]
  have hint : IsIntegral (MvPolynomial (Fin m) κ) y := ⟨weightEquationPolynomial f, monic_weightEquationPolynomial f, by rw [← Polynomial.aeval_def, hP]⟩
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) κ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin m) κ) K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  haveI : Module.IsTorsionFree (MvPolynomial (Fin m) κ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨Q', hQ'⟩ := minpoly.isIntegrallyClosed_dvd hint hP
  have hmon := minpoly.monic hint
  have hQ'm : Q'.Monic := by
    have := monic_weightEquationPolynomial f; rw [hQ'] at this; exact hmon.of_mul_monic_left this
  have hWeightedDegreeBounded : IsWeightedDegreeBounded N (minpoly (MvPolynomial (Fin m) κ) y) := isWeightedDegreeBounded_of_mul hmon hQ'm (by rw [← hQ']; exact isWeightedDegreeBounded_weightEquationPolynomial f hf)
  have hr : 0 < (minpoly (MvPolynomial (Fin m) κ) y).natDegree := minpoly.natDegree_pos hint
  have hnc : ((minpoly (MvPolynomial (Fin m) κ) y).nextCoeff).totalDegree ≤ N := by
    rw [Polynomial.nextCoeff, if_neg hr.ne']
    obtain ⟨r, hr'⟩ : ∃ r, (minpoly (MvPolynomial (Fin m) κ) y).natDegree = r + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
    have := hWeightedDegreeBounded r (by omega)
    rw [hr'] at this ⊢
    rw [Nat.add_sub_cancel]
    rw [add_mul, one_mul] at this
    omega
  refine ⟨(Module.finrank K⟮y⟯ L : (MvPolynomial (Fin m) κ)) * -(minpoly (MvPolynomial (Fin m) κ) y).nextCoeff, ?_, ?_⟩
  · rw [_root_.trace_eq_finrank_mul_minpoly_nextCoeff,
      minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      Polynomial.nextCoeff_map (IsFractionRing.injective (MvPolynomial (Fin m) κ) K)]
    simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← map_natCast MvPolynomial.C, MvPolynomial.totalDegree_C, zero_add,
      MvPolynomial.totalDegree_neg]
    exact hnc

theorem exists_basis_repr_totalDegree_le_of_isSeparable [Algebra.IsSeparable K L] : ∃ (n : ℕ) (f : Module.Basis (Fin n) K L) (c : ℕ),
    ∀ (N : ℕ) (a : L), IsWeightedIntegral (κ := κ) (σ := Fin m) N a → ∀ j, ∃ g : (MvPolynomial (Fin m) κ),
      algebraMap (MvPolynomial (Fin m) κ) K g = f.repr a j ∧ g.totalDegree ≤ N + c := by
  classical
  set b0 := Module.finBasis K L
  obtain ⟨y, hy0, hyint⟩ := exists_integral_multiples (MvPolynomial (Fin m) κ) K (Finset.univ.image b0)
  have hyK : algebraMap (MvPolynomial (Fin m) κ) K y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin m) κ) K)).2 hy0
  let b := b0.unitsSMul (fun _ => Units.mk0 _ hyK)
  have hbint : ∀ j, IsIntegral (MvPolynomial (Fin m) κ) (b j) := by
    intro j
    have := hyint (b0 j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, algebraMap_smul]; exact this
  choose M hM using fun j => exists_isWeightedIntegral_of_isIntegral (κ := κ) (hbint j)
  refine ⟨_, (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b, ∑ j, M j, ?_⟩
  intro N a ha j
  have hw : IsWeightedIntegral (κ := κ) (σ := Fin m) (N + ∑ j, M j) (a * b j) :=
    isWeightedIntegral_mul ha (isWeightedIntegral_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (hM j))
  obtain ⟨g, hg, hgd⟩ := exists_trace_totalDegree_le (K := K) hw
  refine ⟨g, ?_, hgd⟩
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, hg]

end Desingularization.FiniteGeneration.WeightedIntegrality

end TraceDegreeBound

end TraceDegreeBound

open Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ : Type*} [Field κ] {m : ℕ} {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem exists_basis_mul_repr_totalDegree_le_of_charP {r : ℕ} (bb : Fin r → κ)
    (hspan : ∀ x : κ, ∃ c : Fin r → κ, x = ∑ i, bb i * c i ^ p)
    {K E : Type*} [Field K] [Field E] [Algebra (MvPolynomial (Fin m) κ) K]
    [IsFractionRing (MvPolynomial (Fin m) κ) K] [Algebra K E] [FiniteDimensional K E]
    [Algebra (MvPolynomial (Fin m) κ) E] [IsScalarTower (MvPolynomial (Fin m) κ) K E] [CharP K p] :
    ∃ (n : ℕ) (ε : Module.Basis (Fin n) K E) (Δ : MvPolynomial (Fin m) κ) (c : ℕ), Δ ≠ 0 ∧
      ∀ (N : ℕ) (a : E), IsWeightedIntegral (κ := κ) (σ := Fin m) N a → ∀ l, ∃ g : MvPolynomial (Fin m) κ,
        algebraMap _ K g = algebraMap _ K Δ * ε.repr a l ∧ g.totalDegree ≤ N + c := by
  classical
  have hp := (Fact.out : p.Prime)
  let L := separableClosure K E
  letI : Algebra (MvPolynomial (Fin m) κ) L :=
    ((algebraMap K L).comp (algebraMap (MvPolynomial (Fin m) κ) K)).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin m) κ) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K L :=
    Module.Finite.of_injective (L.val.toLinearMap) Subtype.val_injective
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  haveI : ExpChar L p := ExpChar.prime hp
  obtain ⟨n', fb, cs, hcs⟩ := exists_basis_repr_totalDegree_le_of_isSeparable (κ := κ) (m := m) (K := K) (L := L)
  let ε := Module.finBasis K E
  have hexp : ∀ l, ∃ k, ε l ^ p ^ k ∈ (algebraMap L E).range :=
    fun l => IsPurelyInseparable.pow_mem L p (ε l)
  choose kk hkk using hexp
  let D := Finset.univ.sup kk
  have hq : ∀ l, ∃ t : L, algebraMap L E t = ε l ^ p ^ D := by
    intro l
    obtain ⟨t, ht⟩ := hkk l
    refine ⟨t ^ p ^ (D - kk l), ?_⟩
    rw [map_pow, ht, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ l))]
  choose t ht using hq
  have hfrob : ∀ y : Fin (Module.finrank K E) → K,
      (∑ l, y l • ε l) ^ p ^ D = algebraMap L E (∑ l, y l ^ p ^ D • t l) := by
    intro y
    rw [sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [_root_.smul_pow, Algebra.smul_def, Algebra.smul_def (y l ^ p ^ D), map_mul, ht l,
      ← IsScalarTower.algebraMap_apply]
  let Am : Fin (Module.finrank K E) → Fin n' → K := fun l j => fb.repr (t l) j
  have hrow : ∀ (y : Fin (Module.finrank K E) → K) j,
      ∑ l, Am l j * y l ^ p ^ D = fb.repr (∑ l, y l ^ p ^ D • t l) j := by
    intro y j
    simp [Am, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, mul_comm]
  have hinj : ∀ y : Fin (Module.finrank K E) → K, (∀ j, ∑ l, Am l j * y l ^ p ^ D = 0) → y = 0 := by
    intro y hy
    have h0 : fb.repr (∑ l, y l ^ p ^ D • t l) = 0 := by
      ext j; rw [← hrow]; exact hy j
    have h1 : ∑ l, y l ^ p ^ D • t l = 0 := fb.repr.injective (h0.trans (map_zero _).symm)
    have h2 : (∑ l, y l • ε l) ^ p ^ D = 0 := by rw [hfrob, h1, map_zero]
    have h3 : ∑ l, y l • ε l = 0 := pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 h2
    funext l
    exact Fintype.linearIndependent_iff.1 ε.linearIndependent y h3 l
  obtain ⟨J, _, b, hb⟩ := Desingularization.NonarchimedeanAnalysis.Dehomogenization.exists_family_eq_sum_mul_pow_pow (ι := Fin r) bb hspan m D
  obtain ⟨Δ, C, hΔ, hbd⟩ := Desingularization.NonarchimedeanAnalysis.Dehomogenization.exists_denominator_totalDegree_le (F := K) b D hb Am hinj
  refine ⟨_, ε, Δ, cs + C, hΔ, ?_⟩
  intro N a ha l
  let y := fun l => ε.repr a l
  have hsum : ∑ l, y l • ε l = a := ε.sum_repr a
  have hR : ∀ g : MvPolynomial (Fin m) κ,
      algebraMap L E (algebraMap (MvPolynomial (Fin m) κ) L g) = algebraMap _ E g := by
    intro g
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) κ) K E]
    change algebraMap L E (algebraMap K L _) = _
    rw [← IsScalarTower.algebraMap_apply]
  have hwt : IsWeightedIntegral (κ := κ) (σ := Fin m) (p ^ D * N) (∑ l, y l ^ p ^ D • t l) := by
    obtain ⟨s, f, hf, heq⟩ := ha
    refine ⟨s, fun i => f i ^ p ^ D, fun i => ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      calc p ^ D * (f i).totalDegree ≤ p ^ D * ((s - i) * N) := Nat.mul_le_mul_left _ (hf i)
        _ = (s - i) * (p ^ D * N) := by ring
    · have hl : algebraMap L E (∑ l, y l ^ p ^ D • t l) = a ^ p ^ D := by rw [← hfrob, hsum]
      apply (algebraMap L E).injective
      rw [map_zero, map_add, map_pow, hl, map_sum]
      simp_rw [map_mul, map_pow, hR, hl]
      rw [pow_right_comm a (p ^ D) s]
      simp_rw [pow_right_comm a (p ^ D), ← mul_pow]
      rw [← sum_pow_char_pow, ← add_pow_char_pow, heq, zero_pow (pow_ne_zero _ hp.ne_zero)]
  choose g hg hgd using hcs (p ^ D * N) _ hwt
  obtain ⟨q', hq', hq'd⟩ := hbd (N + cs) y g (fun j => by rw [hrow, hg j])
    (fun j => (hgd j).trans (by
      have : 1 ≤ p ^ D := Nat.one_le_pow _ _ hp.pos
      have : cs ≤ p ^ D * cs := Nat.le_mul_of_pos_left _ this
      rw [Nat.mul_add]; omega)) l
  exact ⟨q', hq', by rw [← add_assoc]; exact hq'd⟩

end Desingularization.FiniteGeneration.WeightedIntegrality
