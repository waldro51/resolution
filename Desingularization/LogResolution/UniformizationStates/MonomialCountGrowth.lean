module

public import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound
public import Mathlib.Analysis.Normed.Field.Krasner
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

section CompanionMatrixDegree

open Polynomial
open scoped Matrix

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

section
variable {σ K : Type*} [CommRing K]

def IsWeightedDegreeBounded (d k : ℕ) (P : (MvPolynomial σ K)[X]) : Prop :=
  ∀ i, P.coeff i ≠ 0 → i ≤ k ∧ (P.coeff i).totalDegree + d * i ≤ d * k

variable {d k l : ℕ} {P Q : (MvPolynomial σ K)[X]}

theorem IsWeightedDegreeBounded.zero : IsWeightedDegreeBounded d k (0 : (MvPolynomial σ K)[X]) := fun i h => by simp at h

theorem IsWeightedDegreeBounded.add (hP : IsWeightedDegreeBounded d k P) (hQ : IsWeightedDegreeBounded d k Q) : IsWeightedDegreeBounded d k (P + Q) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases hp : P.coeff i = 0
  · rw [hp, zero_add] at hi ⊢; exact hQ i hi
  by_cases hq : Q.coeff i = 0
  · rw [hq, add_zero] at hi ⊢; exact hP i hp
  obtain ⟨h1, h2⟩ := hP i hp
  obtain ⟨-, h3⟩ := hQ i hq
  refine ⟨h1, ?_⟩
  calc (P.coeff i + Q.coeff i).totalDegree + d * i
      ≤ max (P.coeff i).totalDegree (Q.coeff i).totalDegree + d * i :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_add _ _) _
    _ ≤ d * k := by rw [← max_add_add_right]; exact max_le h2 h3

theorem IsWeightedDegreeBounded.neg (hP : IsWeightedDegreeBounded d k P) : IsWeightedDegreeBounded d k (-P) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [MvPolynomial.totalDegree_neg]
  exact hP i (neg_ne_zero.1 hi)

theorem IsWeightedDegreeBounded.mul (hP : IsWeightedDegreeBounded d k P) (hQ : IsWeightedDegreeBounded d l Q) : IsWeightedDegreeBounded d (k + l) (P * Q) := by
  intro i hi
  rw [coeff_mul] at hi ⊢
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  obtain ⟨ha1, -⟩ := hP a (left_ne_zero_of_mul hne)
  obtain ⟨hb1, -⟩ := hQ b (right_ne_zero_of_mul hne)
  have hik : i ≤ k + l := by simp only at hab; omega
  refine ⟨hik, ?_⟩
  have hdi : d * i ≤ d * (k + l) := Nat.mul_le_mul_left _ hik
  have key : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, P.coeff x.1 * Q.coeff x.2).totalDegree ≤
      d * (k + l) - d * i := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
    · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    obtain ⟨-, h1⟩ := hP x.1 (left_ne_zero_of_mul h0)
    obtain ⟨-, h2⟩ := hQ x.2 (right_ne_zero_of_mul h0)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have e1 : d * i = d * x.1 + d * x.2 := by rw [← hx, Nat.mul_add]
    have e2 : d * (k + l) = d * k + d * l := Nat.mul_add _ _ _
    omega
  omega

theorem IsWeightedDegreeBounded.one : IsWeightedDegreeBounded d 0 (1 : (MvPolynomial σ K)[X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem IsWeightedDegreeBounded.polynomial_X : IsWeightedDegreeBounded d 1 (X : (MvPolynomial σ K)[X]) := by
  intro i hi
  rw [coeff_X] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact absurd rfl hi

theorem IsWeightedDegreeBounded.of_totalDegree_le_const {a : MvPolynomial σ K} (ha : a.totalDegree ≤ d) : IsWeightedDegreeBounded d 1 (C a) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simpa using ha
  · exact absurd rfl hi

theorem IsWeightedDegreeBounded.zsmul (u : ℤˣ) (hP : IsWeightedDegreeBounded d k P) : IsWeightedDegreeBounded d k (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using hP.neg

theorem IsWeightedDegreeBounded.sum {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ K)[X])
    (h : ∀ i ∈ s, IsWeightedDegreeBounded d k (f i)) : IsWeightedDegreeBounded d k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsWeightedDegreeBounded.zero : IsWeightedDegreeBounded d k (0 : (MvPolynomial σ K)[X]))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsWeightedDegreeBounded.prod {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ K)[X])
    (h : ∀ i ∈ s, IsWeightedDegreeBounded d 1 (f i)) : IsWeightedDegreeBounded d s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsWeightedDegreeBounded.one : IsWeightedDegreeBounded d 0 (1 : (MvPolynomial σ K)[X]))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsWeightedDegreeBounded.det {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K)[X])
    (h : ∀ i j, IsWeightedDegreeBounded d 1 (M i j)) : IsWeightedDegreeBounded d n M.det := by
  rw [Matrix.det_apply]
  refine IsWeightedDegreeBounded.sum _ _ fun τ _ => IsWeightedDegreeBounded.zsmul _ ?_
  have := IsWeightedDegreeBounded.prod (d := d) Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  simpa using this

theorem totalDegree_charpoly_coeff_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ i j, (M i j).totalDegree ≤ d) (i : ℕ) :
    (M.charpoly.coeff i).totalDegree ≤ (n - i) * d := by
  have hW : IsWeightedDegreeBounded d n M.charpoly := by
    refine IsWeightedDegreeBounded.det _ fun a b => ?_
    rw [Matrix.charmatrix_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, sub_eq_add_neg]
      exact IsWeightedDegreeBounded.polynomial_X.add (IsWeightedDegreeBounded.of_totalDegree_le_const (hM a a)).neg
    · rw [Matrix.diagonal_apply_ne _ hab, zero_sub]
      exact (IsWeightedDegreeBounded.of_totalDegree_le_const (hM a b)).neg
  by_cases h0 : M.charpoly.coeff i = 0
  · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  obtain ⟨-, h1⟩ := hW i h0
  rw [Nat.sub_mul, Nat.mul_comm n d, Nat.mul_comm i d]
  omega

end

section
variable {R : Type*} [CommRing R]

def companionMatrix (G : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R := fun j k =>
  if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 1 = n then -G.coeff k else 0

theorem totalDegree_companionMatrix_le {σ K : Type*} [CommRing K] (G : (MvPolynomial σ K)[X]) (n c : ℕ)
    (hG : ∀ k, (G.coeff k).totalDegree ≤ c) (j k : Fin n) : ((companionMatrix G n) j k).totalDegree ≤ c := by
  unfold companionMatrix
  split_ifs
  · simp
  · rw [MvPolynomial.totalDegree_neg]; exact hG _
  · simp

theorem totalDegree_pow_le {σ K : Type*} [CommRing K] {n c : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ j k, (M j k).totalDegree ≤ c) : ∀ i j k, ((M ^ i) j k).totalDegree ≤ i * c := by
  intro i
  induction i with
  | zero =>
    intro j k
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ i ih =>
    intro j k
    rw [pow_succ, Matrix.mul_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := ih j l
    have := hM l k
    rw [Nat.succ_mul]
    omega

theorem totalDegree_sum_smul_pow_le {σ K : Type*} [CommRing K] {n c m : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ j k, (M j k).totalDegree ≤ c) (a : Fin n → MvPolynomial σ K)
    (ha : ∀ i, (a i).totalDegree ≤ m) (j k : Fin n) :
    ((∑ i : Fin n, a i • M ^ (i : ℕ)) j k).totalDegree ≤ m + n * c := by
  rw [Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_pow_le M hM i j k
  have h2 : (i : ℕ) * c ≤ n * c := Nat.mul_le_mul_right _ i.2.le
  have := ha i
  omega

theorem map_companionMatrix_mulVec_pow_eq_smul {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S) {G : R[X]} (hG : G.Monic)
    {n : ℕ} (hn : G.natDegree = n) (t : S) (ht : (G.map φ).eval t = 0) :
    ((companionMatrix G n).map φ) *ᵥ (fun k : Fin n => t ^ (k : ℕ)) = t • (fun k : Fin n => t ^ (k : ℕ)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, companionMatrix, Pi.smul_apply, smul_eq_mul]
  by_cases hj : (j : ℕ) + 1 = n
  · have h1 : ∀ k : Fin n, ¬ ((j : ℕ) + 1 = k) := fun k h => by have := k.2; omega
    have he : ∀ k : Fin n, φ (if (j : ℕ) + 1 = k then 1 else if (j : ℕ) + 1 = n then -G.coeff k else 0)
        * t ^ (k : ℕ) = φ (-G.coeff k) * t ^ (k : ℕ) := fun k => by rw [if_neg (h1 k), if_pos hj]
    rw [Finset.sum_congr rfl fun k _ => he k]
    have hev : (G.map φ).eval t = t ^ n + ∑ k ∈ Finset.range n, φ (G.coeff k) * t ^ k := by
      rw [eval_eq_sum_range, hG.natDegree_map φ, hn, Finset.sum_range_succ, add_comm]
      simp only [coeff_map]
      rw [← hn, hG.coeff_natDegree, map_one, one_mul]
    rw [ht] at hev
    have hs : ∑ k : Fin n, φ (-G.coeff k) * t ^ (k : ℕ) =
        - ∑ k ∈ Finset.range n, φ (G.coeff k) * t ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => φ (-G.coeff k) * t ^ k) n]
      simp [Finset.sum_neg_distrib]
    rw [hs, ← pow_succ', hj]
    linear_combination hev
  · have hlt : (j : ℕ) + 1 < n := lt_of_le_of_ne j.2 hj
    rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hlt⟩ : Fin n)]
    · simp [pow_succ']
    · intro k _ hk
      have : ¬ ((j : ℕ) + 1 = k) := fun h => hk (Fin.ext h.symm)
      simp [this, hj]
    · simp

theorem pow_mulVec_eq_smul {S : Type*} [CommRing S] {n : ℕ} (T : Matrix (Fin n) (Fin n) S) (γ : Fin n → S) (t : S)
    (h : T *ᵥ γ = t • γ) : ∀ i : ℕ, (T ^ i) *ᵥ γ = t ^ i • γ := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem sum_mulVec {S : Type*} [CommRing S] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) S) (γ : Fin n → S) :
    (∑ i ∈ s, f i) *ᵥ γ = ∑ i ∈ s, f i *ᵥ γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem aeval_mulVec_eq_smul {F : Type*} [Field F] [Algebra R F] {n : ℕ} (T : Matrix (Fin n) (Fin n) F)
    (γ : Fin n → F) (x : F) (h : T *ᵥ γ = x • γ) (p : R[X]) :
    aeval T p *ᵥ γ = aeval x p • γ := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a ih => ?_)
  · rw [aeval_C, aeval_C, Matrix.algebraMap_eq_diagonal]
    funext j
    simp [Matrix.mulVec_diagonal]
  · rw [map_add, map_add, Matrix.add_mulVec, hp, hq, add_smul]
  · have e1 : aeval T (C a * X ^ (k + 1)) = aeval T (C a * X ^ k) * T := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have e2 : aeval x (C a * X ^ (k + 1)) = aeval x (C a * X ^ k) * x := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [e1, e2, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, mul_comm]

theorem aeval_eq_zero_of_charpoly_eval_eq_zero {F : Type*} [Field F] [Algebra R F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (q : R[X]) (hq : aeval A q = 0) (l : F)
    (hl : A.charpoly.eval l = 0) : aeval l q = 0 := by
  rw [Matrix.eval_charpoly] at hl
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hl
  have hAv : A *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    funext j
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have := aeval_mulVec_eq_smul A v l hAv q
  rw [hq, Matrix.zero_mulVec] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact h
  · exact absurd h hv0

end

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end CompanionMatrixDegree

section CharpolyNormBound

open Polynomial
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable abbrev nontriviallyNormedFieldOfExistsOneLtNorm (Kc : Subfield Ω) (h : ∃ x ∈ Kc, 1 < ‖x‖) : NontriviallyNormedField Kc where
  __ := SubfieldClass.toNormedField Kc
  non_trivial := by obtain ⟨x, hx, h1⟩ := h; exact ⟨⟨x, hx⟩, h1⟩

noncomputable abbrev normedAlgebraSubfield (Kc : Subfield Ω) : NormedAlgebra Kc Ω where
  __ := (inferInstance : Algebra Kc Ω)
  norm_smul_le c x := le_of_eq (by rw [Algebra.smul_def, norm_mul]; rfl)

theorem norm_sub_le_max_norm (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_coeff_le_one_of_norm_roots_le_one [IsAlgClosed Ω] :
    ∀ (n : ℕ) (P : Polynomial Ω), P.Monic → P.natDegree = n → (∀ l, P.eval l = 0 → ‖l‖ ≤ 1) →
      ∀ i, ‖P.coeff i‖ ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro P hP hn _ i
    rw [eq_one_of_monic_natDegree_zero hP hn, coeff_one]; split_ifs <;> simp
  | succ n ih =>
    intro P hP hn hr i
    obtain ⟨r, hr0⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hfac : (X - C r) * (P /ₘ (X - C r)) = P := (mul_divByMonic_eq_iff_isRoot).2 hr0
    set Q := P /ₘ (X - C r) with hQ
    have hQm : Q.Monic := Monic.of_mul_monic_left (monic_X_sub_C r) (by rw [hfac]; exact hP)
    have hQn : Q.natDegree = n := by
      rw [hQ, natDegree_divByMonic P (monic_X_sub_C r), hn, natDegree_X_sub_C]; rfl
    have hQr : ∀ l, Q.eval l = 0 → ‖l‖ ≤ 1 := fun l hl => hr l (by
      rw [← hfac, eval_mul, hl, mul_zero])
    have hQc := ih Q hQm hQn hQr
    have hr1 : ‖r‖ ≤ 1 := hr r hr0
    rw [← hfac]
    rcases i with _ | a
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact mul_le_one₀ hr1 (norm_nonneg _) (hQc 0)
    · rw [coeff_X_sub_C_mul]
      refine (norm_sub_le_max_norm _ _).trans (max_le (hQc a) ?_)
      rw [norm_mul]; exact mul_le_one₀ hr1 (norm_nonneg _) (hQc _)

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {Ω : Type u} [NormedField Ω] [NormedAlgebra K Ω]

theorem norm_eq_of_aeval_minpoly_eq_zero {x l : Ω} (hx : IsIntegral K x) (hl : aeval l (minpoly K x) = 0) :
    ‖l‖ = ‖x‖ := by
  have hlint : IsIntegral K l := ⟨minpoly K x, minpoly.monic hx, by rwa [← aeval_def]⟩
  have hxL : x ∈ algebraicClosure K Ω := mem_algebraicClosure_iff'.2 hx
  have hlL : l ∈ algebraicClosure K Ω := mem_algebraicClosure_iff'.2 hlint
  have hmin : minpoly K l = minpoly K x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hl (minpoly.monic hx)).symm
  have e1 := NormedAlgebra.norm_eq_spectralNorm K (⟨x, hxL⟩ : algebraicClosure K Ω)
  have e2 := NormedAlgebra.norm_eq_spectralNorm K (⟨l, hlL⟩ : algebraicClosure K Ω)
  unfold spectralNorm at e1 e2
  have m1 : minpoly K (⟨x, hxL⟩ : algebraicClosure K Ω) = minpoly K x :=
    (minpoly.algHom_eq (algebraicClosure K Ω).val Subtype.val_injective _).symm
  have m2 : minpoly K (⟨l, hlL⟩ : algebraicClosure K Ω) = minpoly K l :=
    (minpoly.algHom_eq (algebraicClosure K Ω).val Subtype.val_injective _).symm
  rw [m1] at e1; rw [m2, hmin] at e2
  change ‖x‖ = _ at e1
  change ‖l‖ = _ at e2
  rw [e1, e2]

variable [IsUltrametricDist Ω]

theorem norm_charpoly_coeff_le_one [IsAlgClosed Ω] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) K) (γ : Fin n → Ω) (hγ : LinearIndependent K γ) (x : Ω)
    (hx : IsIntegral K x) (hx1 : ‖x‖ ≤ 1) (hA : (A₀.map (algebraMap K Ω)) *ᵥ γ = x • γ) (i : ℕ) :
    ‖(A₀.map (algebraMap K Ω)).charpoly.coeff i‖ ≤ 1 := by
  set q := minpoly K x
  have hmap : aeval (A₀.map (algebraMap K Ω)) q = (aeval A₀ q).map (algebraMap K Ω) := by
    have := Polynomial.aeval_algHom_apply (Algebra.ofId K Ω).mapMatrix A₀ q
    rw [AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    exact this
  have hA0 : aeval A₀ q = 0 := by
    have key := aeval_mulVec_eq_smul (A₀.map (algebraMap K Ω)) γ x hA q
    rw [minpoly.aeval, zero_smul, hmap] at key
    ext j k
    have hrow : ∑ k', (aeval A₀ q) j k' • γ k' = 0 := by
      have := congrFun key j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
        ← Algebra.smul_def] at this
      exact this
    exact Fintype.linearIndependent_iff.1 hγ _ hrow k
  have hroots : ∀ l, (A₀.map (algebraMap K Ω)).charpoly.eval l = 0 → ‖l‖ ≤ 1 := by
    intro l hl
    have h1 : aeval (A₀.map (algebraMap K Ω)) q = 0 := by rw [hmap, hA0]; simp
    have h2 := aeval_eq_zero_of_charpoly_eval_eq_zero (A₀.map (algebraMap K Ω)) q h1 l hl
    rw [norm_eq_of_aeval_minpoly_eq_zero hx h2]; exact hx1
  exact norm_coeff_le_one_of_norm_roots_le_one _ _ (Matrix.charpoly_monic _) rfl hroots i

end

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end CharpolyNormBound

section RootsOfClosePolynomials

open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem exists_root_norm_sub_pow_le : ∀ (n : ℕ) (P : Polynomial Ω), P.Monic → P.natDegree = n + 1 → ∀ z : Ω,
    ∃ r, P.eval r = 0 ∧ ‖z - r‖ ^ (n + 1) ≤ ‖P.eval z‖ := by
  intro n
  induction n with
  | zero =>
    intro P hP hn z
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]; exact one_ne_zero)
    have hfac : (X - C r) * (P /ₘ (X - C r)) = P := (mul_divByMonic_eq_iff_isRoot).2 hr
    have hQm : (P /ₘ (X - C r)).Monic :=
      Monic.of_mul_monic_left (monic_X_sub_C r) (by rw [hfac]; exact hP)
    have hQn : (P /ₘ (X - C r)).natDegree = 0 := by
      rw [natDegree_divByMonic P (monic_X_sub_C r), hn, natDegree_X_sub_C]
    rw [eq_one_of_monic_natDegree_zero hQm hQn, mul_one] at hfac
    refine ⟨r, hr, ?_⟩
    rw [← hfac, eval_sub, eval_X, eval_C, pow_one]
  | succ n ih =>
    intro P hP hn z
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero (n + 1))
    have hfac : (X - C r) * (P /ₘ (X - C r)) = P := (mul_divByMonic_eq_iff_isRoot).2 hr
    set Q := P /ₘ (X - C r)
    have hQm : Q.Monic := Monic.of_mul_monic_left (monic_X_sub_C r) (by rw [hfac]; exact hP)
    have hQn : Q.natDegree = n + 1 := by
      rw [natDegree_divByMonic P (monic_X_sub_C r), hn, natDegree_X_sub_C]; rfl
    obtain ⟨r', hr', hle⟩ := ih Q hQm hQn z
    have hPz : ‖P.eval z‖ = ‖z - r‖ * ‖Q.eval z‖ := by
      rw [← hfac, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    have hr'P : P.eval r' = 0 := by rw [← hfac, eval_mul, hr', mul_zero]
    rcases le_total ‖z - r‖ ‖z - r'‖ with h | h
    · refine ⟨r, hr, ?_⟩
      rw [hPz, pow_succ']
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) h _).trans hle) (norm_nonneg _)
    · refine ⟨r', hr'P, ?_⟩
      rw [hPz, pow_succ']
      exact mul_le_mul h hle (by positivity) (norm_nonneg _)

end

theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ δ > 0, ∀ a ∈ s, δ ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert b s hb ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun a ha => hf a (Finset.mem_insert_of_mem ha)
    refine ⟨min δ (f b), lt_min hδ (hf b (Finset.mem_insert_self _ _)), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h a ha)

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {Ω : Type u} [NormedField Ω] [NormedAlgebra K Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem norm_eval_le_of_norm_coeff_le {θ : Ω} {n : ℕ} (P : Polynomial Ω) (hP : P.natDegree ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, ‖P.coeff i‖ ≤ δ) : ‖P.eval θ‖ ≤ δ * (max 1 ‖θ‖) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [norm_mul, norm_pow]
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine mul_le_mul (hc i) ?_ (by positivity) hδ
  calc ‖θ‖ ^ i ≤ (max 1 ‖θ‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 ‖θ‖) ^ n := pow_le_pow_right₀ (le_max_left _ _) hi'

end

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {Ω : Type u} [NormedField Ω] [NormedAlgebra K Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem exists_root_mem_adjoin_of_coeff_close {θ : Ω} (hsep : IsSeparable K θ) : ∃ δ > 0, ∀ g' : K[X], g'.Monic →
    g'.natDegree = (minpoly K θ).natDegree → (∀ i, ‖g'.coeff i - (minpoly K θ).coeff i‖ ≤ δ) →
    ∃ θ' : Ω, aeval θ' g' = 0 ∧ θ ∈ K⟮θ'⟯ := by
  classical
  set g := minpoly K θ with hg
  have hint : IsIntegral K θ := hsep.isIntegral
  set n := g.natDegree with hn
  have hn0 : 0 < n := minpoly.natDegree_pos hint
  set S := (g.map (algebraMap K Ω)).roots.toFinset.erase θ with hSdef
  obtain ⟨δ₀, hδ₀, hS⟩ := exists_pos_forall_le S (fun r => ‖θ - r‖) (fun r hr =>
    norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hr).symm))
  set B := max 1 ‖θ‖
  have hB : 0 < B ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  refine ⟨δ₀ ^ n / (2 * B ^ n), by positivity, fun g' hm hdeg hcoef => ?_⟩
  set P := g'.map (algebraMap K Ω)
  have hPm : P.Monic := hm.map _
  have hPn : P.natDegree = n := by rw [hm.natDegree_map, hdeg]
  have hgθ : (g.map (algebraMap K Ω)).eval θ = 0 := by
    rw [eval_map_algebraMap]; exact minpoly.aeval K θ
  have hev : ‖P.eval θ‖ ≤ δ₀ ^ n / (2 * B ^ n) * B ^ n := by
    have : P.eval θ = (P - g.map (algebraMap K Ω)).eval θ := by rw [eval_sub, hgθ, sub_zero]
    rw [this]
    refine norm_eval_le_of_norm_coeff_le _ ((natDegree_sub_le _ _).trans (by
      rw [hPn, (minpoly.monic hint).natDegree_map]; exact max_le le_rfl le_rfl))
      (by positivity) fun i => ?_
    rw [coeff_sub, coeff_map, coeff_map, ← map_sub, norm_algebraMap']
    exact hcoef i
  have hlt : ‖P.eval θ‖ < δ₀ ^ n := by
    refine lt_of_le_of_lt hev ?_
    rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_assoc, div_self hB.ne', mul_one]
    linarith [pow_pos hδ₀ n]
  obtain ⟨θ', hθ', hclose⟩ := exists_root_norm_sub_pow_le (n - 1) P hPm (by omega) θ
  rw [Nat.sub_add_cancel hn0] at hclose
  have hd : ‖θ - θ'‖ < δ₀ := lt_of_pow_lt_pow_left₀ n hδ₀.le (hclose.trans_lt hlt)
  have hθ'g : aeval θ' g' = 0 := by rw [← eval_map_algebraMap]; exact hθ'
  refine ⟨θ', hθ'g, ?_⟩
  have hθ'int : IsIntegral K θ' := ⟨g', hm, by rw [← aeval_def]; exact hθ'g⟩
  set L := algebraicClosure K Ω
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have hθL : θ ∈ L := mem_algebraicClosure_iff'.2 hint
  have hθ'L : θ' ∈ L := mem_algebraicClosure_iff'.2 hθ'int
  have mθ : minpoly K (⟨θ, hθL⟩ : L) = g :=
    (minpoly.algHom_eq L.val Subtype.val_injective _).symm
  have key : (⟨θ, hθL⟩ : L) ∈ K⟮(⟨θ', hθ'L⟩ : L)⟯ := by
    refine IsKrasner.krasner (by rw [mθ]; exact hsep) (IsAlgClosed.splits _)
      ((isIntegral_algHom_iff L.val Subtype.val_injective).1 hθ'int) ?_
    intro x' hc hne
    have hroot : aeval (x' : Ω) g = 0 := by
      have h1 : minpoly K x' = g :=
        (show minpoly K (⟨θ, hθL⟩ : L) = minpoly K x' from hc).symm.trans mθ
      have h2 : minpoly K x' = minpoly K (x' : Ω) :=
        minpoly.algHom_eq L.val Subtype.val_injective _ |>.symm
      rw [← h1, h2]; exact minpoly.aeval K _
    have hxS : (x' : Ω) ∈ S := by
      rw [hSdef, Finset.mem_erase, Multiset.mem_toFinset,
        mem_roots (map_monic_ne_zero (minpoly.monic hint)), IsRoot, eval_map_algebraMap]
      exact ⟨fun h => hne (Subtype.ext h.symm), hroot⟩
    have := hS _ hxS
    change ‖θ - θ'‖ < ‖θ - (x' : Ω)‖
    linarith
  have hm2 : L.val ⟨θ, hθL⟩ ∈ (K⟮(⟨θ', hθ'L⟩ : L)⟯).map L.val :=
    (IntermediateField.mem_map _).2 ⟨_, key, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm2
  exact hm2

theorem adjoin_simple_eq_of_mem {θ t : Ω} (hθ : IsIntegral K θ) (P : K[X]) (hP : P.Monic)
    (hdeg : P.natDegree ≤ (minpoly K θ).natDegree) (ht : aeval t P = 0) (hmem : θ ∈ K⟮t⟯) :
    K⟮t⟯ = K⟮θ⟯ ∧ (minpoly K t).natDegree = (minpoly K θ).natDegree := by
  have hti : IsIntegral K t := ⟨P, hP, by rw [← aeval_def]; exact ht⟩
  haveI := IntermediateField.adjoin.finiteDimensional hti
  have hle : K⟮θ⟯ ≤ K⟮t⟯ := IntermediateField.adjoin_simple_le_iff.2 hmem
  have hmt : (minpoly K t).natDegree ≤ P.natDegree :=
    natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t hP.ne_zero ht)
  have hfin : Module.finrank K K⟮t⟯ ≤ Module.finrank K K⟮θ⟯ := by
    rw [IntermediateField.adjoin.finrank hti, IntermediateField.adjoin.finrank hθ]; omega
  have heq := IntermediateField.eq_of_le_of_finrank_le hle hfin
  refine ⟨heq.symm, ?_⟩
  rw [← IntermediateField.adjoin.finrank hti, ← IntermediateField.adjoin.finrank hθ, heq]

end

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end RootsOfClosePolynomials

section MonomialCountGrowth

open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

theorem le_of_polynomial_growth (n f c e : ℕ) (N : ℕ → ℕ) (h0 : 1 ≤ N 0) (hN : ∀ m, N m ≤ (m + 1) ^ e)
    (h : ∀ m, n * N m ≤ f * N (m + c)) : n ≤ f := by
  by_contra hlt
  push_neg at hlt
  have hk : ∀ k, n ^ k ≤ f ^ k * N (k * c) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      calc n ^ (k + 1) = n * n ^ k := pow_succ' _ _
        _ ≤ n * (f ^ k * N (k * c)) := Nat.mul_le_mul_left _ ih
        _ = f ^ k * (n * N (k * c)) := by ring
        _ ≤ f ^ k * (f * N (k * c + c)) := Nat.mul_le_mul_left _ (h _)
        _ = f ^ (k + 1) * N ((k + 1) * c) := by rw [Nat.succ_mul]; ring
  have hk2 : ∀ k, (f + 1) ^ k ≤ f ^ k * ((k + 1) * (c + 1)) ^ e := by
    intro k
    refine (Nat.pow_le_pow_left hlt k).trans ((hk k).trans (Nat.mul_le_mul_left _ ((hN _).trans
      (Nat.pow_le_pow_left ?_ e))))
    nlinarith
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · have := hk2 1; simp at this
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  set r : ℝ := (f + 1) / f with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hfR]; linarith
  have ht := tendsto_pow_const_div_const_pow_of_one_lt e hr1
  set ε : ℝ := 1 / (2 * (c + 1)) ^ e
  have hε : 0 < ε := by positivity
  obtain ⟨k, hk3, hk1⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcast : ((f : ℝ) + 1) ^ k ≤ (f : ℝ) ^ k * (((k : ℝ) + 1) * ((c : ℝ) + 1)) ^ e := by
    exact_mod_cast hk2 k
  have hrk : r ^ k ≤ (((k : ℝ) + 1) * ((c : ℝ) + 1)) ^ e := by
    rw [hr, div_pow, div_le_iff₀ (pow_pos hfR k)]; linarith
  have hle : (((k : ℝ) + 1) * ((c : ℝ) + 1)) ^ e ≤ (2 * ((c : ℝ) + 1)) ^ e * (k : ℝ) ^ e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have hpos : 0 < r ^ k := pow_pos (by linarith) k
  have : ε ≤ (k : ℝ) ^ e / r ^ k := by
    rw [le_div_iff₀ hpos]
    have h2 : 0 < (2 * ((c : ℝ) + 1)) ^ e := by positivity
    calc ε * r ^ k ≤ ε * ((2 * ((c : ℝ) + 1)) ^ e * (k : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left (hrk.trans hle) hε.le
      _ = (k : ℝ) ^ e := by simp only [ε]; field_simp
  linarith

theorem card_le_of_mul_mem_span {Λ : Type*} [Field Λ] (κ : Subfield Λ) {ι : Type*} [Fintype ι] (w : ι → Λ)
    (Δ : Λ) (hΔ : Δ ≠ 0) {D : ℕ} (y : Fin D → Λ) (hy : LinearIndependent κ y)
    (hmem : ∀ j, Δ * y j ∈ Submodule.span κ (Set.range w)) : D ≤ Fintype.card ι := by
  set V := Submodule.span κ (Set.range w)
  let z : Fin D → V := fun j => ⟨Δ * y j, hmem j⟩
  have hz : LinearIndependent κ z := by
    apply LinearIndependent.of_comp V.subtype
    have : V.subtype ∘ z = (LinearMap.mulLeft κ Δ) ∘ y := by funext j; rfl
    rw [this]
    exact hy.map' _ (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hΔ))
  haveI : Module.Finite κ V := FiniteDimensional.span_of_finite κ (Set.finite_range w)
  calc D = Fintype.card (Fin D) := (Fintype.card_fin D).symm
    _ ≤ Module.finrank κ V := hz.fintype_card_le_finrank
    _ ≤ Fintype.card ι := finrank_range_le_card w

noncomputable def monomialExponentsLE (e m : ℕ) : Finset (Fin e →₀ ℕ) :=
  ((Finset.univ : Finset (Fin e → Fin (m + 1))).image
    (fun g => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))).filter
    (fun I => (I.sum fun _ k => k) ≤ m)

theorem apply_le_sum {e : ℕ} (I : Fin e →₀ ℕ) (i : Fin e) : I i ≤ I.sum fun _ k => k := by
  classical
  by_cases hi : i ∈ I.support
  · exact Finset.single_le_sum (f := fun j => I j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _

theorem mem_monomialExponentsLE {e m : ℕ} {I : Fin e →₀ ℕ} : I ∈ monomialExponentsLE e m ↔ (I.sum fun _ k => k) ≤ m := by
  unfold monomialExponentsLE
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨I i, Nat.lt_succ_of_le
    ((apply_le_sum I i).trans h)⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  ext i; simp

theorem card_monomialExponentsLE_le (e m : ℕ) : (monomialExponentsLE e m).card ≤ (m + 1) ^ e := by
  unfold monomialExponentsLE
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem one_le_card_monomialExponentsLE_zero (e : ℕ) : 1 ≤ (monomialExponentsLE e 0).card :=
  Finset.card_pos.2 ⟨0, mem_monomialExponentsLE.2 (by simp)⟩

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end MonomialCountGrowth
