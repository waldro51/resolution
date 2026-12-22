module

public import Desingularization.LogResolution.UniformizationStates.PolynomialActions
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section TaylorMap

open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (τ : Fin n → K)

noncomputable def polynomialTaylorMap : MvPolynomial (Fin n) k →ₐ[k] MvPowerSeries (Fin n) K :=
  MvPolynomial.aeval fun i => MvPowerSeries.C (τ i) + MvPowerSeries.X i

lemma constantCoeff_polynomialTaylorMap (P : MvPolynomial (Fin n) k) :
    MvPowerSeries.constantCoeff (polynomialTaylorMap τ P) = MvPolynomial.aeval (R := k) τ P := by
  have : (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)).comp (polynomialTaylorMap τ).toRingHom =
      (MvPolynomial.aeval (R := k) τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [polynomialTaylorMap, MvPowerSeries.algebraMap_apply]
    · intro i; simp [polynomialTaylorMap]
  exact RingHom.congr_fun this P

lemma isUnit_polynomialTaylorMap (hτ : AlgebraicIndependent k τ) (P : nonZeroDivisors (MvPolynomial (Fin n) k)) :
    IsUnit (polynomialTaylorMap τ (P : MvPolynomial (Fin n) k)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polynomialTaylorMap, isUnit_iff_ne_zero]
  intro h
  have hinj := algebraicIndependent_iff_injective_aeval.1 hτ
  have : (P : MvPolynomial (Fin n) k) = 0 := hinj (by rw [h, map_zero])
  exact nonZeroDivisors.coe_ne_zero P this

noncomputable def taylorMap (hτ : AlgebraicIndependent k τ) :
    adjoin k (Set.range τ) →ₐ[k] MvPowerSeries (Fin n) K :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin n) k))
    (S := FractionRing (MvPolynomial (Fin n) k)) (isUnit_polynomialTaylorMap τ hτ)).comp
    hτ.aevalEquivField.symm.toAlgHom

def TaylorSeriesRing (n : ℕ) (K : Type u) [Field K] : Type u := MvPowerSeries (Fin n) K

noncomputable instance instCommRingTaylorSeriesRing (n : ℕ) (K : Type u) [Field K] : CommRing (TaylorSeriesRing n K) :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin n) K))

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end TaylorMap

section CoeffBoundedPowerProducts

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def powProd (τ : Fin n → K) (f : Fin n → ℕ) : K := ∏ i, τ i ^ f i

lemma powProd_add (τ : Fin n → K) (f g : Fin n → ℕ) : powProd τ (f + g) = powProd τ f * powProd τ g := by
  simp [powProd, pow_add, Finset.prod_mul_distrib]

lemma powProd_smul (τ : Fin n → K) (c : ℕ) (f : Fin n → ℕ) : powProd τ (c • f) = powProd τ f ^ c := by
  simp [powProd, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma powProd_zero (τ : Fin n → K) : powProd τ 0 = 1 := by simp [powProd]

def IsCoeffBounded (v : Valuation K ℝ≥0) (τ : Fin n → K) (Q : MvPowerSeries (Fin n) K) (β : ℝ≥0) : Prop :=
  ∀ m : Fin n →₀ ℕ, v (MvPowerSeries.coeff m Q * powProd τ m) ≤ β

variable (v : Valuation K ℝ≥0) (τ : Fin n → K)

lemma isCoeffBounded_mul {A B : MvPowerSeries (Fin n) K} {α β : ℝ≥0} (hA : IsCoeffBounded v τ A α) (hB : IsCoeffBounded v τ B β) :
    IsCoeffBounded v τ (A * B) (α * β) := by
  classical
  intro m
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h : MvPowerSeries.coeff x.1 A * MvPowerSeries.coeff x.2 B * powProd τ m =
      (MvPowerSeries.coeff x.1 A * powProd τ x.1) * (MvPowerSeries.coeff x.2 B * powProd τ x.2) := by
    rw [← hx, Finsupp.coe_add, powProd_add]; ring
  rw [h, map_mul]
  exact mul_le_mul' (hA _) (hB _)

lemma isCoeffBounded_one : IsCoeffBounded v τ 1 1 := by
  classical
  intro m
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp [powProd_zero]
  · simp

lemma isCoeffBounded_pow {A : MvPowerSeries (Fin n) K} {α : ℝ≥0} (hA : IsCoeffBounded v τ A α) (j : ℕ) :
    IsCoeffBounded v τ (A ^ j) (α ^ j) := by
  induction j with
  | zero => simpa using isCoeffBounded_one v τ
  | succ j ih => rw [pow_succ, pow_succ]; exact isCoeffBounded_mul v τ ih hA

lemma isCoeffBounded_C_add_X (i : Fin n) : IsCoeffBounded v τ (MvPowerSeries.C (τ i) + MvPowerSeries.X i) (v (τ i)) := by
  classical
  intro m
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases h0 : m = 0
  · subst h0
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; have h2 := congrArg (fun f => f i) h; simp at h2
    simp [hne, powProd_zero]
  · rw [if_neg h0, zero_add]
    split_ifs with h1
    · subst h1
      have hm : powProd τ ⇑(Finsupp.single i 1) = τ i := by
        simp only [powProd, Finsupp.single_apply]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      simp [hm]
    · simp

lemma isCoeffBounded_prod_C_add_X_pow (J : Fin n → ℕ) :
    IsCoeffBounded v τ (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) (v (powProd τ J)) := by
  have key : ∀ s : Finset (Fin n), IsCoeffBounded v τ (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i)
      (∏ i ∈ s, v (τ i) ^ J i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isCoeffBounded_one v τ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact isCoeffBounded_mul v τ (isCoeffBounded_pow v τ (isCoeffBounded_C_add_X v τ a) _) ih
  have h := key Finset.univ
  simpa [powProd, map_prod] using h

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end CoeffBoundedPowerProducts

section PowerProductDecomposition

open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {K : Type u} [Field K] {n : ℕ} {p : ℕ} [hp : Fact p.Prime] [CharP K p]

lemma coeff_mul_pow_char_pow (N : ℕ) (P Q : MvPowerSeries (Fin n) K) (m : Fin n →₀ ℕ)
    (hm : ∀ i, m i < p ^ N) :
    MvPowerSeries.coeff m (P * Q ^ p ^ N) =
      MvPowerSeries.coeff m P * (MvPowerSeries.constantCoeff Q) ^ p ^ N := by
  classical
  have : ExpChar K p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hQ : Q ^ p ^ N = MvPowerSeries.map (iterateFrobenius K p N)
      (MvPowerSeries.expand (p ^ N) (pow_ne_zero N hp0) Q) :=
    (MvPowerSeries.map_iterateFrobenius_expand p hp0 Q N).symm
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl; apply hne; simp at hab; simp [hab]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h; push Not at h; exact hb (Finsupp.ext h)
    have hbi : b i < p ^ N := lt_of_le_of_lt (by rw [← hab]; simp) (hm i)
    have hnd : ¬ p ^ N ∣ b i := fun hd => hi (Nat.eq_zero_of_dvd_of_lt hd hbi)
    rw [hQ, MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_of_not_dvd _ _ _ hnd, map_zero,
      mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)) h

def geomSum (p N : ℕ) : ℕ := ∑ m ∈ Finset.range N, p ^ m

lemma geomSum_add_one_le (M : ℕ) : geomSum p M + 1 ≤ p ^ M := by
  have h2 := hp.out.two_le
  induction M with
  | zero => simp [geomSum]
  | succ M ih =>
    simp only [geomSum, Finset.sum_range_succ] at ih ⊢
    rw [pow_succ]
    nlinarith [Nat.one_le_pow M p hp.out.pos]

lemma exists_forall_lt_pow_and_geomSum_le (I : Fin n →₀ ℕ) : ∃ N, (∀ i, I i < p ^ N) ∧ geomSum p N ≤ 2 * I.degree := by
  have h1 := hp.out.one_lt
  by_cases hd : I.degree = 0
  · refine ⟨0, fun i => ?_, by simp [geomSum]⟩
    have := Finsupp.le_degree i I
    simp; omega
  · refine ⟨Nat.log p I.degree + 1, fun i => ?_, ?_⟩
    · exact lt_of_le_of_lt (Finsupp.le_degree i I) (Nat.lt_pow_succ_log_self h1 _)
    · have a := geomSum_add_one_le (p := p) (Nat.log p I.degree)
      have b := Nat.pow_log_le_self p hd
      simp only [geomSum, Finset.sum_range_succ] at a ⊢
      omega

variable (v : Valuation K ℝ≥0) (τ : Fin n → K)

lemma powProd_add_smul_mul_pow_eq (N : ℕ) (J : Fin n → ℕ) (I : Fin n → Fin p) (a : K) :
    powProd τ (J + p ^ N • fun i => (I i : ℕ)) * a ^ p ^ (N + 1) =
      powProd τ J * (evalMonomial τ I * a ^ p) ^ p ^ N := by
  rw [powProd_add, powProd_smul, mul_pow, ← pow_mul, pow_succ', mul_comm p (p ^ N)]
  simp only [evalMonomial, powProd]
  ring

lemma exists_powProd_decomposition_of_isOrthoPBasis {c : ℝ≥0} (hO : IsOrthoPBasis v p τ c) (N : ℕ) (g : K) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → Fin n → ℕ) (b : ι → K),
      g = ∑ t, powProd τ (J t) * b t ^ p ^ N ∧
      ∀ t, v (powProd τ (J t) * b t ^ p ^ N) ≤ c ^ geomSum p N * v g := by
  induction N with
  | zero => exact ⟨Unit, inferInstance, fun _ => 0, fun _ => g, by simp [powProd_zero],
      fun _ => by simp [powProd_zero, geomSum]⟩
  | succ N ih =>
    obtain ⟨ι, _, J, b, hg, hb⟩ := ih
    choose a ha1 ha2 using fun t => hO.2 (b t)
    refine ⟨ι × (Fin n → Fin p), inferInstance, fun x => J x.1 + p ^ N • fun i => (x.2 i : ℕ),
      fun x => a x.1 x.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [powProd_add_smul_mul_pow_eq]
      conv_lhs => rw [hg]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, ← sum_pow_char_pow, ← ha1 t]
    · rintro ⟨t, I⟩
      simp only
      rw [powProd_add_smul_mul_pow_eq, map_mul, map_pow]
      have h1 := ha2 t I
      have h2 := hb t
      rw [map_mul, map_pow] at h2
      calc v (powProd τ (J t)) * v (evalMonomial τ I * a t I ^ p) ^ p ^ N
          ≤ v (powProd τ (J t)) * (c * v (b t)) ^ p ^ N := by gcongr
        _ = c ^ p ^ N * (v (powProd τ (J t)) * v (b t) ^ p ^ N) := by ring
        _ ≤ c ^ p ^ N * (c ^ geomSum p N * v g) := by gcongr
        _ = c ^ geomSum p (N + 1) * v g := by
          simp only [geomSum, Finset.sum_range_succ]; rw [pow_add]; ring

theorem valuation_coeff_taylorMap_mul_prod_le {k : Type u} [Field k] [Algebra k K] (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (c : ℝ≥0) (hc : 1 ≤ c) (hO : IsOrthoPBasis v p τ c) (g : K) (I : Fin n →₀ ℕ) :
    v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g := by
  obtain ⟨N, hN, he⟩ := exists_forall_lt_pow_and_geomSum_le (p := p) I
  obtain ⟨ι, _, J, b, hg, hb⟩ := exists_powProd_decomposition_of_isOrthoPBasis v τ hO N g
  have hTm : ∀ f : Fin n → ℕ, T (powProd τ f) =
      ∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ f i := by
    intro f; simp [powProd, map_prod, map_pow, hT1]
  have hcoef : MvPowerSeries.coeff I (T g) = ∑ t, MvPowerSeries.coeff I
      (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J t i) * b t ^ p ^ N := by
    conv_lhs => rw [hg]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, hTm, coeff_mul_pow_char_pow N _ _ I hN, hT0]
  have hprod : ∏ i, v (τ i) ^ I i = v (powProd τ I) := by simp [powProd, map_prod, map_pow]
  rw [hprod, ← map_mul, hcoef, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro t _
  have h1 := isCoeffBounded_prod_C_add_X_pow v τ (J t) I
  have h2 := hb t
  calc v (MvPowerSeries.coeff I (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J t i) *
        b t ^ p ^ N * powProd τ I)
      = v (MvPowerSeries.coeff I (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J t i) *
        powProd τ I) * v (b t ^ p ^ N) := by rw [← map_mul]; ring_nf
    _ ≤ v (powProd τ (J t)) * v (b t ^ p ^ N) := by gcongr
    _ = v (powProd τ (J t) * b t ^ p ^ N) := (map_mul _ _ _).symm
    _ ≤ c ^ geomSum p N * v g := h2
    _ ≤ c ^ (2 * I.degree) * v g := by gcongr

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end PowerProductDecomposition

section TaylorDerivation

open IntermediateField

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

lemma coeff_single_one_mul (l : Fin n) (A B : MvPowerSeries (Fin n) K) :
    MvPowerSeries.coeff (Finsupp.single l 1) (A * B) =
      MvPowerSeries.constantCoeff A * MvPowerSeries.coeff (Finsupp.single l 1) B +
      MvPowerSeries.coeff (Finsupp.single l 1) A * MvPowerSeries.constantCoeff B := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

noncomputable def taylorDerivation (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (l : Fin n) : Derivation k K K where
  toFun g := MvPowerSeries.coeff (Finsupp.single l 1) (T g)
  map_add' a b := by simp
  map_smul' c a := by
    show MvPowerSeries.coeff _ (T (c • a)) = c • MvPowerSeries.coeff _ (T a)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul]
  map_one_eq_zero' := by
    show MvPowerSeries.coeff _ (T 1) = 0
    rw [map_one, MvPowerSeries.coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  leibniz' a b := by
    show MvPowerSeries.coeff _ (T (a * b)) =
      a • MvPowerSeries.coeff _ (T b) + b • MvPowerSeries.coeff _ (T a)
    rw [map_mul, coeff_single_one_mul, hT0, hT0, smul_eq_mul, smul_eq_mul]
    ring

variable (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g)

lemma taylorDerivation_apply (l : Fin n) (g : K) :
    taylorDerivation T hT0 l g = MvPowerSeries.coeff (Finsupp.single l 1) (T g) := rfl

lemma taylorDerivation_apply_coord (τ : Fin n → K) (hT1 : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (l j : Fin n) : taylorDerivation T hT0 l (τ j) = if j = l then 1 else 0 := by
  classical
  rw [taylorDerivation_apply, hT1, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add]
  by_cases h : j = l
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro h'
    have := congrArg (fun f => f l) h'
    simp [h] at this

lemma derivation_pow_char_eq_zero {p : ℕ} [CharP K p] (D : Derivation k K K) (a : K) : D (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

def derivationKernel (D : Derivation k K K) : IntermediateField k K where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  add_mem' {a b} ha hb := by simp_all
  algebraMap_mem' c := by simp
  inv_mem' x hx := by
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : D (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hx, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h0

lemma mem_derivationKernel_iff (D : Derivation k K K) (x : K) : x ∈ derivationKernel D ↔ D x = 0 := Iff.rfl

noncomputable def pthPowerField [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP K p] : IntermediateField k K :=
  Subfield.toIntermediateField (frobenius K p).fieldRange (fun c => by
    have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
    obtain ⟨d, hd⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p 1 c
    exact ⟨algebraMap k K d, by rw [frobenius_def, ← map_pow, ← pow_one p, hd]⟩)

lemma mem_pthPowerField_iff [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    x ∈ pthPowerField (k := k) p ↔ ∃ y, y ^ p = x := by
  simp [pthPowerField, Subfield.toIntermediateField, frobenius_def]

def SupportLE (Q : MvPowerSeries (Fin n) K) (e : Fin n →₀ ℕ) : Prop :=
  ∀ m, MvPowerSeries.coeff m Q ≠ 0 → m ≤ e

lemma eq_of_le_of_le_of_add_eq {a b e f : Fin n →₀ ℕ} (ha : a ≤ e) (hb : b ≤ f) (h : a + b = e + f) :
    a = e := by
  ext i
  have h1 := ha i; have h2 := hb i
  have h3 := congrArg (fun g => g i) h
  simp only [Finsupp.coe_add, Pi.add_apply] at h3
  omega

lemma supportLE_mul {A B : MvPowerSeries (Fin n) K} {e f} (hA : SupportLE A e) (hB : SupportLE B f) :
    SupportLE (A * B) (e + f) := by
  classical
  intro m hm
  rw [MvPowerSeries.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  rw [← hab]
  exact add_le_add (hA a (left_ne_zero_of_mul hne)) (hB b (right_ne_zero_of_mul hne))

lemma coeff_add_mul_of_supportLE {A B : MvPowerSeries (Fin n) K} {e f} (hA : SupportLE A e) (hB : SupportLE B f) :
    MvPowerSeries.coeff (e + f) (A * B) = MvPowerSeries.coeff e A * MvPowerSeries.coeff f B := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (e, f)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra h
    have ha := hA a (left_ne_zero_of_mul h)
    have hb := hB b (right_ne_zero_of_mul h)
    have h1 := eq_of_le_of_le_of_add_eq ha hb hab
    have h2 : b = f := by
      subst h1; ext i; have := congrArg (fun g => g i) hab; simp only [Finsupp.coe_add,
        Pi.add_apply] at this; omega
    exact hne (Prod.ext h1 h2)
  · intro h; exfalso; apply h; simp

lemma supportLE_one : SupportLE (1 : MvPowerSeries (Fin n) K) 0 := by
  classical
  intro m hm; rw [MvPowerSeries.coeff_one] at hm; split_ifs at hm with h
  · rw [h]
  · exact absurd rfl hm

lemma supportLE_C_add_X (a : K) (i : Fin n) :
    SupportLE (MvPowerSeries.C a + MvPowerSeries.X i) (Finsupp.single i 1) := by
  classical
  intro m hm
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X] at hm
  by_cases h0 : m = 0
  · rw [h0]; exact zero_le
  · rw [if_neg h0, zero_add] at hm
    split_ifs at hm with h1
    · rw [h1]
    · exact absurd rfl hm

lemma coeff_single_C_add_X (a : K) (i : Fin n) :
    MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.C a + MvPowerSeries.X i) = 1 := by
  classical
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    if_neg (Finsupp.single_ne_zero.mpr one_ne_zero)]
  simp

lemma supportLE_pow_and_coeff_pow_eq_one {A : MvPowerSeries (Fin n) K} {e} (hA : SupportLE A e) (ht : MvPowerSeries.coeff e A = 1)
    (j : ℕ) : SupportLE (A ^ j) (j • e) ∧ MvPowerSeries.coeff (j • e) (A ^ j) = 1 := by
  classical
  induction j with
  | zero => simp only [pow_zero, zero_smul]; exact ⟨supportLE_one, by simp⟩
  | succ j ih =>
    rw [pow_succ, succ_nsmul]
    exact ⟨supportLE_mul ih.1 hA, by rw [coeff_add_mul_of_supportLE ih.1 hA, ih.2, ht, one_mul]⟩

noncomputable def exponentFinsupp (J : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm J

lemma supportLE_prod_and_coeff_exponentFinsupp_eq_one (τ : Fin n → K) (J : Fin n → ℕ) :
    SupportLE (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) (exponentFinsupp J) ∧
    MvPowerSeries.coeff (exponentFinsupp J) (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) = 1 := by
  classical
  have key : ∀ s : Finset (Fin n),
      SupportLE (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i)
        (∑ i ∈ s, J i • Finsupp.single i 1) ∧
      MvPowerSeries.coeff (∑ i ∈ s, J i • Finsupp.single i 1)
        (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact ⟨supportLE_one, by simp⟩
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hp := supportLE_pow_and_coeff_pow_eq_one (supportLE_C_add_X (τ a) a) (coeff_single_C_add_X (τ a) a) (J a)
      exact ⟨supportLE_mul hp.1 ih.1, by rw [coeff_add_mul_of_supportLE hp.1 ih.1, hp.2, ih.2, one_mul]⟩
  have hJ : (∑ i, J i • Finsupp.single i 1 : Fin n →₀ ℕ) = exponentFinsupp J := by
    ext j; simp [exponentFinsupp, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [← hJ]; exact key Finset.univ

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end TaylorDerivation

section MonomialExpansionUniqueness

open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

lemma exponentFinsupp_apply (J : Fin n → ℕ) (i : Fin n) : exponentFinsupp J i = J i := by simp [exponentFinsupp]

lemma eq_of_le_of_degree_le {m f : Fin n →₀ ℕ} (h : m ≤ f) (hd : f.degree ≤ m.degree) : m = f := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ f i := by
    by_contra h'
    push Not at h'
    exact hne (Finsupp.ext h')
  have hlt : m.degree < f.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩
  omega

theorem eq_zero_of_sum_evalMonomial_mul_pow_eq_zero {p : ℕ} [Fact p.Prime] [CharP K p] (τ : Fin n → K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (a : (Fin n → Fin p) → K) (ha : ∑ I, evalMonomial τ I * a I ^ p = 0) : a = 0 := by
  classical
  by_contra hne
  set S := Finset.univ.filter (fun I => a I ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨I, hI⟩ : ∃ I, a I ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact ⟨I, by simp [S, hI]⟩
  obtain ⟨I0, hI0, hmax⟩ := Finset.exists_max_image S
    (fun I : Fin n → Fin p => (exponentFinsupp (fun i => (I i : ℕ))).degree) hS
  set m := exponentFinsupp (fun i => (I0 i : ℕ))
  have hm : ∀ i, m i < p ^ 1 := fun i => by rw [exponentFinsupp_apply, pow_one]; exact (I0 i).isLt
  have hTm : ∀ I : Fin n → Fin p, T (evalMonomial τ I) =
      ∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ (I i : ℕ) := by
    intro I
    simp [evalMonomial, map_prod, map_pow, hT1]
  have key := congrArg (fun x => MvPowerSeries.coeff m (T x)) ha
  simp only [map_sum, map_zero, map_mul, map_pow] at key
  have hterm : ∀ I : Fin n → Fin p, MvPowerSeries.coeff m (T (evalMonomial τ I) * T (a I) ^ p) =
      MvPowerSeries.coeff m (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ (I i : ℕ)) *
        a I ^ p := by
    intro I
    have := coeff_mul_pow_char_pow (p := p) 1 (T (evalMonomial τ I)) (T (a I)) m hm
    rw [pow_one] at this
    rw [this, hT0, hTm]
  simp only [hterm] at key
  rw [Finset.sum_eq_single I0, (supportLE_prod_and_coeff_exponentFinsupp_eq_one τ (fun i => (I0 i : ℕ))).2, one_mul] at key
  · have : a I0 ≠ 0 := by simpa [S] using hI0
    exact this (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp key)
  · intro I _ hI
    by_cases haI : a I = 0
    · rw [haI, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
    · by_contra h
      have hle := (supportLE_prod_and_coeff_exponentFinsupp_eq_one τ (fun i => (I i : ℕ))).1 m (left_ne_zero_of_mul h)
      have hd := hmax I (by simp [S, haI])
      have := eq_of_le_of_degree_le hle hd
      apply hI
      funext i
      have := congrArg (fun g => g i) this
      simp only [m, exponentFinsupp_apply] at this
      exact Fin.ext this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end MonomialExpansionUniqueness
