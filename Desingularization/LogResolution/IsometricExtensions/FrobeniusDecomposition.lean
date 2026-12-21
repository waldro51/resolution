module

public import Desingularization.LogResolution.IsometricExtensions.FormalInverseCoeffBounds
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section BoxVanishingIdeal

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {σ : Type} {R : Type*} [CommRing R]

def boxVanishingIdeal (σ : Type) (R : Type*) [CommRing R] (q : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {a | ∀ K : σ →₀ ℕ, (∀ i, K i < q) → coeff K a = 0}
  add_mem' {a b} ha hb K hK := by simp [ha K hK, hb K hK]
  zero_mem' K _ := by simp
  smul_mem' c a ha K hK := by
    classical
    show coeff K (c * a) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hle : x.2 ≤ K := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [← hx]; exact le_add_self
    rw [ha x.2 fun i => lt_of_le_of_lt (hle i) (hK i), mul_zero]

lemma mem_boxVanishingIdeal {q : ℕ} {a : MvPowerSeries σ R} :
    a ∈ boxVanishingIdeal σ R q ↔ ∀ K : σ →₀ ℕ, (∀ i, K i < q) → coeff K a = 0 := Iff.rfl

lemma charP (p : ℕ) [CharP R p] : CharP (MvPowerSeries σ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries σ R))
    (fun a b h => by simpa using congrArg constantCoeff h) p

lemma pow_char_pow_mem_boxVanishingIdeal {p : ℕ} [Fact p.Prime] [CharP R p] (N : ℕ) {x : MvPowerSeries σ R}
    (hx : constantCoeff x = 0) : x ^ p ^ N ∈ boxVanishingIdeal σ R (p ^ N) := by
  classical
  have : ExpChar R p := ExpChar.prime (Fact.out)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro K hK
  rw [← map_iterateFrobenius_expand p hp x N, coeff_map]
  by_cases h0 : K = 0
  · subst h0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, hx, map_zero]
  · obtain ⟨i, hi⟩ : ∃ i, K i ≠ 0 := by
      by_contra h; push Not at h; exact h0 (Finsupp.ext h)
    rw [coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp) x (i := i), map_zero]
    exact fun hd => hi (Nat.eq_zero_of_dvd_of_lt hd (hK i))

lemma pow_char_pow_sub_C_mem_boxVanishingIdeal {p : ℕ} [Fact p.Prime] [CharP R p] (N : ℕ) (a : MvPowerSeries σ R) :
    a ^ p ^ N - C (constantCoeff a ^ p ^ N) ∈ boxVanishingIdeal σ R (p ^ N) := by
  haveI := charP (σ := σ) (R := R) p
  have e : a ^ p ^ N - C (constantCoeff a ^ p ^ N) = (a - C (constantCoeff a)) ^ p ^ N := by
    rw [sub_pow_char_pow, map_pow]
  rw [e]
  exact pow_char_pow_mem_boxVanishingIdeal N (by simp)

def vanishingBelowDegreeIdeal (σ : Type) (R : Type*) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {a | ∀ K : σ →₀ ℕ, K.degree < n → coeff K a = 0}
  add_mem' {a b} ha hb K hK := by simp [ha K hK, hb K hK]
  zero_mem' K _ := by simp
  smul_mem' c a ha K hK := by
    classical
    show coeff K (c * a) = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hle : x.2 ≤ K := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [← hx]; exact le_add_self
    have : x.2.degree ≤ K.degree := Finsupp.degree_mono hle
    rw [ha x.2 (lt_of_le_of_lt this hK), mul_zero]

lemma vanishingBelowDegreeIdeal_mul_le (m n : ℕ) : vanishingBelowDegreeIdeal σ R m * vanishingBelowDegreeIdeal σ R n ≤ vanishingBelowDegreeIdeal σ R (m + n) := by
  classical
  rw [Ideal.mul_le]
  intro a ha b hb K hK
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < m
  · rw [ha x.1 h1, zero_mul]
  · rw [hb x.2 (by omega), mul_zero]

lemma vanishingBelowDegreeIdeal_one_pow_le (n : ℕ) : vanishingBelowDegreeIdeal σ R 1 ^ n ≤ vanishingBelowDegreeIdeal σ R n := by
  induction n with
  | zero => intro a _ K hK; exact absurd hK (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    exact le_trans (Ideal.mul_mono_left ih) (by simpa using vanishingBelowDegreeIdeal_mul_le (σ := σ) (R := R) n 1)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {O : Type*} [CommRing O] {A : Type*} [CommRing A]

lemma eval₂_add_sub_eval₂_mem_span_and_taylor_sq (φ : O →+* A) (F : MvPolynomial σ O) (y d : σ → A) :
    MvPolynomial.eval₂ φ (y + d) F - MvPolynomial.eval₂ φ y F ∈ Ideal.span (Set.range d) ∧
    MvPolynomial.eval₂ φ (y + d) F - MvPolynomial.eval₂ φ y F -
      ∑ i, d i * MvPolynomial.eval₂ φ y (MvPolynomial.pderiv i F) ∈
      Ideal.span (Set.range d) ^ 2 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    constructor
    · have := Ideal.add_mem _ hF.1 hG.1
      convert this using 1; simp only [MvPolynomial.eval₂_add]; ring
    · have := Ideal.add_mem _ hF.2 hG.2
      convert this using 1
      simp only [MvPolynomial.eval₂_add, map_add, mul_add, Finset.sum_add_distrib]; ring
  | mul_X F n hF =>
    set 𝔡 := Ideal.span (Set.range d)
    have hdn : d n ∈ 𝔡 := Ideal.subset_span ⟨n, rfl⟩
    have hs : ∑ i, d i * MvPolynomial.eval₂ φ y (MvPolynomial.pderiv i (F * MvPolynomial.X n)) =
        y n * ∑ i, d i * MvPolynomial.eval₂ φ y (MvPolynomial.pderiv i F) +
          d n * MvPolynomial.eval₂ φ y F := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.single_apply, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
    constructor
    · have := Ideal.add_mem _ (Ideal.mul_mem_right (y n) _ hF.1)
        (Ideal.mul_mem_left _ (MvPolynomial.eval₂ φ (y + d) F) hdn)
      convert this using 1
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.add_apply]; ring
    · have h2 : (MvPolynomial.eval₂ φ (y + d) F - MvPolynomial.eval₂ φ y F) * d n ∈ 𝔡 ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul hF.1 hdn
      have := Ideal.add_mem _ (Ideal.mul_mem_left _ (y n) hF.2) h2
      convert this using 1
      rw [hs]; simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.add_apply]; ring

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end BoxVanishingIdeal

section EvalWithCoeffMap

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {O : Type*} [CommRing O] {R : Type*} [CommRing R] [CharP R p]

def IsEvalWithPowCoeffs (p : ℕ) (x : Fin j → O) (N : ℕ) (f : O) (F : MvPolynomial (Fin j) O) : Prop :=
  (∀ K, ∃ b : O, F.coeff K = b ^ p ^ N) ∧ MvPolynomial.aeval x F = f

noncomputable def evalWithCoeffMap (ψ : O →+* R) (y : Fin j → MvPowerSeries (Fin j) R)
    (F : MvPolynomial (Fin j) O) : MvPowerSeries (Fin j) R :=
  MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y F

omit [Fact p.Prime] [CharP R p] in
lemma evalWithCoeffMap_eq_eval₂ (ψ : O →+* R) (y : Fin j → MvPowerSeries (Fin j) R) (F : MvPolynomial (Fin j) O) :
    evalWithCoeffMap ψ y F = MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y F := rfl

lemma sub_evalWithCoeffMap_mem_boxVanishingIdeal (x : Fin j → O) (Φ : O →+* MvPowerSeries (Fin j) R) (ψ : O →+* R)
    (hψ : ∀ f, constantCoeff (Φ f) = ψ f) {N : ℕ} {f : O} {F : MvPolynomial (Fin j) O}
    (hF : IsEvalWithPowCoeffs p x N f F) : Φ f - evalWithCoeffMap ψ (fun i => Φ (x i)) F ∈ boxVanishingIdeal (Fin j) R (p ^ N) := by
  classical
  rw [← hF.2, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, evalWithCoeffMap, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun K _ => ?_
  obtain ⟨b, hb⟩ := hF.1 K
  have h := Ideal.mul_mem_right (∏ i, Φ (x i) ^ K i) _ (pow_char_pow_sub_C_mem_boxVanishingIdeal (σ := Fin j) N (Φ b))
  convert h using 1
  simp only [RingHom.comp_apply, hb, map_pow, Algebra.algebraMap_self, RingHom.id_apply, ← hψ,
    Function.comp_apply]
  ring

omit [Fact p.Prime] [CharP R p] in
lemma le_sup_pow_of_le_sup_sq {A : Type*} [CommRing A] (L I : Ideal A) (h : I ≤ L ⊔ I ^ 2) (n : ℕ) :
    I ≤ L ⊔ I ^ (n + 2) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hA : I * L ≤ L ⊔ I ^ (n + 1 + 2) := le_trans Ideal.mul_le_right le_sup_left
    have hB : I * I ^ (n + 2) ≤ L ⊔ I ^ (n + 1 + 2) := by
      rw [← pow_succ', show n + 2 + 1 = n + 1 + 2 by omega]; exact le_sup_right
    have hC : I * I ≤ L ⊔ I ^ (n + 1 + 2) :=
      le_trans (Ideal.mul_mono_right ih) (by rw [Ideal.mul_sup]; exact sup_le hA hB)
    refine le_trans h (sup_le le_sup_left ?_)
    rw [pow_two]; exact hC

omit [Fact p.Prime] [CharP R p] in
lemma mem_sup_vanishingBelowDegreeIdeal_of_isUnit_det (L : Ideal (MvPowerSeries (Fin j) R)) (d : Fin j → MvPowerSeries (Fin j) R)
    (M : Matrix (Fin j) (Fin j) (MvPowerSeries (Fin j) R)) (hdet : IsUnit M.det)
    (hrow : ∀ m, ∑ i, M m i * d i ∈ L ⊔ Ideal.span (Set.range d) ^ 2)
    (hd0 : ∀ i, constantCoeff (d i) = 0) (i : Fin j) (n : ℕ) :
    d i ∈ L ⊔ vanishingBelowDegreeIdeal (Fin j) R n := by
  classical
  have hsub : Ideal.span (Set.range d) ≤ L ⊔ Ideal.span (Set.range d) ^ 2 := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : M.det * d k ∈ L ⊔ Ideal.span (Set.range d) ^ 2 := by
      have e : M.adjugate.mulVec (M.mulVec d) = M.det • d := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have := congrFun e k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hrow m)
    obtain ⟨u, hu'⟩ := hdet
    have : d k = ↑u⁻¹ * (M.det * d k) := by rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ hk
  have hpow := le_sup_pow_of_le_sup_sq L _ hsub
  have hd1 : Ideal.span (Set.range d) ≤ vanishingBelowDegreeIdeal (Fin j) R 1 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩ K hK
    have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
    subst this
    rw [coeff_zero_eq_constantCoeff_apply]; exact hd0 i
  have hpw : ∀ n : ℕ, Ideal.span (Set.range d) ^ n ≤ vanishingBelowDegreeIdeal (Fin j) R 1 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hd1
  have h1 := hpow n (Ideal.subset_span ⟨i, rfl⟩)
  refine (sup_le_sup_left (le_trans (hpw (n + 2)) (le_trans (vanishingBelowDegreeIdeal_one_pow_le (n + 2)) ?_)) L) h1
  intro a ha K hK; exact ha K (by omega)

theorem ringHom_ext_of_isUnit_det_of_map_eq (x β : Fin j → O) (D : Matrix (Fin j) (Fin j) O)
    (hdec : ∀ N (f : O), ∃ F, IsEvalWithPowCoeffs p x N f F)
    (hder : ∀ N m, ∃ F, IsEvalWithPowCoeffs p x (N + 1) (β m) F ∧
      ∀ i, D m i = MvPolynomial.aeval x (MvPolynomial.pderiv i F))
    (Φ₁ Φ₂ : O →+* MvPowerSeries (Fin j) R)
    (hc : ∀ f, constantCoeff (Φ₁ f) = constantCoeff (Φ₂ f))
    (hβ : ∀ m, Φ₁ (β m) = Φ₂ (β m))
    (hu : IsUnit (constantCoeff (Φ₁ D.det))) : Φ₁ = Φ₂ := by
  classical
  obtain ⟨ψ, hψ₁⟩ : ∃ ψ : O →+* R, ∀ f, constantCoeff (Φ₁ f) = ψ f :=
    ⟨(constantCoeff : MvPowerSeries (Fin j) R →+* R).comp Φ₁, fun _ => rfl⟩
  have hψ₂ : ∀ f, constantCoeff (Φ₂ f) = ψ f := fun f => (hc f).symm ▸ hψ₁ f
  obtain ⟨y₁, hy₁⟩ : ∃ y : Fin j → MvPowerSeries (Fin j) R, y = fun i => Φ₁ (x i) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : Fin j → MvPowerSeries (Fin j) R, y = fun i => Φ₂ (x i) := ⟨_, rfl⟩
  have hy : y₂ + (y₁ - y₂) = y₁ := by abel
  have hd0 : ∀ i, constantCoeff ((y₁ - y₂) i) = 0 := fun i => by
    simp [hy₁, hy₂, hc]
  have key : ∀ N i, (y₁ - y₂) i ∈ boxVanishingIdeal (Fin j) R (p ^ (N + 1)) := by
    intro N
    choose F hF hD using hder N
    have hrow : ∀ m, ∑ i, (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) m i *
        (y₁ - y₂) i ∈ boxVanishingIdeal (Fin j) R (p ^ (N + 1)) ⊔ Ideal.span (Set.range (y₁ - y₂)) ^ 2 := by
      intro m
      have e1 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₁ ψ hψ₁ (hF m)
      have e2 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₂ ψ hψ₂ (hF m)
      rw [← hy₁] at e1; rw [← hy₂] at e2
      have t := (eval₂_add_sub_eval₂_mem_span_and_taylor_sq ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) (F m) y₂ (y₁ - y₂)).2
      rw [hy] at t
      have h3 : evalWithCoeffMap ψ y₁ (F m) - evalWithCoeffMap ψ y₂ (F m) ∈ boxVanishingIdeal (Fin j) R (p ^ (N + 1)) := by
        have := Ideal.sub_mem _ e2 e1
        convert this using 1; rw [hβ m]; ring
      have e : ∑ i, (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) m i *
          (y₁ - y₂) i = (evalWithCoeffMap ψ y₁ (F m) - evalWithCoeffMap ψ y₂ (F m)) -
          (evalWithCoeffMap ψ y₁ (F m) - evalWithCoeffMap ψ y₂ (F m) -
            ∑ i, (y₁ - y₂) i * evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) := by
        rw [sub_sub_cancel]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left h3) (Ideal.mem_sup_right t)
    have hM0 : ∀ m i, constantCoeff (evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) = ψ (D m i) := by
      intro m i
      rw [hD m i, evalWithCoeffMap, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      have h1 : (constantCoeff : MvPowerSeries (Fin j) R →+* R).comp
          ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) = ψ.comp (algebraMap O O) := by
        ext a; simp
      have h2 : (fun i => (constantCoeff : MvPowerSeries (Fin j) R →+* R) (y₂ i)) =
          fun i => ψ (x i) := by
        funext i; simp [hy₂, hψ₂]
      rw [h1, h2]
    have hdet : IsUnit (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))).det := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
      have : (constantCoeff : MvPowerSeries (Fin j) R →+* R).mapMatrix
          (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) = ψ.mapMatrix D := by
        ext m i; simp [hM0]
      rw [this, ← RingHom.map_det, ← hψ₁]; exact hu
    intro i
    rw [mem_boxVanishingIdeal]
    intro K hK
    have h := mem_sup_vanishingBelowDegreeIdeal_of_isUnit_det _ _ _ hdet hrow hd0 i (K.degree + 1)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    rw [← hab, map_add, ha K hK, hb K (by omega), add_zero]
  refine RingHom.ext fun f => MvPowerSeries.ext fun K => ?_
  have hN : ∀ i, K i < p ^ (∑ i, K i + 1) := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (K i)) (Finset.mem_univ i))
      (lt_of_lt_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ _)))
  obtain ⟨F, hF⟩ := hdec (∑ i, K i + 1) f
  have e1 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₁ ψ hψ₁ hF
  have e2 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₂ ψ hψ₂ hF
  rw [← hy₁] at e1; rw [← hy₂] at e2
  have t := (eval₂_add_sub_eval₂_mem_span_and_taylor_sq ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) F y₂ (y₁ - y₂)).1
  rw [hy] at t
  have hspan : Ideal.span (Set.range (y₁ - y₂)) ≤ boxVanishingIdeal (Fin j) R (p ^ (∑ i, K i + 1)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact key _ i
  have h := Ideal.add_mem _ (Ideal.sub_mem _ e1 e2) (hspan t)
  have e : Φ₁ f - evalWithCoeffMap ψ y₁ F - (Φ₂ f - evalWithCoeffMap ψ y₂ F) +
      (MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y₁ F -
        MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y₂ F) =
      Φ₁ f - Φ₂ f := by rw [← evalWithCoeffMap_eq_eval₂, ← evalWithCoeffMap_eq_eval₂]; ring
  rw [e] at h
  have := h K hN
  rwa [map_sub, sub_eq_zero] at this

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end EvalWithCoeffMap

section FrobeniusDecomposition

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type*} [CommRing P]

noncomputable def exponentBox (j q : ℕ) : Finset (Fin j →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => q - 1)

omit hp in
lemma mem_exponentBox {q : ℕ} (hq : 0 < q) {I : Fin j →₀ ℕ} : I ∈ exponentBox j q ↔ ∀ i, I i < q := by
  simp only [exponentBox, Finset.mem_Iic, Finsupp.le_def, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact forall_congr' fun i => by omega

noncomputable def exponentClassPart (q : ℕ) (I : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  fun K => coeff (q • K + I) f

omit hp in
lemma coeff_exponentClassPart (q : ℕ) (I K : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) :
    coeff K (exponentClassPart q I f) = coeff (q • K + I) f := rfl

omit hp in
lemma eq_sum_monomial_mul_expand_exponentClassPart {q : ℕ} (hq : q ≠ 0) (f : MvPowerSeries (Fin j) P) :
    f = ∑ I ∈ exponentBox j q, monomial I 1 * expand q hq (exponentClassPart q I f) := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero hq
  ext M
  rw [map_sum]
  simp_rw [coeff_monomial_mul, one_mul]
  set I0 : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M i % q with hI0def
  set Mq : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M i / q with hMqdef
  have hM : M = q • Mq + I0 := by
    ext i; simp [I0, Mq, Nat.div_add_mod]
  have hI0 : I0 ∈ exponentBox j q := (mem_exponentBox hq0).2 fun i => by simp [I0]; exact Nat.mod_lt _ hq0
  have hle : I0 ≤ M := by rw [hM]; exact le_add_self
  rw [Finset.sum_eq_single I0]
  · rw [if_pos hle, show M - I0 = q • Mq by rw [hM, add_tsub_cancel_right], coeff_expand_smul,
      coeff_exponentClassPart, ← hM]
  · intro I hI hne
    split_ifs with hIM
    · obtain ⟨i, hi⟩ : ∃ i, I i ≠ I0 i := by
        by_contra h; push Not at h; exact hne (Finsupp.ext h)
      apply coeff_expand_of_not_dvd q hq _ (i := i)
      intro hd
      apply hi
      have hIi := ((mem_exponentBox hq0).1 hI) i
      have hMi : I i ≤ M i := hIM i
      rw [Finsupp.tsub_apply] at hd
      obtain ⟨c, hc⟩ := hd
      have : M i = I i + q * c := by omega
      simp only [I0, Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIi]
    · rfl
  · intro h; exact absurd hI0 h

variable [CharP P p] [PerfectRing P p]

noncomputable def frobeniusRootPart (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (I : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  map ((iterateFrobeniusEquiv P p N).symm : P →+* P) (exponentClassPart (p ^ N) I f)

lemma frobeniusRootPart_pow_eq_expand (N : ℕ) (I : Fin j →₀ ℕ) (f : MvPowerSeries (Fin j) P) :
    frobeniusRootPart p N I f ^ p ^ N = expand (p ^ N) (pow_ne_zero N hp.out.ne_zero) (exponentClassPart (p ^ N) I f) := by
  have : ExpChar P p := ExpChar.prime hp.out
  rw [← map_iterateFrobenius_expand p hp.out.ne_zero (frobeniusRootPart p N I f) N, frobeniusRootPart, map_expand, map_map]
  have hid : (iterateFrobenius P p N).comp ((iterateFrobeniusEquiv P p N).symm : P →+* P) =
      RingHom.id P := by
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, ← coe_iterateFrobeniusEquiv]
    exact (iterateFrobeniusEquiv P p N).apply_symm_apply a
  rw [hid, map_id]; rfl

noncomputable def frobeniusDecomposition (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p] (N : ℕ)
    (f : MvPowerSeries (Fin j) P) : MvPolynomial (Fin j) (MvPowerSeries (Fin j) P) :=
  ∑ I ∈ exponentBox j (p ^ N), MvPolynomial.monomial I (frobeniusRootPart p N I f ^ p ^ N)

lemma coeff_frobeniusDecomposition (N : ℕ) (f : MvPowerSeries (Fin j) P) (K : Fin j →₀ ℕ) :
    (frobeniusDecomposition p N f).coeff K = if K ∈ exponentBox j (p ^ N) then frobeniusRootPart p N K f ^ p ^ N else 0 := by
  classical
  rw [frobeniusDecomposition, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma isEvalWithPowCoeffs_frobeniusDecomposition (N : ℕ) (f : MvPowerSeries (Fin j) P) :
    IsEvalWithPowCoeffs p (fun i => (X i : MvPowerSeries (Fin j) P)) N f (frobeniusDecomposition p N f) := by
  classical
  constructor
  · intro K
    rw [coeff_frobeniusDecomposition]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨0, by rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]⟩
  · rw [frobeniusDecomposition, map_sum]
    conv_rhs => rw [eq_sum_monomial_mul_expand_exponentClassPart (pow_ne_zero N hp.out.ne_zero) f]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, frobeniusRootPart_pow_eq_expand, ← MvPowerSeries.monomial_one_eq,
      Algebra.algebraMap_self, RingHom.id_apply, mul_comm]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type*} [CommRing S] {O : Type*} [CommRing O]
  [Algebra S O]

noncomputable def mapCoeffsAdd (δ : O →+ O) (G : MvPolynomial σ O) : MvPolynomial σ O :=
  ∑ K ∈ G.support, MvPolynomial.monomial K (δ (G.coeff K))

omit [Fintype σ] [DecidableEq σ] in
lemma coeff_mapCoeffsAdd (δ : O →+ O) (G : MvPolynomial σ O) (K : σ →₀ ℕ) :
    (mapCoeffsAdd δ G).coeff K = δ (G.coeff K) := by
  classical
  rw [mapCoeffsAdd, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

omit [Fintype σ] in
lemma mapCoeffsAdd_C (δ : O →+ O) (a : O) : mapCoeffsAdd δ (MvPolynomial.C a : MvPolynomial σ O) =
    MvPolynomial.C (δ a) := by
  ext K; rw [coeff_mapCoeffsAdd, MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
lemma mapCoeffsAdd_add (δ : O →+ O) (G H : MvPolynomial σ O) : mapCoeffsAdd δ (G + H) = mapCoeffsAdd δ G + mapCoeffsAdd δ H := by
  ext K; simp [coeff_mapCoeffsAdd]

omit [Fintype σ] in
lemma mapCoeffsAdd_mul_X (δ : O →+ O) (G : MvPolynomial σ O) (n : σ) :
    mapCoeffsAdd δ (G * MvPolynomial.X n) = mapCoeffsAdd δ G * MvPolynomial.X n := by
  ext K; rw [coeff_mapCoeffsAdd, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [coeff_mapCoeffsAdd]

lemma derivation_aeval_eq_sum_pderiv_add (δ : Derivation S O O) (x : σ → O) (G : MvPolynomial σ O) :
    δ (MvPolynomial.aeval x G) = ∑ l, MvPolynomial.aeval x (MvPolynomial.pderiv l G) * δ (x l) +
      MvPolynomial.aeval x (mapCoeffsAdd δ.toLinearMap.toAddMonoidHom G) := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [mapCoeffsAdd_C]
    simp [MvPolynomial.aeval_C]
  | add F G hF hG =>
    rw [map_add, map_add, hF, hG, mapCoeffsAdd_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X F n hF =>
    rw [mapCoeffsAdd_mul_X, show MvPolynomial.aeval x (F * MvPolynomial.X n) = MvPolynomial.aeval x F * x n by
      simp, Derivation.leibniz, hF, smul_eq_mul, smul_eq_mul, map_mul (MvPolynomial.aeval x),
      MvPolynomial.aeval_X]
    have hs : ∑ l, MvPolynomial.aeval x (MvPolynomial.pderiv l (F * MvPolynomial.X n)) * δ (x l) =
        x n * ∑ l, MvPolynomial.aeval x (MvPolynomial.pderiv l F) * δ (x l) +
          MvPolynomial.aeval x F * δ (x n) := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.aeval_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
    rw [hs]; ring

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

end FrobeniusDecomposition
