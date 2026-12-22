module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

section SumMulPowTotalDegree

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Dehomogenization

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

lemma totalDegree_C_mul_prod_X_pow_le (a : κ) {e : ℕ} (k : Fin e → ℕ) :
    (C a * ∏ i, (X i : MvPolynomial (Fin e) κ) ^ k i).totalDegree ≤ ∑ i, k i := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_X, mul_one]

lemma exists_monomial_eq_sum_mul_pow {ι : Type} [Fintype ι] (w : ι → κ)
    (hspan : ∀ x : κ, ∃ c : ι → κ, x = ∑ I, w I * c I ^ p) {e : ℕ} (s : Fin e →₀ ℕ) (a : κ) :
    ∃ cc : ι × (Fin e → Fin p) → MvPolynomial (Fin e) κ,
      monomial s a = ∑ x, (C (w x.1) * ∏ k, X k ^ (x.2 k : ℕ)) * cc x ^ p ∧
      ∀ x, (cc x).totalDegree ≤ Finsupp.degree s / p := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨c, hc⟩ := hspan a
  let β₀ : Fin e → Fin p := fun k => ⟨s k % p, Nat.mod_lt _ hp.pos⟩
  let P : MvPolynomial (Fin e) κ := ∏ k, X k ^ (s k / p)
  refine ⟨fun x => if x.2 = β₀ then C (c x.1) * P else 0, ?_, ?_⟩
  · have hmono : monomial s a = C a * ∏ k, (X k : MvPolynomial (Fin e) κ) ^ s k := by
      rw [monomial_eq, Finsupp.prod_fintype]; intro i; rw [pow_zero]
    have hCa : (C a : MvPolynomial (Fin e) κ) = ∑ I, C (w I) * C (c I) ^ p := by
      rw [hc, map_sum]; simp only [map_mul, map_pow]
    have hprod : ∏ k, (X k : MvPolynomial (Fin e) κ) ^ s k =
        (∏ k, X k ^ (β₀ k : ℕ)) * P ^ p := by
      simp only [P, β₀, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      rw [mul_comm (s k / p) p]
      exact (Nat.mod_add_div (s k) p).symm
    have hterm : ∀ x : ι × (Fin e → Fin p),
        (C (w x.1) * ∏ k, X k ^ (x.2 k : ℕ)) * (if x.2 = β₀ then C (c x.1) * P else 0) ^ p =
        if x.2 = β₀ then (C (w x.1) * ∏ k, X k ^ (β₀ k : ℕ)) * (C (c x.1) * P) ^ p else 0 := by
      intro x
      split_ifs with h
      · rw [h]
      · rw [zero_pow hp.ne_zero, mul_zero]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hmono, hCa, hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  · intro x
    dsimp only
    split_ifs
    · refine (totalDegree_C_mul_prod_X_pow_le _ _).trans ?_
      rw [Nat.le_div_iff_mul_le hp.pos, Finset.sum_mul]
      calc ∑ i, s i / p * p ≤ ∑ i, s i := Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        _ = Finsupp.degree s := by
          rw [Finsupp.degree]
          exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
            simpa using hi)).symm
    · simp

lemma exists_eq_sum_mul_pow_with_totalDegree_le {ι : Type} [Fintype ι] (w : ι → κ)
    (hspan : ∀ x : κ, ∃ c : ι → κ, x = ∑ I, w I * c I ^ p) {e : ℕ} (r : MvPolynomial (Fin e) κ) :
    ∃ c : ι × (Fin e → Fin p) → MvPolynomial (Fin e) κ,
      r = ∑ x, (C (w x.1) * ∏ k, X k ^ (x.2 k : ℕ)) * c x ^ p ∧
      ∀ x, (c x).totalDegree ≤ r.totalDegree / p := by
  classical
  have := fun s : Fin e →₀ ℕ => exists_monomial_eq_sum_mul_pow w hspan s (r.coeff s)
  choose cc hcc hdeg using this
  refine ⟨fun x => ∑ s ∈ r.support, cc s x, ?_, ?_⟩
  · conv_lhs => rw [r.as_sum]
    simp_rw [sum_pow_char, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => hcc s
  · intro x
    apply totalDegree_finsetSum_le
    intro s hs
    exact (hdeg s x).trans (Nat.div_le_div_right (le_totalDegree hs))

lemma exists_family_eq_sum_mul_pow_pow {ι : Type} [Fintype ι] (w : ι → κ)
    (hspan : ∀ x : κ, ∃ c : ι → κ, x = ∑ I, w I * c I ^ p) (e d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (b : J → MvPolynomial (Fin e) κ), ∀ r : MvPolynomial (Fin e) κ,
      ∃ c : J → MvPolynomial (Fin e) κ, r = ∑ x, b x * c x ^ p ^ d ∧
        ∀ x, (c x).totalDegree ≤ r.totalDegree / p ^ d := by
  induction d with
  | zero => exact ⟨Unit, inferInstance, fun _ => 1, fun r => ⟨fun _ => r, by simp, fun _ => by simp⟩⟩
  | succ d ih =>
    obtain ⟨J, _, b, hb⟩ := ih
    refine ⟨J × (ι × (Fin e → Fin p)), inferInstance,
      fun x => b x.1 * (C (w x.2.1) * ∏ k, X k ^ (x.2.2 k : ℕ)) ^ p ^ d, ?_⟩
    intro r
    obtain ⟨c, hc, hcd⟩ := hb r
    choose c1 hc1 hc1d using fun x => exists_eq_sum_mul_pow_with_totalDegree_le w hspan (c x)
    refine ⟨fun x => c1 x.1 x.2, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      conv_lhs => rw [hc]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hc1 x, sum_pow_char_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_pow, ← pow_mul, pow_succ]
      ring
    · intro x
      refine (hc1d x.1 x.2).trans ?_
      calc (c x.1).totalDegree / p ≤ (r.totalDegree / p ^ d) / p := Nat.div_le_div_right (hcd x.1)
        _ = r.totalDegree / p ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

end Desingularization.NonarchimedeanAnalysis.Dehomogenization

end SumMulPowTotalDegree

section DenominatorTotalDegree

open MvPolynomial

universe u
namespace Desingularization.NonarchimedeanAnalysis.Dehomogenization

variable {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime]

lemma exists_eq_sum_algebraMap_mul_pow {e : ℕ} {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] {J : Type} [Fintype J]
    (b : J → MvPolynomial (Fin e) κ) (D : ℕ) (hD : 0 < D)
    (hb : ∀ r, ∃ c : J → MvPolynomial (Fin e) κ, r = ∑ x, b x * c x ^ D) (x : F) :
    ∃ c : J → F, x = ∑ j, algebraMap _ F (b j) * c j ^ D := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) κ) x
  obtain ⟨c, hc⟩ := hb (r * s ^ (D - 1))
  have hsF : algebraMap _ F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  refine ⟨fun j => algebraMap _ F (c j) / algebraMap _ F s, ?_⟩
  have hpow : algebraMap _ F s ^ D = algebraMap _ F s ^ (D - 1) * algebraMap _ F s := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have h1 : algebraMap _ F r / algebraMap _ F s =
      algebraMap _ F (r * s ^ (D - 1)) / algebraMap _ F s ^ D := by
    rw [hpow, map_mul, map_pow, mul_comm (algebraMap _ F r),
      mul_div_mul_left _ _ (pow_ne_zero _ hsF)]
  rw [h1, hc, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, div_pow, mul_div_assoc]

theorem exists_denominator_totalDegree_le {e : ℕ} {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] [CharP F p] {J : Type} [Fintype J]
    (b : J → MvPolynomial (Fin e) κ) (d : ℕ)
    (hb : ∀ r : MvPolynomial (Fin e) κ, ∃ c : J → MvPolynomial (Fin e) κ,
      r = ∑ x, b x * c x ^ p ^ d ∧ ∀ x, (c x).totalDegree ≤ r.totalDegree / p ^ d)
    {N M : ℕ} (A : Fin N → Fin M → F)
    (hinj : ∀ y : Fin N → F, (∀ b', ∑ a, A a b' * y a ^ p ^ d = 0) → y = 0) :
    ∃ (Δ : MvPolynomial (Fin e) κ) (C : ℕ), Δ ≠ 0 ∧
      ∀ (m : ℕ) (y : Fin N → F) (z : Fin M → MvPolynomial (Fin e) κ),
      (∀ b', ∑ a, A a b' * y a ^ p ^ d = algebraMap _ F (z b')) →
      (∀ b', (z b').totalDegree ≤ p ^ d * m) →
      ∀ a, ∃ q : MvPolynomial (Fin e) κ, algebraMap _ F q = algebraMap _ F Δ * y a ∧
        q.totalDegree ≤ m + C := by
  classical
  have hp := (Fact.out : p.Prime)
  have hD : 0 < p ^ d := pow_pos hp.pos d
  set Al := algebraMap (MvPolynomial (Fin e) κ) F with hAl
  have hA : ∀ a b', ∃ c : J → F, A a b' = ∑ j, Al (b j) * c j ^ p ^ d := fun a b' =>
    exists_eq_sum_algebraMap_mul_pow b (p ^ d) hD (fun r => (hb r).imp fun c h => h.1) (A a b')
  choose AA hAA using hA
  let L : (Fin N → F) →ₗ[F] (Fin M × J → F) :=
    { toFun := fun y x => ∑ a, AA a x.1 x.2 * y a
      map_add' := fun y y' => by funext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by funext x; simp [Finset.mul_sum, mul_left_comm] }
  have hL : ∀ y b', ∑ a, A a b' * y a ^ p ^ d = ∑ j, Al (b j) * (L y (b', j)) ^ p ^ d := by
    intro y b'
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [sum_pow_char_pow, mul_pow, hAA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  let K : Submodule F (Fin M × J → F) :=
    { carrier := {c | ∀ b', ∑ j, Al (b j) * c (b', j) ^ p ^ d = 0}
      add_mem' := fun {c c'} hc hc' b' => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_pow_char_pow, mul_add,
          Finset.sum_add_distrib] at hc hc' ⊢
        rw [hc b', hc' b', add_zero]
      zero_mem' := fun b' => by simp [zero_pow (pow_ne_zero d hp.ne_zero)]
      smul_mem' := fun f c hc b' => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow] at hc ⊢
        simp_rw [mul_left_comm (Al _) (f ^ p ^ d), ← Finset.mul_sum]
        rw [hc b', mul_zero] }
  have hker : LinearMap.ker (K.mkQ ∘ₗ L) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    apply hinj
    intro b'
    rw [hL]; exact hy b'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let Gm : Fin N → (Fin M × J) → F := fun a x => g (K.mkQ (fun j => if x = j then 1 else 0)) a
  have hG : ∀ ζ : Fin M × J → F, ∀ a, g (K.mkQ ζ) a = ∑ x, ζ x * Gm a x := by
    intro ζ a
    conv_lhs => rw [pi_eq_sum_univ ζ]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Gm]
  obtain ⟨β, hβ⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin e) κ))
    (Finset.univ.image (fun ax : Fin N × (Fin M × J) => Gm ax.1 ax.2))
  have hH : ∀ a x, ∃ h : MvPolynomial (Fin e) κ, Al h = Al β * Gm a x := by
    intro a x
    obtain ⟨h, hh⟩ := hβ (Gm a x) (Finset.mem_image.mpr ⟨(a, x), Finset.mem_univ _, rfl⟩)
    exact ⟨h, by rw [hh, Algebra.smul_def]⟩
  choose H hH using hH
  refine ⟨β, Finset.univ.sup (fun ax : Fin N × (Fin M × J) => (H ax.1 ax.2).totalDegree),
    nonZeroDivisors.coe_ne_zero β, ?_⟩
  intro m y z hz hzd a
  choose ζ hζ hζd using fun b' => hb (z b')
  let ζF : Fin M × J → F := fun x => Al (ζ x.1 x.2)
  have hmem : L y - ζF ∈ K := by
    intro b'
    simp only [Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]
    rw [← hL, hz b', hζ b', map_sum]
    simp [ζF]
  have hy : y = g (K.mkQ ζF) := by
    have h1 : K.mkQ (L y) = K.mkQ ζF := (Submodule.Quotient.eq K).mpr hmem
    have h2 := LinearMap.congr_fun hg y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [← h1, h2]
  refine ⟨∑ x, ζ x.1 x.2 * H a x, ?_, ?_⟩
  · rw [map_sum, hy, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hH]
    simp only [ζF]
    ring
  · apply totalDegree_finsetSum_le
    intro x _
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (hζd x.1 x.2).trans (Nat.div_le_of_le_mul (hzd x.1))
    · exact Finset.le_sup (f := fun ax : Fin N × (Fin M × J) => (H ax.1 ax.2).totalDegree)
        (Finset.mem_univ (a, x))

end Desingularization.NonarchimedeanAnalysis.Dehomogenization

end DenominatorTotalDegree
