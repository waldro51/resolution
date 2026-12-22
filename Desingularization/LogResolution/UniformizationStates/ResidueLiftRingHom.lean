module

public import Desingularization.LogResolution.UniformizationStates.TaylorStarData
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith.NNRealPreprocessor
public import Desingularization.LogResolution.UniformizationStates.WeierstrassDivisionExistence
public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisOfFields

@[expose] public section

section TeichmullerRingHom

section TeichmullerApproximation

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {A : Type*} [CommRing A]

structure IsUltrametricSubmultiplicative (ν : A → ℝ≥0) : Prop where
  zero : ν 0 = 0
  add : ∀ a b, ν (a + b) ≤ max (ν a) (ν b)
  neg : ∀ a, ν (-a) = ν a
  mul : ∀ a b, ν (a * b) ≤ ν a * ν b
  one : ν 1 ≤ 1

variable {ν : A → ℝ≥0}

theorem IsUltrametricSubmultiplicative.apply_sub_le (h : IsUltrametricSubmultiplicative ν) (a b : A) : ν (a - b) ≤ max (ν a) (ν b) := by
  rw [sub_eq_add_neg, ← h.neg b]; exact h.add _ _

theorem IsUltrametricSubmultiplicative.apply_sum_le (h : IsUltrametricSubmultiplicative ν) {ι : Type*} (s : Finset ι) (f : ι → A) {B : ℝ≥0}
    (hf : ∀ i ∈ s, ν (f i) ≤ B) : ν (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h.add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem IsUltrametricSubmultiplicative.apply_pow_le (h : IsUltrametricSubmultiplicative ν) (a : A) (m : ℕ) : ν (a ^ m) ≤ ν a ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact h.one
  | succ m ih => rw [pow_succ, pow_succ]; exact (h.mul _ _).trans (mul_le_mul' ih le_rfl)

theorem IsUltrametricSubmultiplicative.apply_prod_le (h : IsUltrametricSubmultiplicative ν) {ι : Type*} (s : Finset ι) (f : ι → A) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h.mul _ _).trans (mul_le_mul' le_rfl ih)

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] (ℓ : H → A) (p : ℕ) {n : ℕ} (u : Fin n → H)
  (e : H → (Fin n → Fin p) → H)

def ringMonomial (ut : Fin n → A) (I : Fin n → Fin p) : A := ∏ i, ut i ^ (I i : ℕ)

noncomputable def teichmullerApprox : ℕ → H → A
  | 0, y => ℓ y
  | N + 1, y => ∑ I, ringMonomial p (ℓ ∘ u) I * teichmullerApprox N (e y I) ^ p

variable {ℓ p u e}

theorem teichmullerApprox_succ (N : ℕ) (y : H) :
    teichmullerApprox ℓ p u e (N + 1) y = ∑ I, ringMonomial p (ℓ ∘ u) I * teichmullerApprox ℓ p u e N (e y I) ^ p :=
  rfl

variable (π : A →+* H) (hπ : ∀ y, π (ℓ y) = y) (he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p)
include hπ he in
theorem map_teichmullerApprox (N : ℕ) (y : H) : π (teichmullerApprox ℓ p u e N y) = y := by
  induction N generalizing y with
  | zero => exact hπ y
  | succ N ih =>
    rw [teichmullerApprox_succ, map_sum, he y]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, ih, ringMonomial, evalMonomial, map_prod]
    simp only [map_pow, Function.comp_apply, hπ]
    rw [← he y]

theorem apply_ringMonomial_le_evalMonomial {ν : A → ℝ≥0} (hν : IsUltrametricSubmultiplicative ν) (vH : Valuation H ℝ≥0) (hνℓ : ∀ y, ν (ℓ y) ≤ vH y)
    (I : Fin n → Fin p) : ν (ringMonomial p (ℓ ∘ u) I) ≤ vH (evalMonomial u I) := by
  refine (hν.apply_prod_le _ _).trans ?_
  rw [evalMonomial, map_prod]
  exact Finset.prod_le_prod' fun i _ => (hν.apply_pow_le _ _).trans
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hνℓ _) _)

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}

structure TeichmullerData (ℓ : H → A) (p : ℕ) (u : Fin n → H) (e : H → (Fin n → Fin p) → H) (π : A →+* H)
    (ν Nn : A → ℝ≥0) (vH : Valuation H ℝ≥0) (ϑ c : ℝ≥0) : Prop where
  hπ : ∀ y, π (ℓ y) = y
  he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p
  hbd : ∀ y I, vH (evalMonomial u I * e y I ^ p) ≤ c * vH y
  hν : IsUltrametricSubmultiplicative ν
  hN : IsUltrametricSubmultiplicative Nn
  hνℓ : ∀ y, ν (ℓ y) ≤ vH y
  hNℓ : ∀ y, Nn (ℓ y) ≤ vH y
  hker : ∀ g, π g = 0 → ν g ≤ ϑ * Nn g
  hc : 1 ≤ c
  hr : c * (ϑ * c) ^ (p - 1) ≤ 1

variable [CharP A p] [Fact p.Prime]

theorem TeichmullerData.teichmullerApprox_one_sub_zero_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (y : H) :
    ν (teichmullerApprox ℓ p u e 1 y - teichmullerApprox ℓ p u e 0 y) ≤ ϑ * c * vH y := by
  have h0 : π (teichmullerApprox ℓ p u e 1 y - teichmullerApprox ℓ p u e 0 y) = 0 := by
    rw [map_sub, map_teichmullerApprox π T.hπ T.he, map_teichmullerApprox π T.hπ T.he, sub_self]
  refine (T.hker _ h0).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((T.hN.apply_sub_le _ _).trans (max_le ?_ ?_))
  · rw [teichmullerApprox_succ]
    refine T.hN.apply_sum_le _ _ fun I _ => ?_
    refine (T.hN.mul _ _).trans ?_
    refine le_trans ?_ (T.hbd y I)
    rw [map_mul, map_pow]
    exact mul_le_mul' (apply_ringMonomial_le_evalMonomial T.hN vH T.hNℓ I)
      ((T.hN.apply_pow_le _ _).trans (pow_le_pow_left₀ zero_le (T.hNℓ _) _))
  · exact (T.hNℓ y).trans (le_mul_of_one_le_left zero_le T.hc)

theorem TeichmullerData.teichmullerApprox_succ_succ_sub_le_of_succ_sub_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (N : ℕ) (B : ℝ≥0)
    (ih : ∀ z, ν (teichmullerApprox ℓ p u e (N + 1) z - teichmullerApprox ℓ p u e N z) ≤ B * vH z) (y : H) :
    ν (teichmullerApprox ℓ p u e (N + 2) y - teichmullerApprox ℓ p u e (N + 1) y) ≤ B ^ p * (c * vH y) := by
  rw [teichmullerApprox_succ (N + 1), teichmullerApprox_succ N, ← Finset.sum_sub_distrib]
  refine T.hν.apply_sum_le _ _ fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char]
  refine (T.hν.mul _ _).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl (T.hbd y I))
  rw [map_mul, map_pow, mul_left_comm, ← mul_pow]
  exact mul_le_mul' (apply_ringMonomial_le_evalMonomial T.hν vH T.hνℓ I) ((T.hν.apply_pow_le _ _).trans
    (pow_le_pow_left₀ zero_le (ih _) _))

theorem TeichmullerData.teichmullerApprox_succ_sub_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (N : ℕ) (y : H) :
    ν (teichmullerApprox ℓ p u e (N + 1) y - teichmullerApprox ℓ p u e N y) ≤
      ϑ * c * (c * (ϑ * c) ^ (p - 1)) ^ N * vH y := by
  induction N generalizing y with
  | zero => simpa using T.teichmullerApprox_one_sub_zero_le y
  | succ N ih =>
    refine (T.teichmullerApprox_succ_succ_sub_le_of_succ_sub_le N _ ih y).trans ?_
    have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
    set r := c * (ϑ * c) ^ (p - 1) with hr
    have hrN : r ^ (N * p) ≤ r ^ N :=
      pow_le_pow_of_le_one zero_le T.hr (Nat.le_mul_of_pos_right N (Fact.out : p.Prime).pos)
    have hrc : c * (ϑ * c) ^ p = r * (ϑ * c) := by
      rw [hr]; conv_lhs => rw [hp, pow_succ]
      ring
    calc (ϑ * c * r ^ N) ^ p * (c * vH y) = c * (ϑ * c) ^ p * r ^ (N * p) * vH y := by
          rw [mul_pow (ϑ * c) (r ^ N) p, ← pow_mul]; ring
      _ = r * (ϑ * c) * r ^ (N * p) * vH y := by rw [hrc]
      _ ≤ r * (ϑ * c) * r ^ N * vH y := mul_le_mul' (mul_le_mul' le_rfl hrN) le_rfl
      _ = ϑ * c * r ^ (N + 1) * vH y := by ring

theorem TeichmullerData.teichmullerApprox_sub_le (T : TeichmullerData ℓ p u e π ν Nn vH ϑ c) (N : ℕ) (y : H) :
    ν (teichmullerApprox ℓ p u e N y - ℓ y) ≤ ϑ * c * vH y := by
  induction N with
  | zero => rw [show teichmullerApprox ℓ p u e 0 y = ℓ y from rfl, sub_self, T.hν.zero]; exact zero_le
  | succ N ih =>
    have e1 : teichmullerApprox ℓ p u e (N + 1) y - ℓ y =
        (teichmullerApprox ℓ p u e (N + 1) y - teichmullerApprox ℓ p u e N y) + (teichmullerApprox ℓ p u e N y - ℓ y) := by ring
    rw [e1]
    refine (T.hν.add _ _).trans (max_le ((T.teichmullerApprox_succ_sub_le N y).trans ?_) ih)
    exact mul_le_mul' (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le T.hr)) le_rfl

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end TeichmullerApproximation

section TeichmullerLift

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {H : Type*} [Field H] {p : ℕ} [Fact p.Prime] [CharP H p] {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H}

theorem coord_add_of_unique_expansion (he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p)
    (hu : ∀ a : (Fin n → Fin p) → H, ∑ I, evalMonomial u I * a I ^ p = 0 → a = 0) (y z : H) :
    e (y + z) = e y + e z := by
  have := hu (fun I => e (y + z) I - e y I - e z I) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← he, ← he, ← he]; ring)
  funext I; have := congrFun this I; simp only [Pi.zero_apply] at this
  rw [Pi.add_apply]; linear_combination this

theorem apply_evalMonomial_mul_pow_of_unique_expansion (he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p)
    (hu : ∀ a : (Fin n → Fin p) → H, ∑ I, evalMonomial u I * a I ^ p = 0 → a = 0) (K : Fin n → Fin p) (a : H) :
    e (evalMonomial u K * a ^ p) = Pi.single K a := by
  have hs : ∑ I, evalMonomial u I * (Pi.single K a : (Fin n → Fin p) → H) I ^ p = evalMonomial u K * a ^ p := by
    rw [Finset.sum_eq_single K (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ K) h), Pi.single_eq_same]
  have := hu (fun I => e (evalMonomial u K * a ^ p) I - (Pi.single K a : (Fin n → Fin p) → H) I) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← he, hs, sub_self])
  funext I; have := congrFun this I; simp only [Pi.zero_apply] at this
  exact sub_eq_zero.1 this

theorem apply_zero_of_unique_expansion (he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p)
    (hu : ∀ a : (Fin n → Fin p) → H, ∑ I, evalMonomial u I * a I ^ p = 0 → a = 0) : e 0 = 0 :=
  hu _ (he 0).symm

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}

structure TeichmullerLimitData (ℓ : H → A) (p : ℕ) (u : Fin n → H) (e : H → (Fin n → Fin p) → H) (π : A →+* H)
    (ν Nn : A → ℝ≥0) (vH : Valuation H ℝ≥0) (ϑ c : ℝ≥0) (σ : A →+* F) : Prop where
  T : TeichmullerData ℓ p u e π ν Nn vH ϑ c
  hσ : ∀ a, ‖σ a‖₊ ≤ ν a
  hσℓ : ∀ y, ‖σ (ℓ y)‖₊ = vH y
  h0 : ℓ 0 = 0
  h1 : ℓ 1 = 1
  huniq : ∀ a : (Fin n → Fin p) → H, ∑ I, evalMonomial u I * a I ^ p = 0 → a = 0
  hr2 : c ^ 2 * (ϑ * c) ^ (p - 1) < 1
  hϑc : ϑ * c < 1

variable (ℓ p u e σ) in
noncomputable def teichmullerLift (y : H) : F := limUnder atTop (fun N => σ (teichmullerApprox ℓ p u e N y))

variable [CharP A p] [Fact p.Prime] [CharP H p]

theorem TeichmullerLimitData.mul_pow_lt_one (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : c * (ϑ * c) ^ (p - 1) < 1 :=
  lt_of_le_of_lt (mul_le_mul' (by nlinarith [J.T.hc] : c ≤ c ^ 2) le_rfl) J.hr2

theorem TeichmullerLimitData.cauchySeq_teichmullerApprox (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    CauchySeq (fun N => σ (teichmullerApprox ℓ p u e N y)) := by
  refine cauchySeq_of_le_geometric ((c * (ϑ * c) ^ (p - 1) : ℝ≥0) : ℝ) ((ϑ * c * vH y : ℝ≥0) : ℝ)
    (by exact_mod_cast J.mul_pow_lt_one) fun N => ?_
  rw [dist_eq_norm, norm_sub_rev, ← map_sub, ← coe_nnnorm]
  have := (J.hσ _).trans (J.T.teichmullerApprox_succ_sub_le N y)
  calc ((‖σ (teichmullerApprox ℓ p u e (N + 1) y - teichmullerApprox ℓ p u e N y)‖₊ : ℝ≥0) : ℝ)
      ≤ ((ϑ * c * (c * (ϑ * c) ^ (p - 1)) ^ N * vH y : ℝ≥0) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

theorem TeichmullerLimitData.tendsto_teichmullerLift (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    Tendsto (fun N => σ (teichmullerApprox ℓ p u e N y)) atTop (𝓝 (teichmullerLift ℓ p u e σ y)) :=
  (J.cauchySeq_teichmullerApprox y).tendsto_limUnder

theorem TeichmullerLimitData.teichmullerLift_eq_sum (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    teichmullerLift ℓ p u e σ y = ∑ I, σ (ringMonomial p (ℓ ∘ u) I) * teichmullerLift ℓ p u e σ (e y I) ^ p := by
  have h1 := (J.tendsto_teichmullerLift y).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N => σ (teichmullerApprox ℓ p u e (N + 1) y)) atTop
      (𝓝 (∑ I, σ (ringMonomial p (ℓ ∘ u) I) * teichmullerLift ℓ p u e σ (e y I) ^ p)) := by
    simp only [teichmullerApprox_succ, map_sum, map_mul, map_pow]
    exact tendsto_finset_sum _ fun I _ => ((J.tendsto_teichmullerLift _).pow p).const_mul _
  exact tendsto_nhds_unique h1 h2

theorem TeichmullerLimitData.nnnorm_teichmullerLift_sub_le (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) :
    ‖teichmullerLift ℓ p u e σ y - σ (ℓ y)‖₊ ≤ ϑ * c * vH y :=
  le_of_tendsto' ((J.tendsto_teichmullerLift y).sub_const _).nnnorm fun N => by
    rw [← map_sub]; exact (J.hσ _).trans (J.T.teichmullerApprox_sub_le N y)

theorem TeichmullerLimitData.teichmullerApprox_zero (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (N : ℕ) : teichmullerApprox ℓ p u e N 0 = 0 := by
  induction N with
  | zero => exact J.h0
  | succ N ih =>
    rw [teichmullerApprox_succ, apply_zero_of_unique_expansion J.T.he J.huniq]
    simp [ih, zero_pow (Fact.out : p.Prime).ne_zero]

theorem TeichmullerLimitData.teichmullerLift_zero (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : teichmullerLift ℓ p u e σ 0 = 0 := by
  have := J.tendsto_teichmullerLift 0
  simp only [J.teichmullerApprox_zero, map_zero] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem TeichmullerLimitData.nnnorm_teichmullerLift (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) : ‖teichmullerLift ℓ p u e σ y‖₊ = vH y := by
  by_cases hy : y = 0
  · rw [hy, J.teichmullerLift_zero, nnnorm_zero, map_zero]
  have hpos : 0 < vH y := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hy
  have hlt : ‖teichmullerLift ℓ p u e σ y - σ (ℓ y)‖₊ < ‖σ (ℓ y)‖₊ := by
    rw [J.hσℓ]
    exact lt_of_le_of_lt (J.nnnorm_teichmullerLift_sub_le y) (by
      calc ϑ * c * vH y < 1 * vH y := mul_lt_mul_of_pos_right J.hϑc hpos
        _ = vH y := one_mul _)
  have := IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, J.hσℓ] at this
  exact this

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end TeichmullerLift

section TeichmullerLiftAdditive

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem nnnorm_sub_le_max (a b : F) : ‖a - b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := by
  rw [sub_eq_add_neg, ← nnnorm_neg b]; exact IsUltrametricDist.nnnorm_add_le_max _ _

theorem TeichmullerLimitData.teichmullerLift_evalMonomial_mul_pow (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (K : Fin n → Fin p) (a : H) :
    teichmullerLift ℓ p u e σ (evalMonomial u K * a ^ p) = σ (ringMonomial p (ℓ ∘ u) K) * teichmullerLift ℓ p u e σ a ^ p := by
  rw [J.teichmullerLift_eq_sum, apply_evalMonomial_mul_pow_of_unique_expansion J.T.he J.huniq, Finset.sum_eq_single K (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, J.teichmullerLift_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ K) h), Pi.single_eq_same]

theorem eq_zero_of_bound_improves_to_pow {X : Type*} {f M : X → ℝ≥0} {C B0 : ℝ≥0} (hr : C * B0 ^ (p - 1) < 1)
    (hstep : ∀ B, B ≤ B0 → (∀ x, f x ≤ B * M x) → ∀ x, f x ≤ C * B ^ p * M x)
    (h0 : ∀ x, f x ≤ B0 * M x) (x : X) : f x = 0 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  set r := C * B0 ^ (p - 1) with hrdef
  have key : ∀ k : ℕ, ∀ x, f x ≤ B0 * r ^ k * M x := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hB : B0 * r ^ k ≤ B0 := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hr.le)
      intro x
      refine (hstep _ hB ih x).trans (mul_le_mul' ?_ le_rfl)
      have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
      calc C * (B0 * r ^ k) ^ p = C * (B0 * r ^ k) ^ (p - 1) * (B0 * r ^ k) := by
            conv_lhs => rw [hp, pow_succ]
            ring
        _ ≤ C * B0 ^ (p - 1) * (B0 * r ^ k) :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hB _)) le_rfl
        _ = B0 * r ^ (k + 1) := by rw [pow_succ]; ring
  have ht : Tendsto (fun k : ℕ => B0 * r ^ k * M x) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hr).const_mul B0
    simpa using this.mul_const (M x)
  exact le_antisymm (ge_of_tendsto' ht fun k => key k x) zero_le

theorem TeichmullerLimitData.teichmullerLift_add (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y z : H) :
    teichmullerLift ℓ p u e σ (y + z) = teichmullerLift ℓ p u e σ y + teichmullerLift ℓ p u e σ z := by
  set D : H → H → F := fun y z => teichmullerLift ℓ p u e σ (y + z) - teichmullerLift ℓ p u e σ y - teichmullerLift ℓ p u e σ z with hD
  have hstep : ∀ y z, D y z = ∑ I, σ (ringMonomial p (ℓ ∘ u) I) * D (e y I) (e z I) ^ p := by
    intro y z
    simp only [hD]
    rw [J.teichmullerLift_eq_sum (y + z), J.teichmullerLift_eq_sum y, J.teichmullerLift_eq_sum z, coord_add_of_unique_expansion J.T.he J.huniq, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [Pi.add_apply, sub_pow_char]; ring
  have hbase : ∀ y z, ‖D y z‖₊ ≤ ϑ * c * max (vH y) (vH z) := by
    intro y z
    have e1 : D y z = (teichmullerLift ℓ p u e σ (y + z) - σ (ℓ (y + z))) - (teichmullerLift ℓ p u e σ y - σ (ℓ y)) -
        (teichmullerLift ℓ p u e σ z - σ (ℓ z)) + σ (ℓ (y + z) - ℓ y - ℓ z) := by
      simp only [hD, map_sub]; ring
    have hm : vH (y + z) ≤ max (vH y) (vH z) := (vH).map_add y z
    have hg : π (ℓ (y + z) - ℓ y - ℓ z) = 0 := by simp [J.T.hπ]
    have h4 : ‖σ (ℓ (y + z) - ℓ y - ℓ z)‖₊ ≤ ϑ * c * max (vH y) (vH z) := by
      refine (J.hσ _).trans ((J.T.hker _ hg).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      refine (J.T.hN.apply_sub_le _ _).trans (max_le ((J.T.hN.apply_sub_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact (J.T.hNℓ _).trans (hm.trans (le_mul_of_one_le_left zero_le J.T.hc))
      · exact (J.T.hNℓ _).trans ((le_max_left _ _).trans (le_mul_of_one_le_left zero_le J.T.hc))
      · exact (J.T.hNℓ _).trans ((le_max_right _ _).trans (le_mul_of_one_le_left zero_le J.T.hc))
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ h4)
    refine (nnnorm_sub_le_max _ _).trans (max_le ((nnnorm_sub_le_max _ _).trans (max_le ?_ ?_)) ?_)
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (mul_le_mul' le_rfl hm)
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (mul_le_mul' le_rfl (le_max_left _ _))
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (mul_le_mul' le_rfl (le_max_right _ _))
  have hfin : ∀ y z, ‖D y z‖₊ = 0 := by
    intro y z
    refine eq_zero_of_bound_improves_to_pow (p := p) (f := fun x : H × H => ‖D x.1 x.2‖₊)
      (M := fun x : H × H => max (vH x.1) (vH x.2)) J.mul_pow_lt_one (fun B _ hB => ?_)
      (fun x => hbase x.1 x.2) (y, z)
    rintro ⟨y, z⟩
    simp only
    rw [hstep]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I _ => ?_
    rw [nnnorm_mul, nnnorm_pow]
    have h1 := (J.hσ _).trans (apply_ringMonomial_le_evalMonomial (u := u) J.T.hν vH J.T.hνℓ I)
    have h2 := hB (e y I, e z I)
    simp only at h2
    refine (mul_le_mul' h1 (pow_le_pow_left₀ zero_le h2 p)).trans ?_
    have hy := J.T.hbd y I
    have hz := J.T.hbd z I
    rw [map_mul, map_pow] at hy hz
    rcases max_choice (vH (e y I)) (vH (e z I)) with hm | hm <;> rw [hm, mul_pow]
    · calc vH (evalMonomial u I) * (B ^ p * vH (e y I) ^ p) = B ^ p * (vH (evalMonomial u I) * vH (e y I) ^ p) := by ring
        _ ≤ B ^ p * (c * vH y) := mul_le_mul' le_rfl hy
        _ ≤ c * B ^ p * max (vH y) (vH z) := by
          rw [show B ^ p * (c * vH y) = c * B ^ p * vH y by ring]
          exact mul_le_mul' le_rfl (le_max_left _ _)
    · calc vH (evalMonomial u I) * (B ^ p * vH (e z I) ^ p) = B ^ p * (vH (evalMonomial u I) * vH (e z I) ^ p) := by ring
        _ ≤ B ^ p * (c * vH z) := mul_le_mul' le_rfl hz
        _ ≤ c * B ^ p * max (vH y) (vH z) := by
          rw [show B ^ p * (c * vH z) = c * B ^ p * vH z by ring]
          exact mul_le_mul' le_rfl (le_max_right _ _)
  have := nnnorm_eq_zero.1 (hfin y z)
  simp only [hD] at this
  linear_combination this

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end TeichmullerLiftAdditive

section TeichmullerRingHom

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def addDigit (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

def addCarry (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun i => ⟨((I i : ℕ) + J i) / p, by
    have h2 := (Fact.out : p.Prime).two_le
    have h1 := (I i).2
    have h3 := (J i).2
    exact Nat.div_lt_of_lt_mul (by nlinarith)⟩

theorem prod_pow_mul_prod_pow_addDigit_addCarry {M : Type*} [CommMonoid M] (t : Fin n → M) (I J : Fin n → Fin p) :
    (∏ i, t i ^ (I i : ℕ)) * ∏ i, t i ^ (J i : ℕ) =
      (∏ i, t i ^ (addDigit I J i : ℕ)) * (∏ i, t i ^ (addCarry I J i : ℕ)) ^ p := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [addDigit, addCarry]
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ p).symm

def zeroExponent : Fin n → Fin p := fun _ => ⟨0, (Fact.out : p.Prime).pos⟩

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem evalMonomial_zeroExponent : evalMonomial u (zeroExponent (p := p)) = 1 := by simp [evalMonomial, zeroExponent]

theorem ringMonomial_zeroExponent (ut : Fin n → A) : ringMonomial p ut zeroExponent = 1 := by simp [ringMonomial, zeroExponent]

theorem TeichmullerLimitData.teichmullerApprox_one (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (N : ℕ) : teichmullerApprox ℓ p u e N 1 = 1 := by
  have he1 : e 1 = Pi.single zeroExponent 1 := by
    have := apply_evalMonomial_mul_pow_of_unique_expansion J.T.he J.huniq (zeroExponent (p := p)) (1 : H)
    rwa [evalMonomial_zeroExponent, one_pow, one_mul] at this
  induction N with
  | zero => exact J.h1
  | succ N ih =>
    rw [teichmullerApprox_succ, he1, Finset.sum_eq_single zeroExponent (fun I _ hI => by
      rw [Pi.single_eq_of_ne hI, J.teichmullerApprox_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, ih, one_pow, mul_one, ringMonomial_zeroExponent]

theorem TeichmullerLimitData.teichmullerLift_one (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : teichmullerLift ℓ p u e σ 1 = 1 := by
  have := J.tendsto_teichmullerLift 1
  simp only [J.teichmullerApprox_one, map_one] at this
  exact tendsto_nhds_unique this tendsto_const_nhds

theorem TeichmullerLimitData.teichmullerLift_evalMonomial (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (E : Fin n → Fin p) :
    teichmullerLift ℓ p u e σ (evalMonomial u E) = σ (ringMonomial p (ℓ ∘ u) E) := by
  have := J.teichmullerLift_evalMonomial_mul_pow E 1
  rwa [one_pow, mul_one, J.teichmullerLift_one, one_pow, mul_one] at this

theorem TeichmullerLimitData.teichmullerLift_sum (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) {ι : Type*} (s : Finset ι) (f : ι → H) :
    teichmullerLift ℓ p u e σ (∑ i ∈ s, f i) = ∑ i ∈ s, teichmullerLift ℓ p u e σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, J.teichmullerLift_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, J.teichmullerLift_add, ih]

theorem evalMonomial_mul_evalMonomial (I J : Fin n → Fin p) :
    evalMonomial u I * evalMonomial u J = evalMonomial u (addDigit I J) * evalMonomial u (addCarry I J) ^ p := prod_pow_mul_prod_pow_addDigit_addCarry u I J

theorem ringMonomial_mul_ringMonomial (ut : Fin n → A) (I J : Fin n → Fin p) :
    ringMonomial p ut I * ringMonomial p ut J = ringMonomial p ut (addDigit I J) * ringMonomial p ut (addCarry I J) ^ p := prod_pow_mul_prod_pow_addDigit_addCarry ut I J

end

section
variable {A : Type*} [CommRing A] {H : Type*} [Field H] {ℓ : H → A} {p : ℕ} {n : ℕ} {u : Fin n → H}
  {e : H → (Fin n → Fin p) → H} {π : A →+* H} {ν Nn : A → ℝ≥0} {vH : Valuation H ℝ≥0} {ϑ c : ℝ≥0}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] {σ : A →+* F}
  [CharP A p] [Fact p.Prime] [CharP H p] [CharP F p]

theorem TeichmullerLimitData.teichmullerLift_mul (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y z : H) :
    teichmullerLift ℓ p u e σ (y * z) = teichmullerLift ℓ p u e σ y * teichmullerLift ℓ p u e σ z := by
  set D : H → H → F := fun y z => teichmullerLift ℓ p u e σ (y * z) - teichmullerLift ℓ p u e σ y * teichmullerLift ℓ p u e σ z with hD
  set ut := ℓ ∘ u
  have hexp : ∀ y z : H, y * z =
      ∑ I, ∑ I', evalMonomial u (addDigit I I') * (evalMonomial u (addCarry I I') * (e y I * e z I')) ^ p := by
    intro y z
    conv_lhs => rw [J.T.he y, J.T.he z]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    have hc := evalMonomial_mul_evalMonomial (u := u) I I'
    calc evalMonomial u I * e y I ^ p * (evalMonomial u I' * e z I' ^ p) = (evalMonomial u I * evalMonomial u I') * (e y I * e z I') ^ p := by
          ring
      _ = _ := by rw [hc]; ring
  have hstep : ∀ y z, D y z = ∑ I, ∑ I', σ (ringMonomial p ut (addDigit I I')) *
      (D (evalMonomial u (addCarry I I')) (e y I * e z I') + σ (ringMonomial p ut (addCarry I I')) * D (e y I) (e z I')) ^ p := by
    intro y z
    simp only [hD]
    rw [hexp y z, J.teichmullerLift_sum]
    simp only [J.teichmullerLift_sum, J.teichmullerLift_evalMonomial_mul_pow]
    rw [J.teichmullerLift_eq_sum y, J.teichmullerLift_eq_sum z, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [J.teichmullerLift_evalMonomial]
    have hc : σ (ringMonomial p ut I) * σ (ringMonomial p ut I') =
        σ (ringMonomial p ut (addDigit I I')) * σ (ringMonomial p ut (addCarry I I')) ^ p := by
      rw [← map_mul, ringMonomial_mul_ringMonomial, map_mul, map_pow]
    rw [show teichmullerLift ℓ p u e σ (evalMonomial u (addCarry I I') * (e y I * e z I')) - σ (ringMonomial p ut (addCarry I I')) * teichmullerLift ℓ p u e σ (e y I * e z I') +
        σ (ringMonomial p ut (addCarry I I')) * (teichmullerLift ℓ p u e σ (e y I * e z I') - teichmullerLift ℓ p u e σ (e y I) * teichmullerLift ℓ p u e σ (e z I')) =
        teichmullerLift ℓ p u e σ (evalMonomial u (addCarry I I') * (e y I * e z I')) - σ (ringMonomial p ut (addCarry I I')) * (teichmullerLift ℓ p u e σ (e y I) * teichmullerLift ℓ p u e σ (e z I'))
        by ring, sub_pow_char]
    linear_combination (-(teichmullerLift ℓ p u e σ (e y I) ^ p * teichmullerLift ℓ p u e σ (e z I') ^ p)) * hc
  have hbase : ∀ y z, ‖D y z‖₊ ≤ ϑ * c * (vH y * vH z) := by
    intro y z
    have e1 : D y z = (teichmullerLift ℓ p u e σ (y * z) - σ (ℓ (y * z))) -
        ((teichmullerLift ℓ p u e σ y - σ (ℓ y)) * teichmullerLift ℓ p u e σ z + σ (ℓ y) * (teichmullerLift ℓ p u e σ z - σ (ℓ z))) + σ (ℓ (y * z) - ℓ y * ℓ z) := by
      simp only [hD, map_sub, map_mul]; ring
    have hg : π (ℓ (y * z) - ℓ y * ℓ z) = 0 := by simp [J.T.hπ]
    have h4 : ‖σ (ℓ (y * z) - ℓ y * ℓ z)‖₊ ≤ ϑ * c * (vH y * vH z) := by
      refine (J.hσ _).trans ((J.T.hker _ hg).trans ?_)
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ((J.T.hN.apply_sub_le _ _).trans (max_le ?_ ?_))
      · refine (J.T.hNℓ _).trans ?_
        rw [map_mul]; exact le_mul_of_one_le_left zero_le J.T.hc
      · refine (J.T.hN.mul _ _).trans ((mul_le_mul' (J.T.hNℓ _) (J.T.hNℓ _)).trans ?_)
        exact le_mul_of_one_le_left zero_le J.T.hc
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ h4)
    refine (nnnorm_sub_le_max _ _).trans (max_le ?_ ((IsUltrametricDist.nnnorm_add_le_max _ _).trans
      (max_le ?_ ?_)))
    · exact (J.nnnorm_teichmullerLift_sub_le _).trans (by rw [map_mul])
    · rw [nnnorm_mul, J.nnnorm_teichmullerLift]
      calc ‖teichmullerLift ℓ p u e σ y - σ (ℓ y)‖₊ * vH z ≤ ϑ * c * vH y * vH z := mul_le_mul' (J.nnnorm_teichmullerLift_sub_le y) le_rfl
        _ = _ := by ring
    · rw [nnnorm_mul, J.hσℓ]
      calc vH y * ‖teichmullerLift ℓ p u e σ z - σ (ℓ z)‖₊ ≤ vH y * (ϑ * c * vH z) := mul_le_mul' le_rfl (J.nnnorm_teichmullerLift_sub_le z)
        _ = _ := by ring
  have hfin : ∀ y z, ‖D y z‖₊ = 0 := by
    intro y z
    refine eq_zero_of_bound_improves_to_pow (p := p) (f := fun x : H × H => ‖D x.1 x.2‖₊)
      (M := fun x : H × H => vH x.1 * vH x.2) J.hr2 (fun B _ hB => ?_)
      (fun x => hbase x.1 x.2) (y, z)
    rintro ⟨y, z⟩
    simp only
    rw [hstep]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I _ => ?_
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I' _ => ?_
    rw [nnnorm_mul, nnnorm_pow]
    have hK := (J.hσ _).trans (apply_ringMonomial_le_evalMonomial (u := u) J.T.hν vH J.T.hνℓ (addDigit I I'))
    have hE := (J.hσ _).trans (apply_ringMonomial_le_evalMonomial (u := u) J.T.hν vH J.T.hνℓ (addCarry I I'))
    have h1 := hB (evalMonomial u (addCarry I I'), e y I * e z I')
    have h2 := hB (e y I, e z I')
    simp only at h1 h2
    have hin : ‖D (evalMonomial u (addCarry I I')) (e y I * e z I') + σ (ringMonomial p ut (addCarry I I')) * D (e y I) (e z I')‖₊
        ≤ B * vH (evalMonomial u (addCarry I I')) * (vH (e y I) * vH (e z I')) := by
      refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine h1.trans (le_of_eq ?_); rw [map_mul]; ring
      · rw [nnnorm_mul]
        refine (mul_le_mul' hE h2).trans (le_of_eq ?_); ring
    have hcar : vH (evalMonomial u I) * vH (evalMonomial u I') = vH (evalMonomial u (addDigit I I')) * vH (evalMonomial u (addCarry I I')) ^ p := by
      rw [← map_mul, evalMonomial_mul_evalMonomial, map_mul, map_pow]
    have hy := J.T.hbd y I
    have hz := J.T.hbd z I'
    rw [map_mul, map_pow] at hy hz
    calc ‖σ (ringMonomial p ut (addDigit I I'))‖₊ * ‖D (evalMonomial u (addCarry I I')) (e y I * e z I') +
          σ (ringMonomial p ut (addCarry I I')) * D (e y I) (e z I')‖₊ ^ p
        ≤ vH (evalMonomial u (addDigit I I')) * (B * vH (evalMonomial u (addCarry I I')) * (vH (e y I) * vH (e z I'))) ^ p :=
          mul_le_mul' hK (pow_le_pow_left₀ zero_le hin p)
      _ = B ^ p * ((vH (evalMonomial u I) * vH (e y I) ^ p) * (vH (evalMonomial u I') * vH (e z I') ^ p)) := by
          rw [mul_pow, mul_pow, mul_pow]
          linear_combination (B ^ p * vH (e y I) ^ p * vH (e z I') ^ p) * hcar.symm
      _ ≤ B ^ p * ((c * vH y) * (c * vH z)) := mul_le_mul' le_rfl (mul_le_mul' hy hz)
      _ = c ^ 2 * B ^ p * (vH y * vH z) := by ring
  have := nnnorm_eq_zero.1 (hfin y z)
  simp only [hD] at this
  linear_combination this

noncomputable def TeichmullerLimitData.liftRingHom (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) : H →+* F where
  toFun := teichmullerLift ℓ p u e σ
  map_one' := J.teichmullerLift_one
  map_mul' := J.teichmullerLift_mul
  map_zero' := J.teichmullerLift_zero
  map_add' := J.teichmullerLift_add

theorem TeichmullerLimitData.liftRingHom_apply (J : TeichmullerLimitData ℓ p u e π ν Nn vH ϑ c σ) (y : H) : J.liftRingHom y = teichmullerLift ℓ p u e σ y := rfl

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end TeichmullerRingHom

end TeichmullerRingHom

section ResidueLift

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem isUltrametricSubmultiplicative_gaussNorm (h : WeierstrassDivisionData v θ ρ A W) {r : ℝ≥0} (hr : r ≤ ρ) : IsUltrametricSubmultiplicative (fun a : A => Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (a : K)) where
  zero := by simp only [ZeroMemClass.coe_zero]; exact gaussNorm_zero r
  add a b := by
    simp only [Subalgebra.coe_add]; rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_add]
    exact gaussNorm_add_le ((h.conv _ a.2).mono hr) ((h.conv _ b.2).mono hr)
  neg a := by simp only [NegMemClass.coe_neg]; exact gaussNorm_neg r _
  mul a b := by
    simp only [Subalgebra.coe_mul]; rw [gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, gaussNorm_eq_gaussNorm_map, map_mul]
    exact gaussNorm_mul_le ((h.conv _ a.2).mono hr) ((h.conv _ b.2).mono hr)
  one := by
    simp only [OneMemClass.coe_one]; rw [gaussNorm_eq_valuation_of_isIndexZero h.const hr isIndexZero_one, map_one]

open Classical in
noncomputable def residueLift (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : A :=
  if hy : y = 0 then 0 else if y = 1 then 1 else (exists_isIndexZero_mk_eq h y hy).choose

theorem residueLift_zero (h : WeierstrassDivisionData v θ ρ A W) : residueLift h 0 = 0 := by simp [residueLift]

theorem quotient_one_ne_zero (h : WeierstrassDivisionData v θ ρ A W) : (1 : A ⧸ residueZeroIdeal h) ≠ 0 := by
  intro h1
  have h2 := (mk_eq_zero_iff_residueSeminorm_eq_zero h 1).1 (by rw [map_one]; exact h1)
  rw [OneMemClass.coe_one, residueSeminorm_eq_valuation_of_isIndexZero h A.one_mem isIndexZero_one, map_one] at h2
  exact one_ne_zero h2

theorem residueLift_one (h : WeierstrassDivisionData v θ ρ A W) : residueLift h 1 = 1 := by simp [residueLift, quotient_one_ne_zero h]

theorem mk_residueLift_and_isIndexZero (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) :
    Ideal.Quotient.mk (residueZeroIdeal h) (residueLift h y) = y ∧ (y ≠ 0 → IsIndexZero v θ ρ (residueLift h y : K)) := by
  unfold residueLift
  by_cases hy : y = 0
  · simp [hy]
  by_cases h1 : y = 1
  · subst h1; simp [quotient_one_ne_zero h, isIndexZero_one]
  simp only [hy, h1, dif_neg, if_false, not_false_eq_true]
  exact ⟨(exists_isIndexZero_mk_eq h y hy).choose_spec.2, fun _ => (exists_isIndexZero_mk_eq h y hy).choose_spec.1⟩

theorem valuation_residueLift (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : v (residueLift h y : K) = residueValuation h y := by
  by_cases hy : y = 0
  · rw [hy, residueLift_zero, map_zero]; simp
  obtain ⟨h1, h2⟩ := mk_residueLift_and_isIndexZero h y
  conv_rhs => rw [← h1]
  rw [residueValuation_mk, residueSeminorm_eq_valuation_of_isIndexZero h (residueLift h y).2 (h2 hy)]

theorem gaussNorm_residueLift (h : WeierstrassDivisionData v θ ρ A W) {r : ℝ≥0} (hr : r ≤ ρ) (y : A ⧸ residueZeroIdeal h) :
    Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r (residueLift h y : K) = residueValuation h y := by
  by_cases hy : y = 0
  · rw [hy, residueLift_zero, map_zero]; simpa using gaussNorm_zero r
  rw [gaussNorm_eq_valuation_of_isIndexZero h.const hr ((mk_residueLift_and_isIndexZero h y).2 hy), valuation_residueLift]

theorem residueSeminorm_le_gaussNorm (h : WeierstrassDivisionData v θ ρ A W) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ ρ) (hW : v W < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r W)
    {g : K} (hg : g ∈ A) : residueSeminorm v θ ρ A W g ≤ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ r g := by
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h hg with h0 | ⟨γ, hγA, hγ, x, hx, rfl⟩
  · rw [h0]; exact zero_le
  rw [residueSeminorm_add_mul_eq_valuation_of_isIndexZero h hγA hγ hx]
  exact valuation_le_gaussNorm_add_mul_of_isIndexZero h.const hr0 hr (fun g hg => (h.conv g hg).mono hr) h.WA hW hγA hγ hx

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

end ResidueLift

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

theorem exists_one_lt_pow_three_mul_lt_one {ϑ : ℝ≥0} (h0 : 0 < ϑ) (h1 : ϑ < 1) : ∃ c : ℝ≥0, 1 < c ∧ c ^ 3 * ϑ < 1 := by
  have hi : 1 < ϑ⁻¹ := by rw [one_lt_inv₀ h0]; exact h1
  set y : ℝ≥0 := (1 + ϑ⁻¹) / 2
  have hy1 : 1 < y := by
    rw [← NNReal.coe_lt_coe]; simp only [y, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 hi; simp only [NNReal.coe_one] at this; linarith
  have hy2 : y < ϑ⁻¹ := by
    rw [← NNReal.coe_lt_coe]; simp only [y, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 hi; simp only [NNReal.coe_one] at this; linarith
  refine ⟨y ^ (((3 : ℕ) : ℝ)⁻¹), NNReal.one_lt_rpow hy1 (by positivity), ?_⟩
  rw [NNReal.rpow_inv_natCast_pow y (by norm_num)]
  calc y * ϑ < ϑ⁻¹ * ϑ := mul_lt_mul_of_pos_right hy2 h0
    _ = 1 := inv_mul_cancel₀ h0.ne'

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

structure IsResidueLift (h : WeierstrassDivisionData v θ ρ A W) (σ0 : K →+* F) (ρ' : ℝ≥0) (jH : A ⧸ residueZeroIdeal h →+* F) : Prop where
  iso : ∀ y, ‖jH y‖₊ = residueValuation h y
  close : ∀ s : A, IsIndexZero v θ ρ s → ‖jH (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s‖₊ < v s
  seq : ∀ y, ∀ δ : ℝ≥0, 0 < δ → ∃ a : A, Ideal.Quotient.mk (residueZeroIdeal h) a = y ∧
    ‖jH y - σ0 a‖₊ ≤ δ ∧ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' a ≤ residueValuation h y
  rle : ρ' ≤ ρ
  rpos : 0 < ρ'
  Wlt : v W < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' W

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

theorem evalMonomial_single {H : Type*} [Field H] {p : ℕ} [Fact p.Prime] {n : ℕ} (u : Fin n → H) (i : Fin n) :
    evalMonomial u (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin n → Fin p) = u i := by
  rw [evalMonomial, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

theorem ringMonomial_single {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime] {n : ℕ} (ut : Fin n → B) (i : Fin n) :
    ringMonomial p ut (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin n → Fin p) = ut i := by
  rw [ringMonomial, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm
