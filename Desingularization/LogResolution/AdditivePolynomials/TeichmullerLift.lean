module

public import Desingularization.LogResolution.AdditivePolynomials.LimitLift

@[expose] public section

section LimitLiftMul

open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.mul_eq_sum_addDigit_addCarry {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') : y * y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
    evalMonomial z (addDigit (one_lt_prime (p := p)) I J) *
      (evalMonomial z (addCarry (one_lt_prime (p := p)) I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p := by
  conv_lhs => rw [(pBasisCoeff_mem_and_eq_sum H.pb hy.1).2, (pBasisCoeff_mem_and_eq_sum H.pb hy'.1).2]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [evalMonomial_eq_digitMonomial, evalMonomial_eq_digitMonomial, evalMonomial_eq_digitMonomial, evalMonomial_eq_digitMonomial]
  linear_combination (pBasisCoeff p A z y I ^ p * pBasisCoeff p A z y' J ^ p) * digitMonomial_mul (one_lt_prime (p := p)) z I J

theorem IsApproxLift.coeffNormLe_limitLift_mul_sub (n : ℕ) : ∀ y y', InUnitBall A y → InUnitBall A y' →
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ (y * y') - limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : limitLift p A z zs φ₁ (y * y') - limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' =
        (limitLift p A z zs φ₁ (y * y') - φ₁ (y * y')) + (φ₁ (y * y') - φ₁ y * φ₁ y') -
        (limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' - φ₁ y * φ₁ y') := by ring
    rw [e]
    exact ((H.coeffNormLe_limitLift_sub_initialLift (hy.mul hy')).add (H.isApproxHom.mul y y' hy hy')).sub
      (coeffNormLe_mul_sub (H.coeffNormLe_one_limitLift hy) (H.isApproxHom.bd y' hy') (H.coeffNormLe_limitLift_sub_initialLift hy) (H.coeffNormLe_limitLift_sub_initialLift hy'))
  | succ n ih =>
    intro y y' hy hy'
    have hp := one_lt_prime (p := p)
    have hU : ∀ I J, InUnitBall A (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) := fun I J =>
      (inUnitBall_evalMonomial H.pb _).mul ((H.inUnitBall_pBasisCoeff hy I).mul (H.inUnitBall_pBasisCoeff hy' J))
    have hU2 : ∀ I J, InUnitBall A (evalMonomial z (addDigit hp I J) * (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p) :=
      fun I J => (inUnitBall_evalMonomial H.pb _).mul ((hU I J).pow p)
    have L : limitLift p A z zs φ₁ (y * y') = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p, digitMonomial zs (addDigit hp I J) *
        limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) ^ p := by
      rw [H.mul_eq_sum_addDigit_addCarry hy hy', H.limitLift_sum _ _ fun I _ => InUnitBall.sum _ _ fun J _ => hU2 I J]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [H.limitLift_sum _ _ fun J _ => hU2 I J]
      exact Finset.sum_congr rfl fun J _ => H.limitLift_evalMonomial_mul_pow _ (hU I J)
    have R : limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' = ∑ I : Fin s → Fin p, ∑ J : Fin s → Fin p,
        digitMonomial zs (addDigit hp I J) *
        (digitMonomial zs (addCarry hp I J) * (limitLift p A z zs φ₁ (pBasisCoeff p A z y I) * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J))) ^ p := by
      rw [H.limitLift_eq_sum_digitMonomial_mul_pow hy, H.limitLift_eq_sum_digitMonomial_mul_pow hy', Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      linear_combination (limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J) ^ p) *
        digitMonomial_mul hp zs I J
    rw [L, R, ← Finset.sum_sub_distrib]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun J _ => ?_
    rw [← mul_sub, ← sub_pow_char]
    refine (H.digitMonomial_mem_and_coeffNormLe_one _).2.one_mul ?_
    rw [pow_pow_succ]
    refine CoeffNormLe.pow ?_ p
    have e : limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) -
        digitMonomial zs (addCarry hp I J) * (limitLift p A z zs φ₁ (pBasisCoeff p A z y I) * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J)) =
        (limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J) * (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) -
          limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J)) * limitLift p A z zs φ₁ (pBasisCoeff p A z y I * pBasisCoeff p A z y' J)) +
        limitLift p A z zs φ₁ (evalMonomial z (addCarry hp I J)) *
          (limitLift p A z zs φ₁ (pBasisCoeff p A z y I * pBasisCoeff p A z y' J) -
            limitLift p A z zs φ₁ (pBasisCoeff p A z y I) * limitLift p A z zs φ₁ (pBasisCoeff p A z y' J)) := by
      rw [H.limitLift_evalMonomial]; ring
    rw [e]
    exact (ih _ _ (inUnitBall_evalMonomial H.pb _) ((H.inUnitBall_pBasisCoeff hy I).mul (H.inUnitBall_pBasisCoeff hy' J))).add
      ((H.coeffNormLe_one_limitLift (inUnitBall_evalMonomial H.pb _)).one_mul (ih _ _ (H.inUnitBall_pBasisCoeff hy I) (H.inUnitBall_pBasisCoeff hy' J)))

theorem IsApproxLift.limitLift_mul {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') :
    limitLift p A z zs φ₁ (y * y') = limitLift p A z zs φ₁ y * limitLift p A z zs φ₁ y' :=
  sub_eq_zero.1 (eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.coeffNormLe_limitLift_mul_sub n y y' hy hy')

theorem IsApproxLift.coeff_zero_digitMonomial (I : Fin s → Fin p) : PowerSeries.coeff 0 (digitMonomial zs I) = evalMonomial z I := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, digitMonomial, evalMonomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, (H.zs i).2.1]

theorem IsApproxLift.norm_coeff_zero_limitLift_sub_le (n : ℕ) : ∀ y, InUnitBall A y →
    ‖PowerSeries.coeff 0 (limitLift p A z zs φ₁ y) - y‖ ≤ ε ^ (p ^ n) := by
  induction n with
  | zero =>
    intro y hy
    rw [pow_zero, pow_one]
    have e : PowerSeries.coeff 0 (limitLift p A z zs φ₁ y) - y =
        PowerSeries.coeff 0 (limitLift p A z zs φ₁ y - φ₁ y) + (PowerSeries.coeff 0 (φ₁ y) - y) := by
      rw [map_sub]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (H.coeffNormLe_limitLift_sub_initialLift hy 0) (H.a y hy.1 hy.2).2)
  | succ n ih =>
    intro y hy
    have key : PowerSeries.coeff 0 (∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p) -
        ∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p =
        ∑ I, evalMonomial z I * (PowerSeries.coeff 0 (limitLift p A z zs φ₁ (pBasisCoeff p A z y I)) - pBasisCoeff p A z y I) ^ p := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      simp_rw [map_mul, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, H.coeff_zero_digitMonomial, sub_pow_char, mul_sub,
        Finset.sum_sub_distrib]
    rw [← (pBasisCoeff_mem_and_eq_sum H.pb hy.1).2] at key
    rw [H.limitLift_eq_sum_digitMonomial_mul_pow hy, key]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg H.h0 _) fun I _ => ?_
    rw [norm_mul, norm_pow, pow_pow_succ]
    exact (mul_le_mul (inUnitBall_evalMonomial H.pb I).2 (pow_le_pow_left₀ (norm_nonneg _) (ih _ (H.inUnitBall_pBasisCoeff hy I)) p)
      (pow_nonneg (norm_nonneg _) _) zero_le_one).trans (le_of_eq (one_mul _))

theorem IsApproxLift.coeff_zero_limitLift {y : P} (hy : InUnitBall A y) : PowerSeries.coeff 0 (limitLift p A z zs φ₁ y) = y :=
  sub_eq_zero.1 (eq_zero_of_norm_le_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.norm_coeff_zero_limitLift_sub_le n y hy)

end

end Desingularization.LogResolution.AnalyticFrames.PBasisDigits

end LimitLiftMul

section ExtendByScaling

open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def scalarOfNorm (P₀ : Subfield P) (y : P) : P :=
  open Classical in if h : ∃ c ∈ P₀, ‖c‖ = ‖y‖ then h.choose else 1

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.scalarOfNorm_mem_and_norm_eq (y : P) : scalarOfNorm P₀ y ∈ P₀ ∧ ‖scalarOfNorm P₀ y‖ = ‖y‖ := by
  have h : ∃ c ∈ P₀, ‖c‖ = ‖y‖ := H.scal.2 ‖y‖ (norm_nonneg y)
  unfold scalarOfNorm; rw [dif_pos h]; exact h.choose_spec

theorem IsApproxLift.exists_scalar_norm_le (y : P) : ∃ c ∈ P₀, c ≠ 0 ∧ ‖y‖ ≤ ‖c‖ := by
  obtain ⟨c, hc, hn⟩ := H.scal.2 (max ‖y‖ 1) (le_max_of_le_right zero_le_one)
  refine ⟨c, hc, fun h0 => ?_, hn ▸ le_max_left _ _⟩
  rw [h0, norm_zero] at hn
  linarith [le_max_right ‖y‖ 1]

theorem IsApproxLift.exists_scalar_norm_le_and_norm_le (y y' : P) : ∃ c ∈ P₀, c ≠ 0 ∧ ‖y‖ ≤ ‖c‖ ∧ ‖y'‖ ≤ ‖c‖ := by
  obtain ⟨c, hc, hn⟩ := H.scal.2 (max (max ‖y‖ ‖y'‖) 1) (le_max_of_le_right zero_le_one)
  refine ⟨c, hc, fun h0 => ?_, hn ▸ (le_max_left _ _).trans (le_max_left _ _),
    hn ▸ (le_max_right _ _).trans (le_max_left _ _)⟩
  rw [h0, norm_zero] at hn
  linarith [le_max_right (max ‖y‖ ‖y'‖) 1]

theorem IsApproxLift.inUnitBall_div {y c : P} (hy : y ∈ A) (hc : c ∈ P₀) (hyc : ‖y‖ ≤ ‖c‖) : InUnitBall A (y / c) := by
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]; exact A.mul_mem hy (H.h0A (P₀.inv_mem hc))
  · rw [norm_div]; exact div_le_one_of_le₀ hyc (norm_nonneg _)

noncomputable def extendByScaling (H : IsApproxLift p P₀ N A z zs φ₁ ε) (y : P) : PowerSeries P :=
  PowerSeries.C (scalarOfNorm P₀ y) * limitLift p A z zs φ₁ (y / scalarOfNorm P₀ y)

theorem IsApproxLift.extendByScaling_eq {y c : P} (hy : y ∈ A) (hc : c ∈ P₀) (hc0 : c ≠ 0) (hyc : ‖y‖ ≤ ‖c‖) :
    extendByScaling H y = PowerSeries.C c * limitLift p A z zs φ₁ (y / c) := by
  obtain ⟨hd, hdn⟩ := H.scalarOfNorm_mem_and_norm_eq y
  unfold extendByScaling
  by_cases hy0 : y = 0
  · have : scalarOfNorm P₀ y = 0 := by rw [← norm_eq_zero, hdn, hy0, norm_zero]
    simp [this, hy0, H.limitLift_zero]
  · have hd0 : scalarOfNorm P₀ y ≠ 0 := by rw [← norm_ne_zero_iff, hdn]; exact norm_ne_zero_iff.2 hy0
    have hdc : scalarOfNorm P₀ y / c ∈ P₀ := P₀.div_mem hd hc
    have hdc1 : ‖scalarOfNorm P₀ y / c‖ ≤ 1 := by rw [norm_div, hdn]; exact div_le_one_of_le₀ hyc (norm_nonneg _)
    have e : y / c = (scalarOfNorm P₀ y / c) * (y / scalarOfNorm P₀ y) := by field_simp
    rw [e, H.limitLift_mul ⟨H.h0A hdc, hdc1⟩ (H.inUnitBall_div hy hd hdn.ge), H.limitLift_eq_C hdc hdc1, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ hc0]

noncomputable def IsApproxLift.ringHom : A →+* PowerSeries P where
  toFun y := extendByScaling H y
  map_one' := by
    show extendByScaling H (1 : P) = 1
    rw [H.extendByScaling_eq A.one_mem P₀.one_mem one_ne_zero (le_refl _)]
    simp [H.limitLift_one]
  map_mul' y y' := by
    obtain ⟨c, hc, hc0, hyc⟩ := H.exists_scalar_norm_le y
    obtain ⟨c', hc', hc0', hyc'⟩ := H.exists_scalar_norm_le y'
    simp only [Subring.coe_mul]
    rw [H.extendByScaling_eq y.2 hc hc0 hyc, H.extendByScaling_eq y'.2 hc' hc0' hyc',
      H.extendByScaling_eq (A.mul_mem y.2 y'.2) (P₀.mul_mem hc hc') (mul_ne_zero hc0 hc0')
        (by rw [norm_mul, norm_mul]; exact mul_le_mul hyc hyc' (norm_nonneg _) (norm_nonneg _))]
    have e : (y : P) * y' / (c * c') = (y / c) * (y' / c') := by field_simp
    rw [e, H.limitLift_mul (H.inUnitBall_div y.2 hc hyc) (H.inUnitBall_div y'.2 hc' hyc'), map_mul]
    ring
  map_zero' := by
    show extendByScaling H (0 : P) = 0
    rw [H.extendByScaling_eq A.zero_mem P₀.one_mem one_ne_zero (by simp)]
    simp [H.limitLift_zero]
  map_add' y y' := by
    obtain ⟨c, hc, hc0, h1, h2⟩ := H.exists_scalar_norm_le_and_norm_le (y : P) (y' : P)
    simp only [Subring.coe_add]
    rw [H.extendByScaling_eq y.2 hc hc0 h1, H.extendByScaling_eq y'.2 hc hc0 h2,
      H.extendByScaling_eq (A.add_mem y.2 y'.2) hc hc0 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)),
      add_div, H.limitLift_add (H.inUnitBall_div y.2 hc h1) (H.inUnitBall_div y'.2 hc h2), mul_add]

theorem IsApproxLift.ringHom_apply (y : A) : H.ringHom y = extendByScaling H y := rfl

theorem IsApproxLift.exists_ringHom_lift : ∃ φ : A →+* PowerSeries P, (∀ y : A, IsRestrictedSeriesLE N ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) ∧
    ∀ y : A, ‖(y : P)‖ ≤ 1 → IsRestrictedSeriesLE N ε (φ y - φ₁ y) := by
  refine ⟨H.ringHom, fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨hd, hdn⟩ := H.scalarOfNorm_mem_and_norm_eq (y : P)
    have hU : InUnitBall A ((y : P) / scalarOfNorm P₀ y) := H.inUnitBall_div y.2 hd hdn.ge
    rw [H.ringHom_apply, extendByScaling]
    refine ⟨isRestrictedSeriesLE_iff.2 ⟨mul_mem (C_mem_restrictedSubring (H.hAN (H.h0A hd))) (H.limitLift_mem_restrictedSubring hU), ?_⟩, ?_⟩
    · exact ((coeffNormLe_C hdn.le).mul (H.coeffNormLe_one_limitLift hU)).mono (le_of_eq (mul_one _))
    · rw [PowerSeries.coeff_C_mul, H.coeff_zero_limitLift hU]
      by_cases hy0 : (y : P) = 0
      · rw [hy0, zero_div, mul_zero]
      · have hd0 : scalarOfNorm P₀ (y : P) ≠ 0 := by
          rw [← norm_ne_zero_iff, hdn]; exact norm_ne_zero_iff.2 hy0
        exact mul_div_cancel₀ _ hd0
  · have hU : InUnitBall A (y : P) := ⟨y.2, hy⟩
    rw [H.ringHom_apply, H.extendByScaling_eq y.2 P₀.one_mem one_ne_zero (by simpa using hy), map_one, one_mul, div_one]
    exact isRestrictedSeriesLE_iff.2 ⟨sub_mem (H.limitLift_mem_restrictedSubring hU) (isRestrictedSeriesLE_iff.1 (H.a y y.2 hy).1).1, H.coeffNormLe_limitLift_sub_initialLift hU⟩

end

end Desingularization.LogResolution.AnalyticFrames.PBasisDigits

end ExtendByScaling

section TeichmullerLift

universe u
namespace Desingularization.LogResolution.AnalyticFrames

theorem existsTeichmullerLift {p : ℕ} [Fact p.Prime] : ExistsTeichmullerLift.{u} p := by
  intro P _ _ _ _ P₀ N A s z zs φ₁ ε hs h0A hAN hN hR h1 h0 ha hb hc hz
  exact (PBasisDigits.IsApproxLift.mk hs h0A hAN hN hR h1 h0 ha hb hc hz).exists_ringHom_lift

end Desingularization.LogResolution.AnalyticFrames

end TeichmullerLift
