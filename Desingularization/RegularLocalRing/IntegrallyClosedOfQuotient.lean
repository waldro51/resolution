module

public import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

@[expose] public section

open IsLocalRing

universe u

namespace Desingularization.RegularLocalRings.Normality

open Polynomial

variable {R : Type u} [CommRing R] [IsDomain R]

theorem exists_algebraMap_eq_of_isIntegral_of_mul_eq_algebraMap {x : R} (hP : (Ideal.span ({x} : Set R)).IsPrime) (hx0 : x ≠ 0) {y : FractionRing R}
    (hy : IsIntegral R y) {a : R} (ha : y * algebraMap R (FractionRing R) x = algebraMap R _ a) :
    ∃ b : R, algebraMap R (FractionRing R) b = y := by
  obtain ⟨p, hpm, hp0⟩ := hy
  have hd := dvd_pow_natDegree_of_aeval_eq_zero hpm x a y (by rw [aeval_def]; exact hp0) ha
  have hmem : a ∈ Ideal.span ({x} : Set R) :=
    hP.mem_of_pow_mem _ (Ideal.mem_span_singleton.mpr hd)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨b, ?_⟩
  have hx' : algebraMap R (FractionRing R) x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hx0
  rw [map_mul] at ha
  exact (mul_right_cancel₀ hx' ha).symm

def conductor (z : FractionRing R) : Ideal R where
  carrier := {r | ∀ n : ℕ, ∃ a : R, algebraMap R (FractionRing R) r * z ^ n = algebraMap R _ a}
  add_mem' := by
    intro r s hr hs n
    obtain ⟨a, ha⟩ := hr n; obtain ⟨b, hb⟩ := hs n
    exact ⟨a + b, by rw [map_add, add_mul, ha, hb, map_add]⟩
  zero_mem' := fun n => ⟨0, by simp⟩
  smul_mem' := by
    intro c r hr n
    obtain ⟨a, ha⟩ := hr n
    exact ⟨c * a, by rw [smul_eq_mul, map_mul, mul_assoc, ha, map_mul]⟩

def idealMultipliers (J : Ideal R) : Submodule R (FractionRing R) where
  carrier := {u | ∀ j ∈ J, ∃ j' ∈ J, u * algebraMap R (FractionRing R) j = algebraMap R _ j'}
  add_mem' := by
    intro u v hu hv j hj
    obtain ⟨a, haJ, ha⟩ := hu j hj; obtain ⟨b, hbJ, hb⟩ := hv j hj
    exact ⟨a + b, J.add_mem haJ hbJ, by rw [add_mul, ha, hb, map_add]⟩
  zero_mem' := fun j _ => ⟨0, J.zero_mem, by simp⟩
  smul_mem' := by
    intro c u hu j hj
    obtain ⟨a, haJ, ha⟩ := hu j hj
    exact ⟨c * a, J.mul_mem_left c haJ, by rw [Algebra.smul_def, mul_assoc, ha, map_mul]⟩

variable [IsNoetherianRing R] [IsLocalRing R]

theorem isIntegrallyClosed_of_quotient_span_singleton {x : R} (hx : x ∈ maximalIdeal R)
    [hP : (Ideal.span ({x} : Set R)).IsPrime] [IsIntegrallyClosed (R ⧸ Ideal.span ({x} : Set R))]
    (hx0 : x ≠ 0) : IsIntegrallyClosed R := by
  classical
  set K := FractionRing R
  set ι := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  have hx' : ι x ≠ 0 := (map_ne_zero_iff _ hinj).mpr hx0
  have hxjac : Ideal.span ({x} : Set R) ≤ Ideal.jacobson ⊥ :=
    ((Ideal.span_singleton_le_iff_mem _).mpr hx).trans (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  rw [isIntegrallyClosed_iff K]
  intro z hz
  set J := conductor z
  have hJx : ∀ t : R, x * t ∈ J → t ∈ J := by
    intro t ht n
    obtain ⟨a, ha⟩ := ht n
    obtain ⟨b, hb⟩ := exists_algebraMap_eq_of_isIntegral_of_mul_eq_algebraMap hP hx0 ((isIntegral_algebraMap (x := t)).mul (hz.pow n)) (a := a)
      (by rw [← ha, map_mul]; ring)
    exact ⟨b, hb.symm⟩
  have hJfg : J.FG := IsNoetherian.noetherian J
  obtain ⟨d, hd, hdI⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) hz.fg_adjoin_singleton
  have hdJ : d ∈ J := by
    intro n
    obtain ⟨b, hb⟩ := hdI (z ^ n) (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R z) n)
    exact ⟨b, by rw [← Algebra.smul_def]; exact hb.symm⟩
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  obtain ⟨j0, hj0J, hj0x⟩ : ∃ j0 ∈ J, j0 ∉ Ideal.span ({x} : Set R) := by
    by_contra h
    push Not at h
    have hle : J ≤ Ideal.span ({x} : Set R) • J := by
      intro j hj
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (h j hj)
      have htJ : t ∈ J := hJx t (by rw [mul_comm]; exact hj)
      rw [mul_comm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) htJ
    have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ J hJfg hle hxjac
    exact hd0 ((Submodule.eq_bot_iff J).mp this d hdJ)
  have hj00 : ι j0 ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).mpr ?_
    rintro rfl; exact hj0x (Ideal.zero_mem _)
  set E := idealMultipliers J
  have hzE : z ∈ E := by
    intro j hj
    obtain ⟨a, ha⟩ := hj 1
    refine ⟨a, ?_, by rw [mul_comm, ← ha, pow_one]⟩
    intro n
    obtain ⟨b, hb⟩ := hj (n + 1)
    exact ⟨b, by rw [← hb, ← ha, pow_one, pow_succ]; ring⟩
  have hEfg : E.FG := by
    refine Submodule.FG.of_le (Submodule.fg_span_singleton (ι j0)⁻¹) ?_
    intro u hu
    obtain ⟨j', -, h⟩ := hu j0 hj0J
    refine Submodule.mem_span_singleton.mpr ⟨j', ?_⟩
    rw [Algebra.smul_def, ← h, mul_assoc, mul_inv_cancel₀ hj00, mul_one]
  set D := R ⧸ Ideal.span ({x} : Set R)
  set L := FractionRing D
  set q : R →+* D := Ideal.Quotient.mk (Ideal.span ({x} : Set R))
  have hqinj : Function.Injective (algebraMap D L) := IsFractionRing.injective D L
  have hq0 : q j0 ≠ 0 := fun h => hj0x (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hq0' : algebraMap D L (q j0) ≠ 0 := (map_ne_zero_iff _ hqinj).mpr hq0
  have key : E ≤ 1 ⊔ Ideal.span ({x} : Set R) • E := by
    intro w hw
    obtain ⟨a0, -, ha0⟩ := hw j0 hj0J
    have hrel : ∀ j j' : R, w * ι j = ι j' → j' * j0 = a0 * j := by
      intro j j' h
      apply hinj
      rw [map_mul, map_mul, ← h, ← ha0]; ring
    set u : L := algebraMap D L (q a0) / algebraMap D L (q j0)
    set N : Submodule D L := Submodule.map (Algebra.linearMap D L) (J.map q : Submodule D D)
    have hN : N ≠ ⊥ := by
      intro h
      have : algebraMap D L (q j0) ∈ N := ⟨q j0, Ideal.mem_map_of_mem q hj0J, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hq0' this
    have hNfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian (J.map q))
    have hu : ∀ n ∈ N, u • n ∈ N := by
      rintro n ⟨i, hi, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hi
      obtain ⟨j', hj'J, hj'⟩ := hw j hj
      refine ⟨q j', Ideal.mem_map_of_mem q hj'J, ?_⟩
      change algebraMap D L (q j') = u * algebraMap D L (q j)
      rw [div_mul_eq_mul_div, eq_div_iff hq0', ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        hrel j j' hj']
    have hint : IsIntegral D u := isIntegral_of_smul_mem_submodule N hN hNfg u hu
    obtain ⟨cb, hcb⟩ := (isIntegrallyClosed_iff L).mp inferInstance hint
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cb
    have hca : q c * q j0 = q a0 := by
      apply hqinj
      rw [map_mul]
      rw [hcb, div_mul_cancel₀ _ hq0']
    set w1 : K := (w - ι c) / ι x
    have hw1 : w1 ∈ E := by
      intro j hj
      obtain ⟨j', hj'J, hj'⟩ := hw j hj
      have hmem : j' - c * j ∈ Ideal.span ({x} : Set R) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change q (j' - c * j) = 0
        have h1 : q j' * q j0 = q a0 * q j := by rw [← map_mul, ← map_mul, hrel j j' hj']
        have : q (j' - c * j) * q j0 = 0 := by
          rw [map_sub, map_mul, sub_mul, h1, ← hca]; ring
        exact (mul_eq_zero.mp this).resolve_right hq0
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
      have htJ : t ∈ J := hJx t (by rw [mul_comm, ht]; exact J.sub_mem hj'J (J.mul_mem_left c hj))
      refine ⟨t, htJ, ?_⟩
      rw [div_mul_eq_mul_div, sub_mul, hj', ← map_mul, ← map_sub, ← ht, map_mul,
        mul_div_assoc, div_self hx', mul_one]
    have hw_eq : w = ι c + x • w1 := by
      rw [Algebra.smul_def, mul_div_cancel₀ _ hx']; ring
    rw [hw_eq]
    exact Submodule.add_mem_sup (Submodule.mem_one.mpr ⟨c, rfl⟩)
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hw1)
  have hE1 : E ≤ 1 := Submodule.le_of_le_smul_of_le_jacobson_bot hEfg hxjac key
  exact Submodule.mem_one.mp (hE1 hzE)

end Desingularization.RegularLocalRings.Normality

namespace Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular

theorem isIntegrallyClosed_of_maximalIdeal_eq_bot (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    (h : maximalIdeal R = ⊥) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro y _
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) y
  have hb : IsUnit (b : R) := by
    by_contra hb
    have hm : (b : R) ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hb
    rw [h, Ideal.mem_bot] at hm
    exact nonZeroDivisors.ne_zero b.2 hm
  refine ⟨a * ↑hb.unit⁻¹, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc]
  congr 1
  rw [IsUnit.val_inv_mul, mul_one]

theorem isIntegrallyClosed_of_forall_spanFinrank_lt (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (IH : ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S],
      Submodule.spanFinrank (maximalIdeal S) < Submodule.spanFinrank (maximalIdeal R) →
        IsIntegrallyClosed S) :
    IsIntegrallyClosed R := by
  classical
  by_cases hsq : maximalIdeal R ≤ maximalIdeal R ^ 2
  · exact isIntegrallyClosed_of_maximalIdeal_eq_bot R
      (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.maximalIdeal_eq_bot_of_le_sq R hsq)
  obtain ⟨x, hx, hx2⟩ : ∃ x, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 := by
    by_contra hc
    push Not at hc
    exact hsq fun y hy => hc y hy
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton hx
  have hrq : IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx hx2
  have hlt : Submodule.spanFinrank (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))) <
      Submodule.spanFinrank (maximalIdeal R) := by
    have h1 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_succ_le R hx hx2
    have h2 : Submodule.spanFinrank (maximalIdeal R)
        = Module.finrank (ResidueField R) (CotangentSpace R) := by
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    omega
  have hic := IH _ hlt
  have hdom : IsDomain (R ⧸ Ideal.span ({x} : Set R)) := inferInstance
  have hP : (Ideal.span ({x} : Set R)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (Ideal.zero_mem _)
  exact Desingularization.RegularLocalRings.Normality.isIntegrallyClosed_of_quotient_span_singleton hx hx0

theorem isIntegrallyClosed_of_spanFinrank_le : ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
    Submodule.spanFinrank (maximalIdeal R) ≤ n → IsIntegrallyClosed R := by
  intro n
  induction n with
  | zero =>
    intro R _ _ h
    exact isIntegrallyClosed_of_forall_spanFinrank_lt R fun S _ _ hS => absurd (lt_of_lt_of_le hS h) (Nat.not_lt_zero _)
  | succ n IH =>
    intro R _ _ h
    exact isIntegrallyClosed_of_forall_spanFinrank_lt R fun S _ _ hS => IH S (by omega)

theorem isIntegrallyClosed_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] : IsIntegrallyClosed R :=
  isIntegrallyClosed_of_spanFinrank_le _ R le_rfl

end Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular
