module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift

open Ideal

section

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem eq_of_mul_left_eq_of_mem_nonZeroDivisors {f x y : C} (hf : f ∈ nonZeroDivisors C) (h : f * x = f * y) : x = y := by
  have : f * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp hf) _ this)

variable (ι : A →+* B) (γ : A →+* C) (𝔞 : Ideal A)

end

section

variable {R : Type*} [CommRing R]

theorem exists_local_generator_of_mul_eq_span_singleton {L : Type*} [CommRing L] [IsLocalRing L] (γ : R →+* L) (I J : Ideal R) {f : R}
    (hf : f ∈ nonZeroDivisors R) (hMulEqSpan : I * J = Ideal.span {f}) :
    ∃ u a, IsUnit (γ u) ∧ a ∈ J ∧ (∀ z ∈ J, ∃ e, u * z = a * e) ∧ (∀ y, a * y = 0 → u * y = 0) := by
  let G : Set R := {c | ∃ x ∈ I, ∃ y ∈ J, f * c = x * y}
  have hle : I * J ≤ Ideal.span {f} * Ideal.span G := by
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    have : x * y ∈ Ideal.span {f} := hMulEqSpan ▸ Ideal.mul_mem_mul hx hy
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨c, Ideal.subset_span ⟨x, hx, y, hy, by rw [mul_comm, hc]⟩, by rw [mul_comm, hc]⟩
  have hfm : f ∈ Ideal.span {f} * Ideal.span G := hle (hMulEqSpan ▸ Ideal.mem_span_singleton_self f)
  obtain ⟨d, hd, hfd⟩ := Ideal.mem_span_singleton_mul.mp hfm
  have hd1 : d = 1 := eq_of_mul_left_eq_of_mem_nonZeroDivisors hf (by rw [hfd, mul_one])
  rw [hd1] at hd
  obtain ⟨c, ⟨x, hx, y, hy, hc⟩, hcu⟩ : ∃ c ∈ G, IsUnit (γ c) := by
    by_contra hcon
    push Not at hcon
    have : Ideal.span G ≤ (IsLocalRing.maximalIdeal L).comap γ :=
      Ideal.span_le.mpr fun c hcG => (IsLocalRing.mem_maximalIdeal _).mpr (hcon c hcG)
    have h1 := this hd
    rw [Ideal.mem_comap, map_one] at h1
    exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one
  refine ⟨c, y, hcu, hy, fun z hz => ?_, fun w hw => ?_⟩
  · have : x * z ∈ Ideal.span {f} := hMulEqSpan ▸ Ideal.mul_mem_mul hx hz
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp this
    refine ⟨e, eq_of_mul_left_eq_of_mem_nonZeroDivisors hf ?_⟩
    calc f * (c * z) = (f * c) * z := by ring
      _ = y * (x * z) := by rw [hc]; ring
      _ = f * (y * e) := by rw [← he]; ring
  · apply eq_of_mul_left_eq_of_mem_nonZeroDivisors hf
    calc f * (c * w) = x * (y * w) := by rw [← mul_assoc, hc]; ring
      _ = f * 0 := by rw [hw]; ring

variable {S : Type*} [CommRing S] [Algebra R S]

theorem algebraMap_mem_nonZeroDivisors_of_away (u : R) [IsLocalization.Away u S] (a : R) (ha : ∀ y, a * y = 0 → u * y = 0) :
    algebraMap R S a ∈ nonZeroDivisors S := by
  refine mem_nonZeroDivisors_iff_right.mpr fun z hz => ?_
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers u) z
  have h0 : algebraMap R S (x * a) = 0 := by
    rw [map_mul, ← hxs, mul_right_comm, hz, zero_mul]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) S _).mp h0
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  have hux : u * (u ^ k * x) = 0 := ha _ (by rw [← hm0]; ring)
  have hx0 : algebraMap R S x = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers u) S _).mpr
      ⟨⟨u ^ (k + 1), Submonoid.pow_mem _ (Submonoid.mem_powers u) _⟩, by
        show u ^ (k + 1) * x = 0
        rw [← hux]; ring⟩
  have hsu : IsUnit (algebraMap R S s) := IsLocalization.map_units S s
  rw [hx0] at hxs
  exact (hsu.mul_left_eq_zero).mp hxs

theorem map_eq_span_singleton_of_away (u : R) [IsLocalization.Away u S] (J : Ideal R) (a : R) (haJ : a ∈ J)
    (h : ∀ z ∈ J, ∃ e, u * z = a * e) :
    J.map (algebraMap R S) = Ideal.span {algebraMap R S a} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ haJ)))
  obtain ⟨e, he⟩ := h z hz
  obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := S) u
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  refine ⟨algebraMap R S e * ↑v⁻¹, ?_⟩
  have : algebraMap R S u * algebraMap R S z = algebraMap R S a * algebraMap R S e := by
    rw [← map_mul, ← map_mul, he]
  rw [← hv] at this
  calc algebraMap R S e * ↑v⁻¹ * algebraMap R S a
      = ↑v⁻¹ * (algebraMap R S a * algebraMap R S e) := by ring
    _ = ↑v⁻¹ * (↑v * algebraMap R S z) := by rw [this]
    _ = algebraMap R S z := by rw [← mul_assoc, Units.inv_mul, one_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift
