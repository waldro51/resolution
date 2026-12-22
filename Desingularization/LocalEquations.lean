module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LocalEquations

section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_mul_mem_of_map_le (M : Submonoid A) [IsLocalization M B] (I K : Ideal A)
    (hI : I.FG) (h : I.map (algebraMap A B) ≤ K.map (algebraMap A B)) :
    ∃ t ∈ M, ∀ a ∈ I, t * a ∈ K := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction_on with
  | empty => exact ⟨1, M.one_mem, fun a ha => by simp at ha; simp [ha]⟩
  | insert b s hb ih =>
    obtain ⟨t₁, ht₁, h₁⟩ := ih (le_trans (Ideal.map_mono (Ideal.span_mono (by simp))) h)
    obtain ⟨t₂, ht₂, h₂⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B K b).mp
      (h (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))))
    refine ⟨t₁ * t₂, mul_mem ht₁ ht₂, fun a ha => ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, Submodule.mem_sup] at ha
    obtain ⟨x, hx, z, hz, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have e : t₁ * t₂ * (r * b + z) = (t₁ * r) * (t₂ * b) + t₂ * (t₁ * z) := by ring
    rw [e]
    exact K.add_mem (K.mul_mem_left _ h₂) (K.mul_mem_left _ (h₁ z hz))

theorem map_le_map_of_mul_mem {C : Type*} [CommRing C] [Algebra A C] (t : A)
    [IsLocalization.Away t C] (I K : Ideal A) (h : ∀ a ∈ I, t * a ∈ K) :
    I.map (algebraMap A C) ≤ K.map (algebraMap A C) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  have hu : IsUnit (algebraMap A C t) := IsLocalization.Away.algebraMap_isUnit t
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
  exact Ideal.mem_map_of_mem _ (h a ha)

theorem exists_eq_unit_mul_algebraMap (M : Submonoid A) [IsLocalization M B] (z : B) :
    ∃ (a : A) (u : Bˣ), z = u * algebraMap A B a := by
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
  have hu : IsUnit (algebraMap A B m) := IsLocalization.map_units B m
  refine ⟨a, hu.unit⁻¹, ?_⟩
  rw [← IsLocalization.mk'_spec B a m, mul_comm (IsLocalization.mk' B a m), ← mul_assoc,
    hu.val_inv_mul, one_mul]

theorem span_range_unit_mul {n : ℕ} (u : Fin n → Bˣ) (x : Fin n → B) :
    Ideal.span (Set.range fun i => (u i : B) * x i) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : x i = ((u i)⁻¹ : Bˣ) * ((u i : B) * x i) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

end

variable {Y : Scheme.{u}}

theorem mem_basicOpen_of_mem_primeCompl (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) (t : Γ(Y, U.1))
    (ht : t ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) : y ∈ Y.basicOpen t := by
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  rw [Y.mem_basicOpen t y hy]
  exact IsLocalization.map_units (Y.presheaf.stalk y)
    (⟨t, ht⟩ : (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl)

theorem exists_mul_mem_of_map_germ_eq [IsLocallyNoetherian Y] (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1)
    (I K : Ideal Γ(Y, U.1))
    (h : I.map (Y.presheaf.germ U.1 y hy).hom = K.map (Y.presheaf.germ U.1 y hy).hom) :
    ∃ t ∈ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl,
      (∀ a ∈ I, t * a ∈ K) ∧ ∀ a ∈ K, t * a ∈ I := by
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨t₁, ht₁, h₁⟩ := exists_mul_mem_of_map_le (B := Y.presheaf.stalk y)
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl I K
    (IsNoetherian.noetherian I) h.le
  obtain ⟨t₂, ht₂, h₂⟩ := exists_mul_mem_of_map_le (B := Y.presheaf.stalk y)
    (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl K I
    (IsNoetherian.noetherian K) h.ge
  refine ⟨t₁ * t₂, mul_mem ht₁ ht₂, fun a ha => ?_, fun a ha => ?_⟩
  · rw [mul_comm t₁ t₂, mul_assoc]; exact K.mul_mem_left _ (h₁ a ha)
  · rw [mul_assoc]; exact I.mul_mem_left _ (h₂ a ha)

theorem ideal_affineBasicOpen_eq_map (U : Y.affineOpens) (t : Γ(Y, U.1)) (I : Y.IdealSheafData)
    (K : Ideal Γ(Y, U.1)) (h₁ : ∀ a ∈ I.ideal U, t * a ∈ K) (h₂ : ∀ a ∈ K, t * a ∈ I.ideal U) :
    I.ideal (Y.affineBasicOpen t) = K.map (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom := by
  let : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen t) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(Y, Y.basicOpen t) := U.2.isLocalization_of_eq_basicOpen t _ rfl
  rw [← I.map_ideal_basicOpen U t]
  exact le_antisymm (map_le_map_of_mul_mem t _ _ h₁) (map_le_map_of_mul_mem t _ _ h₂)

/-- Equal ideals at a stalk agree on a basic open neighborhood. -/
theorem exists_basicOpen_eq_of_germ [IsLocallyNoetherian Y] (I : Y.IdealSheafData)
    (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) (K : Ideal Γ(Y, U.1))
    (h : (I.ideal U).map (Y.presheaf.germ U.1 y hy).hom = K.map (Y.presheaf.germ U.1 y hy).hom) :
    ∃ t : Γ(Y, U.1), y ∈ Y.basicOpen t ∧
      I.ideal (Y.affineBasicOpen t) = K.map (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom := by
  obtain ⟨t, ht, h₁, h₂⟩ := exists_mul_mem_of_map_germ_eq U y hy _ _ h
  exact ⟨t, mem_basicOpen_of_mem_primeCompl U y hy t ht, ideal_affineBasicOpen_eq_map U t I K h₁ h₂⟩

end Desingularization.LocalEquations
