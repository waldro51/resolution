module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section

section RationalModulo

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries

def IsRationalMod {R : Type*} [CommRing R] {σ : Type*} (t : R) (F : MvPowerSeries σ R) : Prop :=
  ∃ (h P : MvPolynomial σ R) (G : MvPowerSeries σ R), h.coeff 0 = 1 ∧
    (h : MvPowerSeries σ R) * F - (P : MvPowerSeries σ R) = C t * G

theorem exists_mul_eq_mul_add_C_mul_of_coe_sub_mul_eq {R : Type*} [CommRing R] [IsNoetherianRing R] {σ : Type*} [Finite σ] (s : R)
    (q r : MvPolynomial σ R) (X G : MvPowerSeries σ R)
    (h : (r : MvPowerSeries σ R) - (q : MvPowerSeries σ R) * X = C s * G) :
    ∃ u y z : MvPolynomial σ R, u.coeff 0 = 1 ∧ u * r = q * y + MvPolynomial.C s * z := by
  classical
  set J := MvPolynomial.idealOfVars σ R
  set I : Ideal (MvPolynomial σ R) := Ideal.span {q, MvPolynomial.C s}
  have hw : ∀ n : ℕ, r - (q * truncTotal n X + MvPolynomial.C s * truncTotal n G) ∈ J ^ n := by
    intro n
    have e := congrArg (truncTotalAlgHom σ R n) h
    rw [map_sub, map_mul, map_mul] at e
    have h1 : ∀ p : MvPolynomial σ R, truncTotalAlgHom σ R n (p : MvPowerSeries σ R) =
        Ideal.Quotient.mk (J ^ n) p := fun p => (truncTotalAlgHom σ R n).commutes p
    have h2 : (C s : MvPowerSeries σ R) =
        ((MvPolynomial.C s : MvPolynomial σ R) : MvPowerSeries σ R) :=
      (MvPolynomial.coe_C s).symm
    rw [h2, h1, h1, h1] at e
    rw [truncTotalAlgHom_apply, truncTotalAlgHom_apply, sub_eq_iff_eq_add] at e
    rw [← Ideal.Quotient.eq, map_add, map_mul, map_mul, e]
    ring
  have hM : Ideal.Quotient.mk I r ∈
      (⨅ i : ℕ, J ^ i • ⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    have e : Ideal.Quotient.mk I r =
        (r - (q * truncTotal n X + MvPolynomial.C s * truncTotal n G)) •
        (Ideal.Quotient.mk I 1) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one, Ideal.Quotient.eq,
        sub_sub_cancel]
      exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp)))
        (I.mul_mem_right _ (Ideal.subset_span (by simp)))
    rw [e]
    exact Submodule.smul_mem_smul (hw n) Submodule.mem_top
  obtain ⟨⟨j, hj⟩, hjr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff J _).1 hM
  have hmem : (1 - j) * r ∈ I := by
    have hjr' : Ideal.Quotient.mk I j * Ideal.Quotient.mk I r = Ideal.Quotient.mk I r := by
      have e := hjr
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at e
      exact e
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, sub_mul, one_mul, hjr',
      sub_self]
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨1 - j, a, b, ?_, ?_⟩
  · have := (MvPolynomial.mem_pow_idealOfVars_iff' 1 j).1 (by simpa using hj) 0 (by simp)
    simp [this]
  · rw [← hab]
    ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries

end RationalModulo

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries

private theorem exists_pow_dvd_of_mul_eq_pow_add_mul {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S] (t D : S) (hD : D ≠ 0) :
    ∃ k0 : ℕ, ∀ (m : ℕ) (Z V : S), D * Z = t ^ (m + k0) * V → ∃ a : S, Z = t ^ m * a := by
  obtain ⟨k0, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {t}) (Ideal.span {D} : Submodule S S)
  refine ⟨k0, fun m Z V e => ?_⟩
  have h1 : D * Z ∈ (Ideal.span {t} ^ (m + k0) • (⊤ : Submodule S S) ⊓ (Ideal.span {D} : Submodule S S)) := by
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, e]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hk (m + k0) (by omega), Nat.add_sub_cancel] at h1
  have h2 : D * Z ∈ Ideal.span {t} ^ m * Ideal.span {D} := by
    have hle : Ideal.span {t} ^ m • (Ideal.span {t} ^ k0 • (⊤ : Submodule S S) ⊓ (Ideal.span {D} : Submodule S S)) ≤
        Ideal.span {t} ^ m • (Ideal.span {D} : Submodule S S) := Submodule.smul_mono le_rfl inf_le_right
    have h3 := hle h1
    rwa [smul_eq_mul] at h3
  obtain ⟨w, hw, hw'⟩ := Ideal.mem_mul_span_singleton.1 h2
  have hZ : Z = w := by
    have h0 : D * (Z - w) = 0 := by rw [mul_sub, ← hw', mul_comm w D, sub_self]
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hD))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hw
  obtain ⟨a, ha⟩ := hw
  exact ⟨a, by rw [hZ, ← ha, mul_comm]⟩

theorem isRationalMod_pow_of_mul_eq {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {σ : Type*} [Finite σ] (t : R)
    (D N X : MvPowerSeries σ R) (hD : D ≠ 0) (hDX : D * X = N)
    (hDr : ∀ m : ℕ, IsRationalMod (t ^ m) D) (hNr : ∀ m : ℕ, IsRationalMod (t ^ m) N) : ∀ m : ℕ, IsRationalMod (t ^ m) X := by
  have : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  obtain ⟨k0, hk⟩ := exists_pow_dvd_of_mul_eq_pow_add_mul (C t : MvPowerSeries σ R) D hD
  intro m
  obtain ⟨hd, pd, Gd, hd0, ed⟩ := hDr (m + k0)
  obtain ⟨hn, pn, Gn, hn0, en⟩ := hNr (m + k0)
  have hW : ((hd * pn : MvPolynomial σ R) : MvPowerSeries σ R) - ((hn * pd : MvPolynomial σ R) : MvPowerSeries σ R) * X =
      C (t ^ (m + k0)) * ((hn : MvPowerSeries σ R) * Gd * X - (hd : MvPowerSeries σ R) * Gn) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul]
    linear_combination (hd : MvPowerSeries σ R) * en * (-1) + (hn : MvPowerSeries σ R) * X * ed
      - (hn : MvPowerSeries σ R) * (hd : MvPowerSeries σ R) * hDX
  obtain ⟨u, y, z, hu0, euz⟩ := exists_mul_eq_mul_add_C_mul_of_coe_sub_mul_eq (t ^ (m + k0)) (hn * pd) (hd * pn) X _ hW
  have euz' := congrArg (fun p : MvPolynomial σ R => (p : MvPowerSeries σ R)) euz
  simp only [MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_C] at euz'
  obtain ⟨a, ha⟩ := hk m ((hn : MvPowerSeries σ R) * (hd : MvPowerSeries σ R) * ((u : MvPowerSeries σ R) * X - (y : MvPowerSeries σ R)))
    ((z : MvPowerSeries σ R) - (u : MvPowerSeries σ R) * ((hn : MvPowerSeries σ R) * Gd * X - (hd : MvPowerSeries σ R) * Gn)
      + (hn : MvPowerSeries σ R) * Gd * ((u : MvPowerSeries σ R) * X - (y : MvPowerSeries σ R))) (by
    simp only [map_pow, MvPolynomial.coe_mul] at ed en euz' hW ⊢
    linear_combination (hn : MvPowerSeries σ R) * ((u : MvPowerSeries σ R) * X - (y : MvPowerSeries σ R)) * ed
      - (u : MvPowerSeries σ R) * hW + euz')
  refine ⟨hn * hd * u, hn * hd * y, a, ?_, ?_⟩
  · have e0 : ∀ p : MvPolynomial σ R, MvPolynomial.coeff 0 p = MvPolynomial.constantCoeff p := fun p => by
      rw [MvPolynomial.constantCoeff_eq]
    rw [e0, map_mul, map_mul, ← e0, ← e0, ← e0, hn0, hd0, hu0, one_mul, one_mul]
  · simp only [MvPolynomial.coe_mul, map_pow]
    rw [← ha]; ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries
