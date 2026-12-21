module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan

@[expose] public section

section CharacterPowerSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

section
variable {n : ℕ}

lemma isUnit_one_add_X (i : Fin n) : IsUnit (1 + X i : MvPowerSeries (Fin n) ℤ) :=
  isUnit_iff_constantCoeff.mpr (by simp)

noncomputable def oneAddXUnit (i : Fin n) : (MvPowerSeries (Fin n) ℤ)ˣ := (isUnit_one_add_X i).unit

lemma oneAddXUnit_val (i : Fin n) : ((oneAddXUnit i : (MvPowerSeries (Fin n) ℤ)ˣ) : MvPowerSeries (Fin n) ℤ) = 1 + X i := rfl

noncomputable def characterInt (l : Fin n → ℤ) : (MvPowerSeries (Fin n) ℤ)ˣ := ∏ i, oneAddXUnit i ^ l i

noncomputable def character (R : Type*) [CommRing R] (l : Fin n → ℤ) : MvPowerSeries (Fin n) R :=
  map (Int.castRingHom R) (characterInt l : MvPowerSeries (Fin n) ℤ)

noncomputable def prodOneAddXPow (R : Type*) [CommRing R] (m : Fin n → ℕ) : MvPowerSeries (Fin n) R :=
  ∏ i, (1 + X i) ^ m i

variable (R : Type*) [CommRing R]

lemma characterInt_add (l m : Fin n → ℤ) : characterInt (l + m) = characterInt l * characterInt m := by
  simp [characterInt, zpow_add, Finset.prod_mul_distrib]

lemma character_add (l m : Fin n → ℤ) : character R (l + m) = character R l * character R m := by
  simp [character, characterInt_add]

lemma character_zero : character R (0 : Fin n → ℤ) = 1 := by
  simp [character, characterInt]

lemma prodOneAddXPow_add (a b : Fin n → ℕ) : prodOneAddXPow R (a + b) = prodOneAddXPow R a * prodOneAddXPow R b := by
  simp [prodOneAddXPow, pow_add, Finset.prod_mul_distrib]

lemma constantCoeff_prodOneAddXPow (a : Fin n → ℕ) : constantCoeff (prodOneAddXPow R a) = 1 := by
  simp [prodOneAddXPow]

lemma map_intCast_prodOneAddXPow (a : Fin n → ℕ) : map (Int.castRingHom R) (prodOneAddXPow ℤ a) = prodOneAddXPow R a := by
  simp [prodOneAddXPow, map_prod, map_pow]

lemma prodOneAddXPow_int_eq_prod_oneAddXUnit_zpow (a : Fin n → ℕ) :
    prodOneAddXPow ℤ a = ((∏ i, oneAddXUnit i ^ ((a i : ℕ) : ℤ) : (MvPowerSeries (Fin n) ℤ)ˣ) : MvPowerSeries (Fin n) ℤ) := by
  simp [prodOneAddXPow, oneAddXUnit_val, zpow_natCast]

lemma characterInt_mul_prodOneAddXPow (l : Fin n → ℤ) :
    (characterInt l : MvPowerSeries (Fin n) ℤ) * prodOneAddXPow ℤ (fun i => (-l i).toNat) = prodOneAddXPow ℤ (fun i => (l i).toNat) := by
  have h : ∀ i, oneAddXUnit (n := n) i ^ l i * oneAddXUnit i ^ (((-l i).toNat : ℕ) : ℤ) = oneAddXUnit i ^ (((l i).toNat : ℕ) : ℤ) :=
    fun i => by rw [← zpow_add]; congr 1; omega
  simp only [prodOneAddXPow_int_eq_prod_oneAddXUnit_zpow, characterInt, ← Units.val_mul, ← Finset.prod_mul_distrib, h]

lemma character_mul_prodOneAddXPow (l : Fin n → ℤ) :
    character R l * prodOneAddXPow R (fun i => (-l i).toNat) = prodOneAddXPow R (fun i => (l i).toNat) := by
  rw [character, ← map_intCast_prodOneAddXPow R (fun i => (-l i).toNat), ← map_intCast_prodOneAddXPow R (fun i => (l i).toNat), ← map_mul, characterInt_mul_prodOneAddXPow]

lemma constantCoeff_character (l : Fin n → ℤ) : constantCoeff (character R l) = 1 := by
  have h := congrArg constantCoeff (character_mul_prodOneAddXPow R l)
  rwa [map_mul, constantCoeff_prodOneAddXPow, constantCoeff_prodOneAddXPow, mul_one] at h

lemma coeff_character (l : Fin n → ℤ) (d : Fin n →₀ ℕ) :
    coeff d (character R l) = ((coeff d (characterInt l : MvPowerSeries (Fin n) ℤ) : ℤ) : R) := by
  simp [character, coeff_map]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

end CharacterPowerSeries

section CharacterExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

lemma isUnit_prodOneAddXPow (R : Type*) [CommRing R] {n : ℕ} (a : Fin n → ℕ) : IsUnit (prodOneAddXPow R a) := by
  rw [← map_intCast_prodOneAddXPow, prodOneAddXPow_int_eq_prod_oneAddXUnit_zpow]
  exact (Units.isUnit _).map _

theorem expansion_eq_of_isTorusPresentation {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) :
    ∃ h : p.N = j, ∀ l, ∀ f ∈ G.pc l, p.τ f = C f * character K (fun i => l (Fin.cast h i)) := by
  obtain ⟨-, -, h, H⟩ := hp
  refine ⟨h, fun l f hf => ?_⟩
  have H1 : p.τ f * prodOneAddXPow K (fun i => (-(l (Fin.cast h i))).toNat) =
      C f * prodOneAddXPow K (fun i => (l (Fin.cast h i)).toNat) := H l f hf
  have H2 : character K (fun i => l (Fin.cast h i)) * prodOneAddXPow K (fun i => (-(l (Fin.cast h i))).toNat) =
      prodOneAddXPow K (fun i => (l (Fin.cast h i)).toNat) :=
    character_mul_prodOneAddXPow K (fun i => l (Fin.cast h i))
  apply (isUnit_prodOneAddXPow K (fun i => (-(l (Fin.cast h i))).toNat)).mul_right_cancel
  rw [H1, mul_assoc, H2]

theorem algHom_ext_primeField_of_eqOn_component {L : Type*} [CommRing L] [Algebra (⊥ : Subfield k) L] (G : TorusGrading k K j)
    (φ ψ : K →ₐ[(⊥ : Subfield k)] L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : φ = ψ := by
  have hsup : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := by
    intro x hx
    refine Submodule.iSup_induction (motive := fun x => φ x = ψ x) G.pc hx ?_ ?_ ?_
    · intro l y hy
      exact h l y hy
    · simp
    · intro y z hy hz
      simp only [map_add, hy, hz]
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hbb := hsup b hb
  have h1 : φ b * φ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have h2 : ψ b * ψ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have key : φ b⁻¹ = ψ b⁻¹ := by
    calc φ b⁻¹ = φ b⁻¹ * (ψ b * ψ b⁻¹) := by rw [h2, mul_one]
      _ = (φ b * φ b⁻¹) * ψ b⁻¹ := by rw [hbb]; ring
      _ = ψ b⁻¹ := by rw [h1, one_mul]
  rw [div_eq_mul_inv, map_mul, map_mul, hsup a ha, key]

noncomputable def componentCharacterMul (G : TorusGrading k K j) (l : Fin j → ℤ) : G.pc l →ₗ[k] MvPowerSeries (Fin j) K :=
  (LinearMap.mulRight k (character K l)) ∘ₗ
    ((Algebra.ofId K (MvPowerSeries (Fin j) K)).restrictScalars k).toLinearMap ∘ₗ (G.pc l).subtype

lemma componentCharacterMul_apply (G : TorusGrading k K j) (l : Fin j → ℤ) (f : G.pc l) : componentCharacterMul G l f = C (f : K) * character K l := by
  simp [componentCharacterMul, MvPowerSeries.algebraMap_apply]

noncomputable def sumHomogeneousComponents (G : TorusGrading k K j) : (Π₀ l, G.pc l) →ₗ[k] K := DFinsupp.lsum ℕ fun l => (G.pc l).subtype

noncomputable def sumCharacterMul (G : TorusGrading k K j) : (Π₀ l, G.pc l) →ₗ[k] MvPowerSeries (Fin j) K := DFinsupp.lsum ℕ (componentCharacterMul G)

lemma ker_sumHomogeneousComponents_eq_bot (G : TorusGrading k K j) : LinearMap.ker (sumHomogeneousComponents G) = ⊥ := by
  exact LinearMap.ker_eq_bot.2 G.indep.dfinsupp_lsum_injective

noncomputable def characterExpansion (G : TorusGrading k K j) : K →ₗ[k] MvPowerSeries (Fin j) K :=
  sumCharacterMul G ∘ₗ (LinearMap.exists_leftInverse_of_injective (sumHomogeneousComponents G) (ker_sumHomogeneousComponents_eq_bot G)).choose

lemma characterExpansion_of_mem_component (G : TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    characterExpansion G f = C f * character K l := by
  have hex := LinearMap.exists_leftInverse_of_injective (sumHomogeneousComponents G)
    (ker_sumHomogeneousComponents_eq_bot G)
  have hf' : sumHomogeneousComponents G (DFinsupp.single l ⟨f, hf⟩) = f := by
    simp [sumHomogeneousComponents]
  have hg : hex.choose f = DFinsupp.single l ⟨f, hf⟩ := by
    have := LinearMap.congr_fun hex.choose_spec (DFinsupp.single l ⟨f, hf⟩)
    rwa [LinearMap.comp_apply, hf', LinearMap.id_apply] at this
  show sumCharacterMul G (hex.choose f) = _
  rw [hg]
  simp [sumCharacterMul, componentCharacterMul_apply]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

end CharacterExpansion
