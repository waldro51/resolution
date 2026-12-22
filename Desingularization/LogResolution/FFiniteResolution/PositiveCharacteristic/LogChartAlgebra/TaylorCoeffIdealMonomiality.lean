module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocallyGeneratedIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdeal
public import Mathlib.Data.List.GetD

@[expose] public section

section TaylorCoefficientIdealMonomial

section TaylorCoefficientIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsIntegralTaylorMap (π : IdealSheaf k K) (R : Subalgebra k K) (C : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation C 1 τ ∧ ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)

def HasTaylorMap (π : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  ∃ (C : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K), IsIntegralTaylorMap π R C τ

noncomputable def taylorCoefficientIdeal (π I : IdealSheaf k K) : IdealSheaf k K := fun R => by
  classical
  exact if h : HasTaylorMap π R then Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑h.choose_spec.choose) (I R) else (R : Set K)

theorem exists_taylorCoefficientIdeal_eq_coeffSpan {π I : IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) :
    ∃ (C : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      IsIntegralTaylorMap π R C τ ∧ taylorCoefficientIdeal π I R = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ (I R) := by
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  simp only [taylorCoefficientIdeal, dif_pos h]

def isMultiplicativeCoord {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

noncomputable def coordinates {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → K :=
  Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)

noncomputable def formalGroupLaw {σ : Type} (ε : σ → Bool) : σ → MvPowerSeries (σ ⊕ σ) K := fun i =>
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_formalGroupLaw {σ : Type} (ε : σ → Bool) (i : σ) : constantCoeff (formalGroupLaw (K := K) ε i) = 0 := by
  simp only [formalGroupLaw]; split_ifs <;> simp

theorem apply_coordinates_of_isLogTaylorTranslation {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) {τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K}
    (h : IsLogTaylorTranslation c 1 τ) (j : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) :
    τ (coordinates c j) = if isMultiplicativeCoord j then C (coordinates c j) * (1 + X j) else C (coordinates c j) + X j := by
  rcases j with i | i | i
  · simp [coordinates, isMultiplicativeCoord, h.1 i]
  · simp [coordinates, isMultiplicativeCoord, h.2.1 i]
  · simp [coordinates, isMultiplicativeCoord, h.2.2 i]

theorem flatten_C_X {σ σ' : Type} (j : σ) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C (X j : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = X (Sum.inl j) := by
  classical
  ext d
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.coeff_flatten, coeff_C, coeff_X]
  have key : d = Finsupp.single (Sum.inl j) 1 ↔
      (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.sumExponentEquiv σ σ' d).1 = Finsupp.single j 1 ∧ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.sumExponentEquiv σ σ' d).2 = 0 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      apply (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.sumExponentEquiv σ σ').injective
      refine Prod.ext ?_ ?_
      · rw [h1]; ext x; simp [Finsupp.single_apply]
      · rw [h2]; ext x; simp [Finsupp.single_apply]
  by_cases h2 : (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.sumExponentEquiv σ σ' d).2 = 0
  · rw [if_pos h2, coeff_X]
    by_cases h1 : (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.sumExponentEquiv σ σ' d).1 = Finsupp.single j 1
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, if_neg (fun h => h2 (key.1 h).2)]

theorem constantCoeff_subst {σ σ' : Type} [Finite σ] (g : σ → MvPowerSeries σ' K)
    (hg : ∀ i, constantCoeff (g i) = 0) (F : MvPowerSeries σ K) :
    constantCoeff (subst g F) = constantCoeff F := by
  have ha := hasSubst_of_constantCoeff_zero hg
  have h := constantCoeff_subst_eq_zero ha hg (f := F - C (constantCoeff F)) (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C] at h
  exact sub_eq_zero.1 h

theorem constantCoeff_mapCoeffsFlatten {σ σ' : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (F : MvPowerSeries σ' K) : constantCoeff (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten τ F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.coeff_mapCoeffsFlatten, map_zero]
  simp only [Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply, h0]

theorem flatten_C_mul {σ σ' : Type} (A B : MvPowerSeries σ K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C (A * B) : MvPowerSeries σ' (MvPowerSeries σ K)) =
      Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C A : MvPowerSeries σ' (MvPowerSeries σ K)) * Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C B) := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flattenHom_apply, ← Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flattenHom_apply, ← Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flattenHom_apply, map_mul, map_mul]

theorem flatten_C_add {σ σ' : Type} (A B : MvPowerSeries σ K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C (A + B) : MvPowerSeries σ' (MvPowerSeries σ K)) =
      Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C A : MvPowerSeries σ' (MvPowerSeries σ K)) + Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C B) := by
  rw [map_add, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten_add]

theorem flatten_C_one {σ σ' : Type} :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C (1 : MvPowerSeries σ K) : MvPowerSeries σ' (MvPowerSeries σ K)) = 1 := by
  rw [map_one, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten_one]

theorem mapCoeffsFlatten_eq_subst_formalGroupLaw {σ : Type} [Finite σ] (ε : σ → Bool) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (x : K) (j : σ)
    (hx : τ x = if ε j then C x * (1 + X j) else C x + X j) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten τ (τ x) = subst (formalGroupLaw ε) (τ x) := by
  have ha := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw (K := K) ε)
  have h1 : subst (formalGroupLaw (K := K) ε) (1 : MvPowerSeries σ K) = 1 := by
    rw [← substAlgHom_apply ha, map_one]
  have hC : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten (C (τ x) : MvPowerSeries σ (MvPowerSeries σ K)) =
      if ε j then C x * (1 + X (Sum.inl j)) else C x + X (Sum.inl j) := by
    rw [hx]
    cases ε j
    · simp only [Bool.false_eq_true, if_false]
      rw [flatten_C_add, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten_C_C, flatten_C_X]
    · simp only [if_true]
      rw [flatten_C_mul, flatten_C_add, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.flatten_C_C, flatten_C_one, flatten_C_X]
  rw [hx]
  cases he : ε j
  · simp only [Bool.false_eq_true, if_false]
    rw [map_add, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten_C, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten_X, hC, he]
    simp only [Bool.false_eq_true, if_false, subst_add ha, subst_C, subst_X ha, formalGroupLaw, he]
    ring
  · simp only [if_true]
    rw [map_mul, map_add, map_one, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten_C, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten_X, hC, he]
    simp only [if_true, subst_mul ha, subst_add ha, subst_C, subst_X ha, formalGroupLaw, he, h1]
    ring

theorem compExpansion_eq_subst_formalGroupLaw (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (ht : IsLogTaylorTranslation c 1 τ) (f : K) : compExpansion τ τ f = subst (formalGroupLaw isMultiplicativeCoord) (τ f) := by
  have ha := hasSubst_of_constantCoeff_zero (constantCoeff_formalGroupLaw (K := K) (isMultiplicativeCoord (r := c.r) (c := c.c) (d := c.d)))
  let τ1 : K →ₐ[(⊥ : Subfield k)] MvPowerSeries ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) K :=
    (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten τ).comp τ
  let τ2 : K →ₐ[(⊥ : Subfield k)] MvPowerSeries ((Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ⊕ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) K :=
    ((substAlgHom (R := K) ha).restrictScalars (⊥ : Subfield k)).comp τ
  have e1 : ∀ g, τ1 g = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.mapCoeffsFlatten τ (τ g) := fun g => rfl
  have e2 : ∀ g, τ2 g = subst (formalGroupLaw isMultiplicativeCoord) (τ g) := fun g => by simp [τ2]
  have hx : ∀ j, τ1 (coordinates c j) = τ2 (coordinates c j) := fun j => by
    rw [e1, e2]; exact mapCoeffsFlatten_eq_subst_formalGroupLaw isMultiplicativeCoord τ (coordinates c j) j (apply_coordinates_of_isLogTaylorTranslation c ht j)
  have key : τ1 = τ2 := (hTP K π R hpt c).2 τ1 τ2
    (fun g => by rw [e1, constantCoeff_mapCoeffsFlatten τ h0, h0]) (fun g => by rw [e2, constantCoeff_subst _ (constantCoeff_formalGroupLaw _), h0])
    (fun i => hx (Sum.inl i)) (fun i => hx (Sum.inr (Sum.inl i))) (fun i => hx (Sum.inr (Sum.inr i)))
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten, ← e1, key, e2]

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end TaylorCoefficientIdeal

section TaylorCoefficientIdealMonomial

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_X (R : Subalgebra k K) {σ : Type} (a : σ) : HasCoeffsIn (R : Set K) (X a : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_X_mul_X (R : Subalgebra k K) {σ : Type} (a b : σ) :
    HasCoeffsIn (R : Set K) (X a * X b : MvPowerSeries σ K) := by
  classical
  intro d; rw [X_def, X_def, monomial_mul_monomial, coeff_monomial]; split_ifs
  · simpa using R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_add (R : Subalgebra k K) {σ : Type} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := fun d => by
  rw [map_add]; exact R.add_mem (hF d) (hG d)

theorem hasCoeffsIn_formalGroupLaw (R : Subalgebra k K) {σ : Type} (ε : σ → Bool) (i : σ) :
    HasCoeffsIn (R : Set K) (formalGroupLaw (K := K) ε i) := by
  unfold formalGroupLaw
  refine hasCoeffsIn_add R (hasCoeffsIn_add R (hasCoeffsIn_X R _) (hasCoeffsIn_X R _)) ?_
  split_ifs
  · exact hasCoeffsIn_X_mul_X R _ _
  · intro d; rw [map_zero]; exact R.zero_mem

theorem coeffSpan_coeffSpan_subset (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : IsIntegralTaylorMap π R c τ)
    (J : Set K) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J := by
  rw [← hSA.DD_dbl τ τ hT.2.2]
  exact hSA.coeffSpan_subst_subset (c := formalGroupLaw isMultiplicativeCoord) (fun i => ⟨hasCoeffsIn_formalGroupLaw R _ i, constantCoeff_formalGroupLaw _ i⟩)
    (fun f => compExpansion_eq_subst_formalGroupLaw hTP hpt c τ hT.1 hT.2.1 f)

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] {R : Subalgebra k K} {τ : K → MvPowerSeries σ' K} {τ' : K → MvPowerSeries σ K}
    {cc : σ → MvPowerSeries σ' K} (hc : IsReparametrization R cc) (h : ∀ f, τ f = subst cc (τ' f)) (J : Set K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ' J := by
  obtain ⟨hnc, e, hdet⟩ := hc
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesHomExtensionLaws.inv cc e.symm hnc hdet
  apply subset_antisymm
  · exact hSA.coeffSpan_subst_subset hnc h
  · exact hSA.coeffSpan_subst_subset hc' (fun f => by rw [h, hinv])

theorem exists_isIntegralTaylorMap (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (c : LogCoordinates R (π R)) :
    ∃ τ, IsIntegralTaylorMap π R c τ := by
  obtain ⟨τ, h0, ht, hk⟩ := (hTP K π R hpt c).1 1
  exact ⟨τ, h0, ht, hk R.one_mem⟩

theorem hasTaylorMap_of_isLogRegular (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (hg : IsLogRegular π R) :
    HasTaylorMap π R := by
  obtain ⟨c⟩ := hg
  obtain ⟨τ, hτ⟩ := exists_isIntegralTaylorMap hTP hpt c
  exact ⟨c, τ, hτ⟩

theorem taylorCoefficientIdeal_eq_coeffSpan_of_isLogTaylorTranslation (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTP : TaylorMapExistsUniqueAtPoint k) (hTC : TaylorMapsDifferByReparam k)
    {π I : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R) (hπ : π R ⊆ R) (c' : LogCoordinates R (π R))
    (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0 : ∀ f, constantCoeff (τ' f) = f)
    (ht : IsLogTaylorTranslation c' 1 τ') : taylorCoefficientIdeal π I R = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ' (I R) := by
  obtain ⟨τ1, hτ1⟩ := exists_isIntegralTaylorMap hTP hpt c'
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) ⟨c', τ1, hτ1⟩
  rw [he]
  obtain ⟨cc, hcc, hf⟩ := hTC K π R hpt hπ c c' τ τ' ⟨hT.1, hT.2.1⟩ ⟨h0, ht⟩
  exact coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws hcc hf (I R)

theorem isTaylorCoeffIdeal_taylorCoefficientIdeal {π I : IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) : IsTaylorCoeffIdeal π I (taylorCoefficientIdeal π I) R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) h
  exact ⟨c, τ, hT.1, hT.2.1, he⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a _ _ hx => ?_) hx
  rw [Algebra.smul_def]; exact R.mul_mem a.2 hx

theorem coeffSpan_subset {R : Subalgebra k K} {σ : Type} {τ : K → MvPowerSeries σ K} (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {J : Set K} (hJ : J ⊆ R) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ J ⊆ R := by
  apply spanIn_subset
  rintro g ⟨f, hf, d, rfl⟩
  exact hk f (hJ hf) d

theorem isMonomialIdeal_taylorCoefficientIdeal (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hTP : TaylorMapExistsUniqueAtPoint k) (hML : TaylorStableIdealMonomial k) (hMonomialsMemMono : MonomialsMemMono k) {π I : IdealSheaf k K}
    {R : Subalgebra k K} (hpt : IsPoint R) (hπ : π R ⊆ R) (hI : I R ⊆ R) (h : HasTaylorMap π R) :
    IsMonomialIdeal π (taylorCoefficientIdeal π I) R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) h
  have hsub : taylorCoefficientIdeal π I R ⊆ R := he ▸ coeffSpan_subset hT.2.2 hI
  have hspan : spanIn R (taylorCoefficientIdeal π I R) = taylorCoefficientIdeal π I R := by rw [he]; exact spanIn_spanIn R _
  have hst : ∀ f ∈ taylorCoefficientIdeal π I R, HasCoeffsIn (taylorCoefficientIdeal π I R) (τ f) := by
    rw [he]
    intro f hf d
    exact coeffSpan_coeffSpan_subset hSA hTP hpt c τ hT (I R) (Submodule.subset_span ⟨f, hf, d, rfl⟩)
  have hM := hML K π R hpt c τ (taylorCoefficientIdeal π I R) hT.1 hT.2.1 hsub hspan hst
  unfold IsMonomialIdeal
  apply subset_antisymm
  · intro x hx
    rw [hM] at hx
    refine Submodule.span_mono ?_ hx
    rintro y ⟨hy, a, ha, rfl⟩
    exact ⟨hy, (hMonomialsMemMono K π R hpt hπ c a ha).1⟩
  · intro x hx
    rw [← hspan]
    exact Submodule.span_mono Set.inter_subset_left hx

theorem radicalIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : radicalIn R S ⊆ radicalIn R T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem subset_taylorCoefficientIdeal (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {π I : IdealSheaf k K} {R : Subalgebra k K} (h : HasTaylorMap π R) : I R ⊆ taylorCoefficientIdeal π I R := by
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) h
  rw [he]; exact hSA.subset_coeffSpan hT.1

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end TaylorCoefficientIdealMonomial

end TaylorCoefficientIdealMonomial

section TaylorCoefficientIdealCoherent

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; rw [Algebra.smul_def, mul_one]; exact a.2
  · intro hx; exact ⟨⟨x, hx⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn S (spanIn R A) = spanIn S A := by
  apply subset_antisymm
  · apply Submodule.span_le.2
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ spanIn S A) (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a z _ hz => ?_) hx
    have e1 : a • z = ((⟨(a : K), h a.2⟩ : S) • z) := by rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [e1]; exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

theorem hasCoeffsIn_of_subst (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {R : Subalgebra k K} {σ σ' : Type} [Finite σ]
    {τ : K → MvPowerSeries σ' K} {τ' : K → MvPowerSeries σ K} {cc : σ → MvPowerSeries σ' K}
    (hc : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc) (h : ∀ f, τ f = subst cc (τ' f))
    (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ' f)) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  intro f hf
  have := hSA.coefIn_subst (S := {1}) hc (by rw [spanIn_one]; exact hk f hf)
  rw [spanIn_one] at this
  rw [h]; exact this

theorem exists_taylorCoefficientIdeal_eq_spanIn_of_isLogChart (hB : SubalgebraSpecProperties k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hTC : TaylorMapsDifferByReparam k) (hCG : LogChartPointHasLogCoord k) (hLogChartTaylorMapExistsUnique : LogChartTaylorMapExistsUnique k) {π I : IdealSheaf k K} {V : BirationalSpace k K}
    {A' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hLC : IsLogChart π A' e Q y W a₀) (hA'V : spec A' ⊆ V)
    (hpt : ∀ R ∈ V, IsPoint R) (hπ : ∀ R, π R ⊆ R) (hIV : IsCoherentIdeal V I) :
    ∃ T : Set K, T ⊆ A' ∧ ∀ R' ∈ spec A', taylorCoefficientIdeal π I R' = spanIn R' T := by
  have hA' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A' := hLC.1
  obtain ⟨τA, hτA, hkA⟩ := (hLogChartTaylorMapExistsUnique K π A' r c d e Q y W a₀ hLC).1 1
  have hkA' : ∀ f ∈ A', HasCoeffsIn (A' : Set K) (τA f) := hkA A'.one_mem
  obtain ⟨SI, -, hSIA, -, hSI⟩ := hIV A' hA' hA'V
  have hG : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSet τA SI ⊆ A' := by
    rintro g ⟨f, hf, d, rfl⟩; exact hkA' f (hSIA hf) d
  obtain ⟨T, hTG, -, hT⟩ := hB.fin_span (hB.chart hA').1 hG
  refine ⟨T, hTG.trans hG, fun R' hR' => ?_⟩
  have hAR : A' ≤ R' := (hB.spec_iff.1 hR').2.1
  have hptR : IsPoint R' := hpt R' (hA'V hR')
  obtain ⟨C'', φ, -, -, -, -, hrel⟩ := hCG K π A' r c d e Q y W a₀ hLC R' hR'
  obtain ⟨τ'', hT''⟩ := exists_isIntegralTaylorMap hTP hptR C''
  obtain ⟨cc, hcc, hf⟩ := hrel τA τ'' hτA ⟨hT''.1, hT''.2.1⟩
  have hkR : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τA f) := hasCoeffsIn_of_subst hSA hcc.1 hf hT''.2.2
  rw [taylorCoefficientIdeal_eq_coeffSpan_of_isLogTaylorTranslation hSA hPowerSeriesHomExtensionLaws hTP hTC hptR (hπ R') C'' τ'' hT''.1 hT''.2.1, ← coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws hcc hf,
    hSI R' hR']
  obtain ⟨h1, h2⟩ := hSA.coeffSpan_spanIn τA (S := SI) hkR hAR
  rw [h1, ← h2]
  show spanIn R' (spanIn A' (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSet τA SI)) = spanIn R' T
  rw [← hT, spanIn_spanIn_of_le hAR]

end TaylorCoefficientIdeals

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isCoherentIdeal_taylorCoefficientIdeal (hB : SubalgebraSpecProperties k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hTC : TaylorMapsDifferByReparam k) (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hLogChartTaylorMapExistsUnique : LogChartTaylorMapExistsUnique k) {π I : IdealSheaf k K}
    {V : BirationalSpace k K} (hpt : ∀ R ∈ V, IsPoint R) (hπ : ∀ R, π R ⊆ R) (hgood : ∀ R ∈ V, IsLogRegular π R)
    (hIV : IsCoherentIdeal V I) (hπV : IsCoherentIdeal V π) : IsCoherentIdeal V (taylorCoefficientIdeal π I) := by
  intro chart hA0 hA0V
  obtain ⟨Sπ, hSπf, hSπA, -, hSπ⟩ := hπV chart hA0 hA0V
  have hloc : ∀ R ∈ spec chart, ∃ f, IsUnitIn R f ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.IsLocallyGeneratedAway chart (taylorCoefficientIdeal π I) (fun _ => True) f := by
    intro R hR
    obtain ⟨c⟩ := hgood R (hA0V hR)
    obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π chart R hA0 hR ⟨Sπ, hSπf, hSπA, hSπ⟩ c
    have hs0 : s ≠ 0 := hsU.2.1
    have hsp : spec (localizationAway chart s) ⊆ V := fun R' h => hA0V ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.mem_spec_localizationAway_iff hB hA0 hsA hs0).1 h).1
    obtain ⟨T, hTA, hT⟩ := exists_taylorCoefficientIdeal_eq_spanIn_of_isLogChart hB hSA hPowerSeriesHomExtensionLaws hTP hTC hCG hLogChartTaylorMapExistsUnique hLC hsp hpt hπ hIV
    exact ⟨s, hsU, hsA, hs0, trivial, T, hTA, fun _ _ => trivial, hT⟩
  have hsec := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.eq_spanIn_sectionsOnChart_of_isLocallyGeneratedAway hB hA0 (P := fun _ => True) (fun _ _ _ _ => trivial) trivial hloc
  have hSxA : {x | x ∈ sectionsOnChart chart (taylorCoefficientIdeal π I) ∧ True} ⊆ chart := fun x hx => hx.1.1
  obtain ⟨T0, hT0S, hT0f, hT0⟩ := hB.fin_span (hB.chart hA0).1 hSxA
  have hgen : ∀ R ∈ spec chart, taylorCoefficientIdeal π I R = spanIn R T0 := fun R hR => by
    have hAR := (hB.spec_iff.1 hR).2.1
    rw [hsec R hR, ← spanIn_spanIn_of_le hAR, ← hT0, spanIn_spanIn_of_le hAR]
  refine ⟨T0, hT0f, fun x hx => hSxA (hT0S hx), ?_, hgen⟩
  by_contra hne
  push_neg at hne
  have htop : (⊤ : Subalgebra k K) ∈ spec chart := hB.top hA0.2.1
  obtain ⟨SI, -, -, ⟨f, hfS, hf0⟩, hSI⟩ := hIV chart hA0 hA0V
  have hf : f ∈ I ⊤ := by rw [hSI ⊤ htop]; exact Submodule.subset_span hfS
  have hf' := subset_taylorCoefficientIdeal hSA (hasTaylorMap_of_isLogRegular hTP (hpt ⊤ (hA0V htop)) (hgood ⊤ (hA0V htop))) hf
  rw [hgen ⊤ htop] at hf'
  have hbot : Submodule.span (⊤ : Subalgebra k K) T0 = ⊥ := Submodule.span_eq_bot.2 hne
  have : f ∈ (Submodule.span (⊤ : Subalgebra k K) T0 : Set K) := hf'
  rw [hbot] at this
  exact hf0 (by simpa using this)

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end TaylorCoefficientIdealCoherent

section NormalizedBlowupTaylorCoeffIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem normalizedBlowupChart_eq_normalization_adjoin {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {T0 : Set K} (hf : T0.Finite)
    {s : K} (hs : s ∈ T0) (af : K → Fin C.r → ℤ)
    (haf : ∀ t ∈ T0, af t ∈ C.Q ∧ IsUnitIn R (t / laurentMonomial C.e (af t))) :
    ∃ (q : ℕ → Fin C.r → ℤ) (n : ℕ), (∀ i, q i ∈ C.Q) ∧ normalizedBlowupChart R T0 s =
      GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
  classical
  set tl : List K := hf.toFinset.toList with htl
  let l : List K := s :: tl
  let q : ℕ → Fin C.r → ℤ := fun i => af (l.getD i s)
  have hl : ∀ i, l.getD i s ∈ T0 := by
    intro i
    rcases i with _ | i
    · simpa [l] using hs
    · show tl.getD i s ∈ T0
      by_cases hi : i < tl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hm : tl[i] ∈ tl := List.getElem_mem hi
        exact (Set.Finite.mem_toFinset hf).1 (Finset.mem_toList.1 hm)
      · rw [List.getD_eq_default _ _ (by omega)]; exact hs
  have hq0 : q 0 = af s := by simp [q, l]
  have hne : ∀ t ∈ T0, t ≠ 0 := fun t ht h0 => (haf t ht).2.2.1 (by rw [h0, zero_div])
  refine ⟨q, l.length, fun i => (haf _ (hl i)).1, ?_⟩
  unfold normalizedBlowupChart
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have htm : t ∈ tl := by rw [htl]; simpa using ht
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htm
      have hgi : l.getD (i + 1) s = t := by
        show tl.getD i s = t
        rw [List.getD_eq_getElem _ _ hi, hti]
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : t / s = (t / laurentMonomial C.e (af t)) * (s / laurentMonomial C.e (af s))⁻¹ * laurentMonomial C.e (q (i + 1) - q 0) := by
        rw [laurentMonomial_sub, hq0]
        simp only [q, hgi]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl ut.1)) (Algebra.subset_adjoin (Or.inl us.2.2)))
        (Algebra.subset_adjoin (Or.inr ⟨i + 1, ?_, rfl⟩))
      show i + 1 ≤ tl.length + 1
      omega
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have ht := hl i
      set t := l.getD i s with ht'
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : laurentMonomial C.e (q i - q 0) = (t / s) * (s / laurentMonomial C.e (af s)) * (t / laurentMonomial C.e (af t))⁻¹ := by
        rw [laurentMonomial_sub, hq0]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        show laurentMonomial C.e (af t) / laurentMonomial C.e (af s) = _
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
        (Algebra.subset_adjoin (Or.inl us.1))) (Algebra.subset_adjoin (Or.inl ut.2.2))

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_dominates (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R1 R2 S : Subalgebra k K}
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hS : IsLocalSubalgebra S) (d1 : Dominates S R1) (d2 : Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

theorem pullback_eq_spanIn_of_dominates (hB : SubalgebraSpecProperties k) {W V : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W) {R S : Subalgebra k K}
    (hR : R ∈ V) (hS : IsLocalSubalgebra S) (hd : Dominates S R) (J : IdealSheaf k K) : pullback V J S = spanIn S (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, d1, hf⟩
    rwa [eq_of_dominates_of_dominates hB hW (hVW h1) (hVW hR) hS d1 hd] at hf
  · intro hf; exact ⟨R, hR, hd, hf⟩

theorem isNormalSeparatedVariety_spec (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A) : IsNormalSeparatedVariety (spec A) := by
  refine ⟨⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A, by simpa using hA, by simp⟩, ?_⟩
  intro R hR R' hR' O hO d1 d2
  have hOl : IsLocalSubalgebra O := (hB.val hO).1
  have hAO : A ≤ O := (hB.spec_iff.1 hR).2.1.trans d1.1
  obtain ⟨R0, -, huniq⟩ := hB.centre hOl hAO
  exact (huniq R ⟨hR, d1⟩).trans (huniq R' ⟨hR', d2⟩).symm

theorem isLogRegular_and_isTaylorCoeffIdeal_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) {π I : IdealSheaf k K} {W V : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (hVo : ∀ R ∈ V, ∃ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) (hH : ∀ R ∈ V, HasTaylorMap π R)
    (hπsub : ∀ R, π R ⊆ R) (hpull : ∀ R S, R ∈ V → IsLocalSubalgebra S → Dominates S R → π S = spanIn S (π R))
    {m : IdealSheaf k K} (hm : IsCoherentIdeal V m) (hmono : ∀ R ∈ V, IsMonomialIdeal π m R) {S : Subalgebra k K} (hS : S ∈ normalizedBlowup V m) :
    IsLogRegular π S ∧ IsTaylorCoeffIdeal π (pullback V I) (pullback V (taylorCoefficientIdeal π I)) S := by
  obtain ⟨R, hRV, jj, hjj, hjj0, A, hAe, hSA', hdom⟩ := hS
  subst hAe
  obtain ⟨nbhdChart, hA0, hRA0, hA0V⟩ := hVo R hRV
  have hvar := isNormalSeparatedVariety_spec hB hA0
  have hmI : IsCoherentIdeal (spec nbhdChart) m := fun A hA hAs => hm A hA (hAs.trans hA0V)
  have hS' : S ∈ normalizedBlowup (spec nbhdChart) m := ⟨R, hRA0, jj, hjj, hjj0, _, rfl, hSA', hdom⟩
  have hptR : IsPoint R := ⟨nbhdChart, hA0, hRA0⟩
  obtain ⟨T0, hT0sub, hT0f, hT0⟩ := hB.fin_span (hB.pt hptR).2.2.2.1
    (show m R ∩ monomials π R ⊆ R from fun x hx => hx.2.1)
  have hmR : m R = spanIn R T0 := by rw [hT0]; exact hmono R hRV
  obtain ⟨s, hsT, -, hSs⟩ := (hN.at_pt (R' := S) hvar hmI hRA0 hmR).1 ⟨hS', hdom.1⟩
  have hptS : IsPoint S := ModelProperties.isPoint_of_mem (hN.var hvar hmI).1 hS'
  have hSl : IsLocalSubalgebra S := (hB.pt hptS).1
  obtain ⟨c, τ, hT, he⟩ := exists_taylorCoefficientIdeal_eq_coeffSpan (I := I) (hH R hRV)
  have hmf : ∀ t ∈ T0, ∃ a ∈ c.Q, IsUnitIn R (t / laurentMonomial c.e a) := fun t ht => hMonomialDivisorEqUnitMulMonomial K π R hptR c t (hT0sub ht).2
  classical
  let af : K → Fin c.r → ℤ := fun t => if h : ∃ a ∈ c.Q, IsUnitIn R (t / laurentMonomial c.e a) then h.choose else 0
  have haf : ∀ t ∈ T0, af t ∈ c.Q ∧ IsUnitIn R (t / laurentMonomial c.e (af t)) := fun t ht => by
    simp only [af, dif_pos (hmf t ht)]; exact (hmf t ht).choose_spec
  obtain ⟨q, n, hq, hblc⟩ := normalizedBlowupChart_eq_normalization_adjoin c hT0f hsT af haf
  rw [hblc] at hSs
  have hπS := hpull R S hRV hSl hdom
  obtain ⟨C', hrel⟩ := hLogBlowupPointHasLogCoord K π R S hptR hptS (hπsub R)
    (fun f hf => by rw [hπS]; exact Submodule.subset_span hf) (by rw [hπS]) c q n hq hSs
  refine ⟨⟨C'⟩, ?_⟩
  obtain ⟨τ', hT'⟩ := exists_isIntegralTaylorMap hTP hptS C'
  obtain ⟨cc, hcc, hf⟩ := hrel τ τ' ⟨hT.1, hT.2.1⟩ ⟨hT'.1, hT'.2.1⟩
  refine ⟨C', τ', hT'.1, hT'.2.1, ?_⟩
  rw [pullback_eq_spanIn_of_dominates hB hW hVW hRV hSl hdom, pullback_eq_spanIn_of_dominates hB hW hVW hRV hSl hdom, he]
  show spanIn S (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ (I R)) = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S τ' (spanIn S (I R))
  rw [(hSA.coeffSpan_spanIn τ' (R := S) hT'.2.2 le_rfl).1, ← coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws hcc hf]
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan
  exact spanIn_spanIn_of_le hdom.1 _

end TaylorCoefficientIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end NormalizedBlowupTaylorCoeffIdeal

section TaylorCoeffIdealMonomiality

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem boundaryIdeal_subset_of_mem_space {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  refine spanIn_subset fun x hx => ?_
  exact Algebra.subset_adjoin (Or.inl (hSA hx))

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : TorusVarietyWithBoundary k K j) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset_of_mem_space F hR₀ hf)

end TaylorCoefficientIdeals

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end TaylorCoeffIdealMonomiality
