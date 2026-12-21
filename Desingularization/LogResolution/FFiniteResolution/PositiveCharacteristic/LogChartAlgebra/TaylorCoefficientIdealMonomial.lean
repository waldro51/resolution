module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries

@[expose] public section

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
