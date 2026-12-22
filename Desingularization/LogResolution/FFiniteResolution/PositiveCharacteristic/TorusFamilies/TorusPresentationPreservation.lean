module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CharacterExpansion
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section TorusActionHomogeneousSubalgebra

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

lemma mul_mem_iSup_component (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    x * y ∈ ⨆ l, G.pc l := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx (fun l f hf => ?_)
    (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction _ (motive := fun y => f * y ∈ ⨆ l, G.pc l) hy (fun m g hg => ?_)
    (by simp) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem (l + m) (G.mul l m f g hf hg)

def homogeneousSubalgebra (G : TorusGrading k K j) : Subalgebra k K :=
  Submodule.toSubalgebra (⨆ l, G.pc l) (Submodule.mem_iSup_of_mem 0 G.one) (fun _ _ => mul_mem_iSup_component G)

lemma characterExpansion_mul (G : TorusGrading k K j) {x y : K} (hx : x ∈ ⨆ l, G.pc l) (hy : y ∈ ⨆ l, G.pc l) :
    characterExpansion G (x * y) = characterExpansion G x * characterExpansion G y := by
  refine Submodule.iSup_induction _ (motive := fun x => characterExpansion G (x * y) = characterExpansion G x * characterExpansion G y) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [add_mul, map_add, ha, hb, map_add, add_mul])
  refine Submodule.iSup_induction _ (motive := fun y => characterExpansion G (f * y) = characterExpansion G f * characterExpansion G y) hy
    (fun m g hg => ?_) (by simp) (fun a b ha hb => by rw [mul_add, map_add, ha, hb, map_add, mul_add])
  rw [characterExpansion_of_mem_component G _ _ (G.mul l m f g hf hg), characterExpansion_of_mem_component G _ _ hf, characterExpansion_of_mem_component G _ _ hg, character_add, map_mul]
  ring

lemma constantCoeff_characterExpansion (G : TorusGrading k K j) {x : K} (hx : x ∈ ⨆ l, G.pc l) : constantCoeff (characterExpansion G x) = x := by
  refine Submodule.iSup_induction _ (motive := fun x => constantCoeff (characterExpansion G x) = x) hx
    (fun l f hf => ?_) (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  rw [characterExpansion_of_mem_component G _ _ hf, map_mul, constantCoeff_character]; simp

lemma characterExpansion_one (G : TorusGrading k K j) : characterExpansion G 1 = 1 := by
  rw [characterExpansion_of_mem_component G 0 1 G.one, character_zero]; simp

noncomputable def homogeneousSubalgebraToPowerSeries (G : TorusGrading k K j) : homogeneousSubalgebra G →ₐ[k] MvPowerSeries (Fin j) K :=
  AlgHom.ofLinearMap (characterExpansion G ∘ₗ (homogeneousSubalgebra G).val.toLinearMap) (by simp [characterExpansion_one])
    (fun x y => by simpa using characterExpansion_mul G x.2 y.2)

lemma homogeneousSubalgebraToPowerSeries_apply (G : TorusGrading k K j) (x : homogeneousSubalgebra G) : homogeneousSubalgebraToPowerSeries G x = characterExpansion G x := rfl

instance instIsFractionRingHomogeneousSubalgebra (G : TorusGrading k K j) : IsFractionRing (homogeneousSubalgebra G) K :=
  IsFractionRing.of_field (homogeneousSubalgebra G) K (fun z => by
    obtain ⟨a, ha, b, hb, _, rfl⟩ := G.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)

lemma isUnit_homogeneousSubalgebraToPowerSeries (G : TorusGrading k K j) (y : nonZeroDivisors (homogeneousSubalgebra G)) : IsUnit (homogeneousSubalgebraToPowerSeries G y) := by
  refine isUnit_iff_constantCoeff.mpr ?_
  rw [homogeneousSubalgebraToPowerSeries_apply, constantCoeff_characterExpansion G (y : homogeneousSubalgebra G).2]
  refine isUnit_iff_ne_zero.mpr ?_
  have := nonZeroDivisors.ne_zero y.2
  exact fun e => this (Subtype.ext e)

noncomputable def torusAction (G : TorusGrading k K j) : K →ₐ[k] MvPowerSeries (Fin j) K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (homogeneousSubalgebra G)) (isUnit_homogeneousSubalgebraToPowerSeries G)

noncomputable def torusActionPrimeField (G : TorusGrading k K j) : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin j) K :=
  (torusAction G).restrictScalars (⊥ : Subfield k)

lemma torusActionPrimeField_coe_eq_characterExpansion (G : TorusGrading k K j) (x : homogeneousSubalgebra G) : torusActionPrimeField G x = characterExpansion G x := by
  rw [torusActionPrimeField, AlgHom.restrictScalars_apply, torusAction, IsLocalization.liftAlgHom_apply]
  exact IsLocalization.lift_eq _ x

lemma torusActionPrimeField_of_mem_component (G : TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    torusActionPrimeField G f = C f * character K l := by
  have hS : f ∈ homogeneousSubalgebra G := Submodule.mem_iSup_of_mem l hf
  have := torusActionPrimeField_coe_eq_characterExpansion G ⟨f, hS⟩
  simp only at this
  rw [this, characterExpansion_of_mem_component G l f hf]

lemma constantCoeff_torusActionPrimeField (G : TorusGrading k K j) (x : K) : constantCoeff (torusActionPrimeField G x) = x := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have e : torusActionPrimeField G (a / b) * torusActionPrimeField G b = torusActionPrimeField G a := by rw [← map_mul, div_mul_cancel₀ _ hb0]
  have e2 := congrArg constantCoeff e
  rw [map_mul, torusActionPrimeField_coe_eq_characterExpansion G ⟨b, hb⟩, torusActionPrimeField_coe_eq_characterExpansion G ⟨a, ha⟩, constantCoeff_characterExpansion G hb, constantCoeff_characterExpansion G ha] at e2
  exact eq_div_of_mul_eq hb0 e2

noncomputable def torusPresentation (G : TorusGrading k K j) : LocalPresentation k K where
  N := j
  τ := torusActionPrimeField G
  id0 := constantCoeff_torusActionPrimeField G
  T := 1
  ε := fun _ => true
  apply_radius := by simp

theorem isTorusPresentation_torusPresentation (G : TorusGrading k K j) : IsTorusPresentation G (torusPresentation G) := by
  refine ⟨rfl, fun _ => rfl, rfl, fun l f hf => ?_⟩
  have e : torusActionPrimeField G f * prodOneAddXPow K (fun i => (-l i).toNat) = C f * prodOneAddXPow K (fun i => (l i).toNat) := by
    rw [torusActionPrimeField_of_mem_component G l f hf, mul_assoc, character_mul_prodOneAddXPow]
  exact e

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

end TorusActionHomogeneousSubalgebra

section TorusPresentationUniqueness

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

lemma coeff_rename_inl_mul_rename_inr {R : Type*} [CommSemiring R] {σ τ : Type*} (A : MvPowerSeries σ R)
    (B : MvPowerSeries τ R) (d : σ ⊕ τ →₀ ℕ) :
    coeff d (rename (Function.Embedding.inl : σ ↪ σ ⊕ τ) A *
        rename (Function.Embedding.inr : τ ↪ σ ⊕ τ) B) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 A *
        coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 B := by
  classical
  set d1 := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set d2 := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hd : Finsupp.embDomain Function.Embedding.inl d1 +
      Finsupp.embDomain Function.Embedding.inr d2 = d := by
    ext (a | a)
    · simp [d1]
    · simp [d2]
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.embDomain Function.Embedding.inl d1,
    Finsupp.embDomain Function.Embedding.inr d2)]
  · rw [coeff_embDomain_rename, coeff_embDomain_rename]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    by_cases hp : p ∈ Set.range (Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ τ))
    · by_cases hq : q ∈ Set.range (Finsupp.mapDomain (Function.Embedding.inr : τ ↪ σ ⊕ τ))
      · exfalso
        apply hne
        obtain ⟨p', rfl⟩ := hp
        obtain ⟨q', rfl⟩ := hq
        rw [← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_eq_mapDomain] at hpq ⊢
        have h1 : p' = d1 := by
          ext a
          have := congrArg (fun x => x (Sum.inl a)) hpq
          simpa [d1, Finsupp.embDomain_of_notMem_range] using this
        have h2 : q' = d2 := by
          ext a
          have := congrArg (fun x => x (Sum.inr a)) hpq
          simpa [d2, Finsupp.embDomain_of_notMem_range] using this
        rw [h1, h2]
      · rw [coeff_rename_eq_zero _ _ hq, mul_zero]
    · rw [coeff_rename_eq_zero _ _ hp, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hd) h

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem eq_of_isTorusPresentation {G : TorusGrading k K j} {p p' : LocalPresentation k K} (hp : IsTorusPresentation G p)
    (hp' : IsTorusPresentation G p') :
    p = p' := by
  obtain ⟨h, hτ⟩ := expansion_eq_of_isTorusPresentation hp
  obtain ⟨h', hτ'⟩ := expansion_eq_of_isTorusPresentation hp'
  obtain ⟨hT, hε, -, -⟩ := hp
  obtain ⟨hT', hε', -, -⟩ := hp'
  cases p with
  | mk N τ id0 T ε fixT =>
  cases p' with
  | mk N' τ' id0' T' ε' fixT' =>
  simp only at h h' hτ hτ' hT hT' hε hε'
  subst h
  subst h'
  subst hT
  subst hT'
  obtain rfl : ε = ε' := funext fun i => (hε i).trans (hε' i).symm
  obtain rfl : τ = τ' :=
    algHom_ext_primeField_of_eqOn_component G τ τ' (fun l f hf => by rw [hτ l f hf, hτ' l f hf])
  rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

end TorusPresentationUniqueness

section MultiplicativeFormalGroupLaw

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {K : Type u} [Field K]

noncomputable def multiplicativeFormalGroupLaw (N : ℕ) : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K :=
  fun i => X (Sum.inl i) + X (Sum.inr i) + C 1 * X (Sum.inl i) * X (Sum.inr i)

lemma hasSubst_multiplicativeFormalGroupLaw (N : ℕ) : HasSubst (multiplicativeFormalGroupLaw (K := K) N) :=
  ⟨fun i => by simp [multiplicativeFormalGroupLaw], fun _ => Set.toFinite _⟩

lemma subst_multiplicativeFormalGroupLaw_prodOneAddXPow {N : ℕ} (m : Fin N → ℕ) :
    substAlgHom (hasSubst_multiplicativeFormalGroupLaw (K := K) N) (prodOneAddXPow K m) =
      rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N) (prodOneAddXPow K m) *
        rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (prodOneAddXPow K m) := by
  simp only [prodOneAddXPow, map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [map_add, map_add, map_add, map_one, map_one, map_one, substAlgHom_X,
    rename_X, rename_X]
  simp only [multiplicativeFormalGroupLaw, map_one, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
  ring

lemma subst_multiplicativeFormalGroupLaw_character {N : ℕ} (L : Fin N → ℤ) :
    substAlgHom (hasSubst_multiplicativeFormalGroupLaw (K := K) N) (character K L) =
      rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N) (character K L) *
        rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (character K L) := by
  set S := substAlgHom (R := K) (hasSubst_multiplicativeFormalGroupLaw (K := K) N)
  have e := character_mul_prodOneAddXPow K L
  have e1 := congrArg S e
  rw [map_mul, subst_multiplicativeFormalGroupLaw_prodOneAddXPow, subst_multiplicativeFormalGroupLaw_prodOneAddXPow, ← e, map_mul, map_mul] at e1
  have hu : IsUnit (rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N)
      (prodOneAddXPow K fun i => (-L i).toNat) *
      rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (prodOneAddXPow K fun i => (-L i).toNat)) :=
    ((isUnit_prodOneAddXPow K _).map _).mul ((isUnit_prodOneAddXPow K _).map _)
  refine hu.mul_right_cancel ?_
  rw [e1]; ring

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma compExpansion_of_expansion_eq_character {N : ℕ} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K) (L : Fin N → ℤ) (f : K)
    (hf : τ f = C f * character K L) :
    compExpansion τ τ f = C f * (rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N) (character K L) *
      rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (character K L)) := by
  ext d
  rw [coeff_C_mul, coeff_rename_inl_mul_rename_inr]
  change coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ f))) = _
  rw [hf, coeff_C_mul, coeff_character, map_mul, map_intCast, hf, ← map_intCast (C (σ := Fin N) (R := K)),
    coeff_mul_C, coeff_C_mul, coeff_character]
  ring

theorem isGroupLaw_of_isTorusPresentation (hA : PowerSeriesMapProperties k) {j : ℕ} {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) :
    p.IsGroupLaw := by
  obtain ⟨hN, hτ⟩ := expansion_eq_of_isTorusPresentation hp
  obtain ⟨hT, hε, -, -⟩ := hp
  obtain ⟨D, hD⟩ := hA.exists_powerSeriesHom_compose p.τ p.τ
  have ha := hasSubst_multiplicativeFormalGroupLaw (K := K) p.N
  have hlaw : (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) =
      multiplicativeFormalGroupLaw p.N := by
    funext i; simp [hε i, hT, multiplicativeFormalGroupLaw]
  have hC : ∀ c : K, substAlgHom ha (C c) = C c := fun c => (substAlgHom ha).commutes c
  have hE : D = ((substAlgHom (R := K) ha).restrictScalars (⊥ : Subfield k)).comp p.τ :=
    algHom_ext_primeField_of_eqOn_component G _ _ (fun l f hf => by
      rw [hD, compExpansion_of_expansion_eq_character p.τ _ f (hτ l f hf), AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        hτ l f hf, map_mul, hC, subst_multiplicativeFormalGroupLaw_character])
  intro f
  rw [hlaw, ← hD, hE, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

end MultiplicativeFormalGroupLaw

section TorusPresentationPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

lemma coeff_character_mem (A : Subalgebra k K) {n : ℕ} (L : Fin n → ℤ) (d : Fin n →₀ ℕ) : coeff d (character K L) ∈ A := by
  rw [coeff_character]; exact intCast_mem A _

lemma hasCoeffsIn_mul {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem isUnitMultiple_expansion_of_isHomogeneous {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) (f : K) (hf : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) :
    BallFamilies.IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) p.τ f := by
  obtain ⟨h, hτ⟩ := expansion_eq_of_isTorusPresentation hp
  obtain ⟨l, hl⟩ := hf
  exact ⟨character K _, fun d => coeff_character_mem ⊥ _ d, constantCoeff_character K _, hτ l f hl⟩

theorem hasCoeffsIn_expansion_of_isTorusPresentation (hG : BirationalSubalgebras.GradedSubalgebraProperties k) {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p)
    {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) : ∀ a ∈ A, HasCoeffsIn (A : Set K) (p.τ a) := by
  obtain ⟨h, hτ⟩ := expansion_eq_of_isTorusPresentation hp
  intro a ha d
  obtain ⟨s, c, hc, rfl⟩ := hG.decomp hA ha
  rw [map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  rw [hτ l _ (hc l).1, coeff_C_mul]
  exact Subalgebra.mul_mem _ (hc l).2 (coeff_character_mem A _ d)

theorem preserves_localization_of_isTorusPresentation (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hS : PowerSeriesMapProperties k) {G : TorusGrading k K j} {p : LocalPresentation k K}
    (hp : IsTorusPresentation G p) {A R : Subalgebra k K} (hA : G.IsGradedSubalgebra A) (hAR : IsLocalizationOf A R) :
    Preserves p.τ (R : Set K) := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hAR.2 x hx
  have hτa : HasCoeffsIn (R : Set K) (p.τ a) := fun d => hAR.1 (hasCoeffsIn_expansion_of_isTorusPresentation hG hp hA a ha d)
  have hτb : HasCoeffsIn (R : Set K) (p.τ b) := fun d => hAR.1 (hasCoeffsIn_expansion_of_isTorusPresentation hG hp hA b hb d)
  have hcc : IsUnitIn R (constantCoeff (p.τ b)) := by rw [p.id0]; exact hbU
  obtain ⟨hinv, hmul⟩ := hS.coefIn_inv hτb hcc
  have hb0 : b ≠ 0 := hbU.2.1
  have e : p.τ b⁻¹ = (p.τ b)⁻¹ := by
    have h1 : p.τ b⁻¹ * p.τ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
    calc p.τ b⁻¹ = p.τ b⁻¹ * (p.τ b * (p.τ b)⁻¹) := by rw [hmul, mul_one]
      _ = (p.τ b)⁻¹ := by rw [← mul_assoc, h1, one_mul]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_mul R hτa hinv

theorem preserves_space_of_isTorusPresentation (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hG : BirationalSubalgebras.GradedSubalgebraProperties k) (hS : PowerSeriesMapProperties k) {G : TorusGrading k K j}
    {p : LocalPresentation k K} {V : BirationalSpace k K} (hp : IsTorusPresentation G p) (hV : G.IsCoveredByGradedCharts V) :
    ∀ R ∈ V, Preserves p.τ (R : Set K) := by
  intro R hR
  obtain ⟨A, -, hA, hRA, -⟩ := hV R hR
  exact preserves_localization_of_isTorusPresentation hG hS hp hA (hB.spec_iff.mp hRA).2

lemma spanIn_spanIn {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) : spanIn R (spanIn A S) = spanIn R S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ∈ (Submodule.span R S : Set K))
      (fun y hy => Submodule.subset_span hy) (by simp) (fun _ _ _ _ h1 h2 => add_mem h1 h2) ?_ hx
    intro a y _ hy
    have : a • y = (⟨a, h a.2⟩ : R) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties

end TorusPresentationPreservation
