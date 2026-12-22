module

public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GradedPointClass
public import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
public import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies
public import Desingularization.LogResolution.ThickLocalUniformization.FlatSupportBound
public import Desingularization.LogResolution.ThickLocalUniformization.FiniteSupportNilpotent

@[expose] public section

section AttachedSystemExistence

open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.AbsorbingWords Desingularization.AbsorbingWords.GaussPointIsometries
universe u u' v w x y

def ExistsAttachedSystem : Prop :=
  ∀ (k : Type u) (g : Type u') (K : Type w) (κ : Type v) [Field k] [Field g] [Field K] [Field κ]
    [Algebra k g] [Algebra g K] [Algebra k K] [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.EssFiniteType g K] (p : ℕ) [Fact p.Prime] [CharP k p] (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{v} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{w} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ), (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (n : ℕ) (t : Fin n → K), (∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) →
    ∀ (I : Type x) (N : ℕ) (E : I → Type y) [∀ i, NormedField (E i)]
      [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N),
    (∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1) →
    ∃ S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n,
      (∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q), (S.xi (pointClass v Q hQ h)).1 = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ v) ⟨Q, hQ⟩) ∧
      (∀ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q), (S.L (S.xi (pointClass v Q hQ h)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q) ∧
      (∀ σ, σ ∈ S.Gp ↔ ((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧
      (∀ (σ : isometriesFixingResidue k κ ι₀.fieldRange) (z : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖z‖ ≤ 1 →
        S.res σ (z.coeff 0) = (((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) z).coeff 0) ∧
      (∀ (i : I) (b : Bool) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : HasResidueMap ι₀ Q) (a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ j, ‖a' j‖ ≤ 1) →
        S.IsLegal (pointClass v Q hQ h) (fun j => (a' j).coeff 0) →
        ∃ (Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h' : HasResidueMap ι₀ Q'), (T i).IsTransformedEmbedding b a' Q Q' ∧
          S.mv (i, b) (fun j => (a' j).coeff 0) (pointClass v Q hQ h) = pointClass v Q' hQ' h') ∧
      S.ConnectedNilpotent

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

end AttachedSystemExistence

section ResidueAction

open Set Cardinal
universe v

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid

theorem algebraicIndependent_of_ringHom_compat {κ R S : Type*} [Field κ] [Field R] [Field S] [Algebra R κ] [Algebra S κ] (e : R →+* S)
    (he : ∀ r, algebraMap S κ (e r) = algebraMap R κ r) {ι : Type*} {a : ι → κ}
    (H : AlgebraicIndependent S a) : AlgebraicIndependent R a :=
  AlgebraicIndependent.of_ringHom_of_comp_eq e (RingHom.id κ) (x := a) H e.injective
    (RingHom.ext fun r => he r)

theorem not_isRkFinite_univ_of_card_lt {F κ : Type v} [Field F] [Field κ] [Algebra F κ] (hκ : ℵ₀ < Cardinal.mk κ)
    (hF : Cardinal.mk F < Cardinal.mk κ) : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid F κ).IsRkFinite univ := by
  intro h
  obtain ⟨s, hs⟩ := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid F κ).exists_isBase
  have hsf : s.Finite := h.finite_of_indep_subset hs.indep (subset_univ _)
  have hb : IsTranscendenceBasis F ((↑) : s → κ) := hs
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range ((↑) : s → κ))) κ := hb.isAlgebraic
  have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin F (range ((↑) : s → κ))) κ
  have h2 : Cardinal.mk (Algebra.adjoin F (range ((↑) : s → κ))) ≤
      Cardinal.mk (MvPolynomial s F) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact Cardinal.mk_le_of_surjective (MvPolynomial.aeval ((↑) : s → κ)).rangeRestrict_surjective
  have h3 := MvPolynomial.cardinalMk_le_max (σ := s) (R := F)
  have h4 : Cardinal.mk s < ℵ₀ := hsf.lt_aleph0
  have h5 : max (max (Cardinal.mk F) (Cardinal.mk s)) ℵ₀ < Cardinal.mk κ :=
    max_lt (max_lt hF (h4.trans hκ)) hκ
  exact lt_irrefl _ ((h1.trans (max_le (h2.trans h3) (le_max_right _ _))).trans_lt h5)

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}

variable (ι₀) in
noncomputable def residueAction : isometriesFixingResidue k κ ι₀.fieldRange →* (κ ≃ₐ[ι₀.fieldRange] κ) where
  toFun σ := AlgEquiv.ofCommutes (e := (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))).toRingEquiv) fun c => σ.2 c c.2
  map_one' := AlgEquiv.ext fun c => by
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut ((1 : isometriesFixingResidue k κ ι₀.fieldRange) : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c = c
    rw [Subgroup.coe_one, map_one]
    rfl
  map_mul' a b := AlgEquiv.ext fun c => by
    change Desingularization.AbsorbingWords.GaussPointIsometries.residueAut ((a * b : isometriesFixingResidue k κ ι₀.fieldRange) : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (a : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (b : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c)
    rw [Subgroup.coe_mul, map_mul]
    rfl

theorem residueAction_apply (σ : isometriesFixingResidue k κ ι₀.fieldRange) (c : κ) : residueAction ι₀ σ c = Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) c := rfl

theorem exists_eq_pointClass (y : PointClassOver K v ι₀) : ∃ Q hQ h, y = pointClass v Q hQ h := by
  obtain ⟨_, Q, hQ, rfl, h⟩ := y
  exact ⟨Q, hQ, h, rfl⟩

noncomputable def gradedClass (y : PointClassOver K v ι₀) : GradedClassOver K v ι₀ := ⟨residueClass y.1, by
  obtain ⟨Q, hQ, e, h⟩ := y.2
  exact ⟨Q, hQ, by rw [e, residueClass_mkPointClassOver], h⟩⟩

theorem coe_gradedClass (y : PointClassOver K v ι₀) : (gradedClass y).1 = residueClass y.1 := rfl

theorem mem_residueFieldOfClass_of_mem_fieldRange (x : GradedClassOver K v ι₀) (c : κ) (hc : c ∈ ι₀.fieldRange) : c ∈ residueFieldOfClass x.1 := by
  obtain ⟨Q, hQ, e, h⟩ := x.2
  obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  rw [e]
  exact ⟨algebraMap g K c, (h c).1, (h c).2.symm⟩

noncomputable def residueIntermediateField (x : GradedClassOver K v ι₀) : IntermediateField ι₀.fieldRange κ :=
  (residueFieldOfClass x.1).toSubfield.toIntermediateField fun c => mem_residueFieldOfClass_of_mem_fieldRange x c c.2

theorem coe_residueIntermediateField (x : GradedClassOver K v ι₀) : (residueIntermediateField x : Set κ) = residueFieldOfClass x.1 := rfl

def residueFieldToIntermediate (x : GradedClassOver K v ι₀) : residueFieldOfClass x.1 →+* residueIntermediateField x where
  toFun c := ⟨c.1, c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def intermediateToResidueField (x : GradedClassOver K v ι₀) : residueIntermediateField x →+* residueFieldOfClass x.1 where
  toFun c := ⟨c.1, c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem algebraicIndependent_residueIntermediateField_iff {x : GradedClassOver K v ι₀} {ι : Type*} {a : ι → κ} :
    AlgebraicIndependent (residueIntermediateField x) a ↔ AlgebraicIndependent (residueFieldOfClass x.1) a :=
  ⟨algebraicIndependent_of_ringHom_compat (residueFieldToIntermediate x) fun _ => rfl, algebraicIndependent_of_ringHom_compat (intermediateToResidueField x) fun _ => rfl⟩

theorem mem_isometriesFixingResidue_of_mem_grTrivialAut {σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hσ : (σ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    σ ∈ isometriesFixingResidue k κ ι₀.fieldRange := fun c _ => by rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hσ]; rfl

variable (ι₀) in
def gpSubgroup : Subgroup (isometriesFixingResidue k κ ι₀.fieldRange) where
  carrier := {σ | ((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  one_mem' := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).one_mem
  mul_mem' ha hb := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).mul_mem ha hb
  inv_mem' ha := (Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).inv_mem ha

theorem gpSubgroup_normal : (gpSubgroup ι₀).Normal :=
  ⟨fun n hn σ => (inferInstance : ((Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)).subgroupOf (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))).Normal).conj_mem
    (n : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hn (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))⟩

theorem exists_smul_eq_self_residueAction_eq [IsAlgClosed κ] (y : PointClassOver K v ι₀) (τ : κ ≃ₐ[ι₀.fieldRange] κ)
    (h : ∀ c ∈ residueIntermediateField (gradedClass y), τ c = c) : ∃ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y = y ∧ residueAction ι₀ σ = τ := by
  obtain ⟨σ, h1, h2⟩ := exists_isometricAut_residueAut_eq y.1 (τ.restrictScalars k) h
  exact ⟨⟨σ, fun c hc => by rw [h2]; exact τ.commutes ⟨c, hc⟩⟩, Subtype.ext h1,
    AlgEquiv.ext fun c => by rw [residueAction_apply, h2]; rfl⟩

theorem mem_residueIntermediateField_of_mem_fieldRange {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) (c : κ) (hc : c ∈ ι₀.fieldRange) :
    c ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q := by
  obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 hc
  exact ⟨algebraMap g K c, (h c).1, (h c).2.symm⟩

noncomputable def residueFieldOfPoint {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ Q) : IntermediateField ι₀.fieldRange κ :=
  (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q).toSubfield.toIntermediateField fun c => mem_residueIntermediateField_of_mem_fieldRange h c c.2

theorem exists_algEquiv_coeff_zero_eq_of_norm_eq [IsAlgClosed κ] {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖) (hP : HasResidueMap ι₀ P)
    (hQ : HasResidueMap ι₀ Q) (hfin : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)) :
    ∃ τ : κ ≃ₐ[ι₀.fieldRange] κ, ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0) := by
  have hw : ∀ x : residueFieldOfPoint hP, ∃ c : κ, ∀ f, ‖P f‖ ≤ 1 → (x : κ) = (P f).coeff 0 → c = (Q f).coeff 0 := by
    rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := (hx : x ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
    refine ⟨_, fun g hg e => Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one (x := Q f) ?_⟩
    rw [← map_sub, hn, map_sub]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq hf hg e
  choose s hs using hw
  have ha : ∀ a, s (algebraMap ι₀.fieldRange _ a) = algebraMap ι₀.fieldRange κ a := fun a => by
    obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 a.2
    rw [hs _ (algebraMap g K c) (hP c).1 (by rw [(hP c).2]; exact hc.symm), (hQ c).2]
    exact hc
  let σ : residueFieldOfPoint hP →ₐ[ι₀.fieldRange] κ :=
    { toFun := s
      map_one' := by simpa using ha 1
      map_zero' := by simpa using ha 0
      commutes' := ha
      map_mul' := fun x y => by
        obtain ⟨f, hf, e⟩ := (x.2 : (x : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        obtain ⟨g, hg, e'⟩ := (y.2 : (y : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        rw [hs x f hf e, hs y g hg e', hs (x * y) (f * g), map_mul, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul] <;>
          simp only [hn, hf, hg, map_mul]
        · exact (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).mul_mem hf hg
        · rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hf hg, ← e, ← e']
          rfl
      map_add' := fun x y => by
        obtain ⟨f, hf, e⟩ := (x.2 : (x : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        obtain ⟨g, hg, e'⟩ := (y.2 : (y : κ) ∈ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P)
        rw [hs x f hf e, hs y g hg e', hs (x + y) (f + g), map_add, Desingularization.AbsorbingWords.RealHahnSeries.coeff_add] <;>
          simp only [map_add]
        · exact (Desingularization.AbsorbingWords.GaussPointIsometries.valuationRing κ).add_mem hf hg
        · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add, ← e, ← e']
          rfl }
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.exists_algEquiv_comp_eq (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.trdeg_finite_of_isRkFinite (residueFieldOfPoint hP).val Subtype.val_injective
    (by rwa [show range (residueFieldOfPoint hP).val = (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P : Set κ) from Subtype.range_coe])) (residueFieldOfPoint hP).val σ
    Subtype.val_injective (σ : residueFieldOfPoint hP →+* κ).injective
  exact ⟨τ, fun f hf => ((hτ ⟨_, f, hf, rfl⟩).trans (hs _ f hf rfl)).symm⟩

theorem exists_smul_eq [IsAlgClosed κ]
    (hfin : ∀ Q, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → HasResidueMap ι₀ Q → (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q))
    (y y' : PointClassOver K v ι₀) : ∃ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y = y' := by
  obtain ⟨P, hP, hPg, rfl⟩ := exists_eq_pointClass y
  obtain ⟨Q, hQ, hQg, rfl⟩ := exists_eq_pointClass y'
  have h : ∀ f, ‖Q f‖ = ‖P f‖ := fun f => (hQ f).trans (hP f).symm
  obtain ⟨τ, hτ⟩ := exists_algEquiv_coeff_zero_eq_of_norm_eq h hPg hQg (hfin P hP hPg)
  obtain ⟨σ, h1, h2⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isometricAut_smul_embeddingClass_eq h (τ.restrictScalars k) hτ
  exact ⟨⟨σ, fun c hc => by rw [h2]; exact τ.commutes ⟨c, hc⟩⟩, Subtype.ext (Subtype.ext h1)⟩

theorem hasResidueMap_of_isTransformedEmbedding {N : ℕ} {E : Type*} [NormedField E] [Algebra k E] {T : Desingularization.AbsorbingWords.GaussFamily k E v N} {b : Bool}
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hlink : ∀ c : g, ‖T.Φ (T.ι (algebraMap g K c)) - T.ι (algebraMap g K c)‖ < 1)
    (hm : T.IsTransformedEmbedding b a' Q Q') (hQ : HasResidueMap ι₀ Q) : HasResidueMap ι₀ Q' := by
  obtain ⟨j, hj, h1, -, h2⟩ := hm
  have key : ∀ c : g, ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ < 1 := fun c => by
    rw [h2, ← h1, ← map_sub, hj]
    cases b
    · have e := T.norm_Φ (T.Φ.symm (T.ι (algebraMap g K c)) - T.ι (algebraMap g K c))
      rw [map_sub, AlgEquiv.apply_symm_apply] at e
      simp only [Bool.false_eq_true, if_false]
      rw [← e, norm_sub_rev]
      exact hlink c
    · simpa using hlink c
  intro c
  have hc := key c
  refine ⟨?_, ?_⟩
  · calc ‖Q' (algebraMap g K c)‖
        = ‖Q (algebraMap g K c) + (Q' (algebraMap g K c) - Q (algebraMap g K c))‖ := by
          rw [add_sub_cancel]
      _ ≤ max ‖Q (algebraMap g K c)‖ ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (hQ c).1 hc.le
  · rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one hc, (hQ c).2]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField

end ResidueAction

section ResidueFieldRankBound

open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}

instance instIsScalarTowerIntermediateField (k₁ : IntermediateField k κ) (L : IntermediateField k₁ κ) (M : IntermediateField L κ) :
    IsScalarTower k M κ :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (ι₀ v) in
def NiceBasePoints : Prop :=
  ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, HasResidueMap ι₀ Q → ∃ ρ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∃ D : Set κ, D.Finite ∧
    ∀ f γ, (ρ (Q f)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure D

theorem isRkFinite_residueIntermediateField_of_pointsOver (hN : NiceBasePoints ι₀ v) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hg : HasResidueMap ι₀ P) :
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P) := by
  obtain ⟨ρ, hρ, S, hS, h⟩ := hN P hP hg
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField_eq_of_sameGraded (Desingularization.AbsorbingWords.sameGraded_comp_of_mem_grTrivialAut P hρ)]
  refine ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).isRkFinite_of_finite hS).closure.subset ?_
  rintro _ ⟨f, -, rfl⟩
  exact h f 0

theorem isRkFinite_residueIntermediateField (hN : NiceBasePoints ι₀ v) (x : GradedClassOver K v ι₀) : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (residueIntermediateField x) := by
  obtain ⟨Q, hQ, e, hg⟩ := x.2
  rw [coe_residueIntermediateField, e]
  exact isRkFinite_residueIntermediateField_of_pointsOver hN hQ hg

theorem exists_conj_pointClass_coeff_mem_closureField (hN : NiceBasePoints ι₀ v) (y₀ : PointClassOver K v ι₀) (L : IntermediateField ι₀.fieldRange κ) :
    ∃ (ρ : isometriesFixingResidue k κ ι₀.fieldRange) (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hPg : HasResidueMap ι₀ P) (D : Set κ),
      ((ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ D.Finite ∧ ρ • y₀ = pointClass v P hP hPg ∧
      ∀ f γ, (P f).coeff γ ∈ range (algebraMap (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D) κ) := by
  obtain ⟨Q, hQ, hg, rfl⟩ := exists_eq_pointClass y₀
  obtain ⟨ρ, hρ, D, hD, h⟩ := hN Q hQ hg
  let ρ' : isometriesFixingResidue k κ ι₀.fieldRange := ⟨⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩, mem_isometriesFixingResidue_of_mem_grTrivialAut (σ := ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩) hρ⟩
  refine ⟨ρ', (ρ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply ⟨ρ, Desingularization.AbsorbingWords.grTrivialAut_le_isometricAut hρ⟩ (Q f)).trans (hQ f),
    hg.comp ρ', D, hρ, hD, rfl, fun f γ => ?_⟩
  rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.range_algebraMap_closureField, Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_eq_closure_union_range_algebraMap (K := ι₀.fieldRange)]
  exact (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure_subset_closure subset_union_right (h f γ)

theorem exists_isFlat_eRk_le_of_countableNearbyFiber [IsAlgClosed κ] (hN : NiceBasePoints ι₀ v) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ)
    {n : ℕ} {t : Fin n → K} (hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q)
    (y₀ y : PointClassOver K v ι₀) (S : Set κ) (fS : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite S)
    (hS : ∀ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y₀ = y₀ → (∀ c ∈ S, residueAction ι₀ σ c = c) → σ • y = y) :
    ∃ S' : Set κ, (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).IsFlat S' ∧ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).eRk S' ≤ n ∧
      ∀ σ : isometriesFixingResidue k κ ι₀.fieldRange, σ • y₀ = y₀ → (∀ c ∈ S', residueAction ι₀ σ c = c) → σ • y = y := by
  obtain ⟨ρ, P, hP, hPg, D, hρ, hD, e, hc⟩ := exists_conj_pointClass_coeff_mem_closureField hN y₀ (residueIntermediateField (gradedClass y₀))
  have hLf := isRkFinite_residueIntermediateField hN (gradedClass y₀)
  refine exists_isFlat_eRk_le_of_fixing_of_lift (residueAction ι₀) _ y₀ (fun h => hinf ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hLf).1 h))
    (fun σ hσ => residueAut_apply_eq_of_mem_residueFieldOfClass (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) _ (by
      show (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) • residueClass y₀.1 = residueClass y₀.1
      rw [← residueClass_smul, ← PointClassOver.coe_smul, hσ]))
    (fun τ => ?_) (Matroid.isRkFinite_of_finite _ hD) (fun y hy => ?_) y S ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff hLf).2 fS) hS
  · obtain ⟨σ, h1, h2⟩ := exists_smul_eq_self_residueAction_eq y₀ (τ.restrictScalars ι₀.fieldRange) fun c hc => τ.commutes ⟨c, hc⟩
    exact ⟨σ, h1, fun c => by rw [h2]; rfl⟩
  obtain ⟨A, h1, h2, h3⟩ := Desingularization.LogResolution.ThickLocalUniformization.flatSupportBoundOfFibers k K (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D) κ n t P hc (ρ • y).1.1
    (fun Q hQ => by
      obtain ⟨Q₀, hQ₀, e₀⟩ := (ρ • y).1.2
      rw [e₀] at hQ
      exact hfib Q fun f => ((Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 hQ).norm_eq f).symm.trans (hQ₀ f))
    (fun g hg hf => by
      let g' : isometriesFixingResidue k κ ι₀.fieldRange := ⟨g, mem_isometriesFixingResidue_of_mem_grTrivialAut hg⟩
      have h0 : (ρ⁻¹ * g' * ρ) • y₀ = y₀ := conj_smul_eq_iff.2 (by
        rw [e]
        exact Subtype.ext (Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (AlgHom.ext hf))))
      have h1 := hy (ρ⁻¹ * g' * ρ) h0 fun c => by
        rw [residueAction_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, residueAut_conj hρ, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hg]
        rfl
      exact congrArg (fun z : PointClassOver K v ι₀ => z.1.1) (conj_smul_eq_iff.1 h1))
  refine ⟨A, h1, h2, fun σ hσ hA => ?_⟩
  let τ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ := AlgEquiv.ofCommutes
    (e := (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))).toRingEquiv) fun x => hA _ (h1.closure ▸ Desingularization.AbsorbingWords.FixingPairSubgroups.algebraMap_mem_algebraicMatroid_closure A x)
  let act : isometriesFixingResidue k κ ι₀.fieldRange := ⟨Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k τ, fun c hc => by rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom]; exact σ.2 c hc⟩
  have h4 : (ρ⁻¹ * act * ρ) • y = y := conj_smul_eq_iff.2 (Subtype.ext (Subtype.ext (h3 τ hA)))
  have h5 : (ρ⁻¹ * act * ρ) • y₀ = y₀ := conj_smul_eq_iff.2 (by
    rw [e]
    exact Subtype.ext (Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hc τ))))
  have h6 : residueAction ι₀ (ρ⁻¹ * act * ρ) = residueAction ι₀ σ := AlgEquiv.ext fun c => by
    rw [residueAction_apply, residueAction_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, residueAut_conj hρ]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom τ c
  have h7 := hy ((ρ⁻¹ * act * ρ)⁻¹ * σ) (by rw [mul_smul, hσ, inv_smul_eq_iff, h5])
    fun c => by rw [map_mul, map_inv, h6, inv_mul_cancel]; rfl
  rwa [mul_smul, inv_smul_eq_iff, h4] at h7

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField

end ResidueFieldRankBound

open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}

variable (T) in
open Classical in
noncomputable def move (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀) : PointClassOver K v ι₀ :=
  if h : ∃ y' : PointClassOver K v ι₀, MovesToClass T l a y.1 y'.1 then h.choose else y

theorem move_eq_of_movesToClass {l : I × Bool} {a : Fin N → κ} {y y' : PointClassOver K v ι₀} (h : MovesToClass T l a y.1 y'.1) :
    move T l a y = y' := by
  have h' : ∃ y' : PointClassOver K v ι₀, MovesToClass T l a y.1 y'.1 := ⟨y', h⟩
  rw [move, dif_pos h']
  exact Subtype.ext (h'.choose_spec.unique h)

theorem ResidueMap.of_sameGraded {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : HasResidueMap ι₀ P) (hs : Desingularization.AbsorbingWords.SameGraded P Q) : HasResidueMap ι₀ Q := fun c =>
  ⟨by rw [hs.norm_eq]; exact (h c).1, by rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded hs (h c).1, (h c).2]⟩

variable [∀ i, IsUltrametricDist (E i)]

theorem movesToClass_move
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (l : I × Bool) {a : Fin N → κ} {y : PointClassOver K v ι₀} (h : AlgebraicIndependent (residueFieldOfClass (residueClass y.1)) a) :
    MovesToClass T l a y.1 (move T l a y).1 := by
  obtain ⟨Q, hQ, hg, rfl⟩ := exists_eq_pointClass y
  change AlgebraicIndependent (residueFieldOfClass (residueClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ))) a at h
  rw [residueFieldOfClass_residueClass_mkPointClassOver] at h
  obtain ⟨Q', h'⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isTransformedEmbedding (T l.1) l.2 hQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (a := fun j => Desingularization.AbsorbingWords.RealHahnSeries.C (a j))
    (fun j => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (by simpa using h))
  have : MovesToClass T l a (pointClass v Q hQ hg).1 (pointClass v Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h') (hasResidueMap_of_isTransformedEmbedding (hlink l.1) h' hg)).1 :=
    ⟨_, Q, Q', h', fun j => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _, rfl, rfl⟩
  rwa [move_eq_of_movesToClass this]

theorem residueAction_conj {ρ : isometriesFixingResidue k κ ι₀.fieldRange} (hρ : ((ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (σ : isometriesFixingResidue k κ ι₀.fieldRange) : residueAction ι₀ (ρ⁻¹ * σ * ρ) = residueAction ι₀ σ := AlgEquiv.ext fun c => by
  rw [residueAction_apply, residueAction_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, residueAut_conj hρ]

theorem algebraicIndependent_residueFieldOfClass_of_field {y : PointClassOver K v ι₀} {N : ℕ} {a : Fin N → κ} (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) :
    AlgebraicIndependent (residueFieldOfClass (residueClass y.1)) a := by
  rw [← coe_gradedClass y]
  exact algebraicIndependent_residueIntermediateField_iff.1 h

theorem algebraicIndependent_residueIntermediateField_of_class {y : PointClassOver K v ι₀} {N : ℕ} {a : Fin N → κ} (h : AlgebraicIndependent (residueFieldOfClass (residueClass y.1)) a) :
    AlgebraicIndependent (residueIntermediateField (gradedClass y)) a := by
  rw [← coe_gradedClass y] at h
  exact algebraicIndependent_residueIntermediateField_iff.2 h

variable (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
include hlink

theorem smul_move (σ : isometriesFixingResidue k κ ι₀.fieldRange) (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) :
    σ • move T l a y = move T l (fun j => residueAction ι₀ σ (a j)) (σ • y) := by
  have h1 := (movesToClass_move hlink l (algebraicIndependent_residueFieldOfClass_of_field h)).smul (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ))
  have h2 : MovesToClass T l (fun j => residueAction ι₀ σ (a j)) (σ • y).1 (σ • move T l a y).1 := h1
  exact (move_eq_of_movesToClass h2).symm

theorem algebraicIndependent_move (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) : AlgebraicIndependent (residueIntermediateField (gradedClass (move T l a y))) a := by
  obtain ⟨a', Q, Q', h1, rfl, -, h3⟩ := (movesToClass_move hlink l (algebraicIndependent_residueFieldOfClass_of_field h)).elim
  apply algebraicIndependent_residueIntermediateField_of_class
  rw [h3]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding (Desingularization.AbsorbingWords.GaussPointIsometries.isTransformedEmbedding_symm h1))

theorem residueIntermediateField_move_le (l : I × Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) :
    residueIntermediateField (gradedClass (move T l a y)) ≤ residueIntermediateField (gradedClass y) ⊔ IntermediateField.adjoin ι₀.fieldRange (range a) := by
  obtain ⟨a', Q, Q', h1, rfl, h2, h3⟩ := (movesToClass_move hlink l (algebraicIndependent_residueFieldOfClass_of_field h)).elim
  intro c hc
  have hc' : c ∈ residueFieldOfClass (residueClass (move T l (fun j => (a' j).coeff 0) y).1) := hc
  rw [h3] at hc'
  have h4 := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField_le_of_isTransformedEmbedding h1 hc'
  rw [← h2] at h4
  have h5 : residueFieldOfClass (residueClass y.1) ⊔ IntermediateField.adjoin k (range fun j => (a' j).coeff 0) ≤
      (residueIntermediateField (gradedClass y) ⊔ IntermediateField.adjoin ι₀.fieldRange
        (range fun j => (a' j).coeff 0)).restrictScalars k :=
    sup_le (fun x hx => (le_sup_left : residueIntermediateField (gradedClass y) ≤ _) hx)
      (IntermediateField.adjoin_le_iff.2 fun x hx =>
        (le_sup_right : IntermediateField.adjoin ι₀.fieldRange _ ≤ _)
          (IntermediateField.subset_adjoin _ _ hx))
  exact h5 h4

theorem move_move_not (i : I) (b : Bool) (a : Fin N → κ) (y : PointClassOver K v ι₀)
    (h : AlgebraicIndependent (residueIntermediateField (gradedClass y)) a) : move T (i, !b) a (move T (i, b) a y) = y := by
  have h1 : MovesToClass T (i, b) a y.1 (move T (i, b) a y).1 := movesToClass_move hlink (i, b) (algebraicIndependent_residueFieldOfClass_of_field h)
  have h2 : MovesToClass T (i, !b) a (move T (i, b) a y).1 y.1 := h1.symm
  exact move_eq_of_movesToClass h2

omit hlink

variable [IsAlgClosed κ]

variable (T) in
noncomputable def attachedSystem {n : ℕ}
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (hN : NiceBasePoints ι₀ v) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) {t : Fin n → K}
    (hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) :
    Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n where
  res := residueAction ι₀
  xi := gradedClass
  L := residueIntermediateField
  Gp := gpSubgroup ι₀
  mv := move T
  xi_smul σ y := Subtype.ext (residueClass_smul (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) y.1)
  L_smul σ x c hc := residueAut_mem_residueFieldOfClass_smul (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) x.1 c hc
  L_fin := isRkFinite_residueIntermediateField hN
  res_eq_self_of_smul_eq_self σ x h c hc := residueAut_apply_eq_of_mem_residueFieldOfClass (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) x.1 (congrArg Subtype.val h) c hc
  Gp_normal := gpSubgroup_normal
  Gp_res σ hσ := AlgEquiv.ext fun c => by rw [residueAction_apply, Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_eq_one_of_mem_grTrivialAut hσ]; rfl
  Gp_xi σ hσ x := Subtype.ext (smul_eq_of_mem_grTrivialAut hσ x.1)
  Gp_trans y y' h := by
    obtain ⟨P, hP, hPg, rfl⟩ := exists_eq_pointClass y
    obtain ⟨Q, hQ, hQg, rfl⟩ := exists_eq_pointClass y'
    obtain ⟨σ, h1, h2⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_grTrivialAut_smul_embeddingClass_eq ((residueClass_eq_iff_sameGraded hP hQ).1 (congrArg Subtype.val h))
    exact ⟨⟨σ, mem_isometriesFixingResidue_of_mem_grTrivialAut h1⟩, h1, Subtype.ext (Subtype.ext h2)⟩
  trans := exists_smul_eq fun _ hQ hg => isRkFinite_residueIntermediateField_of_pointsOver hN hQ hg
  lift := exists_smul_eq_self_residueAction_eq
  mv_smul := smul_move hlink
  legal_mv := algebraicIndependent_move hlink
  L_mv := residueIntermediateField_move_le hlink
  mv_inv := move_move_not hlink
  bound := exists_isFlat_eRk_le_of_countableNearbyFiber hN hinf hfib

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
