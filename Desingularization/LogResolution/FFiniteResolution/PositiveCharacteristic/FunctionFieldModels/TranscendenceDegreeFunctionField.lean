module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

section ProjectiveVarietyModel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace InitialFrames
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] (N : ℕ)

lemma algebraMap_comp_algebraMap_degree_zero :
    (algebraMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
      (MvPolynomial (Fin (N + 1)) k)).comp
        (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) =
    algebraMap k (MvPolynomial (Fin (N + 1)) k) := by
  ext c
  rfl

instance instFiniteTypeHomogeneousSubmoduleMvPolynomial :
    Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)
      (MvPolynomial (Fin (N + 1)) k) := by
  rw [← RingHom.finiteType_algebraMap]
  apply RingHom.FiniteType.of_comp_finiteType
    (f := algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0))
  rw [algebraMap_comp_algebraMap_degree_zero, RingHom.finiteType_algebraMap]
  infer_instance

lemma algebraMap_degree_zero_surjective :
    Function.Surjective
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) := by
  rintro ⟨p, hp⟩
  have h0 : p.totalDegree = 0 := by
    rcases eq_or_ne p 0 with rfl | hne
    · simp
    · exact (MvPolynomial.IsHomogeneous.totalDegree hp hne)
  refine ⟨p.coeff 0, ?_⟩
  apply Subtype.ext
  exact ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h0).symm

noncomputable def specDegreeZeroToSpecBaseField :
    Spec (CommRingCat.of (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)) ⟶
      Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k 0)))

instance instIsClosedImmersionToK : IsClosedImmersion (specDegreeZeroToSpecBaseField k N) :=
  IsClosedImmersion.spec_of_surjective _ (algebraMap_degree_zero_surjective k N)

noncomputable def projToSpecBaseField :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ≫ specDegreeZeroToSpecBaseField k N

instance instIsSeparatedProjToK : IsSeparated (projToSpecBaseField k N) := by
  unfold projToSpecBaseField; infer_instance
instance instLocallyOfFiniteTypeProjToK : LocallyOfFiniteType (projToSpecBaseField k N) := by
  unfold projToSpecBaseField; infer_instance
instance instQuasiCompactProjToK : QuasiCompact (projToSpecBaseField k N) := by
  unfold projToSpecBaseField; infer_instance

variable {k N}

section
variable {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToFunctionField : k →+* X.functionField :=
  (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
    (s.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

noncomputable def modelOfStructureMorphism [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] :
    @FunctionFieldModel X _ k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra :=
  @FunctionFieldModel.mk X _ k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra s inferInstance inferInstance
    inferInstance
    (RingHom.id _) Function.bijective_id (fun _ => rfl)
end

end InitialFrames
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end ProjectiveVarietyModel

section KrullDimTranscendenceDegree

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace InitialFrames
universe u

theorem ringKrullDim_le_of_isIntegral (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] [FaithfulSMul R A] : ringKrullDim R ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨⟨P, hP⟩⟩ := Ideal.nonempty_primesOver (S := A) l.head.asIdeal
  have := hP.1
  have := hP.2
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

theorem exists_trdeg_eq_le_ringKrullDim (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ s : ℕ, Algebra.trdeg k A = s ∧ (s : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun a => hfin.to_isIntegral a⟩
  refine ⟨s, ?_, ?_⟩
  · rw [← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := A), MvPolynomial.trdeg_of_isDomain,
      _root_.trdeg_eq_zero]
    simp
  · refine le_trans (le_of_eq ?_) (ringKrullDim_le_of_isIntegral (MvPolynomial (Fin s) k) A)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp

end InitialFrames
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end KrullDimTranscendenceDegree

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
namespace InitialFrames
universe u
variable {k : Type u} [Field k]

section
variable {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToSections (U : X.Opens) : k →+* Γ(X, U) :=
  (s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

lemma baseFieldToSections_finiteType [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) : (baseFieldToSections s U).FiniteType := by
  refine RingHom.FiniteType.comp (s.finiteType_appLE (isAffineOpen_top _) hU _) ?_
  refine RingHom.FiniteType.of_surjective _
    (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, ?_⟩)
  simp

lemma algebraMap_comp_baseFieldToSections [IsIntegral X] (U : X.Opens) [Nonempty U] :
    (algebraMap Γ(X, U) X.functionField).comp (baseFieldToSections s U) = baseFieldToFunctionField s := by
  ext c
  simp only [baseFieldToSections, baseFieldToFunctionField, RingHom.comp_apply, RingHom.algebraMap_toAlgebra, Scheme.Hom.appLE,
    Scheme.germToFunctionField]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Category.assoc,
    TopCat.Presheaf.germ_res]
  rfl
end

theorem trdeg_functionField_le_of_topologicalKrullDim_le {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s]
    (n : ℕ) (h : topologicalKrullDim X ≤ n) :
    @Algebra.trdeg k X.functionField _ _ (baseFieldToFunctionField s).toAlgebra ≤ n := by
  let _ : Algebra k X.functionField := (baseFieldToFunctionField s).toAlgebra
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let _ : Algebra k Γ(X, U) := (baseFieldToSections s U).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp (baseFieldToSections_finiteType s hU)
  have : IsScalarTower k Γ(X, U) X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun (algebraMap_comp_baseFieldToSections s U) c).symm)
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : FaithfulSMul Γ(X, U) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have : Algebra.IsAlgebraic Γ(X, U) X.functionField :=
    IsLocalization.isAlgebraic (S := X.functionField) (nonZeroDivisors Γ(X, U))
  obtain ⟨m, hm, hdim⟩ := exists_trdeg_eq_le_ringKrullDim k Γ(X, U)
  have htr : Algebra.trdeg k X.functionField = m := by
    rw [← trdeg_add_eq k Γ(X, U) (A := X.functionField), hm, _root_.trdeg_eq_zero, add_zero]
  have hU' : ringKrullDim Γ(X, U) ≤ topologicalKrullDim X := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
    change topologicalKrullDim (Spec Γ(X, U)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact topologicalKrullDim_subspace_le X U
  have hmn : (m : WithBot ℕ∞) ≤ n := hdim.trans (hU'.trans h)
  rw [htr]
  exact_mod_cast hmn

end InitialFrames
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
