module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FiniteNormalizationMap
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraFractions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.NormalizationIntegralElements

@[expose] public section

section NormalizationModel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]

noncomputable def normalizationModel (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) : FunctionFieldModel (normalization S) k K where
  s := normalizationMap S ≫ M.s
  ft := by
    have := isFinite_normalizationMap M hNF
    have := M.ft
    infer_instance
  qc := by
    have := isFinite_normalizationMap M hNF
    have := M.qc
    infer_instance
  sep := by
    have := isFinite_normalizationMap M hNF
    have := M.sep
    infer_instance
  φ := normalizationFunctionFieldHom M
  bij := normalizationFunctionFieldHom_bijective M
  kcomp := normalizationFunctionFieldHom_germ_structureMorphism M

variable (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k)

theorem normalizationMap_genericPoint : normalizationMap S (genericPoint (normalization S)) = genericPoint S := by
  rw [← imageClosedPoint_eq_genericPoint, normalizationMap_imageClosedPoint]

theorem stalkToField_germ {X : Scheme.{u}} [IsIntegral X] (M' : FunctionFieldModel X k K) {W : X.Opens} {x : X} (hx : x ∈ W) (b : Γ(X, W)) :
    stalkToField M' x ((X.presheaf.germ W x hx).hom b) = sectionsToField M' (genericPoint_mem_of_mem hx) b :=
  congrArg M'.φ (stalkToFunctionField_germ hx b)

theorem stalkToField_normalizationModel_stalkMap (x' : normalization S) (a : S.presheaf.stalk (normalizationMap S x')) :
    stalkToField (normalizationModel M hNF) x' ((normalizationMap S).stalkMap x' a) = stalkToField M (normalizationMap S x') a :=
  normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M x' a

section
variable {U : S.Opens} (hU : IsAffineOpen U) (hne : genericPoint S ∈ U)

theorem genericPoint_normalization_mem_preimage (hne : genericPoint S ∈ U) : genericPoint (normalization S) ∈ normalizationMap S ⁻¹ᵁ U := by
  show normalizationMap S (genericPoint (normalization S)) ∈ U
  rw [normalizationMap_genericPoint]; exact hne

theorem imageClosedPoint_mem_preimage (hne : genericPoint S ∈ U) : imageClosedPoint S ∈ normalizationMap S ⁻¹ᵁ U := by
  show normalizationMap S (imageClosedPoint S) ∈ U
  rw [normalizationMap_imageClosedPoint]; exact hne

theorem sectionsToField_normalizationModel_app (a : Γ(S, U)) : sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) (((normalizationMap S).app U).hom a) = sectionsToField M hne a := by
  have h := normalizationFunctionFieldHom_stalkToFunctionField_stalkMap M (genericPoint (normalization S)) ((S.presheaf.germ U _ (genericPoint_normalization_mem_preimage hne)).hom a)
  have e := Scheme.Hom.germ_stalkMap_apply (normalizationMap S) U (genericPoint (normalization S)) (genericPoint_normalization_mem_preimage hne) a
  erw [e] at h
  unfold stalkToFunctionField at h
  rw [stalkSpecializes_self_apply] at h
  refine h.trans ?_
  exact congrArg M.φ (stalkToFunctionField_germ (show normalizationMap S (genericPoint (normalization S)) ∈ U from genericPoint_normalization_mem_preimage hne) a)

theorem stalkClosedPointToFunctionField_germ (b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    (stalkClosedPointToFunctionField S).hom (((normalization S).presheaf.germ _ (imageClosedPoint S) (imageClosedPoint_mem_preimage hne)).hom b) =
      (sectionsPreimageIsoFunctionField hne).hom.hom ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  have h1 := congrArg (fun φ => φ.hom b) (Scheme.germ_stalkClosedPointTo (toNormalization S) (normalizationMap S ⁻¹ᵁ U) (imageClosedPoint_mem_preimage hne))
  have h2 := congrArg (fun φ => φ.hom b) ((fromSpecFunctionField S).normalizationObjIso_hom_val hU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  unfold stalkClosedPointToFunctionField
  erw [h1]
  have h2' : (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) =
      ((toNormalization S).appLE (normalizationMap S ⁻¹ᵁ U) (fromSpecFunctionField S ⁻¹ᵁ U) (by simp [← Scheme.Hom.comp_preimage])).hom b := h2
  rw [h2']
  simp only [sectionsPreimageIsoFunctionField, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp,
    RingHom.comp_apply, Scheme.Hom.appLE]
  congr 1

theorem sectionsToField_normalizationModel_eq (b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U)) :
    letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
    sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b =
      sectionsPreimageEquivField M hne ((((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b) : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  rw [sectionsPreimageEquivField_apply, ← stalkClosedPointToFunctionField_germ hU hne b]
  show M.φ ((stalkClosedPointToFunctionField S).hom (((normalization S).presheaf.stalkSpecializes (imageClosedPoint_specializes_genericPoint S)).hom
    (((normalization S).presheaf.germ _ _ (genericPoint_normalization_mem_preimage hne)).hom b))) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]

theorem isIntegral_sectionsToField_normalizationModel (hU : IsAffineOpen U) (b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U)) :
    letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) (sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b) := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  rw [sectionsToField_normalizationModel_eq M hNF hU hne b]
  exact ((mem_integralClosure_iff _ _).1 (((fromSpecFunctionField S).normalizationObjIso hU).hom.hom b).2).map e.toAlgHom

theorem exists_sectionsToField_normalizationModel_eq_of_isIntegral (hU : IsAffineOpen U) (z : K) (hz : letI := (sectionsToField M hne).toAlgebra; IsIntegral Γ(S, U) z) :
    ∃ b, sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage hne) b = z := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  have hw : IsIntegral Γ(S, U) (e.symm z) := hz.map e.symm.toAlgHom
  refine ⟨((fromSpecFunctionField S).normalizationObjIso hU).inv.hom ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩, ?_⟩
  rw [sectionsToField_normalizationModel_eq M hNF hU hne]
  have : ((fromSpecFunctionField S).normalizationObjIso hU).hom.hom (((fromSpecFunctionField S).normalizationObjIso hU).inv.hom
      ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩) = ⟨e.symm z, (mem_integralClosure_iff _ _).2 hw⟩ := by simp
  rw [this]
  exact e.apply_symm_apply z

theorem normalizationMap_app_bijective (M : FunctionFieldModel S k K) (hU : IsAffineOpen U) (hne : genericPoint S ∈ U) (hic : IsIntegrallyClosed Γ(S, U)) : Function.Bijective ((normalizationMap S).app U).hom := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  have := sectionsToField_isFractionRing M hne hU
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  rw [Scheme.Hom.fromNormalization_app (fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  refine ((fromSpecFunctionField S).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.bijective.comp ⟨fun a b h => ?_, ?_⟩
  · apply sectionsToField_injective M hne
    have h' : ((fromSpecFunctionField S).app U).hom a = ((fromSpecFunctionField S).app U).hom b := congrArg Subtype.val h
    rw [← sectionsPreimageEquivField_fromSpecFunctionField_app M hne a, ← sectionsPreimageEquivField_fromSpecFunctionField_app M hne b, h']
  · rintro ⟨w, hw⟩
    have hi : IsIntegral Γ(S, U) (e w) := ((mem_integralClosure_iff _ _).1 hw).map e.toAlgHom
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    refine ⟨a, Subtype.ext (e.injective ?_)⟩
    show sectionsPreimageEquivField M hne (((fromSpecFunctionField S).app U).hom a) = sectionsPreimageEquivField M hne w
    rw [sectionsPreimageEquivField_fromSpecFunctionField_app]
    exact ha

end

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

end NormalizationModel

section NormalizationModelStalks

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k)

theorem dominates_normalizationModel_stalkSubalgebra (x' : normalization S) : Dominates ((normalizationModel M hNF).stalkSubalgebra x') (M.stalkSubalgebra (normalizationMap S x')) := by
  constructor
  · intro y hy
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hy
    rw [← stalkToField_normalizationModel_stalkMap M hNF x' a]
    exact stalkToField_mem_stalkSubalgebra _ _
  · rintro y ⟨hy, hnu⟩
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hy
    rw [← stalkToField_normalizationModel_stalkMap M hNF x' a]
    refine ⟨stalkToField_mem_stalkSubalgebra _ _, fun h => hnu ?_⟩
    rw [isUnitIn_stalkToField_iff] at h ⊢
    exact isUnit_of_map_unit ((normalizationMap S).stalkMap x').hom a h

theorem isIntegral_stalkSubalgebra_of_isIntegral_sections {x : S} {U : S.Opens} (hx : x ∈ U) (w : K)
    (hw : letI := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra; IsIntegral Γ(S, U) w) : IsIntegral (M.stalkSubalgebra x) w := by
  letI := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra
  letI : Algebra Γ(S, U) (M.stalkSubalgebra x) := ((sectionsToField M (genericPoint_mem_of_mem hx)).codRestrict (M.stalkSubalgebra x).toSubring fun a => by
    rw [← stalkToField_germ M hx a]; exact stalkToField_mem_stalkSubalgebra M _).toAlgebra
  have : IsScalarTower Γ(S, U) (M.stalkSubalgebra x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hw.tower_top

theorem exists_unit_mul_mem_normalizationModel_of_isIntegral {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) :
    ∃ m : Γ(S, U), IsUnit ((S.presheaf.germ U x hx).hom m) ∧
      ∃ b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U), sectionsToField M (genericPoint_mem_of_mem hx) m * z = sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage (genericPoint_mem_of_mem hx)) b := by
  letI : Algebra Γ(S, U) (S.presheaf.stalk x) := (S.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  letI : Algebra (S.presheaf.stalk x) K := (stalkToField M x).toAlgebra
  letI : Algebra Γ(S, U) K := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk x) K :=
    IsScalarTower.of_algebraMap_eq fun a => (stalkToField_germ M hx a).symm
  letI : Algebra (S.presheaf.stalk x) (M.stalkSubalgebra x) := (stalkEquivSubalgebra M x).toRingHom.toAlgebra
  have : IsScalarTower (S.presheaf.stalk x) (M.stalkSubalgebra x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (S.presheaf.stalk x) (M.stalkSubalgebra x) := ⟨fun y => by
    obtain ⟨a, rfl⟩ := (stalkEquivSubalgebra M x).surjective y
    exact isIntegral_algebraMap⟩
  have hz' : IsIntegral (S.presheaf.stalk x) z := isIntegral_trans z hz
  obtain ⟨⟨m, hm⟩, hmz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z hz'
  obtain ⟨b, hb⟩ := exists_sectionsToField_normalizationModel_eq_of_isIntegral M hNF (genericPoint_mem_of_mem hx) hU _ hmz
  refine ⟨m, (IsLocalization.AtPrime.isUnit_to_map_iff _ _ m).2 hm, b, ?_⟩
  rw [hb]
  rfl

theorem isUnitIn_normalizationModel_of_isUnit_germ {x' : normalization S} {U : S.Opens} (hx' : normalizationMap S x' ∈ U) (m : Γ(S, U))
    (hm : IsUnit ((S.presheaf.germ U (normalizationMap S x') hx').hom m)) :
    IsUnitIn ((normalizationModel M hNF).stalkSubalgebra x') (sectionsToField M (genericPoint_mem_of_mem hx') m) := by
  have : sectionsToField M (genericPoint_mem_of_mem hx') m = stalkToField (normalizationModel M hNF) x' ((normalizationMap S).stalkMap x' ((S.presheaf.germ U (normalizationMap S x') hx').hom m)) := by
    rw [stalkToField_normalizationModel_stalkMap, stalkToField_germ]
  rw [this, isUnitIn_stalkToField_iff]
  exact hm.map _

theorem sectionsToField_mem_normalizationModel_stalkSubalgebra {x' : normalization S} {W : (normalization S).Opens} (hx' : x' ∈ W) (b : Γ(normalization S, W)) :
    sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b ∈ (normalizationModel M hNF).stalkSubalgebra x' := by
  rw [← stalkToField_germ (normalizationModel M hNF) hx']; exact stalkToField_mem_stalkSubalgebra _ _

theorem normalizationModel_stalkSubalgebra_mem_spec (x' : normalization S) : (normalizationModel M hNF).stalkSubalgebra x' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (M.stalkSubalgebra (normalizationMap S x'))) := by
  have := isFinite_normalizationMap M hNF
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (normalizationMap S x')) isOpen_univ
  have hW : IsAffineOpen (normalizationMap S ⁻¹ᵁ U) := hU.preimage (normalizationMap S)
  have hx' : x' ∈ normalizationMap S ⁻¹ᵁ U := hxU
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff]
  refine ⟨isLocalSubalgebra_stalkSubalgebra _ x', ⟨fun z hz => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨m, hm, b, hb⟩ := exists_unit_mul_mem_normalizationModel_of_isIntegral M hNF hU hxU z (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hz)
    have hu := isUnitIn_normalizationModel_of_isUnit_germ M hNF hxU m hm
    have hz' : z = sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b * (sectionsToField M (genericPoint_mem_of_mem hxU) m)⁻¹ := by
      rw [show sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b = sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage (genericPoint_mem_of_mem hxU)) b from rfl, ← hb,
        mul_comm (sectionsToField M _ m) z, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
    rw [hz']
    exact mul_mem (sectionsToField_mem_normalizationModel_stalkSubalgebra M hNF hx' b) hu.2.2
  · obtain ⟨c, rfl⟩ := (mem_stalkSubalgebra_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := exists_mul_germ_eq_germ hW hx' c
    have hu : IsUnitIn ((normalizationModel M hNF).stalkSubalgebra x') (sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') t) := by
      rw [← stalkToField_germ (normalizationModel M hNF) hx']; exact (isUnitIn_stalkToField_iff _ _).2 ht
    refine ⟨sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b, ?_, sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') t, ?_, hu, ?_⟩
    · exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_stalkSubalgebra_of_isIntegral_sections M hxU _ (isIntegral_sectionsToField_normalizationModel M hNF (genericPoint_mem_of_mem hxU) hU b))
    · exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_stalkSubalgebra_of_isIntegral_sections M hxU _ (isIntegral_sectionsToField_normalizationModel M hNF (genericPoint_mem_of_mem hxU) hU t))
    · have h2 := congrArg (stalkToField (normalizationModel M hNF) x') hct
      rw [map_mul, stalkToField_germ, stalkToField_germ] at h2
      rw [← h2, mul_div_cancel_right₀ _ hu.2.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

end NormalizationModelStalks
