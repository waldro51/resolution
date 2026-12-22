module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkEquivSubalgebra
public import Mathlib.AlgebraicGeometry.Normalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization

@[expose] public section

section NormalizationMorphism

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable (S : Scheme.{u}) [IsIntegral S]

theorem stalkSpecializes_stalkSpecializes_apply {x y z : S} (h : x ⤳ y) (h' : y ⤳ z) (a : S.presheaf.stalk z) :
    (S.presheaf.stalkSpecializes h).hom ((S.presheaf.stalkSpecializes h').hom a) =
      (S.presheaf.stalkSpecializes (h.trans h')).hom a :=
  TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf h h' a

theorem stalkSpecializes_bijective_of_eq {x y : S} (h : x ⤳ y) (e : x = y) : Function.Bijective (S.presheaf.stalkSpecializes h).hom := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact Function.bijective_id

theorem stalkSpecializes_self_apply {x : S} (h : x ⤳ x) (a : S.presheaf.stalk x) : (S.presheaf.stalkSpecializes h).hom a = a := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

noncomputable def fromSpecFunctionField : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)

variable [QuasiSeparatedSpace S]

noncomputable abbrev normalization : Scheme.{u} := (fromSpecFunctionField S).normalization

noncomputable abbrev normalizationMap : normalization S ⟶ S := (fromSpecFunctionField S).fromNormalization

noncomputable abbrev toNormalization : Spec S.functionField ⟶ normalization S := (fromSpecFunctionField S).toNormalization

instance instIsIntegralNormalization : IsIntegral (normalization S) := inferInstance

noncomputable def imageClosedPoint : normalization S := toNormalization S (IsLocalRing.closedPoint S.functionField)

theorem normalizationMap_imageClosedPoint : normalizationMap S (imageClosedPoint S) = genericPoint S := by
  have h : (toNormalization S ≫ normalizationMap S) (IsLocalRing.closedPoint S.functionField) = genericPoint S := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecStalk_closedPoint
  exact h

theorem imageClosedPoint_eq_genericPoint : imageClosedPoint S = genericPoint (normalization S) := by
  have hr : Set.range (toNormalization S) = {imageClosedPoint S} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [Set.mem_singleton_iff, imageClosedPoint, Subsingleton.elim (α := PrimeSpectrum S.functionField) p
        (IsLocalRing.closedPoint S.functionField)]
    · rintro rfl
      exact ⟨_, rfl⟩
  have hd : closure ({imageClosedPoint S} : Set (normalization S)) = Set.univ := by
    rw [← hr]
    exact (toNormalization S).denseRange.closure_range
  exact IsGenericPoint.eq (S := Set.univ) hd (genericPoint_spec (normalization S))

theorem imageClosedPoint_specializes_genericPoint : imageClosedPoint S ⤳ genericPoint (normalization S) := by
  rw [imageClosedPoint_eq_genericPoint]

noncomputable def stalkClosedPointToFunctionField : (normalization S).presheaf.stalk (imageClosedPoint S) ⟶ S.functionField := Scheme.stalkClosedPointTo (toNormalization S)

theorem stalkClosedPointTo_eq_stalkCongr_comp {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}} (g1 g2 : Spec R ⟶ Y)
    (e : g1 = g2) : Scheme.stalkClosedPointTo g1 =
      (Y.presheaf.stalkCongr (Inseparable.of_eq (by rw [e]))).hom ≫ Scheme.stalkClosedPointTo g2 := by
  subst e
  simp

theorem stalkMap_comp_stalkClosedPointToFunctionField_eq_stalkSpecializes (h0 : genericPoint S ⤳ normalizationMap S (imageClosedPoint S)) :
    (normalizationMap S).stalkMap (imageClosedPoint S) ≫ stalkClosedPointToFunctionField S = S.presheaf.stalkSpecializes h0 := by
  have h1 := (Scheme.stalkClosedPointTo_comp (toNormalization S) (normalizationMap S)).symm
  have h2 := stalkClosedPointTo_eq_stalkCongr_comp (toNormalization S ≫ normalizationMap S) (fromSpecFunctionField S) (Scheme.Hom.toNormalization_fromNormalization (fromSpecFunctionField S))
  have h3 := Scheme.stalkClosedPointTo_fromSpecStalk (genericPoint S)
  refine h1.trans (h2.trans ?_)
  unfold fromSpecFunctionField
  rw [h3]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.stalkSpecializes_comp]
  rfl

theorem stalkMap_stalkSpecializes_comp_eq_stalkToFunctionField (x' : normalization S) (h : imageClosedPoint S ⤳ x') :
    (normalizationMap S).stalkMap x' ≫ (normalization S).presheaf.stalkSpecializes h ≫ stalkClosedPointToFunctionField S = stalkToFunctionField (normalizationMap S x') := by
  rw [← Category.assoc, ← Scheme.Hom.stalkSpecializes_stalkMap, Category.assoc,
    stalkMap_comp_stalkClosedPointToFunctionField_eq_stalkSpecializes S ((genericPoint_spec S).specializes (Set.mem_univ _))]
  simp only [stalkToFunctionField]
  erw [TopCat.Presheaf.stalkSpecializes_comp]

theorem stalkClosedPointToFunctionField_stalkSpecializes_stalkMap_apply (x' : normalization S) (h : imageClosedPoint S ⤳ x') (a : S.presheaf.stalk (normalizationMap S x')) :
    (stalkClosedPointToFunctionField S).hom (((normalization S).presheaf.stalkSpecializes h).hom ((normalizationMap S).stalkMap x' a)) = (stalkToFunctionField (normalizationMap S x')).hom a := by
  rw [← stalkMap_stalkSpecializes_comp_eq_stalkToFunctionField S x' h]
  rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K)

noncomputable def normalizationFunctionFieldHom : (normalization S).functionField →+* K :=
  M.φ.comp ((stalkClosedPointToFunctionField S).hom.comp ((normalization S).presheaf.stalkSpecializes (imageClosedPoint_specializes_genericPoint S)).hom)

theorem normalizationFunctionFieldHom_stalkToFunctionField_stalkMap (x' : normalization S) (a : S.presheaf.stalk (normalizationMap S x')) :
    normalizationFunctionFieldHom M ((stalkToFunctionField x').hom ((normalizationMap S).stalkMap x' a)) = M.φ ((stalkToFunctionField (normalizationMap S x')).hom a) := by
  have := stalkClosedPointToFunctionField_stalkSpecializes_stalkMap_apply S x' ((imageClosedPoint_specializes_genericPoint S).trans ((genericPoint_spec (normalization S)).specializes (Set.mem_univ x'))) a
  rw [← stalkSpecializes_stalkSpecializes_apply (normalization S) (imageClosedPoint_specializes_genericPoint S) ((genericPoint_spec (normalization S)).specializes (Set.mem_univ x'))] at this
  exact congrArg M.φ this

theorem stalkToFunctionField_bijective_of_eq_genericPoint {x : S} (e : x = genericPoint S) : Function.Bijective (stalkToFunctionField x).hom :=
  stalkSpecializes_bijective_of_eq S _ e.symm

theorem normalizationFunctionFieldHom_bijective : Function.Bijective (normalizationFunctionFieldHom M) := by
  refine ⟨M.bij.1.comp (RingHom.injective _), fun z => ?_⟩
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, rfl⟩ := (stalkToFunctionField_bijective_of_eq_genericPoint (normalizationMap_imageClosedPoint S)).2 w
  obtain ⟨c, hc⟩ := (stalkSpecializes_bijective_of_eq (normalization S) (imageClosedPoint_specializes_genericPoint S) (imageClosedPoint_eq_genericPoint S)).2 ((normalizationMap S).stalkMap (imageClosedPoint S) a)
  refine ⟨c, ?_⟩
  have := stalkClosedPointToFunctionField_stalkSpecializes_stalkMap_apply S (imageClosedPoint S) (specializes_refl _) a
  rw [stalkSpecializes_self_apply] at this
  simp only [normalizationFunctionFieldHom, RingHom.comp_apply]
  rw [hc, this]

theorem normalizationFunctionFieldHom_germ_structureMorphism (c : k) : normalizationFunctionFieldHom M (((normalization S).presheaf.germ ⊤ (genericPoint (normalization S)) trivial).hom
    ((normalizationMap S ≫ M.s).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) = algebraMap k K c := by
  rw [← M.kcomp c]
  set w := M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
  have e1 : ((normalization S).presheaf.germ ⊤ (genericPoint (normalization S)) trivial).hom ((normalizationMap S ≫ M.s).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      (stalkToFunctionField (genericPoint (normalization S))).hom ((normalizationMap S).stalkMap _
        ((S.presheaf.germ ⊤ (normalizationMap S (genericPoint (normalization S))) trivial).hom w)) := by
    have e2 := Scheme.Hom.germ_stalkMap_apply (normalizationMap S) ⊤ (genericPoint (normalization S)) trivial w
    unfold stalkToFunctionField
    rw [stalkSpecializes_self_apply]
    erw [e2]
    rfl
  rw [e1, normalizationFunctionFieldHom_stalkToFunctionField_stalkMap]
  exact congrArg M.φ (stalkToFunctionField_germ (show normalizationMap S (genericPoint (normalization S)) ∈ (⊤ : S.Opens) from trivial) w)

end

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

end NormalizationMorphism

section FiniteNormalizationMap

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

section
variable {U : S.Opens} (hne : genericPoint S ∈ U)

noncomputable def sectionsToField : Γ(S, U) →+* K := M.φ.comp (S.presheaf.germ U _ hne).hom

theorem sectionsToField_injective : Function.Injective (sectionsToField M hne) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hne)

theorem exists_eq_div_sectionsToField (hU : IsAffineOpen U) (z : K) :
    ∃ a b : Γ(S, U), sectionsToField M hne b ≠ 0 ∧ z = sectionsToField M hne a / sectionsToField M hne b := by
  have : Nonempty U := ⟨⟨_, hne⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  refine ⟨a, b, ?_, ?_⟩
  · intro h
    apply nonZeroDivisors.ne_zero hb
    exact sectionsToField_injective M hne (by rw [h, map_zero])
  · rw [map_div₀]
    rfl

theorem sectionsToField_isFractionRing (hU : IsAffineOpen U) : letI := (sectionsToField M hne).toAlgebra; IsFractionRing Γ(S, U) K := by
  letI := (sectionsToField M hne).toAlgebra
  have : FaithfulSMul Γ(S, U) K := (faithfulSMul_iff_algebraMap_injective _ _).2 (sectionsToField_injective M hne)
  refine IsFractionRing.of_field Γ(S, U) K fun z => ?_
  obtain ⟨a, b, -, rfl⟩ := exists_eq_div_sectionsToField M hne hU z
  exact ⟨a, b, rfl⟩

theorem exists_fg_subalgebra_range_sectionsToField (hU : IsAffineOpen U) : ∃ A : Subalgebra k K, (∀ y, y ∈ A ↔ ∃ a, sectionsToField M hne a = y) ∧ A.FG := by
  have hft := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  set ψ : k →+* Γ(S, U) := (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hψ : ψ.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, by simp⟩)
  letI := ψ.toAlgebra
  have hc : ∀ c, sectionsToField M hne (ψ c) = algebraMap k K c := by
    intro c
    rw [← M.kcomp c]
    simp only [sectionsToField, ψ, RingHom.comp_apply, Scheme.Hom.appLE]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  let ρa : Γ(S, U) →ₐ[k] K := { sectionsToField M hne with commutes' := hc }
  refine ⟨ρa.range, fun y => AlgHom.mem_range ρa, ?_⟩
  have : Algebra.FiniteType k Γ(S, U) := hψ
  rw [← Algebra.map_top]
  exact Algebra.FiniteType.out.map ρa

theorem module_finite_of_normalizationFinite (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) (hU : IsAffineOpen U) :
    letI := (sectionsToField M hne).toAlgebra; Module.Finite Γ(S, U) (integralClosure Γ(S, U) K) := by
  letI := (sectionsToField M hne).toAlgebra
  obtain ⟨A, hA, hfg⟩ := exists_fg_subalgebra_range_sectionsToField M hne hU
  have hfrac : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsFractionSubalgebra A := fun z => by
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_sectionsToField M hne hU z
    exact ⟨_, (hA _).2 ⟨a, rfl⟩, _, (hA _).2 ⟨b, rfl⟩, hb, rfl⟩
  obtain ⟨-, T, hT, hTeq⟩ := hNF hfg hfrac
  letI : Algebra Γ(S, U) A := ((sectionsToField M hne).codRestrict A.toSubring fun a => (hA _).2 ⟨a, rfl⟩).toAlgebra
  have : IsScalarTower Γ(S, U) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hsurj : Function.Surjective (algebraMap Γ(S, U) A) := fun y => by
    obtain ⟨a, ha⟩ := (hA _).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsIntegral Γ(S, U) A := ⟨fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact isIntegral_algebraMap⟩
  have hint : ∀ z : K, IsIntegral Γ(S, U) z ↔ IsIntegral A z :=
    fun z => ⟨IsIntegral.tower_top, isIntegral_trans z⟩
  have hsub : Subalgebra.toSubmodule (integralClosure Γ(S, U) K) = Submodule.span Γ(S, U) T := by
    rw [← Submodule.restrictScalars_span Γ(S, U) A hsurj T]
    ext z
    rw [Subalgebra.mem_toSubmodule, mem_integralClosure_iff, hint, Submodule.restrictScalars_mem,
      ← Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization, ← SetLike.mem_coe, hTeq]
    rfl
  have : Module.Finite Γ(S, U) (Subalgebra.toSubmodule (integralClosure Γ(S, U) K)) :=
    Module.Finite.iff_fg.mpr (hsub ▸ Submodule.fg_span hT)
  exact this

end

section
variable [QuasiSeparatedSpace S] {U : S.Opens} (hne : genericPoint S ∈ U)

theorem fromSpecFunctionField_closedPoint : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) = genericPoint S :=
  Scheme.fromSpecStalk_closedPoint

theorem fromSpecFunctionField_closedPoint_mem (hne : genericPoint S ∈ U) : fromSpecFunctionField S (IsLocalRing.closedPoint S.functionField) ∈ U := by
  rw [fromSpecFunctionField_closedPoint]; exact hne

noncomputable def sectionsPreimageIsoFunctionField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≅ S.functionField :=
  (Spec S.functionField).presheaf.mapIso
    (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecFunctionField S) (fromSpecFunctionField_closedPoint_mem hne)).symm).op ≪≫ Scheme.ΓSpecIso _

theorem sectionsPreimageIsoFunctionField_fromSpecFunctionField_app (a : Γ(S, U)) : (sectionsPreimageIsoFunctionField hne).hom.hom (((fromSpecFunctionField S).app U).hom a) = (S.presheaf.germ U _ hne).hom a := by
  have h := Scheme.germ_stalkClosedPointTo (fromSpecFunctionField S) U (fromSpecFunctionField_closedPoint_mem hne)
  have h2 := congrArg (fun φ => φ.hom a) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  erw [← h2]
  unfold fromSpecFunctionField
  rw [Scheme.stalkClosedPointTo_fromSpecStalk]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply]

noncomputable def sectionsPreimageEquivField : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃+* K :=
  (sectionsPreimageIsoFunctionField hne).commRingCatIsoToRingEquiv.trans (RingEquiv.ofBijective M.φ M.bij)

theorem sectionsPreimageEquivField_apply (w : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) : sectionsPreimageEquivField M hne w = M.φ ((sectionsPreimageIsoFunctionField hne).hom.hom w) := rfl

theorem sectionsPreimageEquivField_fromSpecFunctionField_app (a : Γ(S, U)) : sectionsPreimageEquivField M hne (((fromSpecFunctionField S).app U).hom a) = sectionsToField M hne a := by
  rw [sectionsPreimageEquivField_apply]
  exact congrArg M.φ (sectionsPreimageIsoFunctionField_fromSpecFunctionField_app hne a)

theorem normalizationMap_app_finite (M : FunctionFieldModel S k K) (hne : genericPoint S ∈ U) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) (hU : IsAffineOpen U) : ((normalizationMap S).app U).hom.Finite := by
  letI := ((fromSpecFunctionField S).app U).hom.toAlgebra
  letI := (sectionsToField M hne).toAlgebra
  let e : Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] K :=
    AlgEquiv.ofRingEquiv (f := sectionsPreimageEquivField M hne) (fun a => sectionsPreimageEquivField_fromSpecFunctionField_app M hne a)
  have := module_finite_of_normalizationFinite M hne hNF hU
  have : Module.Finite Γ(S, U) (integralClosure Γ(S, U) Γ(Spec S.functionField, fromSpecFunctionField S ⁻¹ᵁ U)) :=
    Module.Finite.equiv e.mapIntegralClosure.symm.toLinearEquiv
  rw [Scheme.Hom.fromNormalization_app (fromSpecFunctionField S) hU, CommRingCat.hom_comp]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ fun y =>
    ⟨((fromSpecFunctionField S).normalizationObjIso hU).hom.hom y, by simp⟩) (RingHom.finite_algebraMap.mpr this)

end

theorem isFinite_normalizationMap [QuasiSeparatedSpace S] (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k) : IsFinite (normalizationMap S) := by
  refine IsFinite.mk fun U hU => ?_
  by_cases hne : genericPoint S ∈ U
  · exact normalizationMap_app_finite M hne hNF hU
  · have hU0 : U = ⊥ := eq_bot_iff.2 fun x hx => (hne (genericPoint_mem_of_mem hx)).elim
    subst hU0
    have : Subsingleton Γ(normalization S, normalizationMap S ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(normalization S, ⊥))
    letI := ((normalizationMap S).app ⊥).hom.toAlgebra
    exact ⟨⟨∅, by ext z; rw [Subsingleton.elim z 0]; exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.zero_mem _⟩⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

end FiniteNormalizationMap

section StalkSubalgebraFractions

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_mul_germ_eq_germ {W : S.Opens} (hW : IsAffineOpen W) {x : S} (hx : x ∈ W) (a : S.presheaf.stalk x) :
    ∃ b t : Γ(S, W), IsUnit ((S.presheaf.germ W x hx).hom t) ∧
      a * (S.presheaf.germ W x hx).hom t = (S.presheaf.germ W x hx).hom b := by
  let _ : Algebra Γ(S, W) (S.presheaf.stalk x) := (S.presheaf.germ W x hx).hom.toAlgebra
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨b, t⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a
  refine ⟨b, t, IsLocalization.map_units (S.presheaf.stalk x) t, ?_⟩
  exact IsLocalization.mk'_spec (S.presheaf.stalk x) b t

theorem isFractionSubalgebra_stalkSubalgebra (x : S) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsFractionSubalgebra (M.stalkSubalgebra x) := by
  intro y
  obtain ⟨z, rfl⟩ := M.bij.2 y
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S.presheaf.stalk x) z
  have hb0 : algebraMap (S.presheaf.stalk x) S.functionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e : ∀ c : S.presheaf.stalk x,
      M.φ (algebraMap (S.presheaf.stalk x) S.functionField c) = stalkToField M x c := fun _ => rfl
  refine ⟨stalkToField M x a, stalkToField_mem_stalkSubalgebra M a, stalkToField M x b, stalkToField_mem_stalkSubalgebra M b, ?_, ?_⟩
  · rw [← e]
    exact fun h => hb0 (M.bij.1 (h.trans (map_zero M.φ).symm))
  · rw [map_div₀, e, e]

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

end StalkSubalgebraFractions

section NormalizationIntegralElements

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

theorem mem_normalization_of_isIntegral (A : Subalgebra k K) (x : K) (hx : IsIntegral (GlobalPresentations.normalization A) x) :
    x ∈ GlobalPresentations.normalization A := by
  refine Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 ?_
  letI : Algebra A (GlobalPresentations.normalization A) :=
    (Subalgebra.inclusion fun y hy => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2
      (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))).toRingHom.toAlgebra
  haveI : IsScalarTower A (GlobalPresentations.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (GlobalPresentations.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K) Subtype.val_injective).1
      (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 y.2)⟩
  exact isIntegral_trans x hx

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (h : R' ∈ GlobalPresentations.spec R)
    (hd : GlobalPresentations.Dominates R' R) : R' = R := by
  refine le_antisymm (fun y hy => ?_) hd.1
  obtain ⟨-, -, hy'⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 h
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hy' y hy
  have hbR : IsUnitIn R b := by
    by_contra hn
    exact (hd.2 ⟨hb, hn⟩).2 hu
  rw [div_eq_mul_inv]
  exact mul_mem ha hbR.2.2

theorem mem_of_isIntegral_of_isIntegrallyClosed {R : Subalgebra k K} (hF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsFractionSubalgebra R) (h : IsIntegrallyClosed R)
    (x : K) (hx : IsIntegral R x) : x ∈ R := by
  haveI := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hF
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hx
  exact y.2

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels

end NormalizationIntegralElements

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
