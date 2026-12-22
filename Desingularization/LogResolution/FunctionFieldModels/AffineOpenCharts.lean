module

public import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms

@[expose] public section

section StalkImages

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

namespace VarietyCharts

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem stalkToFunctionField_injective (x : S) : Function.Injective (stalkToFunctionField x).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hxU, a, rfl⟩ := S.presheaf.exists_germ_eq t
  have hg : ((S.presheaf.germ U x hxU) ≫ stalkToFunctionField x).hom a = 0 := by
    simpa using ht
  rw [stalkToFunctionField, TopCat.Presheaf.germ_stalkSpecializes] at hg
  have ha : a = 0 := germ_injective_of_isIntegral S (genericPoint S) _ (hg.trans (map_zero _).symm)
  simp [ha]

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) =
      (S.presheaf.germ U (genericPoint S) (((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr
        ⟨x, trivial, hx⟩)).hom a := by
  rw [stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) :=
  M.bij.1.comp (stalkToFunctionField_injective x)

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ (stalkToField M x).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.germ ⊤ x (show x ∈ (⊤ : S.Opens) from trivial)).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x ⊤ _ _)

noncomputable def stalkRange (x : S) : Subalgebra k K :=
  { (stalkToField M x).range with algebraMap_mem' := algebraMap_mem_range_stalkToField M x }

theorem stalkImage_eq_stalkRange (x : S) : M.stalkImage x = stalkRange M x := by
  rw [FunctionFieldModel.stalkImage]
  have : (Set.range fun a : S.presheaf.stalk x => M.φ ((stalkToFunctionField x).hom a)) = (stalkRange M x : Set K) := by
    ext y; simp [stalkRange, stalkToField]
  rw [this, Algebra.adjoin_eq]

noncomputable def stalkEquivStalkImage (x : S) : S.presheaf.stalk x ≃+* M.stalkImage x :=
  (RingEquiv.ofBijective ((stalkToField M x).codRestrict (M.stalkImage x) (fun a => by
      rw [stalkImage_eq_stalkRange]; exact ⟨a, rfl⟩))
    ⟨fun a b h => stalkToField_injective M x (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [stalkImage_eq_stalkRange] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, rfl⟩⟩)

end VarietyCharts

theorem isRegularAndNormalIffStalkImage (k : Type u) [Field k] : IsRegularAndNormalIffStalkImage k := by
  intro K _ _ S _ M x
  let e := VarietyCharts.stalkEquivStalkImage M x
  refine ⟨⟨fun h => IsRegularLocalRing.of_ringEquiv e, fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩,
    ⟨fun h => h.of_equiv e, fun h => h.of_equiv e.symm⟩⟩
end Desingularization.LogResolution.SchemeModels

end StalkImages

section SchemeCharts

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem_of_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

noncomputable def sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) h).hom

theorem stalkToField_germ (U : S.Opens) (x : S) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem_of_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x U hx a)

theorem sectionsToField_injective (U : S.Opens) (h : genericPoint S ∈ U) : Function.Injective (sectionsToField M U h) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ h)

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : algebraMap k K c ∈ (sectionsToField M U h).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [sectionsToField, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

noncomputable def chart (U : S.Opens) (h : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U h).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U h }

theorem mem_chart {U : S.Opens} {h : genericPoint S ∈ U} {z : K} : z ∈ chart M U h ↔ ∃ a, sectionsToField M U h a = z := Iff.rfl

theorem mem_stalkImage {x : S} {z : K} : z ∈ M.stalkImage x ↔ ∃ t, stalkToField M x t = z := by
  rw [stalkImage_eq_stalkRange]; exact Iff.rfl

theorem isUnitIn_stalkToField_iff (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (x : S) (t : S.presheaf.stalk x) :
    Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := hB.isU_iff (R := M.stalkImage x) (stalkEquivStalkImage M x t)
  have h2 : ((stalkEquivStalkImage M x t : M.stalkImage x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquivStalkImage M x) t

instance instIsLocalRingStalkImage (x : S) : IsLocalRing (M.stalkImage x) :=
  (stalkEquivStalkImage M x).isLocalRing

theorem chart_le_stalkImage (U : S.Opens) (x : S) (hx : x ∈ U) : chart M U (genericPoint_mem_of_mem hx) ≤ M.stalkImage x := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_chart M).1 hz
  exact (mem_stalkImage M).2 ⟨_, stalkToField_germ M U x hx a⟩

theorem stalkImage_mem_spec_and_isUnitIn_iff_not_mem (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (U : S.Opens) (x : S) (hx : x ∈ U) (P : Ideal Γ(S, U)) [P.IsPrime]
    (hL : @IsLocalization.AtPrime _ _ (S.presheaf.stalk x) _
      (S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩) P _) :
    M.stalkImage x ∈ Desingularization.LogRegularModels.spec (chart M U (genericPoint_mem_of_mem hx)) ∧ ∀ a, Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) (sectionsToField M U (genericPoint_mem_of_mem hx) a) ↔ a ∉ P := by
  let _ := S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩
  have hU : ∀ a, Desingularization.LogRegularModels.IsUnitIn (M.stalkImage x) (sectionsToField M U (genericPoint_mem_of_mem hx) a) ↔ a ∉ P := by
    intro a
    rw [← stalkToField_germ M U x hx a, isUnitIn_stalkToField_iff M hB]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S := S.presheaf.stalk x) P a)
  refine ⟨hB.spec_iff.2 ⟨hB.loc_iff.2 inferInstance, chart_le_stalkImage M U x hx, ?_⟩, hU⟩
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_stalkImage M).1 hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl t
  have hsU := (hU s).2 s.2
  refine ⟨sectionsToField M U (genericPoint_mem_of_mem hx) a, (mem_chart M).2 ⟨a, rfl⟩, sectionsToField M U (genericPoint_mem_of_mem hx) s, (mem_chart M).2 ⟨s, rfl⟩, hsU, ?_⟩
  have hne : sectionsToField M U (genericPoint_mem_of_mem hx) s ≠ 0 := hsU.2.1
  rw [eq_div_iff hne, ← hs, ← stalkToField_germ, ← stalkToField_germ, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec _ a s
end VarietyCharts
end Desingularization.LogResolution.SchemeModels

end SchemeCharts

section ChartSpectrum

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkImage_mem_spec_chart (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) {U : S.Opens} (hU : IsAffineOpen U) (x : S) (hx : x ∈ U) :
    M.stalkImage x ∈ Desingularization.LogRegularModels.spec (chart M U (genericPoint_mem_of_mem hx)) :=
  (stalkImage_mem_spec_and_isUnitIn_iff_not_mem M hB U x hx (hU.primeIdealOf ⟨x, hx⟩).asIdeal (hU.isLocalization_stalk ⟨x, hx⟩)).1

theorem generatesField_chart {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.BirationalAlgebra.GeneratesField (chart M U h) := by
  have : Nonempty U := ⟨⟨_, h⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  intro z
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨sectionsToField M U h a, (mem_chart M).2 ⟨a, rfl⟩, sectionsToField M U h b, (mem_chart M).2 ⟨b, rfl⟩,
    fun h0 => hb0 (sectionsToField_injective M U h (h0.trans (map_zero _).symm)), ?_⟩
  rw [← e, map_div₀]
  rfl

end VarietyCharts
end Desingularization.LogResolution.SchemeModels

end ChartSpectrum

section AffineOpenCharts

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_stalkImage {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.stalkImage x) K := by
  have hF := generatesField_chart M hU (genericPoint_mem_of_mem hx)
  have hle := chart_le_stalkImage M U x hx
  have : FaithfulSMul (M.stalkImage x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.stalkImage x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

noncomputable def baseFieldToSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_baseFieldToSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (baseFieldToSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [baseFieldToSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem chart_fg {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chart M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseFieldToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseFieldToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseFieldToSections M U h }
  have hA : chart M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenNbhd (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenNbhd (x : S) : IsAffineOpen (affineOpenNbhd x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenNbhd (x : S) : x ∈ affineOpenNbhd x := (exists_isAffineOpen_mem x).choose_spec.2
end VarietyCharts
end Desingularization.LogResolution.SchemeModels

end AffineOpenCharts
