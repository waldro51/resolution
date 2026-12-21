import Desingularization.LogResolution.FunctionFieldModels.SchemeCharts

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

noncomputable def sectionsToChart (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* chart M U h :=
  (sectionsToField M U h).codRestrict (chart M U h) (fun a => (mem_chart M).2 ⟨a, rfl⟩)

theorem exists_stalkImage_eq_of_mem_spec_chart (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U)
    (R : Subalgebra k K) (hR : R ∈ Desingularization.LogRegularModels.spec (chart M U h)) : ∃ x, x ∈ U ∧ R = M.stalkImage x := by
  obtain ⟨p, hp, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨p.comap (sectionsToChart M U h), Ideal.comap_isPrime _ _⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨hmem, hiff⟩ := stalkImage_mem_spec_and_isUnitIn_iff_not_mem M hB U (hU.fromSpec y) hy y.asIdeal (hU.isLocalization_stalk' y hy)
  refine ⟨hU.fromSpec y, hy, ?_⟩
  have hle : chart M U h ≤ M.stalkImage (hU.fromSpec y) := chart_le_stalkImage M U _ hy
  obtain ⟨p', hp', hiff', heq, -⟩ := hB.atPrime hle hmem
  rw [heq]
  congr 1
  ext a
  obtain ⟨b, rfl⟩ : ∃ b, sectionsToChart M U h b = a := by
    obtain ⟨b, hb⟩ := (mem_chart M).1 a.2
    exact ⟨b, Subtype.ext hb⟩
  rw [hiff']
  have := hiff b
  change _ ↔ ¬ Desingularization.LogRegularModels.IsUnitIn _ (sectionsToField M U h b)
  rw [this, not_not]
  exact Iff.rfl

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
