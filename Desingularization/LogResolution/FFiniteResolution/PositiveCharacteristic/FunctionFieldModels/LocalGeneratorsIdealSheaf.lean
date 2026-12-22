module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraRegularity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ValuationRingDomination
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SeparatedValuativeCriterion

@[expose] public section

section ChartsOfVariety

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

noncomputable def sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) h).hom

theorem stalkToField_germ (U : S.Opens) (x : S) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem hx) a := by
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

theorem mem_stalkSubalgebra {x : S} {z : K} : z ∈ M.stalkSubalgebra x ↔ ∃ t, stalkToField M x t = z := by
  rw [stalkSubalgebra_eq_stalkImage]; exact Iff.rfl

theorem isUnitIn_stalkToField_iff (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (x : S) (t : S.presheaf.stalk x) :
    IsUnitIn (M.stalkSubalgebra x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := hB.isU_iff (R := M.stalkSubalgebra x) (stalkEquiv M x t)
  have h2 : ((stalkEquiv M x t : M.stalkSubalgebra x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquiv M x) t

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  (stalkEquiv M x).isLocalRing

theorem chart_le_stalkSubalgebra (U : S.Opens) (x : S) (hx : x ∈ U) : chart M U (genericPoint_mem hx) ≤ M.stalkSubalgebra x := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_chart M).1 hz
  exact (mem_stalkSubalgebra M).2 ⟨_, stalkToField_germ M U x hx a⟩

theorem stalkSubalgebra_mem_spec_and_isUnitIn_iff (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (U : S.Opens) (x : S) (hx : x ∈ U) (P : Ideal Γ(S, U)) [P.IsPrime]
    (hL : @IsLocalization.AtPrime _ _ (S.presheaf.stalk x) _
      (S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩) P _) :
    M.stalkSubalgebra x ∈ spec (chart M U (genericPoint_mem hx)) ∧ ∀ a, IsUnitIn (M.stalkSubalgebra x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
  let _ := S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩
  have hU : ∀ a, IsUnitIn (M.stalkSubalgebra x) (sectionsToField M U (genericPoint_mem hx) a) ↔ a ∉ P := by
    intro a
    rw [← stalkToField_germ M U x hx a, isUnitIn_stalkToField_iff M hB]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S := S.presheaf.stalk x) P a)
  refine ⟨hB.spec_iff.2 ⟨hB.loc_iff.2 inferInstance, chart_le_stalkSubalgebra M U x hx, ?_⟩, hU⟩
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_stalkSubalgebra M).1 hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl t
  have hsU := (hU s).2 s.2
  refine ⟨sectionsToField M U (genericPoint_mem hx) a, (mem_chart M).2 ⟨a, rfl⟩, sectionsToField M U (genericPoint_mem hx) s, (mem_chart M).2 ⟨s, rfl⟩, hsU, ?_⟩
  have hne : sectionsToField M U (genericPoint_mem hx) s ≠ 0 := hsU.2.1
  rw [eq_div_iff hne, ← hs, ← stalkToField_germ, ← stalkToField_germ, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec _ a s
end VarietyCharts
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end ChartsOfVariety

section ChartSpectrum

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkSubalgebra_mem_spec_chart (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) {U : S.Opens} (hU : IsAffineOpen U) (x : S) (hx : x ∈ U) :
    M.stalkSubalgebra x ∈ spec (chart M U (genericPoint_mem hx)) :=
  (stalkSubalgebra_mem_spec_and_isUnitIn_iff M hB U x hx (hU.primeIdealOf ⟨x, hx⟩).asIdeal (hU.isLocalization_stalk ⟨x, hx⟩)).1

noncomputable def sectionsToChart (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* chart M U h :=
  (sectionsToField M U h).codRestrict (chart M U h) (fun a => (mem_chart M).2 ⟨a, rfl⟩)

theorem exists_eq_stalkSubalgebra_of_mem_spec_chart (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U)
    (R : Subalgebra k K) (hR : R ∈ spec (chart M U h)) : ∃ x, x ∈ U ∧ R = M.stalkSubalgebra x := by
  obtain ⟨p, hp, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨p.comap (sectionsToChart M U h), Ideal.comap_isPrime _ _⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨hmem, hiff⟩ := stalkSubalgebra_mem_spec_and_isUnitIn_iff M hB U (hU.fromSpec y) hy y.asIdeal (hU.isLocalization_stalk' y hy)
  refine ⟨hU.fromSpec y, hy, ?_⟩
  have hle : chart M U h ≤ M.stalkSubalgebra (hU.fromSpec y) := chart_le_stalkSubalgebra M U _ hy
  obtain ⟨p', hp', hiff', heq, -⟩ := hB.atPrime hle hmem
  rw [heq]
  congr 1
  ext a
  obtain ⟨b, rfl⟩ : ∃ b, sectionsToChart M U h b = a := by
    obtain ⟨b, hb⟩ := (mem_chart M).1 a.2
    exact ⟨b, Subtype.ext hb⟩
  rw [hiff']
  have := hiff b
  change _ ↔ ¬ IsUnitIn _ (sectionsToField M U h b)
  rw [this, not_not]
  exact Iff.rfl

theorem isFractionSubalgebra_chart {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsFractionSubalgebra (chart M U h) := by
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
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end ChartSpectrum

section IntegrallyClosedStalksVariety

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem isFractionRing_stalkSubalgebra {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.stalkSubalgebra x) K := by
  have hF := isFractionSubalgebra_chart M hU (genericPoint_mem hx)
  have hle := chart_le_stalkSubalgebra M U x hx
  have : FaithfulSMul (M.stalkSubalgebra x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.stalkSubalgebra x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_chart_of_isIntegral (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hN : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (chart M U h) z) : z ∈ chart M U h := by
  rw [hB.mem_local]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_eq_stalkSubalgebra_of_mem_spec_chart M hB hU h R hR
  have hle : chart M U h ≤ M.stalkSubalgebra x := chart_le_stalkSubalgebra M U x hx
  have hz' : IsIntegral (M.stalkSubalgebra x) z :=
    hB.normal_val.2 (fun O hO hO' => hB.normal_val.1 hz O hO (hle.trans hO'))
  have := isFractionRing_stalkSubalgebra M hU hx
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.stalkSubalgebra x) (K := K)).1 hz'
  rw [← hw]
  exact w.2

noncomputable def algebraMapSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_algebraMapSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (algebraMapSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [algebraMapSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem chart_fg {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (chart M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (algebraMapSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (algebraMapSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_algebraMapSections M U h }
  have hA : chart M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isAffineChart_chart (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hN : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (chart M U h) :=
  ⟨chart_fg M hU h, isFractionSubalgebra_chart M hU h, mem_chart_of_isIntegral M hB hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

noncomputable def affineOpenAround (x : S) : S.Opens := (exists_isAffineOpen_mem x).choose
theorem isAffineOpen_affineOpenAround (x : S) : IsAffineOpen (affineOpenAround x) := (exists_isAffineOpen_mem x).choose_spec.1
theorem mem_affineOpenAround (x : S) : x ∈ affineOpenAround x := (exists_isAffineOpen_mem x).choose_spec.2
end VarietyCharts

theorem isVarietyOfIntegrallyClosedStalks (k : Type u) [Field k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) : IsVarietyOfIntegrallyClosedStalks k := by
  intro K _ _ S _ M hN
  have := M.qc
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace M.s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => ((VarietyCharts.affineOpenAround x : S.Opens) : Set S))
    (fun x => (VarietyCharts.affineOpenAround x).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, VarietyCharts.mem_affineOpenAround y⟩)
  refine ⟨⟨(fun x => VarietyCharts.chart M (VarietyCharts.affineOpenAround x) (VarietyCharts.genericPoint_mem (VarietyCharts.mem_affineOpenAround x))) '' (t : Set S),
    t.finite_toSet.image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨_, i, hi, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact VarietyCharts.isAffineChart_chart M hB hN (VarietyCharts.isAffineOpen_affineOpenAround x) _
  · ext R
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      exact Set.mem_iUnion₂.2 ⟨_, ⟨i, hi, rfl⟩, VarietyCharts.stalkSubalgebra_mem_spec_chart M hB (VarietyCharts.isAffineOpen_affineOpenAround i) y hyi⟩
    · intro hR
      obtain ⟨_, ⟨i, hi, rfl⟩, hR⟩ := Set.mem_iUnion₂.1 hR
      obtain ⟨y, -, rfl⟩ := VarietyCharts.exists_eq_stalkSubalgebra_of_mem_spec_chart M hB (VarietyCharts.isAffineOpen_affineOpenAround i) _ R hR
      exact ⟨y, rfl⟩
  · rintro R ⟨x, rfl⟩ R' ⟨y, rfl⟩ O hO h1 h2
    rw [eq_of_valuationRing_dominates k K S M x y O hO h1 h2]
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end IntegrallyClosedStalksVariety

section SpanInSubalgebra

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {X : Set K} {z : K} (hz : z ∈ X) : z ∈ spanIn R X :=
  Submodule.subset_span hz

theorem mul_mem_spanIn {R : Subalgebra k K} {X : Set K} {r z : K} (hr : r ∈ R) (hz : z ∈ spanIn R X) :
    r * z ∈ spanIn R X :=
  Submodule.smul_mem (Submodule.span R X) (⟨r, hr⟩ : R) hz

theorem add_mem_spanIn {R : Subalgebra k K} {X : Set K} {y z : K} (hy : y ∈ spanIn R X)
    (hz : z ∈ spanIn R X) : y + z ∈ spanIn R X :=
  Submodule.add_mem (Submodule.span R X) hy hz

theorem zero_mem_spanIn {R : Subalgebra k K} {X : Set K} : (0 : K) ∈ spanIn R X :=
  Submodule.zero_mem (Submodule.span R X)

theorem spanIn_subset_of_subset {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : spanIn R X ⊆ spanIn R Y :=
  Submodule.span_le.2 h

theorem spanIn_mono_subalgebra {B R : Subalgebra k K} {X : Set K} (h : B ≤ R) : spanIn B X ⊆ spanIn R X := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact mem_spanIn_of_mem hx
  | zero => exact zero_mem_spanIn
  | add x y _ _ hx hy => exact add_mem_spanIn hx hy
  | smul r x _ hx => exact mul_mem_spanIn (h r.2) hx
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_affineOpens_mem_le {U : S.Opens} {x : S} (hx : x ∈ U) : ∃ W : S.affineOpens, x ∈ (W : S.Opens) ∧ (W : S.Opens) ≤ U := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨⟨W, hW⟩, hxW, hWU⟩

theorem ideal_ne_bot (I : S.IdealSheafData) (hI : I ≠ ⊥) (V : S.affineOpens) (hV : genericPoint S ∈ (V : S.Opens)) :
    I.ideal V ≠ ⊥ := by
  intro h0
  apply hI
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  change I.ideal U = ⊥
  by_cases hU : genericPoint S ∈ (U : S.Opens)
  · obtain ⟨W, hW, hWle⟩ := exists_affineOpens_mem_le (U := (U : S.Opens) ⊓ (V : S.Opens)) ⟨hU, hV⟩
    have hWU : W ≤ U := fun z hz => (hWle hz).1
    have hWV : W ≤ V := fun z hz => (hWle hz).2
    have hW0 : I.ideal W = ⊥ := by rw [← I.map_ideal hWV, h0, Ideal.map_bot]
    rw [eq_bot_iff]
    intro a ha
    have hWU' : (W : S.Opens) ≤ (U : S.Opens) := hWU
    have h1 : (S.presheaf.map (homOfLE hWU').op).hom a = 0 := by
      have := I.ideal_le_comap_ideal hWU ha
      rw [Ideal.mem_comap, hW0, Ideal.mem_bot] at this
      exact this
    have h2 : (S.presheaf.germ (U : S.Opens) (genericPoint S) hU).hom a = 0 := by
      have := congrArg (S.presheaf.germ (W : S.Opens) (genericPoint S) hW).hom h1
      rw [map_zero] at this
      erw [TopCat.Presheaf.germ_res_apply] at this
      exact this
    rw [Ideal.mem_bot]
    exact germ_injective_of_isIntegral S _ hU (h2.trans (map_zero _).symm)
  · have hUV : U ≤ V := by
      intro z hz
      exact absurd (genericPoint_mem (U := (U : S.Opens)) hz) hU
    rw [← I.map_ideal hUV, h0, Ideal.map_bot]

theorem stalkToField_germ_mem_spanIn (I : S.IdealSheafData) (U V : S.affineOpens) (y : S) (hyU : y ∈ (U : S.Opens))
    (hyV : y ∈ (V : S.Opens)) (a : Γ(S, U)) (ha : a ∈ I.ideal U) :
    stalkToField M y ((S.presheaf.germ (U : S.Opens) y hyU).hom a) ∈
      spanIn (M.stalkSubalgebra y) (sectionsToField M V (genericPoint_mem hyV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  obtain ⟨W, hW, hWle⟩ := exists_affineOpens_mem_le (U := (U : S.Opens) ⊓ (V : S.Opens)) ⟨hyU, hyV⟩
  have hWU : W ≤ U := fun z hz => (hWle hz).1
  have hWV : W ≤ V := fun z hz => (hWle hz).2
  have hWU' : (W : S.Opens) ≤ (U : S.Opens) := hWU
  have h1 : (S.presheaf.map (homOfLE hWU').op).hom a ∈ I.ideal W := I.ideal_le_comap_ideal hWU ha
  rw [← I.map_ideal hWV] at h1
  have e : (S.presheaf.germ (U : S.Opens) y hyU).hom a =
      (S.presheaf.germ (W : S.Opens) y hW).hom ((S.presheaf.map (homOfLE hWU').op).hom a) := by
    erw [TopCat.Presheaf.germ_res_apply]
  rw [e]
  generalize (S.presheaf.map (homOfLE hWU').op).hom a = b at h1
  rw [Ideal.map, Ideal.span] at h1
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have e2 : (S.presheaf.germ (W : S.Opens) y hW).hom ((S.presheaf.map (homOfLE hWV).op).hom c) =
        (S.presheaf.germ (V : S.Opens) y hyV).hom c := by
      erw [TopCat.Presheaf.germ_res_apply]
    rw [e2, stalkToField_germ]
    exact mem_spanIn_of_mem ⟨c, hc, rfl⟩
  | zero => rw [map_zero, map_zero]; exact zero_mem_spanIn
  | add x z _ _ hx hz => rw [map_add, map_add]; exact add_mem_spanIn hx hz
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    exact mul_mem_spanIn ((mem_stalkSubalgebra M).2 ⟨_, rfl⟩) hx
end VarietyCharts
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end SpanInSubalgebra

section LocalGeneratorsIdealSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace VarietyCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem idealOfSheaf_stalkSubalgebra (I : S.IdealSheafData) (V : S.affineOpens) (y : S) (hyV : y ∈ (V : S.Opens)) :
    M.idealOfSheaf I (M.stalkSubalgebra y) = spanIn (M.stalkSubalgebra y) (sectionsToField M V (genericPoint_mem hyV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  ext f
  constructor
  · rintro ⟨x, hx, hf⟩
    obtain rfl := stalkSubalgebra_injective M hx
    refine spanIn_subset_of_subset ?_ hf
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨U, hU, a, ha, rfl⟩ := hz
    exact stalkToField_germ_mem_spanIn M I U V x hU hyV a ha
  · intro hf
    refine ⟨y, rfl, ?_⟩
    refine spanIn_subset_of_subset ?_ hf
    rintro z ⟨c, hc, rfl⟩
    apply mem_spanIn_of_mem
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨V, hyV, c, hc, stalkToField_germ M V y hyV c⟩

theorem isIntegrallyClosed_stalkSubalgebra_of_isNormalSeparatedVariety (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hW : IsNormalSeparatedVariety M.space) (x : S) : IsIntegrallyClosed (M.stalkSubalgebra x) := by
  obtain ⟨⟨s, -, -, hs, heq⟩, -⟩ := hW
  have hx : M.stalkSubalgebra x ∈ M.space := ⟨x, rfl⟩
  rw [heq] at hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.1 hx
  exact (hB.pt ⟨C, hs C hC, hxC⟩).2.2.2.2.2.1

theorem eq_inv_pow_mul_pow_mul {f : K} (hf : f ≠ 0) (n : ℕ) (t : K) : t = (f⁻¹) ^ n * (f ^ n * t) := by
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf, one_pow, one_mul]

theorem exists_finite_local_generators_idealOfSheaf (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hW : IsNormalSeparatedVariety M.space) (I : S.IdealSheafData) {C : Subalgebra k K}
    (hC : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart C) (hCW : spec C ⊆ M.space) (R : Subalgebra k K) (hR : R ∈ spec C) :
    ∃ f ∈ C, IsUnitIn R f ∧ ∃ T : Set K, T.Finite ∧ T ⊆ C ∧
      ∀ R' ∈ spec C, IsUnitIn R' f → M.idealOfSheaf I R' = spanIn R' T := by
  obtain ⟨x, rfl⟩ := hCW hR
  let V : S.affineOpens := ⟨affineOpenAround x, isAffineOpen_affineOpenAround x⟩
  have hxV : x ∈ (V : S.Opens) := mem_affineOpenAround x
  have hN := isIntegrallyClosed_stalkSubalgebra_of_isNormalSeparatedVariety M hB hW
  have hBc := isAffineChart_chart M hB hN (isAffineOpen_affineOpenAround x) (genericPoint_mem hxV)
  obtain ⟨f, hfC, g, hgB, hfR, hgR, heq⟩ :=
    hB.refine hC hBc hR (stalkSubalgebra_mem_spec_chart M hB (isAffineOpen_affineOpenAround x) x hxV)
  have hf0 : f ≠ 0 := hfR.2.1
  have hg0 : g ≠ 0 := hgR.2.1
  have hNB := (hB.chart hBc).1
  have hsubB : sectionsToField M V (genericPoint_mem hxV) '' (I.ideal V : Set Γ(S, (V : S.Opens))) ⊆ chart M (affineOpenAround x) (genericPoint_mem hxV) := by
    rintro _ ⟨c, -, rfl⟩
    exact (mem_chart M).2 ⟨c, rfl⟩
  obtain ⟨G0, hG0, hG0f, hG0span⟩ := hB.fin_span hNB hsubB
  have hex : ∀ t ∈ G0, ∃ n : ℕ, f ^ n * t ∈ C := fun t ht => by
    have : t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway C f := by
      rw [heq]; exact Algebra.subset_adjoin (Or.inl (hsubB (hG0 ht)))
    exact (hB.mem_away hfC hf0).1 this
  choose! n hn using hex
  refine ⟨f, hfC, hfR, (fun t => f ^ n t * t) '' G0, hG0f.image _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hn t ht
  · intro R' hR' hfR'
    have h1 : R' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway C f) := by
      rw [(hB.away_chart hC hfC hf0).2]; exact ⟨hR', hfR'⟩
    rw [heq, (hB.away_chart hBc hgB hg0).2] at h1
    obtain ⟨y, hyV, rfl⟩ := exists_eq_stalkSubalgebra_of_mem_spec_chart M hB (isAffineOpen_affineOpenAround x) _ _ h1.1
    rw [idealOfSheaf_stalkSubalgebra M I V y hyV]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset
      intro z hz
      have hz1 : z ∈ spanIn (chart M (affineOpenAround x) (genericPoint_mem hxV)) G0 := by
        rw [hG0span]; exact mem_spanIn_of_mem hz
      have hz2 := spanIn_mono_subalgebra (chart_le_stalkSubalgebra M (affineOpenAround x) y hyV) hz1
      refine spanIn_subset_of_subset ?_ hz2
      intro t ht
      rw [eq_inv_pow_mul_pow_mul hf0 (n t) t]
      exact mul_mem_spanIn (pow_mem hfR'.2.2 _) (mem_spanIn_of_mem ⟨t, ht, rfl⟩)
    · apply spanIn_subset_of_subset
      rintro _ ⟨t, ht, rfl⟩
      exact mul_mem_spanIn (pow_mem hfR'.1 _) (mem_spanIn_of_mem (hG0 ht))
end VarietyCharts
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end LocalGeneratorsIdealSheaf
