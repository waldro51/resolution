module

public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalNormalCrossingsDivisor
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.ToricResolutionTwoBlowups
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularBlowupOfNormalization
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogRegularModelContainingSncPoints
public import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFiniteEquivalences

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

open Desingularization.LogResolution.LocallyPrincipalBlowup
open GlobalPresentations BirationalSubalgebras FunctionFieldModels

universe u

/-- An integral log resolution with a prescribed lower bound on the center as a closed
subscheme. The extra ideal will cut out the overlaps with the other components. -/
def IntegralLogResolution (k : Type u) [Field k] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∀ D : Set X, IsClosed D → D ≠ Set.univ →
    (∀ x, ¬ IsRegularLocalRing (X.presheaf.stalk x) → x ∈ D) →
    ∀ e : X.IdealSheafData, (e.support : Set X) ⊆ D →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ a ≤ e ∧ (a.support : Set X) ⊆ D ∧
      (∀ w, StrictLogResolution.IsSimpleNormalCrossingsAt W (π.base ⁻¹' D) w) ∧
      ∀ x, StrictLogResolution.IsSimpleNormalCrossingsAt X D x → x ∈ effectiveCartierLocus a

theorem integralLogResolution_of_relativeResolution (k : Type u) [Field k]
    [Desingularization.LogResolution.FFiniteCharPos k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hE : ∀ n, BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) :
    IntegralLogResolution k := by
  intro X f _ _ _ _ D hD hDne hsing e he
  obtain ⟨n, hn⟩ := ReductionToToricResolution.TopologicalKrullDimension.exists_topologicalKrullDim_le_of_quasiCompact f
  let _ : Algebra k X.functionField := (InitialFrames.baseFieldToFunctionField f).toAlgebra
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let M₀ := InitialFrames.modelOfStructureMorphism f
  let Z : Closeds X := ⟨D, hD⟩
  let I₀ := Scheme.IdealSheafData.vanishingIdeal Z
  have hs : (I₀.support : Set X) = D := Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hnr : ∀ x, ¬ IsRegularLocalRing (X.presheaf.stalk x) → x ∈ I₀.support := by
    intro x hx
    rw [← SetLike.mem_coe, hs]
    exact hsing x hx
  have hgen : genericPoint X ∉ I₀.support := by
    rw [← SetLike.mem_coe, hs]
    intro h
    exact hDne (Set.eq_univ_of_forall fun z =>
      ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_closed hD h)
  have hSK := existsSncBlowupContainingSncPoints_of_toricResolution k n
    (existsLogRegularModelContainingSncPoints_of_hasRelativeResolution k p n hE)
    (StructuralProperties.normalizedBlowupIsVariety k) (StructuralProperties.globalToricResolution k)
  obtain ⟨J, hV, hJ, hsnc, hPr, hone, hkeep⟩ :=
    existsSncBlowupOfNormalization k n hSK X.functionField X M₀ (StructuralProperties.normalizationFinite k) I₀ (InitialFrames.trdeg_functionField_le_of_topologicalKrullDim_le f n hn) hnr hgen
  let Gm : Set X := {x | StrictLogResolution.IsSimpleNormalCrossingsAt X D x}
  have hGm : ∀ x ∈ Gm, IsRegularLocalRing (X.presheaf.stalk x) ∧
      M₀.stalkSubalgebra x ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ (StructuralProperties.normalizationFinite k)).space J := by
    intro x hx
    obtain ⟨hp, hsn⟩ := principal_snc_of_isSimpleNormalCrossingsAt M₀ Z x hx
    exact ⟨hx.1, hkeep x hx.1 hp hsn⟩
  obtain ⟨a, W, hW, M', π, hbl, hle, hsupp, hnbl, hdom, hGsub⟩ :=
    exists_regular_blowup_into_normalizedBlowup k (NormalizedBlowupResolution.blowupChartPointIsNormalizedBlowupChartPoint k) (NormalizedBlowupResolution.conductorContainsPow k) (NormalizedBlowupResolution.blowupChartOfLocalRingDescendsToAffine k) (NormalizedBlowupResolution.powMulIntegralClosurePowEqSpanAt k)
      (NormalizedBlowupResolution.idealOfPushforwardEqSpanOnAffine_of_sectionsSpan k (NormalizedBlowupResolution.idealOfSheafEqSpanSectionsOnAffine k)) (NormalizedBlowupResolution.idealOfSheafEqSpanSectionsOnAffine k) M₀ (StructuralProperties.normalizationFinite k) I₀ e hnr hgen (by rw [hs]; exact he) J hV hJ
      hPr hone Gm hGm
  have hVn : IsNormalSeparatedVariety (normalizedBlowup (NormalizationModels.normalizationModel M₀ (StructuralProperties.normalizationFinite k)).space J) :=
    ((StructuralProperties.normalizedBlowupProperties k).var hV hJ).1
  refine ⟨a, W, π, hbl, hle, hs ▸ hsupp, fun w => ?_, fun x hx => hGsub hx⟩
  let U : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  obtain ⟨A, hA, hRA, -⟩ := ValuationCenters.exists_isAffineChart_mem_spec hVn (hnbl w)
  refine SimpleNormalCrossingsStalks.exists_regularParameters_of_isSimpleNormalCrossingsAt (BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k) M' w _ ⟨A, hA, hRA⟩ (hsnc _ (hnbl w)) (π ⁻¹ᵁ U) ?_
  intro w' h g hg hrad'
  change π.base w' ∉ D ↔ _
  rw [← hs]
  have key : π.base w' ∉ (I₀.support : Set X) ↔ (1 : X.functionField) ∈ M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra (π.base w')) :=
    ⟨fun hu => NormalizedBlowupModels.one_mem_idealOfSheaf_of_not_mem_support M₀ hu,
      fun h1 => notMemSupportOfOneMemIdeal k _ X M₀ I₀ _ h1⟩
  rw [key]
  exact SimpleNormalCrossingsStalks.one_mem_idealOfSheaf_iff_isUnitIn M₀ (modelPointIsLocal k) (modelPointDominatedUnique k) I₀ (h.map π.base.hom.continuous) M' h
    (hdom w) (hdom w') hg hrad'

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

end
