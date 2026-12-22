module

public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.ReducedLogResolution
public import Desingularization.LogResolution.FFiniteResolution.LocalUniformizationAllDegrees
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ToricRefinement
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FramesReturnOverFFiniteGround
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ValuationChartsOfStableTranslationChart
public import Desingularization.LogResolution.AdjoinedVariables.StableTranslationChartAllGrounds
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularChartInClosure

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

open LogResolution.FFiniteRings
open LogResolution.FFiniteRings.PDegree.LogRegularModels
open StrictNormalCrossings

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} := by
  intro k _ p _ _ hk X f _ _ _ _ B hsing hint
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : LogResolution.FFiniteCharPos k := FFiniteFrobeniusFinite.fFiniteCharPos_of_isFFinite k p hk
  have resolve := integralLogResolution_of_relativeResolution k p fun n =>
    PDegree.ReductionToToricResolution.FoundationalProperties.hasRelativeResolutionOfEffectiveDimLE_of_toricRefinement
      k n
      (PDegree.LocalCubeCharts.GaussExtensionTransfer.valuationChartsOverFFinite_of_stableTranslationChart
        LogResolution.AdditiveWords.hahnFieldIsLargeComplete
        LogResolution.PushedBall.existsStableTranslationChartOverAllGrounds p
        (LocalUniformizationToResolution.localUniformizationThickAllDegrees_of_existsRegularChartInClosure
          (fun q _ Ω _ _ _ w hc =>
            ApproximatingSubalgebraRegularModel.existsRegularChartInClosureWithMultiplier (p := q) Ω w hc) p)
        k n)
      (PDegree.LocalCubeCharts.ToricRefinement.toricRefinement k)
      (NullAdmissibleCubes.framesReturnOverFFiniteGround k)
  obtain ⟨J, W, π, hπ, hsupp, hsnc, hgood⟩ := reducedLogResolution k resolve X f B hsing hint
  have hproper : IsProper π := Blowup.isProper_of_isBlowupAlongIdealSheaf hπ
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  let E : TopologicalSpace.Closeds W := ⟨π.base ⁻¹' (B : Set X), B.isClosed.preimage π.continuous⟩
  have hstrict : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal E) :=
    fun w => (simple_iff_strict E w).mp (hsnc w)

  -- The center is Cartier at every SNC point. Conversely the blowup is an
  -- isomorphism on the Cartier locus, so the resolved boundary is SNC there.
  let G := effectiveCartierLocus J
  have hiso : IsIso (π ∣_ G) := isIso_restrict_effectiveCartierLocus π J hπ
  have hG : (G : Set X) = {x | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x} := by
    ext x
    exact ⟨fun hx => (simple_iff_strict B x).mp
      (isSimpleNormalCrossingsAt_of_isIso_restrict π B G hsnc x hx),
      fun hx => hgood x ((simple_iff_strict B x).mpr hx)⟩

  refine ⟨J, W, π, hsupp, hπ, hproper, fun w => (hstrict w).1, hstrict, ?_, G, hG, hiso⟩
  intro x hx
  obtain ⟨U, a, hxU, ha, hJ⟩ := hgood x ((simple_iff_strict B x).mpr hx)
  refine ⟨(X.presheaf.germ U.1 x hxU).hom a, ?_, ?_⟩
  · let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    have := U.2.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.nonZeroDivisors_le_comap (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) ha
  · rw [idealAt_eq_map_germ J x U hxU, hJ, Ideal.map_span, Set.image_singleton]

end Desingularization

end
