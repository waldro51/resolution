module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ValuationCharts
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalMonomializationCharP
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FamilyGaussExtension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ThickAdjoinTuple
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RepresentationExtension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TorusFamilyOfVariable
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageDirectionAffineCenter
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PullbackChart
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.ValuationChartsOverFFinite
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.EmbeddedResolutionCharP

@[expose] public section
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

universe u

theorem valuationChartsOverFFinite_of_stableTranslationChart (hHahnFieldLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) (hExistsStableTranslationChart : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u}) (p : ℕ) [Fact p.Prime] :
    Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.ValuationChartsOverFFiniteOfThickUniformization.{u} p :=
  fun hE k _ _ _ n =>
    charP_of_familyExtendsToGaussExtension k p hHahnFieldLargeComplete (@familyExtendsToGaussExtension k _ _) (localMonomializationOverGroundOfCharP_of_fFiniteCharPos k) (@ImageDirections.imageOfDirectionIsDirectionWithAffineCenter k _ _)
      (@ImageDirections.directionExtendsAlongGaussExtension k _ _) (@chartOverGroundLifts k _ _) (@stableChartKeepsFamilyOfThick k _ _)
      (@representationExtends k _ _) (@torusOfVariableIsFamily k _ _) hExistsStableTranslationChart (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.charP_ground_of_thick_fFinite p hE) n

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

end
