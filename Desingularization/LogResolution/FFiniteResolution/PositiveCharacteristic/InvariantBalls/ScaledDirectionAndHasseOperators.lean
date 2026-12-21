module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ScalarLaurentMonomial
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ScaledDirectionTransfer

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem hasseOperatorsLowerWeight_of_regularChartLogCoord (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : PowerSeriesHomExtensionLaws k) (hR : RegularChartLogCoord k) : HasseOperatorsLowerWeight k :=
  ScaledDirectionTransfers.hasseOperatorsLowerWeight_of_powerSeriesHomExtensionLaws hB hR

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
