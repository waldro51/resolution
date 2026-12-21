module

public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DoubleCoeffBounds

@[expose] public section

universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

theorem presentedFunctionOverconvergence : PresentedFunctionOverconvergence.{u} :=
  presentedFunctionOverconvergence_of_descendsToCharts fun K _ v γ hγ _ F _ _ _ _ e f hf => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence.hasOverconvergenceRescaling K v γ hγ F e f hf

end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
