module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.AmbientBlock
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.CorankZeroUniformization
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.SliceTheorem
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDenominatorMonomial
public import Desingularization.LogResolution.ThickLocalUniformization.CompleteAlgClosedAmbient
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.TerminalDatumRefinement
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundDataGroundField
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEnlargesToDatumZMod
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolyActOrNextState
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalFormExistence
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.FinitePairsOfWound
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.NotWoundAtEndZMod
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolynomialActionOfCountable
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.FlatDescentLevel
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.InvariantDescentLevel
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalFormEverywhere
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.InitialStateExistence

@[expose] public section
universe u

namespace Desingularization.LogResolution.FFiniteRings.LocalUniformizationToResolution

open Desingularization.LogResolution.FFiniteRings

theorem localUniformizationThickAllDegrees_of_existsRegularChartInClosure
    (hMC : ∀ (p : ℕ) [Fact p.Prime], ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ApproximatingSubalgebraRegularModel.ExistsRegularChartInClosureWithMultiplier p Ω w) :
    ∀ (p : ℕ) [Fact p.Prime], ThickLocalUniformization.LocalUniformizationThickAllDegrees.{u} p :=
  fun p _ => ThickLocalUniformization.localUniformizationThickAllDegrees_of_reduceTrdegOfPosCorank p (ThickLocalUniformization.existsCompleteAlgClosedAmbient p)
      (GroundFieldChange.reduceTrdegOfPosCorank_of_polynomialFamilyExists p
        (GroundFieldChange.polynomialFamilyExists_of_primeFieldHypotheses p (GroundFieldChange.PrimeFieldInstances.existsInitialState_zmod p) (GroundFieldChange.PrimeFieldInstances.hasNormalFormEverywhere_zmod p) (GroundFieldChange.PrimeFieldInstances.normalFormExists_zmod p)
          (GroundFieldChange.PrimeFieldInstances.orthonormalFrameExtension_zmod p) (GroundFieldChange.PrimeFieldInstances.frameEnlargesToDatum_zmod p) (GroundFieldChange.PrimeFieldInstances.finitePairsOfWound_zmod p) (GroundFieldChange.PrimeFieldInstances.existsInvariantDescentLevel_zmod p)
          (GroundFieldChange.PrimeFieldInstances.existsFlatDescentLevel_zmod p) (GroundFieldChange.PrimeFieldInstances.polyActOfCountable_zmod p) (GroundFieldChange.PrimeFieldInstances.deckTransformProperties_zmod p) (GroundFieldChange.PrimeFieldInstances.polyActOfDeckTransforms_zmod p)
          (GroundFieldChange.PrimeFieldInstances.polyActOrNextState_zmod p) (GroundFieldChange.PrimeFieldInstances.notWoundAtEnd_zmod p)))
      (ApproximatingSubalgebraRegularModel.localUniformizationAdjoinTranscendental_of_chartWithMultiplier (fun _ _ _ _ _ _ => ApproximatingSubalgebraRegularModel.localUniformizationOfMonomialCharts) (fun Ω _ _ _ w hw => hMC p Ω w hw)
        (fun Ω _ _ _ w hw => ApproximatingSubalgebraRegularModel.existsChartDenMonomialOfMultiplier_of_isCompleteValuation p Ω w hw)
        (fun Ω _ _ _ w _ => ApproximatingSubalgebraRegularModel.adjoinModelFiniteIntegral Ω w))
      (ApproximatingSubalgebraRegularModel.localUniformizationOfCorankZero p)

end Desingularization.LogResolution.FFiniteRings.LocalUniformizationToResolution

end
