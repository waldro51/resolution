module

public import Desingularization.LogResolution.AdjoinedVariables.StabilizingChartHahnSeries
public import Desingularization.LogResolution.HahnFieldEmbeddings.ShiftedDynamicsInto
public import Desingularization.LogResolution.HahnFieldEmbeddings.AdmissibleLocalSubalgebra
public import Desingularization.LogResolution.HahnFieldEmbeddings.RingHomOfPresentedFunctions
public import Desingularization.LogResolution.HahnFieldEmbeddings.ArrowTargetInverseDomain
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.BallCondition

@[expose] public section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
namespace StabilizingChart
open Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.PushedBall.CorankInduction

theorem existsStableTranslationChart_of_outputAtCorankSucc (hExistsChartOfCorankInduction : OutputAtCorankSuccOfLowerCorank.{u})
    (hUnderStandingHypotheses : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hLM : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hB : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y))
    (hB' : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y))
    (hTow : ExistsTowerWithRadiusBound.{u}) : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u} :=
  existsStableTranslationChart_of_corankSucc (stabilizingChartTheoremCorankSuccHahn_of_existsTower hExistsChartOfCorankInduction hUnderStandingHypotheses hLM (ChartDescent.hasChartDescent_of_shiftedDynamics hB hB') hTow)

theorem standingHypotheses_existsLevelAtPushedValuation : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.standingHypotheses_existsLevelAtPushedValuation

theorem standingHypotheses_existsRefinementDataAfterPush : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.standingHypotheses_existsRefinementDataAfterPush

theorem standingHypotheses_shiftedDynamicsMapsInto : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y) :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.standingHypotheses_ballCondition_of_isGaussTuple

theorem standingHypotheses_shiftedDynamicsSurjects : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y) :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.standingHypotheses_ballConditionConverse_of_isGaussTuple

theorem existsStableTranslationChart_of_existsTowerWithRadiusBound (hTow : ExistsTowerWithRadiusBound.{u}) : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u} :=
  existsStableTranslationChart_of_outputAtCorankSucc outputAtCorankSuccOfLowerCorank standingHypotheses_existsLevelAtPushedValuation standingHypotheses_existsRefinementDataAfterPush standingHypotheses_shiftedDynamicsMapsInto standingHypotheses_shiftedDynamicsSurjects hTow

end StabilizingChart
end Desingularization.LogResolution.PushedBall

end
