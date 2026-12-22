module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.PushedValuationLevel
public import Desingularization.LogResolution.PushedValuations.RefinementDataAfterPush
public import Desingularization.LogResolution.PushedValuations.BaseEmbedding
public import Desingularization.LogResolution.PushedValuations.TorusConjugation
public import Desingularization.LogResolution.PushedValuations.TransportedFormalFlow
public import Desingularization.LogResolution.PushedValuations.TorusStableRefinedChart
public import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyExtension
public import Desingularization.LogResolution.StableChartRefinement.FlowGaussExtension
public import Desingularization.LogResolution.StableChartRefinement.FormalFlowRadius
public import Desingularization.LogResolution.StableChartRefinement.FlowTransport
public import Desingularization.LogResolution.StableChartRefinement.ChartValuationBounds
public import Desingularization.LogResolution.StableChartRefinement.TorusStability

@[expose] public section
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords

theorem standingHypotheses_existsLevelAtPushedValuation : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := hahnFieldIsLargeComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  have hAF : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) := formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne k _ (existsChartExpNegEpsEqOne k _)
  have hFlowExtendsToGaussExtension : FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) := flowExtendsToGaussExtension k _
  exact existsLevelAtPushedValuation_of_existsTransportedFormalFlow k _ (existsPushedBaseCoordinates_of_torusInvariant (torusInvariant_isGaussExtension hw)) (exists_torusAction_of_parameter k _)
    (existsTransportedFormalFlow_of_flowProperties k _ hFlowExtendsToGaussExtension (flowTransportsAlongEmbedding k _) hAF) (familiesExtend k _) hFlowExtendsToGaussExtension hAF

theorem standingHypotheses_existsRefinementDataAfterPush : StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := hahnFieldIsLargeComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  exact @existsRefinementDataAfterPush_of_torusStableOnRefinedChart k _ _ _ _ _
    (torusStableOnRefinedChart_of_familiesExtend k _ (torusStability k _) (stabilityProperties hw) (familiesExtend k _))
    (stabilityProperties hw)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization

end
