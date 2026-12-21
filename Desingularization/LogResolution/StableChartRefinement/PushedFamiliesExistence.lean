module

public import Desingularization.LogResolution.StableChartRefinement.CloseMovesAndJacobianBound
public import Desingularization.LogResolution.StableChartRefinement.PushedValuationFamilies
public import Desingularization.LogResolution.StableChartRefinement.AdditiveThetaPushHahn

@[expose] public section

universe u
namespace Desingularization.LogResolution.PushedBall.PushedValuation
theorem standingHypotheses_torusInvariantIsGaussExtension : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact torusInvariant_isGaussExtension (Desingularization.LogResolution.AdditiveWords.GaussExtension.isTrivialOn_of_isLargeHahnField hB)
theorem existsPushedValuationWithFamilies_of_thetaPushAdditiveHahn (hN2 : PushedFamilies.ThetaPushAdditiveHahn.{u}) : ExistsPushedValuationWithFamilies.{u} :=
  existsPushedValuationWithFamilies_of_existsPushed standingHypotheses_torusInvariantIsGaussExtension existsPushedValuation (PushedFamilies.existsPushedFamilies_of_thetaPushAdditiveHahn hN2)
theorem existsPushedValuationWithFamilies : ExistsPushedValuationWithFamilies.{u} := existsPushedValuationWithFamilies_of_thetaPushAdditiveHahn PushedFamilies.UniformNearness.thetaPush_additive_hahn
end Desingularization.LogResolution.PushedBall.PushedValuation
