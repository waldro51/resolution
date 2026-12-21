module

public import Desingularization.LogResolution.StableChartRefinement.UniformizabilityAtImage
public import Desingularization.LogResolution.StableChartRefinement.PushedValuationFamilies

@[expose] public section

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness

open Desingularization.LogResolution.LocalMonomialization

theorem uniformizable_atImageAmbient : UniformizableAtImageAmbient.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    ext
    simpa using hBig.triv c hc
  exact PushedFamilies.hasLocalMonomialization_embedding_fieldRange (pointsExtendToHenselization hw) (existsProductChart hw) Y H (PushedFamilies.automorphismPreservesGaussNorm_of_standingHypotheses Y H)

end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
