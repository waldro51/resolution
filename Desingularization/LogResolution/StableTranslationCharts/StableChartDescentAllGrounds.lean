module

public import Desingularization.LogResolution.StableTranslationCharts.CoordinateTranslations
public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
public import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap

@[expose] public section

namespace Desingularization.LogResolution.StableCharts
universe u
def ExistsStableTranslationChartOverAllGrounds : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => ExistsStableTranslationChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)
end Desingularization.LogResolution.StableCharts
