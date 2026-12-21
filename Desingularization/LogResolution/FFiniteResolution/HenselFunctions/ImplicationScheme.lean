module

public import Desingularization.LogResolution.StableTranslationCharts.StableChartDescentAllGrounds

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

def StrictLogResolutionFFinite : Prop := Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u}

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
