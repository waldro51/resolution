module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.NormalizationFiniteness

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem normalizationFinite_of_fFiniteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : NormalizationFinite k :=
  Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.normalizationFinite_of_frobeniusFinite k

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
