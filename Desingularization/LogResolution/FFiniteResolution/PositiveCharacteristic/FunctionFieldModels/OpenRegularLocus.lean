module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartRingConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizationFinite

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartConditions

theorem isOpenRegularLocus_of_dimensionFormula (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (_hD : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormula k) :
    IsOpenRegularLocus k := fun K _ _ S _ M =>
  Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.OpenRegularLocus.isOpenRegularLocusOfModels_of_finiteNormalization k (goodPointHasLogChartRing k) (logChartRingPointsGood k) (strictNormalCrossingsRegularFFinite k) (regularPointGoodFFinite k)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.normalizationFinite_of_fFiniteCharPos k)
    K S ⟨M.s, M.ft, M.qc, M.sep, M.φ, M.bij, M.kcomp⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
