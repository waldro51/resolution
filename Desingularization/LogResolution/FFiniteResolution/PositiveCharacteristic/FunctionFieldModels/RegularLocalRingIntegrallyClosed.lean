module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.RegularLocalRing.IntegrallyClosedOfQuotient
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

theorem isIntegrallyClosed_of_regularModelPoint (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : IntegrallyClosedOfRegularModelPoint k := by
  intro K _ _ S _ M x hreg
  exact Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
