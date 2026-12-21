import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.RegularLocalRing.IntegrallyClosedOfQuotient
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties

universe u

namespace Desingularization.LogResolution.SchemeModels

theorem isIntegrallyClosedOfIsRegular_of_perfectBaseField (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : IsIntegrallyClosedOfIsRegular k := by
  intro K _ _ S _ M x hreg
  exact IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _

end Desingularization.LogResolution.SchemeModels
