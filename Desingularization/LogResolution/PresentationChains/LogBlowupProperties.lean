import Desingularization.LogResolution.PresentationChains.PresentationFamilies
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.BallPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
def idealPow (I : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : Prop := ∃ g, J R = Desingularization.LogRegularModels.spanIn R {g}
end

end Desingularization.LogResolution.BallPresentations
