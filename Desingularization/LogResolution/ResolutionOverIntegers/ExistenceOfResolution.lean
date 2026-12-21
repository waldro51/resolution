module

public import Desingularization.LocalUniformization.ResolutionAndUniformization

@[expose] public section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution

abbrev uliftInt : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)

end Desingularization.LogResolution.ExistenceOfResolution
