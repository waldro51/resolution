module

public import Desingularization.LogResolution.LocalizedFrames.LocalizedFrame

@[expose] public section

namespace Desingularization.LogResolution.FrameTowers
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace LocalizedFrame
variable (A : LocalizedFrame k)
abbrev unitIdeal : Desingularization.LogRegularModels.IdealSheaf k A.K := fun R => (R : Set A.K)
end LocalizedFrame
end Desingularization.LogResolution.FrameTowers
