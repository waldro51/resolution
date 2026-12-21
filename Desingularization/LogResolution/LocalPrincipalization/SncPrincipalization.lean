module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.LogResolution.PresentationChains.LogBlowupProperties

@[expose] public section

open scoped BigOperators
namespace Desingularization.LogResolution.Patching.ResolutionConditions
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

def IsUniformizerPrincipal (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Prop := ∀ R ∈ F.X, IsPrincipalAt F.π R
variable (k)
end Desingularization.LogResolution.Patching.ResolutionConditions
