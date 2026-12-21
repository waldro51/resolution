module

public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree

def LocalUniformizationThickOfDimLE (k : Type u) [Field k] (n : ℕ) : Prop := ∀ m ≤ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick k (ringExpChar k) m

end Desingularization.LogResolution.FFiniteRings.PDegree
