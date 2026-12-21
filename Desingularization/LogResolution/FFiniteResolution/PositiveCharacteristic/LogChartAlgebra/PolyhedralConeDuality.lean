module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fintype.Basic

@[expose] public section

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

def FarkasLemma : Prop := ∀ (r m : ℕ) (φ : Fin m → (Fin r → ℚ) →ₗ[ℚ] ℚ) (u : (Fin r → ℚ) →ₗ[ℚ] ℚ),
  (∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x) → ∃ c : Fin m → ℚ, (∀ i, 0 ≤ c i) ∧ u = ∑ i, c i • φ i

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
