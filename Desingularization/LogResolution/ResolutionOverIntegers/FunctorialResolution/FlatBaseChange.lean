module

public import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
public import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
public import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

def BlowupReducedAndDense : Prop :=
  ∀ (X Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData), IsBlowupAlong π I → IsReduced X →
    IsReduced Z ∧ Dense (π ⁻¹' (I.support : Set X)ᶜ)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
