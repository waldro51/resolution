import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

def BlowupReducedAndDense : Prop :=
  ∀ (X Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData), IsBlowupAlong π I → IsReduced X →
    IsReduced Z ∧ Dense (π ⁻¹' (I.support : Set X)ᶜ)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
