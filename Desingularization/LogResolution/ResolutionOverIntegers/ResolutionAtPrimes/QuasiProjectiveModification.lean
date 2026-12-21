import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification

open Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

def SmoothOfRegularOverCharZeroField : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFinitePresentation f] (y : Y), IsRegularLocalRing (Y.presheaf.stalk y) → y ∈ f.smoothLocus

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification
