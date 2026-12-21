import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Mathlib.RingTheory.AdicCompletion.LocalRing
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

abbrev LocalCompletion (A : Type u) [CommRing A] [IsLocalRing A] : Type u := AdicCompletion (maximalIdeal A) A

def LocalResolutionProperty (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of A)) (J : (Spec (CommRingCat.of A)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → IsReduced S' → IsClosed (nonRegularLocus S') →
      nonRegularLocus S' ⊆ b.base ⁻¹' {closedPoint A} → ResolvesByBlowup S'

def LocalResolutionPropertyOfCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsRegularAlgebra A (LocalCompletion A) → LocalResolutionProperty (LocalCompletion A) → LocalResolutionProperty A

def CompletionIsNoetherianComplete : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsNoetherianRing (LocalCompletion A) ∧ IsAdicComplete (maximalIdeal (LocalCompletion A)) (LocalCompletion A) ∧
      Nonempty (ResidueField (LocalCompletion A) ≃+* ResidueField A)

def BlowupCompIsBlowup : Prop :=
  ∀ (X X₁ X₂ : Scheme.{u}) [IsNoetherian X] (π₁ : X₁ ⟶ X) (π₂ : X₂ ⟶ X₁) (J₁ : X.IdealSheafData)
    (J₂ : X₁.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf π₁ J₁ → Desingularization.Blowup.IsBlowupAlongIdealSheaf π₂ J₂ →
    ∃ K : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf (π₂ ≫ π₁) K ∧
      (K.support : Set X) ⊆ (J₁.support : Set X) ∪ π₁.base '' (J₂.support : Set X₁)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
