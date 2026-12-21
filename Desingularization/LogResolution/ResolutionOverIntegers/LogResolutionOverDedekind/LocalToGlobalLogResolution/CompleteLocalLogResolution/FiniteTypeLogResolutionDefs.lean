import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.SimpleNormalCrossings.StrictLogResolution
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

def ExistsLogResolutionOfRegularIntegral : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ Bd Z : Set X, IsClosed Bd → IsClosed Z → Z ⊆ Bd → Bd ≠ Set.univ → (∀ x, x ∉ Z → IsSimpleNormalCrossingsAt X Bd x) →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set X) ⊆ Z ∧
      (∀ x, IsSimpleNormalCrossingsAt X Bd x → IsInvertibleAt a x) ∧ ∀ w : W, IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' Bd) w

def ExistsLogResolutionOfRegular : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ Bd Z : Set X, IsClosed Bd → IsClosed Z → Z ⊆ Bd → interior Bd = ∅ → (∀ x, x ∉ Z → IsSimpleNormalCrossingsAt X Bd x) →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set X) ⊆ Z ∧
      (∀ x, IsSimpleNormalCrossingsAt X Bd x → IsInvertibleAt a x) ∧ ∀ w : W, IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' Bd) w

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
