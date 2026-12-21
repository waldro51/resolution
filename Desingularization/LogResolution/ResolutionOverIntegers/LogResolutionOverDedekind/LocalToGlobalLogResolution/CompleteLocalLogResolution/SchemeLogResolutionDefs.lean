import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs

section SncIdealFamilyDefs

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

def IsSncIdealFamily (O : Type u) [CommRing O] [IsLocalRing O] (P : Ideal O) {ι : Type} (H : ι → Ideal O) : Prop :=
  IsRegularLocalRing O ∧ ∃ (n : ℕ) (z : Fin n → O) (b : Fin n → ℕ) (a : ι → Fin n → ℕ),
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z ∧ P = Ideal.span {∏ k, z k ^ b k} ∧
    (∀ j, H j = Ideal.span {∏ k, z k ^ a j k}) ∧ (∀ j k, b k = 0 → a j k ≤ 1) ∧
    (∀ j k k', b k = 0 → b k' = 0 → a j k ≠ 0 → a j k' ≠ 0 → k = k') ∧
    (∀ j j' k, b k = 0 → a j k ≠ 0 → a j' k ≠ 0 → j = j')

def IsInvertibleIdeal (O : Type u) [CommRing O] (I : Ideal O) : Prop := ∃ f ∈ nonZeroDivisors O, I = Ideal.span {f}

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

end SncIdealFamilyDefs

section SchemeLogResolutionDefs

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def IsSncAt {Y : Scheme.{u}} (E : Y.IdealSheafData) {ι : Type} (dd : ι → Y.IdealSheafData) (y : Y) : Prop :=
  IsSncIdealFamily (Y.presheaf.stalk y) (stalkIdeal E y) (fun j => stalkIdeal (dd j) y)

def IsInvertibleAt {Y : Scheme.{u}} (a : Y.IdealSheafData) (y : Y) : Prop := IsInvertibleIdeal (Y.presheaf.stalk y) (stalkIdeal a y)

noncomputable def comapFamily {W Y : Scheme.{u}} {ι : Type} (dd : ι → Y.IdealSheafData) (ρ : W ⟶ Y) : ι → W.IdealSheafData :=
  fun j => (dd j).comap ρ

def StalkIsLocalizationOfGeneralization : Prop :=
  ∀ (X : Scheme.{u}) (t x : X) (h : t ⤳ x),
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk t)
      ((maximalIdeal (X.presheaf.stalk t)).comap (X.presheaf.stalkSpecializes h).hom)

def StalkIdealGeneralizationEqMap : Prop :=
  ∀ (X : Scheme.{u}) (I : X.IdealSheafData) (t x : X) (h : t ⤳ x),
    stalkIdeal I t = (stalkIdeal I x).map (X.presheaf.stalkSpecializes h).hom

def IsSncAtIffOfIsIsoStalkMap : Prop :=
  ∀ (W Y : Scheme.{u}) (ρ : W ⟶ Y) (w : W), IsIso (ρ.stalkMap w) →
    (∀ (E : Y.IdealSheafData) (ι : Type) (dd : ι → Y.IdealSheafData),
      IsSncAt (E.comap ρ) (comapFamily dd ρ) w ↔ IsSncAt E dd (ρ.base w)) ∧
    ∀ a : Y.IdealSheafData, IsInvertibleAt (a.comap ρ) w ↔ IsInvertibleAt a (ρ.base w)

def IsIsoRestrictOfIsInvertibleAt : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (a : Y.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a →
    ∀ V : Y.Opens, (∀ y ∈ V, IsInvertibleAt a y) → IsIso (ρ ∣_ V)

def IsInvertibleAtOfIsIsoRestrict : Prop :=
  ∀ (Y W : Scheme.{u}) (ρ : W ⟶ Y) (a : Y.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a →
    ∀ V : Y.Opens, IsIso (ρ ∣_ V) → ∀ y ∈ V, IsInvertibleAt a y

def IsInvertibleAtNhds : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a : Y.IdealSheafData) (y : Y), IsInvertibleAt a y →
    ∃ V : Y.Opens, y ∈ V ∧ ∀ y' ∈ V, IsInvertibleAt a y'

def IsInvertibleAtIffIsEffectiveCartier : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a : Y.IdealSheafData), (∀ y, IsInvertibleAt a y) ↔ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor a

def IsInvertibleAtBlowupComp : Prop :=
  ∀ (Y W W' : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (ρ' : W' ⟶ W) (a K : Y.IdealSheafData) (a' : W.IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a → Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ' a' → Desingularization.Blowup.IsBlowupAlongIdealSheaf (ρ' ≫ ρ) K →
    ∀ y : Y, IsInvertibleAt a y → (∀ w, ρ.base w = y → IsInvertibleAt a' w) → IsInvertibleAt K y

def IsInvertibleAtMapOfOpenImmersion : Prop :=
  ∀ (V Y : Scheme.{u}) [IsLocallyNoetherian Y] (j : V ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (a : V.IdealSheafData) (y : Y),
    IsRegularLocalRing (Y.presheaf.stalk y) → (∀ v : V, j.base v ⤳ y → IsInvertibleAt a v) → IsInvertibleAt (a.map j) y

def ExistsEqMulOfLeEffectiveCartier : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (a l : Y.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor l → a ≤ l →
    ∃ a' : Y.IdealSheafData, a = l * a'

def IsBlowupOfIsBlowupMulCartier : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (l a : Y.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor l →
    Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (l * a) → Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

end SchemeLogResolutionDefs
