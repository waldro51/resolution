import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs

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
