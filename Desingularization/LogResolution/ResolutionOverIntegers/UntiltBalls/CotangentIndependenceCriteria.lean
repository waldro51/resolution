module

public import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic

@[expose] public section

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open IsLocalRing

def RegularQuotientIffCotangentIndependent : Prop :=
  ∀ (B : Type) [CommRing B] [IsRegularLocalRing B] (I : Ideal B), I ≤ maximalIdeal B →
    (IsRegularLocalRing (B ⧸ I) ↔
      ∃ (c : ℕ) (F : Fin c → B) (h : ∀ j, F j ∈ maximalIdeal B),
        I = Ideal.span (Set.range F) ∧
        LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨F j, h j⟩))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
