import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

def RegularLocusOpenOfFiniteTypeInt : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R],
    IsOpen {P : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
