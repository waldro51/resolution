module

public import Desingularization.LogResolution.IsometricExtensions.FiberFinitenessAndFlatDescent
public import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
theorem existsFlatDescentLevel_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.ExistsFlatDescentLevel.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.existsFlatDescentLevel_via_flatteningTower (ULift.{u} (ZMod p)) p
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
