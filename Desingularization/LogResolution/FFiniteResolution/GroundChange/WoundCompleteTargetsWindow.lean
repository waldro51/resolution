module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.PivotBasis
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.RestrictedWeighted
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.CoeffNormBounded
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.DiagonalTwist

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem movingWindowOfIsWoundCompleteTargets (p : ℕ) : MovingWindowOfIsWoundCompleteTargets.{u} p :=
  movingWindowOfIsWoundCompleteTargets_of_rescaledUltralimitExists Desingularization.LogResolution.AdditivePolynomials.rescaledUltralimitExists unitriangularNormLeOneOfDiagonalTwist (existsLiftOfRelationsXZeroEqOne p) (residueNormSubstEqZeroXZeroEqOne p)

theorem windowOfIsWoundCompleteTargets (p : ℕ) : WindowOfIsWoundCompleteTargets.{u} p :=
  windowOfIsWoundCompleteTargets_of_movingWindow (movingWindowOfIsWoundCompleteTargets p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
