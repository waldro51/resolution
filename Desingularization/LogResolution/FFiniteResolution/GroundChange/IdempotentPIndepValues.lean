module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.WeightedBounded
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.RescaledRestrictedSeries
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.WeightedTateMembership

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem existsIdempotentPIndepValues (p : ℕ) : ExistsIdempotentPIndepValues p := existsIdempotentPIndepValues_of_existsPthPowerComponents p (existsPthPowerComponentsModRelationsAndUnit p)

theorem existsTransferRadiusPIndepValues (p : ℕ) : ExistsTransferRadiusPIndepValues p := existsTransferRadiusPIndepValues_of_existsIdempotent p (existsIdempotentPIndepValues p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
