module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.RankSuccResolutionOfLocalizations
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.RelativeEquivalenceOfLocalizations
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.UnitIdealDominatesOnNullFrame
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.BandExtension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.StableIdealExtension

@[expose] public section
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem resolutionOfRankSuccResolution_of_existsNullCubeLocalizationWithTube (hAl : ExistsNullCubeLocalizationWithTube k) (hNF : NullFamilyOfCover k) (hJJ : PowUniformizerLeJacobianIdeal k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k :=
  resolutionOfRankSuccResolution_of_relativeEquivalenceOfLocalizations k hAl hNF hJJ (relativeEquivalenceOfLocalizations_of_orderCalculus (generalProperties k) (familyProperties k) (orderCalculus k))
    (unitIdealDominatesOnNullFrame k (generalProperties k) (familyProperties k) (orderCalculus k))
    (nearOnWallExtendsToBand_of_familyProperties k (generalProperties k) (familyProperties k))
    (Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.stableIdealExtendsToCube k (generalProperties k) (familyProperties k) (orderCalculus k))

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

end
