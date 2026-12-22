module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.RankSuccResolutionOfJacobianStability
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFamilyPresentations
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FittingIdealPresentationIndependence
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.ValuationChartsOverFFinite

@[expose] public section
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem framesReturnOverFFiniteGround_of_powUniformizerLeJacobianIdeal (hJJ : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], PowUniformizerLeJacobianIdeal k)
    (hSt : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], JacobianIdealStrictlyStable k)
    (hInv : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], NullCubeLocalization.FittingIdealTorusInvariant k)
    (hMono : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], JacobianIdealMonomialAtGood k)
    (hGD : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], NullCubeLocalization.GoodDescendsAlongCube k) : FramesReturnOverFFiniteGround.{u} := by
  intro k _ _
  exact resolutionOfRankSuccResolution_of_jacobianIdealStrictlyStable k (NullChartFamily.nullFamilyOfCover_of_jacobianIdealStrictlyStable k (hSt k)) (hJJ k) (hSt k) (hInv k)
    (FittingIdealLocalization.fittingIdealIndependentOfPresentation k) (hMono k) (hGD k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

end
