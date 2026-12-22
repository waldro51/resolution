module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FramesReturnOfJacobianBound
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FittingIdealTorusInvariance
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.GoodDescendsAlongCube

@[expose] public section
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem framesReturnOverFFiniteGround_of_jacobianIdealStrictlyStable (hSt : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], JacobianIdealStrictlyStable k)
    (hMono : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], JacobianIdealMonomialAtGood k) : FramesReturnOverFFiniteGround.{u} :=
  framesReturnOverFFiniteGround_of_powUniformizerLeJacobianIdeal (fun k _ _ => JacobianCriterion.powUniformizerLeJacobianIdeal k) hSt (fun k _ _ => WeightedHomogeneousJacobian.fittingIdealTorusInvariant k) hMono
    (fun k _ _ => GoodDescentAlongCube.goodDescendsAlongCube k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

end
