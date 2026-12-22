module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.FramesReturnOfJacobianStability
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.JacobianIdealMonomial

@[expose] public section
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

theorem framesReturnOverFFiniteGround : FramesReturnOverFFiniteGround.{u} :=
  framesReturnOverFFiniteGround_of_jacobianIdealStrictlyStable (fun k _ _ => JacobianIdealStability.jacobianIdealStrictlyStable) (fun k _ _ => MonomialJacobianIdeal.jacobianIdealMonomialAtGood k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

end
