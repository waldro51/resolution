module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallTorificationExistence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotient
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGrading
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InvariantChartDescent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallOpenInvariance
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusIdealStability
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PrincipalWallIdeals
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientOpenLiesOver
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallTorsorLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallBlowupOfPullback
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientModelDescent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealCosupport
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealCoherence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdealPreservation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientPointsInBlowup

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem wallTorification_of_torusPresentationProperties (hExtUp : StrictStableIdealExtends k) (hTG : GoodUnderToricMapOnWall k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k)
    (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hCF : CubeProperties k) (hChF : ChainProperties k) (hStab : StabilityProperties k) (hK : PreservationProperties k) (hTor : TorusPresentationProperties k)
    (hS : PowerSeriesMapProperties k) (hIcl : IntegralClosureProperties k) (hCG : ClosureExtensionOfIdeal k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WallTorification k := by
  have hWO := wallIsOpenInvariant k hB hV hG hI hN
  have hTS := torusIdealStableOnWall k (weightGradingExists k) (invariantChartDescends k hB) hWO (wallIdealsPrincipal k hB)
    hCF hChF hStab hK hTor hB hV hG hI hN hS hIcl
  exact wallTorification k hExtUp hWO hTS hTG hB hV hN hCG

theorem existsWallQuotient_of_cubeProperties (hExtUp : StrictStableIdealExtends k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GradedSubalgebraProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hIc : IntegralClosureProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hCG : ClosureExtensionOfIdeal k) (hSO : StableUnderIdealOps k) (hChF : ChainProperties k)
    (hSt : StabilityProperties k) (hCF : CubeProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsWallQuotient k := by
  have hMu := weightGradingExists k
  have hGL := invariantChartDescends k hB
  have hWO := wallIsOpenInvariant k hB hV hG hI hN
  have hWP := wallIdealsPrincipal k hB
  have hQU := quotientOpenLiesOver k hWP hSO hB hV hI hN
  have hTP := wallPointIsTorsorLocalization k hB hG hMu hWO
  have hWallIsBlowupOfPullback := wallIsBlowupOfPullback_of_wallIdealsPrincipal k hWP hTP hCF hB hV hI hN
  have h1 := descentIdealIsCoherent k hB hV hI hN hIc hG hNF hNI hMu hGL hQU
  have h2 := descentIdealPreserved_of_chainProperties hB hV hI hN hIc hChF hSt hCF hQU
  have h3 := descentIdealCosupported k hB hV hI
  have h4 := quotientPointMemBlowup_of_wallPrincipal k hB hI hV hN hG hNF hNI hMu hGL hWP hQU
  have hR := quotientModelDescends k hV hI hN hCG hQU h1 h2 h3 h4
  exact existsWallQuotient k hExtUp hWP hQU hR hWallIsBlowupOfPullback

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
