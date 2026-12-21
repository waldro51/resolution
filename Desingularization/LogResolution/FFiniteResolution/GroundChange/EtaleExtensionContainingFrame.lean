module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinates
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.AmbientFrame

@[expose] public section

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence

theorem existsEtaleExtensionContainingFrame (p : ℕ) [Fact p.Prime] : ExistsEtaleExtensionContainingFrame.{u} p :=
  existsEtaleExtensionContainingFrame_of_frameExtension p (AnchorMovingBasis.existsEtaleFrameExtensionOfOrthoBasis_of_limitFrameDatum (AnchorMovingBasis.movingWindowOfIsWoundCompleteTargets p) (AnchorMovingBasis.limitFrameDatumWoundStable p))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence
