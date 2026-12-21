module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
public import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem smallValuationMemPowOfRegularModel {p : ℕ} [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SmallValuationMemPowOfRegularModel.{u} p :=
  Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.smallValuationMemPowOfRegularModel_of_residueLift (p := p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift (p := p)) (hasUniquePDegreeOfFrobeniusFinite (p := p))

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
