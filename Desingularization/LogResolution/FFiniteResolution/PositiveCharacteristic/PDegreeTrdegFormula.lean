module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.PDegree
universe u
theorem pDegreeEqTrdegAddPDegree (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : PDegreeEqTrdegAddPDegree k :=
  pDegreeEqTrdegAddPDegree_of_pDegreeAddTrdeg k fun p _ => Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg p
end Desingularization.LogResolution.FFiniteRings.PDegree
