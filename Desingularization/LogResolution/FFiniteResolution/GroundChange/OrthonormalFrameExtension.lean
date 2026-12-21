module

public import Desingularization.LogResolution.OrthonormalFrames.FrameExtensionOfIndependent
public import Desingularization.LogResolution.OrthonormalFrames.FlagInvariance
public import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalityOfLinearDisjoint
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
public import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasisPerfectField
public import Desingularization.LogResolution.PurelyInseparableApproximation.FiniteOverHull
public import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralityConductor
public import Desingularization.LogResolution.PurelyInseparableApproximation.LinearDisjointFreeExtension
public import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
public import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
public import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
public import Desingularization.LogResolution.OrthonormalFrames.EtalePresentation
public import Desingularization.LogResolution.OrthonormalFrames.PBasisMonomialIndependence
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ValuationTrivialOnConstants

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem orthonormalFrameExtension_of_tateSpanOfFlagBasis (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hA : Desingularization.LogResolution.DeckTransformations.TateSpanOfFlagBasis.{u} k p) : Desingularization.LogResolution.DeckTransformations.OrthonormalFrameExtension.{u} k p :=
  have hExistsUniqueTaylorMap : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p := Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap
  have hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p := Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced
  have hU : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u} := Desingularization.LogResolution.FiberSystems.isometryExtends
  have hBE : Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension.{u} k := Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds (Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed)
  have hRF := Desingularization.LogResolution.DeckTransformations.restrictionIsometricRingHom_of_existsUniqueTaylorMap hExistsUniqueTaylorMap
  have hTaylorSubst := Desingularization.LogResolution.DeckTransformations.taylorFactorsThroughSubst_of_existsUniqueTaylorMap hExistsUniqueTaylorMap
  Desingularization.LogResolution.DeckTransformations.orthonormalFrameExtension_of_frameExtendsIndependent
    (Desingularization.LogResolution.DeckTransformations.forallOrthonormal_of_linearDisjoint Desingularization.LogResolution.DeckTransformations.linearDisjointOfPrimaryOfSeparable hTaylorSubst (Desingularization.LogResolution.DeckTransformations.taylorPointsDetermined_of_ringHomUniqueAndDisplaced hUU) hRF)
    Desingularization.LogResolution.DeckTransformations.existsOrthonormalFlagBasis_of_perfectBaseField
    (Desingularization.LogResolution.DeckTransformations.finiteOverHullOfLarge Desingularization.LogResolution.DeckTransformations.finiteOfUnipotentAction (Desingularization.LogResolution.DeckTransformations.flagInvariantUnderIso_of_taylorFactorsThroughSubst hTaylorSubst) hRF hU hBE)
    hA
    (Desingularization.LogResolution.DeckTransformations.frameExtendsIndependent_of_exists Desingularization.LogResolution.DeckTransformations.existsOrthonormalFlagBasis_of_perfectBaseField Desingularization.LogResolution.DeckTransformations.kernelInSqAddPolyRelations Desingularization.LogResolution.AlgClosedValuedFields.tateSubmoduleNormedGenerators
      Desingularization.LogResolution.DeckTransformations.existsEtalePresentation Desingularization.LogResolution.DeckTransformations.pBasisMonomialsIndependent)
    hRF

theorem orthonormalFrameExtension_zmod_of_tateSpanOfFlagBasis (p : ℕ) [Fact p.Prime] (hA : Desingularization.LogResolution.DeckTransformations.TateSpanOfFlagBasis.{u} (ULift.{u} (ZMod p)) p) :
    Desingularization.LogResolution.DeckTransformations.OrthonormalFrameExtension.{u} (ULift.{u} (ZMod p)) p :=
  letI : Desingularization.PerfectBaseField (ULift.{u} (ZMod p)) := Desingularization.PerfectBaseField.of_perfectField _
  orthonormalFrameExtension_of_tateSpanOfFlagBasis (ULift.{u} (ZMod p)) p hA

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
