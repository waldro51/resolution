module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalFrameExtension
public import Desingularization.LogResolution.OrthonormalFrames.TateSpanOfFlagBasis
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ResidueFieldFiniteOverGauss
public import Desingularization.LogResolution.PurelyInseparableApproximation.ReductionFiniteOverPolynomial
public import Desingularization.LogResolution.PurelyInseparableApproximation.NormalizationFinite
public import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyCoeffsOfLeadingForms
public import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyCoeffDescent
public import Desingularization.LogResolution.IsometricExtensions.ApproxByLeadingForms

@[expose] public section
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem tateSpanOfFlagBasis_of_charP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : Desingularization.LogResolution.DeckTransformations.TateSpanOfFlagBasis.{u} k p :=
  Desingularization.LogResolution.DeckTransformations.tateSpanOfFlagBasis_of_existsOrthonormalBasisOverAdjoin (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.existsReductionRelation p) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.residueFieldFiniteOverGauss p) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.existsOrthonormalBasisOverAdjoin p)
    (Desingularization.LogResolution.DeckTransformations.reductionFiniteOverPolynomial_of_normalizationFinite Desingularization.LogResolution.DeckTransformations.linearDisjointOfFreeOverAlgClosed Desingularization.LogResolution.DeckTransformations.normalizationFiniteOfFFinite_of_prime)
    (Desingularization.LogResolution.DeckTransformations.minpolyCoeffMemTate_of_approxByPolynomialsOfLeadingForms Desingularization.LogResolution.FiberSystems.approxByPolynomialsOfLeadingForms)
    (Desingularization.LogResolution.DeckTransformations.minpolyCoeffMemTateDescent_of_isometryExtends Desingularization.LogResolution.FiberSystems.isometryExtends Desingularization.LogResolution.DeckTransformations.existsNormOneRetraction)

theorem tateSpanOfFlagBasis_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.TateSpanOfFlagBasis.{u} (ULift.{u} (ZMod p)) p :=
  tateSpanOfFlagBasis_of_charP (ULift.{u} (ZMod p)) p

theorem orthonormalFrameExtension_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.OrthonormalFrameExtension.{u} (ULift.{u} (ZMod p)) p :=
  orthonormalFrameExtension_zmod_of_tateSpanOfFlagBasis p (tateSpanOfFlagBasis_zmod p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

end
