module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroupAlgebraFractionMap
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.EvaluationAlongSection
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussNormGroupAlgebra
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.AdditiveSystemPiExpansion
public import Desingularization.LogResolution.SphericallyCompleteFields.UnramifiedFrameOfWound
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalPBasisCoordinates
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.PthPowerSpanMembership
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussNormRatFunc
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.MonomialOrthogonalGaussSection
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundFieldPBasis
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.AdmissibleRadii
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.BoundedDegreeLiftOfReduction
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.WoundCompleteTargetsWindow
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClopenDiagonalNeighborhood
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsometryFixesRelationCoeffs
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.SubstTaylorHom
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.NotWoundCharP

@[expose] public section
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem existsClosedSeparableSimpleExtensionPairs_of_charP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : ExistsClosedSeparableSimpleExtensionPairs k p :=
  existsClosedSeparableSimpleExtensionPairs_of_gaussVariable (k := k) (p := p) (charPBigField (k := k) (p := p)) (existsScaledOrthonormalPBasis (k := k) (p := p))
    (frameValsAndKernelEqIdeal (k := k) (p := p)) (kappaImage_subset_coeffField (k := k) (p := p)) (existsGaussVariable (k := k) (p := p))
    (triviallyNormedHasOrthonormalPBasis (k := k) (p := p)) isometricEmbeddingPair_extends_gauss (movingWindowOfIsWoundCompleteTargets p) (clopenNbhdDiagonalFiniteNontrivialBase_of_prime p)
    (anchorsEqOfClosePIndepValues (p := p)) (orthonormalXZeroEqOneOfIsometry p) galoisAutomorphismExtendsIsometrically

theorem notWoundOfNoRemoved_of_existsGaussLayoutIndependentValues (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hX : ExistsGaussLayoutIndependentValues k p) :
    NotWoundOfNoRemoved k p := by
  have hO : NormalizedPBasisOrthonormalInSectionClosure.{u} p := OrthogonalPBasisSphericallyComplete.normalizedPBasisOrthonormalInSectionClosure (p := p)
  have hTO : IsOrthoPBasisBaseGenerators k p := isOrthoPBasisBaseGenerators (k := k) (p := p)
  have hResidueValueBasis : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p := existsResidueValueBasisOfOrthogonalMonomials p
  have hFI : UnitriangularApproxOfPairWeightedBounds.{u} p := unitriangularApproxOfPairWeightedBounds (p := p) hO
  exact notWoundOfNoRemoved_of_existsTriangularApproxInClosureSup k p LinearSubstitutionUnitNorm.existsSectionOfIsAlgClosed
    (existsSeparableSubfieldPairCondition_of_closedSimpleExt (k := k) (p := p) (existsClosedSeparableSimpleExtensionPairs_of_charP k p))
    (separableExtensionHasOrthoPBasis_of_isOrthoPBasis (k := k) (p := p) hTO)
    (gaussSectionAndNormFormula_of_gaussSectionOfResidueIndependent (k := k) (p := p) (gaussSection_of_residueIndependent p) hResidueValueBasis hFI hTO hX (residueAlgIndependentNormalizedGenerators (k := k) (p := p)))
    (existsTriangularApproxInClosureSup_of_residueValueBasis (k := k) (p := p) (charPBigField (k := k) (p := p)) hTO hResidueValueBasis hX (memOfInvariantUnderEmbeddingPairs (p := p) hO)
      (existsBoundedDegreeLiftOfReducedIdeal (k := k) (p := p)) hFI WeightedLowerTriangularApproximation.weightedFrameLimitExists GaussNormGroupAlgebra.existsGaussSectionExtension (OrthogonalPBasisSphericallyComplete.orthogonalPBasisOfSphericallyCompleteImmediate (p := p)) hO
      OrthogonalPBasisSphericallyComplete.immediateSectionClosureCompositum (distLtOneOfAdditiveSystemCompositumClosureOfGauss p) Desingularization.LogResolution.AdditivePolynomials.woundFrameDescentImmediate Desingularization.LogResolution.AdditivePolynomials.existsAmalgamationOrthoPBasis Desingularization.LogResolution.AdditivePolynomials.woundnessTransfer OrthogonalPBasisSphericallyComplete.frameReductionDiagonalMulEq)
    (noLowerTriangularFrameNearOfGaussCompositumClosure k p)

theorem notWoundAtLastCoordinate_of_existsGaussLayoutValues (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hX : ExistsGaussLayoutIndependentValues k p) :
    NotWoundAtLastCoordinate k p :=
  notWoundAtLastCoordinate_of_removed k p (notWoundOfRemovedPos_of_charP k p) (notWoundOfNoRemoved_of_existsGaussLayoutIndependentValues k p hX)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

end
