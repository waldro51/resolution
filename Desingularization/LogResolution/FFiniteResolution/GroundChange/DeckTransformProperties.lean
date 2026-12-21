module

public import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
public import Desingularization.LogResolution.AdditivePolynomials.DeckTransformation
public import Desingularization.LogResolution.AdditivePolynomials.BlockTransitivitySeparatingBasis
public import Desingularization.LogResolution.AdditivePolynomials.FiberPermutation
public import Desingularization.LogResolution.AdditivePolynomials.TangentModelComparison
public import Desingularization.LogResolution.AdditivePolynomials.AnalyticFrame
public import Desingularization.LogResolution.AdditivePolynomials.DeckExistence
public import Desingularization.LogResolution.AdditivePolynomials.WholeLevelProperties
public import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesFiberSystem
public import Desingularization.LogResolution.IsometricExtensions.FiberSystemHomogeneity
public import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
public import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerStructure
public import Desingularization.LogResolution.UniformizationStates.VirtualCoordinatePolydisc
public import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
public import Desingularization.LogResolution.UniformizationStates.AlgClosedValuedFieldReduction
public import Desingularization.LogResolution.ContractionFlows.PthRootChart

@[expose] public section

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem deckTransformProperties_of_charP : Desingularization.LogResolution.DeckTransformations.DeckTransformPropertiesAtAllLevels.{u} k p := by
  have hVC : Desingularization.LogResolution.FiberSystems.VirtualCoordinatesIsFiberSystem k p := Desingularization.LogResolution.FiberSystems.virtualCoordinatesIsFiberSystem
  have hVol : Desingularization.LogResolution.FiberSystems.FiberSystemBaseChangeAndVolume k p := Desingularization.LogResolution.FiberSystems.fiberSystemBaseChangeAndVolume
  have hFH : Desingularization.LogResolution.FiberSystems.FiberSystemHomogeneous k := Desingularization.LogResolution.FiberSystems.fiberSystemHomogeneous_of_baseChangeAndVolume hVol Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv
  have hTC : TangentModelsDifferByTriangularAut k p := tangentModelsDifferByTriangularAut hVC hVol hFH
  have hIsometriesPermuteFibers : IsometriesPermuteFibersOfSeparatingBasis k p :=
    isometriesPermuteFibersOfSeparatingBasis_of_tangentModels hTC (existsVirtualCoordinatesPolydisc (AlgClosedValuedFields.AlgClosedValuedFields.existsOrthoPBasisOfThick p) (AlgClosedValuedFields.AlgClosedValuedFields.taylorMapBound p))
      (Desingularization.LogResolution.ArtinSchreierFlows.thickOfPowMem_of_existsOrthoPBasisOfThick (AlgClosedValuedFields.AlgClosedValuedFields.existsOrthoPBasisOfThick p))
  have hIsometriesTransitive : IsometriesTransitiveOnBlocksOfSeparatingBasis k p := isometriesTransitiveOnBlocksOfSeparatingBasis hVC hFH hTC hIsometriesPermuteFibers
  have hWholeLevel : WholeLevelProperties k p := wholeLevelProperties_of_towerProperties Desingularization.LogResolution.FiberSystems.towerProperties
  have hFZ := Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField (k := k) (p := p)
  have hEx : ExistsDeckOfSameBlockGeneric k p :=
    existsDeckOfSameBlockGeneric_of_wholeLevelProperties hIsometriesPermuteFibers hFZ Desingularization.NonarchimedeanAnalysis.orthoPBasisPreservedBySeparableAdjoin_of_prime hIsometriesTransitive
      Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap Desingularization.LogResolution.FiberSystems.isometryExtends Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (taylorProperties _) hWholeLevel
  exact deckTransformProperties_of_existsDeckOfSameBlockGeneric hIsometriesTransitive (hasAnalyticFramesOfBaseChange_of_isometriesTransitive hIsometriesTransitive Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv) hEx hFZ
end

theorem deckTransformProperties_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.DeckTransformPropertiesAtAllLevels.{u} (ULift.{u} (ZMod p)) p :=
  deckTransformProperties_of_charP (ULift.{u} (ZMod p)) p

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
