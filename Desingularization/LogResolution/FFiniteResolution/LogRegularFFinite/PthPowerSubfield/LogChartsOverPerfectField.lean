module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesGenerate
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
public import Desingularization.LogResolution.LogChartAlgebra.NormalizedBlowupCharts
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogMonomialNonunit
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogChartRingSaturation
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.MonomialIsUnitMulLogMonomial
public import Desingularization.CommutativeAlgebra.Saturation
public import Desingularization.CommutativeAlgebra.StarSubdivisionDefs
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.WeakLogChartRingPointsGood
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SplitMonoidChart
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.GoodPointNormality
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.RegularPointIsGood
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.OpenRegularLocus
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorusBlowupGood
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordUnitMonomialExponent
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ChartUnitExponentFaceClosure
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.NormalizationFiniteness
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogChartRingPointsGood
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.FaceComplementPrime
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ChartPointOfFace

@[expose] public section

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

universe u

section
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ringExpChar_prime_and_charP : (ringExpChar k).Prime ∧ CharP k (ringExpChar k) := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos

theorem logCoordPBasisTaylorIntegral : LogCoordPBasisTaylorIntegral k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact logCoordPBasisTaylorIntegral_of_frobeniusFinite k (ringExpChar k)

theorem logChartRingPBasisTaylorIntegral : LogChartRingPBasisTaylorIntegral k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact logChartRingPBasisTaylorIntegral_of_frobeniusFinite k (ringExpChar k)

theorem goodPointHasLogChartRing : GoodPointHasLogChartRing k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral k (ringExpChar k) (logCoordPBasisTaylorIntegral k)

theorem weakLogChartRingPointsGood : WeakLogChartRingPointsGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.weakLogChartRingPointsGood k (ringExpChar k)

theorem taylorMapExistsUnique_of_existsUniqueTaylorMap (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k)) : TaylorMapExistsUnique k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.taylorMapExistsUnique_of_existsUniqueTaylorMap k (ringExpChar k) hT

theorem logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k)) : LogChartRingTaylorExistsUnique k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap k (ringExpChar k) hT

theorem logChartRingAdjoinSaturated_of_weakLogChartRingPointsGood (hCG : WeakLogChartRingPointsGood k) (hNG : GoodPointIsNormalOfFG k) : LogChartRingAdjoinSaturated k :=
  logChartRingAdjoinSaturated_of_localizationAxioms k (Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k) hCG hNG

theorem existsUniqueTaylorMap : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k) := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (ringExpChar k)

theorem taylorMapExistsUnique : TaylorMapExistsUnique k := taylorMapExistsUnique_of_existsUniqueTaylorMap k (existsUniqueTaylorMap k)

theorem logChartRingTaylorExistsUnique : LogChartRingTaylorExistsUnique k := logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap k (existsUniqueTaylorMap k)

theorem monomialIsUnitMulLogMonomial_of_existsUniqueTaylorMap (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k)) (hML : TaylorStableIdealIsMonomial k) : MonomialIsUnitMulLogMonomial k :=
  monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial k (Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k) (taylorMapExistsUnique_of_existsUniqueTaylorMap k hT) hML

theorem monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial (hML : TaylorStableIdealIsMonomial k) : MonomialIsUnitMulLogMonomial k := monomialIsUnitMulLogMonomial_of_existsUniqueTaylorMap k (existsUniqueTaylorMap k) hML

theorem splitMonoidChartGood_of_goodPointIsNormalOfFG (hNG : GoodPointIsNormalOfFG k) : SplitMonoidChartGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @splitMonoidChartGood_of_frobeniusFinite k _ _ (ringExpChar k) _ _ (weakLogChartRingPointsGood k) hNG

theorem logChartRingAdjoinSaturated_of_goodPointIsNormalOfFG (hNG : GoodPointIsNormalOfFG k) : LogChartRingAdjoinSaturated k := logChartRingAdjoinSaturated_of_weakLogChartRingPointsGood k (weakLogChartRingPointsGood k) hNG

theorem goodPointIsNormalOfFG : GoodPointIsNormalOfFG k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact goodPointIsNormalOfFG_of_charP k (ringExpChar k)

theorem splitMonoidChartGood : SplitMonoidChartGood k := splitMonoidChartGood_of_goodPointIsNormalOfFG k (goodPointIsNormalOfFG k)

theorem logChartRingAdjoinSaturated : LogChartRingAdjoinSaturated k := logChartRingAdjoinSaturated_of_goodPointIsNormalOfFG k (goodPointIsNormalOfFG k)

theorem taylorStableIdealIsMonomial : TaylorStableIdealIsMonomial k := taylorStableIdealIsMonomial_of_fFiniteCharPos k

theorem monomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k := monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial k (taylorStableIdealIsMonomial k)

theorem regularPointIsGood : RegularPointIsGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.regularPointIsGood k (ringExpChar k)

theorem sncIffRegularMonomialBoundary_of_pDegreeAddTrdeg (hPF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} (ringExpChar k)) : SncIffRegularMonomialBoundary k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.sncIffRegularMonomialBoundary_of_pDegreeAddTrdeg k (ringExpChar k) hPF

theorem torusBlowupGood_of_invariantPartIsLogChart (hHomogeneousLogCoordsExist : HomogeneousLogCoordinatesExist k) (hInvariantPartLogChart : InvariantPartIsLogChart k) : TorusBlowupGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @torusBlowupGood_of_splitMonoidChartGood k _ _ (ringExpChar k) _ _ (splitMonoidChartGood k) hHomogeneousLogCoordsExist hInvariantPartLogChart

theorem logCoordUnitMonomialExponentZero : LogCoordUnitMonomialExponentZero k := logCoordUnitMonomialExponentZero_of_logCoordPBasisTaylorIntegral k (logCoordPBasisTaylorIntegral k)

theorem chartUnitExponentMemFaceClosure : ChartUnitExponentMemFaceClosure k := chartUnitExponentMemFaceClosure_of_logChartRingPBasisTaylorIntegral k (logChartRingPBasisTaylorIntegral k)

theorem freeCoordinatesEmptyOfMonomialRadical : FreeCoordinatesEmptyOfMonomialRadical k := freeCoordinatesEmptyOfMonomialRadical_of_monomialIsUnitMulLogMonomial k (logCoordPBasisTaylorIntegral k) (monomialIsUnitMulLogMonomial k)

theorem logChartRingPointsGood : LogChartRingPointsGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact logChartRingPointsGood_of_logChartRingPBasisTaylorIntegral k (ringExpChar k) (logChartRingPBasisTaylorIntegral k)

theorem faceComplementSpanIsPrime : FaceComplementSpanIsPrime k := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.faceComplementSpanIsPrime k

theorem chartExistsPointOfFace : ChartExistsPointOfFace k := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.chartExistsPointOfFace k

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties
