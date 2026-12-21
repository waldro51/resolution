module

public import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
public import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
public import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
public import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
public import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
public import Desingularization.LogResolution.ValuationCharts.CenterLocalization
public import Desingularization.LogResolution.ValuationCharts.NearnessBounds
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion

@[expose] public section

open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem perronPositiveBasis : PerronPositiveBasis := Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis

theorem existsPositiveLatticeBasis : ExistsPositiveLatticeBasis := existsPositiveLatticeBasis_of_perronPositiveBasis perronPositiveBasis

omit [IsAlgClosed Ω] in
theorem existsMonomialBasis : ExistsMonomialBasis Ω w := existsMonomialBasis_of_existsPositiveLatticeBasis existsPositiveLatticeBasis

theorem chartParamsSpanAndTrdeg_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ChartParamsSpanAndTrdeg k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.chartCoordsSpanPBasis_of_charP p hk

theorem coordIdealsPrime_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : CoordIdealsPrime k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.coordIdealIsPrime_of_charP p hk

theorem chartMonomialProperties_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ChartMonomialProperties k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.monomialProperties_of_charP p hk

theorem chartGOfDenOver_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ValuationChartDenominatorsOver k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk

theorem toricRefinement_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : ToricRefinement k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  intro K C Ψ hΨ
  obtain ⟨C', h1, h2, -, h3⟩ := LocalUniformizationCharts.existsToricRefinement_of_charP (w := w) p hk K C Ψ hΨ
  exact ⟨C', h1, h2, h3⟩

theorem localMonomializationOneModelDirected_of_isTrivialOn (hw : Henselization.IsTrivialOn k Ω w) : LocalMonomializationOneModelDirected k Ω w := by
  obtain ⟨p, _, _, hk⟩ := exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField
