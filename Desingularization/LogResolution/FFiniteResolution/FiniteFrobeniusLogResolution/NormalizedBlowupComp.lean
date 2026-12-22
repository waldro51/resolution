module

public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.PrincipalBoundaryVariety
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealBoundedCharts

@[expose] public section
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

open NormalizedBlowupResolution.GlobalDomination in
theorem normalizedBlowupCompIsNormalizedBlowup (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : NormalizedBlowupCompIsNormalizedBlowup k := by
  intro K _ _ X π J J' hX hπ hJ hJo hJ' hJ'o
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.subalgebraSpecProperties k
  have hV := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.varietyProperties k
  have hId := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.idealSheafProperties k
  have hNb := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupProperties k
  have hCG : ClosureExtensionOfIdeal k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.closureExtensionOfIdeal k
  have hBC : NormalizedBlowupCompEqBlowupMul k := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.StructuralProperties.normalizedBlowupCompEqBlowupMul k
  obtain ⟨d, hd2⟩ := hBC hX hJ hJ'
  obtain ⟨-, hnbl2⟩ := hd2 d le_rfl
  have hvar1 := (hNb.var hX hJ).1
  have hov1 := (hNb.var hX hJ).2.1.1
  have hpull1 := (hId.pull_idl hX (isOpenIn_self hV hvar1) hov1 hJ).1
  have hmul1 := (hId.ops ((hId.ops hpull1 hpull1).2.2.1 d) hJ').1
  refine ⟨extendFromOpen (normalizedBlowup X J) (mulIdeal (powIdeal (pullback X J) d) J'), (hCG hX hvar1 hmul1).1, ?_, hnbl2⟩
  intro R hR h1
  refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
  obtain ⟨hl, R₁, hR₁, hd1⟩ := isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup hB hR'
  have h1₁ := one_mem_of_le_of_one_mem hId hX hπ hR hR₁ (le_of_le_of_dominates hB hV hX hR hR₁ hl hle hd1) h1
  have hp : (1 : K) ∈ pullback X J R' := Submodule.subset_span ⟨R₁, hR₁, hd1, hJo R₁ hR₁ h1₁⟩
  have hpπ : (1 : K) ∈ pullback X π R' := Submodule.subset_span ⟨R₁, hR₁, hd1, h1₁⟩
  exact one_mem_spanIn_mul_of_one_mem (one_mem_span_pow_of_one_mem hp d) (hJ'o R' hR' hpπ)

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution

end
