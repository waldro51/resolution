module

public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.NormalizedBlowupIdeals

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

open Desingularization.LogResolution.LocallyPrincipalBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

universe u

theorem principal_snc_of_isSimpleNormalCrossingsAt {k K : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] {X : Scheme.{u}} [IsIntegral X]
    [QuasiSeparatedSpace X] (M₀ : FunctionFieldModel X k K) (B : Closeds X) (x : X)
    (hx : StrictLogResolution.IsSimpleNormalCrossingsAt X (B : Set X) x) :
    let I₀ := Scheme.IdealSheafData.vanishingIdeal B
    IsPrincipalAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) ∧
      IsSimpleNormalCrossingsAt (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra x) := by
  intro I₀
  obtain ⟨m, z, S, ⟨hspan, hdim⟩, hD⟩ := StrictNormalCrossings.local_equation_of_simple B x hx
  have hreg := hx.1
  let R := M₀.stalkSubalgebra x
  let e := VarietyCharts.stalkEquiv M₀ x
  let g := ∏ i ∈ S, z i
  have hprin := (PrincipalBlowupIdeals.model_ideal_eq_span_iff M₀ I₀ x g).mpr hD
  refine ⟨⟨_, hprin⟩, ?_⟩
  have hpt : IsPoint R := RegularLocalStalks.isPoint_stalkSubalgebra_of_isRegularLocalRing M₀ x hreg
  haveI hRreg : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv e
  refine ((Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogChartProperties.sncIffRegularMonomialBoundary k) K (M₀.idealOfSheaf I₀) R hpt).2 ⟨hRreg, m, fun i => e (z i), S, ?_, ?_, ?_⟩
  · rw [show (Set.range fun i => e (z i)) = e '' Set.range z from Set.range_comp e z,
      ← Ideal.map_span, hspan, IsLocalRing.map_ringEquiv_maximalIdeal]
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hdim.symm
  · have hp : (∏ i ∈ S, e (z i) : R) = e g := (map_prod e z S).symm
    rw [hp, hprin]
    ext f
    simp only [radicalIn, spanIn, Set.mem_ofPred_eq, Submodule.span_eq]
    rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

end
