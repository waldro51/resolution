module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

def ValuationChartsOverFFiniteOfThickUniformization (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ n, Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) → ∀ (k : Type u) [Field k] [CharP k p] [Desingularization.LogResolution.FFiniteCharPos k], ∀ n, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartsAlongAxesAfterGaussExtension k n

def ToricRefinementAtValuationsOverFFinite : Prop := ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement k

def FramesReturnOverFFiniteGround : Prop := ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

end
