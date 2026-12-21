import Desingularization.LogResolution.StableChartRefinement.PushedChartConditions
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PresentedFunction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem normValuation_apply (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem mem_centerLocalization_of_mem {B : Subalgebra k Ω} {f : Ω} (hf : f ∈ B) : f ∈ centerLocalization (normValuation Ω) B :=
  ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem existsGenerators [Desingularization.LogResolution.IsPerfectPrimeField k] : ExistsGenerators (X := X) (Y := Y) := by
  intro Z
  obtain ⟨B, hB, hR⟩ := Z.chart_isCenterOfFiniteType
  obtain ⟨s, hs⟩ := hB.exists_finset_eq_adjoin_union
  have hmem : ∀ y ∈ s, ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb f = y := fun y hy =>
    AlgHom.mem_fieldRange.1 (hB.le_toSubalgebra (hs ▸ Algebra.subset_adjoin (Or.inr hy)))
  choose! g hg using hmem
  refine ⟨s.image g, ?_⟩
  have himg : (fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg (s.image g)) = (Y.pushedGround : Set Ω) ∪ (s : Set Ω) := by
    rw [Desingularization.LogResolution.PushedBall.groundUnion, Set.image_union, ← Z.movedGround_extendedPoint]
    congr 1
    ext y; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [hg z hz]; exact hz
    · intro hy; exact ⟨g y, ⟨y, hy, rfl⟩, hg y hy⟩
  unfold IsChartRingGenerator; rw [himg, ← hs]; exact hR

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
