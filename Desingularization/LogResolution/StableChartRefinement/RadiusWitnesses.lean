module

public import Desingularization.LogResolution.StableChartRefinement.ChartCast

@[expose] public section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

-- Tightness only requires the input to be monomial. For a non-tight flow
-- below its cap, the quotient alone controls the change of radius.
theorem exists_radius_witness {L : IntermediateField k Ω} (A : FormalFlow L)
    (hth : 0 < A.radius) {γ : ℝ≥0} (hγ : 1 < γ) :
    ∃ w : L,
      (A.IsTightAt A.radius → A.radius < A.cap → ∃ e : ℕ, 0 < e ∧ (w : Ω) ≠ 0 ∧
        ‖A.coeff e w‖₊ * A.radius ^ e = ‖(w : Ω)‖₊) ∧
      (¬ A.IsTightAt A.radius → A.radius < A.cap → ∃ (f : L) (e : ℕ),
        1 < ‖A.coeff e f / (f : Ω)‖₊ * (A.radius * γ) ^ e ∧ A.coeff e f / (f : Ω) = (w : Ω)) := by
  by_cases hc : A.radius < A.cap
  · by_cases ht : A.IsTightAt A.radius
    · obtain ⟨f, e, he, hf, heq⟩ := ht
      exact ⟨f, fun _ _ => ⟨e, he, hf, heq⟩, fun h => (h ⟨f, e, he, hf, heq⟩).elim⟩
    · obtain ⟨f, e, hfe⟩ := exists_large_coeff_ratio_of_radius_lt_cap A hth hc hγ
      exact ⟨PowerSeries.coeff e (A.τ f) / f, fun h => absurd h ht, fun _ _ => ⟨f, e, hfe, rfl⟩⟩
  · exact ⟨0, fun _ h => absurd h hc, fun _ h => absurd h hc⟩

end PushedRefinement
end Desingularization.LogResolution.PushedBall

end
