module

public import Desingularization.LogResolution.StableChartRefinement.FormalFlow

@[expose] public section

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace InvariantRadius
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def invariantRadiiLeOne (A : FormalFlow L) : Set ℝ≥0 := {t | t ≤ 1 ∧ A.NormNonincreasingOnDisc t}

theorem normNonincreasingOnDisc_of_le (A : FormalFlow L) {s t : ℝ≥0} (h : A.NormNonincreasingOnDisc t) (hst : s ≤ t) : A.NormNonincreasingOnDisc s := by
  intro f e
  calc ‖A.coeff e f‖₊ * s ^ e ≤ ‖A.coeff e f‖₊ * t ^ e := by gcongr
    _ ≤ _ := h f e

theorem normNonincreasingOnDisc_zero (A : FormalFlow L) : A.NormNonincreasingOnDisc 0 := by
  intro f e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, mul_one]
    simp [FormalFlow.coeff, axisCoeff, A.τ0]
  · simp [zero_pow he.ne']

theorem zero_mem_invariantRadiiLeOne (A : FormalFlow L) : (0 : ℝ≥0) ∈ invariantRadiiLeOne A := ⟨zero_le, normNonincreasingOnDisc_zero A⟩

theorem invariantRadiiLeOne_nonempty (A : FormalFlow L) : (invariantRadiiLeOne A).Nonempty := ⟨0, zero_mem_invariantRadiiLeOne A⟩

theorem radius_le_sSup_invariantRadiiLeOne (A : FormalFlow L) : A.radius ≤ sSup (invariantRadiiLeOne A) := min_le_right _ _

theorem radius_le_of_not_normNonincreasingOnDisc (A : FormalFlow L) {t : ℝ≥0} (h : ¬ A.NormNonincreasingOnDisc t) : A.radius ≤ t := by
  refine (radius_le_sSup_invariantRadiiLeOne A).trans (csSup_le (invariantRadiiLeOne_nonempty A) fun s hs => ?_)
  by_contra hlt
  exact h (normNonincreasingOnDisc_of_le A hs.2 ((not_le.mp hlt).le))

end InvariantRadius
end Desingularization.LogResolution.PushedBall
