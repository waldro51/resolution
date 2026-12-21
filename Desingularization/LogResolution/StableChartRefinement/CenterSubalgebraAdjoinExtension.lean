module

public import Desingularization.LogResolution.StableChartRefinement.EvaluationOnAdjoin

@[expose] public section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_centerSubalgebra_point_eq_one (B : Subalgebra k Ω) (π : centerSubalgebra (normValuation Ω) B →ₐ[k] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1)
    (h : Ω) (hh : h ∈ B) (h1 : ‖h‖₊ = 1) : ‖π ⟨h, le_centerSubalgebra B hh⟩‖ = 1 := by
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  have hi : h⁻¹ ∈ centerSubalgebra (normValuation Ω) B := ⟨1, one_mem _, h, hh, h1, by simp⟩
  have hm : (⟨h, le_centerSubalgebra B hh⟩ : centerSubalgebra (normValuation Ω) B) * ⟨h⁻¹, hi⟩ = 1 := Subtype.ext (by simp [h0])
  have e := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at e
  nlinarith [hπ ⟨h, le_centerSubalgebra B hh⟩, hπ ⟨h⁻¹, hi⟩, norm_nonneg (π ⟨h, le_centerSubalgebra B hh⟩),
    norm_nonneg (π ⟨h⁻¹, hi⟩)]

end MonomialElements
end Desingularization.LogResolution.PushedBall
