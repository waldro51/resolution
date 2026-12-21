import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem exists_sub_mem_map_maximalIdeal_pow (N : ℕ) (x : LocalCompletion A) :
    ∃ a : A, x - algebraMap A (LocalCompletion A) a ∈ ((maximalIdeal A) ^ N).map (algebraMap A (LocalCompletion A)) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (maximalIdeal A) A N x)
  refine ⟨a, ?_⟩
  have hker : x - algebraMap A (LocalCompletion A) a ∈
      (AdicCompletion.eval (maximalIdeal A) A N).ker := by
    rw [LinearMap.mem_ker, map_sub, ← ha, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]
    simp
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (maximalIdeal A).fg_of_isNoetherianRing,
    Ideal.smul_top_eq_map] at hker
  exact hker

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion
