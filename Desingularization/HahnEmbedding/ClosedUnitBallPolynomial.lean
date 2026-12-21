import Desingularization.HahnEmbedding.GaussPointIsometry
namespace Desingularization.AbsorbingWords.GenericFamilyEvaluation

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

variable (E) in
def closedUnitBall : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem norm_eq_of_norm_sub_lt {a b : E} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a
    rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h
  rcases le_max_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 h)
  · exact le_antisymm h1 h3

end Desingularization.AbsorbingWords.GenericFamilyEvaluation
