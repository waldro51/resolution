module

public import Desingularization.HahnEmbedding.GaussPointIsometry

@[expose] public section

section ClosedUnitBallPolynomial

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

end ClosedUnitBallPolynomial

section NewtonSequence

open Set Filter Topology

namespace Desingularization.AbsorbingWords.GenericFamilyEvaluation

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

theorem inv_mem_of_norm_sub_lt (C : Subring E) (hC : IsClosed (C : Set E)) {w w₀ : E} (hw : w ∈ C)
    (hi : w₀⁻¹ ∈ C) (hn : ‖w₀‖ = 1) (hd : ‖w - w₀‖ < 1) : w⁻¹ ∈ C := by
  have hw₀ : w₀ ≠ 0 := by rintro rfl; simp at hn
  have hwn : ‖w‖ = 1 := by rw [← hn]; exact norm_eq_of_norm_sub_lt (by rwa [hn])
  have hw0 : w ≠ 0 := by rintro rfl; simp at hwn
  set ε := 1 - w₀⁻¹ * w with hεdef
  have hεe : ε = w₀⁻¹ * (w₀ - w) := by rw [hεdef, mul_sub, inv_mul_cancel₀ hw₀]
  have hε : ‖ε‖ < 1 := by
    rw [hεe, norm_mul, norm_inv, hn, inv_one, one_mul, norm_sub_rev]; exact hd
  have hεC : ε ∈ C := C.sub_mem C.one_mem (C.mul_mem hi hw)
  have hne : ε ≠ 1 := by
    intro h; rw [h, norm_one] at hε; exact lt_irrefl _ hε
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, ε ^ i) atTop (𝓝 ((0 - 1) / (ε - 1))) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hε).sub_const 1).div_const (ε - 1)
    refine this.congr fun n => ?_
    rw [geom_sum_eq hne]
  have hL : (0 - 1) / (ε - 1) ∈ C := hC.mem_of_tendsto hlim
    (Eventually.of_forall fun n => C.sum_mem fun i _ => C.pow_mem hεC i)
  have : w⁻¹ = (0 - 1) / (ε - 1) * w₀⁻¹ := by
    have h1 : ε - 1 = -(w₀⁻¹ * w) := by rw [hεdef]; ring
    rw [h1, zero_sub, neg_div_neg_eq, one_div, mul_inv, inv_inv, mul_comm w₀, mul_assoc,
      mul_inv_cancel₀ hw₀, mul_one]
  rw [this]
  exact C.mul_mem hL hi

end Desingularization.AbsorbingWords.GenericFamilyEvaluation

end NewtonSequence
