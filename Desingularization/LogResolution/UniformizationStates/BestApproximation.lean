module

public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis

@[expose] public section

section FiniteDimensionalApproximation

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace BestApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {N : ℕ}

theorem pi_norm_sub_le_max (x y : Fin N → M) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun i => ?_
  calc ‖(x - y) i‖ = ‖x i - y i‖ := rfl
    _ ≤ max ‖x i‖ ‖y i‖ := by
        simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max (x i) (-y i)
    _ ≤ max ‖x‖ ‖y‖ := max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i)

variable (K' : Subfield M)

theorem exists_forall_le_sub_smul (q : (Fin N → M) → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hsub : ∀ x y, q (x - y) ≤ max (q x) (q y))
    (hsmul : ∀ (a : K') x, q ((a : M) • x) ≤ ‖(a : M)‖ * q x)
    (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (ξ w : Fin N → M) :
    ∃ c : K', ∀ a : K', q (ξ - (c : M) • w) ≤ q (ξ - (a : M) • w) := by
  set f : K' → ℝ := fun a => q (ξ - (a : M) • w) with hf
  have h2 : ∀ a b : K', f b ≤ max (f a) (‖(b : M) - a‖ * q w) := by
    intro a b
    have e : ξ - (b : M) • w = (ξ - (a : M) • w) - (((b - a : K') : M) • w) := by
      rw [Subfield.coe_sub, sub_smul]; abel
    calc f b = q (ξ - (b : M) • w) := rfl
      _ = q ((ξ - (a : M) • w) - (((b - a : K') : M) • w)) := by rw [e]
      _ ≤ max (f a) (q (((b - a : K') : M) • w)) := hsub _ _
      _ ≤ max (f a) (‖(b : M) - a‖ * q w) := by
          refine max_le_max le_rfl ?_
          have := hsmul (b - a) w
          rwa [Subfield.coe_sub] at this
  have h1 : ∀ a b : K', ‖(a : M) - b‖ * q w ≤ max (f a) (f b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [sub_self, norm_zero, zero_mul]; exact le_max_of_le_left (hq0 _)
    have hc : (a - b : K') ≠ 0 := sub_ne_zero.2 hab
    have hcM : ((a - b : K') : M) ≠ 0 := by exact_mod_cast hc
    have e1 : w = (((a - b : K')⁻¹ : K') : M) • (((a - b : K') : M) • w) := by
      rw [smul_smul]; push_cast; rw [inv_mul_cancel₀ (by exact_mod_cast hcM), one_smul]
    have hle : q w ≤ ‖((a - b : K') : M)‖⁻¹ * q (((a - b : K') : M) • w) := by
      conv_lhs => rw [e1]
      have := hsmul (a - b)⁻¹ (((a - b : K') : M) • w)
      simpa [norm_inv] using this
    have e2 : ((a - b : K') : M) • w = (ξ - (b : M) • w) - (ξ - (a : M) • w) := by
      rw [Subfield.coe_sub, sub_smul]; abel
    have hpos : 0 < ‖((a - b : K') : M)‖ := norm_pos_iff.2 hcM
    have h3 : ‖((a - b : K') : M)‖ * q w ≤ q (((a - b : K') : M) • w) := by
      have := mul_le_mul_of_nonneg_left hle hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
    calc ‖(a : M) - b‖ * q w = ‖((a - b : K') : M)‖ * q w := by rw [Subfield.coe_sub]
      _ ≤ q (((a - b : K') : M) • w) := h3
      _ = q ((ξ - (b : M) • w) - (ξ - (a : M) • w)) := by rw [e2]
      _ ≤ max (f b) (f a) := hsub _ _
      _ = max (f a) (f b) := max_comm _ _
  by_cases hw : q w = 0
  · refine ⟨0, fun a => ?_⟩
    have := h2 a 0
    rw [hw, mul_zero, max_eq_left (hq0 _)] at this
    exact this
  have hwpos : 0 < q w := lt_of_le_of_ne (hq0 w) (Ne.symm hw)
  set d := sInf (Set.range f) with hd
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨a, rfl⟩; exact hq0 _⟩
  have hex : ∀ r, d < r → ∃ a, f a < r := by
    intro r hr
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hr
    exact ⟨a, h⟩
  let S : Set (K' × ℝ) := {x | f x.1 ≤ x.2 * q w ∧ d < x.2 * q w}
  have hmemS : ∀ a r, f a < r → d < r → (a, r / q w) ∈ S := by
    intro a r h hr
    refine ⟨?_, ?_⟩ <;> simp only [div_mul_cancel₀ _ hw] <;> linarith
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hex (d + 1) (lt_add_one d)
    exact ⟨_, hmemS a (d + 1) ha (lt_add_one d)⟩
  have hrad : ∀ x ∈ S, 0 ≤ x.2 := by
    intro x hx
    have := le_trans (hq0 _) hx.1
    exact nonneg_of_mul_nonneg_left this hwpos
  have hpair : ∀ x ∈ S, ∀ y ∈ S,
      (Metric.closedBall x.1 x.2 ∩ Metric.closedBall y.1 y.2).Nonempty := by
    intro x hx y hy
    have hd' : ‖(x.1 : M) - y.1‖ ≤ max x.2 y.2 := by
      have h := le_trans (h1 x.1 y.1) (max_le_max hx.1 hy.1)
      rw [← max_mul_of_nonneg _ _ hwpos.le] at h
      exact le_of_mul_le_mul_right h hwpos
    have hdist : dist x.1 y.1 = ‖(x.1 : M) - y.1‖ := by
      rw [dist_eq_norm]; rfl
    rcases le_total x.2 y.2 with hxy | hxy
    · refine ⟨x.1, Metric.mem_closedBall_self (hrad x hx), ?_⟩
      rw [Metric.mem_closedBall, hdist]; exact hd'.trans (max_le hxy le_rfl)
    · refine ⟨y.1, ?_, Metric.mem_closedBall_self (hrad y hy)⟩
      rw [Metric.mem_closedBall, dist_comm, hdist]; exact hd'.trans (max_le le_rfl hxy)
  obtain ⟨c, hc⟩ := hK S hS hpair
  simp only [Set.mem_iInter] at hc
  refine ⟨c, fun a' => ?_⟩
  have hcd : f c ≤ d := by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    obtain ⟨a, ha⟩ := hex r hr
    have hmem := hc _ (hmemS a r ha hr)
    rw [Metric.mem_closedBall] at hmem
    have hdist : dist c a = ‖(c : M) - a‖ := by rw [dist_eq_norm]; rfl
    rw [hdist] at hmem
    calc f c ≤ max (f a) (‖(c : M) - a‖ * q w) := h2 a c
      _ ≤ r := by
          refine max_le ha.le ?_
          calc ‖(c : M) - a‖ * q w ≤ r / q w * q w := mul_le_mul_of_nonneg_right hmem hwpos.le
            _ = r := div_mul_cancel₀ _ hw
  exact hcd.trans (csInf_le hbdd ⟨a', rfl⟩)

end BestApproximation
end Desingularization.LogResolution.AlgClosedValuedFields

end FiniteDimensionalApproximation

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace BestApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {N : ℕ} (K' : Subfield M)

theorem exists_forall_norm_sub_sum_smul_le (hK : Desingularization.AbsorbingWords.SphericallyComplete K') : ∀ (t : ℕ) (v : Fin t → Fin N → M) (ξ : Fin N → M),
    ∃ c : Fin t → K', ∀ c' : Fin t → K',
      ‖ξ - ∑ i, (c i : M) • v i‖ ≤ ‖ξ - ∑ i, (c' i : M) • v i‖ := by
  intro t
  induction t with
  | zero => intro v ξ; exact ⟨Fin.elim0, fun c' => by simp⟩
  | succ t ih =>
    intro v ξ
    choose cst hcst using ih (fun i => v (Fin.castSucc i))
    obtain ⟨q, hqd⟩ : ∃ q : (Fin N → M) → ℝ,
        q = fun x => ‖x - ∑ i, (cst x i : M) • v (Fin.castSucc i)‖ := ⟨_, rfl⟩
    have hq : ∀ x, q x = ‖x - ∑ i, (cst x i : M) • v (Fin.castSucc i)‖ := fun x => by rw [hqd]
    have hq0 : ∀ x, 0 ≤ q x := fun x => by rw [hq]; exact norm_nonneg _
    have hsub : ∀ x y, q (x - y) ≤ max (q x) (q y) := by
      intro x y
      rw [hq, hq, hq]
      calc ‖(x - y) - ∑ i, (cst (x - y) i : M) • v (Fin.castSucc i)‖
          ≤ ‖(x - y) - ∑ i, ((cst x i - cst y i : K') : M) • v (Fin.castSucc i)‖ := hcst _ _
        _ = ‖(x - ∑ i, (cst x i : M) • v (Fin.castSucc i)) -
              (y - ∑ i, (cst y i : M) • v (Fin.castSucc i))‖ := by
            congr 1; simp only [Subfield.coe_sub, sub_smul, Finset.sum_sub_distrib]; abel
        _ ≤ _ := pi_norm_sub_le_max _ _
    have hsmul : ∀ (a : K') x, q ((a : M) • x) ≤ ‖(a : M)‖ * q x := by
      intro a x
      rw [hq, hq]
      calc ‖(a : M) • x - ∑ i, (cst ((a : M) • x) i : M) • v (Fin.castSucc i)‖
          ≤ ‖(a : M) • x - ∑ i, ((a * cst x i : K') : M) • v (Fin.castSucc i)‖ := hcst _ _
        _ = ‖(a : M) • (x - ∑ i, (cst x i : M) • v (Fin.castSucc i))‖ := by
            congr 1; simp only [Subfield.coe_mul, mul_smul, smul_sub, Finset.smul_sum]
        _ = _ := norm_smul _ _
    obtain ⟨c, hc⟩ := exists_forall_le_sub_smul K' q hq0 hsub hsmul hK ξ (v (Fin.last t))
    refine ⟨Fin.snoc (α := fun _ => K') (cst (ξ - (c : M) • v (Fin.last t))) c, fun c' => ?_⟩
    calc ‖ξ - ∑ i, ((Fin.snoc (α := fun _ => K') (cst (ξ - (c : M) • v (Fin.last t))) c i : K') : M) • v i‖
        = q (ξ - (c : M) • v (Fin.last t)) := by
          rw [hq, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          congr 1; abel
      _ ≤ q (ξ - (c' (Fin.last t) : M) • v (Fin.last t)) := hc _
      _ ≤ ‖(ξ - (c' (Fin.last t) : M) • v (Fin.last t)) -
            ∑ i, (c' (Fin.castSucc i) : M) • v (Fin.castSucc i)‖ := by rw [hq]; exact hcst _ _
      _ = ‖ξ - ∑ i, (c' i : M) • v i‖ := by
          rw [Fin.sum_univ_castSucc]; congr 1; abel

end BestApproximation

theorem existsBestApproximation : ExistsBestApproximation.{u} := by
  intro M _ _ K' hK N t v ξ
  exact BestApproximation.exists_forall_norm_sub_sum_smul_le K' hK t v ξ

end Desingularization.LogResolution.AlgClosedValuedFields
