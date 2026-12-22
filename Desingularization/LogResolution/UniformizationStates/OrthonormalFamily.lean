module

public import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound
public import Desingularization.LogResolution.UniformizationStates.BestApproximation

@[expose] public section

section UnitBallResidueField

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_add_le_max (x y : Ω) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

variable (Ω) in
def unitBall : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_unitBall {x : Ω} : x ∈ unitBall Ω ↔ ‖x‖ ≤ 1 := Iff.rfl

variable (Ω) in
def maximalIdeal : Ideal (unitBall Ω) where
  carrier := {x | ‖(x : Ω)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    calc ‖(c : Ω)‖ * ‖(x : Ω)‖ ≤ 1 * ‖(x : Ω)‖ :=
          mul_le_mul_of_nonneg_right c.2 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_maximalIdeal {x : unitBall Ω} : x ∈ maximalIdeal Ω ↔ ‖(x : Ω)‖ < 1 := Iff.rfl

instance instIsMaximalMaximalIdeal : (maximalIdeal Ω).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_maximalIdeal], fun J x _ hx hxJ => ?_⟩
  have h1 : ‖(x : Ω)‖ = 1 := le_antisymm x.2 (not_lt.1 hx)
  have hx0 : (x : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hi : (x : Ω)⁻¹ ∈ unitBall Ω := by rw [mem_unitBall, norm_inv, h1, inv_one]
  have : (1 : unitBall Ω) = ⟨_, hi⟩ * x := by ext; simp [hx0]
  rw [this]; exact J.mul_mem_left _ hxJ

variable (Ω) in
abbrev residueField : Type u := unitBall Ω ⧸ maximalIdeal Ω

noncomputable instance instFieldResidueField : Field (residueField Ω) := Ideal.Quotient.field _

noncomputable def residue (x : Ω) : residueField Ω :=
  if h : ‖x‖ ≤ 1 then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

theorem residue_eq_quotientMk {x : Ω} (h : ‖x‖ ≤ 1) : residue x = Ideal.Quotient.mk (maximalIdeal Ω) ⟨x, h⟩ := by
  simp [residue, h]

theorem quotientMk_eq_residue (x : unitBall Ω) : Ideal.Quotient.mk (maximalIdeal Ω) x = residue (x : Ω) := by
  rw [residue_eq_quotientMk x.2]

theorem residue_eq_zero_iff {x : Ω} (h : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq_quotientMk h, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal]

theorem residue_zero : residue (0 : Ω) = 0 := (residue_eq_zero_iff (by simp)).2 (by simp)

theorem residue_one : residue (1 : Ω) = 1 := by
  rw [residue_eq_quotientMk (by simp)]; exact map_one _

theorem residue_add {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have h := map_add (Ideal.Quotient.mk (maximalIdeal Ω)) (⟨x, hx⟩ : unitBall Ω) ⟨y, hy⟩
  rw [quotientMk_eq_residue, quotientMk_eq_residue, quotientMk_eq_residue] at h; exact h

theorem residue_mul {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have h := map_mul (Ideal.Quotient.mk (maximalIdeal Ω)) (⟨x, hx⟩ : unitBall Ω) ⟨y, hy⟩
  rw [quotientMk_eq_residue, quotientMk_eq_residue, quotientMk_eq_residue] at h; exact h

theorem residue_neg {x : Ω} (hx : ‖x‖ ≤ 1) : residue (-x) = - residue x := by
  have h := map_neg (Ideal.Quotient.mk (maximalIdeal Ω)) (⟨x, hx⟩ : unitBall Ω)
  rw [quotientMk_eq_residue, quotientMk_eq_residue] at h; exact h

theorem residue_sub {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, sub_eq_add_neg]

theorem residue_eq_residue_iff {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff ((norm_sub_le_max x y).trans (max_le hx hy))]

theorem norm_eq_one_of_residue_ne_zero {x : Ω} (hx : ‖x‖ ≤ 1) (h : residue x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun h' => h ((residue_eq_zero_iff hx).2 h'))

theorem residue_ne_zero {x : Ω} (h : ‖x‖ = 1) : residue x ≠ 0 := by
  rw [Ne, residue_eq_zero_iff h.le, h]; exact lt_irrefl 1

theorem residue_inv {x : Ω} (h : ‖x‖ = 1) : residue x⁻¹ = (residue x)⁻¹ := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, h, inv_one]
  exact eq_inv_of_mul_eq_one_left (by rw [← residue_mul hi h.le, inv_mul_cancel₀ hx0, residue_one])

theorem residue_pow {x : Ω} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

theorem norm_sum_le_one {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ t, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem norm_prod_le_one {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ t, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

theorem residue_sum {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ t, f i) = ∑ i ∈ t, residue (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self _ _))
        (norm_sum_le_one _ _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem residue_prod {ι : Type*} (t : Finset ι) (f : ι → Ω) (h : ∀ i ∈ t, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ t, f i) = ∏ i ∈ t, residue (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_mul (h a (Finset.mem_insert_self _ _))
        (norm_prod_le_one _ _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end UnitBallResidueField

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def residueSubfield (S : Subfield Ω) : Subfield (residueField Ω) where
  carrier := {z | ∃ x ∈ S, ‖x‖ ≤ 1 ∧ residue x = z}
  zero_mem' := ⟨0, S.zero_mem, by simp, residue_zero⟩
  one_mem' := ⟨1, S.one_mem, by simp, residue_one⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, S.add_mem hx hy, (norm_add_le_max x y).trans (max_le hx1 hy1), residue_add hx1 hy1⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    refine ⟨x * y, S.mul_mem hx hy, ?_, residue_mul hx1 hy1⟩
    rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hy1
  neg_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    exact ⟨-x, S.neg_mem hx, by rwa [norm_neg], residue_neg hx1⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    rcases hx1.lt_or_eq with h | h
    · rw [(residue_eq_zero_iff hx1).2 h, inv_zero]; exact ⟨0, S.zero_mem, by simp, residue_zero⟩
    · exact ⟨x⁻¹, S.inv_mem hx, by rw [norm_inv, h, inv_one], residue_inv h⟩

theorem residue_mem_residueSubfield {S : Subfield Ω} {x : Ω} (hx : x ∈ S) (h1 : ‖x‖ ≤ 1) : residue x ∈ residueSubfield S :=
  ⟨x, hx, h1, rfl⟩

def IsOrthonormalFamily (K₀ : Subfield Ω) {D : ℕ} (y : Fin D → Ω) : Prop :=
  ∀ (c : Fin D → K₀) (i : Fin D), ‖(c i : Ω)‖ ≤ ‖∑ j, (c j : Ω) * y j‖

theorem linearIndependent_residue_of_isOrthonormalFamily {K₀ : Subfield Ω} {D : ℕ} {y : Fin D → Ω} (hy : IsOrthonormalFamily K₀ y)
    (hy1 : ∀ i, ‖y i‖ ≤ 1) : LinearIndependent (residueSubfield K₀) (fun i => residue (y i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  have hc : ∀ j, ∃ x : Ω, x ∈ K₀ ∧ ‖x‖ ≤ 1 ∧ residue x = (g j : residueField Ω) := fun j => (g j).2
  choose c hcK hc1 hcr using hc
  have hsum : residue (∑ j, c j * y j) = 0 := by
    rw [residue_sum _ _ fun j _ => by rw [norm_mul]; exact mul_le_one₀ (hc1 j) (norm_nonneg _) (hy1 j)]
    rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [residue_mul (hc1 j) (hy1 j), hcr j]; rfl
  have hlt : ‖∑ j, c j * y j‖ < 1 :=
    (residue_eq_zero_iff (norm_sum_le_one _ _ fun j _ => by
      rw [norm_mul]; exact mul_le_one₀ (hc1 j) (norm_nonneg _) (hy1 j))).1 hsum
  have hci : ‖c i‖ = 1 := norm_eq_one_of_residue_ne_zero (hc1 i) (by
    rw [hcr i]; intro h; exact hgi (Subtype.ext h))
  have := hy (fun j => ⟨c j, hcK j⟩) i
  simp only at this
  linarith

theorem exists_best_approximation_of_sphericallyComplete {K₀ : Subfield Ω} (hK : Desingularization.AbsorbingWords.SphericallyComplete K₀) {t : ℕ} (w : Fin t → Ω) (ξ : Ω) :
    ∃ c : Fin t → K₀, ∀ c' : Fin t → K₀,
      ‖ξ - ∑ i, (c i : Ω) * w i‖ ≤ ‖ξ - ∑ i, (c' i : Ω) * w i‖ := by
  obtain ⟨c, hc⟩ := existsBestApproximation Ω K₀ hK 1 t (fun i _ => w i) (fun _ => ξ)
  refine ⟨c, fun c' => ?_⟩
  have key : ∀ d : Fin t → K₀, ‖(fun _ : Fin 1 => ξ) - ∑ i, (d i : Ω) • (fun _ : Fin 1 => w i)‖ =
      ‖ξ - ∑ i, (d i : Ω) * w i‖ := by
    intro d
    have : (fun _ : Fin 1 => ξ) - ∑ i, (d i : Ω) • (fun _ : Fin 1 => w i) =
        fun _ => ξ - ∑ i, (d i : Ω) * w i := by
      ext; simp [Finset.sum_apply]
    rw [this, pi_norm_const]
  rw [← key, ← key]; exact hc c'

theorem subfield_smul_eq_mul {K₀ : Subfield Ω} (c : K₀) (x : Ω) : c • x = (c : Ω) * x := rfl

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_isOrthonormalFamily_norm_eq_one_mem_span {K₀ : Subfield Ω} (hK : Desingularization.AbsorbingWords.SphericallyComplete K₀)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) :
    ∀ (D : ℕ) (w : Fin D → Ω), LinearIndependent K₀ w →
      ∃ y : Fin D → Ω, (∀ i, ‖y i‖ = 1) ∧ IsOrthonormalFamily K₀ y ∧ ∀ i, y i ∈ Submodule.span K₀ (Set.range w) := by
  intro D
  induction D with
  | zero => intro w _; exact ⟨Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i => i.elim0⟩
  | succ D ih =>
    intro w hw
    rw [← Fin.snoc_init_self w, linearIndependent_finSnoc] at hw
    obtain ⟨y', hy1, hyo, hys⟩ := ih _ hw.1
    obtain ⟨c, hc⟩ := exists_best_approximation_of_sphericallyComplete hK y' (w (Fin.last D))
    set r := w (Fin.last D) - ∑ i, (c i : Ω) * y' i with hr
    have hspan : ∀ i, y' i ∈ Submodule.span K₀ (Set.range (Fin.init w)) := hys
    have hr0 : r ≠ 0 := by
      intro h0
      apply hw.2
      have : w (Fin.last D) = ∑ i, c i • y' i := by
        rw [sub_eq_zero] at h0; rw [h0]; rfl
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hspan i)
    have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr0
    obtain ⟨l, hlK, hln⟩ := honto ‖r‖ (norm_nonneg _)
    have hl0 : l ≠ 0 := by intro h; rw [h, norm_zero] at hln; exact hrn hln.symm
    have hyl : ‖r / l‖ = 1 := by rw [norm_div, hln, div_self hrn]
    refine ⟨Fin.snoc y' (r / l), fun i => ?_, ?_, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact hyl
      · rw [Fin.snoc_castSucc]; exact hy1 j
    · intro c' i
      set a := ∑ j : Fin D, (c' (Fin.castSucc j) : Ω) * y' j with ha
      set b := (c' (Fin.last D) : Ω) * (r / l) with hb
      have hsum : ∑ j, (c' j : Ω) * Fin.snoc (α := fun _ => Ω) y' (r / l) j = a + b := by
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rfl
      rw [hsum]
      have hbn : ‖b‖ ≤ ‖a + b‖ := by
        by_cases hμ : (c' (Fin.last D) : Ω) = 0
        · rw [hb, hμ, zero_mul, norm_zero]; exact norm_nonneg _
        set μ := c' (Fin.last D)
        have hμ' : μ ≠ 0 := fun h => hμ (by rw [h]; rfl)
        let l' : K₀ := ⟨l, hlK⟩
        let c'' : Fin D → K₀ := fun j => c j - (l' / μ) * c' (Fin.castSucc j)
        have h1 := hc c''
        have hcoe : ∀ j, ((c'' j : K₀) : Ω) = (c j : Ω) - (l / (μ : Ω)) * (c' (Fin.castSucc j) : Ω) := by
          intro j; simp [c'', l']
        have hid : w (Fin.last D) - ∑ j, (c'' j : Ω) * y' j = r + (l / (μ : Ω)) * a := by
          simp only [hcoe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hr, ha]
          ring
        rw [hid] at h1
        have hab : a + b = ((μ : Ω) / l) * (r + (l / (μ : Ω)) * a) := by
          rw [hb]; field_simp; ring
        have hbμ : ‖b‖ = ‖(μ : Ω)‖ := by rw [hb, norm_mul, hyl, mul_one]
        rw [hbμ, hab, norm_mul, norm_div, hln]
        calc ‖(μ : Ω)‖ = ‖(μ : Ω)‖ / ‖r‖ * ‖r‖ := by field_simp
          _ ≤ ‖(μ : Ω)‖ / ‖r‖ * ‖r + l / (μ : Ω) * a‖ := by gcongr
      have han : ‖a‖ ≤ ‖a + b‖ := by
        calc ‖a‖ = ‖(a + b) - b‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖a + b‖ := (norm_sub_le_max _ _).trans (max_le le_rfl hbn)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have : ‖b‖ = ‖(c' (Fin.last D) : Ω)‖ := by rw [hb, norm_mul, hyl, mul_one]
        rw [← this]; exact hbn
      · exact (hyo (fun j => c' (Fin.castSucc j)) j).trans han
    · have hmono : Submodule.span K₀ (Set.range (Fin.init w)) ≤
          Submodule.span K₀ (Set.range w) :=
        Submodule.span_mono (by
          rintro _ ⟨j, rfl⟩; exact ⟨Fin.castSucc j, rfl⟩)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        have hlast : w (Fin.last D) ∈ Submodule.span K₀ (Set.range w) :=
          Submodule.subset_span ⟨Fin.last D, rfl⟩
        have hsm : ∑ i, (c i : Ω) * y' i ∈ Submodule.span K₀ (Set.range w) :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (hmono (hspan i))
        have : r / l = ((⟨l, hlK⟩ : K₀)⁻¹) • r := by
          rw [subfield_smul_eq_mul, div_eq_inv_mul]; rfl
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hlast hsm)
      · rw [Fin.snoc_castSucc]; exact hmono (hspan j)

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
