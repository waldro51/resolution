module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

section UltralimitNorm

open Filter Topology

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  (U : Ultrafilter ι)

def IsBoundedFamily (x : ∀ a, H a) : Prop := ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C

noncomputable def ultralimitNorm (x : ∀ a, H a) : ℝ := limUnder (U : Filter ι) (fun a => ‖x a‖)

lemma tendsto_norm_ultralimitNorm {x : ∀ a, H a} (hx : IsBoundedFamily x) :
    Tendsto (fun a => ‖x a‖) U (𝓝 (ultralimitNorm U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C, hC⟩ := hx
  have hle : (↑(U.map (fun a => ‖x a‖)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun a => ⟨norm_nonneg _, hC a⟩
  obtain ⟨b, -, hb⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (fun a => ‖x a‖)) hle
  exact ⟨b, by rw [Ultrafilter.coe_map] at hb; exact hb⟩

lemma ultralimitNorm_eq_of_tendsto {x : ∀ a, H a} (hx : IsBoundedFamily x) {b : ℝ}
    (h : Tendsto (fun a => ‖x a‖) U (𝓝 b)) : ultralimitNorm U x = b :=
  tendsto_nhds_unique (tendsto_norm_ultralimitNorm U hx) h

lemma isBoundedFamily_zero : IsBoundedFamily (0 : ∀ a, H a) := ⟨0, fun a => by simp⟩

lemma isBoundedFamily_one : IsBoundedFamily (1 : ∀ a, H a) := ⟨1, fun a => by simp⟩

lemma isBoundedFamily_neg {x : ∀ a, H a} (hx : IsBoundedFamily x) : IsBoundedFamily (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun a => by rw [Pi.neg_apply, norm_neg]; exact hC a⟩

lemma isBoundedFamily_add {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : IsBoundedFamily (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨max C D, fun a => ?_⟩
  rw [Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hC a) (hD a))

lemma isBoundedFamily_mul {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : IsBoundedFamily (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C * D, fun a => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC a) (hD a) (norm_nonneg _) ((norm_nonneg _).trans (hC a))

lemma isBoundedFamily_sub {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : IsBoundedFamily (x - y) := by
  rw [sub_eq_add_neg]; exact isBoundedFamily_add hx (isBoundedFamily_neg hy)

lemma ultralimitNorm_mul {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : ultralimitNorm U (x * y) = ultralimitNorm U x * ultralimitNorm U y :=
  ultralimitNorm_eq_of_tendsto U (isBoundedFamily_mul hx hy) (((tendsto_norm_ultralimitNorm U hx).mul (tendsto_norm_ultralimitNorm U hy)).congr
    fun a => by simp [norm_mul])

lemma ultralimitNorm_add_le_max {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : ultralimitNorm U (x + y) ≤ max (ultralimitNorm U x) (ultralimitNorm U y) :=
  le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm U (isBoundedFamily_add hx hy))
    ((tendsto_norm_ultralimitNorm U hx).max (tendsto_norm_ultralimitNorm U hy))
    (Eventually.of_forall fun a => IsUltrametricDist.norm_add_le_max (x a) (y a))

lemma ultralimitNorm_nonneg {x : ∀ a, H a} (hx : IsBoundedFamily x) : 0 ≤ ultralimitNorm U x :=
  ge_of_tendsto (tendsto_norm_ultralimitNorm U hx) (Eventually.of_forall fun a => norm_nonneg _)

lemma ultralimitNorm_one : ultralimitNorm U (1 : ∀ a, H a) = 1 :=
  ultralimitNorm_eq_of_tendsto U isBoundedFamily_one (tendsto_const_nhds.congr fun a => by simp)

lemma ultralimitNorm_zero : ultralimitNorm U (0 : ∀ a, H a) = 0 :=
  ultralimitNorm_eq_of_tendsto U isBoundedFamily_zero (tendsto_const_nhds.congr fun a => by simp)

lemma ultralimitNorm_neg {x : ∀ a, H a} (hx : IsBoundedFamily x) : ultralimitNorm U (-x) = ultralimitNorm U x :=
  ultralimitNorm_eq_of_tendsto U (isBoundedFamily_neg hx) ((tendsto_norm_ultralimitNorm U hx).congr fun a => by simp)

lemma ultralimitNorm_congr_of_eventuallyEq {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y)
    (h : ∀ᶠ a in (U : Filter ι), x a = y a) : ultralimitNorm U x = ultralimitNorm U y :=
  (ultralimitNorm_eq_of_tendsto U hy ((tendsto_norm_ultralimitNorm U hx).congr' (h.mono fun a ha => by simp only [ha]))).symm

lemma exists_inverse_of_ultralimitNorm_pos {x : ∀ a, H a} (hx : IsBoundedFamily x) (hpos : 0 < ultralimitNorm U x) :
    ∃ y, IsBoundedFamily y ∧ ultralimitNorm U (x * y - 1) = 0 := by
  classical
  set c := ultralimitNorm U x / 2 with hcdef
  have hc : 0 < c := by positivity
  have hA : ∀ᶠ a in (U : Filter ι), c < ‖x a‖ :=
    (tendsto_norm_ultralimitNorm U hx) (Ioi_mem_nhds (half_lt_self hpos))
  let y : ∀ a, H a := fun a => if c < ‖x a‖ then (x a)⁻¹ else 1
  have hy : IsBoundedFamily y := by
    refine ⟨max 1 c⁻¹, fun a => ?_⟩
    by_cases ha : c < ‖x a‖
    · simp only [y, if_pos ha, norm_inv]
      exact (inv_anti₀ hc ha.le).trans (le_max_right _ _)
    · simp only [y, if_neg ha, norm_one]
      exact le_max_left _ _
  refine ⟨y, hy, ?_⟩
  rw [ultralimitNorm_congr_of_eventuallyEq U (isBoundedFamily_sub (isBoundedFamily_mul hx hy) isBoundedFamily_one) isBoundedFamily_zero, ultralimitNorm_zero U]
  filter_upwards [hA] with a ha
  have hne : x a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; exact absurd ha (not_lt.2 hc.le)
  simp only [y, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, if_pos ha,
    mul_inv_cancel₀ hne, sub_self]

lemma ultralimitNorm_eq_of_ultralimitNorm_sub_eq_zero {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y)
    (h : ultralimitNorm U (x - y) = 0) : ultralimitNorm U x = ultralimitNorm U y := by
  have h1 : ultralimitNorm U x ≤ ultralimitNorm U y := by
    have := ultralimitNorm_add_le_max U hy (isBoundedFamily_sub hx hy)
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (ultralimitNorm_nonneg U hy))
  have h2 : ultralimitNorm U y ≤ ultralimitNorm U x := by
    have := ultralimitNorm_add_le_max U hx (isBoundedFamily_sub hy hx)
    rw [add_sub_cancel, ← neg_sub, ultralimitNorm_neg U (isBoundedFamily_sub hx hy), h] at this
    exact this.trans (max_le le_rfl (ultralimitNorm_nonneg U hx))
  exact le_antisymm h1 h2

end Desingularization.Ultralimits.UltralimitNorm

end UltralimitNorm

open Filter Topology

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {ι : Type u} (H : ι → Type u) [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  (U : Ultrafilter ι)

def boundedSubring : Subring (∀ a, H a) where
  carrier := {x | IsBoundedFamily x}
  mul_mem' := isBoundedFamily_mul
  one_mem' := isBoundedFamily_one
  add_mem' := isBoundedFamily_add
  zero_mem' := isBoundedFamily_zero
  neg_mem' := isBoundedFamily_neg

def ultralimitNormKer : Ideal (boundedSubring H) where
  carrier := {x | ultralimitNorm U (x : ∀ a, H a) = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    have := ultralimitNorm_add_le_max U x.2 y.2
    rw [hx, hy, max_self] at this
    exact le_antisymm this (ultralimitNorm_nonneg U (isBoundedFamily_add x.2 y.2))
  zero_mem' := ultralimitNorm_zero U
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [ultralimitNorm_mul U c.2 x.2, hx, mul_zero]

variable {H U} in
lemma mem_ultralimitNormKer_iff (x : boundedSubring H) : x ∈ ultralimitNormKer H U ↔ ultralimitNorm U (x : ∀ a, H a) = 0 := Iff.rfl

instance instIsMaximalUltralimitNormKer : (ultralimitNormKer H U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_ultralimitNormKer_iff]; simp [ultralimitNorm_one U]
  · intro J x hIdealLe hx hxJ
    rw [mem_ultralimitNormKer_iff] at hx
    obtain ⟨y, hy, hxy⟩ := exists_inverse_of_ultralimitNorm_pos U x.2 (lt_of_le_of_ne (ultralimitNorm_nonneg U x.2) (Ne.symm hx))
    let y' : boundedSubring H := ⟨y, hy⟩
    have hm : x * y' - 1 ∈ ultralimitNormKer H U := hxy
    have : (1 : boundedSubring H) = x * y' - (x * y' - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right y' hxJ) (hIdealLe hm)

noncomputable instance instFieldQuotientUltralimitNormKer : Field (boundedSubring H ⧸ ultralimitNormKer H U) := Ideal.Quotient.field _

noncomputable def quotientUltralimitNorm (q : boundedSubring H ⧸ ultralimitNormKer H U) : ℝ :=
  ultralimitNorm U (((Ideal.Quotient.mk_surjective q).choose : boundedSubring H) : ∀ a, H a)

variable {H} in
lemma quotientUltralimitNorm_mk (x : boundedSubring H) : quotientUltralimitNorm H U (Ideal.Quotient.mk (ultralimitNormKer H U) x) = ultralimitNorm U (x : ∀ a, H a) := by
  unfold quotientUltralimitNorm
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (ultralimitNormKer H U) x)).choose_spec
  set b := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (ultralimitNormKer H U) x)).choose
  rw [Ideal.Quotient.eq] at h
  have h' : ultralimitNorm U ((b : ∀ a, H a) - (x : ∀ a, H a)) = 0 := h
  exact ultralimitNorm_eq_of_ultralimitNorm_sub_eq_zero U b.2 x.2 h'

noncomputable def ultralimitAbsoluteValue : AbsoluteValue (boundedSubring H ⧸ ultralimitNormKer H U) ℝ where
  toFun := quotientUltralimitNorm H U
  map_mul' q r := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, Subring.coe_mul, ultralimitNorm_mul U x.2 y.2]
  nonneg' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientUltralimitNorm_mk]; exact ultralimitNorm_nonneg U x.2
  eq_zero' q := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientUltralimitNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_ultralimitNormKer_iff]
  add_le' q r := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_add, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, quotientUltralimitNorm_mk, Subring.coe_add]
    exact (ultralimitNorm_add_le_max U x.2 y.2).trans (max_le (le_add_of_nonneg_right (ultralimitNorm_nonneg U y.2))
      (le_add_of_nonneg_left (ultralimitNorm_nonneg U x.2)))

variable {H} in
lemma ultralimitAbsoluteValue_mk (x : boundedSubring H) : ultralimitAbsoluteValue H U (Ideal.Quotient.mk (ultralimitNormKer H U) x) = ultralimitNorm U (x : ∀ a, H a) :=
  quotientUltralimitNorm_mk U x

variable {H} in
lemma ultralimitAbsoluteValue_add_le_max (q r : boundedSubring H ⧸ ultralimitNormKer H U) :
    ultralimitAbsoluteValue H U (q + r) ≤ max (ultralimitAbsoluteValue H U q) (ultralimitAbsoluteValue H U r) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_add, ultralimitAbsoluteValue_mk, ultralimitAbsoluteValue_mk, ultralimitAbsoluteValue_mk, Subring.coe_add]
  exact ultralimitNorm_add_le_max U x.2 y.2

abbrev UltralimitField := WithAbs (ultralimitAbsoluteValue H U)

instance instIsUltrametricDistUltralimitField : IsUltrametricDist (UltralimitField H U) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun q r => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact ultralimitAbsoluteValue_add_le_max U _ _

noncomputable def toUltralimitField : boundedSubring H →+* UltralimitField H U :=
  (WithAbs.equiv (ultralimitAbsoluteValue H U)).symm.toRingHom.comp (Ideal.Quotient.mk _)

lemma toUltralimitField_surjective : Function.Surjective (toUltralimitField H U) :=
  (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {H} in
lemma norm_toUltralimitField (x : boundedSubring H) : ‖toUltralimitField H U x‖ = ultralimitNorm U (x : ∀ a, H a) := ultralimitAbsoluteValue_mk U x

variable {H} in
lemma tendsto_norm_toUltralimitField (x : boundedSubring H) :
    Tendsto (fun a => ‖(x : ∀ a, H a) a‖) U (𝓝 ‖toUltralimitField H U x‖) := by
  rw [norm_toUltralimitField]
  exact tendsto_norm_ultralimitNorm U x.2

end Desingularization.Ultralimits.UltralimitNorm
