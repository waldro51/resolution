module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Ring.WithAbs

@[expose] public section

section LimitNormKernel

section RescaledLimitNorm

open Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  (t : ℕ → ℝ) (U : Ultrafilter ℕ)

noncomputable def rescaledNorm (x : ∀ n, H n) (n : ℕ) : ℝ := ‖x n‖ ^ (1 / t n)

def IsExponentiallyBounded (x : ∀ n, H n) : Prop := ∃ C : ℝ, ∀ n, ‖x n‖ ≤ Real.exp (C * t n)

noncomputable def limitNorm (x : ∀ n, H n) : ℝ := limUnder (U : Filter ℕ) (rescaledNorm t x)

variable {t}

lemma rescaledNorm_nonneg (x : ∀ n, H n) (n : ℕ) : 0 ≤ rescaledNorm t x n := Real.rpow_nonneg (norm_nonneg _) _

lemma rescaledNorm_le_exp (ht : ∀ n, 0 < t n) {x : ∀ n, H n} {C : ℝ} {n : ℕ} (h : ‖x n‖ ≤ Real.exp (C * t n)) :
    rescaledNorm t x n ≤ Real.exp C := by
  have h1 : rescaledNorm t x n ≤ (Real.exp (C * t n)) ^ (1 / t n) :=
    Real.rpow_le_rpow (norm_nonneg _) h (by have := ht n; positivity)
  rw [← Real.exp_mul] at h1
  have h2 : C * t n * (1 / t n) = C := by field_simp [(ht n).ne']
  rwa [h2] at h1

lemma tendsto_rescaledNorm_limitNorm (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) :
    Tendsto (rescaledNorm t x) U (𝓝 (limitNorm t U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C, hC⟩ := hx
  have hle : (↑(U.map (rescaledNorm t x)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (Real.exp C)) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun n => ⟨rescaledNorm_nonneg x n, rescaledNorm_le_exp ht (hC n)⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (rescaledNorm t x)) hle
  exact ⟨a, by rw [Ultrafilter.coe_map] at ha; exact ha⟩

lemma limitNorm_eq_of_tendsto (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) {a : ℝ}
    (h : Tendsto (rescaledNorm t x) U (𝓝 a)) : limitNorm t U x = a :=
  tendsto_nhds_unique (tendsto_rescaledNorm_limitNorm U ht hx) h

lemma isExponentiallyBounded_zero : IsExponentiallyBounded t (0 : ∀ n, H n) :=
  ⟨0, fun n => by rw [Pi.zero_apply, norm_zero]; exact (Real.exp_pos _).le⟩

lemma isExponentiallyBounded_one : IsExponentiallyBounded t (1 : ∀ n, H n) := ⟨0, fun n => by simp⟩

lemma isExponentiallyBounded_neg {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) : IsExponentiallyBounded t (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun n => by rw [Pi.neg_apply, norm_neg]; exact hC n⟩

lemma isExponentiallyBounded_add (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) : IsExponentiallyBounded t (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨max C D, fun n => ?_⟩
  rw [Pi.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hC n).trans ?_) ((hD n).trans ?_))
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht n).le)
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le)

lemma isExponentiallyBounded_mul {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) : IsExponentiallyBounded t (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C + D, fun n => ?_⟩
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hC n) (hD n) (norm_nonneg _) (Real.exp_pos _).le

lemma isExponentiallyBounded_sub (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) : IsExponentiallyBounded t (x - y) := by
  rw [sub_eq_add_neg]; exact isExponentiallyBounded_add ht hx (isExponentiallyBounded_neg hy)

lemma rescaledNorm_mul (x y : ∀ n, H n) (n : ℕ) : rescaledNorm t (x * y) n = rescaledNorm t x n * rescaledNorm t y n := by
  simp only [rescaledNorm, Pi.mul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

lemma rescaledNorm_add_le (ht : ∀ n, 0 < t n) (x y : ∀ n, H n) (n : ℕ) :
    rescaledNorm t (x + y) n ≤ max (rescaledNorm t x n) (rescaledNorm t y n) := by
  have hs : (0 : ℝ) ≤ 1 / t n := by have := ht n; positivity
  simp only [rescaledNorm, Pi.add_apply]
  rw [← Real.rpow_max (norm_nonneg _) (norm_nonneg _) hs]
  exact Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) hs

lemma limitNorm_mul (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) :
    limitNorm t U (x * y) = limitNorm t U x * limitNorm t U y :=
  limitNorm_eq_of_tendsto U ht (isExponentiallyBounded_mul hx hy) (((tendsto_rescaledNorm_limitNorm U ht hx).mul (tendsto_rescaledNorm_limitNorm U ht hy)).congr
    fun n => (rescaledNorm_mul x y n).symm)

lemma limitNorm_add_le (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y) :
    limitNorm t U (x + y) ≤ max (limitNorm t U x) (limitNorm t U y) :=
  le_of_tendsto_of_tendsto (tendsto_rescaledNorm_limitNorm U ht (isExponentiallyBounded_add ht hx hy))
    ((tendsto_rescaledNorm_limitNorm U ht hx).max (tendsto_rescaledNorm_limitNorm U ht hy)) (Eventually.of_forall fun n => rescaledNorm_add_le ht x y n)

lemma limitNorm_nonneg (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) : 0 ≤ limitNorm t U x :=
  ge_of_tendsto (tendsto_rescaledNorm_limitNorm U ht hx) (Eventually.of_forall fun n => rescaledNorm_nonneg x n)

lemma limitNorm_one (ht : ∀ n, 0 < t n) : limitNorm t U (1 : ∀ n, H n) = 1 :=
  limitNorm_eq_of_tendsto U ht isExponentiallyBounded_one (tendsto_const_nhds.congr fun n => by simp [rescaledNorm])

lemma limitNorm_zero (ht : ∀ n, 0 < t n) : limitNorm t U (0 : ∀ n, H n) = 0 :=
  limitNorm_eq_of_tendsto U ht isExponentiallyBounded_zero (tendsto_const_nhds.congr fun n => by
    simp only [rescaledNorm, Pi.zero_apply, norm_zero]
    rw [Real.zero_rpow (by have := ht n; positivity)])

lemma limitNorm_neg (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) : limitNorm t U (-x) = limitNorm t U x :=
  limitNorm_eq_of_tendsto U ht (isExponentiallyBounded_neg hx) ((tendsto_rescaledNorm_limitNorm U ht hx).congr fun n => by simp [rescaledNorm])

lemma limitNorm_congr (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y)
    (h : ∀ᶠ n in (U : Filter ℕ), x n = y n) : limitNorm t U x = limitNorm t U y :=
  (limitNorm_eq_of_tendsto U ht hy ((tendsto_rescaledNorm_limitNorm U ht hx).congr' (h.mono fun n hn => by simp only [rescaledNorm, hn]))).symm

end Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

end RescaledLimitNorm

open Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} (U : Ultrafilter ℕ)

lemma exists_limitNorm_mul_sub_one_eq_zero (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hpos : 0 < limitNorm t U x) :
    ∃ y, IsExponentiallyBounded t y ∧ limitNorm t U (x * y - 1) = 0 := by
  classical
  set c := limitNorm t U x / 2 with hcdef
  have hc : 0 < c := by positivity
  have hA : ∀ᶠ n in (U : Filter ℕ), c < rescaledNorm t x n :=
    (tendsto_rescaledNorm_limitNorm U ht hx) (Ioi_mem_nhds (half_lt_self hpos))
  have key : ∀ n, c < rescaledNorm t x n → Real.exp (Real.log c * t n) < ‖x n‖ := by
    intro n hn
    have h1 : c ^ t n < (rescaledNorm t x n) ^ t n := Real.rpow_lt_rpow hc.le hn (ht n)
    have h2 : (rescaledNorm t x n) ^ t n = ‖x n‖ := by
      simp only [rescaledNorm]
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ht n).ne', Real.rpow_one]
    rw [Real.rpow_def_of_pos hc] at h1
    rwa [h2] at h1
  let y : ∀ n, H n := fun n => if c < rescaledNorm t x n then (x n)⁻¹ else 1
  have hy : IsExponentiallyBounded t y := by
    refine ⟨max 0 (-Real.log c), fun n => ?_⟩
    by_cases hn : c < rescaledNorm t x n
    · have hk := key n hn
      simp only [y, if_pos hn, norm_inv]
      calc ‖x n‖⁻¹ ≤ (Real.exp (Real.log c * t n))⁻¹ := inv_anti₀ (Real.exp_pos _) hk.le
        _ = Real.exp (-Real.log c * t n) := by rw [← Real.exp_neg, neg_mul]
        _ ≤ Real.exp (max 0 (-Real.log c) * t n) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le)
    · simp only [y, if_neg hn, norm_one]
      exact Real.one_le_exp (mul_nonneg (le_max_left _ _) (ht n).le)
  refine ⟨y, hy, ?_⟩
  rw [limitNorm_congr U ht (isExponentiallyBounded_sub ht (isExponentiallyBounded_mul hx hy) isExponentiallyBounded_one) isExponentiallyBounded_zero, limitNorm_zero U ht]
  filter_upwards [hA] with n hn
  have hk := key n hn
  have hne : x n ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hk; exact absurd hk (not_lt.2 (Real.exp_pos _).le)
  simp only [y, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, if_pos hn,
    mul_inv_cancel₀ hne, sub_self]

lemma limitNorm_eq_of_limitNorm_sub_eq_zero (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y)
    (h : limitNorm t U (x - y) = 0) : limitNorm t U x = limitNorm t U y := by
  have h1 : limitNorm t U x ≤ limitNorm t U y := by
    have := limitNorm_add_le U ht hy (isExponentiallyBounded_sub ht hx hy)
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (limitNorm_nonneg U ht hy))
  have h2 : limitNorm t U y ≤ limitNorm t U x := by
    have := limitNorm_add_le U ht hx (isExponentiallyBounded_sub ht hy hx)
    rw [add_sub_cancel, ← neg_sub, limitNorm_neg U ht (isExponentiallyBounded_sub ht hx hy), h] at this
    exact this.trans (max_le le_rfl (limitNorm_nonneg U ht hx))
  exact le_antisymm h1 h2

variable (t)

def exponentiallyBoundedSubring (ht : ∀ n, 0 < t n) : Subring (∀ n, H n) where
  carrier := {x | IsExponentiallyBounded t x}
  mul_mem' := isExponentiallyBounded_mul
  one_mem' := isExponentiallyBounded_one
  add_mem' := isExponentiallyBounded_add ht
  zero_mem' := isExponentiallyBounded_zero
  neg_mem' := isExponentiallyBounded_neg

def limitNormKernel (ht : ∀ n, 0 < t n) : Ideal (exponentiallyBoundedSubring (H := H) t ht) where
  carrier := {x | limitNorm t U (x : ∀ n, H n) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have := limitNorm_add_le U ht a.2 b.2
    rw [ha, hb, max_self] at this
    exact le_antisymm this (limitNorm_nonneg U ht (isExponentiallyBounded_add ht a.2 b.2))
  zero_mem' := limitNorm_zero U ht
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [limitNorm_mul U ht c.2 x.2, hx, mul_zero]

lemma mem_limitNormKernel_iff (ht : ∀ n, 0 < t n) (x : exponentiallyBoundedSubring (H := H) t ht) :
    x ∈ limitNormKernel t U ht ↔ limitNorm t U (x : ∀ n, H n) = 0 := Iff.rfl

instance instIsMaximalLimitNormKernel (ht : ∀ n, 0 < t n) : (limitNormKernel (H := H) t U ht).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_limitNormKernel_iff]; simp [limitNorm_one U ht]
  · intro J x hLe hx hxJ
    rw [mem_limitNormKernel_iff] at hx
    obtain ⟨y, hy, hxy⟩ := exists_limitNorm_mul_sub_one_eq_zero U ht x.2 (lt_of_le_of_ne (limitNorm_nonneg U ht x.2) (Ne.symm hx))
    let y' : exponentiallyBoundedSubring (H := H) t ht := ⟨y, hy⟩
    have hm : x * y' - 1 ∈ limitNormKernel t U ht := hxy
    have : (1 : exponentiallyBoundedSubring (H := H) t ht) = x * y' - (x * y' - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right y' hxJ) (hLe hm)

end Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

end LimitNormKernel

open Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  (t : ℕ → ℝ) (U : Ultrafilter ℕ) (ht : ∀ n, 0 < t n)
variable (H)

noncomputable instance instFieldExponentiallyBoundedSubring : Field (exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) := Ideal.Quotient.field _

noncomputable def quotientLimitNorm (q : exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) : ℝ :=
  limitNorm t U (((Ideal.Quotient.mk_surjective q).choose : exponentiallyBoundedSubring (H := H) t ht) : ∀ n, H n)

variable {H} in
lemma quotientLimitNorm_mk (x : exponentiallyBoundedSubring (H := H) t ht) :
    quotientLimitNorm H t U ht (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x) = limitNorm t U (x : ∀ n, H n) := by
  unfold quotientLimitNorm
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x)).choose_spec
  set a := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x)).choose
  rw [Ideal.Quotient.eq] at h
  have h' : limitNorm t U ((a : ∀ n, H n) - (x : ∀ n, H n)) = 0 := h
  exact limitNorm_eq_of_limitNorm_sub_eq_zero U ht a.2 x.2 h'

noncomputable def limitAbsoluteValue : AbsoluteValue (exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) ℝ where
  toFun := quotientLimitNorm H t U ht
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, quotientLimitNorm_mk, quotientLimitNorm_mk, quotientLimitNorm_mk, Subring.coe_mul, limitNorm_mul U ht x.2 y.2]
  nonneg' a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientLimitNorm_mk]; exact limitNorm_nonneg U ht x.2
  eq_zero' a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientLimitNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_limitNormKernel_iff]
  add_le' a b := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, quotientLimitNorm_mk, quotientLimitNorm_mk, quotientLimitNorm_mk, Subring.coe_add]
    exact (limitNorm_add_le U ht x.2 y.2).trans (max_le (le_add_of_nonneg_right (limitNorm_nonneg U ht y.2))
      (le_add_of_nonneg_left (limitNorm_nonneg U ht x.2)))

variable {H} in
lemma limitAbsoluteValue_mk (x : exponentiallyBoundedSubring (H := H) t ht) :
    limitAbsoluteValue H t U ht (Ideal.Quotient.mk (limitNormKernel (H := H) t U ht) x) = limitNorm t U (x : ∀ n, H n) := quotientLimitNorm_mk t U ht x

variable {H} in
lemma limitAbsoluteValue_add_le_max (a b : exponentiallyBoundedSubring (H := H) t ht ⧸ limitNormKernel (H := H) t U ht) :
    limitAbsoluteValue H t U ht (a + b) ≤ max (limitAbsoluteValue H t U ht a) (limitAbsoluteValue H t U ht b) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, limitAbsoluteValue_mk, limitAbsoluteValue_mk, limitAbsoluteValue_mk, Subring.coe_add]
  exact limitNorm_add_le U ht x.2 y.2

abbrev AsymptoticConeField := WithAbs (limitAbsoluteValue H t U ht)

instance instIsUltrametricDistAsymptoticConeField : IsUltrametricDist (AsymptoticConeField H t U ht) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add]
    exact limitAbsoluteValue_add_le_max t U ht _ _

noncomputable def toAsymptoticConeField : exponentiallyBoundedSubring (H := H) t ht →+* AsymptoticConeField H t U ht :=
  (WithAbs.equiv (limitAbsoluteValue H t U ht)).symm.toRingHom.comp (Ideal.Quotient.mk _)

lemma toAsymptoticConeField_surjective : Function.Surjective (toAsymptoticConeField H t U ht) :=
  (WithAbs.equiv _).symm.surjective.comp Ideal.Quotient.mk_surjective

variable {H} in
lemma norm_toAsymptoticConeField (x : exponentiallyBoundedSubring (H := H) t ht) : ‖toAsymptoticConeField H t U ht x‖ = limitNorm t U (x : ∀ n, H n) :=
  limitAbsoluteValue_mk t U ht x

variable {H} in
lemma tendsto_norm_rpow_toAsymptoticConeField (x : exponentiallyBoundedSubring (H := H) t ht) :
    Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 ‖toAsymptoticConeField H t U ht x‖) := by
  rw [norm_toAsymptoticConeField]; exact tendsto_rescaledNorm_limitNorm U ht x.2

end Desingularization.PowerSeriesHomomorphisms.AsymptoticCone
