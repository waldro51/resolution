import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra

section ApproximableLimitField

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace Approximation
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def IsApproximable (w : Valuation Ω ℝ≥0) (L : Set Ω) (y : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ L, w (y - x) < ε

variable {L : IntermediateField k Ω}

theorem isApproximable_of_mem {y : Ω} (hy : y ∈ L) : IsApproximable w L y := fun ε hε => ⟨y, hy, by simpa using hε⟩

theorem isApproximable_add {y y' : Ω} (hy : IsApproximable w L y) (hy' : IsApproximable w L y') : IsApproximable w L (y + y') := by
  intro ε hε
  obtain ⟨x, hx, h⟩ := hy ε hε
  obtain ⟨x', hx', h'⟩ := hy' ε hε
  refine ⟨x + x', add_mem hx hx', ?_⟩
  rw [show y + y' - (x + x') = (y - x) + (y' - x') by ring]
  exact Valuation.map_add_lt _ h h'

theorem isApproximable_mul {y y' : Ω} (hy : IsApproximable w L y) (hy' : IsApproximable w L y') : IsApproximable w L (y * y') := by
  intro ε hε
  set A : ℝ≥0 := max (w y) (w y') + 1 with hA
  have hA1 : 1 ≤ A := le_add_of_nonneg_left bot_le
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  set δ : ℝ≥0 := min 1 (ε / A) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hA0)
  obtain ⟨x, hx, h⟩ := hy δ hδ0
  obtain ⟨x', hx', h'⟩ := hy' δ hδ0
  refine ⟨x * x', mul_mem hx hx', ?_⟩
  have hyA : w y < A := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hyA' : w y' < A := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hδε : A * δ ≤ ε := by
    calc A * δ ≤ A * (ε / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le
      _ = ε := mul_div_cancel₀ _ hA0.ne'
  have e1 : w (y * (y' - x')) < ε := by
    rw [map_mul]
    calc w y * w (y' - x') ≤ A * w (y' - x') := mul_le_mul_of_nonneg_right hyA.le bot_le
      _ < A * δ := mul_lt_mul_of_pos_left h' hA0
      _ ≤ ε := hδε
  have e2 : w ((y - x) * y') < ε := by
    rw [map_mul]
    calc w (y - x) * w y' ≤ w (y - x) * A := mul_le_mul_of_nonneg_left hyA'.le bot_le
      _ = A * w (y - x) := mul_comm _ _
      _ < A * δ := mul_lt_mul_of_pos_left h hA0
      _ ≤ ε := hδε
  have e3 : w (-((y - x) * (y' - x'))) < ε := by
    rw [Valuation.map_neg, map_mul]
    calc w (y - x) * w (y' - x') < δ * δ := mul_lt_mul'' h h' bot_le bot_le
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (min_le_left _ _) bot_le
      _ = δ := one_mul _
      _ ≤ A * δ := le_mul_of_one_le_left bot_le hA1
      _ ≤ ε := hδε
  rw [show y * y' - x * x' = y * (y' - x') + (y - x) * y' + -((y - x) * (y' - x')) by ring]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ e1 e2) e3

theorem isApproximable_inv {y : Ω} (hy : IsApproximable w L y) : IsApproximable w L y⁻¹ := by
  intro ε hε
  by_cases hy0 : y = 0
  · exact ⟨0, L.zero_mem, by simpa [hy0] using hε⟩
  have hw0 : 0 < w y := by
    rw [pos_iff_ne_zero]; exact (map_ne_zero w).2 hy0
  set δ : ℝ≥0 := min (w y) (ε * (w y * w y)) with hδ
  have hδ0 : 0 < δ := lt_min hw0 (mul_pos hε (mul_pos hw0 hw0))
  obtain ⟨x, hx, h⟩ := hy δ hδ0
  have hxy : w x = w y := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [← Valuation.map_neg, neg_sub]; exact lt_of_lt_of_le h (min_le_left _ _)
  have hx0 : x ≠ 0 := by
    intro hx0; rw [hx0, map_zero] at hxy; exact hw0.ne' hxy.symm
  refine ⟨x⁻¹, inv_mem hx, ?_⟩
  rw [show y⁻¹ - x⁻¹ = (x - y) / (x * y) by field_simp, map_div₀, map_mul, hxy,
    ← Valuation.map_neg, neg_sub]
  rw [div_lt_iff₀ (mul_pos hw0 hw0)]
  exact lt_of_lt_of_le h (min_le_right _ _)

def limitField (w : Valuation Ω ℝ≥0) (L : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {y | IsApproximable w L y}
  mul_mem' := fun ha hb => isApproximable_mul ha hb
  one_mem' := isApproximable_of_mem L.one_mem
  add_mem' := fun ha hb => isApproximable_add ha hb
  zero_mem' := isApproximable_of_mem L.zero_mem
  algebraMap_mem' c := isApproximable_of_mem (L.algebraMap_mem c)
  inv_mem' _ ha := isApproximable_inv ha

theorem le_limitField : L ≤ limitField w L := fun _ hy => isApproximable_of_mem hy

theorem isGaussVariable_of_le_limitField {F : IntermediateField k Ω} (hF : F ≤ limitField w L) {t : Ω}
    (ht : IsGaussVariable w L t) (ht1 : w t = 1) : IsGaussVariable w F t := by
  classical
  refine ⟨ht.1, fun G hG i => ?_⟩
  rw [ht1, one_pow, mul_one]
  set μ := w (G.coeff i) with hμ
  rcases eq_or_ne μ 0 with h0 | h0
  · rw [h0]; exact bot_le
  have hμ0 : 0 < μ := pos_iff_ne_zero.2 h0
  have hA : ∀ j, ∃ x ∈ L, w (G.coeff j - x) < μ := fun j => hF (hG j) μ hμ0
  choose x hxL hx using hA
  set n := G.natDegree
  have hin : i ≤ n := by
    by_contra hc; push Not at hc
    exact h0 (by rw [hμ, G.coeff_eq_zero_of_natDegree_lt hc, map_zero])
  set H : Polynomial Ω := ∑ j ∈ Finset.range (n + 1), monomial j (x j) with hH
  have hHc : ∀ j, H.coeff j = if j ∈ Finset.range (n + 1) then x j else 0 := by
    intro j; rw [hH, finsetSum_coeff]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  have hCoeffMem : ∀ j, H.coeff j ∈ L := by
    intro j; rw [hHc]; split_ifs
    · exact hxL j
    · exact L.zero_mem
  have hHi : H.coeff i = x i := by
    rw [hHc, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hin))]
  have hG1 := ht.2 H hCoeffMem i
  rw [hHi, ht1, one_pow, mul_one] at hG1
  have hxi : w (x i) = μ := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap]; exact hx i
  have hGe : G.eval t = ∑ j ∈ Finset.range (n + 1), G.coeff j * t ^ j := eval_eq_sum_range t
  have hHe : H.eval t = ∑ j ∈ Finset.range (n + 1), x j * t ^ j := by
    rw [hH, eval_finsetSum]; simp only [eval_monomial]
  have hdiff : w (G.eval t - H.eval t) < μ := by
    rw [hGe, hHe, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ h0 fun j _ => ?_
    rw [← sub_mul, map_mul, map_pow, ht1, one_pow, mul_one]; exact hx j
  have hHt : μ ≤ w (H.eval t) := hxi ▸ hG1
  have : w (G.eval t) = w (H.eval t) :=
    Valuation.map_eq_of_sub_lt _ (lt_of_lt_of_le hdiff hHt)
  rw [this]; exact hHt

theorem valuation_algebraMap_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (c : k) : w (algebraMap k Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact bot_le
  · rw [hw c hc]

end Approximation
end Desingularization.LogResolution.PushedBall

end ApproximableLimitField

section RationalSpecialization

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions
namespace Approximation
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def CoeffsIn (S : Set Ω) (p : Polynomial Ω) : Prop := ∀ i, p.coeff i ∈ S

section
variable {A : Subalgebra k Ω}

theorem coeffsIn_C {y : Ω} (hy : y ∈ A) : CoeffsIn A (C y) := fun i => by
  rw [coeff_C]; split_ifs
  · exact hy
  · exact A.zero_mem

theorem coeffsIn_one : CoeffsIn A (1 : Polynomial Ω) := by
  rw [← C_1]; exact coeffsIn_C A.one_mem

theorem coeffsIn_X : CoeffsIn A (X : Polynomial Ω) := fun i => by
  rw [coeff_X]; split_ifs
  · exact A.one_mem
  · exact A.zero_mem

theorem coeffsIn_add {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) : CoeffsIn A (p + q) := fun i => by
  rw [coeff_add]; exact add_mem (hp i) (hq i)

theorem coeffsIn_neg {p : Polynomial Ω} (hp : CoeffsIn A p) : CoeffsIn A (-p) := fun i => by
  rw [coeff_neg]; exact neg_mem (hp i)

theorem coeffsIn_sub {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) : CoeffsIn A (p - q) := by
  rw [sub_eq_add_neg]; exact coeffsIn_add hp (coeffsIn_neg hq)

theorem coeffsIn_mul {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) : CoeffsIn A (p * q) := fun i => by
  rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem eval_mem_of_coeffsIn {p : Polynomial Ω} (hp : CoeffsIn A p) {x : Ω} (hx : x ∈ A) : p.eval x ∈ A := by
  rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx _)

theorem coeffsIn_mono {A' : Subalgebra k Ω} (h : A ≤ A') {p : Polynomial Ω} (hp : CoeffsIn A p) : CoeffsIn A' p :=
  fun i => h (hp i)

theorem exists_coeffsIn_eval_eq_of_mem_sup_adjoin {x f : Ω} (hf : f ∈ A ⊔ Algebra.adjoin k {x}) :
    ∃ p : Polynomial Ω, CoeffsIn A p ∧ f = p.eval x := by
  let S : Subalgebra k Ω :=
    { carrier := {f | ∃ p : Polynomial Ω, CoeffsIn A p ∧ f = p.eval x}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩; exact ⟨p * q, coeffsIn_mul hp hq, (eval_mul).symm⟩
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩; exact ⟨p + q, coeffsIn_add hp hq, (eval_add).symm⟩
      algebraMap_mem' := fun c => ⟨C (algebraMap k Ω c), coeffsIn_C (A.algebraMap_mem c), by simp⟩ }
  have hle : A ⊔ Algebra.adjoin k {x} ≤ S := by
    refine sup_le (fun y hy => ⟨C y, coeffsIn_C hy, by simp⟩) (Algebra.adjoin_le ?_)
    rintro _ rfl; exact ⟨X, coeffsIn_X, by simp⟩
  exact hle hf

end

section
variable {F : IntermediateField k Ω} {t : Ω} (hG : IsGaussVariable w F t) (ht1 : w t = 1)
include hG

theorem eq_zero_of_eval_eq_zero {p : Polynomial Ω} (hp : CoeffsIn F.toSubalgebra p) (h0 : p.eval t = 0) : p = 0 := by
  ext i
  have h := hG.2 p hp i
  rw [h0, map_zero, nonpos_iff_eq_zero, mul_eq_zero] at h
  rcases h with h | h
  · simpa using h
  · exact absurd (pow_eq_zero_iff' |>.1 h).1 ((map_ne_zero w).2 hG.1)

include ht1

theorem valuation_coeff_le_valuation_eval {p : Polynomial Ω} (hp : CoeffsIn F.toSubalgebra p) (i : ℕ) : w (p.coeff i) ≤ w (p.eval t) := by
  have h := hG.2 p hp i; rwa [ht1, one_pow, mul_one] at h

theorem valuation_eval_le_of_valuation_le_one {p : Polynomial Ω} (hp : CoeffsIn F.toSubalgebra p) {c : Ω} (hc : w c ≤ 1) :
    w (p.eval c) ≤ w (p.eval t) := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  calc w (p.coeff i) * w c ^ i ≤ w (p.coeff i) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ bot_le hc) bot_le
    _ = w (p.coeff i) := mul_one _
    _ ≤ _ := valuation_coeff_le_valuation_eval hG ht1 hp i

theorem exists_valuation_coeff_eq_valuation_eval {p : Polynomial Ω} (hp : CoeffsIn F.toSubalgebra p) : ∃ i, w (p.coeff i) = w (p.eval t) := by
  by_contra hc
  push Not at hc
  have hlt : ∀ i, w (p.coeff i) < w (p.eval t) := fun i => lt_of_le_of_ne (valuation_coeff_le_valuation_eval hG ht1 hp i) (hc i)
  have h0 : w (p.eval t) ≠ 0 := fun h => by have := hlt 0; rw [h] at this; exact not_lt_bot this
  have : w (p.eval t) < w (p.eval t) := by
    conv_lhs => rw [eval_eq_sum_range]
    refine Valuation.map_sum_lt _ h0 fun i _ => ?_
    rw [map_mul, map_pow, ht1, one_pow, mul_one]; exact hlt i
  exact lt_irrefl _ this

end

def IsRationalSpecialization (F : Set Ω) (t c f s : Ω) : Prop := ∃ n d : Polynomial Ω, CoeffsIn F n ∧ CoeffsIn F d ∧ d.eval t ≠ 0 ∧
  d.eval c ≠ 0 ∧ f = n.eval t / d.eval t ∧ s = n.eval c / d.eval c

section
variable {F : IntermediateField k Ω} {t c : Ω}

theorem isRationalSpecialization_unique (hG : IsGaussVariable w F t) {f s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f s') : s = s' := by
  obtain ⟨n, d, hn, hd, hdt, hdc, rfl, rfl⟩ := h
  obtain ⟨n', d', hn', hd', hdt', hdc', hf, rfl⟩ := h'
  have h0 : (n * d' - n' * d).eval t = 0 := by
    rw [eval_sub, eval_mul, eval_mul]
    rw [div_eq_div_iff hdt hdt'] at hf; rw [hf]; ring
  have hz := eq_zero_of_eval_eq_zero hG (coeffsIn_sub (coeffsIn_mul hn hd') (coeffsIn_mul hn' hd)) h0
  have hc : (n * d' - n' * d).eval c = 0 := by rw [hz, eval_zero]
  rw [eval_sub, eval_mul, eval_mul, sub_eq_zero] at hc
  rw [div_eq_div_iff hdc hdc', hc]

theorem isRationalSpecialization_of_mem {y : Ω} (hy : y ∈ F) : IsRationalSpecialization F t c y y :=
  ⟨C y, 1, coeffsIn_C (A := F.toSubalgebra) hy, coeffsIn_one (A := F.toSubalgebra), by simp, by simp, by simp, by simp⟩

theorem isRationalSpecialization_add {f f' s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f' s') : IsRationalSpecialization F t c (f + f') (s + s') := by
  obtain ⟨n, d, hn, hd, hdt, hdc, rfl, rfl⟩ := h
  obtain ⟨n', d', hn', hd', hdt', hdc', rfl, rfl⟩ := h'
  refine ⟨n * d' + n' * d, d * d', coeffsIn_add (coeffsIn_mul hn hd') (coeffsIn_mul hn' hd), coeffsIn_mul hd hd',
    by rw [eval_mul]; exact mul_ne_zero hdt hdt', by rw [eval_mul]; exact mul_ne_zero hdc hdc', ?_, ?_⟩
  · rw [eval_add, eval_mul, eval_mul, eval_mul]; field_simp
  · rw [eval_add, eval_mul, eval_mul, eval_mul]; field_simp

theorem isRationalSpecialization_mul {f f' s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f' s') : IsRationalSpecialization F t c (f * f') (s * s') := by
  obtain ⟨n, d, hn, hd, hdt, hdc, rfl, rfl⟩ := h
  obtain ⟨n', d', hn', hd', hdt', hdc', rfl, rfl⟩ := h'
  refine ⟨n * n', d * d', coeffsIn_mul hn hn', coeffsIn_mul hd hd',
    by rw [eval_mul]; exact mul_ne_zero hdt hdt', by rw [eval_mul]; exact mul_ne_zero hdc hdc', ?_, ?_⟩
  · rw [eval_mul, eval_mul]; field_simp
  · rw [eval_mul, eval_mul]; field_simp

theorem isRationalSpecialization_neg {f s : Ω} (h : IsRationalSpecialization F t c f s) : IsRationalSpecialization F t c (-f) (-s) := by
  have := isRationalSpecialization_mul (isRationalSpecialization_of_mem (t := t) (c := c) (F := F) (neg_mem F.one_mem)) h
  simpa using this

theorem isRationalSpecialization_sub {f f' s s' : Ω} (h : IsRationalSpecialization F t c f s) (h' : IsRationalSpecialization F t c f' s') : IsRationalSpecialization F t c (f - f') (s - s') := by
  simpa [sub_eq_add_neg] using isRationalSpecialization_add h (isRationalSpecialization_neg h')

theorem isRationalSpecialization_pow {f s : Ω} (h : IsRationalSpecialization F t c f s) (n : ℕ) : IsRationalSpecialization F t c (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa using isRationalSpecialization_of_mem (t := t) (c := c) F.one_mem
  | succ n ih => rw [pow_succ, pow_succ]; exact isRationalSpecialization_mul ih h

theorem isRationalSpecialization_sum {ι : Type*} (s : Finset ι) (f g : ι → Ω) (h : ∀ i ∈ s, IsRationalSpecialization F t c (f i) (g i)) :
    IsRationalSpecialization F t c (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRationalSpecialization_of_mem (t := t) (c := c) F.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isRationalSpecialization_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isRationalSpecialization_eval {R S : Polynomial Ω} (h : ∀ i, IsRationalSpecialization F t c (R.coeff i) (S.coeff i)) {x y : Ω}
    (hxy : IsRationalSpecialization F t c x y) : IsRationalSpecialization F t c (R.eval x) (S.eval y) := by
  set n := max R.natDegree S.natDegree + 1
  rw [eval_eq_sum_range' (n := n) (by omega), eval_eq_sum_range' (n := n) (by omega)]
  exact isRationalSpecialization_sum _ _ _ fun i _ => isRationalSpecialization_mul (h i) (isRationalSpecialization_pow hxy i)

theorem isRationalSpecialization_derivative_coeff {R S : Polynomial Ω} (h : ∀ i, IsRationalSpecialization F t c (R.coeff i) (S.coeff i)) (i : ℕ) :
    IsRationalSpecialization F t c ((derivative R).coeff i) ((derivative S).coeff i) := by
  rw [coeff_derivative, coeff_derivative]
  refine isRationalSpecialization_mul (h _) ?_
  have : ((i : Ω) + 1) ∈ F := add_mem (_root_.natCast_mem F i) F.one_mem
  exact isRationalSpecialization_of_mem this

theorem isRationalSpecialization_div_eval {n d : Polynomial Ω} (hn : CoeffsIn F.toSubalgebra n) (hd : CoeffsIn F.toSubalgebra d)
    (hdt : d.eval t ≠ 0) (hgd : w (d.eval c) = w (d.eval t)) :
    IsRationalSpecialization F t c (n.eval t / d.eval t) (n.eval c / d.eval c) := by
  refine ⟨n, d, hn, hd, hdt, ?_, rfl, rfl⟩
  intro h0; rw [h0, map_zero] at hgd; exact (map_ne_zero w).2 hdt hgd.symm

theorem valuation_div_eval_eq {n d : Polynomial Ω} (hgn : w (n.eval c) = w (n.eval t)) (hgd : w (d.eval c) = w (d.eval t)) :
    w (n.eval c / d.eval c) = w (n.eval t / d.eval t) := by
  rw [map_div₀, map_div₀, hgn, hgd]

open Classical in
noncomputable def specialize (F : Set Ω) (t c f : Ω) : Ω := if h : ∃ s, IsRationalSpecialization F t c f s then h.choose else 0

theorem specialize_eq (hG : IsGaussVariable w F t) {f s : Ω} (h : IsRationalSpecialization F t c f s) : specialize F t c f = s := by
  have he : ∃ s, IsRationalSpecialization F t c f s := ⟨s, h⟩
  rw [specialize, dif_pos he]; exact isRationalSpecialization_unique hG he.choose_spec h

end
end Approximation
end Desingularization.LogResolution.PushedBall

end RationalSpecialization
