module

public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

section CoeffsNormBounded

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

theorem norm_add_le_max (x y : M) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem norm_sub_le_max (x y : M) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

def integerRing (E : Subfield M) : Subring M where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨E.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨E.one_mem, by rw [norm_one]⟩
  add_mem' {a b} ha hb := ⟨E.add_mem ha.1 hb.1, (norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨E.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  neg_mem' {a} ha := ⟨E.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

def CoeffsMemNormLE (E : Subfield M) (δ : ℝ) (f : M[X]) : Prop := ∀ i, f.coeff i ∈ E ∧ ‖f.coeff i‖ ≤ δ

variable {E : Subfield M}

theorem coeffsMemNormLE_one_iff_mem_lifts {f : M[X]} : CoeffsMemNormLE E 1 f ↔ f ∈ lifts (integerRing E).subtype := by
  rw [lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩; rw [← hx]; exact x.2

theorem exists_map_subtype_eq (A : Subring M) {f : M[X]} (h : ∀ i, f.coeff i ∈ A) :
    ∃ f₀ : A[X], f₀.map A.subtype = f := by
  have hc : (↑f.coeffs : Set M) ⊆ A := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact h n
  exact ⟨f.toSubring A hc, map_toSubring _ _ hc⟩

theorem norm_eval_le_of_norm_coeff_le {δ : ℝ} (hδ : 0 ≤ δ) {θ : M} (hθ : ‖θ‖ ≤ 1) {f : M[X]}
    (hf : ∀ i, ‖f.coeff i‖ ≤ δ) : ‖f.eval θ‖ ≤ δ := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun i _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖f.coeff i‖ * ‖θ‖ ^ i ≤ δ * 1 :=
        mul_le_mul (hf i) (pow_le_one₀ (norm_nonneg _) hθ) (by positivity) hδ
    _ = δ := mul_one δ

theorem CoeffsMemNormLE.norm_eval_le {δ : ℝ} (hδ : 0 ≤ δ) {θ : M} (hθ : ‖θ‖ ≤ 1) {f : M[X]} (hf : CoeffsMemNormLE E δ f) :
    ‖f.eval θ‖ ≤ δ := norm_eval_le_of_norm_coeff_le hδ hθ fun i => (hf i).2

theorem CoeffsMemNormLE.mono {δ δ' : ℝ} (h : δ ≤ δ') {f : M[X]} (hf : CoeffsMemNormLE E δ f) : CoeffsMemNormLE E δ' f :=
  fun i => ⟨(hf i).1, (hf i).2.trans h⟩

theorem coeffsMemNormLE_zero {δ : ℝ} (hδ : 0 ≤ δ) : CoeffsMemNormLE E δ (0 : M[X]) := fun i => by
  simp only [coeff_zero, norm_zero]; exact ⟨E.zero_mem, hδ⟩

theorem CoeffsMemNormLE.add {δ : ℝ} {f g : M[X]} (hf : CoeffsMemNormLE E δ f) (hg : CoeffsMemNormLE E δ g) : CoeffsMemNormLE E δ (f + g) :=
  fun i => by
    rw [coeff_add]
    exact ⟨E.add_mem (hf i).1 (hg i).1, (norm_add_le_max _ _).trans (max_le (hf i).2 (hg i).2)⟩

theorem coeffsMemNormLE_C {δ : ℝ} (hδ : 0 ≤ δ) {a : M} (ha : a ∈ E) (ha1 : ‖a‖ ≤ δ) : CoeffsMemNormLE E δ (C a) :=
  fun i => by
    rw [coeff_C]
    split_ifs
    · exact ⟨ha, ha1⟩
    · simp only [norm_zero]; exact ⟨E.zero_mem, hδ⟩

theorem CoeffsMemNormLE.mul {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) {f g : M[X]} (hf : CoeffsMemNormLE E δ₁ f)
    (hg : CoeffsMemNormLE E δ₂ g) : CoeffsMemNormLE E (δ₁ * δ₂) (f * g) := fun n => by
  rw [coeff_mul]
  refine ⟨E.sum_mem fun x _ => E.mul_mem (hf _).1 (hg _).1, ?_⟩
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h₁ h₂) fun x _ => ?_
  rw [norm_mul]; exact mul_le_mul (hf _).2 (hg _).2 (norm_nonneg _) h₁

theorem CoeffsMemNormLE.derivative {δ : ℝ} {f : M[X]} (hf : CoeffsMemNormLE E δ f) : CoeffsMemNormLE E δ (Polynomial.derivative f) :=
  fun n => by
    rw [coeff_derivative]
    have h1 : ((n : M) + 1) = ((n + 1 : ℕ) : M) := by push_cast; rfl
    refine ⟨E.mul_mem (hf _).1 (by rw [h1]; exact natCast_mem E _), ?_⟩
    rw [norm_mul, h1]
    have := IsUltrametricDist.norm_natCast_le_one M (n + 1)
    have h0 : 0 ≤ ‖f.coeff (n + 1)‖ := norm_nonneg _
    calc ‖f.coeff (n + 1)‖ * ‖((n + 1 : ℕ) : M)‖ ≤ ‖f.coeff (n + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left this h0
      _ ≤ δ := by rw [mul_one]; exact (hf _).2

theorem CoeffsMemNormLE.nonneg {δ : ℝ} {f : M[X]} (hf : CoeffsMemNormLE E δ f) : 0 ≤ δ := (norm_nonneg _).trans (hf 0).2

theorem coeffsMemNormLE_divByMonic_and_modByMonic {f q : M[X]} (hq : q.Monic) (hq1 : CoeffsMemNormLE E 1 q) (hf : CoeffsMemNormLE E 1 f) :
    CoeffsMemNormLE E 1 (f /ₘ q) ∧ CoeffsMemNormLE E 1 (f %ₘ q) := by
  obtain ⟨f₀, rfl⟩ := exists_map_subtype_eq (integerRing E) (fun i => hf i)
  obtain ⟨q₀, rfl⟩ := exists_map_subtype_eq (integerRing E) (fun i => hq1 i)
  have hq₀ : q₀.Monic := by
    rw [Monic, leadingCoeff] at hq ⊢
    rw [natDegree_map_eq_of_injective (integerRing E).subtype_injective, coeff_map] at hq
    exact (integerRing E).subtype_injective (by rw [hq]; rfl)
  rw [← map_divByMonic _ hq₀, ← map_modByMonic _ hq₀]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [coeff_map]; exact ((f₀ /ₘ q₀).coeff i).prop
  · rw [coeff_map]; exact ((f₀ %ₘ q₀).coeff i).prop

theorem coeffsMemNormLE_divByMonic_modByMonic {δ : ℝ} {f q : M[X]} (hq : q.Monic) (hq1 : CoeffsMemNormLE E 1 q) (hf : CoeffsMemNormLE E δ f) :
    CoeffsMemNormLE E δ (f /ₘ q) ∧ CoeffsMemNormLE E δ (f %ₘ q) := by
  have hδ := hf.nonneg
  by_cases hf0 : f = 0
  · subst hf0; rw [zero_divByMonic, zero_modByMonic]; exact ⟨coeffsMemNormLE_zero hδ, coeffsMemNormLE_zero hδ⟩
  obtain ⟨i, hi, hmax⟩ := f.support.exists_max_image (fun i => ‖f.coeff i‖)
    (nonempty_support_iff.2 hf0)
  set a := f.coeff i with ha
  have ha0 : a ≠ 0 := mem_support_iff.1 hi
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hf' : CoeffsMemNormLE E 1 (C a⁻¹ * f) := fun n => by
    rw [coeff_C_mul]
    refine ⟨E.mul_mem (E.inv_mem (hf i).1) (hf n).1, ?_⟩
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hapos, mul_one]
    by_cases hn : n ∈ f.support
    · exact hmax n hn
    · rw [notMem_support_iff.1 hn, norm_zero]; exact hapos.le
  have hfe : f = C a * (C a⁻¹ * f) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul]
  obtain ⟨h1, h2⟩ := coeffsMemNormLE_divByMonic_and_modByMonic hq hq1 hf'
  have huniq := div_modByMonic_unique (f := f) (C a * ((C a⁻¹ * f) /ₘ q))
    (C a * ((C a⁻¹ * f) %ₘ q)) hq ⟨by
      rw [mul_left_comm q, ← mul_add, modByMonic_add_div]
      exact hfe.symm, by
      rw [degree_C_mul ha0]; exact degree_modByMonic_lt _ hq⟩
  rw [huniq.1, huniq.2]
  have key : ∀ P : M[X], CoeffsMemNormLE E 1 P → CoeffsMemNormLE E δ (C a * P) := fun P hP n => by
    rw [coeff_C_mul, norm_mul]
    refine ⟨E.mul_mem (hf i).1 (hP n).1, ?_⟩
    calc ‖a‖ * ‖P.coeff n‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left (hP n).2 (norm_nonneg _)
      _ ≤ δ := by rw [mul_one]; exact (hf i).2
  exact ⟨key _ h1, key _ h2⟩

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end CoeffsNormBounded

section MonicRelationInverse

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

theorem mem_lifts_subtype_iff (A : Subring M) {p : M[X]} : p ∈ lifts A.subtype ↔ ∀ i, p.coeff i ∈ A := by
  rw [lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rintro ⟨x, hx⟩; rw [← hx]; exact x.2

theorem X_pow_add_sum_C_mul_X_pow_mem_lifts (A : Subring M) (m : ℕ) (d : Fin m → M) (hd : ∀ j, d j ∈ A) :
    (X ^ m + ∑ j, C (d j) * X ^ (j : ℕ) : M[X]) ∈ lifts A.subtype := by
  refine (lifts A.subtype).add_mem (X_pow_mem_lifts _ _) ((lifts A.subtype).sum_mem fun j _ => ?_)
  refine (lifts A.subtype).mul_mem ?_ (X_pow_mem_lifts _ _)
  exact C_mem_lifts A.subtype ⟨d j, hd j⟩

theorem eval_X_pow_add_sum_C_mul_X_pow (m : ℕ) (d : Fin m → M) (y : M) :
    (X ^ m + ∑ j, C (d j) * X ^ (j : ℕ) : M[X]).eval y = y ^ m + ∑ j, d j * y ^ (j : ℕ) := by
  simp [eval_finsetSum]

theorem exists_monic_relation_eval_of_monic_root (A : Subring M) {θ : M} {g : M[X]} (hg : g.Monic) (hgA : ∀ i, g.coeff i ∈ A)
    (hgθ : g.eval θ = 0) {f : M[X]} (hf : ∀ i, f.coeff i ∈ A) :
    ∃ n, ∃ c : Fin n → M, (∀ i, c i ∈ A) ∧
      (f.eval θ) ^ n + ∑ i, c i * (f.eval θ) ^ (i : ℕ) = 0 := by
  obtain ⟨g₀, hg₀⟩ := exists_map_subtype_eq A hgA
  obtain ⟨f₀, hf₀⟩ := exists_map_subtype_eq A hf
  have hg₀m : g₀.Monic := by
    rw [Monic, leadingCoeff] at hg ⊢
    rw [← hg₀, natDegree_map_eq_of_injective A.subtype_injective, coeff_map] at hg
    exact A.subtype_injective (by rw [hg]; rfl)
  have hθ : IsIntegral A θ := ⟨g₀, hg₀m, by
    rw [eval₂_eq_eval_map]; change eval θ (g₀.map A.subtype) = 0; rw [hg₀]; exact hgθ⟩
  have hmem : f.eval θ ∈ Algebra.adjoin A {θ} := by
    have : f.eval θ = aeval θ f₀ := by
      rw [aeval_def, eval₂_eq_eval_map]; change _ = eval θ (f₀.map A.subtype); rw [hf₀]
    rw [this]; exact aeval_mem_adjoin_singleton A θ
  obtain ⟨F, hFm, hF⟩ := adjoin_le_integralClosure hθ hmem
  refine ⟨F.natDegree, fun i => (F.coeff i : M), fun i => (F.coeff i).2, ?_⟩
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hFm.coeff_natDegree] at hF
  rw [Fin.sum_univ_eq_sum_range (fun i => (F.coeff i : M) * (f.eval θ) ^ i) F.natDegree]
  rw [← hF, add_comm]
  congr 1
  · simp

theorem exists_inv_eq_eval_of_monic_relation (A : Subfield M) {y : M} (hy : y ≠ 0)
    (h : ∃ n, ∃ c : Fin n → M, (∀ i, c i ∈ A) ∧ y ^ n + ∑ i, c i * y ^ (i : ℕ) = 0) :
    ∃ U : M[X], (∀ i, U.coeff i ∈ A) ∧ y⁻¹ = U.eval y := by
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, (∃ c : Fin n → M, (∀ i, c i ∈ A) ∧
      y ^ n + ∑ i, c i * y ^ (i : ℕ) = 0) ∧ ∀ m < n, ¬ ∃ c : Fin m → M, (∀ i, c i ∈ A) ∧
      y ^ m + ∑ i, c i * y ^ (i : ℕ) = 0 := ⟨Nat.find h, Nat.find_spec h, fun m => Nat.find_min h⟩
  obtain ⟨c, hcA, hc⟩ := hn
  cases n with
  | zero => simp at hc
  | succ m =>
    set T := y ^ m + ∑ j : Fin m, c j.succ * y ^ (j : ℕ) with hT
    have hyT : y * T + c 0 = 0 := by
      rw [← hc, Fin.sum_univ_succ, hT, mul_add, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      ring_nf
    have hc0 : c 0 ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hyT
      have hT0 : T = 0 := (mul_eq_zero.1 hyT).resolve_left hy
      exact hmin m (Nat.lt_succ_self m) ⟨fun j => c j.succ, fun j => hcA _, hT0⟩
    refine ⟨C (-(c 0)⁻¹) * (X ^ m + ∑ j : Fin m, C (c j.succ) * X ^ (j : ℕ)), fun i => ?_, ?_⟩
    · rw [coeff_C_mul]
      refine A.mul_mem (A.neg_mem (A.inv_mem (hcA 0))) ?_
      exact (mem_lifts_subtype_iff A.toSubring).1
        (X_pow_add_sum_C_mul_X_pow_mem_lifts A.toSubring m _ fun j => hcA j.succ) i
    · rw [eval_mul, eval_C, eval_X_pow_add_sum_C_mul_X_pow, ← hT]
      symm
      refine eq_inv_of_mul_eq_one_left ?_
      have : T * y = - c 0 := by rw [mul_comm]; linear_combination hyT
      rw [mul_assoc, this]; field_simp

theorem exists_norm_mul_eval_sub_one_lt_one (E : Subfield M) {y : M} (hy : ‖y‖ = 1)
    (h : ∃ n, ∃ c : Fin n → M, (∀ i, c i ∈ integerRing E) ∧ ‖y ^ n + ∑ i, c i * y ^ (i : ℕ)‖ < 1) :
    ∃ U : M[X], CoeffsMemNormLE E 1 U ∧ ‖y * U.eval y - 1‖ < 1 := by
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, (∃ c : Fin n → M, (∀ i, c i ∈ integerRing E) ∧
      ‖y ^ n + ∑ i, c i * y ^ (i : ℕ)‖ < 1) ∧ ∀ m < n, ¬ ∃ c : Fin m → M, (∀ i, c i ∈ integerRing E) ∧
      ‖y ^ m + ∑ i, c i * y ^ (i : ℕ)‖ < 1 := ⟨Nat.find h, Nat.find_spec h, fun m => Nat.find_min h⟩
  obtain ⟨c, hcA, hc⟩ := hn
  cases n with
  | zero => simp at hc
  | succ m =>
    set T := y ^ m + ∑ j : Fin m, c j.succ * y ^ (j : ℕ) with hT
    have hyT : y ^ (m + 1) + ∑ i, c i * y ^ (i : ℕ) = y * T + c 0 := by
      rw [Fin.sum_univ_succ, hT, mul_add, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      ring_nf
    rw [hyT] at hc
    have hc0 : ‖c 0‖ = 1 := by
      refine le_antisymm (hcA 0).2 (not_lt.1 fun h0 => ?_)
      have : ‖y * T‖ < 1 := by
        have e : y * T = (y * T + c 0) - c 0 := by ring
        rw [e]; exact (norm_sub_le_max _ _).trans_lt (max_lt hc h0)
      rw [norm_mul, hy, one_mul] at this
      exact hmin m (Nat.lt_succ_self m) ⟨fun j => c j.succ, fun j => hcA _, this⟩
    have hc0' : c 0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hc0; exact zero_ne_one hc0
    refine ⟨C (-(c 0)⁻¹) * (X ^ m + ∑ j : Fin m, C (c j.succ) * X ^ (j : ℕ)), ?_, ?_⟩
    · have h1 : CoeffsMemNormLE E 1 (C (-(c 0)⁻¹)) := coeffsMemNormLE_C zero_le_one
        (E.neg_mem (E.inv_mem (hcA 0).1)) (by rw [norm_neg, norm_inv, hc0, inv_one])
      have h2 : CoeffsMemNormLE E 1 (X ^ m + ∑ j : Fin m, C (c j.succ) * X ^ (j : ℕ)) :=
        coeffsMemNormLE_one_iff_mem_lifts.2 (X_pow_add_sum_C_mul_X_pow_mem_lifts (integerRing E) m _ fun j => hcA j.succ)
      simpa using h1.mul zero_le_one zero_le_one h2
    · rw [eval_mul, eval_C, eval_X_pow_add_sum_C_mul_X_pow, ← hT]
      have : y * (-(c 0)⁻¹ * T) - 1 = -(c 0)⁻¹ * (y * T + c 0) := by field_simp; ring
      rw [this, norm_mul, norm_neg, norm_inv, hc0, inv_one, one_mul]
      exact hc

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end MonicRelationInverse

section SmallMonicPolynomials

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {E : Subfield M} {θ : M}

def HasSmallMonic (E : Subfield M) (θ : M) (n : ℕ) : Prop :=
  ∃ c : Fin n → M, (∀ i, c i ∈ integerRing E) ∧ ‖θ ^ n + ∑ i, c i * θ ^ (i : ℕ)‖ < 1

theorem not_hasSmallMonic_zero : ¬ HasSmallMonic E θ 0 := by
  rintro ⟨c, -, hc⟩
  simp at hc

theorem norm_le_norm_sum_of_forall_lt_not_hasSmallMonic (hθ : ‖θ‖ ≤ 1) {r : ℕ} (hmin : ∀ m < r, ¬ HasSmallMonic E θ m) :
    ∀ n ≤ r, ∀ b : Fin n → M, (∀ i, b i ∈ E) → ∀ i, ‖b i‖ ≤ ‖∑ j, b j * θ ^ (j : ℕ)‖ := by
  intro n
  induction n with
  | zero => intro _ b _ i; exact i.elim0
  | succ m ih =>
    intro hm b hb
    set S := ∑ j : Fin m, b j.castSucc * θ ^ (j : ℕ) with hS
    have hIH : ∀ j : Fin m, ‖b j.castSucc‖ ≤ ‖S‖ :=
      ih (Nat.le_of_succ_le hm) (fun j => b j.castSucc) (fun j => hb _)
    set a := b (Fin.last m) with ha
    have hsum : ∑ j, b j * θ ^ (j : ℕ) = S + a * θ ^ m := by
      rw [Fin.sum_univ_castSucc]
      simp [hS, ha]
    have key : max ‖S‖ ‖a‖ ≤ ‖S + a * θ ^ m‖ := by
      have hθm : ‖a * θ ^ m‖ ≤ ‖a‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hθ)
      rcases lt_or_ge ‖a‖ ‖S‖ with hlt | hge
      · have hne : ‖S‖ ≠ ‖a * θ ^ m‖ := (hθm.trans_lt hlt).ne'
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left (hθm.trans hlt.le),
          max_eq_left hlt.le]
      · by_cases ha0 : a = 0
        · rw [ha0, zero_mul, add_zero, norm_zero, max_eq_left (norm_nonneg _)]
        have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
        have hng := hmin m (Nat.lt_of_succ_le hm)
        have hc : ∀ j : Fin m, b j.castSucc / a ∈ integerRing E := fun j =>
          ⟨E.div_mem (hb _) (hb _), by
            rw [norm_div, div_le_one hapos]; exact (hIH j).trans hge⟩
        have hnot : ¬ ‖θ ^ m + ∑ j : Fin m, b j.castSucc / a * θ ^ (j : ℕ)‖ < 1 :=
          fun h => hng ⟨_, hc, h⟩
        have e : θ ^ m + ∑ j : Fin m, b j.castSucc / a * θ ^ (j : ℕ) = a⁻¹ * (S + a * θ ^ m) := by
          rw [hS, mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [e, norm_mul, norm_inv, not_lt, le_inv_mul_iff₀ hapos, mul_one] at hnot
        exact max_le (hge.trans hnot) hnot
    rw [hsum]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (le_max_right _ _).trans key
    · exact ((hIH j).trans (le_max_left _ _)).trans key

theorem norm_coeff_le_norm_eval_of_natDegree_lt {r : ℕ}
    (hon : ∀ b : Fin r → M, (∀ i, b i ∈ E) → ∀ i, ‖b i‖ ≤ ‖∑ j, b j * θ ^ (j : ℕ)‖)
    {f : M[X]} (hf : f.natDegree < r) (hfE : ∀ i, f.coeff i ∈ E) :
    ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖ := by
  intro i
  rcases lt_or_ge i r with hi | hi
  · have := hon (fun j => f.coeff j) (fun j => hfE j) ⟨i, hi⟩
    rw [eval_eq_sum_range' hf, ← Fin.sum_univ_eq_sum_range (fun j => f.coeff j * θ ^ j) r]
    exact this
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi), norm_zero]
    exact norm_nonneg _

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end SmallMonicPolynomials

section MonicPolynomialEvalBound

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {E : Subfield M} {θ : M}

theorem exists_monic_norm_eval_le_max_mul (hθ : ‖θ‖ ≤ 1) {r : ℕ} (hr : 0 < r)
    (hon : ∀ f : M[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖)
    {g W : M[X]} (hgI : CoeffsMemNormLE E 1 g) (hgθ : g.eval θ = 0) (hW : CoeffsMemNormLE E 1 W)
    {g₁ : M[X]} (hg₁m : g₁.Monic) (hg₁d : g₁.natDegree = r) (hg₁ : CoeffsMemNormLE E 1 g₁)
    (hδ1 : ‖g₁.eval θ‖ ≤ 1) :
    ∃ g₂ : M[X], g₂.Monic ∧ g₂.natDegree = r ∧ CoeffsMemNormLE E 1 g₂ ∧
      ‖g₂.eval θ‖ ≤ max ‖(derivative g).eval θ * W.eval θ - 1‖ ‖g₁.eval θ‖ * ‖g₁.eval θ‖ := by
  set c := g₁.eval θ with hc
  set δ := ‖c‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hg₁1 : g₁ ≠ 1 := fun h => by rw [h, natDegree_one] at hg₁d; omega
  obtain ⟨hq, hρ⟩ := coeffsMemNormLE_divByMonic_and_modByMonic hg₁m hg₁ hgI
  set q := g /ₘ g₁ with hqd
  set ρ := g %ₘ g₁ with hρd
  have hdec : ρ + g₁ * q = g := modByMonic_add_div g g₁
  have e1 : ρ.eval θ = -(c * q.eval θ) := by
    have := congrArg (eval θ) hdec
    rw [eval_add, eval_mul, hgθ] at this
    rw [hc]; linear_combination this
  have hqθ : ‖q.eval θ‖ ≤ 1 := hq.norm_eval_le zero_le_one hθ
  have hρdeg : ρ.natDegree < r := hg₁d ▸ natDegree_modByMonic_lt _ hg₁m hg₁1
  have hρδ : CoeffsMemNormLE E δ ρ := fun i => ⟨(hρ i).1, by
    refine (hon ρ hρdeg (fun j => (hρ j).1) i).trans ?_
    rw [e1, norm_neg, norm_mul]
    exact mul_le_of_le_one_right hδ0 hqθ⟩
  set P := ρ * derivative g₁ * W with hPd
  have hP : CoeffsMemNormLE E δ P := by
    have := (hρδ.mul hδ0 zero_le_one hg₁.derivative).mul (mul_nonneg hδ0 zero_le_one)
      zero_le_one hW
    simpa using this
  obtain ⟨hq₂, hρ₂⟩ := coeffsMemNormLE_divByMonic_modByMonic hg₁m hg₁ hP
  set q₂ := P /ₘ g₁ with hq₂d
  set ρ₂ := P %ₘ g₁ with hρ₂d
  have hdec₂ : ρ₂ + g₁ * q₂ = P := modByMonic_add_div P g₁
  have hdeg₂ : ρ₂.degree < g₁.degree := degree_modByMonic_lt _ hg₁m
  refine ⟨g₁ + ρ₂, hg₁m.add_of_left hdeg₂, ?_, hg₁.add (hρ₂.mono hδ1), ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hdeg₂, hg₁d]
  have e2 : P.eval θ = ρ.eval θ * (derivative g₁).eval θ * W.eval θ := by
    rw [hPd, eval_mul, eval_mul]
  have e3 : P.eval θ = ρ₂.eval θ + c * q₂.eval θ := by
    rw [← hdec₂, eval_add, eval_mul]
  have e4 : (derivative g).eval θ = (derivative ρ).eval θ + (derivative g₁).eval θ * q.eval θ +
      c * (derivative q).eval θ := by
    rw [← hdec, derivative_add, derivative_mul, eval_add, eval_add, eval_mul, eval_mul]; ring
  set Y := (derivative g).eval θ
  set Wt := W.eval θ
  have hid : (g₁ + ρ₂).eval θ = c * (-(Y * Wt - 1) + ((derivative ρ).eval θ +
      c * (derivative q).eval θ) * Wt - q₂.eval θ) := by
    rw [eval_add]
    linear_combination (-1 : M) * e3 + e2 + c * Wt * e4 + (derivative g₁).eval θ * Wt * e1
  rw [hid, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hδ0
  have hWt : ‖Wt‖ ≤ 1 := hW.norm_eval_le zero_le_one hθ
  have hA : ‖((derivative ρ).eval θ + c * (derivative q).eval θ) * Wt‖ ≤ δ := by
    rw [norm_mul]
    refine mul_le_of_le_one_right hδ0 hWt |>.trans' ?_
    refine mul_le_mul_of_nonneg_right ((norm_add_le_max _ _).trans (max_le ?_ ?_)) (norm_nonneg _)
    · exact hρδ.derivative.norm_eval_le hδ0 hθ
    · rw [norm_mul]; exact mul_le_of_le_one_right hδ0 (hq.derivative.norm_eval_le zero_le_one hθ)
  have hB : ‖q₂.eval θ‖ ≤ δ := hq₂.norm_eval_le hδ0 hθ
  refine (norm_sub_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · rw [norm_neg]; exact le_max_left _ _
  · exact hA.trans (le_max_right _ _)
  · exact hB.trans (le_max_right _ _)

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end MonicPolynomialEvalBound

section MonicRootNormBound

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {E : Subfield M} {θ : M}

theorem exists_monic_norm_eval_lt_of_pos (hθ : ‖θ‖ ≤ 1) {r : ℕ} (hr : 0 < r)
    (hon : ∀ f : M[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖)
    {g W : M[X]} (hgI : CoeffsMemNormLE E 1 g) (hgθ : g.eval θ = 0) (hW : CoeffsMemNormLE E 1 W)
    (hl : ‖(derivative g).eval θ * W.eval θ - 1‖ < 1)
    {g₀ : M[X]} (hg₀m : g₀.Monic) (hg₀d : g₀.natDegree = r) (hg₀ : CoeffsMemNormLE E 1 g₀)
    (hδ₀ : ‖g₀.eval θ‖ < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ g₁ : M[X], g₁.Monic ∧ g₁.natDegree = r ∧ CoeffsMemNormLE E 1 g₁ ∧
      ‖g₁.eval θ‖ < ε := by
  set l := ‖(derivative g).eval θ * W.eval θ - 1‖
  set δ₀ := ‖g₀.eval θ‖
  set μ := max l δ₀
  have hμ1 : μ < 1 := max_lt hl hδ₀
  have hδ0 : 0 ≤ δ₀ := norm_nonneg _
  have hμ0 : 0 ≤ μ := hδ0.trans (le_max_right _ _)
  have hk : ∀ k : ℕ, ∃ g₁ : M[X], g₁.Monic ∧ g₁.natDegree = r ∧ CoeffsMemNormLE E 1 g₁ ∧
      ‖g₁.eval θ‖ ≤ μ ^ k * δ₀ := by
    intro k
    induction k with
    | zero => exact ⟨g₀, hg₀m, hg₀d, hg₀, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨g₁, h1, h2, h3, h4⟩ := ih
      have hδk : ‖g₁.eval θ‖ ≤ δ₀ :=
        h4.trans (mul_le_of_le_one_left hδ0 (pow_le_one₀ hμ0 hμ1.le))
      obtain ⟨g₂, h5, h6, h7, h8⟩ :=
        exists_monic_norm_eval_le_max_mul hθ hr hon hgI hgθ hW h1 h2 h3 (hδk.trans hδ₀.le)
      refine ⟨g₂, h5, h6, h7, h8.trans ?_⟩
      calc max l ‖g₁.eval θ‖ * ‖g₁.eval θ‖ ≤ μ * (μ ^ k * δ₀) :=
            mul_le_mul (max_le_max le_rfl hδk) h4 (norm_nonneg _) hμ0
        _ = μ ^ (k + 1) * δ₀ := by ring
  intro ε hε
  rcases hδ0.eq_or_lt with h0 | hpos
  · obtain ⟨g₁, h1, h2, h3, h4⟩ := hk 0
    exact ⟨g₁, h1, h2, h3, h4.trans_lt (by rw [← h0, mul_zero]; exact hε)⟩
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) hμ1
  obtain ⟨g₁, h1, h2, h3, h4⟩ := hk k
  refine ⟨g₁, h1, h2, h3, h4.trans_lt ?_⟩
  rwa [lt_div_iff₀ hpos] at hk'

theorem norm_le_one_of_monic_root {g : M[X]} (hg : g.Monic) (hgI : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hgθ : g.eval θ = 0) : ‖θ‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : (1 : ℝ) ≤ ‖θ‖ := h.le
  have hs := hg.as_sum
  rw [hs, eval_add, eval_pow, eval_X, eval_finsetSum] at hgθ
  set n := g.natDegree
  cases hn : n with
  | zero =>
    rw [hn] at hgθ; simp at hgθ
  | succ m =>
    rw [hn] at hgθ
    have hsum : ‖∑ i ∈ Finset.range (m + 1), eval θ (C (g.coeff i) * X ^ i)‖ ≤ ‖θ‖ ^ m := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
      calc ‖g.coeff i‖ * ‖θ‖ ^ i ≤ 1 * ‖θ‖ ^ m :=
            mul_le_mul (hgI i) (pow_le_pow_right₀ h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
              (by positivity) zero_le_one
        _ = ‖θ‖ ^ m := one_mul _
    have e : θ ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), eval θ (C (g.coeff i) * X ^ i) := by
      linear_combination hgθ
    have := congrArg norm e
    rw [norm_neg, norm_pow] at this
    have hlt : ‖θ‖ ^ m < ‖θ‖ ^ (m + 1) := pow_lt_pow_right₀ h (Nat.lt_succ_self m)
    linarith

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end MonicRootNormBound

section OrthonormalApproximateBasis

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

theorem eval_monic_eq_pow_add_sum {g : M[X]} (hg : g.Monic) (θ : M) :
    g.eval θ = θ ^ g.natDegree + ∑ i : Fin g.natDegree, g.coeff i * θ ^ (i : ℕ) := by
  conv_lhs => rw [hg.as_sum]
  rw [eval_add, eval_pow, eval_X, eval_finsetSum,
    ← Fin.sum_univ_eq_sum_range (fun i => eval θ (C (g.coeff i) * X ^ i)) g.natDegree]
  simp

theorem norm_le_one_and_exists_orthonormal_approx_basis (E : Subfield M) {θ : M} {g : M[X]} (hg : g.Monic) (hgI : CoeffsMemNormLE E 1 g)
    (hgθ : g.eval θ = 0) (hg' : ‖(derivative g).eval θ‖ = 1) :
    ‖θ‖ ≤ 1 ∧ ∃ r : ℕ, 0 < r ∧
      (∀ b : Fin r → M, (∀ i, b i ∈ E) → ∀ i, ‖b i‖ ≤ ‖∑ j, b j * θ ^ (j : ℕ)‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧
        ‖θ ^ r - ∑ j, b j * θ ^ (j : ℕ)‖ < ε := by
  classical
  have hθ : ‖θ‖ ≤ 1 := norm_le_one_of_monic_root hg (fun i => (hgI i).2) hgθ
  refine ⟨hθ, ?_⟩
  have hgood : ∃ n, HasSmallMonic E θ n :=
    ⟨g.natDegree, fun i => g.coeff i, fun i => hgI i, by
      rw [← eval_monic_eq_pow_add_sum hg, hgθ, norm_zero]; exact zero_lt_one⟩
  set r := Nat.find hgood with hrd
  have hr : HasSmallMonic E θ r := Nat.find_spec hgood
  have hmin : ∀ m < r, ¬ HasSmallMonic E θ m := fun m => Nat.find_min hgood
  have hpos : 0 < r := Nat.pos_of_ne_zero fun h => not_hasSmallMonic_zero (h ▸ hr)
  have hon := norm_le_norm_sum_of_forall_lt_not_hasSmallMonic hθ hmin r le_rfl
  have hon' : ∀ f : M[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) →
      ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖ := fun f hf hfE => norm_coeff_le_norm_eval_of_natDegree_lt hon hf hfE
  refine ⟨r, hpos, hon, ?_⟩
  obtain ⟨c₀, hc₀, hc₀'⟩ := hr
  set g₀ : M[X] := X ^ r + ∑ i : Fin r, C (c₀ i) * X ^ (i : ℕ) with hg₀d
  have hdeg : (∑ i : Fin r, C (c₀ i) * X ^ (i : ℕ)).degree < (X ^ r : M[X]).degree := by
    rw [degree_X_pow]; exact degree_sum_fin_lt c₀
  have hg₀m : g₀.Monic := monic_X_pow_add (degree_sum_fin_lt c₀)
  have hg₀n : g₀.natDegree = r := by
    rw [hg₀d, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hg₀I : CoeffsMemNormLE E 1 g₀ := coeffsMemNormLE_one_iff_mem_lifts.2 (X_pow_add_sum_C_mul_X_pow_mem_lifts _ r c₀ hc₀)
  have hg₀θ : ‖g₀.eval θ‖ < 1 := by rw [hg₀d, eval_X_pow_add_sum_C_mul_X_pow]; exact hc₀'
  obtain ⟨n, c, hc, hrel⟩ := exists_monic_relation_eval_of_monic_root (integerRing E) hg (fun i => hgI i) hgθ
    (f := derivative g) (fun i => hgI.derivative i)
  obtain ⟨U, hU, hUy⟩ := exists_norm_mul_eval_sub_one_lt_one E hg' ⟨n, c, hc, by rw [hrel, norm_zero]; exact zero_lt_one⟩
  have hW : CoeffsMemNormLE E 1 (U.comp (derivative g)) := by
    obtain ⟨U₀, hU₀⟩ := (mem_lifts _).1 (coeffsMemNormLE_one_iff_mem_lifts.1 hU)
    obtain ⟨G₀, hG₀⟩ := (mem_lifts _).1 (coeffsMemNormLE_one_iff_mem_lifts.1 hgI.derivative)
    exact coeffsMemNormLE_one_iff_mem_lifts.2 ((mem_lifts _).2 ⟨U₀.comp G₀, by rw [map_comp, hU₀, hG₀]⟩)
  have hl : ‖(derivative g).eval θ * (U.comp (derivative g)).eval θ - 1‖ < 1 := by
    rw [eval_comp]; exact hUy
  have hit := exists_monic_norm_eval_lt_of_pos hθ hpos hon' hgI hgθ hW hl hg₀m hg₀n hg₀I hg₀θ
  intro ε hε
  obtain ⟨g₁, h1, h2, h3, h4⟩ := hit ε hε
  refine ⟨fun j => -g₁.coeff j, fun j => E.neg_mem (h3 _).1, ?_⟩
  have e := eval_monic_eq_pow_add_sum h1 θ
  rw [h2] at e
  have key : θ ^ r - ∑ j : Fin r, -g₁.coeff j * θ ^ (j : ℕ) = g₁.eval θ := by
    rw [e]; simp [Finset.sum_neg_distrib]
  rw [key]; exact h4

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end OrthonormalApproximateBasis

section UnitFractionSet

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}
  {s : Fin e → M}

theorem norm_coeff_le_norm_aeval
    (hG : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) : ‖((a.coeff I : K') : M)‖ ≤ ‖aeval s a‖ := by
  have := hG (MvPolynomial.map (algebraMap K' M) a)
    (fun J => by rw [coeff_map]; exact (a.coeff J).2) I
  rw [coeff_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at this
  exact this

theorem norm_aeval_le_of_norm_coeff_le (hs1 : ∀ i, ‖s i‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) (a : MvPolynomial (Fin e) K')
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ ≤ C) : ‖aeval s a‖ ≤ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [norm_mul]
  have hp : ‖∏ i ∈ d.support, s i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
  calc ‖(algebraMap K' M) (a.coeff d)‖ * ‖∏ i ∈ d.support, s i ^ d i‖ ≤ C * 1 :=
        mul_le_mul (h d) hp (norm_nonneg _) hC
    _ = C := mul_one C

theorem aeval_mem_of_le {E : Subfield M} (hKE : K' ≤ E) (hsE : ∀ i, s i ∈ E)
    (a : MvPolynomial (Fin e) K') : aeval s a ∈ E := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact E.sum_mem fun d _ => E.mul_mem (hKE (a.coeff d).2)
    (prod_mem fun i _ => pow_mem (hsE i) _)

variable (K' s) in
def unitFractionSet : Set M :=
  {x | ∃ a h : MvPolynomial (Fin e) K', ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h}

theorem ne_zero_of_norm_eq_one {x : M} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h

variable (hG : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG hs1 in
theorem exists_norm_aeval_C_inv_mul_eq_one {a : MvPolynomial (Fin e) K'} (ha : aeval s a ≠ 0) :
    ∃ c : K', c ≠ 0 ∧ ‖aeval s (C c⁻¹ * a)‖ = 1 := by
  classical
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp)
  obtain ⟨I, hI, hmax⟩ := a.support.exists_max_image (fun I => ‖((a.coeff I : K') : M)‖)
    (by obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 ha0; exact ⟨d, mem_support_iff.2 hd⟩)
  have hc0 : a.coeff I ≠ 0 := mem_support_iff.1 hI
  have hcM : ((a.coeff I : K') : M) ≠ 0 := by exact_mod_cast hc0
  have hpos : 0 < ‖((a.coeff I : K') : M)‖ := norm_pos_iff.2 hcM
  refine ⟨a.coeff I, hc0, le_antisymm ?_ ?_⟩
  · refine norm_aeval_le_of_norm_coeff_le hs1 zero_le_one _ fun J => ?_
    rw [coeff_C_mul]
    push_cast
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hpos, mul_one]
    by_cases hJ : J ∈ a.support
    · exact hmax J hJ
    · rw [notMem_support_iff.1 hJ]; push_cast; rw [norm_zero]; exact hpos.le
  · have := norm_coeff_le_norm_aeval hG (C (a.coeff I)⁻¹ * a) I
    rw [coeff_C_mul] at this
    push_cast at this
    rwa [inv_mul_cancel₀ hcM, norm_one] at this

include hG hs1 in
theorem inv_mem_unitFractionSet {x : M} (hx : x ∈ unitFractionSet K' s) : x⁻¹ ∈ unitFractionSet K' s := by
  obtain ⟨a, h, hh, rfl⟩ := hx
  by_cases ha : aeval s a = 0
  · refine ⟨0, 1, by simp, ?_⟩; rw [ha, zero_div, inv_zero, map_zero, zero_div]
  obtain ⟨c, hc, hn⟩ := exists_norm_aeval_C_inv_mul_eq_one hG hs1 ha
  refine ⟨C c⁻¹ * h, C c⁻¹ * a, hn, ?_⟩
  have hcM : (c : M) ≠ 0 := by exact_mod_cast hc
  simp only [map_mul, MvPolynomial.aeval_C]
  have : (algebraMap K' M) c⁻¹ ≠ 0 := by
    rw [map_inv₀]; exact inv_ne_zero hcM
  rw [inv_div, mul_div_mul_left _ _ this]

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end UnitFractionSet

section UnitFractionField

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ApproximateSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}
  {s : Fin e → M}
  (hG : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

def unitFractionField : Subfield M where
  carrier := unitFractionSet K' s
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a1, h1, n1, rfl⟩ ⟨a2, h2, n2, rfl⟩
    have z1 := ne_zero_of_norm_eq_one n1
    have z2 := ne_zero_of_norm_eq_one n2
    refine ⟨a1 * h2 + a2 * h1, h1 * h2, by rw [map_mul, norm_mul, n1, n2, one_mul], ?_⟩
    simp only [map_add, map_mul]
    field_simp
  neg_mem' := by
    rintro _ ⟨a, h, n, rfl⟩
    exact ⟨-a, h, n, by rw [map_neg, neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨a1, h1, n1, rfl⟩ ⟨a2, h2, n2, rfl⟩
    refine ⟨a1 * a2, h1 * h2, by rw [map_mul, norm_mul, n1, n2, one_mul], ?_⟩
    rw [map_mul, map_mul, mul_div_mul_comm]
  inv_mem' := fun _ hx => inv_mem_unitFractionSet hG hs1 hx

theorem sup_closure_range_le_unitFractionField : K' ⊔ Subfield.closure (Set.range s) ≤ unitFractionField hG hs1 := by
  refine sup_le (fun x hx => ⟨C ⟨x, hx⟩, 1, by simp, by simp; rfl⟩) ?_
  rw [Subfield.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨X i, 1, by simp, by simp⟩

theorem exists_common_denominator_norm_eq_one {r : ℕ} (b : Fin r → M) (hb : ∀ i, b i ∈ unitFractionSet K' s) :
    ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ∀ i, b i = aeval s (a i) / aeval s h := by
  classical
  choose A H hH hb' using hb
  refine ⟨fun i => A i * ∏ j ∈ Finset.univ.erase i, H j, ∏ j, H j, ?_, fun i => ?_⟩
  · rw [map_prod, norm_prod]
    exact Finset.prod_eq_one fun j _ => hH j
  · have hP : aeval s (∏ j ∈ Finset.univ.erase i, H j) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ => ne_zero_of_norm_eq_one (hH j)
    rw [hb' i, map_mul, ← Finset.mul_prod_erase Finset.univ H (Finset.mem_univ i), map_mul,
      mul_div_mul_right _ _ hP]

end ApproximateSpan
end Desingularization.LogResolution.AlgClosedValuedFields

end UnitFractionField
