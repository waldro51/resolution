module

public import Desingularization.CompleteValuedFields.NormIntegralElements
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

@[expose] public section

section RestrictedSeriesEval

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

theorem coeff_formalPartialDeriv {R : Type*} [CommRing R] {j : ℕ} (m : Fin j) (F : MvPowerSeries (Fin j) R)
    (I : Fin j →₀ ℕ) : coeff I (formalPartialDeriv m F) = ((I m + 1 : ℕ) : R) * coeff (I + Finsupp.single m 1) F :=
  rfl

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

noncomputable def monomialEval (a : Fin j → K) (I : Fin j →₀ ℕ) : K := I.prod fun m e => a m ^ e

theorem evalTsum_eq_tsum (a : Fin j → K) (F : MvPowerSeries (Fin j) K) :
    evalTsum a F = ∑' I, coeff I F * monomialEval a I := rfl

theorem norm_monomialEval_le_one (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖monomialEval a I‖ ≤ 1 := by
  unfold monomialEval Finsupp.prod
  exact norm_prod_le_one _ _ fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha m)

theorem summable_coeff_mul_monomialEval [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) : Summable fun I => coeff I F * monomialEval a I := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, norm_mul] at hI ⊢
  exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one a ha I))

theorem norm_evalTsum_le {F : MvPowerSeries (Fin j) K} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ I, ‖coeff I F‖ ≤ C) (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) : ‖evalTsum a F‖ ≤ C := by
  rw [evalTsum_eq_tsum]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun I => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one a ha I)).trans (hF I)

theorem evalTsum_sub [CompleteSpace K] {F G : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (hG : IsRestricted G) (a : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) :
    evalTsum a (F - G) = evalTsum a F - evalTsum a G := by
  simp only [evalTsum_eq_tsum, map_sub, sub_mul]
  exact (summable_coeff_mul_monomialEval hF a ha).tsum_sub (summable_coeff_mul_monomialEval hG a ha)

theorem norm_coeff_formalPartialDeriv_le (m : Fin j) (F : MvPowerSeries (Fin j) K) (I : Fin j →₀ ℕ) :
    ‖coeff I (formalPartialDeriv m F)‖ ≤ ‖coeff (I + Finsupp.single m 1) F‖ := by
  rw [coeff_formalPartialDeriv, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

theorem isRestricted_formalPartialDeriv {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F) (m : Fin j) :
    IsRestricted (formalPartialDeriv m F) := by
  intro ε hε
  refine ((hF ε hε).preimage (f := fun I => I + Finsupp.single m 1)
    (add_left_injective _).injOn).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hI ⊢
  exact hI.trans (norm_coeff_formalPartialDeriv_le m F I)

end

section
variable {E K : Type*} [NormedField E] [NormedField K] [NormedAlgebra E K] {j : ℕ}

theorem norm_coeff_map_algebraMap (F : MvPowerSeries (Fin j) E) (I : Fin j →₀ ℕ) :
    ‖coeff I (MvPowerSeries.map (algebraMap E K) F)‖ = ‖coeff I F‖ := by
  rw [coeff_map, norm_algebraMap']

theorem isRestricted_map {F : MvPowerSeries (Fin j) E} (hF : IsRestricted F) :
    IsRestricted (MvPowerSeries.map (algebraMap E K) F) := by
  intro ε hε
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  rwa [norm_coeff_map_algebraMap] at hI

theorem formalPartialDeriv_map (m : Fin j) (F : MvPowerSeries (Fin j) E) :
    formalPartialDeriv m (MvPowerSeries.map (algebraMap E K) F) = MvPowerSeries.map (algebraMap E K) (formalPartialDeriv m F) := by
  ext I
  rw [coeff_map, coeff_formalPartialDeriv, coeff_formalPartialDeriv, coeff_map, map_mul, map_natCast]

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end RestrictedSeriesEval

section EvalTaylorBound

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

theorem monomialEval_add_single (x : Fin j → K) (J : Fin j →₀ ℕ) (n : Fin j) :
    monomialEval x (J + Finsupp.single n 1) = monomialEval x J * x n := by
  unfold monomialEval
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

theorem leibniz_monomialEval_add_single (x : Fin j → K) (J : Fin j →₀ ℕ) (m n : Fin j) :
    (((J + Finsupp.single n 1 : Fin j →₀ ℕ) m : ℕ) : K) * monomialEval x (J + Finsupp.single n 1 - Finsupp.single m 1) =
      x n * ((J m : K) * monomialEval x (J - Finsupp.single m 1)) + (if m = n then monomialEval x J else 0) := by
  by_cases hmn : m = n
  · subst hmn
    simp only [add_tsub_cancel_right, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      if_true, Nat.cast_add, Nat.cast_one]
    by_cases h0 : J m = 0
    · simp [h0]
    · have hJ : J = (J - Finsupp.single m 1) + Finsupp.single m 1 := by
        ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with h <;> [subst h; skip] <;> omega
      have := monomialEval_add_single x (J - Finsupp.single m 1) m
      rw [← hJ] at this
      rw [this]; ring
  · have hc : (J + Finsupp.single n 1 : Fin j →₀ ℕ) m = J m := by
      simp [Finsupp.single_apply, Ne.symm hmn]
    rw [hc, if_neg hmn, add_zero]
    by_cases h0 : J m = 0
    · simp [h0]
    · have hJ : J + Finsupp.single n 1 - Finsupp.single m 1 =
          (J - Finsupp.single m 1) + Finsupp.single n 1 := by
        ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with h1 h2 h2 <;> omega
      rw [hJ, monomialEval_add_single]; ring

noncomputable def monomialLinearTerm (a t : Fin j → K) (J : Fin j →₀ ℕ) : K :=
  ∑ m, (J m : K) * monomialEval a (J - Finsupp.single m 1) * t m

theorem monomialLinearTerm_add_single (a t : Fin j → K) (J : Fin j →₀ ℕ) (n : Fin j) :
    monomialLinearTerm a t (J + Finsupp.single n 1) = a n * monomialLinearTerm a t J + monomialEval a J * t n := by
  unfold monomialLinearTerm
  simp_rw [leibniz_monomialEval_add_single, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by ring
  · simp [ite_mul]

theorem monomialEval_taylor_bound_add_single (a b : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (J : Fin j →₀ ℕ) (n : Fin j)
    (h1 : ‖monomialEval b J - monomialEval a J‖ ≤ δ)
    (h2 : ‖monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J‖ ≤ δ ^ 2) :
    ‖monomialEval b (J + Finsupp.single n 1) - monomialEval a (J + Finsupp.single n 1)‖ ≤ δ ∧
    ‖monomialEval b (J + Finsupp.single n 1) - monomialEval a (J + Finsupp.single n 1) -
      monomialLinearTerm a (b - a) (J + Finsupp.single n 1)‖ ≤ δ ^ 2 := by
  rw [monomialEval_add_single, monomialEval_add_single, monomialLinearTerm_add_single]
  have hma := norm_monomialEval_le_one a ha J
  constructor
  · have : monomialEval b J * b n - monomialEval a J * a n = (monomialEval b J - monomialEval a J) * b n + monomialEval a J * (b n - a n) := by
      ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hb n)).trans h1
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hma).trans (hδ n)
  · have : monomialEval b J * b n - monomialEval a J * a n - (a n * monomialLinearTerm a (b - a) J + monomialEval a J * (b - a) n) =
        a n * (monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J) + (monomialEval b J - monomialEval a J) * (b n - a n) := by
      simp only [Pi.sub_apply]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans h2
    · rw [norm_mul, pow_two]; exact mul_le_mul h1 (hδ n) (norm_nonneg _) hδ0

theorem monomialEval_taylor_bound (a b : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (J : Fin j →₀ ℕ) :
    ‖monomialEval b J - monomialEval a J‖ ≤ δ ∧ ‖monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J‖ ≤ δ ^ 2 := by
  induction J using Finsupp.induction with
  | zero => simp [monomialEval, monomialLinearTerm, hδ0, sq_nonneg]
  | single_add n k J _ _ ih =>
    clear * - ih ha hb hδ0 hδ
    induction k with
    | zero => simpa using ih
    | succ k ihk =>
      have e : Finsupp.single n (k + 1) + J = (Finsupp.single n k + J) + Finsupp.single n 1 := by
        rw [add_comm (Finsupp.single n k + J), ← add_assoc, ← Finsupp.single_add, add_comm 1 k]
      rw [e]
      exact monomialEval_taylor_bound_add_single a b ha hb hδ0 hδ _ n ihk.1 ihk.2

end

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

theorem summable_of_norm_le_norm_coeff [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F)
    (u : (Fin j →₀ ℕ) → K) (hu : ∀ J, ‖u J‖ ≤ ‖coeff J F‖) : Summable u := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (hF ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hI ⊢
  exact hI.trans (hu I)

theorem norm_tsum_le_of_forall_norm_le {ι : Type*} [Nonempty ι] (u : ι → K) {B : ℝ} (hu : ∀ J, ‖u J‖ ≤ B) :
    ‖∑' J, u J‖ ≤ B :=
  (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le hu)

theorem evalTsum_formalPartialDeriv (F : MvPowerSeries (Fin j) K) (a : Fin j → K) (m : Fin j) :
    evalTsum a (formalPartialDeriv m F) = ∑' J, coeff J F * ((J m : K) * monomialEval a (J - Finsupp.single m 1)) := by
  rw [evalTsum_eq_tsum]
  let f : (Fin j →₀ ℕ) → K := fun J => coeff J F * ((J m : K) * monomialEval a (J - Finsupp.single m 1))
  have hinj : Function.Injective (fun I : Fin j →₀ ℕ => I + Finsupp.single m 1) :=
    add_left_injective _
  have hsupp : Function.support f ⊆ Set.range (fun I : Fin j →₀ ℕ => I + Finsupp.single m 1) := by
    intro J hJ
    have hm : J m ≠ 0 := by
      intro h0; apply hJ; simp [f, h0]
    refine ⟨J - Finsupp.single m 1, ?_⟩
    ext k; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h <;> [subst h; skip] <;> omega
  rw [← hinj.tsum_eq hsupp]
  congr 1; funext I
  simp only [f, coeff_formalPartialDeriv, add_tsub_cancel_right, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same]
  ring

theorem evalTsum_taylor_bound [CompleteSpace K] {F : MvPowerSeries (Fin j) K} (hF : IsRestricted F) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ I, ‖coeff I F‖ ≤ C) (a b : Fin j → K) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) :
    ‖evalTsum b F - evalTsum a F‖ ≤ C * δ ∧
    ‖evalTsum b F - evalTsum a F - ∑ m, evalTsum a (formalPartialDeriv m F) * (b m - a m)‖ ≤ C * δ ^ 2 := by
  have sb := summable_coeff_mul_monomialEval hF b hb
  have sa := summable_coeff_mul_monomialEval hF a ha
  have sl : ∀ m, Summable fun J => coeff J F * ((J m : K) * monomialEval a (J - Finsupp.single m 1)) *
      (b m - a m) := by
    intro m
    refine summable_of_norm_le_norm_coeff hF _ fun J => ?_
    simp only [norm_mul]
    have h1 : ‖((J m : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
    have h2 := norm_monomialEval_le_one a ha (J - Finsupp.single m 1)
    have h3 : ‖b m - a m‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (b m) (-a m)
      rw [← sub_eq_add_neg, norm_neg] at this
      exact this.trans (max_le (hb m) (ha m))
    calc ‖coeff J F‖ * (‖((J m : ℕ) : K)‖ * ‖monomialEval a (J - Finsupp.single m 1)‖) * ‖b m - a m‖
        ≤ ‖coeff J F‖ * (1 * 1) * 1 := by gcongr
      _ = ‖coeff J F‖ := by ring
  have e0 : evalTsum b F - evalTsum a F = ∑' J, coeff J F * (monomialEval b J - monomialEval a J) := by
    rw [evalTsum_eq_tsum, evalTsum_eq_tsum, ← sb.tsum_sub sa]
    congr 1; funext J; ring
  have e1 : evalTsum b F - evalTsum a F - ∑ m, evalTsum a (formalPartialDeriv m F) * (b m - a m) =
      ∑' J, coeff J F * (monomialEval b J - monomialEval a J - monomialLinearTerm a (b - a) J) := by
    rw [e0]
    simp_rw [evalTsum_formalPartialDeriv, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun m _ => sl m)]
    have sd : Summable fun J => coeff J F * (monomialEval b J - monomialEval a J) :=
      (sb.sub sa).congr fun J => by ring
    rw [← sd.tsum_sub (summable_sum fun m _ => sl m)]
    congr 1; funext J
    simp only [monomialLinearTerm, Pi.sub_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hne : Nonempty (Fin j →₀ ℕ) := ⟨0⟩
  constructor
  · rw [e0]
    refine norm_tsum_le_of_forall_norm_le _ fun J => ?_
    rw [norm_mul]
    exact mul_le_mul (hC J) (monomialEval_taylor_bound a b ha hb hδ0 hδ J).1 (norm_nonneg _) hC0
  · rw [e1]
    refine norm_tsum_le_of_forall_norm_le _ fun J => ?_
    rw [norm_mul]
    exact mul_le_mul (hC J) (monomialEval_taylor_bound a b ha hb hδ0 hδ J).2 (norm_nonneg _) hC0

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end EvalTaylorBound

section JacobianMatrixAt

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def jacobianMatrixAt (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) :
    Matrix (Fin j) (Fin j) P := Matrix.of fun i m => evalTsum a (formalPartialDeriv m (F i))

noncomputable def valueVectorAt (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) : Fin j → P :=
  fun i => evalTsum a (F i)

theorem norm_det_le_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n P) {M : ℝ}
    (hM : 1 ≤ M) (h : ∀ i k, ‖A i k‖ ≤ M) : ‖A.det‖ ≤ M ^ Fintype.card n := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  have hp : ‖∏ i, A (σ i) i‖ ≤ M ^ Fintype.card n := by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, M :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = M ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact hp
  · rw [Units.neg_smul, one_smul, norm_neg]; exact hp

theorem norm_adjugate_le_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n P) {M : ℝ}
    (hM : 1 ≤ M) (h : ∀ i k, ‖A i k‖ ≤ M) (i k : n) :
    ‖A.adjugate i k‖ ≤ M ^ Fintype.card n := by
  rw [Matrix.adjugate_apply]
  apply norm_det_le_pow _ hM
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp [hM, zero_le_one.trans hM]
  · exact h _ _

theorem norm_le_of_norm_mulVec_le (A : Matrix (Fin j) (Fin j) P) {M c : ℝ} (hM : 1 ≤ M) (hc : 0 < c)
    (h : ∀ i k, ‖A i k‖ ≤ M) (hd : c ≤ ‖A.det‖) (v : Fin j → P) {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ i, ‖A.mulVec v i‖ ≤ η) (m : Fin j) : ‖v m‖ ≤ M ^ j / c * η := by
  have hadj : A.adjugate.mulVec (A.mulVec v) = A.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : A.det * v m = ∑ i, A.adjugate m i * A.mulVec v i := by
    have := congrFun hadj m
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [← this]; rfl
  have hb : ‖A.det * v m‖ ≤ M ^ j * η := by
    rw [key]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [norm_mul]
    have := norm_adjugate_le_pow A hM h m i
    rw [Fintype.card_fin] at this
    exact mul_le_mul this (hw i) (norm_nonneg _) (by positivity)
  rw [norm_mul] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖v m‖ * c ≤ ‖v m‖ * ‖A.det‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖A.det‖ * ‖v m‖ := mul_comm _ _
    _ ≤ M ^ j * η := hb

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end JacobianMatrixAt

section NewtonStep

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure NewtonHypotheses (F : Fin j → MvPowerSeries (Fin j) P) (M c : ℝ) : Prop where
  restr : ∀ i, IsRestricted (F i)
  M1 : 1 ≤ M
  bd : ∀ i I, ‖coeff I (F i)‖ ≤ M
  c0 : 0 < c
  jac : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → c ≤ ‖(jacobianMatrixAt F a).det‖

variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem NewtonHypotheses.norm_jacobianMatrixAt_le (h : NewtonHypotheses F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1) (i m : Fin j) :
    ‖jacobianMatrixAt F a i m‖ ≤ M :=
  norm_evalTsum_le (zero_le_one.trans h.M1)
    (fun I => (norm_coeff_formalPartialDeriv_le m (F i) I).trans (h.bd i _)) a ha

theorem NewtonHypotheses.valueVectorAt_taylor_bound [CompleteSpace P] (h : NewtonHypotheses F M c) (a b : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ m, ‖b m - a m‖ ≤ δ) (i : Fin j) :
    ‖valueVectorAt F b i - valueVectorAt F a i‖ ≤ M * δ ∧
    ‖valueVectorAt F b i - valueVectorAt F a i - (jacobianMatrixAt F a).mulVec (b - a) i‖ ≤ M * δ ^ 2 := by
  have := evalTsum_taylor_bound (h.restr i) (zero_le_one.trans h.M1) (h.bd i) a b ha hb hδ0 hδ
  refine ⟨this.1, ?_⟩
  convert this.2 using 3 <;> rfl

noncomputable def newtonStep (F : Fin j → MvPowerSeries (Fin j) P) (a : Fin j → P) : Fin j → P :=
  a - (jacobianMatrixAt F a)⁻¹.mulVec (valueVectorAt F a)

theorem NewtonHypotheses.jacobianMatrixAt_mulVec_newtonStep_sub (h : NewtonHypotheses F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1) :
    (jacobianMatrixAt F a).mulVec (newtonStep F a - a) = -valueVectorAt F a := by
  have hu : IsUnit (jacobianMatrixAt F a).det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have := h.jac a ha; rw [h0, norm_zero] at this; linarith [h.c0]
  simp only [newtonStep, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

theorem NewtonHypotheses.newtonStep_quadratic_estimate [CompleteSpace P] (h : NewtonHypotheses F M c) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖valueVectorAt F a i‖ ≤ η) (hLη : M ^ j / c * η ≤ 1) :
    (∀ m, ‖newtonStep F a m - a m‖ ≤ M ^ j / c * η) ∧ (∀ m, ‖newtonStep F a m‖ ≤ 1) ∧
    ∀ i, ‖valueVectorAt F (newtonStep F a) i‖ ≤ M * (M ^ j / c * η) ^ 2 := by
  have hmul := h.jacobianMatrixAt_mulVec_newtonStep_sub a ha
  have h1 : ∀ m, ‖newtonStep F a m - a m‖ ≤ M ^ j / c * η := by
    intro m
    have := norm_le_of_norm_mulVec_le (jacobianMatrixAt F a) h.M1 h.c0 (h.norm_jacobianMatrixAt_le a ha) (h.jac a ha) (newtonStep F a - a) hη0
      (fun i => by rw [hmul, Pi.neg_apply, norm_neg]; exact hval i) m
    simpa using this
  have h2 : ∀ m, ‖newtonStep F a m‖ ≤ 1 := by
    intro m
    have e : newtonStep F a m = a m + (newtonStep F a m - a m) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha m) ((h1 m).trans hLη))
  refine ⟨h1, h2, fun i => ?_⟩
  have hL : 0 ≤ M ^ j / c * η :=
    mul_nonneg (div_nonneg (pow_nonneg (zero_le_one.trans h.M1) _) h.c0.le) hη0
  have := (h.valueVectorAt_taylor_bound a (newtonStep F a) ha h2 hL h1 i).2
  rw [hmul, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel] at this
  exact this

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end NewtonStep

section NewtonStepMem

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] {j : ℕ}

theorem evalTsum_mem [CompleteSpace P] (S : Subfield P) (hS : IsClosed (S : Set P))
    {F : MvPowerSeries (Fin j) P} (hF : IsRestricted F) (hFS : ∀ I, coeff I F ∈ S) (a : Fin j → P)
    (ha : ∀ m, ‖a m‖ ≤ 1) (haS : ∀ m, a m ∈ S) : evalTsum a F ∈ S := by
  have hs := (summable_coeff_mul_monomialEval hF a ha).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hFS I) ?_
  unfold monomialEval Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (haS m) _

theorem det_mem (S : Subfield P) (A : Matrix (Fin j) (Fin j) P) (h : ∀ i k, A i k ∈ S) :
    A.det ∈ S := by
  let A' : Matrix (Fin j) (Fin j) S := Matrix.of fun i k => ⟨A i k, h i k⟩
  have hA : A = A'.map S.subtype := by ext i k; rfl
  have h2 := RingHom.map_det S.subtype A'
  rw [RingHom.mapMatrix_apply] at h2
  rw [hA, ← h2]
  exact (A'.det).2

theorem newtonStep_mem [CompleteSpace P] (S : Subfield P) (hS : IsClosed (S : Set P))
    {F : Fin j → MvPowerSeries (Fin j) P} (hF : ∀ i, IsRestricted (F i))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) (m : Fin j) : newtonStep F a m ∈ S := by
  have hJ : ∀ i k, jacobianMatrixAt F a i k ∈ S := fun i k =>
    evalTsum_mem S hS (isRestricted_formalPartialDeriv (hF i) k)
      (fun I => by rw [coeff_formalPartialDeriv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
  have hV : ∀ i, valueVectorAt F a i ∈ S := fun i => evalTsum_mem S hS (hF i) (hFS i) a ha haS
  have hI : ∀ i k, (jacobianMatrixAt F a)⁻¹ i k ∈ S := by
    intro i k
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine S.mul_mem (S.inv_mem (det_mem S _ hJ)) ?_
    rw [Matrix.adjugate_apply]
    apply det_mem
    intro x y
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hJ _ _
  simp only [newtonStep, Pi.sub_apply]
  refine S.sub_mem (haS m) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact S.sum_mem fun k _ => S.mul_mem (hI m k) (hV k)

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end NewtonStepMem

section NewtonConvergence

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries Filter Topology

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}
variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem NewtonHypotheses.exists_valueVectorAt_eq_zero_near (h : NewtonHypotheses F M c) (S : Subfield P) (hS : IsClosed (S : Set P))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a0 : Fin j → P) (ha0 : ∀ m, ‖a0 m‖ ≤ 1)
    (ha0S : ∀ m, a0 m ∈ S) {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖valueVectorAt F a0 i‖ ≤ η)
    (hLη : M ^ j / c * η ≤ 1) (hq : M * (M ^ j / c) ^ 2 * η ≤ 1 / 2) :
    ∃ b : Fin j → P, (∀ m, ‖b m‖ ≤ 1) ∧ (∀ m, b m ∈ S) ∧ valueVectorAt F b = 0 ∧
      ∀ m, ‖b m - a0 m‖ ≤ M ^ j / c * η := by
  set L := M ^ j / c with hLdef
  have hL0 : 0 ≤ L := div_nonneg (pow_nonneg (zero_le_one.trans h.M1) _) h.c0.le
  let s : ℕ → Fin j → P := fun n => (newtonStep F)^[n] a0
  have hs : ∀ n, s (n + 1) = newtonStep F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, (∀ m, ‖s n m‖ ≤ 1) ∧ (∀ m, s n m ∈ S) ∧
      (∀ i, ‖valueVectorAt F (s n) i‖ ≤ η * (1 / 2) ^ n) ∧ (∀ m, ‖s n m - a0 m‖ ≤ L * η) ∧
      ∀ m, ‖s (n + 1) m - s n m‖ ≤ L * (η * (1 / 2) ^ n) := by
    intro n
    induction n with
    | zero =>
      have st := h.newtonStep_quadratic_estimate a0 ha0 hη0 hval hLη
      have e0 : s 0 = a0 := rfl
      refine ⟨ha0, ha0S, fun i => by rw [e0, pow_zero, mul_one]; exact hval i,
        fun m => by rw [e0, sub_self, norm_zero]; exact mul_nonneg hL0 hη0, ?_⟩
      intro m; rw [hs, e0, pow_zero, mul_one]; exact st.1 m
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      have hηn : 0 ≤ η * (1 / 2) ^ n := by positivity
      have hηle : η * (1 / 2) ^ n ≤ η :=
        mul_le_of_le_one_right hη0 (pow_le_one₀ (by norm_num) (by norm_num))
      have st := h.newtonStep_quadratic_estimate (s n) h1 hηn h3 ((mul_le_mul_of_nonneg_left hηle hL0).trans hLη)
      rw [← hs] at st
      have hv : ∀ i, ‖valueVectorAt F (s (n + 1)) i‖ ≤ η * (1 / 2) ^ (n + 1) := by
        intro i
        refine (st.2.2 i).trans ?_
        have hq' : M * L ^ 2 * (η * (1 / 2) ^ n) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hηle
            (mul_nonneg (zero_le_one.trans h.M1) (sq_nonneg L))).trans hq
        calc M * (L * (η * (1 / 2) ^ n)) ^ 2
            = (M * L ^ 2 * (η * (1 / 2) ^ n)) * (η * (1 / 2) ^ n) := by ring
          _ ≤ 1 / 2 * (η * (1 / 2) ^ n) := mul_le_mul_of_nonneg_right hq' hηn
          _ = η * (1 / 2) ^ (n + 1) := by ring
      have hηn1 : 0 ≤ η * (1 / 2) ^ (n + 1) := by positivity
      have hηle1 : η * (1 / 2) ^ (n + 1) ≤ η :=
        mul_le_of_le_one_right hη0 (pow_le_one₀ (by norm_num) (by norm_num))
      have st2 := h.newtonStep_quadratic_estimate (s (n + 1)) st.2.1 hηn1 hv
        ((mul_le_mul_of_nonneg_left hηle1 hL0).trans hLη)
      refine ⟨st.2.1, ?_, hv, ?_, ?_⟩
      · intro m; rw [hs]; exact newtonStep_mem S hS h.restr hFS (s n) h1 h2 m
      · intro m
        have e : s (n + 1) m - a0 m = (s (n + 1) m - s n m) + (s n m - a0 m) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((h5 m).trans (mul_le_mul_of_nonneg_left hηle hL0)) (h4 m))
      · intro m; rw [hs (n + 1)]; exact st2.1 m
  have hcau : ∀ m, CauchySeq fun n => s n m := by
    intro m
    refine cauchySeq_of_le_geometric_two (C := 2 * (L * η)) fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    refine ((inv n).2.2.2.2 m).trans (le_of_eq ?_)
    rw [one_div, inv_pow]
    field_simp
  choose b hb using fun m => cauchySeq_tendsto_of_complete (hcau m)
  have hbn : ∀ m, Tendsto (fun n => ‖b m - s n m‖) atTop (𝓝 0) := by
    intro m
    have := (hb m).sub_const (b m)
    rw [sub_self] at this
    have := this.norm
    rw [norm_zero] at this
    simpa [norm_sub_rev] using this
  refine ⟨b, fun m => ?_, fun m => ?_, ?_, fun m => ?_⟩
  · exact le_of_tendsto' ((hb m).norm) fun n => (inv n).1 m
  · exact hS.mem_of_tendsto (hb m) (Eventually.of_forall fun n => (inv n).2.1 m)
  · have hb1 : ∀ m, ‖b m‖ ≤ 1 := fun m => le_of_tendsto' ((hb m).norm) fun n => (inv n).1 m
    funext i
    rw [Pi.zero_apply, ← norm_le_zero_iff]
    have hT : Tendsto (fun n => M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n) atTop (𝓝 0) := by
      have t1 : Tendsto (fun n => ∑ m, ‖b m - s n m‖) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin j)) fun m _ => hbn m
      have t2 : Tendsto (fun n : ℕ => η * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul η
      simpa using (t1.const_mul M).add t2
    refine ge_of_tendsto' hT fun n => ?_
    have hd : ∀ m, ‖b m - s n m‖ ≤ ∑ m, ‖b m - s n m‖ := fun m =>
      Finset.single_le_sum (f := fun m => ‖b m - s n m‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ m)
    have lip := (h.valueVectorAt_taylor_bound (s n) b (inv n).1 hb1
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hd i).1
    calc ‖valueVectorAt F b i‖ = ‖(valueVectorAt F b i - valueVectorAt F (s n) i) + valueVectorAt F (s n) i‖ := by ring_nf
      _ ≤ ‖valueVectorAt F b i - valueVectorAt F (s n) i‖ + ‖valueVectorAt F (s n) i‖ := norm_add_le _ _
      _ ≤ M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n := add_le_add lip ((inv n).2.2.1 i)
  · exact le_of_tendsto' (((hb m).sub_const (a0 m)).norm) fun n => (inv n).2.2.2.1 m

theorem NewtonHypotheses.eq_of_valueVectorAt_eq_zero (h : NewtonHypotheses F M c) (a b : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hva : valueVectorAt F a = 0) (hvb : valueVectorAt F b = 0)
    (hab : ∀ m, ‖b m - a m‖ * (M * (M ^ j / c)) < 1) : a = b := by
  by_contra hne
  have : ∃ m, b m ≠ a m := by
    by_contra h0; push_neg at h0; exact hne (funext fun m => (h0 m).symm)
  obtain ⟨m1, hm1⟩ := this
  haveI : Nonempty (Fin j) := ⟨m1⟩
  obtain ⟨m0, -, hm0⟩ := Finset.exists_max_image Finset.univ (fun m => ‖b m - a m‖)
    Finset.univ_nonempty
  set δ := ‖b m0 - a m0‖
  have hδpos : 0 < δ :=
    lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hm1)) (hm0 m1 (Finset.mem_univ _))
  have hT : ∀ i, ‖(jacobianMatrixAt F a).mulVec (b - a) i‖ ≤ M * δ ^ 2 := by
    intro i
    have := (h.valueVectorAt_taylor_bound a b ha hb hδpos.le (fun m => hm0 m (Finset.mem_univ _)) i).2
    rw [hva, hvb] at this
    simpa using this
  have hv := norm_le_of_norm_mulVec_le (jacobianMatrixAt F a) h.M1 h.c0 (h.norm_jacobianMatrixAt_le a ha) (h.jac a ha) (b - a)
    (mul_nonneg (zero_le_one.trans h.M1) (sq_nonneg _)) hT m0
  rw [Pi.sub_apply] at hv
  have h1 := hab m0
  have : δ * (M * (M ^ j / c)) ≥ 1 := by
    have e : M ^ j / c * (M * δ ^ 2) = δ * (δ * (M * (M ^ j / c))) := by ring
    rw [e] at hv
    by_contra hlt; push_neg at hlt
    have := mul_lt_mul_of_pos_left hlt hδpos
    linarith
  linarith

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end NewtonConvergence
