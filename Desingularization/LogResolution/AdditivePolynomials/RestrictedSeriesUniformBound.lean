module

public import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative

@[expose] public section

section CoefficientLiftOfAction

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_lt_one_trans {x y z : P} (h1 : ‖x - y‖ < 1) (h2 : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h1 h2)

lemma norm_mul_sub_mul_lt_one {x x' y y' : P} (hx : ‖x‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) (h1 : ‖x - x'‖ < 1)
    (h2 : ‖y - y'‖ < 1) : ‖x * y - x' * y'‖ < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖x‖ * ‖y - y'‖ ≤ 1 * ‖y - y'‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2
  · rw [norm_mul]
    calc ‖x - x'‖ * ‖y'‖ ≤ ‖x - x'‖ * 1 := mul_le_mul_of_nonneg_left hy' (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

lemma norm_sum_sub_sum_lt_one {ι : Type*} (s : Finset ι) (f g : ι → P) (h : ∀ i ∈ s, ‖f i - g i‖ < 1) :
    ‖∑ i ∈ s, f i - ∑ i ∈ s, g i‖ < 1 := by
  rw [← Finset.sum_sub_distrib]; exact norm_sum_lt_one s _ h

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {C : Subring P}
  {D : ℕ → C → C}

def IsCoeffLiftOfAction (D : ℕ → C → C) (x : C) (p : Polynomial P) : Prop :=
  ‖(x : P)‖ ≤ 1 ∧ CoeffsNormLeOne p ∧ ∀ m, ‖p.coeff m - (D m x : P)‖ < 1

variable (hD : IsLiftedGaAction K' C D)
include hD

lemma isCoeffLiftOfAction_one : IsCoeffLiftOfAction D 1 1 := by
  refine ⟨by simp, coeffsNormLeOne_one, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hD.zero]; simp
  · rw [Polynomial.coeff_one, if_neg hm.ne', zero_sub, norm_neg]
    exact hD.base m 1 hm (by simpa using K'.one_mem) (by simp)

lemma isCoeffLiftOfAction_mul {x y : C} {p p' : Polynomial P} (h : IsCoeffLiftOfAction D x p) (h' : IsCoeffLiftOfAction D y p') :
    IsCoeffLiftOfAction D (x * y) (p * p') := by
  obtain ⟨hx, hp, hxp⟩ := h
  obtain ⟨hy, hp', hyp⟩ := h'
  refine ⟨by rw [Subring.coe_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy,
    coeffsNormLeOne_mul hp hp', fun m => ?_⟩
  have h1 := hD.mul m x y hx hy
  push_cast at h1
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * p'.coeff j)]
  refine norm_sub_lt_one_trans (y := ∑ i ∈ Finset.range (m + 1), (D i x : P) * (D (m - i) y : P)) ?_ ?_
  · exact norm_sum_sub_sum_lt_one _ _ _ fun i _ => norm_mul_sub_mul_lt_one (hp i) (hD.le _ _ hy).1 (hxp i) (hyp _)
  · rw [← norm_neg, neg_sub]; exact h1

lemma isCoeffLiftOfAction_pow {x : C} {p : Polynomial P} (h : IsCoeffLiftOfAction D x p) (e : ℕ) : IsCoeffLiftOfAction D (x ^ e) (p ^ e) := by
  induction e with
  | zero => simpa using isCoeffLiftOfAction_one hD
  | succ e ih => rw [pow_succ, pow_succ]; exact isCoeffLiftOfAction_mul hD ih h

lemma isCoeffLiftOfAction_substMonomial {σ : Type} {aC : σ → C} {q : σ → Polynomial P} (h : ∀ ν, IsCoeffLiftOfAction D (aC ν) (q ν))
    (I : σ →₀ ℕ) : IsCoeffLiftOfAction D (I.prod fun ν e => aC ν ^ e) (substMonomial q I) := by
  classical
  unfold substMonomial Finsupp.prod
  induction I.support using Finset.induction_on with
  | empty => simpa using isCoeffLiftOfAction_one hD
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact isCoeffLiftOfAction_mul hD (isCoeffLiftOfAction_pow hD (h b) _) ih

lemma norm_apply_sum_sub_sum_apply_lt_one (m : ℕ) {ι : Type*} (s : Finset ι) (f : ι → C) (hf : ∀ i ∈ s, ‖(f i : P)‖ ≤ 1) :
    ‖(D m (∑ i ∈ s, f i) : P) - ∑ i ∈ s, (D m (f i) : P)‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    exact (hD.le m 0 (by simp)).2 (by simp)
  | insert b s hb ih =>
    have hs : ‖((∑ i ∈ s, f i : C) : P)‖ ≤ 1 := by
      push_cast
      exact norm_sum_le_one _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h1 := hD.add m (f b) (∑ i ∈ s, f i) (hf b (Finset.mem_insert_self _ _)) hs
    push_cast at h1
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    refine norm_sub_lt_one_trans (y := (D m (f b) : P) + (D m (∑ i ∈ s, f i) : P)) (by rwa [sub_add_eq_sub_sub]) ?_
    rw [add_sub_add_left_eq_sub]
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma norm_apply_mul_sub_mul_apply_lt_one (m : ℕ) (g x : C) (hg : (g : P) ∈ K') (hg1 : ‖(g : P)‖ ≤ 1) (hx : ‖(x : P)‖ ≤ 1) :
    ‖(D m (g * x) : P) - (g : P) * (D m x : P)‖ < 1 := by
  have h1 := hD.mul m g x hg1 hx
  push_cast at h1
  refine norm_sub_lt_one_trans h1 ?_
  rw [Finset.sum_range_succ', hD.zero, Nat.sub_zero, add_sub_cancel_right]
  exact norm_sum_lt_one _ _ fun i _ => by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
      (hD.base (i + 1) g (Nat.succ_pos i) hg hg1) (hD.le _ _ hx).1

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

end CoefficientLiftOfAction

section SubstitutionCoefficientApprox

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {C : Subring P} {D : ℕ → C → C}

lemma coe_finsuppProd_pow_eq_monomialEval {σ : Type} (aC : σ → C) (I : σ →₀ ℕ) :
    (((I.prod fun ν e => aC ν ^ e : C)) : P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  push_cast
  rfl

theorem norm_substPolynomialsCoeff_sub_lt_one (hD : IsLiftedGaAction K' C D) (hKC : K'.toSubring ≤ C) {σ : Type} {aC : σ → C}
    {q : σ → Polynomial P} (hq : ∀ ν, IsCoeffLiftOfAction D (aC ν) (q ν)) {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (hGK : ∀ I, coeff I G ∈ K' ∧ ‖coeff I G‖ ≤ 1) (y : C)
    (hy : (y : P) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (aC ν : P)) G) (m : ℕ) :
    ‖substPolynomialsCoeff q G m - (D m y : P)‖ < 1 := by
  classical
  have hqle : ∀ ν, CoeffsNormLeOne (q ν) := fun ν => (hq ν).2.1
  set S := (hG (1 / 2) (by norm_num)).toFinset
  have hout : ∀ I ∉ S, ‖coeff I G‖ ≤ 1 / 2 := fun I hI => by
    have : ¬ (1 / 2 ≤ ‖coeff I G‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact (not_le.1 this).le
  let gC : (σ →₀ ℕ) → C := fun I => ⟨coeff I G, hKC (hGK I).1⟩
  let mC : (σ →₀ ℕ) → C := fun I => I.prod fun ν e => aC ν ^ e
  have hmC : ∀ I, IsCoeffLiftOfAction D (mC I) (substMonomial q I) := isCoeffLiftOfAction_substMonomial hD hq
  have hmono : ∀ I, ((mC I : C) : P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I := coe_finsuppProd_pow_eq_monomialEval aC
  have hmle : ∀ I, ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I‖ ≤ 1 := fun I => hmono I ▸ (hmC I).1
  let T : C := ∑ I ∈ S, gC I * mC I
  have hT : (T : P) = ∑ I ∈ S, coeff I G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I := by
    simp only [T]; push_cast
    exact Finset.sum_congr rfl fun I _ => by rw [hmono]
  have hgm : ∀ I, ‖coeff I G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (aC ν : P)) I‖ ≤ 1 := fun I => by
    rw [norm_mul]; exact mul_le_one₀ (hGK I).2 (norm_nonneg _) (hmle I)
  have h1 : ‖(y : P) - T‖ ≤ 1 / 2 := by
    rw [hy, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine norm_tsum_sub_sum_le (summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_norm_le hG hmle)) S (by norm_num) ?_
    intro I hI
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hmle I)).trans (hout I hI)
  have h2 : ‖substPolynomialsCoeff q G m - ∑ I ∈ S, coeff I G * (substMonomial q I).coeff m‖ < 1 := by
    refine lt_of_le_of_lt (norm_tsum_sub_sum_le (summable_coeff_mul_coeff_substMonomial hqle hG m) S (c := 1 / 2) (by norm_num) ?_)
      (by norm_num)
    intro I hI
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (coeffsNormLeOne_substMonomial hqle I m)).trans (hout I hI)
  have hTn : ‖(T : P)‖ ≤ 1 := by rw [hT]; exact norm_sum_le_one _ _ fun I _ => hgm I
  have hyT : ‖((y - T : C) : P)‖ ≤ 1 / 2 := by push_cast; exact h1
  have h3 : ‖(D m T : P) - (D m y : P)‖ < 1 := by
    have ha := hD.add m T (y - T) hTn (hyT.trans (by norm_num))
    rw [add_sub_cancel] at ha
    have hb := (hD.le m (y - T) (hyT.trans (by norm_num))).2 (hyT.trans_lt (by norm_num))
    push_cast at ha
    have e : (D m T : P) - (D m y : P) =
        -((D m y : P) - (D m T : P) - (D m (y - T) : P)) + -(D m (y - T) : P) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_neg]; exact ha
    · rw [norm_neg]; exact hb
  have hterm : ∀ I, ‖((gC I * mC I : C) : P)‖ ≤ 1 := fun I => by
    push_cast; simp only [gC]; rw [hmono]; exact hgm I
  have h4 := norm_apply_sum_sub_sum_apply_lt_one hD m S (fun I => gC I * mC I) fun I _ => hterm I
  have h5 : ‖∑ I ∈ S, coeff I G * (substMonomial q I).coeff m - ∑ I ∈ S, (D m (gC I * mC I) : P)‖ < 1 := by
    refine norm_sum_sub_sum_lt_one _ _ _ fun I _ => ?_
    have hv := norm_apply_mul_sub_mul_apply_lt_one hD m (gC I) (mC I) (hGK I).1 (hGK I).2 (hmC I).1
    have hvi : ‖coeff I G * (substMonomial q I).coeff m - coeff I G * (D m (mC I) : P)‖ < 1 := by
      rw [← mul_sub, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hGK I).2) ((hmC I).2.2 m)
    refine norm_sub_lt_one_trans hvi ?_
    rw [← norm_neg, neg_sub]; exact hv
  exact norm_sub_lt_one_trans h2 (norm_sub_lt_one_trans h5 (norm_sub_lt_one_trans (by rw [← norm_neg, neg_sub]; exact h4) h3))

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

end SubstitutionCoefficientApprox

section RestrictedSeriesUniformBound

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

lemma exists_uniform_bound_lt_one_of_tendsto_zero {f : ℕ → ℝ} (hlt : ∀ n, f n < 1)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : ∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ n, f n ≤ β := by
  obtain ⟨N0, hN0⟩ :=
    Filter.eventually_atTop.mp (hf.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 2))
  obtain ⟨i, -, hi⟩ := (Finset.range (N0 + 1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max (f i) (1 / 2), le_max_of_le_right (by norm_num),
    max_lt (hlt i) (by norm_num), fun n => ?_⟩
  by_cases hn : n < N0 + 1
  · exact le_max_of_le_left (hi n (Finset.mem_range.mpr hn))
  · exact le_max_of_le_right (hN0 n (by omega)).le

lemma exists_uniform_bound_lt_one_fin {t : ℕ} (f : Fin t → ℝ) (h : ∀ l, f l < 1) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ l, f l ≤ ε := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨0, le_rfl, one_pos, fun l => l.elim0⟩
  · obtain ⟨l0, -, hl0⟩ := (Finset.univ : Finset (Fin t)).exists_max_image f
      ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    exact ⟨max (f l0) 0, le_max_right _ _, max_lt (h l0) one_pos,
      fun l => le_max_of_le_left (hl0 l (Finset.mem_univ _))⟩

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  obtain ⟨A, -, hA⟩ := exists_pos_norm_le_of_tendsToZeroCofinite (t := fun I => coeff I f) hf
  exact ⟨A, hA⟩

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ E) := by
  intro δ hδ
  convert Set.finite_empty using 1
  ext I
  simp [hδ.not_ge]

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ E)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact isRestricted_add (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [CompleteSpace E] {q : σ → Polynomial E} (hq : ∀ ν, CoeffsNormLeOne (q ν))
include hq

lemma substPolynomialsCoeff_zero (m : ℕ) : substPolynomialsCoeff q (0 : MvPowerSeries σ E) m = 0 := by simp [substPolynomialsCoeff]

lemma substPolynomialsCoeff_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ E)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i)) (m : ℕ) :
    substPolynomialsCoeff q (∑ i ∈ s, F i) m = ∑ i ∈ s, substPolynomialsCoeff q (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using substPolynomialsCoeff_zero hq m
  | insert b s hb ih =>
    have hs := isRestricted_sum s F fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      substPolynomialsCoeff_add hq (h b (Finset.mem_insert_self _ _)) hs,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

end RestrictedSeriesUniformBound
