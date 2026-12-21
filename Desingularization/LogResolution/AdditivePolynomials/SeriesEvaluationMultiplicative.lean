module

public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeries

@[expose] public section

section SeriesSubstitution

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def substMonomial (q : σ → Polynomial P) (I : σ →₀ ℕ) : Polynomial P := I.prod fun ν e => q ν ^ e

lemma substMonomial_zero (q : σ → Polynomial P) : substMonomial q 0 = 1 := Finsupp.prod_zero_index

lemma substMonomial_add (q : σ → Polynomial P) (I J : σ →₀ ℕ) : substMonomial q (I + J) = substMonomial q I * substMonomial q J := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def CoeffsNormLeOne (p : Polynomial P) : Prop := ∀ n, ‖p.coeff n‖ ≤ 1

lemma coeffsNormLeOne_one : CoeffsNormLeOne (1 : Polynomial P) := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

lemma coeffsNormLeOne_mul {p p' : Polynomial P} (h : CoeffsNormLeOne p) (h' : CoeffsNormLeOne p') : CoeffsNormLeOne (p * p') := by
  intro n
  rw [Polynomial.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]
    exact mul_le_one₀ (h _) (norm_nonneg _) (h' _)

lemma coeffsNormLeOne_pow {p : Polynomial P} (h : CoeffsNormLeOne p) (e : ℕ) : CoeffsNormLeOne (p ^ e) := by
  induction e with
  | zero => simpa using coeffsNormLeOne_one
  | succ e ih =>
    rw [pow_succ]
    exact coeffsNormLeOne_mul ih h

lemma coeffsNormLeOne_substMonomial {q : σ → Polynomial P} (hq : ∀ ν, CoeffsNormLeOne (q ν)) (I : σ →₀ ℕ) : CoeffsNormLeOne (substMonomial q I) := by
  unfold substMonomial Finsupp.prod
  exact Finset.prod_induction _ CoeffsNormLeOne (fun _ _ => coeffsNormLeOne_mul) coeffsNormLeOne_one fun ν _ => coeffsNormLeOne_pow (hq ν) _

lemma coeff_zero_substMonomial (q : σ → Polynomial P) (I : σ →₀ ℕ) :
    (substMonomial q I).coeff 0 = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun ν => (q ν).coeff 0) I := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold substMonomial Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun ν _ => ?_
  simp only [Polynomial.eval_pow, Polynomial.coeff_zero_eq_eval_zero]

noncomputable def substPolynomialsCoeff (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) : P :=
  ∑' I, coeff I G * (substMonomial q I).coeff m

noncomputable def substPolynomials (q : σ → Polynomial P) (G : MvPowerSeries σ P) : PowerSeries P :=
  PowerSeries.mk (substPolynomialsCoeff q G)

lemma coeff_substPolynomials (q : σ → Polynomial P) (G : MvPowerSeries σ P) (m : ℕ) :
    PowerSeries.coeff m (substPolynomials q G) = substPolynomialsCoeff q G m := by
  simp [substPolynomials]

variable {q : σ → Polynomial P} (hq : ∀ ν, CoeffsNormLeOne (q ν))
include hq

lemma tendsToZeroCofinite_coeff_mul_coeff_substMonomial {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (m : ℕ) :
    TendsToZeroCofinite fun I => coeff I G * (substMonomial q I).coeff m :=
  tendsToZeroCofinite_mul_of_norm_le hG fun I => coeffsNormLeOne_substMonomial hq I m

variable [CompleteSpace P]

lemma summable_coeff_mul_coeff_substMonomial {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (m : ℕ) :
    Summable fun I => coeff I G * (substMonomial q I).coeff m :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_coeff_mul_coeff_substMonomial hq hG m)

lemma norm_substPolynomialsCoeff_le {G : MvPowerSeries σ P} {c : ℝ} (hc : 0 ≤ c) (h : ∀ I, ‖coeff I G‖ ≤ c)
    (m : ℕ) : ‖substPolynomialsCoeff q G m‖ ≤ c :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hc fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeffsNormLeOne_substMonomial hq I m)).trans (h I)

lemma substPolynomialsCoeff_add {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPolynomialsCoeff q (G + H) m = substPolynomialsCoeff q G m + substPolynomialsCoeff q H m := by
  unfold substPolynomialsCoeff
  simp only [map_add, add_mul]
  exact (summable_coeff_mul_coeff_substMonomial hq hG m).tsum_add (summable_coeff_mul_coeff_substMonomial hq hH m)

lemma substPolynomialsCoeff_sub {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPolynomialsCoeff q (G - H) m = substPolynomialsCoeff q G m - substPolynomialsCoeff q H m := by
  unfold substPolynomialsCoeff
  simp only [map_sub, sub_mul]
  exact (summable_coeff_mul_coeff_substMonomial hq hG m).tsum_sub (summable_coeff_mul_coeff_substMonomial hq hH m)

lemma substPolynomialsCoeff_smul (c : P) (G : MvPowerSeries σ P) (m : ℕ) :
    substPolynomialsCoeff q (c • G) m = c * substPolynomialsCoeff q G m := by
  unfold substPolynomialsCoeff
  simp only [coeff_smul, mul_assoc]
  exact tsum_mul_left

lemma substPolynomialsCoeff_C (c : P) (m : ℕ) : substPolynomialsCoeff q (C c) m = PowerSeries.coeff m (PowerSeries.C c) := by
  classical
  unfold substPolynomialsCoeff
  rw [tsum_eq_single 0]
  · rw [coeff_C, if_pos rfl, substMonomial_zero, Polynomial.coeff_one, PowerSeries.coeff_C]
    split_ifs <;> simp
  · intro I hI
    rw [coeff_C, if_neg hI, zero_mul]

lemma substPolynomialsCoeff_zero_eq_evalTsum (G : MvPowerSeries σ P) :
    substPolynomialsCoeff q G 0 = Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (q ν).coeff 0) G := by
  unfold substPolynomialsCoeff
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  simp only [coeff_zero_substMonomial]

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

end SeriesSubstitution

section SeriesEvaluationMultiplicative

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffsMem (N : Subfield P) (p : Polynomial P) : Prop := ∀ n, p.coeff n ∈ N

lemma coeffsMem_substMonomial {N : Subfield P} {q : σ → Polynomial P} (hq : ∀ ν, CoeffsMem N (q ν)) (I : σ →₀ ℕ) :
    CoeffsMem N (substMonomial q I) := by
  have h1 : CoeffsMem N 1 := fun n => by
    rw [Polynomial.coeff_one]; split_ifs
    · exact N.one_mem
    · exact N.zero_mem
  have hmul : ∀ p p', CoeffsMem N p → CoeffsMem N p' → CoeffsMem N (p * p') := fun p p' h h' n => by
    rw [Polynomial.coeff_mul]; exact N.sum_mem fun x _ => N.mul_mem (h _) (h' _)
  have hpow : ∀ p, CoeffsMem N p → ∀ e : ℕ, CoeffsMem N (p ^ e) := fun p h e => by
    induction e with
    | zero => simpa using h1
    | succ e ih => rw [pow_succ]; exact hmul _ _ ih h
  unfold substMonomial Finsupp.prod
  exact Finset.prod_induction _ (CoeffsMem N) hmul h1 fun ν _ => hpow _ (hq ν) _

lemma substPolynomialsCoeff_mem {N : Subfield P} (hN : IsClosed (N : Set P)) {q : σ → Polynomial P}
    (hq : ∀ ν, CoeffsMem N (q ν)) {G : MvPowerSeries σ P} (hG : ∀ I, coeff I G ∈ N) (m : ℕ) :
    substPolynomialsCoeff q G m ∈ N :=
  tsum_mem_subfield_of_isClosed hN fun I => N.mul_mem (hG I) (coeffsMem_substMonomial hq I m)

variable {q : σ → Polynomial P} (hq : ∀ ν, CoeffsNormLeOne (q ν))
include hq
variable [CompleteSpace P]

lemma substPolynomialsCoeff_mul {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) (m : ℕ) :
    substPolynomialsCoeff q (G * H) m = PowerSeries.coeff m (substPolynomials q G * substPolynomials q H) := by
  classical
  rw [PowerSeries.coeff_mul]
  simp only [coeff_substPolynomials]
  have e1 : ∀ x : ℕ × ℕ, substPolynomialsCoeff q G x.1 * substPolynomialsCoeff q H x.2 =
      ∑' K, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal K,
        (coeff y.1 G * (substMonomial q y.1).coeff x.1) * (coeff y.2 H * (substMonomial q y.2).coeff x.2) := fun x =>
    (summable_coeff_mul_coeff_substMonomial hq hG x.1).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_coeff_mul_coeff_substMonomial hq hH x.2)
      (summable_of_tendsToZeroCofinite (tendsToZeroCofinite_prod_mul (tendsToZeroCofinite_coeff_mul_coeff_substMonomial hq hG x.1) (tendsToZeroCofinite_coeff_mul_coeff_substMonomial hq hH x.2)))
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  rw [← Summable.tsum_finsetSum]
  · unfold substPolynomialsCoeff
    refine tsum_congr fun K => ?_
    rw [coeff_mul, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hK := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    rw [← hK, substMonomial_add, Polynomial.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · intro x _
    exact summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun I => coeff I G * (substMonomial q I).coeff x.1) (g := fun J => coeff J H * (substMonomial q J).coeff x.2)
      (summable_of_tendsToZeroCofinite (tendsToZeroCofinite_prod_mul (tendsToZeroCofinite_coeff_mul_coeff_substMonomial hq hG x.1) (tendsToZeroCofinite_coeff_mul_coeff_substMonomial hq hH x.2)))

lemma tendsto_norm_substPolynomialsCoeff {G : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) :
    Filter.Tendsto (fun m => ‖substPolynomialsCoeff q G m‖) Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set S := (hG (δ / 2) (half_pos hδ)).toFinset
  refine ⟨S.sup (fun I => (substMonomial q I).natDegree) + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (half_pos hδ).le fun I => ?_) (half_lt_self hδ)
  by_cases hI : I ∈ S
  · have h1 : (substMonomial q I).natDegree ≤ S.sup (fun I => (substMonomial q I).natDegree) :=
      Finset.le_sup (f := fun I => (substMonomial q I).natDegree) hI
    have : (substMonomial q I).natDegree < m := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt this, mul_zero, norm_zero]; positivity
  · have : ¬ (δ / 2 ≤ ‖coeff I G‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeffsNormLeOne_substMonomial hq I m)).trans (not_le.1 this).le

omit hq in
lemma coeffsNormLeOne_C {c : P} (hc : ‖c‖ ≤ 1) : CoeffsNormLeOne (Polynomial.C c) := by
  intro n; rw [Polynomial.coeff_C]; split_ifs
  · exact hc
  · simp

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
variable {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
include ha

lemma evalTsum_eq_substPolynomialsCoeff (G : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a G = substPolynomialsCoeff (fun ν => Polynomial.C (a ν)) G 0 := by
  rw [substPolynomialsCoeff_zero_eq_evalTsum (fun ν => coeffsNormLeOne_C (ha ν))]; simp

lemma evalTsum_mul {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (G * H) = Desingularization.NonarchimedeanAnalysis.evalTsum a G * Desingularization.NonarchimedeanAnalysis.evalTsum a H := by
  rw [evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha,
    substPolynomialsCoeff_mul (fun ν => coeffsNormLeOne_C (ha ν)) hG hH, PowerSeries.coeff_mul]
  simp [coeff_substPolynomials]

lemma evalTsum_add {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (G + H) = Desingularization.NonarchimedeanAnalysis.evalTsum a G + Desingularization.NonarchimedeanAnalysis.evalTsum a H := by
  rw [evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha,
    substPolynomialsCoeff_add (fun ν => coeffsNormLeOne_C (ha ν)) hG hH]

lemma evalTsum_sub {G H : MvPowerSeries σ P} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (G - H) = Desingularization.NonarchimedeanAnalysis.evalTsum a G - Desingularization.NonarchimedeanAnalysis.evalTsum a H := by
  rw [evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha,
    substPolynomialsCoeff_sub (fun ν => coeffsNormLeOne_C (ha ν)) hG hH]

lemma evalTsum_smul (c : P) (G : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum a (c • G) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a G := by
  rw [evalTsum_eq_substPolynomialsCoeff ha, evalTsum_eq_substPolynomialsCoeff ha, substPolynomialsCoeff_smul (fun ν => coeffsNormLeOne_C (ha ν))]

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

end SeriesEvaluationMultiplicative
