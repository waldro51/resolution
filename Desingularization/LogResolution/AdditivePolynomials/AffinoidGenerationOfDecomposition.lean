module

public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesApprox

@[expose] public section

section MonomialSpan

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralPolyOver (E : Subfield P) {σ : Type} (q : MvPolynomial σ P) : Prop :=
  ∀ α, q.coeff α ∈ E ∧ ‖q.coeff α‖ ≤ 1

section
variable (E : Subfield P) {σ : Type}

lemma isIntegralPolyOver_zero : IsIntegralPolyOver E (0 : MvPolynomial σ P) := fun α => by simp [E.zero_mem]

lemma isIntegralPolyOver_add {p q : MvPolynomial σ P} (hp : IsIntegralPolyOver E p) (hq : IsIntegralPolyOver E q) : IsIntegralPolyOver E (p + q) :=
  fun α => by
    rw [MvPolynomial.coeff_add]
    exact ⟨E.add_mem (hp α).1 (hq α).1,
      (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le (hp α).2 (hq α).2)⟩

lemma isIntegralPolyOver_C {c : P} (hc : c ∈ E) (hc1 : ‖c‖ ≤ 1) :
    IsIntegralPolyOver E (MvPolynomial.C c : MvPolynomial σ P) :=
  fun α => by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ⟨hc, hc1⟩
    · simp [E.zero_mem]

lemma isIntegralPolyOver_one : IsIntegralPolyOver E (1 : MvPolynomial σ P) := by
  simpa using isIntegralPolyOver_C E (σ := σ) E.one_mem (by simp)

lemma isIntegralPolyOver_X (ν : σ) : IsIntegralPolyOver E (MvPolynomial.X ν : MvPolynomial σ P) := fun α => by
  classical
  rw [MvPolynomial.coeff_X']
  split_ifs
  · exact ⟨E.one_mem, by simp⟩
  · simp [E.zero_mem]

lemma isIntegralPolyOver_mul {p q : MvPolynomial σ P} (hp : IsIntegralPolyOver E p) (hq : IsIntegralPolyOver E q) : IsIntegralPolyOver E (p * q) :=
  fun α => by
    classical
    rw [MvPolynomial.coeff_mul]
    refine ⟨E.sum_mem fun x _ => E.mul_mem (hp _).1 (hq _).1,
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_⟩
    rw [norm_mul]
    exact mul_le_one₀ (hp _).2 (norm_nonneg _) (hq _).2

end

section
variable (E : Subfield P) {M : ℕ} (D : ℕ) {r : ℕ} (x : Fin M → P) (a₀ : Fin r → P)

noncomputable def monomial (J : Fin M → Fin D) : P := ∏ b, x b ^ (J b : ℕ)

def IsMonomialSpan (y : P) : Prop := ∃ q : (Fin M → Fin D) → MvPolynomial (Fin r) P, (∀ J, IsIntegralPolyOver E (q J)) ∧
  y = ∑ J, MvPolynomial.eval a₀ (q J) * monomial D x J

variable {D x a₀ E}

lemma isMonomialSpan_zero : IsMonomialSpan E D x a₀ 0 := ⟨fun _ => 0, fun _ => isIntegralPolyOver_zero E, by simp⟩

lemma isMonomialSpan_add {y y' : P} (h : IsMonomialSpan E D x a₀ y) (h' : IsMonomialSpan E D x a₀ y') : IsMonomialSpan E D x a₀ (y + y') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  refine ⟨fun J => q J + q' J, fun J => isIntegralPolyOver_add E (hq J) (hq' J), ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]

lemma isMonomialSpan_sum {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, IsMonomialSpan E D x a₀ (f i)) :
    IsMonomialSpan E D x a₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomialSpan_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isMonomialSpan_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isMonomialSpan_eval_mul {R : MvPolynomial (Fin r) P} (hR : IsIntegralPolyOver E R) {y : P} (h : IsMonomialSpan E D x a₀ y) :
    IsMonomialSpan E D x a₀ (MvPolynomial.eval a₀ R * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨fun J => R * q J, fun J => isIntegralPolyOver_mul E hR (hq J), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul]; ring

lemma isMonomialSpan_monomial (J : Fin M → Fin D) : IsMonomialSpan E D x a₀ (monomial D x J) := by
  classical
  refine ⟨fun J' => if J' = J then 1 else 0, fun J' => ?_, ?_⟩
  · show IsIntegralPolyOver E (if J' = J then 1 else 0)
    split_ifs
    · exact isIntegralPolyOver_one E
    · exact isIntegralPolyOver_zero E
  · simp only [apply_ite (MvPolynomial.eval a₀), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma monomial_update (J : Fin M → Fin D) (a : Fin M) (v : Fin D) :
    monomial D x (Function.update J a v) = x a ^ (v : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [monomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma monomial_eq_mul_prod_erase (J : Fin M → Fin D) (a : Fin M) :
    monomial D x J = x a ^ (J a : ℕ) * ∏ b ∈ Finset.univ.erase a, x b ^ (J b : ℕ) := by
  classical
  rw [← monomial_update, Function.update_eq_self]

variable (idx : Fin M → Fin D → Fin r)
  (hx : ∀ a, x a ^ D = ∑ i, a₀ (idx a i) * x a ^ (i : ℕ))
include hx

lemma isMonomialSpan_coord_mul_monomial (a : Fin M) (J : Fin M → Fin D) : IsMonomialSpan E D x a₀ (x a * monomial D x J) := by
  classical
  by_cases h : (J a : ℕ) + 1 < D
  · have : x a * monomial D x J = monomial D x (Function.update J a ⟨J a + 1, h⟩) := by
      rw [monomial_update, monomial_eq_mul_prod_erase J a]; simp only; ring
    rw [this]; exact isMonomialSpan_monomial _
  · have hD : (J a : ℕ) + 1 = D := le_antisymm (J a).2 (not_lt.1 h)
    have : x a * monomial D x J = ∑ i : Fin D, MvPolynomial.eval a₀ (MvPolynomial.X (idx a i)) *
        monomial D x (Function.update J a i) := by
      simp only [monomial_update, MvPolynomial.eval_X]
      rw [monomial_eq_mul_prod_erase J a, ← mul_assoc, ← pow_succ', hD, hx a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact isMonomialSpan_sum _ _ fun i _ => isMonomialSpan_eval_mul (isIntegralPolyOver_X E _) (isMonomialSpan_monomial _)

lemma isMonomialSpan_coord_mul (a : Fin M) {y : P} (h : IsMonomialSpan E D x a₀ y) : IsMonomialSpan E D x a₀ (x a * y) := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [Finset.mul_sum]
  refine isMonomialSpan_sum _ _ fun J _ => ?_
  rw [show x a * (MvPolynomial.eval a₀ (q J) * monomial D x J) =
    MvPolynomial.eval a₀ (q J) * (x a * monomial D x J) by ring]
  exact isMonomialSpan_eval_mul (hq J) (isMonomialSpan_coord_mul_monomial idx hx a J)

lemma isMonomialSpan_monomialEval [NeZero D] (I : Fin M →₀ ℕ) : IsMonomialSpan E D x a₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x 0 = monomial D x 0 := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, monomial]
    rw [this]; exact isMonomialSpan_monomial _
  | single_add a b f _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    clear * - ih hx
    induction b with
    | zero => simpa using ih
    | succ n ihn => rw [pow_succ', mul_assoc]; exact isMonomialSpan_coord_mul idx hx a ihn

end

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end MonomialSpan

section MonomialBasisApproximation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eval_mem {σ : Type} (S : Subring P) (q : MvPolynomial σ P) (a : σ → P)
    (hq : ∀ α, q.coeff α ∈ S) (ha : ∀ ν, a ν ∈ S) : MvPolynomial.eval a q ∈ S := by
  classical
  rw [MvPolynomial.eval_eq]
  exact S.sum_mem fun α _ => S.mul_mem (hq α) (S.prod_mem fun ν _ => S.pow_mem (ha ν) _)

lemma monomial_mem {M D : ℕ} (S : Subring P) (x : Fin M → P) (hx : ∀ a, x a ∈ S) (J : Fin M → Fin D) :
    monomial D x J ∈ S := S.prod_mem fun b _ => S.pow_mem (hx b) _

lemma norm_monomial_le_one {M D : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (J : Fin M → Fin D) :
    ‖monomial D x J‖ ≤ 1 := by
  rw [monomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx b)

noncomputable def monomialBasis {M : ℕ} (D : ℕ) (x : Fin M → P) (j : Fin (D ^ M)) : P :=
  monomial D x (finFunctionFinEquiv.symm j)

section
variable [CompleteSpace P] {K' : Subfield P} {AA : Subring P} {M : ℕ} {x : Fin M → P}
  (haff : IsAffinoidGenerated K' AA x) (E : Subfield P) (hELeAA : ∀ e ∈ E, e ∈ AA)
  (ι : K' →+* P) (hιE : ∀ g, ι g ∈ E) {cι : ℝ} (hcι : cι < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ cι * ‖g‖)
  {D r : ℕ} [NeZero D] (a₀ : Fin r → P) (ha₀A : ∀ ν, a₀ ν ∈ AA)
  (idx : Fin M → Fin D → Fin r) (hx : ∀ a, x a ^ D = ∑ i, a₀ (idx a i) * x a ^ (i : ℕ))
include haff hELeAA hιE hcι hι ha₀A hx

theorem exists_norm_sub_sum_eval_monomialBasis_le (y : P) (hy : y ∈ AA) :
    ∃ z : Fin (D ^ M) → MvPolynomial (Fin r) P,
      (∀ J α, (z J).coeff α ∈ E ∧ ‖(z J).coeff α‖ ≤ ‖y‖) ∧
      y - ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J ∈ AA ∧
      ‖y - ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J‖ ≤ max (1 / 2) cι * ‖y‖ := by
  classical
  set θ := max (1 / 2 : ℝ) cι
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) (le_max_left _ _)
  have hmemΦ : ∀ z : Fin (D ^ M) → MvPolynomial (Fin r) P, (∀ J α, (z J).coeff α ∈ E) →
      y - ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J ∈ AA := fun z hz =>
    AA.sub_mem hy (AA.sum_mem fun J _ => AA.mul_mem
      (eval_mem AA _ _ (fun α => hELeAA _ (hz J α)) ha₀A)
      (monomial_mem AA x (fun a => (haff.1 a).1) _))
  by_cases hy0 : y = 0
  · refine ⟨fun _ => 0, fun J α => by simp [E.zero_mem], hmemΦ _ (fun J α => by simp [E.zero_mem]), ?_⟩
    simp [hy0]
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨F, c, hc, hap⟩ := Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.exists_norm_sub_sum_monomialEval_le K' AA x haff y hy (‖y‖ / 2) (by positivity)
  have hsp : ∀ K : Fin M →₀ ℕ, IsMonomialSpan E D x a₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K) := fun K => isMonomialSpan_monomialEval idx hx K
  choose q hq hqe using hsp
  let cK : (Fin M →₀ ℕ) → K' := fun K => ⟨c K, (hc K).1⟩
  let z : Fin (D ^ M) → MvPolynomial (Fin r) P := fun j =>
    ∑ K ∈ F, MvPolynomial.C (ι (cK K)) * q K (finFunctionFinEquiv.symm j)
  have hnι : ∀ K, ‖ι (cK K)‖ ≤ ‖y‖ := fun K => by
    rw [norm_embedding_apply ι hcι hι]; exact (hc K).2
  refine ⟨z, fun J α => ?_, hmemΦ z fun J α => ?_, ?_⟩
  · simp only [z, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine ⟨E.sum_mem fun K _ => E.mul_mem (hιE _) (hq K _ α).1,
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hyp.le fun K _ => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq K _ α).2).trans (hnι K)
  · simp only [z, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    exact E.sum_mem fun K _ => E.mul_mem (hιE _) (hq K _ α).1
  · have hΦ : ∑ J, MvPolynomial.eval a₀ (z J) * monomialBasis D x J = ∑ K ∈ F, ι (cK K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
      simp only [z, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_mul, monomialBasis]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [hqe K, Finset.mul_sum,
        ← (finFunctionFinEquiv (m := D) (n := M)).symm.sum_comp (fun J => ι (cK K) *
          (MvPolynomial.eval a₀ (q K J) * monomial D x J))]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hΦ]
    have hsplit : y - ∑ K ∈ F, ι (cK K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K =
        (y - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K) + ∑ K ∈ F, (c K - ι (cK K)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    refine (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hap.trans (by
        have : ‖y‖ / 2 = (1 / 2) * ‖y‖ := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hyp.le)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
      rw [norm_mul]
      have hm : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K‖ ≤ 1 := by
        have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one (fun a => (haff.1 a).2) K
        rwa [one_pow] at this
      have h1 : ‖c K - ι (cK K)‖ ≤ cι * ‖c K‖ := by
        rw [norm_sub_rev]; exact hι (cK K)
      calc ‖c K - ι (cK K)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K‖ ≤ ‖c K - ι (cK K)‖ := mul_le_of_le_one_right (norm_nonneg _) hm
        _ ≤ cι * ‖c K‖ := h1
        _ ≤ θ * ‖c K‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ ≤ θ * ‖y‖ := mul_le_mul_of_nonneg_left (hc K).2 hθ0

theorem exists_isRestricted_sum_evalTsum_monomialBasis (hE : IsClosed (E : Set P)) (ha₀ : ∀ ν, ‖a₀ ν‖ ≤ 1) :
    ∀ y ∈ AA, ∃ Z : Fin (D ^ M) → MvPowerSeries (Fin r) P, (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧
      (∀ J I, coeff I (Z J) ∈ E ∧ ‖coeff I (Z J)‖ ≤ ‖y‖) ∧
      y = ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (Z J) * monomialBasis D x J :=
  exists_isRestricted_sum_evalTsum_of_approx E hE a₀ ha₀ (monomialBasis D x) (fun j => norm_monomial_le_one x (fun a => (haff.1 a).2) _) (AA : Set P)
    (le_trans (by norm_num) (le_max_left (1 / 2 : ℝ) cι)) (max_lt (by norm_num) hcι)
    (fun y hy => exists_norm_sub_sum_eval_monomialBasis_le haff E hELeAA ι hιE hcι hι a₀ ha₀A idx hx y hy)

end

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end MonomialBasisApproximation

section MonomialSeriesEvaluation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialEval_mem {σ : Type} (S : Subring P) (a : σ → P) (ha : ∀ ν, a ν ∈ S) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I ∈ S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact S.prod_mem fun ν _ => S.pow_mem (ha ν) _

lemma norm_monomialEval_le_one {σ : Type} (a : σ → P) (ha : ∀ ν, ‖a ν‖ ≤ 1) (I : σ →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ 1 := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I
  rwa [one_pow] at h

lemma summable_coeff_mul_monomialEval {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Summable fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_norm_le hf (norm_monomialEval_le_one a ha))

lemma evalTsum_mem {σ : Type} (S : Subring P) (hS : IsClosed (S : Set P)) (a : σ → P)
    (ha : ∀ ν, a ν ∈ S) (f : MvPowerSeries σ P) (hf : ∀ I, coeff I f ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum a f ∈ S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  exact tsum_mem_subring_of_isClosed hS fun I => S.mul_mem (hf I) (monomialEval_mem S a ha I)

lemma evalTsum_sum {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries σ P) (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, F i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add ha (hF i) (isRestricted_sum s F fun j _ => hF j), ih]

lemma norm_evalTsum_sub_finset_sum_le {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {δ : ℝ} (hδ : 0 < δ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - ∑ I ∈ (hf δ hδ).toFinset, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ δ := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine norm_tsum_sub_sum_le (summable_coeff_mul_monomialEval ha hf) _ hδ.le fun I hI => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one a ha I)).trans hI.le

lemma monomialEval_append {r t : ℕ} (a₀ : Fin r → P) (v : Fin t → P) (I : Fin r →₀ ℕ) (l : Fin t) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (Fin.append a₀ v) (I.mapDomain (Fin.castAdd t) + Finsupp.single (Fin.natAdd r l) 1) =
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I * v l := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, pow_one, Fin.append_right, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Fin.append_left]

lemma coeff_sum_monomial_mem_and_norm_le {σ ι : Type*} (s : Finset ι) (β : ι → σ →₀ ℕ) (c : ι → P) (E : Subfield P)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i ∈ s, c i ∈ E ∧ ‖c i‖ ≤ B) (α : σ →₀ ℕ) :
    (∑ i ∈ s, MvPolynomial.monomial (β i) (c i)).coeff α ∈ E ∧
      ‖(∑ i ∈ s, MvPolynomial.monomial (β i) (c i)).coeff α‖ ≤ B := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  refine ⟨E.sum_mem fun i hi => ?_,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i hi => ?_⟩
  · split_ifs
    · exact (hc i hi).1
    · exact E.zero_mem
  · split_ifs
    · exact (hc i hi).2
    · simpa using hB

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end MonomialSeriesEvaluation

section AffinoidGenerationOfDecomposition

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_isAffinoidGenerated_of_restricted_decomposition [CompleteSpace P] (hT : TateSubmoduleNormedGenerators.{u}) {r s : ℕ} (CC : Subring P)
    (hCC : IsClosed (CC : Set P)) (E : Subfield P) (hE : IsClosed (E : Set P))
    (hEC : E.toSubring ≤ CC) (hval : ∀ ρ : ℝ, 0 ≤ ρ → ∃ l ∈ E, ‖l‖ = ρ)
    (a₀ : Fin r → P) (ha₀ : ∀ ν, a₀ ν ∈ CC ∧ ‖a₀ ν‖ ≤ 1) (w : Fin s → P) (hw : ∀ J, ‖w J‖ ≤ 1)
    (hdec : ∀ y ∈ CC, ∃ Z : Fin s → MvPowerSeries (Fin r) P, (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧
      (∀ J I, coeff I (Z J) ∈ E ∧ ‖coeff I (Z J)‖ ≤ ‖y‖) ∧ y = ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (Z J) * w J) :
    ∃ (t : ℕ) (a : Fin (r + t) → P), IsAffinoidGenerated E CC a := by
  classical
  have : CompleteSpace E := hE.completeSpace_coe
  have ha1 : ∀ ν, ‖a₀ ν‖ ≤ 1 := fun ν => (ha₀ ν).2
  have hEC' : ∀ e ∈ E, e ∈ CC := fun e he => hEC he
  let lift : MvPowerSeries (Fin r) E →+* MvPowerSeries (Fin r) P := MvPowerSeries.map E.subtype
  have hcl : ∀ c I, coeff I (lift c) = ((coeff I c : E) : P) := fun c I => rfl
  have hrl : ∀ c, Desingularization.NonarchimedeanAnalysis.IsRestricted c → Desingularization.NonarchimedeanAnalysis.IsRestricted (lift c) := fun c hc δ hδ => hc δ hδ
  let Φ : (Fin s → MvPowerSeries (Fin r) E) → P := fun Z => ∑ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (Z J)) * w J
  have hliftmem : ∀ c, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift c) ∈ CC := fun c =>
    evalTsum_mem CC hCC a₀ (fun ν => (ha₀ ν).1) _ (fun I => by rw [hcl]; exact hEC' _ (coeff I c).2)
  let M : Set (Fin s → MvPowerSeries (Fin r) E) := {Z | (∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted (Z J)) ∧ Φ Z ∈ CC}
  have h0 : (0 : Fin s → MvPowerSeries (Fin r) E) ∈ M :=
    ⟨fun J => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, by simp [Φ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]⟩
  have hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M := fun x hx y hy => by
    refine ⟨fun J => by simpa using isRestricted_add (hx.1 J) (hy.1 J), ?_⟩
    have : Φ (x + y) = Φ x + Φ y := by
      simp only [Φ, Pi.add_apply, map_add, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add ha1 (hrl _ (hx.1 _)) (hrl _ (hy.1 _)),
        add_mul, Finset.sum_add_distrib]
    rw [this]; exact CC.add_mem hx.2 hy.2
  have hsmul : ∀ c : MvPowerSeries (Fin r) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c → ∀ x ∈ M, c • x ∈ M := fun c hc x hx => by
    refine ⟨fun J => by simpa using isRestricted_mul hc (hx.1 J), ?_⟩
    have : Φ (c • x) = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift c) * Φ x := by
      simp only [Φ, Pi.smul_apply, smul_eq_mul, map_mul,
        Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul ha1 (hrl _ hc) (hrl _ (hx.1 _)), Finset.mul_sum, mul_assoc]
    rw [this]; exact CC.mul_mem (hliftmem c) hx.2
  obtain ⟨t, g, hgM, hdecT⟩ := hT E r s M (fun x hx => hx.1) h0 hadd hsmul
  let n : Fin t → ℝ := fun l => ⨆ J, Desingularization.NonarchimedeanAnalysis.supNorm (g l J)
  have hn0 : ∀ l, 0 ≤ n l := fun l => Real.iSup_nonneg fun J => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hsn : ∀ l J, Desingularization.NonarchimedeanAnalysis.supNorm (g l J) ≤ n l := fun l J =>
    le_ciSup (f := fun J => Desingularization.NonarchimedeanAnalysis.supNorm (g l J)) (Set.finite_range _).bddAbove J
  have hΦg : ∀ l, ‖Φ (g l)‖ ≤ n l := fun l =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hn0 l) fun J _ => by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hw J)).trans ?_
      refine (norm_evalTsum_le ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_).trans (hsn l J)
      rw [hcl]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted ((hgM l).1 J)) I
  choose lam hlamE hlamn using fun l => hval (n l) (hn0 l)
  let v : Fin t → P := fun l => Φ (g l) * (lam l)⁻¹
  have hΦv : ∀ l, Φ (g l) = lam l * v l := fun l => by
    by_cases hl : lam l = 0
    · have : ‖Φ (g l)‖ ≤ 0 := by
        have h := hΦg l; rw [← hlamn l, hl, norm_zero] at h; exact h
      simp [v, hl, norm_le_zero_iff.1 this]
    · simp only [v]; field_simp
  have hv1 : ∀ l, ‖v l‖ ≤ 1 := fun l => by
    simp only [v, norm_mul, norm_inv]
    by_cases hl : lam l = 0
    · simp [hl]
    · have hp : 0 < ‖lam l‖ := norm_pos_iff.2 hl
      rw [mul_inv_le_iff₀ hp, one_mul, hlamn l]; exact hΦg l
  have hvC : ∀ l, v l ∈ CC := fun l => CC.mul_mem (hgM l).2 (hEC' _ (E.inv_mem (hlamE l)))
  let a : Fin (r + t) → P := Fin.append a₀ v
  have ha : ∀ ν, a ν ∈ CC ∧ ‖a ν‖ ≤ 1 := by
    intro ν
    refine Fin.addCases (fun i => ?_) (fun l => ?_) ν
    · simp only [a, Fin.append_left]; exact ha₀ i
    · simp only [a, Fin.append_right]; exact ⟨hvC l, hv1 l⟩
  have hstep : ∀ y ∈ (CC : Set P), ∃ z : Fin 1 → MvPolynomial (Fin (r + t)) P,
      (∀ J α, (z J).coeff α ∈ E ∧ ‖(z J).coeff α‖ ≤ ‖y‖) ∧
      y - ∑ J, MvPolynomial.eval a (z J) * (fun _ => (1 : P)) J ∈ (CC : Set P) ∧
      ‖y - ∑ J, MvPolynomial.eval a (z J) * (fun _ => (1 : P)) J‖ ≤ 1 / 2 * ‖y‖ := by
    intro y hy
    by_cases hy0 : y = 0
    · refine ⟨fun _ => 0, fun J α => by simp [E.zero_mem], by simp [hy0, CC.zero_mem], by simp [hy0]⟩
    have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨Z, hZr, hZc, hZe⟩ := hdec y hy
    let Z' : Fin s → MvPowerSeries (Fin r) E := fun J I => ⟨coeff I (Z J), (hZc J I).1⟩
    have hlZ : ∀ J, lift (Z' J) = Z J := fun J => by ext I; rw [hcl]; rfl
    have hΦZ : Φ Z' = y := by simp only [Φ, hlZ]; exact hZe.symm
    have hZ'M : Z' ∈ M := ⟨fun J δ hδ => hZr J δ hδ, by rw [hΦZ]; exact hy⟩
    obtain ⟨c, hcr, hZ'eq, hcn⟩ := hdecT Z' hZ'M
    have hsupZ : ⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (Z' i') ≤ ‖y‖ :=
      Real.iSup_le (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => (hZc i I).2) (norm_nonneg _)
    have hcn' : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (c l) * n l ≤ ‖y‖ := by
      intro l
      rcases isEmpty_or_nonempty (Fin s) with hs | hs
      · have : n l = 0 := Real.iSup_of_isEmpty _
        rw [this, mul_zero]; exact hyp.le
      · obtain ⟨J, hJ⟩ := exists_eq_ciSup_of_finite (f := fun J => Desingularization.NonarchimedeanAnalysis.supNorm (g l J))
        show Desingularization.NonarchimedeanAnalysis.supNorm (c l) * (⨆ J, Desingularization.NonarchimedeanAnalysis.supNorm (g l J)) ≤ ‖y‖
        rw [← hJ]; exact (hcn l J).trans hsupZ
    have hyeq : y = ∑ l, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) * (lam l * v l) := by
      rw [← hΦZ, hZ'eq]
      simp only [← hΦv]
      have hJ : ∀ J, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (∑ l, c l * g l J)) =
          ∑ l, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (g l J)) := fun J => by
        rw [map_sum, evalTsum_sum ha1 _ _ (fun l => by
          rw [map_mul]; exact isRestricted_mul (hrl _ (hcr l)) (hrl _ ((hgM l).1 J)))]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_mul, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul ha1 (hrl _ (hcr l)) (hrl _ ((hgM l).1 J))]
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hJ, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    let δ : Fin t → ℝ := fun l => ‖y‖ / (2 * max (n l) 1)
    have hδ : ∀ l, 0 < δ l := fun l =>
      div_pos hyp (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right _ _)))
    have hnδ : ∀ l, n l * δ l ≤ 1 / 2 * ‖y‖ := fun l => by
      have hm : 0 < max (n l) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      simp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [le_max_left (n l) 1, hn0 l, hyp.le]
    let S : Fin t → Finset (Fin r →₀ ℕ) := fun l => ((hrl _ (hcr l)) (δ l) (hδ l)).toFinset
    let β : (Σ _ : Fin t, Fin r →₀ ℕ) → Fin (r + t) →₀ ℕ := fun x =>
      x.2.mapDomain (Fin.castAdd t) + Finsupp.single (Fin.natAdd r x.1) 1
    let cf : (Σ _ : Fin t, Fin r →₀ ℕ) → P := fun x => lam x.1 * coeff x.2 (lift (c x.1))
    let T : Finset (Σ _ : Fin t, Fin r →₀ ℕ) := Finset.univ.sigma S
    let q : MvPolynomial (Fin (r + t)) P := ∑ x ∈ T, MvPolynomial.monomial (β x) (cf x)
    have hcf : ∀ x ∈ T, cf x ∈ E ∧ ‖cf x‖ ≤ ‖y‖ := fun x _ => by
      refine ⟨E.mul_mem (hlamE _) (by rw [hcl]; exact (coeff x.2 (c x.1)).2), ?_⟩
      simp only [cf]
      rw [norm_mul, hlamn]
      have h1 : ‖coeff x.2 (lift (c x.1))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c x.1) := by
        rw [hcl]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hcr _)) _
      calc n x.1 * ‖coeff x.2 (lift (c x.1))‖ ≤ n x.1 * Desingularization.NonarchimedeanAnalysis.supNorm (c x.1) :=
            mul_le_mul_of_nonneg_left h1 (hn0 _)
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (c x.1) * n x.1 := mul_comm _ _
        _ ≤ ‖y‖ := hcn' _
    have hqc : ∀ α, q.coeff α ∈ E ∧ ‖q.coeff α‖ ≤ ‖y‖ := fun α =>
      coeff_sum_monomial_mem_and_norm_le T β cf E hyp.le hcf α
    have heval : MvPolynomial.eval a q =
        ∑ l, lam l * (∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I) * v l := by
      simp only [q, map_sum, MvPolynomial.eval_monomial]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      have := monomialEval_append a₀ v I l
      simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval] at this
      simp only [β, cf, a]; rw [this]; simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; ring
    refine ⟨fun _ => q, fun _ α => hqc α, ?_, ?_⟩
    · rw [Fin.sum_univ_one, mul_one]
      exact CC.sub_mem hy (eval_mem CC q a (fun α => hEC' _ (hqc α).1) (fun ν => (ha ν).1))
    · have hdiff : y - ∑ J : Fin 1, MvPolynomial.eval a ((fun _ => q) J) * (fun _ => (1 : P)) J =
          ∑ l, lam l * (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) - ∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I) * v l := by
        rw [Fin.sum_univ_one, mul_one, heval]
        rw [congrArg (fun z => z - ∑ l, lam l * (∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I) * v l) hyeq]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hdiff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
      rw [norm_mul, norm_mul, hlamn]
      have h1 := norm_evalTsum_sub_finset_sum_le ha1 (hrl _ (hcr l)) (hδ l)
      calc n l * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (lift (c l)) - ∑ I ∈ S l, coeff I (lift (c l)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I‖ * ‖v l‖
          ≤ n l * δ l * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (hn0 l)) (hv1 l) (norm_nonneg _)
              (mul_nonneg (hn0 l) (hδ l).le)
        _ ≤ 1 / 2 * ‖y‖ := by rw [mul_one]; exact hnδ l
  obtain hit := exists_isRestricted_sum_evalTsum_of_approx E hE a (fun ν => (ha ν).2) (fun _ => (1 : P)) (fun _ => by simp) (CC : Set P)
    (by norm_num) (by norm_num) hstep
  refine ⟨t, a, ha, hCC, hEC, fun y hy => ?_⟩
  obtain ⟨Z, hZr, hZc, hZe⟩ := hit y hy
  refine ⟨Z 0, hZr 0, hZc 0, ?_⟩
  rw [hZe]; simp

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end AffinoidGenerationOfDecomposition
