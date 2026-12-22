module

public import Desingularization.LogResolution.AdditivePolynomials.ValuedFieldEmbedding
public import Desingularization.CompleteValuedFields.EvalTsum
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section ClosureLocalization

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_add_le_max (x y : P) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact norm_add_le_max x (-y)

lemma norm_sum_lt_of_forall_lt {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → P) {c : ℝ} (h : ∀ i, ‖t i‖ < c) :
    ‖∑ i, t i‖ < c := by
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.univ : Finset ι) t
  exact hi.trans_lt (h i)

lemma norm_evalMonomial_le_one {s N : ℕ} (z : Fin s → P) (hz : ∀ i, ‖z i‖ ≤ 1) (I : Fin s → Fin N) :
    ‖evalMonomial z I‖ ≤ 1 := by
  rw [evalMonomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz i))

def localizationSubring (C : Subring P) (f : C) (hf : (f : P) ≠ 0) : Subring P where
  carrier := {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e}
  mul_mem' := by
    rintro _ _ ⟨x, e, rfl⟩ ⟨x', e', rfl⟩
    refine ⟨x * x', e + e', ?_⟩
    push_cast; rw [pow_add]; field_simp
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, e, rfl⟩ ⟨x', e', rfl⟩
    refine ⟨x * f ^ e' + x' * f ^ e, e + e', ?_⟩
    push_cast; rw [pow_add]; field_simp; try ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, e, rfl⟩
    exact ⟨-x, e, by push_cast; ring⟩

def closureLocalization (C : Subring P) (f : C) (hf : (f : P) ≠ 0) : Subring P := (localizationSubring C f hf).topologicalClosure

lemma coe_closureLocalization (C : Subring P) (f : C) (hf : (f : P) ≠ 0) :
    (closureLocalization C f hf : Set P) = closure {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e} := rfl

lemma mem_closureLocalization_of_mem (C : Subring P) (f : C) (hf : (f : P) ≠ 0) {x : P} (hx : x ∈ C) : x ∈ closureLocalization C f hf :=
  subset_closure ⟨⟨x, hx⟩, 0, by simp⟩

lemma inv_pow_mem_closureLocalization (C : Subring P) (f : C) (hf : (f : P) ≠ 0) (e : ℕ) :
    ((f : P) ^ e)⁻¹ ∈ closureLocalization C f hf :=
  subset_closure ⟨1, e, by simp⟩

lemma isClosed_closureLocalization (C : Subring P) (f : C) (hf : (f : P) ≠ 0) : IsClosed (closureLocalization C f hf : Set P) :=
  isClosed_closure
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma one_le_norm_sum_evalMonomial_mul_pow (C : Subring P) (f : C) (hf1 : ‖(f : P)‖ = 1) {s : ℕ} (z : Fin s → P)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (hInd : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) →
      ‖∑ I, evalMonomial z I * c I ^ p‖ < 1 → ∀ I, ‖c I‖ < 1)
    (hf : (f : P) ≠ 0) (c : (Fin s → Fin p) → P) (hc : ∀ I, c I ∈ closureLocalization C f hf)
    (hc1 : ∀ I, ‖c I‖ ≤ 1) (I0 : Fin s → Fin p) (hI0 : ‖c I0‖ = 1) :
    1 ≤ ‖∑ I, evalMonomial z I * c I ^ p‖ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  have hcl : ∀ I, ∃ (x : C) (e : ℕ), ‖c I - x / (f : P) ^ e‖ < 1 := by
    intro I
    have h := hc I
    rw [← SetLike.mem_coe, coe_closureLocalization, Metric.mem_closure_iff] at h
    obtain ⟨b, ⟨x, e, rfl⟩, hb⟩ := h 1 one_pos
    exact ⟨x, e, by rwa [dist_eq_norm] at hb⟩
  choose x e hxe using hcl
  set E := ∑ I, e I with hE
  have heE : ∀ I, e I ≤ E := fun I =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)
  set w : (Fin s → Fin p) → P := fun I => (x I : P) / (f : P) ^ e I with hw
  set x' : (Fin s → Fin p) → P := fun I => (x I : P) * (f : P) ^ (E - e I) with hx'
  have hwx : ∀ I, w I = x' I / (f : P) ^ E := by
    intro I
    simp only [hw, hx']
    rw [← Nat.add_sub_cancel' (heE I), pow_add, Nat.add_sub_cancel_left]
    field_simp
  have hw1 : ∀ I, ‖w I‖ ≤ 1 := by
    intro I
    have : w I = c I - (c I - w I) := by ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le (hc1 I) (hxe I).le)
  have hfE : ∀ n : ℕ, ‖(f : P) ^ n‖ = 1 := fun n => by rw [norm_pow, hf1, one_pow]
  have hx'n : ∀ I, ‖x' I‖ = ‖w I‖ := by
    intro I
    rw [hwx I, norm_div, hfE, div_one]
  have hw0 : ¬ ‖w I0‖ < 1 := by
    intro h
    have h2 := norm_add_le_max (w I0) (c I0 - w I0)
    rw [add_sub_cancel] at h2
    have := lt_of_le_of_lt h2 (max_lt h (hxe I0))
    rw [hI0] at this
    exact lt_irrefl _ this
  have hS : 1 ≤ ‖∑ I, evalMonomial z I * x' I ^ p‖ := by
    by_contra h
    have := hInd x' (fun I => ⟨C.mul_mem (x I).2 (C.pow_mem f.2 _), (hx'n I).le.trans (hw1 I)⟩)
      (lt_of_not_ge h) I0
    rw [hx'n] at this
    exact hw0 this
  have hSw : ∑ I, evalMonomial z I * w I ^ p = (∑ I, evalMonomial z I * x' I ^ p) / ((f : P) ^ E) ^ p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hwx I, div_pow, mul_div_assoc]
  have hSw1 : 1 ≤ ‖∑ I, evalMonomial z I * w I ^ p‖ := by
    rw [hSw, norm_div, norm_pow, hfE, one_pow, div_one]
    exact hS
  by_contra hlt
  push Not at hlt
  have hd : ∑ I, evalMonomial z I * w I ^ p =
      ∑ I, evalMonomial z I * c I ^ p - ∑ I, evalMonomial z I * (c I - w I) ^ p := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sub_pow_char]
    ring
  have hsmall : ‖∑ I, evalMonomial z I * (c I - w I) ^ p‖ < 1 := by
    apply norm_sum_lt_of_forall_lt
    intro I
    rw [norm_mul, norm_pow]
    calc ‖evalMonomial z I‖ * ‖c I - w I‖ ^ p ≤ 1 * ‖c I - w I‖ ^ p :=
          mul_le_mul_of_nonneg_right (norm_evalMonomial_le_one z hz I) (by positivity)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) (hxe I) hp.ne'
  have := (norm_sub_le_max _ _).trans_lt (max_lt hlt hsmall)
  rw [← hd] at this
  exact absurd hSw1 (not_le.mpr this)

lemma norm_pow_le_norm_sum_evalMonomial_mul_pow (C : Subring P) (f : C) (hf1 : ‖(f : P)‖ = 1) {s : ℕ} (z : Fin s → P)
    (hz : ∀ i, ‖z i‖ ≤ 1)
    (hInd : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ C ∧ ‖c I‖ ≤ 1) →
      ‖∑ I, evalMonomial z I * c I ^ p‖ < 1 → ∀ I, ‖c I‖ < 1)
    (hf : (f : P) ≠ 0) (hsc : ∀ r : ℝ, 0 < r → ∃ l ∈ C, ‖l‖ = r)
    (c : (Fin s → Fin p) → P) (hc : ∀ I, c I ∈ closureLocalization C f hf) (J : Fin s → Fin p) :
    ‖c J‖ ^ p ≤ ‖∑ I, evalMonomial z I * c I ^ p‖ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  obtain ⟨I0, hI0⟩ := Finite.exists_max (fun I => ‖c I‖)
  set M := ‖c I0‖ with hMdef
  rcases (norm_nonneg (c I0)).eq_or_lt with h0 | hM
  · have : ‖c J‖ = 0 := le_antisymm (h0 ▸ hI0 J) (norm_nonneg _)
    rw [this, zero_pow hp.ne']
    exact norm_nonneg _
  obtain ⟨l, hlC, hl⟩ := hsc M⁻¹ (inv_pos.mpr hM)
  have hlA := mem_closureLocalization_of_mem C f hf hlC
  have key := one_le_norm_sum_evalMonomial_mul_pow C f hf1 z hz hInd hf (fun I => l * c I)
    (fun I => (closureLocalization C f hf).mul_mem hlA (hc I))
    (fun I => by
      rw [norm_mul, hl]
      calc M⁻¹ * ‖c I‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hI0 I) (inv_nonneg.mpr hM.le)
        _ = 1 := inv_mul_cancel₀ hM.ne') I0
    (by rw [norm_mul, hl]; exact inv_mul_cancel₀ hM.ne')
  have heq : ∑ I, evalMonomial z I * (l * c I) ^ p = l ^ p * ∑ I, evalMonomial z I * c I ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [heq, norm_mul, norm_pow, hl, inv_pow] at key
  have hMp : 0 < M ^ p := pow_pos hM p
  calc ‖c J‖ ^ p ≤ M ^ p := pow_le_pow_left₀ (norm_nonneg _) (hI0 J) p
    _ = M ^ p * 1 := (mul_one _).symm
    _ ≤ M ^ p * ((M ^ p)⁻¹ * ‖∑ I, evalMonomial z I * c I ^ p‖) := mul_le_mul_of_nonneg_left key hMp.le
    _ = ‖∑ I, evalMonomial z I * c I ^ p‖ := mul_inv_cancel_left₀ hMp.ne' _
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end ClosureLocalization

section MonomialPowerExpansion

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Filter Topology

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [Fact p.Prime] [CharP P p]

lemma exists_eq_sum_evalMonomial_mul_pow_of_norm_le_one (A : Subring P) (hA : IsClosed (A : Set P)) {s : ℕ} (z : Fin s → P)
    (hzA : ∀ i, z i ∈ A) (μ : P) (hμ0 : μ ≠ 0) (hμA : μ ∈ A) (hμi : μ⁻¹ ∈ A) (hμ1 : ‖μ‖ < 1)
    (step : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧
      ‖y - ∑ I, evalMonomial z I * d I ^ p‖ ≤ ‖μ‖ ^ p)
    (y : P) (hy : y ∈ A) (hy1 : ‖y‖ ≤ 1) :
    ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, evalMonomial z I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose d hd hr using step
  have hμp : 0 < ‖μ‖ ^ p := pow_pos (norm_pos_iff.mpr hμ0) p
  have hmonA : ∀ I : Fin s → Fin p, evalMonomial z I ∈ A := fun I =>
    A.prod_mem fun i _ => A.pow_mem (hzA i) _
  let Q := {x : P // x ∈ A ∧ ‖x‖ ≤ 1}
  let nx : Q → Q := fun q => ⟨(q.1 - ∑ I, evalMonomial z I * d q.1 q.2.1 q.2.2 I ^ p) * (μ⁻¹) ^ p, by
    refine ⟨A.mul_mem (A.sub_mem q.2.1 (A.sum_mem fun I _ =>
      A.mul_mem (hmonA I) (A.pow_mem (hd _ _ _ I).1 _))) (A.pow_mem hμi _), ?_⟩
    rw [norm_mul, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_one hμp]
    exact hr _ _ _⟩
  let q : ℕ → Q := fun n => nx^[n] ⟨y, hy, hy1⟩
  have hq : ∀ n, q (n + 1) = nx (q n) := fun n => Function.iterate_succ_apply' nx n _
  have hq0 : (q 0).1 = y := rfl
  let dd : ℕ → (Fin s → Fin p) → P := fun n => d (q n).1 (q n).2.1 (q n).2.2
  have hdd : ∀ n I, dd n I ∈ A ∧ ‖dd n I‖ ≤ 1 := fun n I => hd _ _ _ I
  have hrec : ∀ n, (q n).1 = ∑ I, evalMonomial z I * dd n I ^ p + μ ^ p * (q (n + 1)).1 := by
    intro n
    rw [hq n]
    show _ = _ + μ ^ p * (((q n).1 - ∑ I, evalMonomial z I * dd n I ^ p) * (μ⁻¹) ^ p)
    rw [inv_pow, mul_comm ((q n).1 - _), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    ring
  let S : ℕ → (Fin s → Fin p) → P := fun N I => ∑ n ∈ Finset.range N, μ ^ n * dd n I
  have hinv : ∀ N, y = ∑ I, evalMonomial z I * S N I ^ p + μ ^ (p * N) * (q N).1 := by
    intro N
    induction N with
    | zero => simp [S, zero_pow hp.ne', hq0]
    | succ N ih =>
      have h1 : ∑ I, evalMonomial z I * S (N + 1) I ^ p =
          ∑ I, evalMonomial z I * S N I ^ p + μ ^ (p * N) * ∑ I, evalMonomial z I * dd N I ^ p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [S, Finset.sum_range_succ, add_pow_char, mul_pow, ← pow_mul]
        ring
      have h2 : μ ^ (p * (N + 1)) = μ ^ (p * N) * μ ^ p := by rw [mul_add, mul_one, pow_add]
      rw [ih, hrec N]
      linear_combination (-1 : P) * h1 - (q (N + 1)).1 * h2
  have hsm : ∀ I, Summable (fun n => μ ^ n * dd n I) := fun I =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg μ) hμ1) (fun n => by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hdd n I).2)
  refine ⟨fun I => ∑' n, μ ^ n * dd n I, fun I => ?_, ?_⟩
  · exact hA.mem_of_tendsto (hsm I).hasSum.tendsto_sum_nat (Eventually.of_forall fun N =>
      A.sum_mem fun n _ => A.mul_mem (A.pow_mem hμA _) (hdd n I).1)
  · have htail : Tendsto (fun N => μ ^ (p * N) * (q N).1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N => (‖μ‖ ^ p) ^ N) (fun N => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hμp.le (pow_lt_one₀ (norm_nonneg _) hμ1 hp.ne'))
      rw [norm_mul, norm_pow, pow_mul]
      exact mul_le_of_le_one_right (by positivity) (q N).2.2
    have hlim : Tendsto (fun N => ∑ I, evalMonomial z I * S N I ^ p + μ ^ (p * N) * (q N).1) atTop
        (𝓝 (∑ I, evalMonomial z I * (∑' n, μ ^ n * dd n I) ^ p + 0)) :=
      (tendsto_finsetSum _ fun I _ => ((hsm I).hasSum.tendsto_sum_nat.pow p).const_mul _).add htail
    have hc := hlim.congr (fun N => (hinv N).symm)
    rw [add_zero] at hc
    exact tendsto_nhds_unique tendsto_const_nhds hc

lemma exists_eq_sum_evalMonomial_mul_pow_of_approx (A : Subring P) (hA : IsClosed (A : Set P)) {s : ℕ} (z : Fin s → P)
    (hzA : ∀ i, z i ∈ A) (μ : P) (hμ0 : μ ≠ 0) (hμA : μ ∈ A) (hμi : μ⁻¹ ∈ A) (hμ1 : ‖μ‖ < 1)
    (step : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧
      ‖y - ∑ I, evalMonomial z I * d I ^ p‖ ≤ ‖μ‖ ^ p)
    (hsc : ∀ r : ℝ, 0 < r → ∃ l ∈ A, l⁻¹ ∈ A ∧ ‖l‖ = r) (y : P) (hy : y ∈ A) :
    ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, evalMonomial z I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨l, hlA, hliA, hl⟩ := hsc (max 1 ‖y‖) (lt_max_of_lt_left one_pos)
  have hl1 : 1 ≤ ‖l‖ := hl ▸ le_max_left _ _
  have hl0 : l ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hlp : 0 < ‖l‖ ^ p := pow_pos (by linarith) p
  obtain ⟨c, hcA, hc⟩ := exists_eq_sum_evalMonomial_mul_pow_of_norm_le_one A hA z hzA μ hμ0 hμA hμi hμ1 step (y * (l⁻¹) ^ p)
    (A.mul_mem hy (A.pow_mem hliA _)) (by
      rw [norm_mul, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_one hlp]
      exact (hl ▸ le_max_right 1 ‖y‖ : ‖y‖ ≤ ‖l‖).trans (le_self_pow₀ hl1 hp.ne'))
  refine ⟨fun I => l * c I, fun I => A.mul_mem hlA (hcA I), ?_⟩
  have : y = (y * (l⁻¹) ^ p) * l ^ p := by
    rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl0), mul_one]
  rw [this, hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end MonomialPowerExpansion

section PowerCombinationApproximation

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPowerSeries

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma exists_norm_sub_sum_monomialEval_le (K' : Subfield P) (C : Subring P) {r : ℕ} (a : Fin r → P) (haff : IsAffinoidGenerated K' C a)
    (x : P) (hx : x ∈ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Finset (Fin r →₀ ℕ)) (c : (Fin r →₀ ℕ) → P), (∀ K, c K ∈ K' ∧ ‖c K‖ ≤ ‖x‖) ∧
      ‖x - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K‖ ≤ ε := by
  obtain ⟨c, hres, hco, hev⟩ := haff.2.2.2 x hx
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := fun m => (haff.1 m).2
  have htle : ∀ K, ‖coeff K c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K‖ ≤ ‖coeff K c‖ := by
    intro K
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha1 K
    rw [one_pow] at this
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) this
  have hsum : Summable (fun K => coeff K c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε' hε' =>
    (hres ε' hε').subset fun K hK => le_trans hK (htle K)
  refine ⟨(hres ε hε).toFinset, fun K => coeff K c, hco, ?_⟩
  rw [← hev, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_compl (s := (hres ε hε).toFinset), add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hε.le fun K => (htle K).trans ?_
  have := K.2
  simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    not_le] at this
  exact this.le

lemma monomialEval_eq_evalMonomial_mul_pow {p : ℕ} (hp : 0 < p) {r : ℕ} (a : Fin r → P) (K : Fin r →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K = evalMonomial a (fun ν => (⟨K ν % p, Nat.mod_lt _ hp⟩ : Fin p)) *
      (∏ ν, a ν ^ (K ν / p)) ^ p := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), evalMonomial, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  exact (Nat.mod_add_div' _ _).symm
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

def IsPowerCombinationApprox (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (ε : ℝ) (x : P) : Prop :=
  ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧ ‖x - ∑ I, evalMonomial z I * d I ^ p‖ ≤ ε

variable {A : Subring P} {s : ℕ} {z : Fin s → P} {ε : ℝ}

lemma isPowerCombinationApprox_add {x y : P} (hx : IsPowerCombinationApprox p A z ε x) (hy : IsPowerCombinationApprox p A z ε y) : IsPowerCombinationApprox p A z ε (x + y) := by
  obtain ⟨d, hd, hdx⟩ := hx
  obtain ⟨d', hd', hdy⟩ := hy
  refine ⟨d + d', fun I => ⟨A.add_mem (hd I).1 (hd' I).1,
    (norm_add_le_max _ _).trans (max_le (hd I).2 (hd' I).2)⟩, ?_⟩
  have : x + y - ∑ I, evalMonomial z I * (d + d') I ^ p =
      (x - ∑ I, evalMonomial z I * d I ^ p) + (y - ∑ I, evalMonomial z I * d' I ^ p) := by
    simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]; ring
  rw [this]; exact (norm_add_le_max _ _).trans (max_le hdx hdy)

lemma isPowerCombinationApprox_of_norm_le {x : P} (hx : ‖x‖ ≤ ε) : IsPowerCombinationApprox p A z ε x := by
  refine ⟨0, fun I => ⟨A.zero_mem, by simp⟩, ?_⟩
  simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hx

lemma isPowerCombinationApprox_mul_pow (hε : 0 ≤ ε) {x : P} (hx : IsPowerCombinationApprox p A z ε x) (w : P) (hw : w ∈ A) (hw1 : ‖w‖ ≤ 1) :
    IsPowerCombinationApprox p A z ε (x * w ^ p) := by
  obtain ⟨d, hd, hdx⟩ := hx
  refine ⟨fun I => d I * w, fun I => ⟨A.mul_mem (hd I).1 hw, by
    rw [norm_mul]; exact mul_le_one₀ (hd I).2 (norm_nonneg _) hw1⟩, ?_⟩
  have : x * w ^ p - ∑ I, evalMonomial z I * (d I * w) ^ p = (x - ∑ I, evalMonomial z I * d I ^ p) * w ^ p := by
    rw [sub_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun I _ => ?_; ring
  rw [this, norm_mul, norm_pow]
  calc _ ≤ ε * 1 := mul_le_mul hdx (pow_le_one₀ (norm_nonneg _) hw1) (by positivity) hε
    _ = ε := mul_one ε

lemma isPowerCombinationApprox_sum (hε : 0 ≤ ε) {ι : Type*} (t : Finset ι) (g : ι → P) (h : ∀ i ∈ t, IsPowerCombinationApprox p A z ε (g i)) :
    IsPowerCombinationApprox p A z ε (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact isPowerCombinationApprox_of_norm_le (by simpa using hε)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact isPowerCombinationApprox_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial

end PowerCombinationApproximation
