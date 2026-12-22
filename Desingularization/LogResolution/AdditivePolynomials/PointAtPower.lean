module

public import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation

@[expose] public section

section UltrametricNormInequalities

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_add_lt_of_lt {a b : P} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)

lemma norm_sub_lt_of_lt {a b : P} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a - b‖ < r := by
  rw [sub_eq_add_neg]
  exact norm_add_lt_of_lt ha (by rwa [norm_neg])

lemma norm_add_le_of_le {a b : P} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)

lemma norm_sub_le_of_le {a b : P} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact norm_add_le_of_le ha (by rwa [norm_neg])

lemma norm_sum_lt_of_lt {ι : Type*} (s : Finset ι) (f : ι → P) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_of_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_mul_sub_mul_le {a b a' b' : P} {r : ℝ} (h1 : ‖a - a'‖ * ‖b‖ ≤ r) (h2 : ‖a'‖ * ‖b - b'‖ ≤ r) :
    ‖a * b - a' * b'‖ ≤ r := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  exact norm_add_le_of_le (by rwa [norm_mul]) (by rwa [norm_mul])

lemma norm_pow_sub_pow_le {a b : P} {δ : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ δ)
    (hδ : 0 ≤ δ) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ δ := by
  induction n with
  | zero => simpa using hδ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine norm_mul_sub_mul_le ?_ ?_
    · exact le_trans (mul_le_of_le_one_right (norm_nonneg _) ha) ih
    · rw [norm_pow]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)) hab

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {A B : ι → P} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) (hAB : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine norm_mul_sub_mul_le ?_ ?_
    · refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (hAB a)
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA i
    · exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (hB a)) ih

lemma norm_finsuppProd_pow_sub_le {r : ℕ} {u w : Fin r → P} {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ ν, ‖u ν‖ ≤ 1)
    (hw : ∀ ν, ‖w ν‖ ≤ 1) (huw : ∀ ν, ‖u ν - w ν‖ ≤ δ) (I : Fin r →₀ ℕ) :
    ‖(I.prod fun m e => u m ^ e) - I.prod fun m e => w m ^ e‖ ≤ δ := by
  unfold Finsupp.prod
  exact norm_prod_sub_prod_le _ hδ
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i))
    (fun i => norm_pow_sub_pow_le (hu i) (hw i) (huw i) hδ _)

lemma norm_finsuppProd_pow_le_one {r : ℕ} {u : Fin r → P} (hu : ∀ ν, ‖u ν‖ ≤ 1) (I : Fin r →₀ ℕ) :
    ‖I.prod fun m e => u m ^ e‖ ≤ 1 := by
  unfold Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu i)

lemma exists_nonneg_lt_forall_le {r : ℕ} (f : Fin r → ℝ) {R : ℝ} (hR : 0 < R) (h : ∀ ν, f ν < R) :
    ∃ δ, 0 ≤ δ ∧ δ < R ∧ ∀ ν, f ν ≤ δ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, le_rfl, hR, fun ν => ν.elim0⟩
  · haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    obtain ⟨ν₀, hν₀⟩ := Finite.exists_max f
    exact ⟨max (f ν₀) 0, le_max_right _ _, max_lt (h ν₀) hR,
      fun ν => (hν₀ ν).trans (le_max_left _ _)⟩

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end UltrametricNormInequalities

section FlowPoint

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma coeffTendstoZero_of_isPowerSeriesLift (hφ : IsPowerSeriesLift K' N CC D φ₀) (y : CC) : CoeffTendstoZero (φ₀ y) := ((hφ.1 y).1).2

lemma coeffTendstoZero_C (c : P) : CoeffTendstoZero (PowerSeries.C c) := by
  unfold CoeffTendstoZero
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp [PowerSeries.coeff_C, hm.ne']

noncomputable def pointAt (hφ : IsPowerSeriesLift K' N CC D φ₀) (t : P) (ht : ‖t‖ ≤ 1) : CC →+* P where
  toFun y := evalSeries (φ₀ y) t
  map_one' := by simp only [map_one]; exact evalSeries_one t
  map_mul' x y := by simp only [map_mul]; exact evalSeries_mul (coeffTendstoZero_of_isPowerSeriesLift hφ x) (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht
  map_zero' := by simp only [map_zero]; simpa using evalSeries_C (0 : P) t
  map_add' x y := by simp only [map_add]; exact evalSeries_add (coeffTendstoZero_of_isPowerSeriesLift hφ x) (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht

variable (hφ : IsPowerSeriesLift K' N CC D φ₀) {t : P} (ht : ‖t‖ ≤ 1)
include hφ ht

lemma pointAt_apply (y : CC) : pointAt hφ t ht y = evalSeries (φ₀ y) t := rfl

lemma pointAt_sub_eq_evalSeries (y : CC) : pointAt hφ t ht y - y = evalSeries (φ₀ y - PowerSeries.C (y : P)) t := by
  rw [evalSeries_sub (coeffTendstoZero_of_isPowerSeriesLift hφ y) (coeffTendstoZero_C _) ht, evalSeries_C]; rfl

lemma coeff_sub_C (y : CC) (m : ℕ) :
    PowerSeries.coeff m (φ₀ y - PowerSeries.C (y : P)) = if m = 0 then 0 else PowerSeries.coeff m (φ₀ y) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 := (hφ.1 y).2
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp [h0]
  · simp [PowerSeries.coeff_C, hm.ne']

lemma norm_pointAt_le (y : CC) : ‖pointAt hφ t ht y‖ ≤ ‖(y : P)‖ :=
  norm_evalSeries_le ht (norm_nonneg _) fun m => ((hφ.1 y).1).1 m |>.2

lemma norm_pointAt_sub_le {c : ℝ} (hc : ∀ y : CC, (y : P) ∈ K' → ∀ m, 0 < m → ‖PowerSeries.coeff m (φ₀ y)‖ ≤ c * ‖(y : P)‖)
    (y : CC) (hy : (y : P) ∈ K') : ‖pointAt hφ t ht y - y‖ ≤ max c 0 * ‖(y : P)‖ := by
  rw [pointAt_sub_eq_evalSeries hφ ht]
  refine norm_evalSeries_le ht (mul_nonneg (le_max_right _ _) (norm_nonneg _)) fun m => ?_
  rw [coeff_sub_C hφ ht]
  split_ifs with h
  · simp; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  · exact (hc y hy m (Nat.pos_of_ne_zero h)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

lemma isGoodPoint_pointAt : IsGoodPoint K' CC (pointAt hφ t ht) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  exact ⟨norm_pointAt_le hφ ht, max c 0, max_lt hc1 one_pos, norm_pointAt_sub_le hφ ht hc⟩

lemma isFlowResidue_pointAt : IsFlowResidue D t (pointAt hφ t ht) := by
  intro y hy
  have hR := coeffTendstoZero_of_isPowerSeriesLift hφ y
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hR) (1 / 2) (by norm_num)
  refine ⟨M₀, fun M hM => ?_⟩
  have hs := summable_coeff_mul_pow hR ht
  rw [pointAt_apply, evalSeries, ← hs.sum_add_tsum_nat_add M]
  have e : ∑ i ∈ Finset.range M, PowerSeries.coeff i (φ₀ y) * t ^ i +
      ∑' i, PowerSeries.coeff (i + M) (φ₀ y) * t ^ (i + M) - ∑ m ∈ Finset.range M, (D m y : P) * t ^ m =
      ∑ i ∈ Finset.range M, (PowerSeries.coeff i (φ₀ y) - D i y) * t ^ i +
        ∑' i, PowerSeries.coeff (i + M) (φ₀ y) * t ^ (i + M) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine norm_add_lt_of_lt (norm_sum_lt_of_lt _ _ one_pos fun i _ => ?_) ?_
  · rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))
      (hφ.2.1 y hy i)
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (C := 1 / 2) (by norm_num) fun i => ?_) (by norm_num)
    refine (norm_coeff_mul_pow_le ht _).trans ?_
    have := hM₀ (i + M) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end FlowPoint

section GoodPointEstimates

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open MvPowerSeries

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {K' : Subfield P} {CC : Subring P} {r : ℕ} {a : Fin r → P}

lemma hasSum_map_of_norm_le (ψ : CC →+ P) (hψ : ∀ z, ‖ψ z‖ ≤ ‖(z : P)‖) {ι : Type*} {F : ι → CC} {y : CC}
    (h : HasSum (fun i => (F i : P)) (y : P)) : HasSum (fun i => ψ (F i)) (ψ y) := by
  unfold HasSum at *
  rw [tendsto_iff_norm_sub_tendsto_zero] at *
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [← map_sum, ← map_sub]
  refine (hψ _).trans (le_of_eq ?_)
  simp

lemma summable_coeff_mul_prod_pow {cs : MvPowerSeries (Fin r) P} (hcs : Desingularization.NonarchimedeanAnalysis.IsRestricted cs) {w : Fin r → P}
    (hw : ∀ ν, ‖w ν‖ ≤ 1) : Summable (fun I => coeff I cs * I.prod fun m e => w m ^ e) := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hcs ε hε).subset fun I hI => ?_
  simp only [Set.mem_setOf_eq, norm_mul] at hI ⊢
  exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_finsuppProd_pow_le_one hw I))

lemma norm_sub_evalTsum_le (haff : IsAffinoidGenerated K' CC a) (x : CC →+* P) (hb : ∀ y : CC, ‖x y‖ ≤ ‖(y : P)‖)
    {c δ : ℝ} (hc0 : 0 ≤ c) (hc : ∀ y : CC, (y : P) ∈ K' → ‖x y - y‖ ≤ c * ‖(y : P)‖)
    (w : Fin r → P) (hw : ∀ ν, ‖w ν‖ ≤ 1) (hδ0 : 0 ≤ δ)
    (hxw : ∀ ν, ‖x ⟨a ν, (haff.1 ν).1⟩ - w ν‖ ≤ δ) (y : CC)
    (cs : MvPowerSeries (Fin r) P) (hcs : Desingularization.NonarchimedeanAnalysis.IsRestricted cs) (hcK : ∀ I, coeff I cs ∈ K' ∧ ‖coeff I cs‖ ≤ ‖(y : P)‖)
    (hev : Desingularization.NonarchimedeanAnalysis.evalTsum a cs = y) : ‖x y - Desingularization.NonarchimedeanAnalysis.evalTsum w cs‖ ≤ max c δ * ‖(y : P)‖ := by
  classical
  let cI : (Fin r →₀ ℕ) → CC := fun I => ⟨coeff I cs, haff.2.2.1 (hcK I).1⟩
  let aC : Fin r → CC := fun ν => ⟨a ν, (haff.1 ν).1⟩
  let T : (Fin r →₀ ℕ) → CC := fun I => cI I * I.prod fun m e => aC m ^ e
  have hT : ∀ I, (T I : P) = coeff I cs * I.prod fun m e => a m ^ e := by
    intro I; simp [T, cI, aC, Finsupp.prod]
  have ha1 : ∀ ν, ‖a ν‖ ≤ 1 := fun ν => (haff.1 ν).2
  have h1 : HasSum (fun I => (T I : P)) (y : P) := by
    simp only [hT]; rw [← hev]; exact (summable_coeff_mul_prod_pow hcs ha1).hasSum
  have h2 : HasSum (fun I => x (T I)) (x y) := hasSum_map_of_norm_le x.toAddMonoidHom hb h1
  have h3 : HasSum (fun I => coeff I cs * I.prod fun m e => w m ^ e) (Desingularization.NonarchimedeanAnalysis.evalTsum w cs) :=
    (summable_coeff_mul_prod_pow hcs hw).hasSum
  have h4 := h2.sub h3
  rw [← h4.tsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (le_max_of_le_left hc0) (norm_nonneg _)) fun I => ?_
  have hxT : x (T I) = x (cI I) * I.prod fun m e => x (aC m) ^ e := by
    simp only [T, map_mul, map_finsuppProd, map_pow]
  rw [hxT]
  have hxa : ∀ ν, ‖x (aC ν)‖ ≤ 1 := fun ν => (hb _).trans (ha1 ν)
  refine norm_mul_sub_mul_le ?_ ?_
  · refine (mul_le_of_le_one_right (norm_nonneg _) (norm_finsuppProd_pow_le_one hxa I)).trans ?_
    refine (hc (cI I) (hcK I).1).trans ?_
    exact mul_le_mul (le_max_left _ _) (hcK I).2 (norm_nonneg _) (le_max_of_le_left hc0)
  · rw [mul_comm]
    exact mul_le_mul ((norm_finsuppProd_pow_sub_le hδ0 hxa hw hxw I).trans (le_max_right _ _)) (hcK I).2
      (norm_nonneg _) (le_max_of_le_left hc0)

lemma exists_lt_one_norm_sub_le_of_isGoodPoint (haff : IsAffinoidGenerated K' CC a) {x x' : CC →+* P} (hx : IsGoodPoint K' CC x) (hx' : IsGoodPoint K' CC x')
    (h : ∀ ν, ‖x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩‖ < 1) :
    ∃ ρ, ρ < 1 ∧ ∀ y : CC, ‖x y - x' y‖ ≤ ρ * ‖(y : P)‖ := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_nonneg_lt_forall_le _ one_pos h
  obtain ⟨cx, hcx1, hcx⟩ := hx.2
  obtain ⟨cx', hcx'1, hcx'⟩ := hx'.2
  refine ⟨max (max cx 0) (max (max cx' 0) δ), max_lt (max_lt hcx1 one_pos)
    (max_lt (max_lt hcx'1 one_pos) hδ1), fun y => ?_⟩
  obtain ⟨cs, hcs, hcK, hev⟩ := haff.2.2.2 y y.2
  have hc1 : ∀ z : CC, (z : P) ∈ K' → ‖x z - z‖ ≤ max cx 0 * ‖(z : P)‖ := fun z hz =>
    (hcx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hc1' : ∀ z : CC, (z : P) ∈ K' → ‖x' z - z‖ ≤ max cx' 0 * ‖(z : P)‖ := fun z hz =>
    (hcx' z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let w : Fin r → P := fun ν => x ⟨a ν, (haff.1 ν).1⟩
  have hw : ∀ ν, ‖w ν‖ ≤ 1 := fun ν => (hx.1 _).trans (haff.1 ν).2
  have e1 := norm_sub_evalTsum_le haff x hx.1 (le_max_right _ _) hc1 w hw le_rfl (fun ν => by simp [w]) y cs hcs hcK hev
  have e2 := norm_sub_evalTsum_le haff x' hx'.1 (le_max_right _ _) hc1' w hw hδ0
    (fun ν => by rw [norm_sub_rev]; exact hδ ν) y cs hcs hcK hev
  have : x y - x' y = (x y - Desingularization.NonarchimedeanAnalysis.evalTsum w cs) - (x' y - Desingularization.NonarchimedeanAnalysis.evalTsum w cs) := by ring
  rw [this]
  refine norm_sub_le_of_le (e1.trans ?_) (e2.trans ?_) <;>
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  · exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_max_right _ _

lemma norm_sub_lt_one_of_isFlowResidue {D : ℕ → CC → CC} {t : P} (haff : IsAffinoidGenerated K' CC a) {x x' : CC →+* P}
    (hx : IsFlowResidue D t x) (hx' : IsFlowResidue D t x') (ν : Fin r) :
    ‖x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩‖ < 1 := by
  obtain ⟨M, hM⟩ := hx ⟨a ν, (haff.1 ν).1⟩ (haff.1 ν).2
  obtain ⟨M', hM'⟩ := hx' ⟨a ν, (haff.1 ν).1⟩ (haff.1 ν).2
  have e1 := hM (max M M') (le_max_left _ _)
  have e2 := hM' (max M M') (le_max_right _ _)
  have : x ⟨a ν, (haff.1 ν).1⟩ - x' ⟨a ν, (haff.1 ν).1⟩ =
      (x ⟨a ν, (haff.1 ν).1⟩ - ∑ m ∈ Finset.range (max M M'), (D m ⟨a ν, (haff.1 ν).1⟩ : P) * t ^ m) -
      (x' ⟨a ν, (haff.1 ν).1⟩ - ∑ m ∈ Finset.range (max M M'), (D m ⟨a ν, (haff.1 ν).1⟩ : P) * t ^ m) := by ring
  rw [this]; exact norm_sub_lt_of_lt e1 e2

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end GoodPointEstimates

section GaussPointCardinality

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable (k : Type u) [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

def IsGaussPointOver (S : Set P) (z : P) : Prop :=
  ‖z‖ = 1 ∧ ∀ G : Polynomial P, (∀ i, G.coeff i ∈ IntermediateField.adjoin k S) →
    ∀ i, ‖G.coeff i‖ ≤ ‖G.eval z‖

variable {k}

lemma exists_isGaussPointOver_of_hasGaussPoints {N : Set P} (hN : HasGaussPoints k N) {S : Set P}
    (hS : Cardinal.mk S ≤ Cardinal.mk N + Cardinal.aleph0) : ∃ z, IsGaussPointOver k S z :=
  (hN S hS).2

lemma card_union_le_card_add_alephZero {N S : Set P} (hS : Cardinal.mk S ≤ Cardinal.mk N + Cardinal.aleph0) :
    Cardinal.mk (N ∪ S : Set P) ≤ Cardinal.mk N + Cardinal.aleph0 := by
  refine (Cardinal.mk_union_le _ _).trans ?_
  rcases lt_or_ge (Cardinal.mk N) Cardinal.aleph0 with h | h
  · calc Cardinal.mk N + Cardinal.mk S ≤ Cardinal.aleph0 + (Cardinal.mk N + Cardinal.aleph0) :=
          add_le_add h.le hS
      _ = Cardinal.mk N + Cardinal.aleph0 := by
          rw [← add_assoc, add_comm Cardinal.aleph0, add_assoc, Cardinal.aleph0_add_aleph0]
  · calc Cardinal.mk N + Cardinal.mk S ≤ Cardinal.mk N + (Cardinal.mk N + Cardinal.aleph0) :=
          add_le_add le_rfl hS
      _ = Cardinal.mk N + Cardinal.aleph0 := by
          rw [← add_assoc, Cardinal.add_eq_self h]

lemma card_le_card_add_alephZero (N : Set P) : Cardinal.mk N ≤ Cardinal.mk N + Cardinal.aleph0 :=
  le_self_add

lemma card_image_le_card_add_alephZero (N : Set P) (f : P → P) :
    Cardinal.mk (f '' N) ≤ Cardinal.mk N + Cardinal.aleph0 :=
  Cardinal.mk_image_le.trans le_self_add

lemma card_singleton_le_card_add_alephZero (N : Set P) (t : P) :
    Cardinal.mk ({t} : Set P) ≤ Cardinal.mk N + Cardinal.aleph0 := by
  rw [Cardinal.mk_singleton]
  exact (Cardinal.one_le_aleph0).trans le_add_self

variable [CompleteSpace P]

lemma norm_coeff_le_norm_evalSeries {S : Set P} {z : P} (hz : IsGaussPointOver k S z) {f : PowerSeries P} (hf : CoeffTendstoZero f)
    (hS : ∀ m, PowerSeries.coeff m f ∈ IntermediateField.adjoin k S) (i : ℕ) :
    ‖PowerSeries.coeff i f‖ ≤ ‖evalSeries f z‖ := by
  classical
  set A := ‖PowerSeries.coeff i f‖ with hA
  rcases (norm_nonneg (PowerSeries.coeff i f)).eq_or_lt with h0 | hpos
  · rw [hA, ← h0]; exact norm_nonneg _
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hf) (A / 2) (by linarith)
  set M := max M₀ (i + 1)
  let G : Polynomial P := ∑ m ∈ Finset.range M, Polynomial.monomial m (PowerSeries.coeff m f)
  have hGc : ∀ j, G.coeff j = if j < M then PowerSeries.coeff j f else 0 := by
    intro j
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_range.2 hj) h),
        if_pos rfl]
    · refine Finset.sum_eq_zero fun b hb => if_neg fun e => hj ?_
      rw [← e]; exact Finset.mem_range.1 hb
  have hGe : G.eval z = ∑ m ∈ Finset.range M, PowerSeries.coeff m f * z ^ m := by
    simp [G, Polynomial.eval_finsetSum]
  have hzn : ‖z‖ ≤ 1 := hz.1.le
  have hGi : A ≤ ‖G.eval z‖ := by
    have := hz.2 G (fun j => by rw [hGc]; split_ifs; exacts [hS j, zero_mem _]) i
    rwa [hGc, if_pos (by omega)] at this
  have hs := summable_coeff_mul_pow hf hzn
  have hsplit : evalSeries f z = G.eval z + ∑' j, PowerSeries.coeff (j + M) f * z ^ (j + M) := by
    rw [hGe, evalSeries, ← hs.sum_add_tsum_nat_add M]
  have htail : ‖∑' j, PowerSeries.coeff (j + M) f * z ^ (j + M)‖ ≤ A / 2 := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by linarith) fun j => (norm_coeff_mul_pow_le hzn _).trans ?_
    have := hM₀ (j + M) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  by_contra hlt
  push Not at hlt
  have : G.eval z = evalSeries f z - ∑' j, PowerSeries.coeff (j + M) f * z ^ (j + M) := by
    rw [hsplit]; ring
  have h2 : ‖G.eval z‖ < A := by
    rw [this]; exact norm_sub_lt_of_lt hlt (by linarith)
  linarith

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end GaussPointCardinality

section PointAtDifference

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma coeffTendstoZero_sub {P : Type u} [NormedField P] [IsUltrametricDist P] {f g : PowerSeries P} (hf : CoeffTendstoZero f)
    (hg : CoeffTendstoZero g) : CoeffTendstoZero (f - g) := by
  rw [sub_eq_add_neg]
  exact coeffTendstoZero_add hf (coeffTendstoZero_neg hg)

lemma exists_uniform_bound_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {R : ℝ} (hR : 0 < R)
    (h : ∀ m, 0 < m → f m < R) : ∃ B, 0 ≤ B ∧ B < R ∧ ∀ m, 0 < m → f m ≤ B := by
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hf) (R / 2) (by linarith)
  obtain ⟨δ, hδ0, hδR, hδ⟩ := exists_nonneg_lt_forall_le (r := M) (fun ν => if (ν : ℕ) = 0 then 0 else f ν) hR
    (fun ν => by split_ifs with h0; exacts [hR, h ν (Nat.pos_of_ne_zero h0)])
  refine ⟨max δ (R / 2), le_max_of_le_left hδ0, max_lt hδR (by linarith), fun m hm => ?_⟩
  rcases lt_or_ge m M with hmM | hmM
  · have := hδ ⟨m, hmM⟩
    simp only [hm.ne', if_false] at this
    exact this.trans (le_max_left _ _)
  · have := hM m hmM
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans (this.le.trans (le_max_right _ _))

lemma exists_pow_pow_eq_of_forall_exists_pow_eq {P : Type u} [Field P] {p : ℕ} {P₀ : Subfield P} (h : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) :
    ∀ e : ℕ, ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p ^ e = x := by
  intro e
  induction e with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ e ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨w, hw, rfl⟩ := h y hy
    exact ⟨w, hw, by rw [← pow_mul, pow_succ']⟩

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  (hφ : IsPowerSeriesLift K' N CC D φ₀) (hCN : CC ≤ N.toSubring) {u : P} (hu : IsGaussPointOver k (N : Set P) u)
include hφ hCN hu

lemma norm_coeff_le_norm_pointAt_sub (y : CC) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ y)‖ ≤ ‖pointAt hφ u hu.1.le y - y‖ := by
  rw [pointAt_sub_eq_evalSeries hφ hu.1.le]
  have := norm_coeff_le_norm_evalSeries hu (coeffTendstoZero_sub (coeffTendstoZero_of_isPowerSeriesLift hφ y) (coeffTendstoZero_C (y : P))) (fun j => ?_) m
  · rwa [coeff_sub_C hφ hu.1.le, if_neg hm.ne'] at this
  · rw [coeff_sub_C hφ hu.1.le]
    split_ifs
    · exact zero_mem _
    · exact IntermediateField.subset_adjoin k _ (((hφ.1 y).1).1 j).1

lemma norm_pointAt_sub_lt {y : CC} (hy : (y : P) ≠ 0)
    (h : ∀ m, 0 < m → ‖PowerSeries.coeff m (φ₀ y)‖ < ‖(y : P)‖) {t : P} (ht : ‖t‖ ≤ 1) :
    ‖pointAt hφ t ht y - y‖ < ‖(y : P)‖ := by
  obtain ⟨B, hB0, hBR, hB⟩ := exists_uniform_bound_lt_of_tendsto_zero (coeffTendstoZero_of_isPowerSeriesLift hφ y) (norm_pos_iff.2 hy) h
  rw [pointAt_sub_eq_evalSeries hφ ht]
  refine lt_of_le_of_lt (norm_evalSeries_le ht hB0 fun m => ?_) hBR
  rw [coeff_sub_C hφ ht]
  split_ifs with h0
  · simpa using hB0
  · exact hB m (Nat.pos_of_ne_zero h0)

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end PointAtDifference

section PointAtPower

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  (hφ : IsPowerSeriesLift K' N CC D φ₀) (hCN : CC ≤ N.toSubring) (hKC : K'.toSubring ≤ CC)
  {u : P} (hu : IsGaussPointOver k (N : Set P) u)
include hφ hCN hKC hu

lemma pointAt_pow_sub_eq_pow_sub (y : CC) (e : ℕ) :
    pointAt hφ u hu.1.le (y ^ p ^ e) - ((y ^ p ^ e : CC) : P) = (pointAt hφ u hu.1.le y - y) ^ p ^ e := by
  rw [map_pow, sub_pow_char_pow]; push_cast; rfl

lemma lift_eq_C_of_mem_perfect_subfield {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (hle : P₀ ≤ K') (y : CC)
    (hy : (y : P) ∈ P₀) : φ₀ y = PowerSeries.C (y : P) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  set c' := max c 0
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc1 one_pos
  have key : ∀ m, 0 < m → ∀ e : ℕ, ‖PowerSeries.coeff m (φ₀ y)‖ ≤ c' ^ p ^ e * ‖(y : P)‖ := by
    intro m hm e
    obtain ⟨z, hz, hzy⟩ := exists_pow_pow_eq_of_forall_exists_pow_eq hP₀ e y hy
    let zC : CC := ⟨z, hKC (hle hz)⟩
    have hyz : y = zC ^ p ^ e := Subtype.ext (by simp [zC, hzy])
    refine (norm_coeff_le_norm_pointAt_sub hφ hCN hu y m hm).trans ?_
    rw [hyz, pointAt_pow_sub_eq_pow_sub hφ hCN hKC hu, norm_pow]
    have h1 := norm_pointAt_sub_le hφ hu.1.le hc zC (hle hz)
    calc ‖pointAt hφ u hu.1.le zC - zC‖ ^ p ^ e ≤ (c' * ‖(zC : P)‖) ^ p ^ e :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = c' ^ p ^ e * ‖((zC ^ p ^ e : CC) : P)‖ := by push_cast; rw [mul_pow, norm_pow]
  have ht : Tendsto (fun e : ℕ => c' ^ p ^ e * ‖(y : P)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun e : ℕ => p ^ e) atTop atTop :=
      tendsto_atTop_mono (fun e => (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) tendsto_id
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hc'0 hc'1).comp h1
    simpa using h2.mul_const ‖(y : P)‖
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using (hφ.1 y).2
  · rw [PowerSeries.coeff_C, if_neg hm.ne']
    exact norm_le_zero_iff.1 (ge_of_tendsto' ht (key m hm))

lemma norm_coeff_lt_of_norm_pow_sub_lt {y : CC} (hy : (y : P) ≠ 0) (e : ℕ) (c : P) (hc : c ∈ K')
    (h : ‖(y : P) ^ p ^ e - c‖ < ‖(y : P)‖ ^ p ^ e) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ y)‖ < ‖(y : P)‖ := by
  obtain ⟨c₀, hc1, hc₀⟩ := hφ.2.2
  refine lt_of_le_of_lt (norm_coeff_le_norm_pointAt_sub hφ hCN hu y m hm) ?_
  set Y : CC := y ^ p ^ e
  let cC : CC := ⟨c, hKC hc⟩
  have hY : (Y : P) = (y : P) ^ p ^ e := by simp [Y]
  have hY0 : (Y : P) ≠ 0 := by rw [hY]; exact pow_ne_zero _ hy
  have hYpos : 0 < ‖(Y : P)‖ := norm_pos_iff.2 hY0
  have hd : ‖((Y - cC : CC) : P)‖ < ‖(Y : P)‖ := by
    simpa [hY, cC, norm_pow] using h
  have hcY : ‖(cC : P)‖ ≤ ‖(Y : P)‖ := by
    have : (cC : P) = Y - ((Y - cC : CC) : P) := by simp
    rw [this]; exact norm_sub_le_of_le le_rfl hd.le
  have e1 : pointAt hφ u hu.1.le Y - Y = (pointAt hφ u hu.1.le (Y - cC) - ((Y - cC : CC) : P)) +
      (pointAt hφ u hu.1.le cC - cC) := by
    rw [map_sub]; push_cast; ring
  have e2 : ‖pointAt hφ u hu.1.le Y - Y‖ < ‖(Y : P)‖ := by
    rw [e1]
    refine norm_add_lt_of_lt (lt_of_le_of_lt (norm_sub_le_of_le (norm_pointAt_le hφ hu.1.le _) le_rfl) hd) ?_
    refine lt_of_le_of_lt (norm_pointAt_sub_le hφ hu.1.le hc₀ cC hc) ?_
    calc max c₀ 0 * ‖(cC : P)‖ ≤ max c₀ 0 * ‖(Y : P)‖ :=
          mul_le_mul_of_nonneg_left hcY (le_max_right _ _)
      _ < 1 * ‖(Y : P)‖ := mul_lt_mul_of_pos_right (max_lt hc1 one_pos) hYpos
      _ = _ := one_mul _
  rw [pointAt_pow_sub_eq_pow_sub hφ hCN hKC hu, norm_pow, hY, norm_pow] at e2
  exact lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) e2

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end PointAtPower
