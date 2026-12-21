module

public import Desingularization.LogResolution.UniformizationStates.SeparatingBasisTaylorChart
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

section VirtualCoordinateEvaluation

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [Algebra k P] [CompleteSpace P] in
lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

lemma hasBoundedCoeffs_of_isVirtualCoordinates {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (h : K) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) := ⟨‖η h‖, hΦ.contr h⟩

noncomputable def evalFamily (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h)) (a : Fin n → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : K →ₐ[k] P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hb x) (hb y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hb x) (hb y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma evalFamily_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h)) (a : Fin n → P)
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (h : K) : evalFamily Φ hb a ha h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) := rfl

lemma evalTsum_sum_smul {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {r : ℕ} (c : Fin r → P)
    (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) := by
  have key : ∀ s : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ s, c s • f s) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c t • f t) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hb1 ih.2⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha hb1 ih.2, ih.1, smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hf t), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  exact (key _).1

lemma distLE_evalFamily {p : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ m, ‖a m‖ ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑(evalFamily Φ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ) a ha)) ρ := by
  intro h
  rw [evalFamily_apply]
  have hb := hasBoundedCoeffs_of_isVirtualCoordinates hΦ h
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) - η h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h - C (η h)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖η h‖ 1 (Φ h - C (η h)) := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hΦ.const, constantCoeff_C, sub_self, norm_zero]
      positivity
    · have h0 : 1 - J.degree = 0 := by
        have := (Finsupp.degree_eq_zero_iff J).not.2 hJ
        omega
      rw [h0, pow_zero, mul_one, map_sub, coeff_C, if_neg hJ, sub_zero]
      exact hΦ.contr h J
  have hn := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1 hρ (norm_nonneg _) hfil
  rw [pow_one] at hn
  linarith [hn]

theorem eq_of_evalTsum_eq_of_isVirtualCoordinates {p : ℕ} [hp : Fact p.Prime] {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) {a a' : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ g, Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ g) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (Φ g)) : a = a' := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hra, hra'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc ha ha'
  funext m
  by_contra hne
  have hx : 0 < ‖a m - a' m‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hbound : ∀ N, ‖a m - a' m‖ ≤ 2 * ρ ^ p ^ N := by
    intro N
    obtain ⟨r, hs, as, hcost, hco⟩ := hΦ.gen N m 2 (by norm_num)
    set W := ∑ s, as s • Φ (hs s) - X m
    have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, as s • Φ (hs s)) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ _)
    have hev : ∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b →
        Desingularization.NonarchimedeanAnalysis.evalTsum b W = ∑ s, as s * Desingularization.NonarchimedeanAnalysis.evalTsum b (Φ (hs s)) - b m := fun b hb => by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hsb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m),
        evalTsum_sum_smul hb _ _ (fun s => hasBoundedCoeffs_of_isVirtualCoordinates hΦ _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 2 (p ^ N) W := by
      intro J
      by_cases hJ : ∀ i, J i < p ^ N
      · rw [map_sub, hco J hJ, sub_self, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i, hi⟩ := hJ
        have h0 : p ^ N - J.degree = 0 := by
          have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_le_degree (n := n) J i
          omega
        rw [h0, pow_zero, mul_one, map_sub]
        refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by norm_num) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (norm_nonneg _)).trans (hcost s)
        · rw [coeff_X]
          split_ifs <;> norm_num
    have e : a m - a' m = Desingularization.NonarchimedeanAnalysis.evalTsum a' W - Desingularization.NonarchimedeanAnalysis.evalTsum a W := by
      rw [hev a ha, hev a' ha']
      simp only [h]
      ring
    rw [e]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hra' (by norm_num) hfil
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hra (by norm_num) hfil
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx (by norm_num : (0:ℝ) < 2)) hρ1
  have h1 := hbound N
  have h2 : ρ ^ p ^ N ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self hp.out.one_lt).le
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at hN
  linarith

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end VirtualCoordinateEvaluation

section LowDegreeEvaluationBound

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n : ℕ}

lemma norm_monomialEval_sub_le {a a' : Fin n → P} {r δ : ℝ} (hr0 : 0 ≤ r) (hδ : 0 ≤ δ) (ha : ∀ m, ‖a m‖ ≤ r)
    (ha' : ∀ m, ‖a' m‖ ≤ r) (hd : ∀ m, ‖a m - a' m‖ ≤ δ) :
    ∀ d (I : Fin n →₀ ℕ), I.degree = d + 1 → ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I‖ ≤ r ^ d * δ := by
  classical
  intro d
  induction d with
  | zero =>
    intro I hI
    obtain ⟨m, rfl⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.eq_single_of_degree_eq_one I hI
    simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single] using hd m
  | succ d ih =>
    intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h
      have : I = 0 := Finsupp.ext h
      subst this; simp at hI
    set I' := I - Finsupp.single m 1
    have hle : Finsupp.single m 1 ≤ I := by
      intro i; by_cases h : i = m
      · subst h; simp; omega
      · simp [Finsupp.single_apply, Ne.symm h]
    have hII : I = I' + Finsupp.single m 1 := (tsub_add_cancel_of_le hle).symm
    have hdeg : I'.degree = d + 1 := by
      have := congrArg Finsupp.degree hII; rw [map_add, Finsupp.degree_single] at this; omega
    rw [hII, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, pow_one, pow_one]
    have e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I' * a m - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I' * a' m =
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I' - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I') * a m + Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I' * (a m - a' m) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, pow_succ]
      exact mul_le_mul (ih I' hdeg) (ha m) (norm_nonneg _) (by positivity) |>.trans_eq (by ring)
    · rw [norm_mul, pow_succ]
      calc ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I'‖ * ‖a m - a' m‖ ≤ r ^ (d + 1) * δ :=
            mul_le_mul (by rw [← hdeg]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hr0 ha' I') (hd m) (norm_nonneg _) (by positivity)
        _ ≤ r ^ d * r * δ := by rw [pow_succ]

lemma norm_evalTsum_sub_le_of_coeff_degree_lt_two (H : MvPowerSeries (Fin n) P) (hH2 : ∀ J : Fin n →₀ ℕ, J.degree < 2 → coeff J H = 0)
    (hH1 : ∀ J, ‖coeff J H‖ ≤ 1) {a a' : Fin n → P} {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hδ : 0 ≤ δ) (ha : ∀ m, ‖a m‖ ≤ r) (ha' : ∀ m, ‖a' m‖ ≤ r) (hd : ∀ m, ‖a m - a' m‖ ≤ δ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a H - Desingularization.NonarchimedeanAnalysis.evalTsum a' H‖ ≤ r * δ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H := ⟨1, hH1⟩
  have hia : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => lt_of_le_of_lt (ha m) hr1
  have hia' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := fun m => lt_of_le_of_lt (ha' m) hr1
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hia hb).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hia' hb)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_
  rw [← mul_sub, norm_mul]
  by_cases hI : I.degree < 2
  · rw [hH2 I hI, norm_zero, zero_mul]; positivity
  · obtain ⟨d, hd1⟩ : ∃ d, I.degree = d + 1 := ⟨I.degree - 1, by omega⟩
    have := norm_monomialEval_sub_le hr0 hδ ha ha' hd d I hd1
    calc ‖coeff I H‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a' I‖ ≤ 1 * (r ^ d * δ) :=
          mul_le_mul (hH1 I) this (norm_nonneg _) zero_le_one
      _ ≤ r * δ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hr0 hr1.le (by omega)) hδ

theorem exists_eq_sum_mul_sub_evalTsum_of_coeff_degree_lt_two (H : Fin n → MvPowerSeries (Fin n) P)
    (hH2 : ∀ j (J : Fin n →₀ ℕ), J.degree < 2 → coeff J (H j) = 0) (hH1 : ∀ j J, ‖coeff J (H j)‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) P) {β : ℝ} (hβ : 1 ≤ β) (hM : ∀ i j, ‖M i j‖ ≤ β)
    (y : Fin n → P) {d : ℝ} (hd0 : 0 ≤ d) (hy : ∀ i, ‖y i‖ ≤ d) (hβd : β * β * d < 1) :
    ∃ a : Fin n → P, (∀ m, ‖a m‖ ≤ β * d) ∧
      ∀ i, a i = ∑ j, M i j * (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)) := by
  classical
  set r := β * d
  have hr0 : 0 ≤ r := by positivity
  have hβ0 : 0 ≤ β := by linarith
  have hr1 : r < 1 := by nlinarith
  have hβr : β * r < 1 := by simp only [r]; nlinarith
  let T : (Fin n → P) → (Fin n → P) := fun a i => ∑ j, M i j * (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j))
  set S := Metric.closedBall (0 : Fin n → P) r
  have hmem : ∀ a : Fin n → P, a ∈ S ↔ ∀ m, ‖a m‖ ≤ r := fun a => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr0]
  have hHr : ∀ a : Fin n → P, (∀ m, ‖a m‖ ≤ r) → ∀ j, ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)‖ ≤ r * r := by
    intro a ha j
    have := norm_evalTsum_sub_le_of_coeff_degree_lt_two (H j) (hH2 j) (hH1 j) hr0 hr1 hr0 ha (a' := 0) (fun _ => by simp; exact hr0)
      (fun m => by simpa using ha m)
    have h0 : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) (H j) = 0 := by
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H j) := ⟨1, hH1 j⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
      refine (tsum_congr fun I => ?_).trans tsum_zero
      by_cases hI : I = 0
      · subst hI; rw [hH2 j 0 (by simp), zero_mul]
      · obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
          by_contra h; push Not at h; exact hI (Finsupp.ext h)
        have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin n → P) I = 0 := by
          rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)]
          simp [zero_pow hm]
        rw [this, mul_zero]
    rwa [h0, sub_zero] at this
  have hTS : ∀ a ∈ S, T a ∈ S := by
    intro a ha
    rw [hmem] at ha ⊢
    intro i
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ hr0 fun j _ => ?_
    rw [norm_mul]
    have h1 : ‖y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)‖ ≤ max d (r * r) :=
      (norm_sub_le_max _ _).trans (max_le_max (hy j) (hHr a ha j))
    calc ‖M i j‖ * ‖y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)‖ ≤ β * max d (r * r) :=
          mul_le_mul (hM i j) h1 (norm_nonneg _) hβ0
      _ ≤ r := by
          rcases le_total d (r * r) with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]
  have hlip : ∀ a ∈ S, ∀ a' ∈ S, ‖T a - T a'‖ ≤ (β * r) * ‖a - a'‖ := by
    intro a ha a' ha'
    rw [hmem] at ha ha'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    simp only [T, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by positivity) fun j _ => ?_
    rw [norm_mul, show y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j) - (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a' (H j)) =
      -(Desingularization.NonarchimedeanAnalysis.evalTsum a (H j) - Desingularization.NonarchimedeanAnalysis.evalTsum a' (H j)) by ring, norm_neg]
    have := norm_evalTsum_sub_le_of_coeff_degree_lt_two (H j) (hH2 j) (hH1 j) hr0 hr1 (norm_nonneg (a - a')) ha ha'
      (fun m => by simpa using norm_le_pi_norm (a - a') m)
    calc ‖M i j‖ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (H j) - Desingularization.NonarchimedeanAnalysis.evalTsum a' (H j)‖ ≤ β * (r * ‖a - a'‖) :=
          mul_le_mul (hM i j) this (norm_nonneg _) hβ0
      _ = β * r * ‖a - a'‖ := by ring
  haveI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hr0⟩⟩
  let f : S → S := fun a => ⟨T a, hTS a a.2⟩
  have hf : ContractingWith (β * r).toNNReal f := by
    refine ⟨Real.toNNReal_lt_one.2 hβr, LipschitzWith.of_dist_le_mul fun a a' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity)]
    exact hlip a a.2 a' a'.2
  set a := ContractingWith.fixedPoint f hf
  have hfix : f a = a := ContractingWith.fixedPoint_isFixedPt hf
  refine ⟨a, (hmem a).1 a.2, fun i => ?_⟩
  have := congrArg (fun x : S => (x : Fin n → P) i) hfix
  exact this.symm

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end LowDegreeEvaluationBound
