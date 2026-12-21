module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties

@[expose] public section

section RadiusPow

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

section
variable (w : SeminormPoint k K)

theorem toFun_zero : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h
  have h0 := w.nonneg (-1)
  nlinarith

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h := w.mul (-1) (w.R.neg_mem w.R.one_mem) x hx
  rw [neg_one_mul, toFun_neg_one, one_mul] at h
  exact h

theorem toFun_sub_le_max {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg, ← toFun_neg w hy]
  exact w.add x hx (-y) (w.R.neg_mem hy)

theorem toFun_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → K) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) * c ≤ t) :
    (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) * c ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero, ht]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨w.R.add_mem h1.1 h2.1, ?_⟩
    calc w.v (f a + ∑ i ∈ s, f i) * c ≤ max (w.v (f a)) (w.v (∑ i ∈ s, f i)) * c :=
          mul_le_mul_of_nonneg_right (w.add _ h1.1 _ h2.1) hc
      _ = max (w.v (f a) * c) (w.v (∑ i ∈ s, f i) * c) := max_mul_of_nonneg _ _ hc
      _ ≤ t := max_le h1.2 h2.2

theorem toFun_finsum_mul_le {ι : Type*} (f : ι → K) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : ∀ i, f i ∈ w.R ∧ w.v (f i) * c ≤ t) : (∑ᶠ i, f i) ∈ w.R ∧ w.v (∑ᶠ i, f i) * c ≤ t := by
  classical
  by_cases h : (Function.support f).Finite
  · rw [finsum_eq_sum f h]
    exact toFun_sum_mul_le w _ f hc ht (fun i _ => hf i)
  · rw [finsum_of_infinite_support h]
    exact ⟨w.R.zero_mem, by rw [toFun_zero, zero_mul]; exact ht⟩

theorem toFun_pos_and_inv_of_isUnitIn {x : K} (hx : IsUnitIn w.R x) : 0 < w.v x ∧ w.v x⁻¹ = (w.v x)⁻¹ := by
  have hm := w.mul x hx.1 x⁻¹ hx.2.2
  rw [mul_inv_cancel₀ hx.2.1, w.one] at hm
  have hpos : 0 < w.v x := by
    rcases (w.nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hm; exact absurd hm one_ne_zero
  exact ⟨hpos, eq_inv_of_mul_eq_one_right hm.symm⟩

theorem toFun_pow {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_prod {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R) :
    (∏ i ∈ s, f i) ∈ w.R ∧ w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.mul_mem h1 h2.1, by rw [w.mul _ h1 _ h2.1, h2.2]⟩

theorem toFun_finsuppProd (d : σ →₀ ℕ) (a : σ → K) (ha : ∀ i, a i ∈ w.R) :
    (d.prod fun i n => a i ^ n) ∈ w.R ∧ w.v (d.prod fun i n => a i ^ n) = d.prod fun i n => w.v (a i) ^ n := by
  unfold Finsupp.prod
  have := toFun_prod w d.support (fun i => a i ^ d i) (fun i _ => w.R.pow_mem (ha i) _)
  refine ⟨this.1, ?_⟩
  rw [this.2]
  exact Finset.prod_congr rfl (fun i _ => toFun_pow w (ha i) _)

end

section

theorem radiusPow_zero (ρ : σ → ℝ) : radiusPow ρ 0 = 1 := Finsupp.prod_zero_index

theorem radiusPow_add (ρ : σ → ℝ) (a b : σ →₀ ℕ) : radiusPow ρ (a + b) = radiusPow ρ a * radiusPow ρ b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem radiusPow_nonneg {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _

theorem radiusPow_mono {ρ ρ' : σ → ℝ} (h : ∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) (d : σ →₀ ℕ) : radiusPow ρ' d ≤ radiusPow ρ d :=
  Finset.prod_le_prod (fun i _ => pow_nonneg (h i).1 _) (fun i _ => pow_le_pow_left₀ (h i).1 (h i).2 _)

theorem radiusPow_single (ρ : σ → ℝ) (i : σ) : radiusPow ρ (Finsupp.single i 1) = ρ i := by
  unfold radiusPow; rw [Finsupp.prod_single_index] <;> simp

theorem radiusPow_mul (a b : σ → ℝ) (d : σ →₀ ℕ) : radiusPow (fun i => a i * b i) d = radiusPow a d * radiusPow b d := by
  unfold radiusPow; simp_rw [mul_pow]; exact Finsupp.prod_mul

theorem radiusPow_const_eq_pow_degree (r : ℝ) (d : σ →₀ ℕ) : radiusPow (fun _ => r) d = r ^ Finsupp.degree d := by
  unfold radiusPow Finsupp.prod; rw [Finset.prod_pow_eq_pow_sum]; rfl

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ : σ => (1 : ℝ)) d = 1 := by rw [radiusPow_const_eq_pow_degree, one_pow]

theorem radiusPow_sumElim (ρ : σ → ℝ) (ρ' : σ' → ℝ) (D : σ ⊕ σ' →₀ ℕ) :
    radiusPow (Sum.elim ρ ρ') D = radiusPow ρ (Finsupp.sumFinsuppEquivProdFinsupp D).1 *
      radiusPow ρ' (Finsupp.sumFinsuppEquivProdFinsupp D).2 := by
  conv_lhs => rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply D]
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]
  unfold radiusPow
  rw [Finsupp.prod_sumElim]
  rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules

end RadiusPow

section BoundedOnPolydisc

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem isBoundedOnPolydisc_mono {w : SeminormPoint k K} {ρ ρ' : σ → ℝ} {F : MvPowerSeries σ K} {t t' : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (hρ : ∀ i, 0 ≤ ρ' i ∧ ρ' i ≤ ρ i) (ht : t ≤ t') : IsBoundedOnPolydisc w ρ' F t' :=
  ⟨hF.1, fun d => (mul_le_mul_of_nonneg_left (radiusPow_mono hρ d) (w.nonneg _)).trans ((hF.2 d).trans ht)⟩

theorem toFun_constantCoeff_le_of_isBoundedOnPolydisc {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) : w.v (constantCoeff F) ≤ t ∧ 0 ≤ t := by
  have h := hF.2 0
  rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] at h
  exact ⟨h, (w.nonneg _).trans h⟩

theorem isBoundedOnPolydisc_C {w : SeminormPoint k K} {ρ : σ → ℝ} {f : K} (hf : f ∈ w.R) : IsBoundedOnPolydisc w ρ (C f) (w.v f) := by
  classical
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact hf
    · exact w.R.zero_mem
  · rw [coeff_C]
    split_ifs with h
    · rw [h, radiusPow_zero, mul_one]
    · rw [toFun_zero, zero_mul]
      exact w.nonneg f

theorem isBoundedOnPolydisc_X {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (i : σ) : IsBoundedOnPolydisc w ρ (X i) (ρ i) := by
  classical
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [coeff_X]
    split_ifs
    · exact w.R.one_mem
    · exact w.R.zero_mem
  · rw [coeff_X]
    split_ifs with h
    · rw [h, w.one, one_mul, radiusPow_single]
    · rw [toFun_zero, zero_mul]
      exact hρ i

theorem isBoundedOnPolydisc_C_and_X {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    (∀ f ∈ w.R, IsBoundedOnPolydisc w ρ (C f) (w.v f)) ∧ ∀ i, IsBoundedOnPolydisc w ρ (X i) (ρ i) :=
  ⟨fun _ hf => isBoundedOnPolydisc_C hf, isBoundedOnPolydisc_X hρ⟩

theorem isBoundedOnPolydisc_add_and_sub {w : SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {t : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hF : IsBoundedOnPolydisc w ρ F t) (hG : IsBoundedOnPolydisc w ρ G t) : IsBoundedOnPolydisc w ρ (F + G) t ∧ IsBoundedOnPolydisc w ρ (F - G) t := by
  refine ⟨⟨fun d => ?_, fun d => ?_⟩, ⟨fun d => ?_, fun d => ?_⟩⟩
  · rw [map_add]
    exact w.R.add_mem (hF.1 d) (hG.1 d)
  · rw [map_add]
    calc w.v (coeff d F + coeff d G) * radiusPow ρ d
          ≤ max (w.v (coeff d F)) (w.v (coeff d G)) * radiusPow ρ d :=
          mul_le_mul_of_nonneg_right (w.add _ (hF.1 d) _ (hG.1 d)) (radiusPow_nonneg hρ d)
      _ = max (w.v (coeff d F) * radiusPow ρ d) (w.v (coeff d G) * radiusPow ρ d) :=
          max_mul_of_nonneg _ _ (radiusPow_nonneg hρ d)
      _ ≤ t := max_le (hF.2 d) (hG.2 d)
  · rw [map_sub]
    exact w.R.sub_mem (hF.1 d) (hG.1 d)
  · rw [map_sub]
    calc w.v (coeff d F - coeff d G) * radiusPow ρ d
          ≤ max (w.v (coeff d F)) (w.v (coeff d G)) * radiusPow ρ d :=
          mul_le_mul_of_nonneg_right (toFun_sub_le_max w (hF.1 d) (hG.1 d)) (radiusPow_nonneg hρ d)
      _ = max (w.v (coeff d F) * radiusPow ρ d) (w.v (coeff d G) * radiusPow ρ d) :=
          max_mul_of_nonneg _ _ (radiusPow_nonneg hρ d)
      _ ≤ t := max_le (hF.2 d) (hG.2 d)

theorem isBoundedOnPolydisc_mul {w : SeminormPoint k K} {ρ : σ → ℝ} {F G : MvPowerSeries σ K} {s t : ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hF : IsBoundedOnPolydisc w ρ F s) (hG : IsBoundedOnPolydisc w ρ G t) : IsBoundedOnPolydisc w ρ (F * G) (s * t) := by
  classical
  have hs := (toFun_constantCoeff_le_of_isBoundedOnPolydisc hF).2
  have ht := (toFun_constantCoeff_le_of_isBoundedOnPolydisc hG).2
  have key : ∀ d, coeff d (F * G) ∈ w.R ∧ w.v (coeff d (F * G)) * radiusPow ρ d ≤ s * t := by
    intro d
    rw [coeff_mul]
    refine toFun_sum_mul_le w _ _ (radiusPow_nonneg hρ d) (mul_nonneg hs ht) (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 := hF.1 x.1
    have h2 := hG.1 x.2
    refine ⟨w.R.mul_mem h1 h2, ?_⟩
    rw [w.mul _ h1 _ h2, ← hx, radiusPow_add]
    calc w.v (coeff x.1 F) * w.v (coeff x.2 G) * (radiusPow ρ x.1 * radiusPow ρ x.2)
        = (w.v (coeff x.1 F) * radiusPow ρ x.1) * (w.v (coeff x.2 G) * radiusPow ρ x.2) := by ring
      _ ≤ s * t := mul_le_mul (hF.2 x.1) (hG.2 x.2)
          (mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ _)) hs
  exact ⟨fun d => (key d).1, fun d => (key d).2⟩

theorem isBoundedOnPolydisc_one_of_hasCoeffsIn {w : SeminormPoint k K} {R : Subalgebra k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K}
    (hw : w.HasCenterOn R) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (hF : HasCoeffsIn R F) : IsBoundedOnPolydisc w ρ F 1 := by
  refine ⟨fun d => hw.1 (hF d), fun d => ?_⟩
  have h1 : radiusPow ρ d ≤ 1 := by
    have := radiusPow_mono (ρ := fun _ => (1 : ℝ)) hρ d
    rwa [radiusPow_one] at this
  have h2 := (hw.2 _ (hF d)).1
  calc w.v (coeff d F) * radiusPow ρ d ≤ 1 * 1 :=
        mul_le_mul h2 h1 (radiusPow_nonneg (fun i => (hρ i).1) d) zero_le_one
    _ = 1 := one_mul 1

theorem gaussNorm_le_iff_isBoundedOnPolydisc {w : SeminormPoint k K} {F : MvPowerSeries σ K} {s t : ℝ} (hF : IsBoundedOnPolydisc w (fun _ => 1) F s) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F ≤ t ↔ IsBoundedOnPolydisc w (fun _ => 1) F t := by
  have hb : BddAbove (Set.range fun d => w.v (coeff d F)) := by
    refine ⟨s, ?_⟩
    rintro _ ⟨d, rfl⟩
    have := hF.2 d
    rwa [radiusPow_one, mul_one] at this
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  rw [ciSup_le_iff hb]
  unfold IsBoundedOnPolydisc
  simp only [radiusPow_one, mul_one]
  exact ⟨fun h => ⟨hF.1, h⟩, fun h => h.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules

end BoundedOnPolydisc
