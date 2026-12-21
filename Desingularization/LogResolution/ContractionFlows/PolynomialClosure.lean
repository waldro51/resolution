module

public import Desingularization.LogResolution.ContractionFlows.RootProductCoeffBound
public import Desingularization.CompleteValuedFields.NewtonConvergence

@[expose] public section

section Rescale

open MvPowerSeries Filter Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {Q : Type u} [NormedField Q] {j : ℕ}

noncomputable def rescale (π : Q) (f : MvPowerSeries (Fin j) Q) : MvPowerSeries (Fin j) Q :=
  fun I => coeff I f * π ^ I.degree

lemma coeff_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (I : Fin j →₀ ℕ) :
    coeff I (rescale π f) = coeff I f * π ^ I.degree := rfl

lemma monomialEval_mul_left (π : Q) (y : Fin j → Q) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => π * y m) I = π ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

lemma evalTsum_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (y : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum y (rescale π f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => π * y m) f := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, coeff_rescale, monomialEval_mul_left]
  exact tsum_congr fun I => by ring

lemma formalPartialDeriv_rescale (π : Q) (f : MvPowerSeries (Fin j) Q) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (rescale π f) = π • rescale π (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext I
  rw [coeff_smul, coeff_rescale, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_rescale, map_add,
    Finsupp.degree_single, pow_succ]
  ring

variable [IsUltrametricDist Q]

lemma isRestricted_rescale_of_norm_lt_one {π : Q} (hπ : ‖π‖ < 1) {f : MvPowerSeries (Fin j) Q} {B : ℝ}
    (hB : ∀ I, ‖coeff I f‖ ≤ B) : Desingularization.NonarchimedeanAnalysis.IsRestricted (rescale π f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (|B| + 1) by positivity) hπ
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset fun I hI => ?_
  simp only [Set.mem_setOf_eq, coeff_rescale, norm_mul, norm_pow] at hI ⊢
  by_contra hlt; push_neg at hlt
  have h1 : ‖π‖ ^ I.degree ≤ ‖π‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hπ.le hlt.le
  have h2 : ‖coeff I f‖ * ‖π‖ ^ I.degree ≤ (|B| + 1) * ‖π‖ ^ N :=
    mul_le_mul ((hB I).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) h1
      (by positivity) (by positivity)
  have h3 : (|B| + 1) * ‖π‖ ^ N < ε := by
    rw [lt_div_iff₀ (by positivity)] at hN; linarith
  linarith

lemma norm_coeff_rescale_le {π : Q} (hπ : ‖π‖ ≤ 1) {f : MvPowerSeries (Fin j) Q} {B : ℝ}
    (hB : ∀ I, ‖coeff I f‖ ≤ B) (I : Fin j →₀ ℕ) : ‖coeff I (rescale π f)‖ ≤ B := by
  rw [coeff_rescale, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ)).trans (hB I)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

def boundedSubring (j : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Subring (MvPowerSeries (Fin j) Q) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
  one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  neg_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg

noncomputable def evalRingHom (z : Fin j → Q) (hz : ∀ m, ‖z m‖ < 1) : boundedSubring j Q →+* Q where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum z f.1
  map_one' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
  map_mul' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz f.2 g.2
  map_zero' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
  map_add' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz f.2 g.2

lemma evalTsum_det {n : Type*} [Fintype n] [DecidableEq n] (z : Fin j → Q) (hz : ∀ m, ‖z m‖ < 1)
    (A : Matrix n n (MvPowerSeries (Fin j) Q)) (hA : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a b)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z A.det = (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.evalTsum z (A a b)).det := by
  let A' : Matrix n n (boundedSubring j Q) := Matrix.of fun a b => ⟨A a b, hA a b⟩
  have h1 : A = A'.map (boundedSubring j Q).subtype := by ext a b; rfl
  have h2 : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.evalTsum z (A a b)) = A'.map (evalRingHom z hz) := by ext a b; rfl
  have h3 := RingHom.map_det (boundedSubring j Q).subtype A'
  have h4 := RingHom.map_det (evalRingHom z hz) A'
  rw [RingHom.mapMatrix_apply] at h3 h4
  rw [h2, ← h4, h1, ← h3]; rfl

lemma norm_evalTsum_eq_norm_constantCoeff {g : MvPowerSeries (Fin j) Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm g) (z : Fin j → Q)
    (hz : ∀ m, ‖z m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ = ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨_, hg.2⟩
  have hc : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  set g' := g - C (constantCoeff g) with hg'
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff g‖ 1 g' := by
    intro J
    by_cases hJ : J = 0
    · subst hJ; simp only [hg', map_sub, coeff_zero_eq_constantCoeff, constantCoeff_C, sub_self,
        norm_zero]
      exact mul_nonneg hc.le (pow_nonneg hρ0 _)
    · have : J.degree ≠ 0 := fun h0 => hJ ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one, hg', map_sub, coeff_C, if_neg hJ,
        sub_zero]
      exact hg.2 J
  have htail : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g'‖ < ‖constantCoeff g‖ :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ hc.le hfil).trans_lt (by rw [pow_one]; exact mul_lt_of_lt_one_right hc hρ1)
  have hsplit : Desingularization.NonarchimedeanAnalysis.evalTsum z g = constantCoeff g + Desingularization.NonarchimedeanAnalysis.evalTsum z g' := by
    rw [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  rw [hsplit, add_comm]
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail.ne).trans (max_eq_right htail.le)

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end Rescale

section ZeroInClosedSubring

open MvPowerSeries Filter Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
open Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}
variable {F : Fin j → MvPowerSeries (Fin j) P} {M c : ℝ}

theorem exists_valueVectorAt_eq_zero_mem_of_isClosed (h : Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.NewtonHypotheses F M c) (S : Set P) (hS : IsClosed S)
    (hstep : ∀ a : Fin j → P, (∀ m, ‖a m‖ ≤ 1) → (∀ m, a m ∈ S) → ∀ m, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F a m ∈ S)
    (a0 : Fin j → P) (ha0 : ∀ m, ‖a0 m‖ ≤ 1)
    (ha0S : ∀ m, a0 m ∈ S) {η : ℝ} (hη0 : 0 ≤ η) (hval : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F a0 i‖ ≤ η)
    (hLη : M ^ j / c * η ≤ 1) (hq : M * (M ^ j / c) ^ 2 * η ≤ 1 / 2) :
    ∃ b : Fin j → P, (∀ m, ‖b m‖ ≤ 1) ∧ (∀ m, b m ∈ S) ∧ Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b = 0 ∧
      ∀ m, ‖b m - a0 m‖ ≤ M ^ j / c * η := by
  set L := M ^ j / c with hLdef
  have hL0 : 0 ≤ L := div_nonneg (pow_nonneg (zero_le_one.trans h.M1) _) h.c0.le
  let s : ℕ → Fin j → P := fun n => (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F)^[n] a0
  have hs : ∀ n, s (n + 1) = Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, (∀ m, ‖s n m‖ ≤ 1) ∧ (∀ m, s n m ∈ S) ∧
      (∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ ≤ η * (1 / 2) ^ n) ∧ (∀ m, ‖s n m - a0 m‖ ≤ L * η) ∧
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
      have hv : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s (n + 1)) i‖ ≤ η * (1 / 2) ^ (n + 1) := by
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
      · intro m; rw [hs]; exact hstep (s n) h1 h2 m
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
    calc ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b i‖ = ‖(Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b i - Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i) + Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ := by ring_nf
      _ ≤ ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F b i - Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ + ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F (s n) i‖ := norm_add_le _ _
      _ ≤ M * ∑ m, ‖b m - s n m‖ + η * (1 / 2) ^ n := add_le_add lip ((inv n).2.2.1 i)
  · exact le_of_tendsto' (((hb m).sub_const (a0 m)).norm) fun n => (inv n).2.2.2.1 m

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end ZeroInClosedSubring

section NewtonStep

open MvPowerSeries Filter Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem evalTsum_mem_subring (S : Subring P) (hS : IsClosed (S : Set P)) {F : MvPowerSeries (Fin j) P}
    (hF : Desingularization.NonarchimedeanAnalysis.IsRestricted F) (hFS : ∀ I, coeff I F ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum a F ∈ S := by
  have hs := (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.summable_coeff_mul_monomialEval hF a ha).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hFS I) ?_
  unfold Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.monomialEval Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (haS m) _

theorem det_mem_subring {n : Type*} [Fintype n] [DecidableEq n] (S : Subring P) (A : Matrix n n P)
    (h : ∀ i k, A i k ∈ S) : A.det ∈ S := by
  let A' : Matrix n n S := Matrix.of fun i k => ⟨A i k, h i k⟩
  have : A = A'.map S.subtype := by ext i k; rfl
  have h2 := RingHom.map_det S.subtype A'
  rw [RingHom.mapMatrix_apply] at h2
  rw [this, ← h2]
  exact (A'.det).2

theorem inv_mem_of_norm_sub_lt (S : Subring P) (hS : IsClosed (S : Set P)) {c₀ d : P} (hc : c₀⁻¹ ∈ S)
    (hd : d ∈ S) (hdc : ‖d - c₀‖ < ‖c₀‖) : d⁻¹ ∈ S := by
  have hc0 : c₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hdc; exact (norm_nonneg _).not_gt hdc
  set w := 1 - c₀⁻¹ * d with hw
  have hwS : w ∈ S := S.sub_mem S.one_mem (S.mul_mem hc hd)
  have hw1 : ‖w‖ < 1 := by
    have : w = c₀⁻¹ * (c₀ - d) := by rw [hw]; field_simp
    rw [this, norm_mul, norm_inv, norm_sub_rev, inv_mul_lt_one₀ (norm_pos_iff.2 hc0)]
    exact hdc
  have hsum := hasSum_geometric_of_norm_lt_one hw1
  have hmem : (1 - w)⁻¹ ∈ S := hS.mem_of_tendsto hsum
    (Filter.Eventually.of_forall fun s => S.sum_mem fun n _ => S.pow_mem hwS n)
  have e : d⁻¹ = (1 - w)⁻¹ * c₀⁻¹ := by
    rw [hw, sub_sub_cancel, mul_inv, inv_inv]; field_simp
  rw [e]; exact S.mul_mem hmem hc

theorem newtonStep_mem_subring (S : Subring P) (hS : IsClosed (S : Set P))
    {F : Fin j → MvPowerSeries (Fin j) P} (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i))
    (hFS : ∀ i I, coeff I (F i) ∈ S) (a : Fin j → P) (ha : ∀ m, ‖a m‖ ≤ 1)
    (haS : ∀ m, a m ∈ S) (hdet : (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det⁻¹ ∈ S) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F a m ∈ S := by
  have hJ : ∀ i k, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a i k ∈ S := fun i k =>
    evalTsum_mem_subring S hS (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.isRestricted_formalPartialDeriv (hF i) k)
      (fun I => by rw [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.coeff_formalPartialDeriv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
  have hV : ∀ i, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F a i ∈ S := fun i => evalTsum_mem_subring S hS (hF i) (hFS i) a ha haS
  have hI : ∀ i k, (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a)⁻¹ i k ∈ S := by
    intro i k
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine S.mul_mem hdet ?_
    rw [Matrix.adjugate_apply]
    apply det_mem_subring
    intro x y
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · exact hJ _ _
  simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep, Pi.sub_apply]
  refine S.sub_mem (haS m) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact S.sum_mem fun k _ => S.mul_mem (hI m k) (hV k)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

lemma norm_evalTsum_sub_constantCoeff_lt {g : MvPowerSeries (Fin j) Q} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm g) (z : Fin j → Q)
    (hz : ∀ m, ‖z m‖ < 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g - constantCoeff g‖ < ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨_, hg.2⟩
  have hc : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  set g' := g - C (constantCoeff g) with hg'
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff g‖ 1 g' := by
    intro J
    by_cases hJ : J = 0
    · subst hJ; simp only [hg', map_sub, coeff_zero_eq_constantCoeff, constantCoeff_C, sub_self,
        norm_zero]
      exact mul_nonneg hc.le (pow_nonneg hρ0 _)
    · have : J.degree ≠ 0 := fun h0 => hJ ((Finsupp.degree_eq_zero_iff _).1 h0)
      rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one, hg', map_sub, coeff_C, if_neg hJ,
        sub_zero]
      exact hg.2 J
  have htail : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g'‖ < ‖constantCoeff g‖ :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ hc.le hfil).trans_lt
      (by rw [pow_one]; exact mul_lt_of_lt_one_right hc hρ1)
  rwa [hg', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C] at htail

lemma evalTsum_smul (c : Q) (g : MvPowerSeries (Fin j) Q) (a : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (c • g) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, coeff_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma formalPartialDeriv_C (m : Fin j) (c : Q) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (C c : MvPowerSeries (Fin j) Q) = 0 := by
  ext I; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have := congrArg (fun J => J m) h; simp at this

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end NewtonStep

section MultivariateHensel

open MvPowerSeries Filter Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

lemma formalPartialDeriv_sub {R : Type u} [NormedField R] {j : ℕ} (m : Fin j) (F G : MvPowerSeries (Fin j) R) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (F - G) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m F - Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m G := by
  ext I
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_sub, mul_sub]

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

lemma jacobianMatrixAt_rescale_sub_C (f : Fin j → MvPowerSeries (Fin j) Q) (y : Fin j → Q) (π : Q) (a : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt (fun i => rescale π (f i - C (y i))) a =
      π • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * a l) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)) := by
  ext i m
  simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [formalPartialDeriv_rescale, evalTsum_smul, evalTsum_rescale, formalPartialDeriv_sub, formalPartialDeriv_C, sub_zero]

theorem exists_evalTsum_eq_of_jacobian_hasConstantNorm (f : Fin j → MvPowerSeries (Fin j) Q) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ i I, ‖coeff I (f i)‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)) (S : Subring Q)
    (hS : IsClosed (S : Set Q)) (hfS : ∀ i I, coeff I (f i) ∈ S)
    (hc0S : (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f))⁻¹ ∈ S) {π : Q} (hπS : π ∈ S) (hπiS : π⁻¹ ∈ S)
    (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) {x y : Fin j → Q} (hxS : ∀ m, x m ∈ S) (hyS : ∀ m, y m ∈ S)
    (hx : ∀ m, ‖x m‖ ≤ ‖π‖) (hy : ∀ m, ‖y m‖ ≤ B) {η : ℝ} (hη0 : 0 ≤ η)
    (hval : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (f i) - y i‖ ≤ η)
    (h1 : B ^ j / (‖π‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖) * η ≤ 1)
    (h2 : B * (B ^ j / (‖π‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖)) ^ 2 * η ≤ 1 / 2) :
    ∃ z : Fin j → Q, (∀ m, z m ∈ S) ∧ (∀ m, ‖z m‖ ≤ ‖π‖) ∧ (∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (f i) = y i) ∧
      ∀ m, ‖z m - x m‖ ≤ ‖π‖ * (B ^ j / (‖π‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖) * η) := by
  classical
  set J := ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖ with hJdef
  have hJ0 : 0 < J := norm_pos_iff.2 hJ.1
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  set F : Fin j → MvPowerSeries (Fin j) Q := fun i => rescale π (f i - C (y i)) with hF
  have hcb : ∀ i I, ‖coeff I (f i - C (y i))‖ ≤ B := by
    intro i I
    rw [map_sub]
    refine (norm_sub_le_max _ _).trans (max_le (hB i I) ?_)
    rw [coeff_C]
    split_ifs
    · exact hy i
    · rw [norm_zero]; linarith
  have hbf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i) := fun i => ⟨B, hB i⟩
  have hpt : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ∀ m, ‖π * a m‖ < 1 := fun a ha m => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hπp.le (ha m)).trans_lt hπ1
  have hdet : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) →
      (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det = π ^ j * Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * a l) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
    intro a ha
    rw [hF, jacobianMatrixAt_rescale_sub_C, Matrix.det_smul, Fintype.card_fin, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian,
      evalTsum_det _ (hpt a ha) (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)) (fun i m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hbf i) m)]
    simp only [Matrix.of_apply]
  have hNH : Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.NewtonHypotheses F B (‖π‖ ^ j * J) := by
    refine ⟨fun i => isRestricted_rescale_of_norm_lt_one hπ1 (hcb i), hB1, fun i I => norm_coeff_rescale_le hπ1.le (hcb i) I,
      by positivity, fun a ha => ?_⟩
    rw [hdet a ha, norm_mul, norm_pow, norm_evalTsum_eq_norm_constantCoeff hJ _ (hpt a ha)]
  have hFS : ∀ i I, coeff I (F i) ∈ S := by
    intro i I
    rw [hF, coeff_rescale, map_sub, coeff_C]
    refine S.mul_mem (S.sub_mem (hfS i I) ?_) (S.pow_mem hπS _)
    split_ifs
    · exact hyS i
    · exact S.zero_mem
  have hstep : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → (∀ m, a m ∈ (S : Set Q)) →
      ∀ m, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F a m ∈ (S : Set Q) := by
    intro a ha haS m
    refine newtonStep_mem_subring S hS hNH.restr hFS a ha haS ?_ m
    have hdS : (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det ∈ S := det_mem_subring S _ fun i k =>
      evalTsum_mem_subring S hS (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.isRestricted_formalPartialDeriv (hNH.restr i) k)
        (fun I => by rw [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.coeff_formalPartialDeriv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
    set e := Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * a l) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) with he
    have heS : e ∈ S := by
      have : e = (π⁻¹) ^ j * (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det := by
        rw [hdet a ha, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ0, one_pow, one_mul]
      rw [this]
      exact S.mul_mem (S.pow_mem hπiS _) hdS
    have heinv : e⁻¹ ∈ S := inv_mem_of_norm_sub_lt S hS hc0S heS (norm_evalTsum_sub_constantCoeff_lt hJ _ (hpt a ha))
    rw [hdet a ha, mul_inv, ← inv_pow]
    exact S.mul_mem (S.pow_mem hπiS _) heinv
  set a0 : Fin j → Q := fun m => π⁻¹ * x m with ha0
  have ha0n : ∀ m, ‖a0 m‖ ≤ 1 := fun m => by
    rw [ha0, norm_mul, norm_inv, inv_mul_le_one₀ hπp]
    exact hx m
  have ha0S : ∀ m, a0 m ∈ (S : Set Q) := fun m => S.mul_mem hπiS (hxS m)
  have hpa0 : (fun l => π * a0 l) = x := by
    funext l
    rw [ha0, ← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
  have hxl : ∀ m, ‖x m‖ < 1 := fun m => (hx m).trans_lt hπ1
  have hvalF : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F a0 i‖ ≤ η := by
    intro i
    simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt, hF, evalTsum_rescale, hpa0]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hxl (hbf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    exact hval i
  obtain ⟨b, hb1, hbS, hbv, hbd⟩ := exists_valueVectorAt_eq_zero_mem_of_isClosed hNH (S : Set Q) hS hstep a0 ha0n ha0S hη0 hvalF h1 h2
  refine ⟨fun m => π * b m, fun m => S.mul_mem hπS (hbS m), fun m => ?_, fun i => ?_, fun m => ?_⟩
  · rw [norm_mul]
    exact mul_le_of_le_one_right hπp.le (hb1 m)
  · have := congrFun hbv i
    simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt, hF, evalTsum_rescale, Pi.zero_apply] at this
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub (hpt b hb1) (hbf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_eq_zero] at this
    exact this
  · have e : π * b m - x m = π * (b m - a0 m) := by
      rw [mul_sub, ha0, ← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd m) hπp.le

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end MultivariateHensel

section GaussNorm

open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
variable (ι : P →+* Q)

def IsGaussPoint (T : Q) : Prop := ∀ c : P, ‖c‖ ≤ 1 → ‖T - ι c‖ = 1

noncomputable def gaussNorm (W : P[X]) : ℝ :=
  (Finset.range (W.natDegree + 1)).sup' (by simp) fun n => ‖W.coeff n‖

lemma norm_coeff_le_gaussNorm (W : P[X]) (n : ℕ) : ‖W.coeff n‖ ≤ gaussNorm W := by
  by_cases hn : n ≤ W.natDegree
  · exact Finset.le_sup' (fun n => ‖W.coeff n‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn), norm_zero]
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun n => ‖W.coeff n‖) (Finset.mem_range.2 (Nat.succ_pos _)))

lemma gaussNorm_nonneg (W : P[X]) : 0 ≤ gaussNorm W := (norm_nonneg _).trans (norm_coeff_le_gaussNorm W 0)

lemma exists_norm_coeff_eq_gaussNorm (W : P[X]) : ∃ n, ‖W.coeff n‖ = gaussNorm W := by
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (W.natDegree + 1)) (by simp)
    fun n => ‖W.coeff n‖
  exact ⟨n, hn.symm⟩

lemma gaussNorm_le {W : P[X]} {B : ℝ} (h : ∀ n, ‖W.coeff n‖ ≤ B) : gaussNorm W ≤ B := by
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gaussNorm W
  rw [← hn]
  exact h n

variable {ι}

lemma norm_eval₂_le_pow_mul_gaussNorm (hι : ∀ x, ‖ι x‖ = ‖x‖) (W : P[X]) {t : Q} {R : ℝ} (hR : 1 ≤ R) (ht : ‖t‖ ≤ R) :
    ‖W.eval₂ ι t‖ ≤ R ^ W.natDegree * gaussNorm W := by
  rw [eval₂_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans hR) _) (gaussNorm_nonneg W))
  intro n hn
  rw [norm_mul, hι, norm_pow, mul_comm]
  have hn' : n ≤ W.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) ht n).trans (pow_le_pow_right₀ hR hn'))
    (norm_coeff_le_gaussNorm W n) (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)

lemma gaussNorm_mul_pow_natDegree_le_norm_eval₂ [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} {s : ℝ} (hs : 0 < s)
    (W : P[X]) (hW : ∀ z ∈ W.roots, s * max 1 ‖z‖ ≤ ‖t - ι z‖) :
    gaussNorm W * s ^ W.natDegree ≤ ‖W.eval₂ ι t‖ := by
  obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gaussNorm W
  rw [← hn]
  exact norm_coeff_mul_pow_natDegree_le_norm_eval₂ ι hs W hW hι n

lemma IsGaussPoint.norm_sub_eq_max (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (z : P) :
    ‖T - ι z‖ = max 1 ‖z‖ := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [hT z hz, max_eq_left hz]
  · have h1 : ‖T‖ = 1 := by simpa using hT 0 (by simp)
    rw [max_eq_right hz.le, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hι, h1]; exact hz.ne), norm_neg, hι, h1, max_eq_right hz.le]

lemma IsGaussPoint.norm_le_one (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) : ‖T‖ ≤ 1 := by
  simpa using (hT.norm_sub_eq_max hι 0).le

lemma IsGaussPoint.norm_eval₂_eq_gaussNorm [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) (W : P[X]) :
    ‖W.eval₂ ι T‖ = gaussNorm W := by
  refine le_antisymm ?_ ?_
  · simpa using norm_eval₂_le_pow_mul_gaussNorm hι W le_rfl (hT.norm_le_one hι)
  · simpa using gaussNorm_mul_pow_natDegree_le_norm_eval₂ hι one_pos W fun z _ => by rw [one_mul, hT.norm_sub_eq_max hι]

lemma eq_zero_of_gaussNorm_eq_zero {W : P[X]} (h : gaussNorm W = 0) : W = 0 := by
  ext n
  rw [coeff_zero, ← norm_le_zero_iff, ← h]
  exact norm_coeff_le_gaussNorm W n

lemma IsGaussPoint.eval₂_ne_zero [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {W : P[X]}
    (hW : W ≠ 0) : W.eval₂ ι T ≠ 0 := by
  intro h0
  apply hW
  apply eq_zero_of_gaussNorm_eq_zero
  rw [← hT.norm_eval₂_eq_gaussNorm hι, h0, norm_zero]

lemma IsGaussPoint.le_norm_add_mul_sub (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {c π : P} (hc : ‖c‖ ≤ 1)
    (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1) (z : P) :
    ‖π‖ * max 1 ‖z‖ ≤ ‖(ι c + ι π * T) - ι z‖ ∧ ‖z - c‖ ≤ ‖(ι c + ι π * T) - ι z‖ := by
  have e : (ι c + ι π * T) - ι z = ι π * (T - ι ((z - c) / π)) := by
    rw [map_div₀, map_sub, mul_sub, mul_div_cancel₀ _ ((map_ne_zero ι).2 hπ0)]; ring
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  have key : ‖(ι c + ι π * T) - ι z‖ = ‖π‖ * max 1 (‖z - c‖ / ‖π‖) := by
    rw [e, norm_mul, hι, hT.norm_sub_eq_max hι, norm_div]
  rw [key]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hπp.le
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [max_eq_left hz]; exact le_max_left _ _
    · have hzc : ‖z - c‖ = ‖z‖ := by
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact (hc.trans_lt hz).ne'), norm_neg, max_eq_left (hc.trans hz.le)]
      rw [max_eq_right hz.le, hzc]
      refine le_max_of_le_right ((le_div_iff₀ hπp).2 ?_)
      exact mul_le_of_le_one_right (norm_nonneg _) hπ1
  · rw [mul_max_of_nonneg _ _ hπp.le, mul_one, mul_div_cancel₀ _ hπp.ne']
    exact le_max_right _ _

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end GaussNorm

section PolynomialClosure

open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
variable (ι : P →+* Q)

noncomputable def polynomialClosure (t : Q) : Subring Q := ((Polynomial.eval₂RingHom ι t).range).topologicalClosure

lemma isClosed_polynomialClosure (t : Q) : IsClosed (polynomialClosure ι t : Set Q) := Subring.isClosed_topologicalClosure _

lemma eval₂_mem_polynomialClosure (t : Q) (W : P[X]) : W.eval₂ ι t ∈ polynomialClosure ι t :=
  Subring.le_topologicalClosure _ ⟨W, rfl⟩

lemma map_mem_polynomialClosure (t : Q) (c : P) : ι c ∈ polynomialClosure ι t := by
  simpa using eval₂_mem_polynomialClosure ι t (C c)

lemma exists_norm_sub_eval₂_lt_of_mem_polynomialClosure {t y : Q} (hy : y ∈ polynomialClosure ι t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : P[X], ‖y - W.eval₂ ι t‖ < δ := by
  have hcl : y ∈ closure (((Polynomial.eval₂RingHom ι t).range : Subring Q) : Set Q) := hy
  obtain ⟨w, ⟨W, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  refine ⟨W, ?_⟩
  rw [← dist_eq_norm]
  exact hw

variable [CompleteSpace Q]

lemma inv_mem_polynomialClosure_of_norm_sub_one_lt {t u : Q} (hu : u ∈ polynomialClosure ι t) (h1 : ‖u - 1‖ < 1) : u⁻¹ ∈ polynomialClosure ι t :=
  inv_mem_of_norm_sub_lt (polynomialClosure ι t) (isClosed_polynomialClosure ι t) (c₀ := 1) (by rw [inv_one]; exact (polynomialClosure ι t).one_mem) hu
    (by rwa [norm_one])

lemma inv_prod_mem_polynomialClosure (hι : ∀ x, ‖ι x‖ = ‖x‖) {t : Q} (α β : P → P)
    (s : Multiset P) (hs : ∀ z ∈ s, α z ≠ 0 ∧ ‖β z‖ * ‖t‖ < ‖α z‖) :
    (s.map fun z => ι (α z) + ι (β z) * t).prod⁻¹ ∈ polynomialClosure ι t := by
  induction s using Multiset.induction_on with
  | empty => simpa using (baseSubalgebra ι t).one_mem
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_inv]
    refine (polynomialClosure ι t).mul_mem ?_ (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    obtain ⟨hα, hβ⟩ := hs z (Multiset.mem_cons_self z s)
    set u := 1 + ι (β z / α z) * t with hu
    have e : ι (α z) + ι (β z) * t = ι (α z) * u := by
      rw [hu, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hα]
    have huA : u ∈ polynomialClosure ι t := (polynomialClosure ι t).add_mem (polynomialClosure ι t).one_mem
      ((polynomialClosure ι t).mul_mem (map_mem_polynomialClosure ι t _) (by simpa using eval₂_mem_polynomialClosure ι t X))
    have hu1 : ‖u - 1‖ < 1 := by
      rw [hu, add_sub_cancel_left, norm_mul, hι, norm_div]
      rw [div_mul_eq_mul_div, div_lt_one (norm_pos_iff.2 hα)]
      exact hβ
    rw [e, mul_inv, ← map_inv₀]
    exact (polynomialClosure ι t).mul_mem (map_mem_polynomialClosure ι t _) (inv_mem_polynomialClosure_of_norm_sub_one_lt ι huA hu1)

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [NormedField Q]
  [IsUltrametricDist Q] {ι : P →+* Q}

lemma gaussNorm_le_gaussNorm_add_mul_of_monic {G Q' W : P[X]} (hQm : Q'.Monic) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hQc : ∀ n < Q'.natDegree, ‖Q'.coeff n‖ ≤ θ) (hG : G.natDegree < Q'.natDegree) :
    gaussNorm G ≤ gaussNorm (G + Q' * W) := by
  set d := Q'.natDegree
  rcases le_or_gt (gaussNorm W) (gaussNorm G) with hWG | hWG
  · obtain ⟨i, hi⟩ := exists_norm_coeff_eq_gaussNorm G
    rcases eq_or_lt_of_le (gaussNorm_nonneg G) with h0 | hpos
    · rw [← h0]; exact gaussNorm_nonneg _
    have hid : i < d := by
      by_contra hc; push_neg at hc
      rw [coeff_eq_zero_of_natDegree_lt (hG.trans_le hc), norm_zero] at hi; linarith
    have hsmall : ‖(Q' * W).coeff i‖ ≤ θ * gaussNorm G := by
      rw [coeff_mul]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro x hx
      rw [norm_mul]
      have hx1 : x.1 ≤ i := by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; omega
      exact mul_le_mul (hQc _ (lt_of_le_of_lt hx1 hid)) ((norm_coeff_le_gaussNorm W _).trans hWG) (norm_nonneg _) hθ0
    have hlt : ‖(Q' * W).coeff i‖ < ‖G.coeff i‖ := by
      rw [hi]; exact hsmall.trans_lt (mul_lt_of_lt_one_left hpos hθ)
    rw [← hi]
    refine le_of_eq_of_le ?_ (norm_coeff_le_gaussNorm _ i)
    rw [coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  · obtain ⟨n, hn⟩ := exists_norm_coeff_eq_gaussNorm W
    have hWpos : 0 < gaussNorm W := (gaussNorm_nonneg G).trans_lt hWG
    have hterm : ‖(Q' * W).coeff (d + n) - W.coeff n‖ ≤ θ * gaussNorm W := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (d, n).1 + (d, n).2 = d + n)),
        hQm.coeff_natDegree, one_mul, add_sub_cancel_left]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro x hx
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [norm_mul]
      rcases lt_trichotomy x.1 d with h | h | h
      · exact mul_le_mul (hQc _ h) (norm_coeff_le_gaussNorm W _) (norm_nonneg _) hθ0
      · exfalso; apply hne; ext
        · exact h
        · simp only; omega
      · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero, zero_mul]; positivity
    have hbig : ‖(Q' * W).coeff (d + n)‖ = gaussNorm W := by
      have hlt : ‖(Q' * W).coeff (d + n) - W.coeff n‖ < ‖W.coeff n‖ := by
        rw [hn]; exact hterm.trans_lt (mul_lt_of_lt_one_left hWpos hθ)
      have e : (Q' * W).coeff (d + n) = ((Q' * W).coeff (d + n) - W.coeff n) + W.coeff n := by ring
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, hn]
    have hG0 : G.coeff (d + n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine hWG.le.trans (le_of_eq_of_le ?_ (norm_coeff_le_gaussNorm _ (d + n)))
    rw [coeff_add, hG0, zero_add, hbig]

lemma gaussNorm_eq_one_of_monic_of_norm_coeff_le {Q' : P[X]} (hQm : Q'.Monic) {θ : ℝ} (hθ : θ < 1)
    (hQc : ∀ n < Q'.natDegree, ‖Q'.coeff n‖ ≤ θ) : gaussNorm Q' = 1 := by
  refine le_antisymm (gaussNorm_le fun n => ?_) ?_
  · rcases lt_trichotomy n Q'.natDegree with h | h | h
    · exact (hQc n h).trans hθ.le
    · rw [h, hQm.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  · have hle := norm_coeff_le_gaussNorm Q' Q'.natDegree
    rwa [hQm.coeff_natDegree, norm_one] at hle

variable [CompleteSpace Q]

theorem gaussNorm_le_norm_div_add_of_mem_polynomialClosure (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {G Q' : P[X]} (hQm : Q'.Monic)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hQc : ∀ n < Q'.natDegree, ‖Q'.coeff n‖ ≤ θ)
    (hG : G.natDegree < Q'.natDegree) {y : Q} (hy : y ∈ polynomialClosure ι T) :
    gaussNorm G ≤ ‖G.eval₂ ι T / Q'.eval₂ ι T + y‖ := by
  rcases eq_or_lt_of_le (gaussNorm_nonneg G) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  obtain ⟨W, hW⟩ := exists_norm_sub_eval₂_lt_of_mem_polynomialClosure ι hy hpos
  have hQ1 : ‖Q'.eval₂ ι T‖ = 1 := by rw [hT.norm_eval₂_eq_gaussNorm hι, gaussNorm_eq_one_of_monic_of_norm_coeff_le hQm hθ hQc]
  have hQ0 : Q'.eval₂ ι T ≠ 0 := by
    intro h; rw [h, norm_zero] at hQ1; exact zero_ne_one hQ1
  have h1 : gaussNorm G ≤ ‖G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T‖ := by
    have e : G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T = (G + Q' * W).eval₂ ι T / Q'.eval₂ ι T := by
      rw [eval₂_add, eval₂_mul]; field_simp
    rw [e, norm_div, hQ1, div_one, hT.norm_eval₂_eq_gaussNorm hι]
    exact gaussNorm_le_gaussNorm_add_mul_of_monic hQm hθ0 hθ hQc hG
  have e2 : G.eval₂ ι T / Q'.eval₂ ι T + y =
      (G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T) + (y - W.eval₂ ι T) := by ring
  have hlt : ‖y - W.eval₂ ι T‖ < ‖G.eval₂ ι T / Q'.eval₂ ι T + W.eval₂ ι T‖ := hW.trans_le h1
  rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  exact h1

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end PolynomialClosure
