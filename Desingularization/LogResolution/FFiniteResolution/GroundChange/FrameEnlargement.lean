module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.IdempotentPIndepValues

@[expose] public section

section RestrictedMultipliersSpan

open MvPowerSeries
open scoped Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma bddAbove_norm_coeff_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    BddAbove (Set.range fun I => ‖coeff I f‖) := by
  obtain ⟨A, -, hA⟩ := exists_pos_norm_le_of_tendsToZeroCofinite (P := E) (t := fun I => coeff I f) hf
  exact ⟨A, by rintro _ ⟨I, rfl⟩; exact hA I⟩

lemma norm_coeff_le_supNorm {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (I : σ →₀ ℕ) : ‖coeff I f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  le_ciSup (bddAbove_norm_coeff_of_isRestricted hf) I

lemma supNorm_nonneg (f : MvPowerSeries σ E) : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma supNorm_le_of_forall_norm_coeff_le {f : MvPowerSeries σ E} {c : ℝ} (h : ∀ I, ‖coeff I f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ c :=
  ciSup_le h

lemma eq_zero_of_supNorm_eq_zero {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f = 0) : f = 0 := by
  ext I
  have := norm_coeff_le_supNorm hf I
  rw [h] at this
  simpa using norm_le_zero_iff.1 this

lemma supNorm_add_le {f g : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f + g) ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm f) (Desingularization.NonarchimedeanAnalysis.supNorm g) :=
  supNorm_le_of_forall_norm_coeff_le fun I => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_coeff_le_supNorm hf I) (norm_coeff_le_supNorm hg I))

lemma supNorm_neg (f : MvPowerSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm (-f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp

lemma supNorm_sub_le {f g : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f - g) ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm f) (Desingularization.NonarchimedeanAnalysis.supNorm g) := by
  rw [sub_eq_add_neg]
  have := supNorm_add_le hf (isRestricted_neg hg)
  rwa [supNorm_neg] at this

lemma supNorm_mul_le {f g : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f * g) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * Desingularization.NonarchimedeanAnalysis.supNorm g := by
  classical
  exact supNorm_le_of_forall_norm_coeff_le fun I => by
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun p _ => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_coeff_le_supNorm hf _) (norm_coeff_le_supNorm hg _) (norm_nonneg _) (supNorm_nonneg f)

lemma isRestricted_one : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 : MvPowerSeries σ E) := by
  have := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) (1 : E); rwa [map_one] at this

lemma isRestricted_pow {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isRestricted_one
  | succ n ih => rw [pow_succ]; exact isRestricted_mul ih hf

lemma supNorm_pow_succ_le {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hf1 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ (n + 1)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ (Desingularization.NonarchimedeanAnalysis.supNorm f)]
    exact (supNorm_mul_le (isRestricted_pow hf _) hf).trans
      (mul_le_mul_of_nonneg_right ih (supNorm_nonneg f))

lemma tendsToZeroCofinite_of_norm_le_geometric {ι : Type*} {t : ℕ → E} {K : ℝ} (hK0 : 0 ≤ K) (h : ∀ n, ‖t n‖ ≤ K * (1 / 2) ^ n) : TendsToZeroCofinite t := by
  intro δ hδ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, K * (1 / 2) ^ N < δ := by
    rcases le_or_gt K 0 with hK | hK
    · exact ⟨0, by nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) 0]⟩
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK) (by norm_num : (1:ℝ) / 2 < 1)
      exact ⟨N, by rwa [lt_div_iff₀ hK, mul_comm] at hN⟩
  refine (Finset.range N).finite_toSet.subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  push Not at hc
  have : K * (1 / 2) ^ n ≤ K * (1 / 2) ^ N :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc) hK0
  linarith [h n]

end

section
variable {r : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

def MemSpanRestrictedMultipliers {n : ℕ} (g : Fin n → MvPowerSeries (Fin r) E) (G : MvPowerSeries (Fin r) E) : Prop :=
  ∃ q : Fin n → MvPowerSeries (Fin r) E, (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧ G = ∑ i, q i * g i

variable {n : ℕ} {g : Fin n → MvPowerSeries (Fin r) E}

lemma memSpanRestrictedMultipliers_zero : MemSpanRestrictedMultipliers g 0 := ⟨fun _ => 0, fun _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, by simp⟩

lemma memSpanRestrictedMultipliers_add {A B : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) (hB : MemSpanRestrictedMultipliers g B) : MemSpanRestrictedMultipliers g (A + B) := by
  obtain ⟨q, hq, rfl⟩ := hA
  obtain ⟨q', hq', rfl⟩ := hB
  exact ⟨q + q', fun i => isRestricted_add (hq i) (hq' i), by simp [add_mul, Finset.sum_add_distrib]⟩

lemma memSpanRestrictedMultipliers_mul {A : MvPowerSeries (Fin r) E} (c : MvPowerSeries (Fin r) E) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hA : MemSpanRestrictedMultipliers g A) :
    MemSpanRestrictedMultipliers g (c * A) := by
  obtain ⟨q, hq, rfl⟩ := hA
  exact ⟨fun i => c * q i, fun i => isRestricted_mul hc (hq i), by simp [Finset.mul_sum, mul_assoc]⟩

lemma memSpanRestrictedMultipliers_neg {A : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) : MemSpanRestrictedMultipliers g (-A) := by
  have := memSpanRestrictedMultipliers_mul (-1) (isRestricted_neg isRestricted_one) hA
  rwa [neg_one_mul] at this

lemma memSpanRestrictedMultipliers_sub {A B : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) (hB : MemSpanRestrictedMultipliers g B) : MemSpanRestrictedMultipliers g (A - B) := by
  rw [sub_eq_add_neg]; exact memSpanRestrictedMultipliers_add hA (memSpanRestrictedMultipliers_neg hB)

lemma memSpanRestrictedMultipliers_sum {ι : Type*} (s : Finset ι) (A : ι → MvPowerSeries (Fin r) E) (h : ∀ i ∈ s, MemSpanRestrictedMultipliers g (A i)) :
    MemSpanRestrictedMultipliers g (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memSpanRestrictedMultipliers_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memSpanRestrictedMultipliers_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma memSpanRestrictedMultipliers_generator (i : Fin n) : MemSpanRestrictedMultipliers g (g i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · simp only [hj, if_true]; exact isRestricted_one
    · simp only [hj, if_false]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero
  · simp

lemma isRestricted_of_memSpanRestrictedMultipliers (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (g i)) {A : MvPowerSeries (Fin r) E} (hA : MemSpanRestrictedMultipliers g A) : Desingularization.NonarchimedeanAnalysis.IsRestricted A := by
  obtain ⟨q, hq, rfl⟩ := hA
  exact isRestricted_sum (σ := Fin r) Finset.univ _ fun i _ => isRestricted_mul (hq i) (hg i)

theorem memSpanRestrictedMultipliers_of_forall_supNorm_sub_le [CompleteSpace E] (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (g i)) {G : MvPowerSeries (Fin r) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (happ : ∀ δ : ℝ, 0 < δ → ∃ A, MemSpanRestrictedMultipliers g A ∧ Desingularization.NonarchimedeanAnalysis.supNorm (G - A) ≤ δ) : MemSpanRestrictedMultipliers g G := by
  classical
  set M : Set (Fin 1 → MvPowerSeries (Fin r) E) := {x | MemSpanRestrictedMultipliers g (x 0)} with hMdef
  obtain ⟨t, g', hg'M, hrep⟩ := tateSubmoduleNormedGenerators E r 1 M
    (fun x hx i => by rw [Subsingleton.elim i 0]; exact isRestricted_of_memSpanRestrictedMultipliers hg hx)
    (by show MemSpanRestrictedMultipliers g 0; exact memSpanRestrictedMultipliers_zero)
    (fun x hx y hy => by show MemSpanRestrictedMultipliers g (x 0 + y 0); exact memSpanRestrictedMultipliers_add hx hy)
    (fun c hc x hx => by show MemSpanRestrictedMultipliers g (c * x 0); exact memSpanRestrictedMultipliers_mul c hc hx)
  choose A hA hAle using fun k : ℕ => happ ((1 / 2) ^ k) (by positivity)
  have hAr : ∀ k, Desingularization.NonarchimedeanAnalysis.IsRestricted (A k) := fun k => isRestricted_of_memSpanRestrictedMultipliers hg (hA k)
  set D : ℕ → MvPowerSeries (Fin r) E := fun k => A (k + 1) - A k with hD
  have hDg : ∀ k, MemSpanRestrictedMultipliers g (D k) := fun k => memSpanRestrictedMultipliers_sub (hA _) (hA _)
  have hDle : ∀ k, Desingularization.NonarchimedeanAnalysis.supNorm (D k) ≤ (1 / 2) ^ k := by
    intro k
    have : D k = (G - A k) - (G - A (k + 1)) := by simp [hD]
    rw [this]
    refine (supNorm_sub_le (isRestricted_sub hG (hAr k)) (isRestricted_sub hG (hAr (k + 1)))).trans (max_le (hAle k) ?_)
    exact (hAle (k + 1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hrepD := fun k => hrep (fun _ => D k) (hDg k)
  choose c hc hceq hcle using hrepD
  set h : Fin t → MvPowerSeries (Fin r) E := fun l => g' l 0 with hh
  have hhr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (h l) := fun l => isRestricted_of_memSpanRestrictedMultipliers hg (hg'M l)
  set c' : ℕ → Fin t → MvPowerSeries (Fin r) E := fun k l => if Desingularization.NonarchimedeanAnalysis.supNorm (h l) = 0 then 0 else c k l with hc'
  have hc'r : ∀ k l, Desingularization.NonarchimedeanAnalysis.IsRestricted (c' k l) := fun k l => by
    simp only [hc']; split_ifs
    · exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero
    · exact hc k l
  have hDeq : ∀ k, D k = ∑ l, c' k l * h l := by
    intro k
    have := congrFun (hceq k) 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hc', hh]
    split_ifs with h0
    · have h00 : g' l 0 = 0 := eq_zero_of_supNorm_eq_zero (hhr l) h0
      rw [h00, mul_zero, mul_zero]
    · rfl
  set K : Fin t → ℝ := fun l => if Desingularization.NonarchimedeanAnalysis.supNorm (h l) = 0 then 0 else (Desingularization.NonarchimedeanAnalysis.supNorm (h l))⁻¹ with hK
  have hK0 : ∀ l, 0 ≤ K l := fun l => by
    simp only [hK]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (supNorm_nonneg _)
  have hc'le : ∀ k l, Desingularization.NonarchimedeanAnalysis.supNorm (c' k l) ≤ K l * (1 / 2) ^ k := by
    intro k l
    simp only [hc', hK]
    split_ifs with h0
    · rw [zero_mul]; exact le_of_eq (by unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp)
    · have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm (h l) := lt_of_le_of_ne (supNorm_nonneg _) (Ne.symm h0)
      have h1 := hcle k l 0
      rw [ciSup_const] at h1
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact h1.trans (hDle k)
  have hnull : ∀ l J, TendsToZeroCofinite fun k => coeff J (c' k l) := fun l J =>
    tendsToZeroCofinite_of_norm_le_geometric (ι := ℕ) (hK0 l) fun k => (norm_coeff_le_supNorm (hc'r k l) J).trans (hc'le k l)
  set Cl : Fin t → MvPowerSeries (Fin r) E := fun l => fun J => ∑' k, coeff J (c' k l) with hCl
  have hCcoeff : ∀ l J, coeff J (Cl l) = ∑' k, coeff J (c' k l) := fun l J => rfl
  have hClr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (Cl l) := by
    intro l δ hδ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, K l * (1 / 2) ^ N < δ := by
      rcases le_or_gt (K l) 0 with hK0 | hK0
      · exact ⟨0, by nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) 0]⟩
      · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hK0) (by norm_num : (1:ℝ) / 2 < 1)
        exact ⟨N, by rwa [lt_div_iff₀ hK0, mul_comm] at hN⟩
    refine (Set.Finite.biUnion (Finset.range N).finite_toSet fun k _ => hc'r k l δ hδ).subset fun J hJ => ?_
    simp only [Set.mem_ofPred_eq] at hJ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio, exists_prop]
    by_contra hno
    push Not at hno
    have hall : ∀ k, ‖coeff J (c' k l)‖ ≤ max (K l * (1 / 2) ^ N)
        ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k => ‖coeff J (c' k l)‖) := by
      intro k
      by_cases hk : k < N
      · exact le_max_of_le_right (Finset.le_sup' (fun k => ‖coeff J (c' k l)‖) (by simp; omega))
      · push Not at hk
        refine le_max_of_le_left ((norm_coeff_le_supNorm (hc'r k l) J).trans ((hc'le k l).trans ?_))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (hK0 l)
    have hlt : max (K l * (1 / 2) ^ N) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun k => ‖coeff J (c' k l)‖) < δ := by
      refine max_lt hN ?_
      obtain ⟨k0, hk0, hk0eq⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (N + 1)).Nonempty)
        fun k => ‖coeff J (c' k l)‖
      rw [hk0eq]
      by_cases hk : k0 < N
      · exact hno k0 hk
      · push Not at hk
        refine lt_of_le_of_lt ((norm_coeff_le_supNorm (hc'r k0 l) J).trans ((hc'le k0 l).trans ?_)) hN
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (hK0 l)
    have := Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan.norm_tsum_le_of_norm_le (le_trans (norm_nonneg _) (hall 0)) hall
    rw [← hCcoeff] at this
    linarith
  have hid : G = A 0 + ∑ l, Cl l * h l := by
    ext J
    have hsumm : ∀ l (p : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)), Summable fun k => coeff p.1 (c' k l) * coeff p.2 (h l) :=
      fun l p => (summable_of_tendsToZeroCofinite (hnull l p.1)).mul_right _
    have h1 : coeff J (∑ l, Cl l * h l) = ∑' k, coeff J (D k) := by
      simp only [map_sum, coeff_mul, hCcoeff]
      simp_rw [← tsum_mul_right]
      rw [Finset.sum_congr rfl (fun l _ => (Summable.tsum_finsetSum (fun p _ => hsumm l p)).symm)]
      rw [← Summable.tsum_finsetSum (fun l _ => summable_sum fun p _ => hsumm l p)]
      refine tsum_congr fun k => ?_
      rw [hDeq k, map_sum]
      simp only [coeff_mul]
    have hDs : Summable fun k => coeff J (D k) :=
      summable_of_tendsToZeroCofinite (tendsToZeroCofinite_of_norm_le_geometric (ι := ℕ) (K := 1) zero_le_one fun k =>
        (norm_coeff_le_supNorm (isRestricted_sub (hAr (k+1)) (hAr k)) J).trans (by rw [one_mul]; exact hDle k))
    have hpart : ∀ N, ∑ k ∈ Finset.range N, coeff J (D k) = coeff J (A N) - coeff J (A 0) := by
      intro N
      simp only [hD, map_sub]
      exact Finset.sum_range_sub (fun k => coeff J (A k)) N
    have hlim : Filter.Tendsto (fun N => coeff J (A N) - coeff J (A 0)) Filter.atTop
        (𝓝 (coeff J G - coeff J (A 0))) := by
      refine Filter.Tendsto.sub_const ?_ _
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
      rw [← norm_neg, neg_sub, ← map_sub]
      exact (norm_coeff_le_supNorm (isRestricted_sub hG (hAr N)) J).trans (hAle N)
    have htend := hDs.hasSum.tendsto_sum_nat
    simp only [hpart] at htend
    have := tendsto_nhds_unique htend hlim
    rw [map_add, h1, this]
    ring
  rw [hid]
  refine memSpanRestrictedMultipliers_add (hA 0) (memSpanRestrictedMultipliers_sum _ _ fun l _ => memSpanRestrictedMultipliers_mul _ (hClr l) (hg'M l))

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end RestrictedMultipliersSpan

section FrameEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {σ τ : Type} {E : Type u} [CommRing E]

open Classical in
lemma coeff_rename_of_embedding (f : σ ↪ τ) (G : MvPowerSeries σ E) (K : τ →₀ ℕ) :
    coeff K (rename f G) =
      if ∀ t ∉ Set.range f, K t = 0 then coeff (Finsupp.comapDomain f K f.injective.injOn) G else 0 := by
  classical
  split_ifs with h
  · have hK : Finsupp.mapDomain f (Finsupp.comapDomain f K f.injective.injOn) = K := by
      apply Finsupp.mapDomain_comapDomain f f.injective
      intro t ht
      by_contra hn
      exact (Finsupp.mem_support_iff.1 ht) (h t hn)
    conv_lhs => rw [← hK]
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨I, rfl⟩
    apply h
    intro t ht
    exact Finsupp.mapDomain_of_notMem_range _ _ ht

end

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]

lemma evalFrame_eq_evalSeriesVia {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (G : MvPowerSeries (Fin m) E) :
    evalFrame ι x G = evalSeriesVia ι x G := by
  unfold evalFrame Desingularization.NonarchimedeanAnalysis.evalTsum evalSeriesVia monomialValue
  simp only [coeff_map]

lemma evalFrame_coe {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (Q : MvPolynomial (Fin m) E) :
    evalFrame ι x (Q : MvPowerSeries (Fin m) E) = MvPolynomial.eval₂ ι x Q := by
  rw [evalFrame_eq_evalSeriesVia, evalSeriesVia_coe]

lemma evalFrame_C {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (c : E) : evalFrame ι x (C c) = ι c := by
  rw [← MvPolynomial.coe_C, evalFrame_coe, MvPolynomial.eval₂_C]

lemma evalFrame_one {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) : evalFrame ι x 1 = 1 := by
  have := evalFrame_C ι x 1; rwa [map_one, map_one] at this

lemma evalFrame_X {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (l : Fin m) : evalFrame ι x (X l) = x l := by
  rw [← MvPolynomial.coe_X, evalFrame_coe, MvPolynomial.eval₂_X]

lemma isRestricted_X {m : ℕ} (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (X l : MvPowerSeries (Fin m) E) := by
  rw [← MvPolynomial.coe_X]; exact isRestricted_coe _

lemma evalFrame_rename {m m' : ℕ} (ι : E →+* Pf) (f : Fin m ↪ Fin m') (x : Fin m → Pf) (x' : Fin m' → Pf)
    (hx : ∀ l, x' (f l) = x l) (G : MvPowerSeries (Fin m) E) : evalFrame ι x' (rename f G) = evalFrame ι x G := by
  classical
  unfold evalFrame Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [← rename_map]
  symm
  rw [← (Finsupp.mapDomain_injective f.injective).tsum_eq
    (f := fun K => coeff K (rename f (map ι G)) * K.prod fun l e => x' l ^ e)]
  · congr 1
    funext I
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.embDomain_eq_mapDomain,
      Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
    simp only [hx]
  · intro K hK
    by_contra hn
    apply hK
    show coeff K (rename f (map ι G)) * _ = 0
    rw [coeff_rename_eq_zero _ _ hn, zero_mul]

variable [CompleteSpace Pf] {m : ℕ} {ι : E →+* Pf} {x : Fin m → Pf}

lemma evalFrame_add (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G H : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) : evalFrame ι x (G + H) = evalFrame ι x G + evalFrame ι x H := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_add hι norm_one.le hx hG hH

lemma evalFrame_sub (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G H : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) : evalFrame ι x (G - H) = evalFrame ι x G - evalFrame ι x H := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_sub hι norm_one.le hx hG hH

lemma evalFrame_mul (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G H : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) : evalFrame ι x (G * H) = evalFrame ι x G * evalFrame ι x H := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_mul hι norm_one.le hx hG hH

lemma evalFrame_sum (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {ι' : Type*} (s : Finset ι')
    (G : ι' → MvPowerSeries (Fin m) E) (hG : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (G i)) :
    evalFrame ι x (∑ i ∈ s, G i) = ∑ i ∈ s, evalFrame ι x (G i) := by
  simp only [evalFrame_eq_evalSeriesVia]; exact evalSeriesVia_sum hι norm_one.le hx s G hG

lemma norm_evalFrame_le_supNorm (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) {G : MvPowerSeries (Fin m) E}
    (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) : ‖evalFrame ι x G‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := by
  rw [evalFrame_eq_evalSeriesVia]; exact norm_evalSeriesVia_le hι norm_one.le hx (supNorm_nonneg G) (norm_coeff_le_supNorm hG)

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m M1 : ℕ}

noncomputable def setYZeroRingHom : MvPowerSeries (Fin m ⊕ Fin M1) E →+* MvPowerSeries (Fin m) E :=
  (killCompl (R := E) (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1)).toRingHom

lemma restrictYZero_eq_setYZeroRingHom (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero f = setYZeroRingHom f := by
  ext J
  simp [setYZeroRingHom, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  exact rfl

lemma setYZeroRingHom_frameCoordInl (l : Fin m) : setYZeroRingHom (M1 := M1) (frameCoordInl l : MvPowerSeries (Fin m ⊕ Fin M1) E) = frameCoord l := by
  unfold frameCoordInl frameCoord; split_ifs
  · exact map_one _
  · exact killCompl_X (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1)) l

lemma setYZeroRingHom_X_inr (r : Fin M1) : setYZeroRingHom (m := m) (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 :=
  killCompl_X_eq_zero (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1))
    (by rintro ⟨l, hl⟩; cases hl)

lemma setYZeroRingHom_C (c : E) : setYZeroRingHom (m := m) (M1 := M1) (C c) = C c := killCompl_C (R := E) c

lemma isRestricted_frameCoord (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (frameCoord l : MvPowerSeries (Fin m) E) := by
  unfold frameCoord; split_ifs
  · exact isRestricted_one
  · exact isRestricted_X l

lemma isRestricted_restrictYZero {R ε : ℝ} (hR : 1 ≤ R) {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : IsWeightedRestricted R ε f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero f) := by
  intro δ hδ
  apply ((hf δ hδ).preimage (Finsupp.mapDomain_injective Sum.inl_injective).injOn).subset
  intro J hJ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hJ ⊢
  change δ ≤ ‖coeff (Finsupp.mapDomain Sum.inl J) f‖ at hJ
  rw [coeff_apply] at hJ
  have h0 : (Finsupp.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin M1) J).sum
      (fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) = 0 := by
    rw [Finsupp.sum_mapDomain_index (by intro i; rcases i <;> rfl) (by intro i m1 m2; rcases i <;> simp)]
    simp [Finsupp.sum]
  rw [h0, pow_zero, mul_one]
  exact hJ.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))

lemma restrictYZero_rename {m' M1' : ℕ} (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1')
    (G : MvPowerSeries (Fin m ⊕ Fin M1) E) :
    restrictYZero (rename (e.sumMap e1) G) = rename e (restrictYZero G) := by
  classical
  ext J
  change coeff (Finsupp.mapDomain Sum.inl J) (rename (e.sumMap e1) G) = _
  rw [coeff_rename_of_embedding, coeff_rename_of_embedding]
  have hcond : (∀ t ∉ Set.range (e.sumMap e1), (Finsupp.mapDomain Sum.inl J : Fin m' ⊕ Fin M1' →₀ ℕ) t = 0) ↔
      ∀ k ∉ Set.range e, J k = 0 := by
    constructor
    · intro h k hk
      have := h (Sum.inl k) (by
        rintro ⟨i, hi⟩
        rcases i with l | r
        · exact hk ⟨l, by simpa using hi⟩
        · simp at hi)
      rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at this
    · intro h t ht
      rcases t with k | r
      · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        exact h k (by rintro ⟨l, rfl⟩; exact ht ⟨Sum.inl l, rfl⟩)
      · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, hl⟩; cases hl)
  by_cases hc : ∀ k ∉ Set.range e, J k = 0
  · rw [if_pos (hcond.2 hc), if_pos hc]
    change _ = coeff (Finsupp.mapDomain Sum.inl _) G
    refine congrArg (fun K => coeff K G) (Finsupp.ext fun i => ?_)
    rcases i with l | r
    · rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
      change (Finsupp.mapDomain Sum.inl J : Fin m' ⊕ Fin M1' →₀ ℕ) (Sum.inl (e l)) = _
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    · rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, hl⟩; cases hl)]
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, hl⟩; cases hl)).symm
  · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end FrameEvaluation

section FrameEnlargement

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ]

noncomputable def generatorValue (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (i : Fin F.m ⊕ Fin F.M1) : Pf :=
  evalFrame ι x (restrictYZero (frameLinearForms F.M F.a i))

noncomputable def coeffValue (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (c : κ) : Pf := evalFrame ι x (restrictYZero (F.alT c))

noncomputable def evalPolynomialAtGenerators (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Pf := ∑ s ∈ Q.support, coeffValue F ι x (Q.coeff s) * s.prod fun j n => generatorValue F ι x j ^ n

lemma isRestricted_restrictYZero_approxHomTaylor (F : FrobeniusFiniteFrame p E κ) (c : κ) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (F.alT c)) :=
  isRestricted_restrictYZero le_rfl (F.alT_in 1 0 le_rfl le_rfl (by norm_num) (by rw [mul_one]; exact F.ρ_lt) c)

lemma isRestricted_restrictYZero_frameLinearForms (F : FrobeniusFiniteFrame p E κ) (i : Fin F.m ⊕ Fin F.M1) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (frameLinearForms F.M F.a i)) := by
  rw [restrictYZero_eq_setYZeroRingHom]
  rcases i with l | r
  · simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]
    exact isRestricted_sum _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')
  · simp only [frameLinearForms, Sum.elim_inr, map_sum, map_mul, map_add, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl, setYZeroRingHom_X_inr, zero_add]
    exact isRestricted_sum _ _ fun l _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _)
      (isRestricted_sum _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'))

lemma restrictYZero_add {m M1 : ℕ} (a b : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (a + b) = restrictYZero a + restrictYZero b := by
  simp only [restrictYZero_eq_setYZeroRingHom, map_add]

lemma restrictYZero_mul {m M1 : ℕ} (a b : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (a * b) = restrictYZero a * restrictYZero b := by
  simp only [restrictYZero_eq_setYZeroRingHom, map_mul]

lemma restrictYZero_sub {m M1 : ℕ} (a b : MvPowerSeries (Fin m ⊕ Fin M1) E) : restrictYZero (a - b) = restrictYZero a - restrictYZero b := by
  simp only [restrictYZero_eq_setYZeroRingHom, map_sub]

variable [CompleteSpace Pf]

noncomputable def coeffValueRingHom (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) : κ →+* Pf where
  toFun := coeffValue F ι x
  map_one' := by simp only [coeffValue, map_one, restrictYZero_eq_setYZeroRingHom, evalFrame_one]
  map_mul' c d := by
    simp only [coeffValue, map_mul, restrictYZero_eq_setYZeroRingHom]
    rw [← restrictYZero_eq_setYZeroRingHom, ← restrictYZero_eq_setYZeroRingHom]
    exact evalFrame_mul hι hx (isRestricted_restrictYZero_approxHomTaylor F c) (isRestricted_restrictYZero_approxHomTaylor F d)
  map_zero' := by simp only [coeffValue, map_zero, restrictYZero_eq_setYZeroRingHom, evalFrame_eq_evalSeriesVia, evalSeriesVia_zero]
  map_add' c d := by
    simp only [coeffValue, map_add, restrictYZero_eq_setYZeroRingHom]
    rw [← restrictYZero_eq_setYZeroRingHom, ← restrictYZero_eq_setYZeroRingHom]
    exact evalFrame_add hι hx (isRestricted_restrictYZero_approxHomTaylor F c) (isRestricted_restrictYZero_approxHomTaylor F d)

lemma evalPolynomialAtGenerators_eq_eval₂ (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalPolynomialAtGenerators F ι x Q = MvPolynomial.eval₂ (coeffValueRingHom F ι x hι hx) (generatorValue F ι x) Q := by
  rw [MvPolynomial.eval₂_eq]; rfl

lemma isRestricted_and_evalFrame_restrictYZero_eq (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) ∧
      evalFrame ι x (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)) = evalPolynomialAtGenerators F ι x Q := by
  rw [evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C]
    exact ⟨isRestricted_restrictYZero_approxHomTaylor F c, rfl⟩
  | add P Q hP hQ =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, restrictYZero_add]
    refine ⟨isRestricted_add hP.1 hQ.1, ?_⟩
    rw [evalFrame_add hι hx hP.1 hQ.1, hP.2, hQ.2]
  | mul_X P i hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, restrictYZero_mul]
    refine ⟨isRestricted_mul hP.1 (isRestricted_restrictYZero_frameLinearForms F i), ?_⟩
    rw [evalFrame_mul hι hx hP.1 (isRestricted_restrictYZero_frameLinearForms F i), hP.2]
    rfl

structure FrameEnlargement (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf)
    (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
    (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : Prop where
  xe : ∀ l, x' (e l) = x l
  fv : IsFrameValues p F' ι x'
  aacl : closureAdjoinRange ι x' ⊆ closureAdjoinRange ι x
  eP : F'.P = F.P
  eρ : F'.ρ = F.ρ
  eal : F'.al = F.al
  ej : ∃ hj : F'.j = F.j, ∀ s, F'.u (Fin.cast hj.symm s) = F.u s
  es0 : ∃ h0 : F'.e0 = F.e0, ∀ i, F'.s0 (Fin.cast h0.symm i) = F.s0 i
  ess : ∃ h1 : F'.e'' = F.e'', (∀ b, F'.ss (Fin.cast h1.symm b) = F.ss b) ∧
    ∀ b, F'.ssIdx (Fin.cast h1.symm b) = Sum.map e e1 (F.ssIdx b)
  ent : ∃ hnt : F'.nt = F.nt, ∀ i, F'.tIdx (Fin.cast hnt.symm i) = e1 (F.tIdx i)
  ezero : e ⟨0, F.m_pos⟩ = ⟨0, F'.m_pos⟩
  eM : ∀ l l', F'.M (e l) (e l') = F.M l l'
  eM0 : ∀ l (l'' : Fin F'.m), l'' ∉ Set.range e → F'.M (e l) l'' = 0
  ea : ∀ r l, F'.a (e1 r) (e l) = F.a r l
  ea0 : ∀ r (l'' : Fin F'.m), l'' ∉ Set.range e → F'.a (e1 r) l'' = 0
  eτ : ∃ hτ : F'.mτ = F.mτ, ∀ b, F'.Tpol (Fin.cast hτ.symm b) = MvPolynomial.rename (Sum.map e e1) (F.Tpol b)
  ψX : ∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i
  ideal : ∀ Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ,
    MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range F.f) ↔ Q ∈ Ideal.span (Set.range F'.f)
  ealT : ∀ c, F'.alT c = rename (e.sumMap e1) (F.alT c)
  ehXY : ∀ i, frameLinearForms F'.M F'.a (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i)
  val : ∀ i, generatorValue F' ι x' i = evalPolynomialAtGenerators F ι x (ψ i)

variable {F : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {F' : FrobeniusFiniteFrame p E κ} {x' : Fin F'.m → Pf}
  {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}

lemma coeffValue_eq_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (c : κ) : coeffValue F' ι x' c = coeffValue F ι x c := by
  unfold coeffValue
  rw [h.ealT, restrictYZero_rename, evalFrame_rename ι e x x' h.xe]

lemma aeval_rename_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    MvPolynomial.aeval ψ (MvPolynomial.rename (Sum.map e e1) Q) = Q := by
  rw [MvPolynomial.aeval_rename]
  have : ψ ∘ Sum.map e e1 = MvPolynomial.X := funext h.ψX
  rw [this, MvPolynomial.aeval_X_left_apply]

lemma evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    (Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ) : evalPolynomialAtGenerators F' ι x' Q = evalPolynomialAtGenerators F ι x (MvPolynomial.aeval ψ Q) := by
  have hx' : ∀ l, ‖x' l‖ ≤ 1 := h.fv.2.1
  rw [evalPolynomialAtGenerators_eq_eval₂ F' ι x' hι hx', evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]
  change MvPolynomial.eval₂Hom (coeffValueRingHom F' ι x' hι hx') (generatorValue F' ι x') Q =
    ((MvPolynomial.eval₂Hom (coeffValueRingHom F ι x hι hx) (generatorValue F ι x)).comp (MvPolynomial.aeval ψ).toRingHom) Q
  congr 1
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact coeffValue_eq_of_frameEnlargement h c
  · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rw [h.val i, evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]

lemma evalPolynomialAtGenerators_eq_zero_of_mem_span (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}
    (hQ : Q ∈ Ideal.span (Set.range F.f)) : evalPolynomialAtGenerators F ι x Q = 0 := by
  rw [evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx]
  change Q ∈ RingHom.ker (MvPolynomial.eval₂Hom (coeffValueRingHom F ι x hι hx) (generatorValue F ι x))
  refine (Ideal.span_le.2 ?_) hQ
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, ← evalPolynomialAtGenerators_eq_eval₂ F ι x hι hx,
    ← (isRestricted_and_evalFrame_restrictYZero_eq F ι x hι hx (F.f i)).2]
  exact h0 i

lemma evalFrame_relationsAtZero_eq_zero_of_frameEnlargement (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) (i : Fin F'.nf) : evalFrame ι x' (F'.relationsAtZero i) = 0 := by
  have hx' : ∀ l, ‖x' l‖ ≤ 1 := h.fv.2.1
  change evalFrame ι x' (restrictYZero (MvPolynomial.eval₂ F'.alT (frameLinearForms F'.M F'.a) (F'.f i))) = 0
  rw [(isRestricted_and_evalFrame_restrictYZero_eq F' ι x' hι hx' (F'.f i)).2, evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement h hι hx]
  exact evalPolynomialAtGenerators_eq_zero_of_mem_span F ι x hι hx h0 ((h.ideal _).2 (Ideal.subset_span ⟨i, rfl⟩))

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end FrameEnlargement
