module

public import Desingularization.LogResolution.IsometricExtensions.TaylorMapCharacterization
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

@[expose] public section

section UltrametricSummability

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

section
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

lemma norm_le_of_hasSum {ι : Type*} {t : ι → R} {a : R} (hs : HasSum t a) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖t i‖ ≤ C) : ‖a‖ ≤ C := by
  classical
  have hcl : IsClosed {x : R | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
  exact hcl.mem_of_tendsto hs (Eventually.of_forall fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)

lemma summable_of_norm_le_geometric [CompleteSpace R] {ι : Type*} {t : ι → R} (d : ι → ℕ)
    (hd : ∀ n, {i | d i ≤ n}.Finite) {A ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h : ∀ i, ‖t i‖ ≤ A * ρ ^ d i) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  set A' := max A 0 + 1
  have hA' : 0 < A' := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hA') hρ
  apply (hd N).subset
  intro i hi
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hi ⊢
  by_contra hlt
  push Not at hlt
  have : ‖t i‖ < ε := by
    calc ‖t i‖ ≤ A * ρ ^ d i := h i
      _ ≤ A' * ρ ^ N := mul_le_mul ((le_max_left A 0).trans (by linarith))
          (pow_le_pow_of_le_one hρ0 hρ.le hlt.le) (pow_nonneg hρ0 _) hA'.le
      _ < ε := by rwa [lt_div_iff₀' hA'] at hN
  exact absurd hi (not_le.2 this)

lemma norm_pow_le_pow_of_norm_le (h1 : ‖(1 : R)‖ ≤ 1) {z : R} {c : ℝ} (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) (n : ℕ) :
    ‖z ^ n‖ ≤ c ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hz (norm_nonneg _) (pow_nonneg hc _))

lemma norm_prod_le_prod_of_norm_le (h1 : ‖(1 : R)‖ ≤ 1) {ι : Type*} (s : Finset ι) (g : ι → R) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i ∈ s, ‖g i‖ ≤ r i) : ‖∏ i ∈ s, g i‖ ≤ ∏ i ∈ s, r i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (norm_mul_le _ _).trans (mul_le_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) (hr a))

lemma norm_finsuppProd_pow_le_pow_degree {σ : Type} (h1 : ‖(1 : R)‖ ≤ 1) {z : σ → R} {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ m, ‖z m‖ ≤ c) (I : σ →₀ ℕ) : ‖I.prod fun m e => z m ^ e‖ ≤ c ^ I.degree := by
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
  exact norm_prod_le_prod_of_norm_le h1 _ _ _ (fun _ => pow_nonneg hc _)
    fun m _ => norm_pow_le_pow_of_norm_le h1 hc (hz m) _
end

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E)

lemma eq_of_norm_sub_le_of_apply_eq (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {R : Type u} [NormedCommRing R] [IsUltrametricDist R] (φ : E →+* R)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (φ' : E →+* R) (c : ℝ) (hc : c < 1)
    (hd : ∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) (hum : ∀ m, φ' (u m) = φ (u m)) : φ' = φ := by
  by_cases hR : Subsingleton R
  · ext x; exact Subsingleton.elim _ _
  rw [not_subsingleton_iff_nontrivial] at hR
  have : CharP R p := charP_of_injective_ringHom φ.injective p
  have hc0 : 0 ≤ c := by simpa using hd 1
  have hmon : ∀ e : σ → ℕ, φ' (monomial u e) = φ (monomial u e) := fun e => by
    simp [monomial, map_prod, map_pow, hum]
  have key : ∀ N x, ‖φ' x - φ x‖ ≤ c ^ p ^ (N + 1) * ‖x‖ := by
    intro N x
    have hx := eq_sum_monomial_mul_levelComponents_pow u hu N x
    have hsum : φ' x - φ x = ∑ I, φ (monomial u fun m => (I m : ℕ)) *
        (φ' (levelComponents u hu N x I) - φ (levelComponents u hu N x I)) ^ p ^ (N + 1) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_mul, map_pow]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, sub_pow_char_pow, mul_sub]
    rw [hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    have h1 : ‖φ (monomial u fun m => (I m : ℕ))‖ ≤ 1 := (hφ _).trans ((isPowOrthonormalBasis_boxBasis_pow_succ hu N).le1 I)
    have h2 := (isPowOrthonormalBasis_boxBasis_pow_succ hu N).orth (levelComponents u hu N x) I
    rw [← eq_sum_boxBasis_mul_levelComponents_pow] at h2
    have hq : 0 < p ^ (N + 1) := pow_pos hp.out.pos _
    calc ‖φ (monomial u fun m => (I m : ℕ)) *
          (φ' (levelComponents u hu N x I) - φ (levelComponents u hu N x I)) ^ p ^ (N + 1)‖
        ≤ 1 * ‖φ' (levelComponents u hu N x I) - φ (levelComponents u hu N x I)‖ ^ p ^ (N + 1) :=
          (norm_mul_le _ _).trans (mul_le_mul h1 (norm_pow_le' _ hq) (norm_nonneg _) zero_le_one)
      _ ≤ 1 * (c * ‖levelComponents u hu N x I‖) ^ p ^ (N + 1) := by gcongr; exact hd _
      _ = c ^ p ^ (N + 1) * ‖levelComponents u hu N x I‖ ^ p ^ (N + 1) := by rw [one_mul, mul_pow]
      _ ≤ c ^ p ^ (N + 1) * ‖x‖ := by gcongr
  ext x
  have hlim : Tendsto (fun N : ℕ => c ^ N * ‖x‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const ‖x‖
  have hle : ‖φ' x - φ x‖ ≤ 0 := ge_of_tendsto' hlim fun N => (key N x).trans (by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc0 hc.le ?_) (norm_nonneg _)
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ N)))
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))

end Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

end UltrametricSummability

section DisplacedTaylorRingHom

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

variable {E : Type u} [NormedField E] {σ : Type} [DecidableEq σ]
variable {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

noncomputable def finsuppPow (z : σ → R) (I : σ →₀ ℕ) : R := I.prod fun m e => z m ^ e

lemma finsuppPow_add (z : σ → R) (J K : σ →₀ ℕ) : finsuppPow z (J + K) = finsuppPow z J * finsuppPow z K :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma finsuppPow_zero (z : σ → R) : finsuppPow z 0 = 1 := Finsupp.prod_zero_index

lemma finsuppPow_single (z : σ → R) (m : σ) : finsuppPow z (Finsupp.single m 1) = z m := by
  simp [finsuppPow, Finsupp.prod_single_index]

noncomputable def evalTerm (φ : E →+* R) (T : E →+* MvPowerSeries σ E) (z : σ → R) (x : E)
    (I : σ →₀ ℕ) : R := φ (coeff I (T x)) * finsuppPow z I

variable [Fintype σ] (φ : E →+* R) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (u : σ → E)
  (T : E →+* MvPowerSeries σ E) (hT : IsTaylorMap u T) (z : σ → R) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1)
  (hz : ∀ m, ‖z m‖ ≤ c)

include hφ hT hc0 hz in
lemma norm_evalTerm_le (x : E) (I : σ →₀ ℕ) : ‖evalTerm φ T z x I‖ ≤ ‖x‖ * c ^ I.degree := by
  have h1 : ‖(1 : R)‖ ≤ 1 := by simpa using hφ 1
  exact (norm_mul_le _ _).trans (mul_le_mul ((hφ _).trans (hT.le x I))
    (norm_finsuppProd_pow_le_pow_degree h1 hc0 hz I) (norm_nonneg _) (norm_nonneg _))

variable [CompleteSpace R]

include hφ hT hc0 hc hz in
lemma summable_evalTerm (x : E) : Summable (evalTerm φ T z x) :=
  summable_of_norm_le_geometric Finsupp.degree (Finsupp.finite_of_degree_le) hc0 hc (norm_evalTerm_le φ hφ u T hT z c hc0 hz x)

include hφ hT hc0 hc hz in
lemma summable_evalTerm_mul_evalTerm (x y : E) :
    Summable fun kl : (σ →₀ ℕ) × (σ →₀ ℕ) => evalTerm φ T z x kl.1 * evalTerm φ T z y kl.2 := by
  refine summable_of_norm_le_geometric (fun kl : (σ →₀ ℕ) × (σ →₀ ℕ) => kl.1.degree + kl.2.degree)
    (fun n => ((Finsupp.finite_of_degree_le n).prod (Finsupp.finite_of_degree_le n)).subset ?_)
    hc0 hc (A := ‖x‖ * ‖y‖) fun kl => ?_
  · rintro ⟨J, K⟩ h
    simp only [Set.mem_ofPred_eq] at h
    exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  · rw [pow_add]
    calc ‖evalTerm φ T z x kl.1 * evalTerm φ T z y kl.2‖ ≤ ‖evalTerm φ T z x kl.1‖ * ‖evalTerm φ T z y kl.2‖ :=
          norm_mul_le _ _
      _ ≤ (‖x‖ * c ^ kl.1.degree) * (‖y‖ * c ^ kl.2.degree) :=
          mul_le_mul (norm_evalTerm_le φ hφ u T hT z c hc0 hz x _) (norm_evalTerm_le φ hφ u T hT z c hc0 hz y _)
            (norm_nonneg _) (by positivity)
      _ = ‖x‖ * ‖y‖ * (c ^ kl.1.degree * c ^ kl.2.degree) := by ring

omit [Fintype σ] in
lemma evalTerm_mul (x y : E) (I : σ →₀ ℕ) : evalTerm φ T z (x * y) I =
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal I, evalTerm φ T z x kl.1 * evalTerm φ T z y kl.2 := by
  simp only [evalTerm, map_mul, coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl h => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, finsuppPow_add]; ring

include hφ hT hc0 hc hz in
noncomputable def displacedRingHom : E →+* R where
  toFun x := ∑' I, evalTerm φ T z x I
  map_one' := by
    rw [tsum_eq_single 0]
    · simp [evalTerm, finsuppPow_zero]
    · intro I hI; simp [evalTerm, coeff_one, hI]
  map_mul' x y := by
    simp only [evalTerm_mul φ T z x y]
    exact ((summable_evalTerm φ hφ u T hT z c hc0 hc hz x).tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (summable_evalTerm φ hφ u T hT z c hc0 hc hz y) (summable_evalTerm_mul_evalTerm φ hφ u T hT z c hc0 hc hz x y)).symm
  map_zero' := by simp [evalTerm]
  map_add' x y := by
    simp only [evalTerm, map_add, add_mul]
    exact (summable_evalTerm φ hφ u T hT z c hc0 hc hz x).tsum_add (summable_evalTerm φ hφ u T hT z c hc0 hc hz y)

lemma displacedRingHom_apply (x : E) : displacedRingHom φ hφ u T hT z c hc0 hc hz x = ∑' I, evalTerm φ T z x I := rfl

include hφ hT hc0 hc hz in
lemma exists_ringHom_add_hasSum_taylor : ∃ φ' : E →+* R, (∀ m, φ' (u m) = φ (u m) + z m) ∧
    (∀ x, ‖φ' x - φ x‖ ≤ c * ‖x‖) ∧
    ∀ x, HasSum (fun I : σ →₀ ℕ => φ (coeff I (T x)) * I.prod fun m e => z m ^ e) (φ' x) := by
  refine ⟨displacedRingHom φ hφ u T hT z c hc0 hc hz, fun m => ?_, fun x => ?_,
    fun x => (summable_evalTerm φ hφ u T hT z c hc0 hc hz x).hasSum⟩
  · have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single m 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [displacedRingHom_apply, tsum_eq_sum (s := ({0, Finsupp.single m 1} : Finset (σ →₀ ℕ)))]
    · rw [Finset.sum_pair hne]
      simp [evalTerm, hT.gen, finsuppPow_zero, finsuppPow_single, coeff_C, coeff_X, hne.symm]
    · intro I hI
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hI
      simp [evalTerm, hT.gen, coeff_C, coeff_X, hI.1, hI.2]
  · have hs := (summable_evalTerm φ hφ u T hT z c hc0 hc hz x).hasSum.sub (hasSum_ite_eq (0 : σ →₀ ℕ) (φ x))
    rw [← displacedRingHom_apply φ hφ u T hT z c hc0 hc hz] at hs
    refine norm_le_of_hasSum hs (by positivity) fun I => ?_
    by_cases hI : I = 0
    · subst hI
      simp [evalTerm, finsuppPow_zero, coeff_zero_eq_constantCoeff_apply, hT.const]
      positivity
    · simp only [if_neg hI, sub_zero]
      calc ‖evalTerm φ T z x I‖ ≤ ‖x‖ * c ^ I.degree := norm_evalTerm_le φ hφ u T hT z c hc0 hz x I
        _ ≤ ‖x‖ * c := mul_le_mul_of_nonneg_left
            (pow_le_of_le_one hc0 hc.le (by rwa [Ne, Finsupp.degree_eq_zero_iff])) (norm_nonneg _)
        _ = c * ‖x‖ := mul_comm _ _

end Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

end DisplacedTaylorRingHom

section UniqueTaylorMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsUniqueTaylorMap {p : ℕ} [Fact p.Prime] : ExistsUniqueTaylorMap.{u} p := by
  intro E _ _ _ σ _ _ u hu
  refine ⟨TaylorLevelComponents.taylorRingHom u hu, TaylorLevelComponents.isTaylorMap_taylorRingHom u hu, fun T' hT' => ?_⟩
  exact RingHom.ext fun x => MvPowerSeries.ext fun J => TaylorLevelComponents.coeff_eq_coeff_taylorRingHom_of_isTaylorMap u hu T' hT' x J

theorem ringHomUniqueAndDisplaced {p : ℕ} [Fact p.Prime] : RingHomUniqueAndDisplaced.{u} p := by
  intro E _ _ _ σ _ _ u hu R _ _ φ hφ
  refine ⟨fun φ' c hc hd hum => TaylorLevelComponents.eq_of_norm_sub_le_of_apply_eq u hu φ hφ φ' c hc hd hum,
    fun hR T hT z c hc0 hc hz => ?_⟩
  have := hR
  exact TaylorLevelComponents.exists_ringHom_add_hasSum_taylor φ hφ u T hT z c hc0 hc hz

end Desingularization.LogResolution.FiberSystems

end UniqueTaylorMap
