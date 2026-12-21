module

public import Desingularization.LogResolution.StableChartRefinement.ClosedBallIdeal
public import Desingularization.HenselianFunctions.HenselianFunctionRingOps
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section

section JacobianNormalizedSystem

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

section
variable {B : Type*} [CommRing B] {m : ℕ}

noncomputable def jacobianNormalizedSystem (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B) :
    Fin m → MvPolynomial (Fin m) B :=
  fun i => ∑ j, C ((u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) i j) * G j

theorem aeval_jacobianNormalizedSystem (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B) (y : Fin m → B) (i : Fin m) :
    aeval y (jacobianNormalizedSystem G y₀ u i) = ∑ j, (u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) i j * aeval y (G j) := by
  simp [jacobianNormalizedSystem, map_sum]

theorem aeval_jacobianNormalizedSystem_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hG : ∀ i, aeval y₀ (G i) ∈ K) (i : Fin m) : aeval y₀ (jacobianNormalizedSystem G y₀ u i) ∈ K := by
  rw [aeval_jacobianNormalizedSystem]
  exact K.sum_mem fun j _ => K.mul_mem_left _ (hG j)

theorem aeval_pderiv_jacobianNormalizedSystem_sub_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hu : u * (Desingularization.HenselianFunctions.jacobian G y₀).det - 1 ∈ K) (i l : Fin m) :
    aeval y₀ (pderiv l (jacobianNormalizedSystem G y₀ u i)) - (if i = l then 1 else 0) ∈ K := by
  have h1 : aeval y₀ (pderiv l (jacobianNormalizedSystem G y₀ u i)) = ((u • (Desingularization.HenselianFunctions.jacobian G y₀).adjugate) * Desingularization.HenselianFunctions.jacobian G y₀) i l := by
    simp [jacobianNormalizedSystem, map_sum, Matrix.mul_apply, Desingularization.HenselianFunctions.jacobian]
  rw [h1, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : i = l
  · simpa [h] using hu
  · simp [h]

theorem det_jacobian_jacobianNormalizedSystem_sub_one_mem (K : Ideal B) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B) (u : B)
    (hu : u * (Desingularization.HenselianFunctions.jacobian G y₀).det - 1 ∈ K) : (Desingularization.HenselianFunctions.jacobian (jacobianNormalizedSystem G y₀ u) y₀).det - 1 ∈ K := by
  have := Desingularization.HenselianFunctions.HenselLemma.det_sub_det_mem K 1 (Desingularization.HenselianFunctions.jacobian (jacobianNormalizedSystem G y₀ u) y₀) (fun i l => by
    rw [Matrix.one_apply]; exact aeval_pderiv_jacobianNormalizedSystem_sub_mem K G y₀ u hu i l)
  rwa [Matrix.det_one] at this

theorem eval₂_jacobianNormalizedSystem_eq_zero {F : Type*} [CommRing F] (ρ : B →+* F) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → B)
    (u : B) (y : Fin m → F) (h : ∀ j, eval₂ ρ y (G j) = 0) (i : Fin m) : eval₂ ρ y (jacobianNormalizedSystem G y₀ u i) = 0 := by
  simp [jacobianNormalizedSystem, eval₂_sum, h]
end

theorem mem_map_C_of_coeff_mem {A σ : Type*} [CommRing A] (b : MvPolynomial σ A) (J : Ideal A)
    (h : ∀ d ∈ b.support, coeff d b ∈ J) : b ∈ J.map (C : A →+* MvPolynomial σ A) :=
  mem_map_C_iff.2 fun d => by
    by_cases hd : d ∈ b.support
    · exact h d hd
    · rw [notMem_support_iff.1 hd]; exact J.zero_mem

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem tendsto_limUnder_of_sub_mem_pow [CompleteSpace F] {B : Type*} [CommRing B] (J : Ideal B) (φ : B →+ F) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hφ : ∀ n, ∀ x ∈ J ^ n, ‖φ x‖ ≤ θ ^ n) (b : ℕ → B) (hb : ∀ n, b (n + 1) - b n ∈ J ^ (n + 1)) :
    Tendsto (fun n => φ (b n)) atTop (𝓝 (limUnder atTop fun n => φ (b n))) ∧
      ∀ n, ‖limUnder atTop (fun n => φ (b n)) - φ (b n)‖ ≤ θ ^ (n + 1) := by
  obtain ⟨L, hL, hbd⟩ := exists_tendsto_of_norm_succ_sub_le_pow (fun n => φ (b n)) θ hθ0 hθ1
    (fun n => by rw [← map_sub]; exact hφ _ _ (hb n))
  rw [hL.limUnder_eq]
  exact ⟨hL, hbd⟩

theorem tendsto_eval₂ {R ι : Type*} [CommRing R] (φ : R →+* F) (Q : MvPolynomial ι R) (v : ℕ → ι → F)
    (y : ι → F) (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => eval₂ φ (v n) Q) atTop (𝓝 (eval₂ φ y Q)) := by
  have := ((MvPolynomial.continuous_eval (map φ Q)).tendsto y).comp (tendsto_pi_nhds.2 hv)
  simpa [Function.comp_def, eval_map] using this

theorem tendsto_zero_of_norm_le_pow (g : ℕ → F) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (h : ∀ n, ‖g n‖ ≤ θ ^ (n + 1)) :
    Tendsto g atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => θ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero_norm h h2

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end JacobianNormalizedSystem

section CoefficientConvergence

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem exists_span_le_closedBallIdeal (I : Ideal A) (s : Finset A) (hs : ∀ g ∈ s, g ∈ I) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ∃ θ : ℝ, ∃ h0 : 0 ≤ θ, θ < 1 ∧ Ideal.span (s : Set A) ≤ closedBallIdeal π hπ.1 θ h0 := by
  refine ⟨((s.sup fun g => ‖π g‖₊ : NNReal) : ℝ), NNReal.coe_nonneg _, ?_, Ideal.span_le.2 fun g hg => ?_⟩
  · have : s.sup (fun g => ‖π g‖₊) < 1 := (Finset.sup_lt_iff (by norm_num)).2 fun g hg => by
      have := hπ.2 g (hs g hg)
      rw [← NNReal.coe_lt_coe, coe_nnnorm]
      simpa using this
    exact_mod_cast this
  · show ‖π g‖ ≤ _
    have := Finset.le_sup (f := fun g => ‖π g‖₊) (Finset.mem_coe.1 hg)
    rw [← coe_nnnorm]
    exact_mod_cast this

theorem norm_coeff_le_pow_of_mem_map_pow (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (n : ℕ) (x : MvPolynomial (Fin e) A)
    (hx : x ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) (d : Fin e →₀ ℕ) : ‖π (coeff d x)‖ ≤ θ ^ n := by
  rw [← Ideal.map_pow] at hx
  have h1 := mem_map_C_iff.1 hx d
  exact (mem_closedBallIdeal π hπ1).1 (closedBallIdeal_pow_le π hπ1 θ h0 n (Ideal.pow_right_mono hb n h1))

theorem norm_eval₂Hom_le_pow_of_mem_map_pow (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (n : ℕ) (x : MvPolynomial (Fin e) A)
    (hx : x ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ n) : ‖eval₂Hom π σ x‖ ≤ θ ^ n := by
  have hρ1 : ∀ b, ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂_le_one π hπ1 σ hσ b
  have hJ : I₀.map (C : A →+* MvPolynomial (Fin e) A) ≤ closedBallIdeal (eval₂Hom π σ) hρ1 θ h0 :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, mem_closedBallIdeal, eval₂Hom_C]; exact hb ha
  exact (mem_closedBallIdeal _ hρ1).1 (closedBallIdeal_pow_le _ hρ1 θ h0 n (Ideal.pow_right_mono hJ n hx))

theorem isAdmissible_eval₂Hom (I : Ideal A) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) (eval₂Hom π σ) := by
  have hρ1 : ∀ b, ‖eval₂Hom π σ b‖ ≤ 1 := fun b => norm_eval₂_le_one π hπ.1 σ hσ b
  refine ⟨hρ1, fun b hb => ?_⟩
  have : I.map (C : A →+* MvPolynomial (Fin e) A) ≤ normLtOneIdeal (eval₂Hom π σ) hρ1 :=
    Ideal.map_le_iff_le_comap.2 fun a ha => by
      rw [Ideal.mem_comap, mem_normLtOneIdeal, eval₂Hom_C]; exact hπ.2 a ha
  exact (mem_normLtOneIdeal _ hρ1).1 (this hb)

theorem tendsto_coeff_limUnder_of_sub_mem_pow [CompleteSpace F] (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (b : ℕ → MvPolynomial (Fin e) A)
    (hbi : ∀ n, b (n + 1) - b n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) (d : Fin e →₀ ℕ) :
    Tendsto (fun n => π (coeff d (b n))) atTop (𝓝 (limUnder atTop fun n => π (coeff d (b n)))) ∧
      ∀ n, ‖limUnder atTop (fun n => π (coeff d (b n))) - π (coeff d (b n))‖ ≤ θ ^ (n + 1) :=
  tendsto_limUnder_of_sub_mem_pow _ (AddMonoidHom.mk' (fun x => π (coeff d x)) (fun x y => by simp)) θ h0 hθ1
    (fun n x hx => norm_coeff_le_pow_of_mem_map_pow π hπ1 I₀ θ h0 hb n x hx d) b hbi

theorem tendsto_eval₂Hom_limUnder_of_sub_mem_pow [CompleteSpace F] (π : A →+* F) (hπ1 : ∀ a, ‖π a‖ ≤ 1) (I₀ : Ideal A) (θ : ℝ) (h0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ1 θ h0) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (b : ℕ → MvPolynomial (Fin e) A)
    (hbi : ∀ n, b (n + 1) - b n ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) :
    Tendsto (fun n => eval₂Hom π σ (b n)) atTop (𝓝 (limUnder atTop fun n => eval₂Hom π σ (b n))) ∧
      ∀ n, ‖limUnder atTop (fun n => eval₂Hom π σ (b n)) - eval₂Hom π σ (b n)‖ ≤ θ ^ (n + 1) :=
  tendsto_limUnder_of_sub_mem_pow _ (eval₂Hom π σ).toAddMonoidHom θ h0 hθ1
    (fun n x hx => norm_eval₂Hom_le_pow_of_mem_map_pow π hπ1 I₀ θ h0 hb σ hσ n x hx) b hbi

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end CoefficientConvergence

section RestrictedPowerSeriesSums

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem tendsto_cofinite_zero_of_norm_sub_coeff_le (π : A →+* F) (c : (Fin e →₀ ℕ) → F) (P : ℕ → MvPolynomial (Fin e) A) (θ : ℝ)
    (hθ1 : θ < 1) (hb : ∀ n d, ‖c d - π (coeff d (P n))‖ ≤ θ ^ (n + 1)) (h0 : 0 ≤ θ) :
    Tendsto c cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hθ1
  refine Filter.eventually_cofinite.2 ((P n).support.finite_toSet.subset fun d hd => ?_)
  by_contra hns
  apply hd
  have h1 := hb n d
  rw [notMem_support_iff.1 hns, map_zero, sub_zero] at h1
  rw [dist_zero_right]
  exact lt_of_le_of_lt (h1.trans (pow_le_pow_of_le_one h0 hθ1.le (Nat.le_succ n))) hn

theorem hasSum_coeff_mul_prod_pow (π : A →+* F) (σ : Fin e → F) (P : MvPolynomial (Fin e) A) :
    HasSum (fun d => π (coeff d P) * ∏ i, σ i ^ d i) (eval₂Hom π σ P) := by
  rw [coe_eval₂Hom, eval₂_eq']
  exact hasSum_sum_of_ne_finset_zero fun d hd => by rw [notMem_support_iff.1 hd, map_zero, zero_mul]

theorem norm_prod_pow_le_one (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) (d : Fin e →₀ ℕ) : ‖∏ i, σ i ^ d i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one (fun i _ => norm_nonneg _)
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hσ i))

theorem hasSum_of_tendsto_eval₂Hom [CompleteSpace F] (π : A →+* F) (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1)
    (c : (Fin e →₀ ℕ) → F) (P : ℕ → MvPolynomial (Fin e) A) (θ : ℝ) (h0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hb : ∀ n d, ‖c d - π (coeff d (P n))‖ ≤ θ ^ (n + 1)) (L : F)
    (hL : Tendsto (fun n => eval₂Hom π σ (P n)) atTop (𝓝 L)) :
    HasSum (fun d => c d * ∏ i, σ i ^ d i) L := by
  have hc := tendsto_cofinite_zero_of_norm_sub_coeff_le π c P θ hθ1 hb h0
  have hsum : Summable fun d => c d * ∏ i, σ i ^ d i := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun d => ?_) hc
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one σ hσ d)
  have hT : Tendsto (fun n => eval₂Hom π σ (P n)) atTop (𝓝 (∑' d, c d * ∏ i, σ i ^ d i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hθ1).comp (tendsto_add_atTop_nat 1))
    have hf := hasSum_coeff_mul_prod_pow π σ (P n)
    rw [norm_sub_rev, ← hf.tsum_eq, ← hsum.tsum_sub hf.summable]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg h0 _) (fun d => ?_)
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_prod_pow_le_one σ hσ d)).trans (hb n d)
  rw [tendsto_nhds_unique hL hT]
  exact hsum.hasSum

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end RestrictedPowerSeriesSums

section ApproximateSolutions

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem tendsto_eval₂Hom_aeval_of_approximateSolutions (I I₀ : Ideal A) (f : (MvPolynomial (Fin e) A →+* F) → F) {m : ℕ}
    (G G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (z : MvPolynomial (Fin m) (MvPolynomial (Fin e) A))
    (hfz : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y,
      (∀ i, eval₂ ρ y (G i) = 0) ∧ (∀ i, ‖y i - ρ (y₀ i)‖ < 1) → f ρ = eval₂ ρ y z)
    (hex : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∃ y,
      (∀ i, eval₂ ρ y (G i) = 0) ∧ ∀ i, ‖y i - ρ (y₀ i)‖ < 1)
    (hsol : ∀ ρ : MvPolynomial (Fin e) A →+* F, ∀ y, (∀ j, eval₂ ρ y (G j) = 0) → ∀ i, eval₂ ρ y (G' i) = 0)
    (huniq : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∀ y y', (∀ i, eval₂ ρ y (G' i) = 0) →
      (∀ i, ‖y i - ρ (y₀ i)‖ < 1) → (∀ i, eval₂ ρ y' (G' i) = 0) → (∀ i, ‖y' i - ρ (y₀ i)‖ < 1) → y = y')
    (Y : ℕ → Fin m → MvPolynomial (Fin e) A)
    (hY : ∀ n, (∀ i, aeval (Y n) (G' i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) ∧
      (∀ i, Y n i - y₀ i ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A)) ∧
      ∀ i, Y (n + 1) i - Y n i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1))
    (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (θ : ℝ) (h0 : 0 ≤ θ) (hθ1 : θ < 1) (hb : I₀ ≤ closedBallIdeal π hπ.1 θ h0)
    (σ : Fin e → F) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Tendsto (fun n => eval₂Hom π σ (aeval (Y n) z)) atTop (𝓝 (f (eval₂Hom π σ))) := by
  set ρ := eval₂Hom π σ with hρdef
  have hρ : Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ := isAdmissible_eval₂Hom I π hπ σ hσ
  have hvl := fun l => tendsto_eval₂Hom_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb σ hσ (fun n => Y n l) (fun n => (hY n).2.2 l)
  set yσ : Fin m → F := fun l => limUnder atTop fun n => ρ (Y n l) with hyσ
  have ev : ∀ (Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) n,
      eval₂ ρ (fun l => ρ (Y n l)) Q = ρ (aeval (Y n) Q) := fun Q n => Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval ρ (Y n) Q
  have hT : ∀ Q : MvPolynomial (Fin m) (MvPolynomial (Fin e) A),
      Tendsto (fun n => ρ (aeval (Y n) Q)) atTop (𝓝 (eval₂ ρ yσ Q)) := by
    intro Q
    have := tendsto_eval₂ ρ Q (fun n l => ρ (Y n l)) yσ (fun l => (hvl l).1)
    simpa only [ev] using this
  have hsolσ : ∀ i, eval₂ ρ yσ (G' i) = 0 := by
    intro i
    refine tendsto_nhds_unique (hT (G' i)) (tendsto_zero_of_norm_le_pow _ θ h0 hθ1 (fun n => ?_))
    exact norm_eval₂Hom_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb σ hσ (n + 1) _ ((hY n).1 i)
  have hnear : ∀ l, ‖yσ l - ρ (y₀ l)‖ < 1 := by
    intro l
    have h1 := (hvl l).2 0
    have h2 := norm_eval₂Hom_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb σ hσ 1 _ (by rw [pow_one]; exact (hY 0).2.1 l)
    have hsplit : yσ l - ρ (y₀ l) = (yσ l - ρ (Y 0 l)) + ρ (Y 0 l - y₀ l) := by
      rw [map_sub]; ring
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt h1 (by rw [zero_add, pow_one]; exact hθ1)
    · exact lt_of_le_of_lt h2 (by rw [pow_one]; exact hθ1)
  obtain ⟨y, hy⟩ := hex ρ hρ
  have hyy : y = yσ := huniq ρ hρ y yσ (hsol ρ y hy.1) hy.2 hsolσ hnear
  rw [hfz ρ hρ y hy, hyy]
  exact hT z

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end ApproximateSolutions

section LimitHenselianFunction

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem isHenselianFunctionWithResidue_limUnder_coeff (I I₀ : Ideal A)
    (hθ : ∀ (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), ∃ θ : ℝ, ∃ h0 : 0 ≤ θ, θ < 1 ∧ I₀ ≤ closedBallIdeal π hπ.1 θ h0)
    {m : ℕ} (G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (z : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (b₀ : MvPolynomial (Fin e) A)
    (hG' : ∀ i, aeval y₀ (G' i) ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (hjac : ∀ i l, aeval y₀ (pderiv l (G' i)) - (if i = l then 1 else 0) ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (hz : aeval y₀ z - b₀ ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (Y : ℕ → Fin m → MvPolynomial (Fin e) A)
    (hY : ∀ n, (∀ i, aeval (Y n) (G' i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) ∧
      (∀ i, Y n i - y₀ i ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A)) ∧
      ∀ i, Y (n + 1) i - Y n i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1))
    (d : Fin e →₀ ℕ) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π : A →+* F => limUnder atTop fun n => π (coeff d (aeval (Y n) z))) (b₀.coeff d) := by
  classical
  set N : Finset (Fin e →₀ ℕ) := Finset.Iic d with hNdef
  have hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N := fun a ha b hb => Finset.mem_Iic.2 (hb.trans (Finset.mem_Iic.1 ha))
  have hdN : d ∈ N := Finset.mem_Iic.2 le_rfl
  let Gw : Fin m × N → MvPolynomial (Fin m × N) A := fun k => coeff (k.2 : Fin e →₀ ℕ) (evalTruncatedGenericPoint N (G' k.1))
  let y₀w : Fin m × N → A := fun k => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1)
  let zw : MvPolynomial (Fin m × N) A := coeff d (evalTruncatedGenericPoint N z)
  have hGw : ∀ k, aeval y₀w (Gw k) ∈ I := fun k => by
    simp only [Gw, y₀w]
    rw [aeval_coeff_evalTruncatedGenericPoint N hN y₀ (G' k.1) k.2 k.2.2]
    exact mem_map_C_iff.1 (hG' k.1) _
  have hJw : ∃ u : A, u * (Matrix.of fun i j => aeval y₀w (pderiv j (Gw i))).det - 1 ∈ I :=
    ⟨1, by rw [one_mul]; exact det_jacobian_evalTruncatedGenericPoint_sub_one_mem I N hN G' y₀ hjac⟩
  obtain ⟨q, eq, hq0, hqsol⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.exists_of_fintype_of_jacobian_unit (F := F) (I := I) Gw y₀w hGw hJw
  refine ⟨q, rename eq zw, ?_, ?_⟩
  · rw [aeval_rename]
    have : q.y₀ ∘ eq = y₀w := funext hq0
    rw [this]
    simp only [zw, y₀w]
    rw [aeval_coeff_evalTruncatedGenericPoint N hN y₀ z d hdN, ← coeff_sub]
    exact mem_map_C_iff.1 hz d
  · intro π hπ y hy
    show (limUnder atTop fun n => π (coeff d (aeval (Y n) z))) = _
    obtain ⟨θ, h0, hθ1, hb⟩ := hθ π hπ
    have hYl := fun k : Fin m × N =>
      tendsto_coeff_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb (fun n => Y n k.1) (fun n => (hY n).2.2 k.1) (k.2 : Fin e →₀ ℕ)
    set X : Fin m × N → F := fun k => limUnder atTop fun n => π (coeff (k.2 : Fin e →₀ ℕ) (Y n k.1)) with hX
    have ev : ∀ (W : MvPolynomial (Fin m × N) A) n,
        eval₂ π (fun k' : Fin m × N => π (coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1))) W =
          π (aeval (fun k' : Fin m × N => coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1)) W) :=
      fun W n => Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval π (fun k' : Fin m × N => coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1)) W
    have hT : ∀ W : MvPolynomial (Fin m × N) A, Tendsto
        (fun n => π (aeval (fun k' : Fin m × N => coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1)) W)) atTop
        (𝓝 (eval₂ π X W)) := by
      intro W
      have := tendsto_eval₂ π W (fun n k' => π (coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1))) X (fun k' => (hYl k').1)
      simpa only [ev] using this
    have hXsol : ∀ k, eval₂ π X (Gw k) = 0 := by
      intro k
      refine tendsto_nhds_unique (hT (Gw k)) (tendsto_zero_of_norm_le_pow _ θ h0 hθ1 (fun n => ?_))
      simp only [Gw]
      rw [aeval_coeff_evalTruncatedGenericPoint N hN (Y n) (G' k.1) k.2 k.2.2]
      exact norm_coeff_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb (n + 1) _ ((hY n).1 k.1) _
    have hXnear : ∀ k, ‖X k - π (y₀w k)‖ < 1 := by
      intro k
      have h1 := (hYl k).2 0
      have h2 := norm_coeff_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb 1 _ (by rw [pow_one]; exact (hY 0).2.1 k.1) (k.2 : Fin e →₀ ℕ)
      have hsplit : X k - π (y₀w k) = (X k - π (coeff (k.2 : Fin e →₀ ℕ) (Y 0 k.1))) +
          π (coeff (k.2 : Fin e →₀ ℕ) (Y 0 k.1 - y₀ k.1)) := by
        rw [coeff_sub, map_sub]; simp only [y₀w]; ring
      rw [hsplit]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt h1 (by rw [zero_add, pow_one]; exact hθ1)
      · exact lt_of_le_of_lt h2 (by rw [pow_one]; exact hθ1)
    have hX' : q.IsHenselSolution π (X ∘ eq.symm) := (hqsol π _).2
      ⟨fun k => by simpa [Function.comp_def] using hXsol k, fun k => by simpa using hXnear k⟩
    obtain ⟨y', -, huniq⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution q π hπ
    have hyX : y = X ∘ eq.symm := (huniq y hy).trans (huniq _ hX').symm
    rw [hyX, eval₂_rename]
    have hc : (X ∘ eq.symm) ∘ eq = X := by funext k; simp
    rw [hc]
    have := hT zw
    simp only [zw] at this
    simp only [aeval_coeff_evalTruncatedGenericPoint N hN _ z d hdN] at this
    exact this.limUnder_eq

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall

end LimitHenselianFunction

section HenselianRestrictedPowerSeries

open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.PushedBall.TateAlgebraHensel

theorem henselianFunctionIsRestrictedPowerSeries : HenselianFunctionIsRestrictedPowerSeries.{u} := by
  intro A _ I F _ _ _ e f b₀ hf
  classical
  obtain ⟨p, z, hz, hfz⟩ := hf
  obtain ⟨u, hu⟩ := p.hJ
  set G' := jacobianNormalizedSystem p.G p.y₀ u with hG'
  have hG'I : ∀ i, aeval p.y₀ (G' i) ∈ I.map (C : A →+* MvPolynomial (Fin e) A) :=
    aeval_jacobianNormalizedSystem_mem _ p.G p.y₀ u p.hG
  have hjacI := aeval_pderiv_jacobianNormalizedSystem_sub_mem (I.map (C : A →+* MvPolynomial (Fin e) A)) p.G p.y₀ u hu
  have hdetI := det_jacobian_jacobianNormalizedSystem_sub_one_mem (I.map (C : A →+* MvPolynomial (Fin e) A)) p.G p.y₀ u hu
  let s : Finset A := (Finset.univ.biUnion fun i => (aeval p.y₀ (G' i)).support.image
      fun d => coeff d (aeval p.y₀ (G' i))) ∪
    ((Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1).support.image fun d => coeff d ((Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1)
  let I₀ : Ideal A := Ideal.span (s : Set A)
  have hsI : ∀ g ∈ s, g ∈ I := by
    intro g hg
    simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hg
    rcases hg with ⟨i, -, d, -, rfl⟩ | ⟨d, -, rfl⟩
    · exact mem_map_C_iff.1 (hG'I i) d
    · exact mem_map_C_iff.1 hdetI d
  have hG'0 : ∀ i, aeval p.y₀ (G' i) ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A) := fun i =>
    mem_map_C_of_coeff_mem _ _ fun d hd => Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)))
  have hdet0 : (Desingularization.HenselianFunctions.jacobian G' p.y₀).det - 1 ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A) :=
    mem_map_C_of_coeff_mem _ _ fun d hd => Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hd)))
  obtain ⟨Y, hY⟩ :=
    Desingularization.HenselianFunctions.HenselLemma.exists_newton_sequence (I₀.map (C : A →+* MvPolynomial (Fin e) A)) G' 1 isUnit_one p.y₀ hdet0 hG'0
  have hθ : ∀ (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), ∃ θ : ℝ, ∃ h0 : 0 ≤ θ,
      θ < 1 ∧ I₀ ≤ closedBallIdeal π hπ.1 θ h0 :=
    fun π hπ => exists_span_le_closedBallIdeal I s hsI π hπ
  let p' : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot (MvPolynomial (Fin e) A) (I.map (C : A →+* MvPolynomial (Fin e) A)) :=
    { m := p.m, G := G', y₀ := p.y₀, hG := hG'I, hJ := ⟨1, by rw [one_mul]; exact hdetI⟩ }
  have huniq : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ →
      ∀ y y', (∀ i, eval₂ ρ y (G' i) = 0) → (∀ i, ‖y i - ρ (p.y₀ i)‖ < 1) →
      (∀ i, eval₂ ρ y' (G' i) = 0) → (∀ i, ‖y' i - ρ (p.y₀ i)‖ < 1) → y = y' := by
    intro ρ hρ y y' h1 h2 h3 h4
    obtain ⟨w, -, hw⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p' ρ hρ
    exact (hw y ⟨h1, h2⟩).trans (hw y' ⟨h3, h4⟩).symm
  have hex : ∀ ρ : MvPolynomial (Fin e) A →+* F, Desingularization.HenselianFunctions.IsAdmissible (I.map (C : A →+* MvPolynomial (Fin e) A)) ρ → ∃ y,
      (∀ i, eval₂ ρ y (p.G i) = 0) ∧ ∀ i, ‖y i - ρ (p.y₀ i)‖ < 1 := fun ρ hρ =>
    (Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p ρ hρ).exists
  refine ⟨fun π d => limUnder atTop fun n => π (coeff d (aeval (Y n) z)),
    fun d => isHenselianFunctionWithResidue_limUnder_coeff I I₀ hθ G' p.y₀ z b₀ hG'I hjacI hz Y hY d, fun π hπ => ?_⟩
  obtain ⟨θ, h0, hθ1, hb⟩ := hθ π hπ
  have hP : ∀ n, aeval (Y (n + 1)) z - aeval (Y n) z ∈
      (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1) :=
    fun n => Desingularization.HenselianFunctions.HenselLemma.aeval_sub_aeval_mem _ (Y n) (Y (n + 1)) (hY n).2.2 z
  have hcl := fun d => tendsto_coeff_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb (fun n => aeval (Y n) z) hP d
  have hbd : ∀ n d, ‖(limUnder atTop fun n => π (coeff d (aeval (Y n) z))) -
      π (coeff d (aeval (Y n) z))‖ ≤ θ ^ (n + 1) := fun n d => (hcl d).2 n
  refine ⟨fun d => ?_, tendsto_cofinite_zero_of_norm_sub_coeff_le π _ _ θ hθ1 hbd h0, fun σ hσ => ?_⟩
  · have h1 := hbd 0 d
    have h2 := hπ.1 (coeff d (aeval (Y 0) z))
    have e0 := IsUltrametricDist.norm_add_le_max
      ((limUnder atTop fun n => π (coeff d (aeval (Y n) z))) - π (coeff d (aeval (Y 0) z)))
      (π (coeff d (aeval (Y 0) z)))
    rw [sub_add_cancel] at e0
    refine e0.trans (max_le (h1.trans ?_) h2)
    rw [zero_add, pow_one]; exact hθ1.le
  · exact hasSum_of_tendsto_eval₂Hom π σ hσ _ _ θ h0 hθ1 hbd _
      (tendsto_eval₂Hom_aeval_of_approximateSolutions I I₀ f p.G G' p.y₀ z (fun ρ hρ y hy => hfz ρ hρ y hy) hex
        (fun ρ y h => eval₂_jacobianNormalizedSystem_eq_zero ρ p.G p.y₀ u y h) huniq Y hY π hπ θ h0 hθ1 hb σ hσ)

end Desingularization.LogResolution.PushedBall

end HenselianRestrictedPowerSeries
