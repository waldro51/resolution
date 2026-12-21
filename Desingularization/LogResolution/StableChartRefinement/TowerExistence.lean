module

public import Desingularization.LogResolution.StableChartRefinement.RelationNormBounds

@[expose] public section

section ChainStateMonicEquation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem eval₂_restrictPoint_map_inclusion (P : K →ₐ[k] F) {R : Subring K} (hR : R ≤ v.integer) {M M' : ℕ}
    (LoA : MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (z : Fin M → F) (z' : Fin M' → F) :
    MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR)) LoA) =
      MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) z) z' LoA := by
  rw [eval₂_map]
  congr 1
  rw [Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map, restrictPoint_comp_inclusion]

variable (𝒜 : ChartAtlas k K v)
variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem exists_monic_equation_of_chainState (hS₁ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (hμ0 : μ ≠ 0)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F) (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1) {q : ℕ} (hq : 0 < q)
    (LoA : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R jt)))
    (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (hLo : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le jt))) (LoA l) = LoV l)
    (hdeg : ∀ l, ∀ d ∈ (LoA l).support, d.degree < q)
    (hdegV : ∀ l, ∀ d ∈ (LoV l).support, d.degree < q)
    (hd : ∀ l, ∀ d ∈ (LoA l).support, ∀ a ∈ ((LoA l).coeff d).support, a.degree + d.degree ≤ q)
    (b : 𝒜.R j0) (θb : ℝ≥0)
    (hiso : ∀ z' : Fin M' → F, (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) z' (LoV l) = 0) →
      ‖Pk₁ P₀ (Fin.append z₀ z') b - Pk₂ P₀ (Fin.append z₀ z') b‖₊ ≤ θb) :
    ∃ (N : ℕ) (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F), (∀ j, IsPresentedFunction (groundPolynomial 𝒜.gr v.integer M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer M) (c j)) ∧
      (∀ j : Fin N, ‖c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀)‖₊ ≤ θb ^ (N - j)) ∧
      ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) → ∀ z' : Fin M' → F,
        (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) →
        (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ N +
          ∑ j : Fin N, c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) *
            (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ (j : ℕ) = 0 := by
  obtain ⟨N, c, hc, hroot⟩ := exists_monic_equation_of_homogenize_relations (F := F) (𝒜.R jt) (𝒜.R_le jt) ⟨μ, hμ⟩ hq LoA hdeg _ (isPresentedFunction_chainDifference 𝒜 hS₁ hS₂ b)
  set μV : v.integer := ⟨μ, 𝒜.R_le jt hμ⟩
  have hval : ∀ (P : K →ₐ[k] F) (z : Fin M → F) (j : Fin N),
      c j ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z).comp (scaledMapToValuationInteger (𝒜.R_le jt) μV)) =
        c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * z l) := by
    intro P z j; rw [evalPoint_comp_scaledMapToValuationInteger, restrictPoint_comp_inclusion]; rfl
  have hadmP : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) →
      Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) M) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * z l) := fun P hP z hz =>
    PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (PointExtension.restrictPoint_mem_centredPoints 𝒜 hP jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (PointExtension.norm_restrictPoint_le_one hP _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hz l)
  have hsolV : ∀ (P : K →ₐ[k] F) (z : Fin M → F) (z' : Fin M' → F),
      (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) ↔
        ∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) z) z' (LoA l) = 0 := by
    intro P z z'
    simp only [← hLo, eval₂_restrictPoint_map_inclusion P (𝒜.R_le jt)]
  refine ⟨N, fun j ω => c j (ω.comp (scaledMapToValuationInteger (𝒜.R_le jt) μV)),
    fun j => isPresentedFunction_comp_of_isHenselianMap (isHenselianMap_comp_scaledMapToValuationInteger (𝒜.R_le jt) (groundField_le_chartRing 𝒜 jt) μV) (hc j), fun j => ?_, ?_⟩
  · beta_reduce
    rw [hval]
    refine (forall_nnnorm_root_le_iff N (fun i => c i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * z₀ l)) θb).1 ?_ j
    intro w hw
    obtain ⟨σ', hrel, rfl⟩ := (hroot _ _ (hadmP P₀ hP₀ z₀ hz₀) w).1 hw
    obtain ⟨z', rfl, hsol⟩ := exists_solution_of_homogenize_relation (F := F) ⟨μ, hμ⟩ LoA hd (restrictPoint P₀ (𝒜.R jt)) (apply_ne_zero_of_isIsometricPoint hP₀ hμ0) z₀ σ' hrel
    have hle := nnnorm_le_one_of_relation P₀ hP₀ (𝒜.R_le jt) LoA hdeg z₀ hz₀ z' hsol
    have hap : ∀ l, ‖Fin.append z₀ z' l‖ ≤ 1 := fun l => by
      have := nnnorm_append_le z₀ z' 1 (fun l => by have := hz₀ l; exact_mod_cast this) hle l
      exact_mod_cast this
    have e1 := chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P₀ hP₀ _ hap
    rw [← append_const_mul] at e1
    rw [show (restrictPoint P₀ (𝒜.R jt)) ⟨μ, hμ⟩ = P₀ μ from rfl, e1]
    exact hiso z' ((hsolV P₀ z₀ z').2 hsol)
  · intro P hP z hz z' hz'
    have hsol := (hsolV P z z').1 hz'
    have hle := nnnorm_le_one_of_relation P hP le_rfl LoV hdegV z hz z' hz'
    have hap : ∀ l, ‖Fin.append z z' l‖ ≤ 1 := fun l => by
      have := nnnorm_append_le z z' 1 (fun l => by have := hz l; exact_mod_cast this) hle l
      exact_mod_cast this
    have hr := (hroot _ _ (hadmP P hP z hz) _).2 ⟨_, eval_homogenize_relation_eq_zero_of_solution ⟨μ, hμ⟩ LoA hd (restrictPoint P (𝒜.R jt)) z z' hsol, rfl⟩
    have e1 := chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P hP _ hap
    rw [← append_const_mul] at e1
    simp only [show (restrictPoint P (𝒜.R jt)) ⟨μ, hμ⟩ = P μ from rfl, e1] at hr
    simpa only [hval] using hr

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChainStateMonicEquation

section DescendedCoefficients

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {I : Ideal A}

theorem isPresentedFunction_pow {f : (A →+* F) → F} (hf : IsPresentedFunction gA I f) (n : ℕ) : IsPresentedFunction gA I (fun π => f π ^ n) := by
  induction n with
  | zero => exact ⟨1, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const 1) fun π _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (mul ha hb) fun π _ => by simp only [pow_succ]⟩

theorem isPresentedFunction_sum {ι : Type} (s : Finset ι) (g : ι → (A →+* F) → F) (hg : ∀ j, IsPresentedFunction gA I (g j)) :
    IsPresentedFunction gA I (fun π => ∑ j ∈ s, g j π) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const 0) fun π _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := hg a
    exact ⟨_, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (add hy hx) fun π _ => by rw [Finset.sum_insert ha]⟩
end

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_descended_coeffs_of_nnnorm_le_pow (hγ : ∀ c ∈ γg, c ≠ 0 → v c = 1) {M N : ℕ} (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F)
    (hc : ∀ j, IsPresentedFunction (groundPolynomial γg v.integer M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer M) (c j)) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F)
    (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) z₀) (θb : ℝ≥0) (hK2 : ∀ j : Fin N, ‖c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀)‖₊ ≤ θb ^ (N - j))
    (ϖ : K) (hϖ1 : v ϖ ≤ 1) (hθϖ : θb < v ϖ) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) :
    ∃ ρb : ℝ≥0, ρb < 1 ∧ ∀ ν'' : K, ρb < v ν'' → v ν'' ≤ 1 → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
      ∀ (R : Subring K), R ≤ v.integer → γg.toSubring ≤ R → (↑S : Set K) ⊆ R →
        ∃ f' : Fin N → (MvPolynomial (Fin M) R →+* F) → F, (∀ j, IsPresentedFunctionWithResidue (groundPolynomial γg R M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) (f' j) 0) ∧
          ∀ (j : Fin N) (P : K →ₐ[k] F) (z : Fin M → F), IsIsometricPoint v P → (∀ i, ‖z i‖ ≤ 1) →
            c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) = P (ϖ ^ (N - j)) * f' j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun i => P ν'' * z i) := by
  classical
  have hD := fun j : Fin N => exists_presentedFunction_descent hγ (c j) (hc j) P₀ hP₀ z₀ hz₀ _ (ϖ ^ (N - j))
    (by rw [map_pow]; exact pow_le_one₀ zero_le hϖ1) (hK2 j)
    (by rw [map_pow]; exact pow_lt_pow_left₀ hθϖ zero_le (by omega)) hr
  choose ρj hρj hSj using hD
  refine ⟨Finset.univ.sup ρj, (Finset.sup_lt_iff (by simp)).2 fun j _ => hρj j, fun ν'' hν hν1 => ?_⟩
  have hS' := fun j : Fin N => hSj j ν'' (lt_of_le_of_lt (Finset.le_sup (f := ρj) (Finset.mem_univ j)) hν) hν1
  choose S hS1 hS2 using hS'
  refine ⟨Finset.univ.biUnion S, fun r hr' => ?_, fun R hR hγR hSR => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hr'
    exact hS1 j r hj
  have hf := fun j : Fin N => hS2 j R hR hγR fun r hr' => hSR (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hr'⟩)
  choose f' hf'0 hf'e using hf
  exact ⟨f', hf'0, fun j P z hP hz => hf'e j P z hP hz⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end DescendedCoefficients

section HenselianMapsOfSplitVariables

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {K : Type u} [Field K] {γg : Subfield K} {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem isHenselianMap_splitVariables (R : Subring K) {M M' : ℕ} (μ : R) (q : ℕ)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    IsHenselianMap (F := F) ((groundPolynomial γg R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (groundPolynomial γg R (M + M'))
      ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M'))
      ((algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)).comp C) C
      (fun χ => χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables)) := by
  refine isHenselianMap_comp_ringHom _ (fun p hp => ?_)
    (fun c => ⟨c, by simp only [splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl⟩)
    (by
      unfold groundPolynomial
      rw [Subring.map_map, Subring.map_map]
      congr 1
      exact RingHom.ext fun c => by simp only [splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl)
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M') ≤ ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap (MvPolynomial (Fin M) R)
      (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo))).comap
      ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have key : ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) (C r) =
        algebraMap (MvPolynomial (Fin M) R)
          (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) (C r) := by
      simp only [splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl
    rw [key]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r, hr, rfl⟩))
  exact hle hp

theorem isHenselianMap_algebraMap (R : Subring K) {M M' : ℕ} (μ : R) (q : ℕ)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    IsHenselianMap (F := F) ((groundPolynomial γg R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (groundPolynomial γg R M)
      ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M)
      ((algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)).comp C) C
      (fun χ => χ.comp (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo))) :=
  isHenselianMap_comp_ringHom _ (fun _ hp => Ideal.mem_map_of_mem _ hp) (fun c => ⟨c, rfl⟩) rfl

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end HenselianMapsOfSplitVariables

section IntegralRelationNormBound

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

variable {M M' : ℕ} {j0 jt : 𝒜.ι} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin (M + M') → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin (M + M')) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin (M + M') → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem nnnorm_append_sub_le_of_integral_relation (hS₁ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F) (hz₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) z₀)
    {q : ℕ} (hq : 0 < q) (LoV : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (hdegV : ∀ l, ∀ d ∈ (LoV l).support, d.degree < q) (b : 𝒜.R j0) (N : ℕ)
    (c : Fin N → (MvPolynomial (Fin M) v.integer →+* F) → F)
    (hSolutionBound : ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ z : Fin M → F, (∀ l, ‖z l‖ ≤ 1) → ∀ z' : Fin M' → F,
        (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) z' (LoV l) = 0) →
        (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ N +
          ∑ j : Fin N, c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) *
            (Pk₁ P (Fin.append z z') b - Pk₂ P (Fin.append z z') b) ^ (j : ℕ) = 0)
    {j5 : 𝒜.ι} (h5 : 𝒜.le jt j5) {ν'' : K} (hν5 : IsSeenByPoints F 𝒜 j5 ν'') (hν0 : ν'' ≠ 0) (hμ5 : IsSeenByPoints F 𝒜 j5 (μ / ν''))
    (ϖ : K) (hϖ5 : IsSeenByPoints F 𝒜 j5 ϖ)
    (f' : Fin N → (MvPolynomial (Fin M) (𝒜.R j5) →+* F) → F) (hf'0 : ∀ j, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j5) M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) (f' j) 0)
    (hf'e : ∀ (j : Fin N) (P : K →ₐ[k] F) (z : Fin M → F), IsIsometricPoint v P → (∀ i, ‖z i‖ ≤ 1) →
      c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) z) = P (ϖ ^ (N - j)) * f' j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j5)) fun i => P ν'' * z i))
    (Lo5 : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R j5)))
    (hLo5 : ∀ l, MvPolynomial.map (MvPolynomial.map (Subring.inclusion (𝒜.R_le j5))) (Lo5 l) = LoV l)
    (hdeg5 : ∀ l, ∀ d ∈ (Lo5 l).support, d.degree < q)
    (hd5 : ∀ l, ∀ d ∈ (Lo5 l).support, ∀ a ∈ ((Lo5 l).coeff d).support, a.degree + d.degree ≤ q) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ρ * v ν'' ≤ 1 → ∀ π ∈ 𝒜.centredPoints F j5, ∀ (z : Fin M → F) (z' : Fin M' → F),
      (∀ l, ‖z l‖₊ ≤ ρ) → (∀ l, ‖z' l‖₊ ≤ ρ) → (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo5 l) = 0) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R j5,
      ‖Mk₁ (Fin.append z z') (π.comp (Subring.inclusion h0)) b -
        Mk₂ (Fin.append z z') (π.comp (Subring.inclusion h0)) b‖₊ ≤ v ϖ := by
  classical
  obtain ⟨hνm, hνn⟩ := hν5
  obtain ⟨hμm, hμn5⟩ := hμ5
  obtain ⟨hϖm, hϖn⟩ := hϖ5
  set ν5 : 𝒜.R j5 := ⟨ν'', hνm⟩
  obtain ⟨hfree, hfin⟩ := free_and_finite_quotient_relationIdeal ν5 hq Lo5 hdeg5
  set A5 := MvPolynomial (Fin M) (𝒜.R j5)
  set E5 := MvPolynomial (Fin M') A5 ⧸ relationIdeal ν5 q Lo5
  set φE5 : MvPolynomial (Fin (M + M')) (𝒜.R j5) →+* E5 := (Ideal.Quotient.mk (relationIdeal ν5 q Lo5)).comp splitVariables
  set resc := rescalePoint (K := K) (F := F) (R := 𝒜.R jt) (R' := 𝒜.R j5) (𝒜.le_R jt j5 h5) (e := M + M')
    (⟨μ / ν'', hμm⟩ : 𝒜.R j5)
  set G : (E5 →+* F) → F := fun χ => chainDifference 𝒜 hS₁ hS₂ b (resc (χ.comp φE5))
  set cb : Fin N → (A5 →+* F) → F := fun j π' => π' (C ⟨ϖ ^ (N - j), pow_mem hϖm _⟩) * f' j π'
  set Φ : (E5 →+* F) → F := fun χ => G χ ^ N + ∑ j : Fin N, cb j (χ.comp (algebraMap A5 E5)) * G χ ^ (j : ℕ)
  have hG : IsPresentedFunction ((groundPolynomial 𝒜.gr (𝒜.R j5) M).map (algebraMap A5 E5)) ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M).map (algebraMap A5 E5)) G :=
    isPresentedFunction_comp_of_isHenselianMap (isHenselianMap_comp (isHenselianMap_splitVariables (𝒜.R j5) ν5 q Lo5) (isHenselianMap_rescalePoint v (𝒜.R_le j5) (𝒜.le_R jt j5 h5) (groundField_le_chartRing 𝒜 jt) (e := M + M') (⟨μ / ν'', hμm⟩ : 𝒜.R j5))) (isPresentedFunction_chainDifference 𝒜 hS₁ hS₂ b)
  have hcb : ∀ j, IsPresentedFunction (groundPolynomial 𝒜.gr (𝒜.R j5) M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) (cb j) := fun j => isPresentedFunction_mul ⟨_, const _⟩ ⟨0, hf'0 j⟩
  have hΦ : IsPresentedFunction ((groundPolynomial 𝒜.gr (𝒜.R j5) M).map (algebraMap A5 E5)) ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M).map (algebraMap A5 E5)) Φ :=
    isPresentedFunction_add (isPresentedFunction_pow hG N) (isPresentedFunction_sum Finset.univ _ fun j =>
      isPresentedFunction_mul (isPresentedFunction_comp_of_isHenselianMap (isHenselianMap_algebraMap (𝒜.R j5) ν5 q Lo5) (hcb j)) (isPresentedFunction_pow hG j))
  obtain ⟨Nd, d, hd, hdroot⟩ := presentedFunctionFiniteExt _ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) E5 Φ hΦ
  have hGval : ∀ (π' : 𝒜.R j5 →+* F) (z : Fin M → F) (z' : Fin M' → F) (χ : E5 →+* F),
      χ.comp φE5 = Desingularization.HenselianFunctions.evalPoint π' (Fin.append (fun i => π' ν5 * z i) (fun i => π' ν5 * z' i)) →
      G χ = chainDifference 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint (π'.comp (Subring.inclusion (𝒜.le_R jt j5 h5)))
        fun l => π' ⟨μ, 𝒜.le_R jt j5 h5 hμ⟩ * Fin.append z z' l) := by
    intro π' z z' χ hχ
    simp only [G, hχ, append_const_mul, resc, rescalePoint_evalPoint]
    congr 2
    funext l
    rw [← mul_assoc, ← map_mul]
    congr 2
    exact Subtype.ext (div_mul_cancel₀ μ hν0)
  have hπ₀ := isAdmissible_and_isTestPoint_scaled 𝒜 hP₀ hz₀ j5 ν5 hν0
  have hΦ0 : ∀ χ : E5 →+* F, χ.comp (algebraMap A5 E5) = Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R j5)) (fun l => P₀ ν'' * z₀ l) →
      Φ χ = 0 := by
    intro χ hχ
    obtain ⟨σ', hrel, hcomp⟩ := exists_eval_eq_zero_of_quotient_relationIdeal_hom ν5 q Lo5 (restrictPoint P₀ (𝒜.R j5)) _ χ hχ
    obtain ⟨z', hσ', hsol⟩ := exists_solution_of_homogenize_relation (F := F) ν5 Lo5 hd5 (restrictPoint P₀ (𝒜.R j5)) (apply_ne_zero_of_isIsometricPoint hP₀ hν0) z₀ σ' hrel
    subst hσ'
    have hsolV : ∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) z' (LoV l) = 0 := fun l => by
      rw [← hLo5, eval₂_restrictPoint_map_inclusion P₀ (𝒜.R_le j5)]; exact hsol l
    have hle := nnnorm_le_one_of_relation P₀ hP₀ le_rfl LoV hdegV z₀ hz₀.1 z' hsolV
    have hap : ∀ l, ‖Fin.append z₀ z' l‖ ≤ 1 := fun l => by
      have := nnnorm_append_le z₀ z' 1 (fun l => by have := hz₀.1 l; exact_mod_cast this) hle l
      exact_mod_cast this
    have hGχ := hGval (restrictPoint P₀ (𝒜.R j5)) z₀ z' χ hcomp
    rw [restrictPoint_comp_inclusion] at hGχ
    have e1 := chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P₀ hP₀ _ hap
    have hcb0 : ∀ j, cb j (χ.comp (algebraMap A5 E5)) = c j (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) z₀) := by
      intro j
      rw [hχ, hf'e j P₀ z₀ hP₀ hz₀.1]
      simp only [cb, Desingularization.HenselianFunctions.evalPoint]
      congr 1
      exact eval₂_C _ _ _
    have := hSolutionBound P₀ hP₀ z₀ hz₀.1 z' hsolV
    simp only [Φ, hcb0]
    rw [hGχ]
    exact e1 ▸ this
  have hd0 : ∀ i, ∀ π', Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j5) M) π' → d i π' = 0 := by
    intro i
    have h1 := (forall_nnnorm_root_le_iff Nd (fun i => d i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R j5)) fun l => P₀ ν'' * z₀ l)) 0).1
      (fun w hw => by
        obtain ⟨χ, hχ, rfl⟩ := (hdroot _ hπ₀.1 w).1 hw
        rw [hΦ0 χ hχ, nnnorm_zero]) i
    rw [zero_pow (by omega)] at h1
    have h2 : d i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R j5)) fun l => P₀ ν'' * z₀ l) = 0 :=
      nnnorm_eq_zero.1 (le_antisymm h1 zero_le)
    exact eq_of_eq_at_isTestPoint v (𝒜.R j5) (𝒜.R_le j5) (𝒜.normal j5) (hd i) (g := fun _ => 0)
      ⟨0, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const 0) fun _ _ => by simp⟩ _ hπ₀.1 hπ₀.2 (by rw [h2])
  intro ρ hρ hρν π hπ z z' hz hz' hrel h0
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hνm (hνn π hπ) hρν hz
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  obtain ⟨χr, hχr, hcompr⟩ := exists_quotient_relationIdeal_hom_of_eval_eq_zero ν5 q Lo5 π (fun i => π ν5 * z i) (fun i => π ν5 * z' i)
    (eval_homogenize_relation_eq_zero_of_solution ν5 Lo5 hd5 π z z' hrel)
  have hroot := (hdroot _ hadm (Φ χr)).2 ⟨χr, hχr, rfl⟩
  simp only [hd0 _ _ hadm, zero_mul, Finset.sum_const_zero, add_zero] at hroot
  have hΦr : Φ χr = 0 := by
    by_cases hN : Nd = 0
    · subst hN; simp at hroot
    · exact (pow_eq_zero_iff hN).1 hroot
  have hcbr : ∀ j : Fin N, ‖cb j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)‖₊ ≤ (v ϖ) ^ (N - j) := by
    intro j
    simp only [cb]
    rw [nnnorm_mul]
    have e1 : ‖(Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i) (C ⟨ϖ ^ (N - j), pow_mem hϖm _⟩)‖₊ = v ϖ ^ (N - j) := by
      have := (isSeenByPoints_pow 𝒜 ⟨hϖm, hϖn⟩ (N - j)).2 π hπ
      simpa [Desingularization.HenselianFunctions.evalPoint, map_pow] using this
    rw [e1]
    have e2 := (norm_sub_lt_one_and_norm_le_one (hf'0 j) _ hadm).1
    simp only [map_zero, sub_zero] at e2
    have e3 : ‖f' j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)‖₊ ≤ 1 := by
      have := e2.le; exact_mod_cast this
    calc v ϖ ^ (N - j) * ‖f' j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)‖₊ ≤ v ϖ ^ (N - j) * 1 :=
          mul_le_mul_of_nonneg_left e3 zero_le
      _ = _ := mul_one _
  have hGr := (forall_nnnorm_root_le_iff N (fun j => cb j (Desingularization.HenselianFunctions.evalPoint π fun i => π ν5 * z i)) (v ϖ)).2 hcbr (G χr) (by
    have := hΦr; simp only [Φ] at this; rw [hχr] at this; exact this)
  rw [hGval π z z' χr hcompr] at hGr
  have hπt := PointExtension.comp_inclusion_mem_centredPoints 𝒜 h5 hπ
  have e3 := sub_eq_chainDifference_evalPoint 𝒜 hS₁ hS₂ b ρ hρ _ hπt (Fin.append z z') (nnnorm_append_le z z' ρ hz hz') hS₁.h0t
  have e4 : π.comp (Subring.inclusion h0) =
      (π.comp (Subring.inclusion (𝒜.le_R jt j5 h5))).comp (Subring.inclusion hS₁.h0t) := rfl
  rw [e4, e3]
  exact hGr

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end IntegralRelationNormBound

section MonomialUnitTowers

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable (F : Type u) [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v)

def HasMonomialUnitForm (j : 𝒜.ι) (ψ : K) : Prop :=
  (v ψ ≤ 1 → ψ ∈ 𝒜.R j) ∧ ∃ u ∈ 𝒜.R j, v u = 1 ∧ ∃ a : K → ℤ, ψ = u * ∏ y ∈ 𝒜.X j, y ^ a y

variable {F 𝒜}

theorem exists_le_isSeenByPoints_hasMonomialUnitForm (i : 𝒜.ι) (Ψs Ψe : Finset K) (hΨs : ∀ ψ ∈ Ψs, v ψ ≤ 1) (hΨe : 0 ∉ Ψe) :
    ∃ j, 𝒜.le i j ∧ (∀ ψ ∈ Ψs, IsSeenByPoints F 𝒜 j ψ) ∧ ∀ ψ ∈ Ψe, HasMonomialUnitForm 𝒜 j ψ := by
  classical
  obtain ⟨j, hij, hj⟩ := 𝒜.elu i (Ψs.erase 0 ∪ Ψe) (by simp [hΨe])
  refine ⟨j, hij, fun ψ hψ => ?_, fun ψ hψ => hj ψ (Finset.mem_union_right _ hψ)⟩
  by_cases h0 : ψ = 0
  · subst h0
    exact ⟨(𝒜.R j).zero_mem, fun π _ => by
      have : (⟨0, (𝒜.R j).zero_mem⟩ : 𝒜.R j) = 0 := rfl
      rw [this, map_zero]; simp⟩
  obtain ⟨h1, u, hu, hv, a, ha⟩ := hj ψ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h0, hψ⟩))
  have hR := h1 (hΨs ψ hψ)
  exact ⟨hR, fun π hπ => PointExtension.nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ hR hu hv a ha⟩

variable (F 𝒜)
variable {e n : ℕ}

def IsTowerLevel (ℓ : Fin n → ParametrizedPointMap k v F e) (i j : 𝒜.ι) (ν : Option (Fin n) → K) (X : Finset K) (r : ℝ≥0)
    (Ψe : Finset K) : Prop :=
  𝒜.le i j ∧ r < v (ν none) ∧ v (ν none) < 1 ∧ IsSeenByPoints F 𝒜 j (ν none) ∧ (∀ x ∈ X, IsSeenByPoints F 𝒜 j (x / ν none)) ∧
  (∀ a, r < v (ν (some a)) ∧ v (ν (some a)) < v (ν none) ∧ LetterExtends F 𝒜 (ℓ a) i j (ν (some a)) ∧
    (∀ x ∈ X, UnitDescendsToChart 𝒜.gr (ℓ a) (𝒜.R j) x (ν (some a))) ∧ (∀ x ∈ X, IsSeenByPoints F 𝒜 j (x / ν (some a))) ∧
    IsSeenByPoints F 𝒜 j (ν (some a) / ν none)) ∧
  ∀ ψ ∈ Ψe, HasMonomialUnitForm 𝒜 j ψ

def IsTower (ℓ : Fin n → ParametrizedPointMap k v F e) (Ψg : Finset K) (Ψ : ℕ → 𝒜.ι → Finset K) (i : 𝒜.ι) (N : ℕ)
    (j : ℕ → 𝒜.ι) (ν : ℕ → Option (Fin n) → K) : Prop :=
  j 0 = i ∧ ∀ l < N, IsTowerLevel F 𝒜 ℓ (j l) (j (l+1)) (ν l) (chosenBelow ν l) (maxValueBelow v ν l) (Ψ l (j l)) ∧
    ∀ ψ ∈ Ψg, IsSeenByPoints F 𝒜 (j (l+1)) ψ

variable {F 𝒜}

theorem isTower_valuation_chosenBelow_pos_lt_one {ℓ : Fin n → ParametrizedPointMap k v F e} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsTower F 𝒜 ℓ Ψg Ψ i N j ν) :
    ∀ x ∈ chosenBelow ν N, 0 < v x ∧ v x < 1 := by
  intro x hx
  obtain ⟨l', hl', a, rfl⟩ := mem_chosenBelow_iff.1 hx
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := (hT.2 l' hl').1
  cases a with
  | none => exact ⟨lt_of_le_of_lt zero_le h1, h2⟩
  | some a => exact ⟨lt_of_le_of_lt zero_le (h3 a).1, (h3 a).2.1.trans h2⟩

theorem isTower_maxValueBelow_lt_one {ℓ : Fin n → ParametrizedPointMap k v F e} {Ψg : Finset K} {Ψ : ℕ → 𝒜.ι → Finset K} {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsTower F 𝒜 ℓ Ψg Ψ i N j ν) : maxValueBelow v ν N < 1 :=
  (Finset.sup_lt_iff (by simp)).2 fun x hx => (isTower_valuation_chosenBelow_pos_lt_one hT x hx).2

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end MonomialUnitTowers

section TowerExistence

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable {𝒜 : ChartAtlas k K v} {e n : ℕ}

theorem exists_isTower_succ (hE : LetterExtendsUpTower.{u}) (hL : HasIsometricGaussPoints k v F)
    (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b)
    (ℓ : Fin n → ParametrizedPointMap k v F e) (hℓ : ∀ a, (ℓ a).gr = 𝒜.gr) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀) (Ψg : Finset K) (hΨg : ∀ ψ ∈ Ψg, v ψ ≤ 1)
    (Ψ : ℕ → 𝒜.ι → Finset K) (hΨ : ∀ l i', 0 ∉ Ψ l i') {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsTower F 𝒜 ℓ Ψg Ψ i N j ν) (r' : ℝ≥0) (hr' : r' < 1)
    (hrr : maxValueBelow v ν N ≤ r') (Ψ' : K → Finset K) (hΨ' : ∀ τ, ∀ ψ ∈ Ψ' τ, v ψ ≤ 1) :
    ∃ j' ν', IsTower F 𝒜 ℓ Ψg Ψ i (N+1) j' ν' ∧ (∀ l ≤ N, j' l = j l) ∧ (∀ l < N, ν' l = ν l) ∧
      r' < v (ν' N none) ∧ ∀ ψ ∈ Ψ' (ν' N none), IsSeenByPoints F 𝒜 (j' (N+1)) ψ := by
  classical
  have hX0 : ∀ x ∈ chosenBelow ν N, x ≠ 0 := fun x hx h => by
    have := (isTower_valuation_chosenBelow_pos_lt_one hT x hx).1; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hXr : ∀ x ∈ chosenBelow ν N, v x ≤ r' := fun x hx => (valuation_le_maxValueBelow (v := v) hx).trans hrr
  obtain ⟨μ, j₀, hj₀, hμ, hall⟩ := exists_letterExtends_unitDescendsToChart (k := k) (K := K) (v := v) (F := F) (𝒜 := 𝒜) (Λ := Fin n)
    (eΛ := fun _ => e) hE hL hden ℓ hℓ P₀ hP₀ (fun _ => s₀) (fun _ => hs₀)
    (j N) (chosenBelow ν N) hX0 r' hr' hXr Finset.univ
  have hm : max r' (Finset.univ.sup fun a => v (μ a)) < 1 :=
    max_lt hr' ((Finset.sup_lt_iff (by simp)).2 fun a _ => (hμ a (Finset.mem_univ a)).2)
  obtain ⟨τ, hτ1, hτ2⟩ := hden _ 1 hm le_rfl
  have hrτ : r' < v τ := lt_of_le_of_lt (le_max_left _ _) hτ1
  have hμτ : ∀ a, v (μ a) < v τ := fun a =>
    lt_of_le_of_lt ((Finset.le_sup (f := fun a => v (μ a)) (Finset.mem_univ a)).trans (le_max_right _ _)) hτ1
  have hτ0 : 0 < v τ := lt_of_le_of_lt zero_le hrτ
  set Ψs := Ψg ∪ Ψ' τ ∪ {τ} ∪ Finset.univ.image (fun a => μ a / τ) ∪ (chosenBelow ν N).image (fun x => x / τ)
  have hΨs : ∀ ψ ∈ Ψs, v ψ ≤ 1 := by
    intro ψ hψ
    simp only [Ψs, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with (((h | h) | rfl) | ⟨a, rfl⟩) | ⟨x, hx, rfl⟩
    · exact hΨg ψ h
    · exact hΨ' τ ψ h
    · exact hτ2.le
    · rw [map_div₀, div_le_one₀ hτ0]; exact (hμτ a).le
    · rw [map_div₀, div_le_one₀ hτ0]; exact ((valuation_le_maxValueBelow (v := v) hx).trans hrr).trans hrτ.le
  obtain ⟨j₁, hj₁, hseen, hUnitTimesMonomial⟩ := exists_le_isSeenByPoints_hasMonomialUnitForm (F := F) j₀ Ψs (Ψ N (j N)) hΨs (hΨ N (j N))
  have hs : ∀ ψ, ψ ∈ Ψs → IsSeenByPoints F 𝒜 j₁ ψ := hseen
  refine ⟨fun l => if l = N + 1 then j₁ else j l, fun l => if l = N then (fun o => o.elim τ μ) else ν l,
    ⟨?_, ?_⟩, fun l hl => by simp [show l ≠ N + 1 by omega], fun l hl => by simp [show l ≠ N by omega], ?_, ?_⟩
  · simp [hT.1]
  · intro l hl
    have hX : chosenBelow (fun l => if l = N then (fun o : Option (Fin n) => o.elim τ μ) else ν l) l = chosenBelow ν l :=
      chosenBelow_congr fun l' hl' => by simp [show l' ≠ N by omega]
    have hr : maxValueBelow v (fun l => if l = N then (fun o : Option (Fin n) => o.elim τ μ) else ν l) l = maxValueBelow v ν l := by
      simp only [maxValueBelow, hX]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | hl
    · simp only [show l ≠ N + 1 by omega, show l + 1 ≠ N + 1 by omega, show l ≠ N by omega, if_false, hX, hr]
      exact hT.2 l hl
    · subst hl
      simp only [show l ≠ l + 1 by omega, if_true, hX, hr]
      refine ⟨⟨𝒜.le_trans _ _ _ hj₀ hj₁, lt_of_le_of_lt hrr hrτ, hτ2,
        hs _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self τ)))),
        fun x hx => hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)), fun a => ?_, hUnitTimesMonomial⟩,
        fun ψ hψ => hs ψ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hψ))))⟩
      obtain ⟨h1, h2, h3⟩ := hall j₁ hj₁ a (Finset.mem_univ a)
      exact ⟨lt_of_le_of_lt hrr (hμ a (Finset.mem_univ a)).1, hμτ a, h1, h2, h3,
        hs _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ a))))⟩
  · simpa using hrτ
  · intro ψ hψ
    simp only [if_true, Option.elim] at hψ ⊢
    exact hs ψ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hψ))))

theorem exists_isTower_add (hE : LetterExtendsUpTower.{u}) (hL : HasIsometricGaussPoints k v F)
    (hden : ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ r : K, a < v r ∧ v r < b)
    (ℓ : Fin n → ParametrizedPointMap k v F e) (hℓ : ∀ a, (ℓ a).gr = 𝒜.gr) (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin e → F)
    (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀) (Ψg : Finset K) (hΨg : ∀ ψ ∈ Ψg, v ψ ≤ 1)
    (Ψ : ℕ → 𝒜.ι → Finset K) (hΨ : ∀ l i', 0 ∉ Ψ l i') {i : 𝒜.ι} {N : ℕ}
    {j : ℕ → 𝒜.ι} {ν : ℕ → Option (Fin n) → K} (hT : IsTower F 𝒜 ℓ Ψg Ψ i N j ν) :
    ∀ d : ℕ, ∃ j' ν', IsTower F 𝒜 ℓ Ψg Ψ i (N + d) j' ν' ∧ (∀ l ≤ N, j' l = j l) ∧ (∀ l < N, ν' l = ν l) := by
  intro d
  induction d with
  | zero => exact ⟨j, ν, hT, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ d IH =>
    obtain ⟨j', ν', hT', hj', hν'⟩ := IH
    obtain ⟨j'', ν'', hT'', hj'', hν'', -, -⟩ := exists_isTower_succ hE hL hden ℓ hℓ P₀ hP₀ s₀ hs₀ Ψg hΨg Ψ hΨ hT' _
      (isTower_maxValueBelow_lt_one hT') le_rfl (fun _ => ∅) (fun _ _ h => absurd h (Finset.notMem_empty _))
    exact ⟨j'', ν'', hT'', fun l hl => (hj'' l (by omega)).trans (hj' l hl),
      fun l hl => (hν'' l (by omega)).trans (hν' l hl)⟩

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem isTower_zero (ℓ : Fin n → ParametrizedPointMap k v F e) (Ψg : Finset K) (Ψ : ℕ → 𝒜.ι → Finset K) (i : 𝒜.ι) :
    IsTower F 𝒜 ℓ Ψg Ψ i 0 (fun _ => i) (fun _ _ => 1) :=
  ⟨rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end TowerExistence
