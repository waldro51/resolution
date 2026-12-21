module

public import Desingularization.LogResolution.StableChartRefinement.Homogenization
public import Desingularization.HenselianFunctions.MonicPowersQuotientFree

@[expose] public section

section RelationIdealQuotient

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {R : Type u} [CommRing R] {M M' : ℕ}

noncomputable def relationIdeal (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    Ideal (MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :=
  Ideal.span (Set.range fun l => X l ^ q + homogenize μ q (Lo l))

noncomputable def splitVariables : MvPolynomial (Fin (M + M')) R →+* MvPolynomial (Fin M') (MvPolynomial (Fin M) R) :=
  eval₂Hom (C.comp C) (Fin.append (fun i => C (X i)) (fun i => X i))

theorem free_and_finite_quotient_relationIdeal (μ : R) {q : ℕ} (hq : 0 < q) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q) :
    Module.Free (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) ∧
    Module.Finite (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) :=
  Desingularization.HenselianFunctions.quotientByMonicPowersFreeFinite _ M' q (fun l => homogenize μ q (Lo l)) hq fun l => Or.inr (totalDegree_homogenize_lt μ hq (Lo l) (hdeg l))

variable {F : Type u} [NormedField F]

theorem eval₂Hom_comp_splitVariables (π' : R →+* F) (σ : Fin M → F) (σ' : Fin M' → F) :
    (eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' : MvPolynomial (Fin M') (MvPolynomial (Fin M) R) →+* F).comp splitVariables =
      Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ') := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [splitVariables, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [splitVariables, Desingularization.HenselianFunctions.evalPoint, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, eval₂_C, Fin.append_left, Fin.append_right]

theorem eval₂Hom_homogenize_relation_scaled (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (π' : R →+* F) (s : Fin M → F) (s' : Fin M' → F) (l : Fin M') :
    eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' fun i => π' μ * s i) (fun i => π' μ * s' i) (X l ^ q + homogenize μ q (Lo l)) =
      π' μ ^ q * (s' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint π' s) s' (Lo l)) := by
  rw [map_add, coe_eval₂Hom, eval₂_homogenize_scaled μ q (Lo l) (hd l) π' s s']
  simp [mul_pow, mul_add]

theorem exists_quotient_relationIdeal_hom_of_eval_eq_zero (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) (π' : R →+* F)
    (σ : Fin M → F) (σ' : Fin M' → F) (h : ∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) :
    ∃ χ : (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) →+* F,
      χ.comp (algebraMap (MvPolynomial (Fin M) R) _) = Desingularization.HenselianFunctions.evalPoint π' σ ∧
      χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) = Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ') := by
  have hle : relationIdeal μ q Lo ≤ RingHom.ker (eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ') :=
    Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact h l)
  refine ⟨Ideal.Quotient.lift _ _ fun a ha => (RingHom.mem_ker).1 (hle ha), ?_, ?_⟩
  · apply RingHom.ext; intro a
    show (Ideal.Quotient.lift (relationIdeal μ q Lo) (eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ') fun a ha => (RingHom.mem_ker).1 (hle ha)) (Ideal.Quotient.mk (relationIdeal μ q Lo) (C a)) =
      Desingularization.HenselianFunctions.evalPoint π' σ a
    rw [Ideal.Quotient.lift_mk]
    simp [Desingularization.HenselianFunctions.evalPoint]
  · rw [← RingHom.comp_assoc, Ideal.Quotient.lift_comp_mk, eval₂Hom_comp_splitVariables]

theorem exists_eval_eq_zero_of_quotient_relationIdeal_hom (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) (π' : R →+* F)
    (σ : Fin M → F) (χ : (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) →+* F)
    (hχ : χ.comp (algebraMap (MvPolynomial (Fin M) R) _) = Desingularization.HenselianFunctions.evalPoint π' σ) :
    ∃ σ' : Fin M' → F, (∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) ∧
      χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) = Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ') := by
  set σ' : Fin M' → F := fun l => χ (Ideal.Quotient.mk _ (X l))
  have hc : χ.comp (Ideal.Quotient.mk (relationIdeal μ q Lo)) = eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : χ (Ideal.Quotient.mk _ (C a)) = Desingularization.HenselianFunctions.evalPoint π' σ a := congrArg (fun f => f a) hχ
      simpa [Desingularization.HenselianFunctions.evalPoint] using this
    · intro l; simp [σ']
  refine ⟨σ', fun l => ?_, ?_⟩
  · have hm : X l ^ q + homogenize μ q (Lo l) ∈ relationIdeal μ q Lo := Ideal.subset_span ⟨l, rfl⟩
    rw [← hc, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  · rw [← RingHom.comp_assoc, hc, eval₂Hom_comp_splitVariables]

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end RelationIdealQuotient

section MonicPolynomialRoots

open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]

open Polynomial in
noncomputable def monicPolynomial (N : ℕ) (a : Fin N → F) : F[X] := X ^ N + ∑ i : Fin N, C (a i) * X ^ (i : ℕ)

open Polynomial in
theorem monicPolynomial_monic (N : ℕ) (a : Fin N → F) : (monicPolynomial N a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

open Polynomial in
theorem monicPolynomial_natDegree (N : ℕ) (a : Fin N → F) : (monicPolynomial N a).natDegree = N := by
  unfold monicPolynomial
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

open Polynomial in
theorem monicPolynomial_coeff (N : ℕ) (a : Fin N → F) (j : ℕ) :
    (monicPolynomial N a).coeff j = if h : j < N then a ⟨j, h⟩ else if j = N then 1 else 0 := by
  unfold monicPolynomial
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j < N
  · rw [dif_pos h, if_neg (by omega), zero_add]
    rw [Finset.sum_eq_single ⟨j, h⟩
      (fun b _ hb => if_neg (fun e => hb (Fin.ext e.symm))) (by simp)]
    simp
  · rw [dif_neg h]
    have hz : ∑ i : Fin N, (if j = (i : ℕ) then a i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (by omega)
    rw [hz, add_zero]

open Polynomial in
theorem monicPolynomial_isRoot_iff (N : ℕ) (a : Fin N → F) (z : F) :
    (monicPolynomial N a).IsRoot z ↔ z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0 := by
  simp [monicPolynomial, IsRoot, eval_finsetSum]

theorem forall_nnnorm_root_le_iff (N : ℕ) (a : Fin N → F) (θ : ℝ≥0) :
    (∀ z : F, z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0 → ‖z‖₊ ≤ θ) ↔ ∀ j : Fin N, ‖a j‖₊ ≤ θ ^ (N - j) := by
  have h := Desingularization.HenselianFunctions.rootValuation_bound_iff_coeff_bound F (NormedField.valuation (K := F)) (monicPolynomial N a) θ (monicPolynomial_monic N a)
  rw [monicPolynomial_natDegree] at h
  simp only [NormedField.valuation_apply, monicPolynomial_isRoot_iff] at h
  rw [h]
  constructor
  · intro H j
    have hj := H (N - j) (by omega)
    rw [monicPolynomial_coeff, dif_pos (by omega)] at hj
    have e : (⟨N - (N - (j : ℕ)), by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
    rwa [e] at hj
  · intro H i hi
    rw [monicPolynomial_coeff]
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · rw [dif_pos (by omega)]
      have hh := H ⟨N - i, by omega⟩
      simpa [show N - (N - i) = i by omega] using hh

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end MonicPolynomialRoots

section MonicEquationOfRelations

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

theorem exists_monic_equation_of_homogenize_relations (R : Subring K) (hR : R ≤ v.integer) {M M' : ℕ} (μ : R) {q : ℕ} (hq : 0 < q)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q)
    (h : (MvPolynomial (Fin (M + M')) R →+* F) → F) (hh : IsPresentedFunction (groundPolynomial γg R (M + M')) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M')) h) :
    ∃ (N : ℕ) (c : Fin N → (MvPolynomial (Fin M) R →+* F) → F), (∀ i, IsPresentedFunction (groundPolynomial γg R M) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) (c i)) ∧
      ∀ (π' : R →+* F) (σ : Fin M → F), Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) (Desingularization.HenselianFunctions.evalPoint π' σ) → ∀ z : F,
        (z ^ N + ∑ i : Fin N, c i (Desingularization.HenselianFunctions.evalPoint π' σ) * z ^ (i : ℕ) = 0 ↔
          ∃ σ' : Fin M' → F, (∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) ∧
            h (Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ')) = z) := by
  obtain ⟨hfree, hfin⟩ := free_and_finite_quotient_relationIdeal μ hq Lo hdeg
  set A := MvPolynomial (Fin M) R
  set E := MvPolynomial (Fin M') A ⧸ relationIdeal μ q Lo
  set φE : MvPolynomial (Fin (M + M')) R →+* E := (Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables
  have hmap : IsHenselianMap (F := F) ((groundPolynomial γg R M).map (algebraMap A E)) (groundPolynomial γg R (M + M')) ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap A E)) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M'))
      ((algebraMap A E).comp (C : R →+* A)) C (fun χ : E →+* F => χ.comp φE) := by
    refine isHenselianMap_comp_ringHom φE (fun p hp => ?_) (fun c => ⟨c, by simp only [φE, splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl⟩)
      (by
        unfold groundPolynomial
        rw [Subring.map_map, Subring.map_map]
        congr 1
        exact RingHom.ext fun c => by simp only [φE, splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl)
    have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M') ≤ ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap A E)).comap φE := Ideal.span_le.2 (by
      rintro _ ⟨r, hr, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap]
      have : φE (C r) = algebraMap A E (C r) := by simp only [φE, splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r, hr, rfl⟩))
    exact this hp
  have hg : IsPresentedFunction _ ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap A E)) (fun χ : E →+* F => h (χ.comp φE)) := isPresentedFunction_comp_of_isHenselianMap hmap hh
  obtain ⟨N, c, hc, hroot⟩ := presentedFunctionFiniteExt _ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M) E _ hg
  refine ⟨N, c, hc, fun π' σ hadm z => ?_⟩
  rw [hroot _ hadm z]
  constructor
  · rintro ⟨χ, hχ, rfl⟩
    obtain ⟨σ', hrel, hcomp⟩ := exists_eval_eq_zero_of_quotient_relationIdeal_hom μ q Lo π' σ χ hχ
    exact ⟨σ', hrel, by rw [← hcomp]⟩
  · rintro ⟨σ', hrel, rfl⟩
    obtain ⟨χ, hχ, hcomp⟩ := exists_quotient_relationIdeal_hom_of_eval_eq_zero μ q Lo π' σ σ' hrel
    exact ⟨χ, hχ, by simp only [φE]; rw [hcomp]⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end MonicEquationOfRelations

section HomogenizedRelationSolutions

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

theorem append_const_mul {F : Type u} [Mul F] {M M' : ℕ} (c : F) (s : Fin M → F) (s' : Fin M' → F) :
    Fin.append (fun i => c * s i) (fun i => c * s' i) = fun l => c * Fin.append s s' l := by
  funext l
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> simp only [Fin.append_left, Fin.append_right]

theorem nnnorm_append_le {F : Type u} [NormedField F] {M M' : ℕ} (s : Fin M → F) (s' : Fin M' → F) (c : ℝ≥0)
    (hs : ∀ l, ‖s l‖₊ ≤ c) (hs' : ∀ l, ‖s' l‖₊ ≤ c) : ∀ l, ‖Fin.append s s' l‖₊ ≤ c := fun l =>
  Fin.addCases (fun j => by rw [Fin.append_left]; exact hs j)
    (fun j => by rw [Fin.append_right]; exact hs' j) l

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

theorem isSeenByPoints_pow {j : 𝒜.ι} {ψ : K} (h : IsSeenByPoints F 𝒜 j ψ) (n : ℕ) : IsSeenByPoints F 𝒜 j (ψ ^ n) := by
  obtain ⟨hψ, hn⟩ := h
  refine ⟨pow_mem hψ n, fun π hπ => ?_⟩
  have e : (⟨ψ ^ n, pow_mem hψ n⟩ : 𝒜.R j) = ⟨ψ, hψ⟩ ^ n := rfl
  rw [e, map_pow, nnnorm_pow, hn π hπ, map_pow]

theorem exists_solution_of_homogenize_relation {R : Subring K} {M M' : ℕ} (μ : R) {q : ℕ}
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (π' : R →+* F) (hμπ : π' μ ≠ 0) (s : Fin M → F) (σ' : Fin M' → F)
    (hrel : ∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' fun i => π' μ * s i) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) :
    ∃ s' : Fin M' → F, σ' = (fun i => π' μ * s' i) ∧ ∀ l, s' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π' s) s' (Lo l) = 0 := by
  refine ⟨fun i => σ' i / π' μ, funext fun i => (mul_div_cancel₀ _ hμπ).symm, fun l => ?_⟩
  have h := hrel l
  have e1 : σ' = fun i => π' μ * (σ' i / π' μ) := funext fun i => (mul_div_cancel₀ _ hμπ).symm
  rw [e1, eval₂Hom_homogenize_relation_scaled _ q Lo hd] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hμπ)

theorem eval_homogenize_relation_eq_zero_of_solution {R : Subring K} {M M' : ℕ} (μ : R) {q : ℕ}
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (π' : R →+* F) (s : Fin M → F) (s' : Fin M' → F) (h : ∀ l, s' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π' s) s' (Lo l) = 0) :
    ∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' fun i => π' μ * s i) (fun i => π' μ * s' i) (X l ^ q + homogenize μ q (Lo l)) = 0 :=
  fun l => by rw [eval₂Hom_homogenize_relation_scaled _ q Lo hd, h l, mul_zero]

theorem apply_ne_zero_of_isIsometricPoint {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {μ : K} (hμ0 : μ ≠ 0) : P μ ≠ 0 := fun h => hμ0 (by
  have e := hP μ
  rw [h, nnnorm_zero] at e
  exact (map_eq_zero v).1 e.symm)

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end HomogenizedRelationSolutions

section ChainDifference

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

variable {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

def chainDifference (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0)
    (π : MvPolynomial (Fin m) (𝒜.R jt) →+* F) : F :=
  Pt₁ π (Subring.inclusion hS₁.h0c b) - Pt₂ π (Subring.inclusion hS₂.h0c b)

theorem isPresentedFunction_chainDifference (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0) :
    IsPresentedFunction (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (chainDifference 𝒜 hS₁ hS₂ b) := by
  obtain ⟨a₁, h₁⟩ := isPresentedFunction_apply_of_isHenselianMap hS₁.hmap (Subring.inclusion hS₁.h0c b)
  obtain ⟨a₂, h₂⟩ := isPresentedFunction_apply_of_isHenselianMap hS₂.hmap (Subring.inclusion hS₂.h0c b)
  exact ⟨_, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (add h₁ (neg h₂)) fun _ _ => by simp only [chainDifference]; ring⟩

theorem chainDifference_evalPoint_restrictPoint (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0)
    (P : K →ₐ[k] F) (hP : IsIsometricPoint v P) (s : Fin m → F) (hs : ∀ l, ‖s l‖ ≤ 1) :
    chainDifference 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R jt)) fun l => P μ * s l) = Pk₁ P s b - Pk₂ P s b := by
  simp only [chainDifference]
  rw [(hS₁.iso P s hP hs).2, (hS₂.iso P s hP hs).2]
  rfl

theorem sub_eq_chainDifference_evalPoint (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (b : 𝒜.R j0)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (π : 𝒜.R jt →+* F) (hπ : π ∈ 𝒜.centredPoints F jt) (s : Fin m → F)
    (hs : ∀ l, ‖s l‖₊ ≤ ρ) (h0 : 𝒜.R j0 ≤ 𝒜.R jt) :
    Mk₁ s (π.comp (Subring.inclusion h0)) b - Mk₂ s (π.comp (Subring.inclusion h0)) b =
      chainDifference 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) := by
  have e1 : π.comp (Subring.inclusion h0) = π.comp (Subring.inclusion hS₁.h0t) := rfl
  rw [e1, hS₁.real ρ hρ π hπ s hs]
  have e2 : π.comp (Subring.inclusion hS₁.h0t) = π.comp (Subring.inclusion hS₂.h0t) := rfl
  rw [e2, hS₂.real ρ hρ π hπ s hs]
  rfl

theorem eq_of_eq_at_isGaussPoint (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμ0 : μ ≠ 0) (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (s₀ : Fin m → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀)
    (hid : Pk₁ P₀ s₀ = Pk₂ P₀ s₀) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt, Mk₁ s (π.comp (Subring.inclusion h0)) = Mk₂ s (π.comp (Subring.inclusion h0)) := by
  intro ρ hρ π hπ s hs h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  ext b
  rw [← sub_eq_zero, sub_eq_chainDifference_evalPoint 𝒜 hS₁ hS₂ b ρ hρ π hπ s hs h0]
  obtain ⟨had0, hinj⟩ := isAdmissible_and_isTestPoint_scaled 𝒜 hP₀ hs₀ jt ⟨μ, hμ⟩ hμ0
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ (norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs)
  have key := eq_of_eq_at_isTestPoint v (𝒜.R jt) (𝒜.R_le jt) (𝒜.normal jt) (isPresentedFunction_chainDifference 𝒜 hS₁ hS₂ b)
    (f := chainDifference 𝒜 hS₁ hS₂ b) (g := fun _ => 0) ⟨0, const 0 |> fun h => Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr h fun _ _ => by simp⟩ _ had0 hinj
    (by rw [chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P₀ hP₀ s₀ hs₀.1, hid, sub_self]) _ hadm
  exact key

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end ChainDifference

section UniformNearness

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

variable {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem norm_sub_lt_one_of_isIsometricPoint (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (S₀ : Fin m → F) (hS₀ : ∀ l, ‖S₀ l‖ ≤ 1)
    (b : 𝒜.R j0) (hiso : ‖Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b‖ < 1) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt,
      ‖Mk₁ s (π.comp (Subring.inclusion h0)) b - Mk₂ s (π.comp (Subring.inclusion h0)) b‖ < 1 := by
  intro ρ hρ π hπ s hs h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  obtain ⟨c₁, hc₁⟩ := exists_isPresentedFunctionWithResidue_apply_const hS₁.hmap (Subring.inclusion hS₁.h0c b)
  obtain ⟨c₂, hc₂⟩ := exists_isPresentedFunctionWithResidue_apply_const hS₂.hmap (Subring.inclusion hS₂.h0c b)
  have hh : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (chainDifference 𝒜 hS₁ hS₂ b) (C c₁ + -C c₂) :=
    Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (add hc₁ (neg hc₂)) (fun _ _ => by simp only [chainDifference, RingHom.id_apply]; ring)
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) :=
    PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (PointExtension.restrictPoint_mem_centredPoints 𝒜 hP₀ jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (PointExtension.norm_restrictPoint_le_one hP₀ _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hS₀ l)
  have h1 := (norm_sub_lt_one_and_norm_le_one hh _ hadm0).1
  rw [chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P₀ hP₀ S₀ hS₀] at h1
  have h2 : ‖(Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)‖ < 1 := by
    have := IsUltrametricDist.norm_add_le_max (Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b)
      (-((Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b) - (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hiso h1)
  have hv : v ((c₁ : K) - (c₂ : K)) < 1 := by
    have : ‖P₀ ((c₁ : K) - (c₂ : K))‖ < 1 := by simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint, sub_eq_add_neg] using h2
    have h3 := hP₀ ((c₁ : K) - (c₂ : K))
    rw [← h3]; exact_mod_cast this
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have h4 := (norm_sub_lt_one_and_norm_le_one hh _ hadm).1
  have h5 : ‖(Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂)‖ < 1 := by
    have : (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂) = π (c₁ - c₂) := by simp [Desingularization.HenselianFunctions.evalPoint, sub_eq_add_neg]
    rw [this]
    exact (hπ.2.1 _).2 (by simpa using hv)
  rw [sub_eq_chainDifference_evalPoint 𝒜 hS₁ hS₂ b ρ hρ π hπ s hs h0]
  have := IsUltrametricDist.norm_add_le_max
    (chainDifference 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) - (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
    ((Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt h4 h5)

theorem exists_uniform_norm_sub_le_lt_one (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (π : 𝒜.R jt →+* F) (hπ : π ∈ 𝒜.centredPoints F jt) (s : Fin m → F) (hs : ∀ l, ‖s l‖₊ ≤ ρ)
    (h0 : 𝒜.R j0 ≤ 𝒜.R jt)
    (hpt : ∀ b, ‖Mk₂ s (π.comp (Subring.inclusion h0)) b - Mk₁ s (π.comp (Subring.inclusion h0)) b‖ < 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ b, ‖Mk₂ s (π.comp (Subring.inclusion h0)) b - Mk₁ s (π.comp (Subring.inclusion h0)) b‖ ≤ θ := by
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have e₁ : Mk₁ s (π.comp (Subring.inclusion h0)) = _ := hS₁.real ρ hρ π hπ s hs
  have e₂ : Mk₂ s (π.comp (Subring.inclusion h0)) = _ := hS₂.real ρ hρ π hπ s hs
  rw [e₁, e₂] at hpt ⊢
  have p₁ := hS₁.pts π hπ _ hσ
  have p₂ := hS₂.pts π hπ _ hσ
  set ω := Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l
  refine exists_uniform_bound_of_groundField_bound 𝒜 j0 _ _ (fun f => (p₁.2.1 _).1) (fun f => (p₂.2.1 _).1) hpt ?_
  obtain ⟨hg, ι₁, θ₁, hθ₁, b₁⟩ := isGround_and_exists_near_of_isHenselianMap hS₁.hmap ((isGround_groundIn_iff (groundField_le_chartRing 𝒜 jc₁)).2 𝒜.gr_fgr) hadm
  obtain ⟨-, ι₂, θ₂, hθ₂, b₂⟩ := isGround_and_exists_near_of_isHenselianMap hS₂.hmap ((isGround_groundIn_iff (groundField_le_chartRing 𝒜 jc₂)).2 𝒜.gr_fgr) hadm
  refine ⟨max θ₂ θ₁, max_lt hθ₂ hθ₁, fun c hc => ?_⟩
  have c₁ := b₁ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  have c₂ := b₂ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  have c₀ := hpt ⟨c, 𝒜.gr_mem _ c hc⟩
  set x₁ := ι₁ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  set x₂ := ι₂ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  set y₁ : F := Pt₁ ω ⟨c, 𝒜.gr_mem _ c hc⟩
  set y₂ : F := Pt₂ ω ⟨c, 𝒜.gr_mem _ c hc⟩
  change ‖y₂ - y₁‖ < 1 at c₀
  change ‖y₁ - ω x₁‖ ≤ θ₁ at c₁
  change ‖y₂ - ω x₂‖ ≤ θ₂ at c₂
  change ‖y₂ - y₁‖ ≤ _
  have hx : x₁ = x₂ := by
    by_contra hne
    obtain ⟨w, hw⟩ := hg.1.mul_inv_cancel (sub_ne_zero.2 hne)
    have h1 : (ω x₁ - ω x₂) * ω w = 1 := by
      have := congrArg ω (congrArg Subtype.val hw)
      simpa using this
    have h2 : ‖ω x₁ - ω x₂‖ < 1 := by
      have e : ω x₁ - ω x₂ = ((y₂ - ω x₂) + -(y₂ - y₁)) + -(y₁ - ω x₁) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (c₂.trans_lt hθ₂) ?_)) ?_) <;> rw [norm_neg]
      · exact c₀
      · exact c₁.trans_lt hθ₁
    have h3 := congrArg norm h1
    rw [norm_mul, norm_one] at h3
    exact absurd h3 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h2 (hadm.1 _)).ne
  have e : y₂ - y₁ = (y₂ - ω x₂) + -(y₁ - ω x₁) := by rw [hx]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max c₂ (by rwa [norm_neg]))
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end UniformNearness

section RelationNormBounds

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

theorem nnnorm_le_one_of_relation (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) {R : Subring K} (hR : R ≤ v.integer) {q : ℕ}
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q)
    (z₀ : Fin M → F) (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1) (z' : Fin M' → F)
    (h : ∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ R) z₀) z' (Lo l) = 0) : ∀ l, ‖z' l‖₊ ≤ 1 :=
  nnnorm_le_one_of_pow_add_eval₂_eq_zero (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ R) z₀) (fun c => by
    have := Desingularization.HenselianFunctions.Overconvergence.norm_eval₂_le_one (restrictPoint P₀ R) (PointExtension.norm_restrictPoint_le_one hP₀ _ hR) z₀ hz₀ c
    exact_mod_cast this) Lo hdeg z' h

theorem norm_append_sub_lt_one_of_relation (hS₁ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt (M + M') μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂) (hμ0 : μ ≠ 0)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (z₀ : Fin M → F) (hz₀ : ∀ l, ‖z₀ l‖ ≤ 1) {q : ℕ} (hq : 0 < q)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) (𝒜.R jt)))
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q)
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (b : 𝒜.R j0)
    (hiso : ∀ z' : Fin M' → F, (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) z₀) z' (Lo l) = 0) →
      (∀ l, ‖z' l‖₊ ≤ 1) → ‖Pk₁ P₀ (Fin.append z₀ z') b - Pk₂ P₀ (Fin.append z₀ z') b‖ < 1) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ (z : Fin M → F) (z' : Fin M' → F), (∀ l, ‖z l‖₊ ≤ ρ) →
      (∀ l, ‖z' l‖₊ ≤ ρ) → (∀ l, z' l ^ q + MvPolynomial.eval₂ (Desingularization.HenselianFunctions.evalPoint π z) z' (Lo l) = 0) → ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt,
      ‖Mk₁ (Fin.append z z') (π.comp (Subring.inclusion h0)) b -
        Mk₂ (Fin.append z z') (π.comp (Subring.inclusion h0)) b‖ < 1 := by
  intro ρ hρ π hπ z z' hz hz' hrel h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  obtain ⟨N, c, hc, hroot⟩ := exists_monic_equation_of_homogenize_relations (F := F) (𝒜.R jt) (𝒜.R_le jt) ⟨μ, hμ⟩ hq Lo hdeg _ (isPresentedFunction_chainDifference 𝒜 hS₁ hS₂ b)
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ (norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hz)
  have hzr := (hroot π _ hadm _).2 ⟨_, eval_homogenize_relation_eq_zero_of_solution ⟨μ, hμ⟩ Lo hd π z z' hrel, rfl⟩
  by_cases hN : N = 0
  · subst hN; simp at hzr
  have hσ₀ : ∀ l, ‖P₀ μ * z₀ l‖ ≤ 1 := fun l => by
    rw [norm_mul]; exact mul_le_one₀ (PointExtension.norm_restrictPoint_le_one hP₀ _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hz₀ l)
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) M) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * z₀ l) :=
    PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (PointExtension.restrictPoint_mem_centredPoints 𝒜 hP₀ jt) _ hσ₀
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root
    (monicPolynomial N fun i => c i (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * z₀ l)) (by
      rw [Polynomial.degree_eq_natDegree (monicPolynomial_monic _ _).ne_zero, monicPolynomial_natDegree]
      exact_mod_cast hN)
  rw [monicPolynomial_isRoot_iff] at hw₀
  obtain ⟨σ'₀, hrel₀, -⟩ := (hroot _ _ hadm0 w₀).1 hw₀
  obtain ⟨z'₀, -, hsol⟩ := exists_solution_of_homogenize_relation (F := F) ⟨μ, hμ⟩ Lo hd (restrictPoint P₀ (𝒜.R jt)) (apply_ne_zero_of_isIsometricPoint hP₀ hμ0) z₀ σ'₀ hrel₀
  have hle := nnnorm_le_one_of_relation P₀ hP₀ (𝒜.R_le jt) Lo hdeg z₀ hz₀ z'₀ hsol
  refine norm_sub_lt_one_of_isIsometricPoint 𝒜 hS₁ hS₂ hμn hμρ P₀ hP₀ (Fin.append z₀ z'₀) (fun l => ?_) b (hiso z'₀ hsol hle)
    ρ hρ π hπ _ (nnnorm_append_le z z' ρ hz hz') h0
  have := nnnorm_append_le z₀ z'₀ 1 (fun l => by have := hz₀ l; exact_mod_cast this) hle l
  exact_mod_cast this

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

end RelationNormBounds
