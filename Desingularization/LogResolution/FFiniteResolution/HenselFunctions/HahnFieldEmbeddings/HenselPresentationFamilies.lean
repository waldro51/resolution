module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationOver
public import Desingularization.LogResolution.ThickLocalUniformization.UniqueSolutions
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpClosureMembership
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
public import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyOnHenselization
public import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianValueOperations
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundedLetters

@[expose] public section

section PresentationLift

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

section
variable {κ A F : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F]

noncomputable def evalAtSolution (P : ImplicitPresentation κ I) (w : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (π : A →+* F) : F := by
  classical
  exact if h : ∃ y, P.IsSolutionAt π y then eval₂ π (Sum.elim h.choose (P.seriesValue π h.choose)) w else 0

theorem evalAtSolution_eq_eval₂ (P : ImplicitPresentation κ I) (w : MvPolynomial (Fin P.m ⊕ Fin P.r) A) {π : A →+* F} (hπ : IsAdmissible I π)
    {y : Fin P.m → F} (hy : P.IsSolutionAt π y) : evalAtSolution P w π = eval₂ π (Sum.elim y (P.seriesValue π y)) w := by
  classical
  have h : ∃ y, P.IsSolutionAt π y := ⟨y, hy⟩
  unfold evalAtSolution
  rw [dif_pos h, (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ).unique h.choose_spec hy]

theorem isPresentedFunctionWithResidue_evalAtSolution (P : ImplicitPresentation κ I) (w : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    IsPresentedFunctionWithResidue κ I (evalAtSolution (F := F) P w) (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) w) :=
  ⟨P, w, by simp, fun _ hπ _ hy => evalAtSolution_eq_eval₂ P w hπ hy⟩

end

section
variable {K : Type u} [Field K] (v' : Valuation K ℝ≥0) {N : ℕ}

theorem exists_dvd_sub_rename_mul_X_pow (U : MvPolynomial (Fin N) v'.integer) (p : MvPolynomial (Option (Fin N)) v'.integer) :
    ∃ (M : ℕ) (Q : MvPolynomial (Fin N) v'.integer),
      X none * rename some U - 1 ∣ p - rename some Q * X none ^ M := by
  set z : MvPolynomial (Option (Fin N)) v'.integer := X none
  set W : MvPolynomial (Option (Fin N)) v'.integer := rename some U
  have hd : ∀ n : ℕ, z * W - 1 ∣ 1 - (z * W) ^ n := fun n => by
    have := sub_dvd_pow_sub_pow (z * W) 1 n
    rw [one_pow] at this
    have h2 : 1 - (z * W) ^ n = -((z * W) ^ n - 1) := by ring
    rw [h2]; exact this.neg_right
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0, C r, by simp⟩
  | add p q hp hq =>
    obtain ⟨M1, Q1, h1⟩ := hp
    obtain ⟨M2, Q2, h2⟩ := hq
    refine ⟨M1 + M2, Q1 * U ^ M2 + Q2 * U ^ M1, ?_⟩
    have e : p + q - rename some (Q1 * U ^ M2 + Q2 * U ^ M1) * z ^ (M1 + M2) =
        (p - rename some Q1 * z ^ M1) + (q - rename some Q2 * z ^ M2) +
          rename some Q1 * z ^ M1 * (1 - (z * W) ^ M2) + rename some Q2 * z ^ M2 * (1 - (z * W) ^ M1) := by
      simp only [map_add, map_mul, map_pow, W]; ring
    rw [e]
    exact dvd_add (dvd_add (dvd_add h1 h2) ((hd M2).mul_left _)) ((hd M1).mul_left _)
  | mul_X p o hp =>
    obtain ⟨M, Q, h⟩ := hp
    cases o with
    | none =>
      refine ⟨M + 1, Q, ?_⟩
      have e : p * X none - rename some Q * z ^ (M + 1) = (p - rename some Q * z ^ M) * z := by ring
      rw [e]; exact h.mul_right _
    | some i =>
      refine ⟨M, Q * X i, ?_⟩
      have e : p * X (some i) - rename some (Q * X i) * z ^ M = (p - rename some Q * z ^ M) * X (some i) := by
        simp only [map_mul, rename_X]; ring
      rw [e]; exact h.mul_right _

end

section
variable {K : Type u} [Field K] (v' : Valuation K ℝ≥0) {N : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F]

noncomputable def evalPointInvDenominator (Q₀ : v'.integer →+* F) (c : Fin N → F) (U : MvPolynomial (Fin N) v'.integer) :
    MvPolynomial (Option (Fin N)) v'.integer →+* F :=
  eval₂Hom Q₀ fun o => Option.elim o (eval₂ Q₀ c U)⁻¹ c

variable {v'} {Q₀ : v'.integer →+* F} {c : Fin N → F} {U : MvPolynomial (Fin N) v'.integer}

theorem evalPointInvDenominator_rename_some (Q : MvPolynomial (Fin N) v'.integer) : evalPointInvDenominator v' Q₀ c U (rename some Q) = eval₂ Q₀ c Q := by
  simp only [evalPointInvDenominator, coe_eval₂Hom, eval₂_rename]; rfl

theorem evalPointInvDenominator_X_none : evalPointInvDenominator v' Q₀ c U (X none) = (eval₂ Q₀ c U)⁻¹ := by simp [evalPointInvDenominator]

theorem evalPointInvDenominator_X_none_mul_sub_one (hu : eval₂ Q₀ c U ≠ 0) : evalPointInvDenominator v' Q₀ c U (X none * rename some U - 1) = 0 := by
  rw [map_sub, map_mul, evalPointInvDenominator_X_none, evalPointInvDenominator_rename_some, inv_mul_cancel₀ hu, map_one, sub_self]

theorem evalPointInvDenominator_eq_zero_of_dvd (hu : eval₂ Q₀ c U ≠ 0) {p : MvPolynomial (Option (Fin N)) v'.integer}
    (hp : X none * rename some U - 1 ∣ p) : evalPointInvDenominator v' Q₀ c U p = 0 := by
  obtain ⟨t, rfl⟩ := hp
  rw [map_mul, evalPointInvDenominator_X_none_mul_sub_one hu, zero_mul]

variable (hQ : ∀ r : v'.integer, ‖Q₀ r‖ = v' (r : K)) (hc : ∀ i, ‖c i‖ ≤ 1) (hu : ‖eval₂ Q₀ c U‖ = 1)
include hQ hc hu

theorem norm_evalPointInvDenominator_le_one (p : MvPolynomial (Option (Fin N)) v'.integer) : ‖evalPointInvDenominator v' Q₀ c U p‖ ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [evalPointInvDenominator, coe_eval₂Hom, eval₂_C]; rw [hQ]; exact_mod_cast r.2
  | add p q hp hq => rw [map_add]; exact UniqueSolutionOnBall.norm_add_le_of_le hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine (norm_mul_le _ _).trans (mul_le_one₀ hp (norm_nonneg _) ?_)
    cases o with
    | none => rw [evalPointInvDenominator_X_none, norm_inv, hu, inv_one]
    | some i => simp only [evalPointInvDenominator, coe_eval₂Hom, eval₂_X]; exact hc i

theorem isAdmissible_evalPointInvDenominator : IsAdmissible (Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U) (evalPointInvDenominator v' Q₀ c U) := by
  have hu0 : eval₂ Q₀ c U ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  refine ⟨norm_evalPointInvDenominator_le_one hQ hc hu, fun p hp => ?_⟩
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · simp only [evalPointInvDenominator, coe_eval₂Hom, eval₂_C]; rw [hQ]; exact_mod_cast hr
    · rw [Set.mem_singleton_iff.1 hx, evalPointInvDenominator_X_none_mul_sub_one hu0, norm_zero]; exact zero_lt_one
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_evalPointInvDenominator_le_one hQ hc hu a)) hx

theorem mem_residueIdealAway_of_norm_lt_one (hG : ∀ (Q : MvPolynomial (Fin N) v'.integer) d, ‖Q₀ (Q.coeff d)‖ ≤ ‖eval₂ Q₀ c Q‖)
    (p : MvPolynomial (Option (Fin N)) v'.integer) (hp : ‖evalPointInvDenominator v' Q₀ c U p‖ < 1) : p ∈ Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U := by
  have hu0 : eval₂ Q₀ c U ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨M, Q, hd⟩ := exists_dvd_sub_rename_mul_X_pow v' U p
  have hzU : X none * rename some U - 1 ∈ Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U := Ideal.subset_span (Or.inr rfl)
  have e1 : evalPointInvDenominator v' Q₀ c U p = eval₂ Q₀ c Q * ((eval₂ Q₀ c U)⁻¹) ^ M := by
    have := evalPointInvDenominator_eq_zero_of_dvd hu0 hd
    rw [map_sub, sub_eq_zero, map_mul, map_pow, evalPointInvDenominator_rename_some, evalPointInvDenominator_X_none] at this
    exact this
  have hQ1 : ‖eval₂ Q₀ c Q‖ < 1 := by
    rw [e1, norm_mul, norm_pow, norm_inv, hu, inv_one, one_pow, mul_one] at hp; exact hp
  have hR : rename some Q ∈ Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U := by
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    rw [rename_monomial, ← mul_one (Q.coeff d), ← smul_eq_mul, ← smul_monomial, smul_eq_C_mul]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨Q.coeff d, ?_, rfl⟩))
    have := (hG Q d).trans_lt hQ1
    rw [hQ] at this; exact_mod_cast this
  have e2 : p = (p - rename some Q * X none ^ M) + rename some Q * X none ^ M := by ring
  rw [e2]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ hR)
  obtain ⟨t, ht⟩ := hd
  rw [ht]; exact Ideal.mul_mem_right _ _ hzU

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ₀ : Subfield Ω} {B : Subring Ω} [Algebra κ₀ B]
  {A : Type u} [CommRing A] (ψ : A →+* Ω) (lift : Ω → A)

noncomputable def liftCoeffs {σ : Type*} (G : MvPolynomial σ B) : MvPolynomial σ A :=
  ∑ d ∈ G.support, monomial d (lift ((G.coeff d : B) : Ω))

variable {ψ lift}

theorem map_liftCoeffs_of_apply_lift_coeff {σ : Type*} (G : MvPolynomial σ B) (h : ∀ d ∈ G.support, ψ (lift ((G.coeff d : B) : Ω)) = ((G.coeff d : B) : Ω)) :
    map ψ (liftCoeffs lift G) = map B.subtype G := by
  classical
  conv_rhs => rw [G.as_sum]
  simp only [liftCoeffs, map_sum, map_monomial]
  exact Finset.sum_congr rfl fun d hd => by rw [h d hd]; rfl

theorem eval₂_eq_eval₂_subtype_of_map_eq {σ : Type*} {G' : MvPolynomial σ A} {G : MvPolynomial σ B} (hG : map ψ G' = map B.subtype G)
    (v : σ → Ω) : eval₂ ψ v G' = eval₂ B.subtype v G := by
  have h1 : eval₂ ψ v G' = eval₂ (RingHom.id Ω) v (map ψ G') := by rw [eval₂_map]; rfl
  have h2 : eval₂ B.subtype v G = eval₂ (RingHom.id Ω) v (map B.subtype G) := by rw [eval₂_map]; rfl
  rw [h1, h2, hG]

theorem apply_aeval_eq_aeval_of_map_eq {σ : Type*} {G' : MvPolynomial σ A} {G : MvPolynomial σ B} (hG : map ψ G' = map B.subtype G)
    (x' : σ → A) (x : σ → B) (hx : ∀ s, ψ (x' s) = x s) : ψ (aeval x' G') = (aeval x G : Ω) := by
  have h1 : ψ (aeval x' G') = eval₂ ψ (ψ ∘ x') G' := by
    rw [aeval_def, eval₂_comp_left]; rfl
  have h2 : ((aeval x G : B) : Ω) = eval₂ B.subtype (B.subtype ∘ x) G := by
    rw [aeval_def]; exact eval₂_comp_left B.subtype _ _ _
  rw [h1, h2, eval₂_eq_eval₂_subtype_of_map_eq hG]
  congr 1; funext s; exact hx s

theorem map_pderiv_eq_of_map_eq {σ : Type*} {G' : MvPolynomial σ A} {G : MvPolynomial σ B} (hG : map ψ G' = map B.subtype G)
    (s : σ) : map ψ (pderiv s G') = map B.subtype (pderiv s G) := by
  rw [← pderiv_map, ← pderiv_map, hG]

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ₀ : Subfield Ω} {B : Subring Ω} [Algebra κ₀ B]
  {A : Type u} [CommRing A] {J : Ideal A} {κ' : Type u} [Field κ'] [Algebra κ' A]

open Classical

noncomputable def presentationCoeffs (P : ImplicitPresentation κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B)) (w : MvPolynomial (Fin P.m ⊕ Fin P.r) B) : Finset Ω :=
  insert ((P.hJ.choose : B) : Ω) ((Finset.univ.image fun a => ((P.y₀ a : B) : Ω)) ∪
    (Finset.univ.biUnion fun j => (P.G j).support.image fun d => (((P.G j).coeff d : B) : Ω)) ∪
    w.support.image fun d => ((w.coeff d : B) : Ω))

theorem presentationCoeffs_mem (P : ImplicitPresentation κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B)) (w : MvPolynomial (Fin P.m ⊕ Fin P.r) B) :
    ∀ b ∈ presentationCoeffs P w, b ∈ B := by
  classical
  intro b hb
  simp only [presentationCoeffs, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
  rcases hb with rfl | ((⟨_, -, rfl⟩ | ⟨_, -, _, -, rfl⟩) | ⟨_, -, rfl⟩) <;> exact Subtype.prop _

structure IsPresentationLift (P : ImplicitPresentation κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B)) (w : MvPolynomial (Fin P.m ⊕ Fin P.r) B) (J : Ideal A)
    (ψ : A →+* Ω) (lift : Ω → A) (θ : κ₀ → κ') : Prop where
  hl : ∀ b ∈ presentationCoeffs P w, ψ (lift b) = b
  hθ : ∀ c, ψ (algebraMap κ' A (θ c)) = c
  hJ : ∀ p, ‖ψ p‖ < 1 → p ∈ J
  hB1 : ∀ x ∈ B, ‖x‖ ≤ 1
  halg : ∀ c : κ₀, ((algebraMap κ₀ B c : B) : Ω) = c

variable {P : ImplicitPresentation κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B)} {w : MvPolynomial (Fin P.m ⊕ Fin P.r) B} {ψ : A →+* Ω} {lift : Ω → A}
  {θ : κ₀ → κ'}

namespace IsPresentationLift
variable (h : IsPresentationLift P w J ψ lift θ)
include h

theorem apply_lift_jacobianUnitWitness : ψ (lift ((P.hJ.choose : B) : Ω)) = ((P.hJ.choose : B) : Ω) :=
  h.hl _ (Finset.mem_insert_self _ _)

theorem apply_lift_initialValue (a : Fin P.m) : ψ (lift ((P.y₀ a : B) : Ω)) = ((P.y₀ a : B) : Ω) :=
  h.hl _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))

theorem map_liftCoeffs_equations (j : Fin P.m) : map ψ (liftCoeffs lift (P.G j)) = map B.subtype (P.G j) := by
  classical
  exact map_liftCoeffs_of_apply_lift_coeff _ fun d hd => h.hl _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩))))

theorem map_liftCoeffs_polynomial : map ψ (liftCoeffs lift w) = map B.subtype w := by
  classical
  exact map_liftCoeffs_of_apply_lift_coeff _ fun d hd => h.hl _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hd)))

theorem apply_lift_sumElim_initialValue_series (s : Fin P.m ⊕ Fin P.r) :
    ψ (Sum.elim (fun a => lift ((P.y₀ a : B) : Ω)) (fun l => algebraMap κ' A (θ (P.φ l 0))) s) =
      ((Sum.elim P.y₀ (fun l => algebraMap κ₀ B (P.φ l 0)) s : B) : Ω) := by
  cases s with
  | inl a => exact h.apply_lift_initialValue a
  | inr l => simp only [Sum.elim_inr]; rw [h.hθ, h.halg]

theorem norm_lt_one_of_mem_normLtOneIdeal {b : B} (hb : b ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B) : ‖(b : Ω)‖ < 1 := (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_normLtOneIdeal_iff h.hB1 b).1 hb

end IsPresentationLift

noncomputable def liftPresentation (h : IsPresentationLift P w J ψ lift θ) : ImplicitPresentation κ' J where
  m := P.m
  r := P.r
  n := P.n
  arg := P.arg
  φ l := fun d => θ (P.φ l d)
  G j := liftCoeffs lift (P.G j)
  y₀ a := lift ((P.y₀ a : B) : Ω)
  harg l i := h.hJ _ (by rw [h.apply_lift_initialValue]; exact h.norm_lt_one_of_mem_normLtOneIdeal (P.harg l i))
  hG j := h.hJ _ (by rw [apply_aeval_eq_aeval_of_map_eq (h.map_liftCoeffs_equations j) _ _ h.apply_lift_sumElim_initialValue_series]; exact h.norm_lt_one_of_mem_normLtOneIdeal (P.hG j))
  hJ := by
    refine ⟨lift ((P.hJ.choose : B) : Ω), h.hJ _ ?_⟩
    have key := h.norm_lt_one_of_mem_normLtOneIdeal P.hJ.choose_spec
    rw [map_sub, map_mul, map_one, h.apply_lift_jacobianUnitWitness, RingHom.map_det]
    convert key using 3
    push_cast
    congr 2
    change _ = B.subtype _
    rw [RingHom.map_det]
    congr 1
    ext j a
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul, apply_ite, map_zero]
    simp only [apply_aeval_eq_aeval_of_map_eq (map_pderiv_eq_of_map_eq (h.map_liftCoeffs_equations j) _) _ _ h.apply_lift_sumElim_initialValue_series, h.hθ, Subring.coe_subtype, h.halg]

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ₀ : Subfield Ω} {B : Subring Ω} [Algebra κ₀ B]
  {A : Type u} [CommRing A] {J : Ideal A} {κ' : Type u} [Field κ'] [Algebra κ' A]
  {P : ImplicitPresentation κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B)} {w : MvPolynomial (Fin P.m ⊕ Fin P.r) B} {ψ : A →+* Ω} {lift : Ω → A}
  {θ : κ₀ → κ'}

theorem exists_uniform_bound_lt_one {n : ℕ} (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ < 1) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, ‖z i‖ ≤ ρ := by
  refine ⟨((Finset.univ.sup fun i => ‖z i‖₊ : ℝ≥0) : ℝ), NNReal.coe_nonneg _, ?_, fun i => ?_⟩
  · have : (Finset.univ.sup fun i => ‖z i‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun i _ => by have := hz i; rw [← coe_nnnorm] at this; exact_mod_cast this
    exact_mod_cast this
  · have : ‖z i‖₊ ≤ Finset.univ.sup fun i => ‖z i‖₊ := Finset.le_sup (f := fun i => ‖z i‖₊) (Finset.mem_univ i)
    rw [← coe_nnnorm]; exact_mod_cast this

variable (h : IsPresentationLift P w J ψ lift θ) [CompleteSpace Ω] {E F' : Type u} [NormedField E] [NormedField F']
  [IsUltrametricDist F'] [CompleteSpace F'] (e : E →+* Ω) (he : ∀ x, ‖e x‖ = ‖x‖) (ψE : A →+* E)
  (hψ : ∀ p, e (ψE p) = ψ p) (j : E →+* F') (hj : ∀ x, ‖j x‖ = ‖x‖)
  {y : Fin P.m → Ω} (hy : P.IsSolutionAt B.subtype y) (yE : Fin P.m → E) (hyE : ∀ a, e (yE a) = y a)
  (ΦE : Fin P.r → E) (hΦE : ∀ l, e (ΦE l) = P.seriesValue B.subtype y l)
include h he hψ hj hy hyE hΦE

theorem liftPresentation_seriesValue_eq (l : Fin P.r) :
    (liftPresentation h).seriesValue (j.comp ψE) (fun a => j (yE a)) l = j (ΦE l) := by
  have hc : ∀ c : κ₀, ‖(c : Ω)‖ ≤ 1 := fun c => by rw [← h.halg]; exact h.hB1 _ (Subtype.prop _)
  have hsm : ∀ i, ‖y (P.arg l i)‖ < 1 := fun i => by
    have h1 := hy.2 (P.arg l i)
    have h2 := h.norm_lt_one_of_mem_normLtOneIdeal (P.harg l i)
    have := IsUltrametricDist.norm_add_le_max (y (P.arg l i) - B.subtype (P.y₀ (P.arg l i))) (B.subtype (P.y₀ (P.arg l i)))
    rw [sub_add_cancel] at this
    exact this.trans_lt (max_lt h1 h2)
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_uniform_bound_lt_one (fun i => y (P.arg l i)) hsm
  let tE : (Fin (P.n l) →₀ ℕ) → E := fun d => ψE (algebraMap κ' A (θ (P.φ l d))) * ∏ i, yE (P.arg l i) ^ d i
  have het : ∀ d, e (tE d) = (P.φ l d : Ω) * ∏ i, y (P.arg l i) ^ d i := fun d => by
    simp only [tE, map_mul, map_prod, map_pow, hψ, h.hθ, hyE]
  have hsum : Summable fun d => (P.φ l d : Ω) * ∏ i, y (P.arg l i) ^ d i :=
    Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.summable_mul_prod_pow_of_norm_le hρ0 hρ1 _ (fun d => hc _) _ hρ
  have hΦ : P.seriesValue B.subtype y l = ∑' d, (P.φ l d : Ω) * ∏ i, y (P.arg l i) ^ d i := by
    simp only [ImplicitPresentation.seriesValue, Subring.coe_subtype, h.halg]
  have hiso : Isometry e := AddMonoidHomClass.isometry_of_norm e he
  have hs1 : HasSum (e ∘ tE) (e (ΦE l)) := by
    rw [hΦE, hΦ]; convert hsum.hasSum using 1; funext d; exact het d
  have hs2 : HasSum tE (ΦE l) := (hiso.isEmbedding.isInducing.hasSum_iff tE (ΦE l)).1 hs1
  have hs3 := hs2.map j (AddMonoidHomClass.isometry_of_norm j hj).continuous
  refine Eq.trans ?_ hs3.tsum_eq
  simp only [ImplicitPresentation.seriesValue, tE, Function.comp_def, map_mul, map_prod, map_pow, RingHom.coe_comp]
  rfl

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ₀ : Subfield Ω} {B : Subring Ω} [Algebra κ₀ B]
  {A : Type u} [CommRing A] {J : Ideal A} {κ' : Type u} [Field κ'] [Algebra κ' A]
  {P : ImplicitPresentation κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B)} {w : MvPolynomial (Fin P.m ⊕ Fin P.r) B} {ψ : A →+* Ω} {lift : Ω → A}
  {θ : κ₀ → κ'}
variable (h : IsPresentationLift P w J ψ lift θ) [CompleteSpace Ω] {E F' : Type u} [NormedField E] [NormedField F']
  [IsUltrametricDist F'] [CompleteSpace F'] (e : E →+* Ω) (he : ∀ x, ‖e x‖ = ‖x‖) (ψE : A →+* E)
  (hψ : ∀ p, e (ψE p) = ψ p) (j : E →+* F') (hj : ∀ x, ‖j x‖ = ‖x‖)
  {y : Fin P.m → Ω} (hy : P.IsSolutionAt B.subtype y) (yE : Fin P.m → E) (hyE : ∀ a, e (yE a) = y a)
  (ΦE : Fin P.r → E) (hΦE : ∀ l, e (ΦE l) = P.seriesValue B.subtype y l)
include h he hψ hj hy hyE hΦE

theorem apply_eval₂_eq_eval₂_subtype_of_map_eq {σ : Type*} {G' : MvPolynomial σ A} {G : MvPolynomial σ B} (hG : map ψ G' = map B.subtype G)
    (vE : σ → E) (v : σ → Ω) (hv : ∀ s, e (vE s) = v s) :
    e (eval₂ ψE vE G') = eval₂ B.subtype v G := by
  rw [eval₂_comp_left, ← eval₂_eq_eval₂_subtype_of_map_eq hG]
  congr 1
  · ext p; exact hψ p
  · funext s; exact hv s

theorem sumElim_liftPresentation_seriesValue_eq_comp : (Sum.elim (fun a => j (yE a)) ((liftPresentation h).seriesValue (j.comp ψE) fun a => j (yE a))) =
    j ∘ Sum.elim yE ΦE := by
  funext s
  cases s with
  | inl a => rfl
  | inr l => exact liftPresentation_seriesValue_eq h e he ψE hψ j hj hy yE hyE ΦE hΦE l

theorem liftPresentation_isSolutionAt : (liftPresentation h).IsSolutionAt (j.comp ψE) (fun a => j (yE a)) := by
  have hv : ∀ s, e (Sum.elim yE ΦE s) = Sum.elim y (P.seriesValue B.subtype y) s := fun s => by
    cases s with
    | inl a => exact hyE a
    | inr l => exact hΦE l
  refine ⟨fun (jj : Fin P.m) => ?_, fun (a : Fin P.m) => ?_⟩
  · refine (congrArg (fun v => eval₂ (j.comp ψE) v (liftCoeffs lift (P.G jj)))
      (sumElim_liftPresentation_seriesValue_eq_comp h e he ψE hψ j hj hy yE hyE ΦE hΦE)).trans ?_
    rw [← eval₂_comp_left]
    have h0 : e (eval₂ ψE (Sum.elim yE ΦE) (liftCoeffs lift (P.G jj))) = 0 := by
      rw [apply_eval₂_eq_eval₂_subtype_of_map_eq h e he ψE hψ j hj hy yE hyE ΦE hΦE (h.map_liftCoeffs_equations jj) _ _ hv]; exact hy.1 jj
    have : eval₂ ψE (Sum.elim yE ΦE) (liftCoeffs lift (P.G jj)) = 0 := by
      have := he (eval₂ ψE (Sum.elim yE ΦE) (liftCoeffs lift (P.G jj)))
      rw [h0, norm_zero] at this
      exact norm_eq_zero.1 this.symm
    rw [this, map_zero]
  · change ‖j (yE a) - j (ψE (lift ((P.y₀ a : B) : Ω)))‖ < 1
    rw [← map_sub, hj, ← he, map_sub, hψ, h.apply_lift_initialValue, hyE]
    exact hy.2 a

theorem evalAtSolution_liftPresentation_eq (hadm : IsAdmissible J (j.comp ψE)) (xE : E)
    (hxE : e xE = eval₂ B.subtype (Sum.elim y (P.seriesValue B.subtype y)) w) :
    evalAtSolution (liftPresentation h) (liftCoeffs lift w) (j.comp ψE) = j xE := by
  have hv : ∀ s, e (Sum.elim yE ΦE s) = Sum.elim y (P.seriesValue B.subtype y) s := fun s => by
    cases s with
    | inl a => exact hyE a
    | inr l => exact hΦE l
  rw [evalAtSolution_eq_eval₂ _ _ hadm (liftPresentation_isSolutionAt h e he ψE hψ j hj hy yE hyE ΦE hΦE)]
  refine (congrArg (fun v => eval₂ (j.comp ψE) v (liftCoeffs lift w))
      (sumElim_liftPresentation_seriesValue_eq_comp h e he ψE hψ j hj hy yE hyE ΦE hΦE)).trans ?_
  rw [← eval₂_comp_left]
  congr 1
  have h1 := apply_eval₂_eq_eval₂_subtype_of_map_eq h e he ψE hψ j hj hy yE hyE ΦE hΦE h.map_liftCoeffs_polynomial _ _ hv
  rw [← hxE] at h1
  have := he (eval₂ ψE (Sum.elim yE ΦE) (liftCoeffs lift w) - xE)
  rw [map_sub, h1, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K : Type u} [Field K] (v' : Valuation K ℝ≥0)
  (ι : K →+* Ω) {N : ℕ} (a : Fin N → Ω)

noncomputable def restrictToInteger : v'.integer →+* Ω := ι.comp v'.integer.subtype

theorem exists_eval₂_eq_of_mem_closure (t : Ω) (ht : t ∈ Subring.closure (((restrictToInteger v' ι).range : Set Ω) ∪ Set.range a)) :
    ∃ G : MvPolynomial (Fin N) v'.integer, eval₂ (restrictToInteger v' ι) a G = t := by
  have : Subring.closure (((restrictToInteger v' ι).range : Set Ω) ∪ Set.range a) ≤ (eval₂Hom (restrictToInteger v' ι) a).range := by
    rw [Subring.closure_le]
    rintro y (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨C r, by simp⟩
    · exact ⟨X i, by simp⟩
  obtain ⟨G, hG⟩ := this ht
  exact ⟨G, hG⟩

theorem exists_common_denominator (Ts : Finset Ω) (hTs : ∀ b ∈ Ts, b ∈ Desingularization.LogResolution.ThickLocalUniformization.localizationAtNormOne (restrictToInteger v' ι).range a) :
    ∃ U : MvPolynomial (Fin N) v'.integer, ‖eval₂ (restrictToInteger v' ι) a U‖ = 1 ∧
      ∀ b ∈ Ts, ∃ p, evalPointInvDenominator v' (restrictToInteger v' ι) a U p = b := by
  classical
  have hb : ∀ b : Ts, ∃ G H : MvPolynomial (Fin N) v'.integer, ‖eval₂ (restrictToInteger v' ι) a H‖ = 1 ∧
      (b : Ω) = eval₂ (restrictToInteger v' ι) a G / eval₂ (restrictToInteger v' ι) a H := fun b => by
    obtain ⟨g, hg, h, hh, h1, e⟩ := hTs b b.2
    obtain ⟨G, rfl⟩ := exists_eval₂_eq_of_mem_closure v' ι a g hg
    obtain ⟨H, rfl⟩ := exists_eval₂_eq_of_mem_closure v' ι a h hh
    exact ⟨G, H, h1, e⟩
  choose G H hH he using hb
  refine ⟨∏ b ∈ Ts.attach, H b, ?_, fun b hbT => ?_⟩
  · rw [← coe_eval₂Hom, map_prod, norm_prod]
    exact Finset.prod_eq_one fun b _ => hH b
  · set b' : Ts := ⟨b, hbT⟩
    refine ⟨rename some (G b' * ∏ c ∈ Ts.attach.erase b', H c) * X none, ?_⟩
    have hne : ∀ c : Ts, eval₂ (restrictToInteger v' ι) a (H c) ≠ 0 := fun c h0 => by
      have := hH c; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hP : eval₂ (restrictToInteger v' ι) a (∏ c ∈ Ts.attach.erase b', H c) ≠ 0 := by
      rw [← coe_eval₂Hom, map_prod]; exact Finset.prod_ne_zero_iff.2 fun c _ => hne c
    rw [map_mul, evalPointInvDenominator_rename_some, evalPointInvDenominator_X_none, ← Finset.mul_prod_erase _ _ (Finset.mem_attach _ b'), eval₂_mul, eval₂_mul]
    show _ = ((b' : Ts) : Ω)
    rw [he b']
    have h1 := hne b'
    field_simp

end

section
variable {K : Type u} [Field K] (v' : Valuation K ℝ≥0) {N : ℕ} {F F' : Type u} [NormedField F] [NormedField F']

theorem comp_evalPointInvDenominator (hF : F →+* F') (Q₀ : v'.integer →+* F) (c : Fin N → F) (U : MvPolynomial (Fin N) v'.integer) :
    hF.comp (evalPointInvDenominator v' Q₀ c U) = evalPointInvDenominator v' (hF.comp Q₀) (fun i => hF (c i)) U := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalPointInvDenominator]
  · intro o
    cases o with
    | none =>
      show hF (evalPointInvDenominator v' Q₀ c U (X none)) = evalPointInvDenominator v' (hF.comp Q₀) (fun i => hF (c i)) U (X none)
      simp only [evalPointInvDenominator, coe_eval₂Hom, eval₂_X, Option.elim, map_inv₀]
      rw [eval₂_comp_left]; rfl
    | some i => simp [evalPointInvDenominator]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift

end PresentationLift

open MvPolynomial Set
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω]

theorem adjoinTuple_toSubfield_eq_closure (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) :
    (adjoinTuple K a).toSubfield = Subfield.closure ((K : Set Ω) ∪ Set.range a) := by
  refine le_antisymm ?_ ?_
  · let M := (Subfield.closure ((K : Set Ω) ∪ Set.range a)).toIntermediateField
      (fun c => Subfield.subset_closure (Or.inl (K.algebraMap_mem c)))
    have : adjoinTuple K a ≤ M := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => Subfield.subset_closure (Or.inr hx))
    exact fun x hx => this hx
  · rw [Subfield.closure_le]
    rintro x (hx | ⟨i, rfl⟩)
    · exact (le_sup_left : K ≤ adjoinTuple K a) hx
    · exact (le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple K a)
        (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

end

theorem familiesHaveHenselPresentation : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.FamiliesHaveHenselPresentation.{u} := by
  intro k κ _ _ _ _ _ _ κg K hValuedFunctionField N a hG Φ
  classical
  have hle : ∀ c ∈ κg, c ∈ K := IsSmallFiniteTypeOverGround.mem_of_mem_ground hValuedFunctionField.1
  have hn : ∀ c ∈ κg, ‖c‖ ≤ 1 := IsSmallFiniteTypeOverGround.norm_le_one hValuedFunctionField.1
  have hγF : IsFFiniteSubfield (groundComapSubfield κg K) := isFFiniteSubfield_groundComapSubfield (IsSmallFiniteTypeOverGround.isFFiniteSubfield hValuedFunctionField.1) hle
  set v' : Valuation K ℝ≥0 := Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K with hv'def
  set V := v'.integer with hVdef
  set Q₀ : V →+* Desingularization.AbsorbingWords.RealHahnSeries κ := restrictToInteger v' (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) with hQ₀def
  have hQ₀ : ∀ r : V, ‖Q₀ r‖ = v' (r : K) := fun r => rfl
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have := hG.1 i
    change ‖a i‖₊ = 1 at this
    rw [← coe_nnnorm, this]; simp
  have hGa : ∀ (P : MvPolynomial (Fin N) K) d,
      ‖((P.coeff d : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ ‖eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a P‖ := fun P d => by
    have h1 := hG.2 P d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h1
    change ‖(K.val (P.coeff d))‖₊ ≤ ‖eval₂ (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a P‖₊ at h1
    exact_mod_cast h1
  have hGV : ∀ (Q : MvPolynomial (Fin N) V) d, ‖Q₀ (Q.coeff d)‖ ≤ ‖eval₂ Q₀ a Q‖ := fun Q d => by
    have := hGa (map V.subtype Q) d
    rwa [coeff_map, eval₂_map] at this
  set T := familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.exists_mem_adjoin_norm_sub_lt hG Φ with hT
  intro x hx1
  set κ₀ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ) := κg ⊓ (adjoinTuple K a).toSubfield with hκ₀
  have hxs : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ sharpClosure κ₀ (Subfield.closure ((K.toSubfield : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∪ Set.range a)) := by
    have : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := x.2
    rw [show ((K.toSubfield : Set (Desingularization.AbsorbingWords.RealHahnSeries κ))) = (K : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) from rfl, ← adjoinTuple_toSubfield_eq_closure]; exact this
  obtain ⟨S, hS, hcap⟩ := Desingularization.LogResolution.ThickLocalUniformization.sharpClosureValueGaussTuple (Desingularization.AbsorbingWords.RealHahnSeries κ) κ₀ K.toSubfield (fun c hc => hle c hc.1) (Desingularization.LogResolution.ThickLocalUniformization.hasUniqueSolutions κ₀)
    (fun c => hn c c.2.1) hValuedFunctionField.2 N a ha1 (fun P d => hGa P d) (x : Desingularization.AbsorbingWords.RealHahnSeries κ) hxs hx1
  set R : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := (restrictToInteger v' (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)).range with hRdef
  have hmemR : ∀ y ∈ K, ‖y‖ ≤ 1 → y ∈ R := fun y hy h1 =>
    ⟨⟨⟨y, hy⟩, (show ‖y‖₊ ≤ 1 by exact_mod_cast h1)⟩, rfl⟩
  have hR1 : ∀ y ∈ R, ‖y‖ ≤ 1 := by
    rintro _ ⟨r, rfl⟩
    rw [hQ₀]; exact_mod_cast (r.2 : v' (r : K) ≤ 1)
  set B := Desingularization.LogResolution.ThickLocalUniformization.localizationAtNormOne R a with hBdef
  have hB1 : ∀ y ∈ B, ‖y‖ ≤ 1 := Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.norm_le_one_of_mem_localizationAtNormOne R hR1 a ha1
  have hκB : κ₀.toSubring ≤ B := fun c hc =>
    ⟨c, Subring.subset_closure (Or.inl (hmemR c (hle c hc.1) (hn c hc.1))), 1, one_mem _, norm_one, (div_one c).symm⟩
  letI : Algebra κ₀ B := (Subring.inclusion hκB).toAlgebra
  obtain ⟨F0, z₀, hF0, hF0x, -⟩ := hcap R (fun y hy => hmemR y (hS y hy).1 (hS y hy).2) hR1 (fun _ => rfl)
  obtain ⟨P, w, -, hPw⟩ := hF0
  have hadmB : IsAdmissible (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B) B.subtype := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isAdmissible_normLtOneIdeal_subtype hB1
  obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P B.subtype hadmB
  have hxw : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = eval₂ B.subtype (Sum.elim y (P.seriesValue B.subtype y)) w := by
    rw [← hF0x]; exact hPw _ hadmB y hy
  have hBL : ∀ b ∈ B, b ∈ (adjoinTuple K a).toSubfield := by
    have hcl : Subring.closure ((R : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∪ Set.range a) ≤ (adjoinTuple K a).toSubfield.toSubring := by
      rw [Subring.closure_le]
      rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
      · exact (le_sup_left : K ≤ adjoinTuple K a) (r : K).2
      · exact (le_sup_right : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple K a)
          (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    rintro _ ⟨g, hg, h, hh, -, rfl⟩
    exact div_mem (hcl hg) (hcl hh)
  have hmemE : ∀ (f : (B →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ) a₀, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue κ₀ (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B) f a₀ →
      f B.subtype ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := fun f a₀ hf =>
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CompositeJacobian.apply_subtype_mem_sharpClosure κ₀ (adjoinTuple K a).toSubfield B (fun _ => rfl) hBL hB1 _
      (fun b hb => (Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_normLtOneIdeal_iff hB1 b).1 hb) f a₀ hf
  have hyE : ∀ i, y i ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := fun i => by
    have := hmemE _ _ (isPresentedFunctionWithResidue_evalAtSolution (F := Desingularization.AbsorbingWords.RealHahnSeries κ) P (X (Sum.inl i)))
    rwa [evalAtSolution_eq_eval₂ P _ hadmB hy, eval₂_X, Sum.elim_inl] at this
  have hΦE : ∀ l, P.seriesValue B.subtype y l ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := fun l => by
    have := hmemE _ _ (isPresentedFunctionWithResidue_evalAtSolution (F := Desingularization.AbsorbingWords.RealHahnSeries κ) P (X (Sum.inr l)))
    rwa [evalAtSolution_eq_eval₂ P _ hadmB hy, eval₂_X, Sum.elim_inr] at this
  obtain ⟨U, hU1, hUl⟩ := exists_common_denominator v' (K.val : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) a (presentationCoeffs P w) (presentationCoeffs_mem P w)
  set ψ0 := evalPointInvDenominator v' Q₀ a U with hψ0
  let lift : Desingularization.AbsorbingWords.RealHahnSeries κ → MvPolynomial (Option (Fin N)) V := fun b => if h : ∃ p, ψ0 p = b then h.choose else 0
  have hlift : ∀ b ∈ presentationCoeffs P w, ψ0 (lift b) = b := fun b hb => by
    have h : ∃ p, ψ0 p = b := hUl b hb
    simp only [lift, dif_pos h]; exact h.choose_spec
  have hγV : (groundComapSubfield κg K).toSubring ≤ V := fun c hc => by
    change ‖(c : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ≤ 1
    exact_mod_cast hn _ hc
  have hGr : Desingularization.LogResolution.PushedBall.IsGround ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) :=
    (IsPresentedFunction.isGround_map_iff _ (C_injective _ _)).2 ((IsPresentedFunction.isGround_groundIn_iff hγV).2 hγF)
  letI : Field ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) := hGr.1.toField
  letI : Algebra ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) (MvPolynomial (Option (Fin N)) V) :=
    Algebra.ofSubsemiring _
  let rc : κ₀ → V := fun c => ⟨⟨c, hle c c.2.1⟩, (show ‖(c : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ≤ 1 by exact_mod_cast hn c c.2.1)⟩
  let θ : κ₀ → (groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V) := fun c =>
    ⟨C (rc c), rc c, (show ((c : Desingularization.AbsorbingWords.RealHahnSeries κ)) ∈ κg from c.2.1), rfl⟩
  have hθ : ∀ c, ψ0 (algebraMap ((groundIn (groundComapSubfield κg K) V).map (C : V →+* MvPolynomial (Option (Fin N)) V)) (MvPolynomial (Option (Fin N)) V) (θ c)) = c := fun c => by
    show ψ0 (C (rc c)) = c
    simp only [hψ0, evalPointInvDenominator, coe_eval₂Hom, eval₂_C]; rfl
  have hL : IsPresentationLift P w (Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U) ψ0 lift θ :=
    ⟨hlift, hθ, mem_residueIdealAway_of_norm_lt_one hQ₀ ha1 hU1 hGV, hB1, fun _ => rfl⟩
  have hU1' : ‖eval₂ (restrictPoint T.ι V) T.a U‖ = 1 := by
    have e1 : ((eval₂ (restrictPoint T.ι V) T.a U : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) : Desingularization.AbsorbingWords.RealHahnSeries κ) = eval₂ Q₀ a U := by
      rw [← IntermediateField.coe_val, ← AlgHom.coe_toRingHom, eval₂_comp_left]; rfl
    show ‖((eval₂ (restrictPoint T.ι V) T.a U : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1
    rw [e1]; exact hU1
  refine ⟨U, hU1', fun κ' _ _ j hj => ⟨evalAtSolution (F := Desingularization.AbsorbingWords.RealHahnSeries κ') (liftPresentation hL) (liftCoeffs lift w),
    ⟨_, (IsPresentedFunction.iff_overGroundField_of_isGround hGr).2 (isPresentedFunctionWithResidue_evalAtSolution _ _)⟩, ?_⟩⟩
  let ψE : MvPolynomial (Option (Fin N)) V →+* RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) := evalPointInvDenominator v' (restrictPoint T.ι V) T.a U
  have hψE : ∀ p, ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)).val : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (ψE p) = ψ0 p := fun p => by
    rw [← RingHom.comp_apply, comp_evalPointInvDenominator]; rfl
  have hpt : pointAway v' U (j.comp T.ι) (fun i => j (T.a i)) = (j : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ').comp ψE := by
    rw [comp_evalPointInvDenominator]; rfl
  have hadm : IsAdmissible (Desingularization.LogResolution.AdditiveWords.residueIdealAway v' U) ((j : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ').comp ψE) := by
    rw [← hpt]
    refine isAdmissible_evalPointInvDenominator (fun r => (hj _).trans rfl) (fun i => (hj _).trans_le (ha1 i)) ?_
    have e2 : eval₂ (restrictPoint (j.comp T.ι) V) (fun i => j (T.a i)) U = j (eval₂ (restrictPoint T.ι V) T.a U) := by
      rw [← AlgHom.coe_toRingHom j, eval₂_comp_left]; rfl
    rw [e2, hj, hU1']
  rw [hpt]
  exact (evalAtSolution_liftPresentation_eq hL ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)).val : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun _ => rfl) ψE hψE
    (j : RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) →+* Desingularization.AbsorbingWords.RealHahnSeries κ') hj hy (fun i => ⟨y i, hyE i⟩) (fun _ => rfl)
    (fun l => ⟨_, hΦE l⟩) (fun _ => rfl) hadm x hxw).symm

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentationLift
