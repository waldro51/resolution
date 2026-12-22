module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
public import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure

@[expose] public section

section RegularParametersPBasis

section FrobeniusFiniteOfPBasis

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem span_eq_maximalIdeal_of_sub_mem_sq {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {d : ℕ}
    (u u' : Fin d → S) (hu : Ideal.span (Set.range u) = maximalIdeal S)
    (h : ∀ i, u' i - u i ∈ maximalIdeal S ^ 2) : Ideal.span (Set.range u') = maximalIdeal S := by
  have hum : ∀ i, u i ∈ maximalIdeal S := fun i => hu ▸ Ideal.subset_span ⟨i, rfl⟩
  have hsq : maximalIdeal S ^ 2 ≤ maximalIdeal S := Ideal.pow_le_self two_ne_zero
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : u' i = u i + (u' i - u i) := by ring
    rw [e]
    exact (maximalIdeal S).add_mem (hum i) (hsq (h i))
  · have hfg : (maximalIdeal S).FG := IsNoetherian.noetherian _
    have hjac : maximalIdeal S ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac ?_
    have hmm : maximalIdeal S • maximalIdeal S = maximalIdeal S ^ 2 := by
      rw [Ideal.smul_eq_mul, pow_two]
    rw [hmm]
    conv_lhs => rw [← hu]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have e : u i = u' i - (u' i - u i) := by ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      (Submodule.mem_sup_right (h i))

theorem isFrobeniusFinite_of_isPBasis {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) : IsFrobeniusFinite p R := by
  classical
  apply FrobeniusFiniteEssFiniteType.frobenius_finite_of_finiteType_range
  refine ⟨⟨Finset.univ.image (pMonomial p t), ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  obtain ⟨a, ha, -⟩ := ht f
  rw [ha]
  refine Subalgebra.sum_mem _ (fun I _ => Subalgebra.mul_mem _ ?_ ?_)
  · exact Algebra.subset_adjoin (by simp)
  · have hx : a I ^ p ∈ (frobenius R p).range := ⟨a I, by simp [frobenius_def]⟩
    have e : a I ^ p = algebraMap (frobenius R p).range R ⟨a I ^ p, hx⟩ := rfl
    rw [e]
    exact Subalgebra.algebraMap_mem _ _

theorem card_eq_of_mul_eq_diagonal {K : Type*} [Field K] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n K) (B : Matrix n m K) (h : K) (h0 : h ≠ 0)
    (hAB : A * B = Matrix.diagonal (fun _ => h)) (hBA : B * A = Matrix.diagonal (fun _ => h)) :
    Fintype.card m = Fintype.card n := by
  have hr : ∀ {k : Type} [Fintype k] [DecidableEq k],
      (Matrix.diagonal (fun _ : k => h)).rank = Fintype.card k := by
    intro k _ _
    apply Matrix.rank_of_isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Finset.prod_const]
    exact (IsUnit.mk0 h h0).pow _
  apply le_antisymm
  · have hle := Matrix.rank_mul_le_left A B
    rw [hAB, hr] at hle
    exact hle.trans (Matrix.rank_le_card_width A)
  · have hle := Matrix.rank_mul_le_left B A
    rw [hBA, hr] at hle
    exact hle.trans (Matrix.rank_le_card_width B)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end FrobeniusFiniteOfPBasis

section RegularParametersPBasis

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem regularParams_isPBasis_of_approx_sq {p : ℕ} [Fact p.Prime] (hK2 : IsPBasisRegularParamsAppendResidueLift.{u} p) {Ω : Type u} [Field Ω] [CharP Ω p]
    (w : Valuation Ω NNReal) {κ : Subfield Ω} (S : Subalgebra κ Ω) {r c e : ℕ} (x : Fin r → S) (y : Fin c → S)
    (W : Fin e → S) [hS : IsRegularLocalRing S] (hdim : ringKrullDim S = (r + c : ℕ))
    (hspan : Ideal.span (Set.range (Fin.append x y)) = maximalIdeal S)
    (hmax : ∀ s : S, s ∈ maximalIdeal S ↔ w (s : Ω) < 1) (hWres : IsPBasis p (residue S ∘ W))
    (hb : IsPBasis p (Fin.append (Fin.append x y) W)) (ζ : Ω) (hζ : ζ ∈ S) (hζ1 : w ζ < 1)
    (x₀ : Fin r → S) (y₀ : Fin c → S) (W₀ : Fin e → S)
    (hx₀ : ∀ i, ∃ z ∈ S, ((x₀ i : S) : Ω) = ((x i : S) : Ω) + ζ ^ 2 * z)
    (hy₀ : ∀ i, ∃ z ∈ S, ((y₀ i : S) : Ω) = ((y i : S) : Ω) + ζ ^ 2 * z)
    (hW₀ : ∀ l, w (((W₀ l : S) : Ω) - ((W l : S) : Ω)) < 1) :
    Ideal.span (Set.range (Fin.append x₀ y₀)) = maximalIdeal S ∧ IsPBasis p (residue S ∘ W₀) ∧
      IsPBasis p (Fin.append (Fin.append x₀ y₀) W₀) := by
  have hζm : (⟨ζ, hζ⟩ : S) ∈ maximalIdeal S := (hmax _).2 hζ1
  have hsq : ∀ (a b : S) (z : Ω) (hz : z ∈ S), (a : Ω) = (b : Ω) + ζ ^ 2 * z →
      a - b ∈ maximalIdeal S ^ 2 := by
    intro a b z hz hab
    have : a - b = (⟨ζ, hζ⟩ * ⟨ζ, hζ⟩) * ⟨z, hz⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hab]
      ring
    rw [this, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hζm hζm)
  have hspan0 : Ideal.span (Set.range (Fin.append x₀ y₀)) = maximalIdeal S := by
    apply span_eq_maximalIdeal_of_sub_mem_sq (Fin.append x y) (Fin.append x₀ y₀) hspan
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      obtain ⟨z, hz, h⟩ := hx₀ i
      exact hsq _ _ z hz h
    · simp only [Fin.append_right]
      obtain ⟨z, hz, h⟩ := hy₀ j
      exact hsq _ _ z hz h
  have hres : residue S ∘ W₀ = residue S ∘ W := by
    funext l
    simp only [Function.comp_apply]
    apply Ideal.Quotient.eq.2
    rw [hmax]
    exact hW₀ l
  have hres0 : IsPBasis p (residue S ∘ W₀) := hres ▸ hWres
  haveI : CharP S p := RingHom.charP (S.val : S →+* Ω) Subtype.val_injective p
  exact ⟨hspan0, hres0, hK2 S hS (isFrobeniusFinite_of_isPBasis _ hb) (r + c) e (Fin.append x₀ y₀) W₀ hspan0 hdim hres0⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end RegularParametersPBasis

end RegularParametersPBasis

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization

universe u

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_sum_pMonomial_mul_pow_eq {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → S) (ht : IsPBasis p t) (a b : (ι → Fin p) → Ω) (ha : ∀ I, a I ∈ S)
    (hb : ∀ I, b I ∈ S)
    (hab : ∑ I, pMonomial p (fun i => ((t i : S) : Ω)) I * a I ^ p = ∑ I, pMonomial p (fun i => ((t i : S) : Ω)) I * b I ^ p) :
    a = b := by
  classical
  have hcoe : ∀ z : (ι → Fin p) → S,
      ((∑ I, pMonomial p t I * z I ^ p : S) : Ω) = ∑ I, pMonomial p (fun i => ((t i : S) : Ω)) I * (z I : Ω) ^ p := by
    intro z; push_cast; simp [pMonomial]
  let a' : (ι → Fin p) → S := fun I => ⟨a I, ha I⟩
  let b' : (ι → Fin p) → S := fun I => ⟨b I, hb I⟩
  obtain ⟨cc, -, hcc⟩ := ht (∑ I, pMonomial p t I * a' I ^ p)
  have h1 := hcc a' rfl
  have h2 := hcc b' (by apply Subtype.ext; rw [hcoe, hcoe]; exact hab)
  funext I
  have := congrArg (fun f => ((f I : S) : Ω)) (h1.trans h2.symm)
  simpa [a', b'] using this

theorem card_eq_of_isPBasis_of_subset_valuationClosure {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (hcw : IsCompleteValuation w) {κ : Subfield Ω}
    (L : IntermediateField κ Ω) (hL : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) (hth : IsThick p (Desingularization.restrict w L)) (S : Subalgebra κ Ω)
    (hSCl : (S : Set Ω) ⊆ valuationClosure w (L : Set Ω)) {n N : ℕ} (t : Fin n → S) (ht : IsPBasis p t) (τ : Fin N → L)
    (hτ : IsPBasis p τ) (hτS : ∀ i, ((τ i : L) : Ω) ∈ S) (h : Ω) (hhS : h ∈ S) (h0 : h ≠ 0)
    (hh : ∀ s ∈ S, ∃ c : (Fin N → Fin p) → Ω, (∀ I, c I ∈ S) ∧
      h ^ p * s = ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * c I ^ p) : n = N := by
  classical
  have hTS : ∀ J, pMonomial p (fun i => ((t i : S) : Ω)) J ∈ S := fun J => S.prod_mem (fun i _ => S.pow_mem (t i).2 _)
  have hUS : ∀ I, pMonomial p (fun i => ((τ i : L) : Ω)) I ∈ S := fun I => S.prod_mem (fun i _ => S.pow_mem (hτS i) _)
  have hcoe : ∀ z : (Fin n → Fin p) → S,
      ((∑ J, pMonomial p t J * z J ^ p : S) : Ω) = ∑ J, pMonomial p (fun i => ((t i : S) : Ω)) J * (z J : Ω) ^ p := by
    intro z; push_cast; simp [pMonomial]
  have hCex : ∀ I, ∃ C : (Fin n → Fin p) → Ω, (∀ J, C J ∈ S) ∧ pMonomial p (fun i => ((τ i : L) : Ω)) I = ∑ J, pMonomial p (fun i => ((t i : S) : Ω)) J * C J ^ p := by
    intro I
    obtain ⟨z, hz, -⟩ := ht ⟨pMonomial p (fun i => ((τ i : L) : Ω)) I, hUS I⟩
    refine ⟨fun J => (z J : Ω), fun J => (z J).2, ?_⟩
    have := congrArg Subtype.val hz
    rw [hcoe] at this
    exact this
  choose C hCS hC using hCex
  choose c hcS hc using fun J => hh (pMonomial p (fun i => ((t i : S) : Ω)) J) (hTS J)
  let Cm : Matrix (Fin N → Fin p) (Fin n → Fin p) Ω := Matrix.of fun I J => C I J
  let cm : Matrix (Fin n → Fin p) (Fin N → Fin p) Ω := Matrix.of fun J I => c J I
  have hU' : ∀ a b : (Fin N → Fin p) → Ω, (∀ I, a I ∈ S) → (∀ I, b I ∈ S) →
      ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * a I ^ p = ∑ I, pMonomial p (fun i => ((τ i : L) : Ω)) I * b I ^ p → a = b := by
    intro a b ha hb hab
    have hsub := eq_zero_of_sum_pMonomial_mul_pow_eq_zero w L hth τ hτ (fun I => a I - b I) (fun I => hSCl (S.sub_mem (ha I) (hb I))) (by
      have e : ∀ I, (a I - b I) ^ p = a I ^ p - b I ^ p := fun I => sub_pow_char _ _
      simp_rw [e, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hab)
    funext I
    exact sub_eq_zero.1 (hsub I)
  have key1 : cm * Cm = Matrix.diagonal (fun _ => h) := by
    ext J K
    have e1 : h ^ p * pMonomial p (fun i => ((t i : S) : Ω)) J = ∑ K, pMonomial p (fun i => ((t i : S) : Ω)) K * ((cm * Cm) J K) ^ p := by
      rw [hc J, Finset.sum_congr rfl (fun I _ => by rw [hC I])]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Matrix.mul_apply, sum_pow_char, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      simp only [cm, Cm, Matrix.of_apply]
      ring
    have e2 : h ^ p * pMonomial p (fun i => ((t i : S) : Ω)) J = ∑ K, pMonomial p (fun i => ((t i : S) : Ω)) K * (Matrix.diagonal (fun _ => h) J K) ^ p := by
      rw [Finset.sum_eq_single J]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hJ; exact absurd (Finset.mem_univ J) hJ
    have m1 : ∀ K, (cm * Cm) J K ∈ S := fun K => by
      rw [Matrix.mul_apply]
      exact S.sum_mem (fun I _ => S.mul_mem (hcS J I) (hCS I K))
    have m2 : ∀ K, Matrix.diagonal (fun _ => h) J K ∈ S := fun K => by
      by_cases hJK : J = K
      · subst hJK; rw [Matrix.diagonal_apply_eq]; exact hhS
      · rw [Matrix.diagonal_apply_ne _ hJK]; exact S.zero_mem
    have := eq_of_sum_pMonomial_mul_pow_eq S t ht _ _ m1 m2 (e1.symm.trans e2)
    exact congrFun this K
  have key2 : Cm * cm = Matrix.diagonal (fun _ => h) := by
    ext I K
    have e1 : h ^ p * pMonomial p (fun i => ((τ i : L) : Ω)) I = ∑ K, pMonomial p (fun i => ((τ i : L) : Ω)) K * ((Cm * cm) I K) ^ p := by
      rw [hC I, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun J _ => by
        rw [show h ^ p * (pMonomial p (fun i => ((t i : S) : Ω)) J * C I J ^ p) = C I J ^ p * (h ^ p * pMonomial p (fun i => ((t i : S) : Ω)) J) by ring, hc J, Finset.mul_sum])]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K _
      rw [Matrix.mul_apply, sum_pow_char, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      simp only [cm, Cm, Matrix.of_apply]
      ring
    have e2 : h ^ p * pMonomial p (fun i => ((τ i : L) : Ω)) I = ∑ K, pMonomial p (fun i => ((τ i : L) : Ω)) K * (Matrix.diagonal (fun _ => h) I K) ^ p := by
      rw [Finset.sum_eq_single I]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro K _ hK
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hK), zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
      · intro hI; exact absurd (Finset.mem_univ I) hI
    have m1 : ∀ K, (Cm * cm) I K ∈ S := fun K => by
      rw [Matrix.mul_apply]
      exact S.sum_mem (fun J _ => S.mul_mem (hCS I J) (hcS J K))
    have m2 : ∀ K, Matrix.diagonal (fun _ => h) I K ∈ S := fun K => by
      by_cases hIK : I = K
      · subst hIK; rw [Matrix.diagonal_apply_eq]; exact hhS
      · rw [Matrix.diagonal_apply_ne _ hIK]; exact S.zero_mem
    have := hU' _ _ m1 m2 (e1.symm.trans e2)
    exact congrFun this K
  have hcard := card_eq_of_mul_eq_diagonal cm Cm h h0 key1 key2
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
