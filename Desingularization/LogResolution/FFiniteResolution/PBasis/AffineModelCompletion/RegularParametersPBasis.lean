module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
public import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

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
