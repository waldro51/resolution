module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness

@[expose] public section

open scoped NNReal Cardinal
open Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  (η : K →ₐ[k] P) (K' : Subfield P)

variable {η K'}

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  {η : K →ₐ[k] P} {K' : Subfield P}

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  {η : K →ₐ[k] P} {K' : Subfield P}

end

section
variable {P : Type u} [Field P]

lemma not_linearIndependent_of_mem_span (L : Subfield P) {D : ℕ} (θ : Fin D → P) (v : Fin (D + 1) → P)
    (hv : ∀ i, v i ∈ Submodule.span L (range θ)) : ¬ LinearIndependent L v := by
  intro hli
  set W := Submodule.span L (range θ)
  let v' : Fin (D + 1) → W := fun i => ⟨v i, hv i⟩
  have h' : LinearIndependent L v' := LinearIndependent.of_comp W.subtype hli
  have : Module.Finite L W := FiniteDimensional.span_of_finite L (Set.finite_range θ)
  have h1 := h'.fintype_card_le_finrank
  have h2 : Module.finrank L W ≤ D := by
    have h := finrank_range_le_card (R := L) (b := θ)
    simpa [Set.finrank] using h
  simp at h1
  omega

lemma isAlgebraic_of_forall_pow_mem_span (L : Subfield P) {D : ℕ} (θ : Fin D → P) (s : P)
    (hs : ∀ n : ℕ, s ^ n ∈ Submodule.span L (range θ)) : IsAlgebraic L s := by
  classical
  have h := not_linearIndependent_of_mem_span L θ (fun i => s ^ (i : ℕ)) fun i => hs i
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hg, i0, hi0⟩ := h
  refine ⟨∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (g i), ?_, ?_⟩
  · intro h0
    have hc := congrArg (Polynomial.coeff · (i0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i0 (fun j _ hj => if_neg (fun h => hj (Fin.ext h)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at hc
    exact hi0 hc
  · rw [map_sum]
    simp only [Polynomial.aeval_monomial]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
