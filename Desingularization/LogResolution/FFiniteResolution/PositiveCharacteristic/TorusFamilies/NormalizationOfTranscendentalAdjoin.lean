module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LaurentEvaluationInjectivity

@[expose] public section

section NormalizationMembership

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_normalization_iff {L : Type u} [Field L] [Algebra k L] {A : Subalgebra k L} {x : L} :
    x ∈ GlobalPresentations.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem exists_pow_mul_eq_eval₂_of_mem_adjoin (i : K →ₐ[k] K') (C : Subalgebra k K) (u : K') (hu : u ≠ 0) {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {u, u⁻¹})) :
    ∃ N : ℕ, ∃ q : Polynomial C, u ^ N * x = q.eval₂ (i.toRingHom.comp C.val.toRingHom) u := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, Polynomial.C ⟨a, ha⟩, by simp⟩
    · rcases hx with rfl | hx
      · exact ⟨0, Polynomial.X, by simp⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨1, 1, by simp [hu]⟩
  | algebraMap r => exact ⟨0, Polynomial.C (algebraMap k C r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨N, q, hq⟩ := a
    obtain ⟨N', q', hq'⟩ := b
    refine ⟨N + N', Polynomial.X ^ N' * q + Polynomial.X ^ N * q', ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, ← hq, ← hq']
    simp only [Polynomial.eval₂_X_pow]
    ring
  | mul x y _ _ a b =>
    obtain ⟨N, q, hq⟩ := a
    obtain ⟨N', q', hq'⟩ := b
    refine ⟨N + N', q * q', ?_⟩
    rw [Polynomial.eval₂_mul, ← hq, ← hq']
    ring

theorem pow_mul_apply_zpow (i : K →ₐ[k] K') (μ : K') (M : ℕ) (c : K) (z : ℤ) :
    (μ ^ M * i c) ^ z = i (c ^ z) * μ ^ ((M : ℤ) * z) := by
  rw [mul_zpow, ← zpow_natCast μ M, ← zpow_mul, map_zpow₀, mul_comm]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators

end NormalizationMembership

section LaurentEvaluation

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_laurentEval_eq_and_coeff_zero_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (C : Subalgebra k K) {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹})) :
    ∃ φ : K[T;T⁻¹], laurentEval i μ hμ φ = x ∧ φ.coeff 0 ∈ C := by
  have hu : μ ^ M * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).2 hc)
  obtain ⟨N, q, hq⟩ := exists_pow_mul_eq_eval₂_of_mem_adjoin i C _ hu hx
  refine ⟨∑ n ∈ Finset.range (q.natDegree + 1),
    AddMonoidAlgebra.single ((M : ℤ) * ((n : ℤ) - N)) ((q.coeff n : K) * c ^ ((n : ℤ) - N)), ?_, ?_⟩
  · rw [map_sum]
    simp_rw [laurentEval_single]
    have e : x = (μ ^ M * i c) ^ (-(N : ℤ)) * ((μ ^ M * i c) ^ N * x) := by
      rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu), one_mul]
    rw [e, hq, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e2 : (μ ^ M * i c) ^ (-(N : ℤ)) * (μ ^ M * i c) ^ n = (μ ^ M * i c) ^ ((n : ℤ) - N) := by
      rw [← zpow_natCast (μ ^ M * i c) n, ← zpow_add₀ hu]; ring_nf
    calc i ((q.coeff n : K) * c ^ ((n : ℤ) - N)) * μ ^ ((M : ℤ) * ((n : ℤ) - N))
        = i (q.coeff n : K) * (i (c ^ ((n : ℤ) - N)) * μ ^ ((M : ℤ) * ((n : ℤ) - N))) := by
          rw [map_mul]; ring
      _ = i (q.coeff n : K) * ((μ ^ M * i c) ^ (-(N : ℤ)) * (μ ^ M * i c) ^ n) := by
          rw [e2, pow_mul_apply_zpow]
      _ = (μ ^ M * i c) ^ (-(N : ℤ)) * (i (q.coeff n : K) * (μ ^ M * i c) ^ n) := by ring
      _ = _ := rfl
  · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
      have h0 : (n : ℤ) - N = 0 := (mul_eq_zero.1 h).resolve_left hM'
      rw [h0, zpow_zero, mul_one]
      exact (q.coeff n).2
    · exact C.zero_mem

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators

end LaurentEvaluation

section NormalizationOfTranscendentalAdjoin

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations LaurentPolynomial

universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_adjoin_comap_eq_of_transcendental (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0) (C : Subalgebra k K) :
    (GlobalPresentations.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}))).comap i =
      GlobalPresentations.normalization C := by
  set D := Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹})
  ext x
  rw [Subalgebra.mem_comap, mem_normalization_iff, mem_normalization_iff]
  constructor
  · rintro ⟨p, hpm, hp⟩
    choose φ hφ hφC using fun j => exists_laurentEval_eq_and_coeff_zero_mem i μ hμ hM hc C (p.coeff j).2
    set n := p.natDegree
    have hΨ : (∑ j ∈ Finset.range (n + 1), φ j * AddMonoidAlgebra.single 0 (x ^ j)) = 0 := by
      apply laurentEval_injective i μ hμ ht
      rw [map_zero, map_sum]
      simp_rw [map_mul, laurentEval_single, zpow_zero, mul_one, hφ, map_pow]
      rw [Polynomial.eval₂_eq_sum_range] at hp
      exact hp
    have h0 : ∑ j ∈ Finset.range (n + 1), (φ j).coeff 0 * x ^ j = 0 := by
      have := congrArg (fun y : K[T;T⁻¹] => y.coeff 0) hΨ
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_mul_single_zero] at this
      exact this
    have hn : (φ n).coeff 0 = 1 := by
      have h1 : φ n = 1 := by
        apply laurentEval_injective i μ hμ ht
        rw [hφ, map_one, hpm.coeff_natDegree]; rfl
      rw [h1, AddMonoidAlgebra.one_def]
      exact Finsupp.single_eq_same
    let Q : Polynomial C :=
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j ⟨(φ j).coeff 0, hφC j⟩
    refine ⟨Q, ?_, ?_⟩
    · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        exact (Polynomial.natDegree_monomial_le _).trans
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      · rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' (Finset.range (n + 1)) n, if_pos (Finset.self_mem_range_succ n)]
        exact Subtype.ext hn
    · rw [Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_monomial]
      exact h0
  · intro hx
    let ψ : C →ₐ[k] D := (i.comp C.val).codRestrict D
      (fun a => Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩))
    exact hx.map_of_comp_eq ψ.toRingHom i.toRingHom (by ext; rfl)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WeightGenerators

end NormalizationOfTranscendentalAdjoin
