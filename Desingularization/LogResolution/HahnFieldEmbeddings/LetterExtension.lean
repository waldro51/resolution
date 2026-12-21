module

public import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendAlongGauss

@[expose] public section

section ExtendAlongGaussEvaluation

open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.IsPresentedFunction Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem evalPoint_restrictPoint_comp_map (P : adjoinTuple K a →ₐ[k] Ω) {e : ℕ} (s : Fin e → Ω) :
    (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer) s).comp
        (MvPolynomial.map (integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a))) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) (Desingularization.restrict (normValuation Ω) K).integer) s := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, Desingularization.HenselianFunctions.evalPoint, map_C, coe_eval₂Hom, eval₂_C]; rfl
  · simp [Desingularization.HenselianFunctions.evalPoint]

theorem extendAlongGauss_evalTupleHom_eq_mul [CompleteSpace Ω] (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ}
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) (hℓ : IsNormClose ℓ) (hgr : ℓ.gr = groundComapSubfield κg K)
    (hL : IsFFiniteSubfield (groundComapSubfield κg (adjoinTuple K a)) ∧ ∀ c ∈ κg, ‖c‖ ≤ 1) (p : MvPolynomial (Fin N) K)
    (hp : evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p ≠ 0) :
    ∃ c : (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer, ‖integerToAmbient (adjoinTuple K a) c - 1‖ < 1 ∧
      ∃ g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer →+* Ω) → Ω,
      IsPresentedFunctionWithResidue (PushedBall.groundPolynomial (PushedBall.groundComapSubfield κg (adjoinTuple K a)) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer e) g (C c) ∧
      ∀ P s (h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1),
        extendAlongGauss hG ℓ hℓ P s (evalTupleHom le_sup_left (mem_adjoinTuple K a) p) =
          P (evalTupleHom le_sup_left (mem_adjoinTuple K a) p) *
            g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer) s) := by
  classical
  choose c hc g hg hv using fun d => exists_act_eq_mul_of_isNormClose ℓ hℓ hgr (p.coeff d)
  have hip : ((evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p : adjoinTuple K a) : Ω) ≠ 0 :=
    fun h => hp (Subtype.ext h)
  let m : (Fin N →₀ ℕ) → adjoinTuple K a := fun d =>
    evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) (monomial d (p.coeff d))
  have hm : ∀ d, ((m d : adjoinTuple K a) : Ω) = ((p.coeff d : K) : Ω) * ∏ i, a i ^ d i := fun d => by
    simp only [m, coe_evalTupleHom, eval₂_monomial, Finsupp.prod_pow]; rfl
  have hpsum : evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p = ∑ d ∈ p.support, m d := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  have hu1 : ∀ d, ‖((m d / evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p : adjoinTuple K a) : Ω)‖ ≤ 1 :=
    fun d => by
      rw [IntermediateField.coe_div, norm_div, div_le_one (norm_pos_iff.2 hip), hm, norm_mul,
        coe_evalTupleHom]
      exact (norm_eq_and_le_of_isGaussTuple hG).2 p d
  let uV : (Fin N →₀ ℕ) → (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer := fun d =>
    ⟨m d / evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p, by
      change ‖((m d / evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p : adjoinTuple K a) : Ω)‖₊ ≤ 1
      exact_mod_cast hu1 d⟩
  refine ⟨∑ d ∈ p.support, uV d * integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a) (c d), ?_,
    fun π => ∑ d ∈ p.support, π (C (uV d)) *
      g d (π.comp (MvPolynomial.map (integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a)))), ?_, ?_⟩
  · have hs : ∑ d ∈ p.support, ((m d : adjoinTuple K a) : Ω) /
        ((evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p : adjoinTuple K a) : Ω) = 1 := by
      rw [← Finset.sum_div]
      have := map_sum (adjoinTuple K a).val m p.support
      rw [← hpsum] at this
      change _ / ((adjoinTuple K a).val _) = 1
      have hne : ∑ x ∈ p.support, (adjoinTuple K a).val (m x) ≠ 0 := by rw [← this]; exact hip
      rw [this]; exact div_self hne
    have e1 : integerToAmbient (adjoinTuple K a) (∑ d ∈ p.support, uV d * integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a) (c d)) - 1 =
        ∑ d ∈ p.support, ((m d : adjoinTuple K a) : Ω) /
          ((evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p : adjoinTuple K a) : Ω) * (((c d : K) : Ω) - 1) := by
      rw [map_sum]
      conv_lhs => rw [← hs]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul]
      change ((m d / _ : adjoinTuple K a) : Ω) * ((c d : K) : Ω) - _ = _
      rw [IntermediateField.coe_div]; ring
    rw [e1]
    refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
    rw [norm_mul, ← IntermediateField.coe_div]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu1 d)).trans_lt (hc d)
  · have := isPresentedFunctionWithResidue_sum p.support (fun d π => π (C (uV d)) *
        g d (π.comp (MvPolynomial.map (integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a)))))
      (fun d => C (uV d) * MvPolynomial.map (integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a)) (C (c d)))
      (fun d _ => mul (const _) (isPresentedFunctionWithResidue_map_integerMapOfLE (le_sup_left : K ≤ adjoinTuple K a) hL (hg d)))
    convert this using 1
    simp only [map_sum, map_mul, map_C]
  · intro P s h
    obtain ⟨h1, h2, -⟩ := extendAlongGauss_spec hG ℓ hℓ P s h
    have hPK : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) :=
      fun x => h.1 _
    have hψK : (extendAlongGauss hG ℓ hℓ P s).comp (inclusion (le_sup_left : K ≤ adjoinTuple K a)) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s := AlgHom.ext h1
    rw [map_evalTupleHom, hψK]
    simp only [h2]
    rw [GaussTupleEvaluation.eval₂_eq_sum_support, Finset.mul_sum, evalPoint_restrictPoint_comp_map]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hv d _ s hPK h.2, evalPoint_C]
    have e2 : P (evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p) * restrictPoint P _ (uV d) = P (m d) := by
      change _ * P (m d / _) = _
      rw [← map_mul, mul_div_cancel₀ _ hp]
    have e3 : P (m d) = (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) (p.coeff d) *
        ∏ i, P ⟨a i, mem_adjoinTuple K a i⟩ ^ d i := by
      simp only [m]
      rw [map_evalTupleHom, eval₂_monomial, Finsupp.prod_pow]; rfl
    rw [← mul_assoc, e2, e3]; ring

end Desingularization.LogResolution.AdditiveWords.GaussExtension

end ExtendAlongGaussEvaluation

section LetterExtension

open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.IsPresentedFunction Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension
universe u

theorem norm_eq_one_of_norm_sub_one_lt_one {F : Type u} [NormedField F] [IsUltrametricDist F] {x : F} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have key := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
    (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one] at key
  rw [key, max_eq_right h.le]

theorem letterExtendsToAdjoin (k Ω : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : PushedBall.LetterExtendsToAdjoin k Ω := by
  intro κg hB K N a hK hG e ℓ hℓ hgr
  have hK' := hK.adjoinTuple hB.triv a
  have hL : IsFFiniteSubfield (groundComapSubfield κg (adjoinTuple K a)) ∧ ∀ c ∈ κg, ‖c‖ ≤ 1 := ⟨isFFiniteSubfield_groundComapSubfield hK'.isFFiniteSubfield hK'.mem_of_mem_ground, hK.norm_le_one⟩
  refine ⟨⟨fun P s => extendAlongGauss hG ℓ hℓ P s, groundComapSubfield κg (adjoinTuple K a), ⟨hL.1, fun c hc => (hL.2 _ hc : ‖(c : Ω)‖₊ ≤ 1)⟩,
    fun P s hP hs => ?_, fun f hf0 => ?_⟩, rfl, fun P s hP hs => ?_⟩
  · obtain ⟨θ, h1, h2⟩ := ℓ.lnk (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s (fun x => hP _) hs
    refine ⟨θ, h1, fun c hc => ?_⟩
    have hc2 := h2 ⟨c, hK.mem_of_mem_ground _ hc⟩ (by rw [hgr]; exact hc)
    rw [← (extendAlongGauss_spec hG ℓ hℓ P s ⟨hP, hs⟩).1] at hc2
    exact hc2
  · obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl f
    have hq0 : evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) q ≠ 0 := by
      intro h; apply hf0; rw [h, div_zero]
    have hp0 : evalTupleHom (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) p ≠ 0 := by
      intro h; apply hf0; rw [h, zero_div]
    obtain ⟨cp, hcp, gp, hgp, hvp⟩ := extendAlongGauss_evalTupleHom_eq_mul hG ℓ hℓ hgr hL p hp0
    obtain ⟨cq, hcq, gq, hgq, hvq⟩ := extendAlongGauss_evalTupleHom_eq_mul hG ℓ hℓ hgr hL q hq0
    have h1 : ∀ c : (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer, ‖integerToAmbient (adjoinTuple K a) c - 1‖ < 1 →
        Desingularization.restrict (normValuation Ω) (adjoinTuple K a) (c : adjoinTuple K a) = 1 := fun c hc => by
      change ‖integerToAmbient (adjoinTuple K a) c‖₊ = 1
      exact NNReal.eq (by simpa using norm_eq_one_of_norm_sub_one_lt_one hc)
    have hq1 := h1 cq hcq
    have hi : C (integerInv cq hq1) * C cq - 1 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer e := by
      rw [← map_mul, integerInv_mul, map_one, sub_self]; exact Ideal.zero_mem _
    have hg := mul hgp (inv hgq hi)
    rw [← map_mul] at hg
    refine ⟨cp * integerInv cq hq1, ?_, _, hg, fun P s hP hs => ?_⟩
    · change Desingularization.restrict (normValuation Ω) (adjoinTuple K a) ((cp : adjoinTuple K a) * (cq : adjoinTuple K a)⁻¹) = 1
      rw [map_mul, map_inv₀, h1 cp hcp, hq1, inv_one, mul_one]
    · change extendAlongGauss hG ℓ hℓ P s (_ / _) = _
      rw [map_div₀, map_div₀, hvp P s ⟨hP, hs⟩, hvq P s ⟨hP, hs⟩]
      ring
  · obtain ⟨h1, h2, -⟩ := extendAlongGauss_spec hG ℓ hℓ P s ⟨hP, hs⟩
    refine ⟨h1, fun i f hf => ?_⟩
    have hfe : f = ⟨a i, mem_adjoinTuple K a i⟩ := Subtype.ext hf
    rw [hfe]; exact h2 i

end Desingularization.LogResolution.AdditiveWords

end LetterExtension
