import Desingularization.LogResolution.StableChartRefinement.ExtensionData

section TransferMap

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {𝒜 : ChartAtlas k K v} {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (hL : HasIsometricGaussPoints k v F)

theorem norm_lt_one_of_norm_sub_lt_one {a b : F} (h1 : ‖a - b‖ < 1) (h2 : ‖b‖ < 1) : ‖a‖ < 1 := by
  have : a = (a - b) + b := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

omit [CompleteSpace F] [IsAlgClosed F] in
theorem norm_C_eq_one_of_admissible {π : MvPolynomial (Fin e) (𝒜.R j) →+* F} (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π)
    (u : 𝒜.R j) (hu : v (u : K) = 1) : ‖π (C u)‖ = 1 := by
  have hu0 : (u : K) ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hi := 𝒜.inv_mem j u u.2 hu
  have h1 : π (C u) * π (C ⟨(u : K)⁻¹, hi⟩) = 1 := by
    rw [← map_mul, ← map_mul, ← map_one π, ← map_one C]; congr 2; exact Subtype.ext (by simp [hu0])
  have a := hπ.1 (C u)
  have b := hπ.1 (C ⟨(u : K)⁻¹, hi⟩)
  have h2 : ‖π (C u)‖ * ‖π (C ⟨(u : K)⁻¹, hi⟩)‖ = 1 := by rw [← norm_mul, h1, norm_one]
  have := mul_le_mul_of_nonneg_left b (norm_nonneg (π (C u)))
  exact le_antisymm a (by nlinarith)

include hL in
theorem valuation_residue_eq_one (q : MvPolynomial D.s 𝒜.gr) (hq : v (evalInField 𝒜 D.s q) = 1) : v ((residueEval 𝒜 D.s D.r q : 𝒜.R j) : K) = 1 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  refine valuation_eq_one_of_norm_eq_one j D.ν (isPresentedFunctionWithResidue_evalAtPoint D q) hP hs₀.1 ?_
  have h1 := congrArg (fun g => g q) (evalAtPoint_point D P s₀ hP hs₀.1)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
  rw [h1, norm_apply_eq_valuation (isIsometricPoint_act ℓ hP hs₀.1), hq]
  rfl

include hL in
theorem norm_evalAtPoint_eq_one (q : MvPolynomial D.s 𝒜.gr) (hq : v (evalInField 𝒜 D.s q) = 1)
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) :
    ‖evalAtPoint 𝒜 D π q‖ = 1 := by
  have h1 := norm_C_eq_one_of_admissible hπ _ (valuation_residue_eq_one D hL q hq)
  have h2 := ((henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j).2.2.2.2.1 _ _ (isPresentedFunctionWithResidue_evalAtPoint D q) π hπ).1
  rw [← h1] at h2 ⊢
  exact norm_eq_of_norm_sub_lt h2

noncomputable def numDen (f : 𝒜.R i) : MvPolynomial D.s 𝒜.gr × MvPolynomial D.s 𝒜.gr :=
  ((D.gen f f.2).choose, (D.gen f f.2).choose_spec.choose)

theorem fractionRepr_spec (f : 𝒜.R i) : v (evalInField 𝒜 D.s (numDen D f).2) = 1 ∧ (f : K) * evalInField 𝒜 D.s (numDen D f).2 = evalInField 𝒜 D.s (numDen D f).1 :=
  (D.gen f f.2).choose_spec.choose_spec

noncomputable def transferValue (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (f : 𝒜.R i) : F :=
  evalAtPoint 𝒜 D π (numDen D f).1 * (evalAtPoint 𝒜 D π (numDen D f).2)⁻¹

include hL in
theorem eq_evalAtPoint_mul_inv (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) (f : 𝒜.R i)
    (p q : MvPolynomial D.s 𝒜.gr) (hq : v (evalInField 𝒜 D.s q) = 1) (hpq : (f : K) * evalInField 𝒜 D.s q = evalInField 𝒜 D.s p) :
    transferValue D π f = evalAtPoint 𝒜 D π p * (evalAtPoint 𝒜 D π q)⁻¹ := by
  obtain ⟨hq', hpq'⟩ := fractionRepr_spec D f
  have h0 : evalInField 𝒜 D.s (p * (numDen D f).2 - (numDen D f).1 * q) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hpq, ← hpq']; ring
  have h1 := evalAtPoint_eq_zero_of_eval_eq_zero hL D _ h0 π hπ
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h1
  have n1 : evalAtPoint 𝒜 D π q ≠ 0 := fun h => by
    have := norm_evalAtPoint_eq_one D hL q hq π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
  have n2 : evalAtPoint 𝒜 D π (numDen D f).2 ≠ 0 := fun h => by
    have := norm_evalAtPoint_eq_one D hL _ hq' π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
  unfold transferValue
  field_simp
  linear_combination h1.symm

section

theorem eval_one : evalInField 𝒜 D.s 1 = 1 := map_one _

noncomputable def transferHomOfAdmissible (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) :
    𝒜.R i →+* F where
  toFun := transferValue D π
  map_one' := by
    rw [eq_evalAtPoint_mul_inv D hL π hπ 1 1 1 (by rw [eval_one, map_one]) (by simp)]
    simp
  map_mul' f g := by
    obtain ⟨hf1, hf2⟩ := fractionRepr_spec D f
    obtain ⟨hg1, hg2⟩ := fractionRepr_spec D g
    rw [eq_evalAtPoint_mul_inv D hL π hπ (f * g) ((numDen D f).1 * (numDen D g).1) ((numDen D f).2 * (numDen D g).2)
      (by rw [map_mul, map_mul, hf1, hg1, one_mul])
      (by rw [map_mul, map_mul, ← hf2, ← hg2, Subring.coe_mul]; ring)]
    simp only [transferValue, map_mul]
    ring
  map_zero' := by
    rw [eq_evalAtPoint_mul_inv D hL π hπ 0 0 1 (by rw [eval_one, map_one]) (by simp)]
    simp
  map_add' f g := by
    obtain ⟨hf1, hf2⟩ := fractionRepr_spec D f
    obtain ⟨hg1, hg2⟩ := fractionRepr_spec D g
    have n1 : evalAtPoint 𝒜 D π (numDen D f).2 ≠ 0 := fun h => by
      have := norm_evalAtPoint_eq_one D hL _ hf1 π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
    have n2 : evalAtPoint 𝒜 D π (numDen D g).2 ≠ 0 := fun h => by
      have := norm_evalAtPoint_eq_one D hL _ hg1 π hπ; rw [h, norm_zero] at this; exact zero_ne_one this
    rw [eq_evalAtPoint_mul_inv D hL π hπ (f + g) ((numDen D f).1 * (numDen D g).2 + (numDen D g).1 * (numDen D f).2) ((numDen D f).2 * (numDen D g).2)
      (by rw [map_mul, map_mul, hf1, hg1, one_mul])
      (by simp only [map_add, map_mul]; rw [← hf2, ← hg2, Subring.coe_add]; ring)]
    simp only [transferValue, map_mul, map_add]
    field_simp

noncomputable def transferMap (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) : 𝒜.R i →+* F := by
  classical
  exact if h : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π then transferHomOfAdmissible D hL π h else restrictPoint hL.1.choose (𝒜.R i)

theorem transferMap_eq_of_admissible (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) (f : 𝒜.R i) :
    transferMap D hL π f = transferValue D π f := by
  simp only [transferMap, dif_pos hπ]; rfl

noncomputable def residueOf (f : 𝒜.R i) : 𝒜.R j :=
  residueEval 𝒜 D.s D.r (numDen D f).1 * ⟨((residueEval 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K)⁻¹,
    𝒜.inv_mem j _ (residueEval 𝒜 D.s D.r (numDen D f).2).2 (valuation_residue_eq_one D hL _ (fractionRepr_spec D f).1)⟩

theorem isPresentedFunctionWithResidue_transferMap (f : 𝒜.R i) : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => transferMap D hL π f) (C (residueOf D hL f)) := by
  have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  obtain ⟨hq, -⟩ := fractionRepr_spec D f
  have h1 := valuation_residue_eq_one D hL _ hq
  have h0 : ((residueEval 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have hinv := hR.2.2.2.2.2 _ _ (C ⟨((residueEval 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K)⁻¹,
    𝒜.inv_mem j _ (residueEval 𝒜 D.s D.r (numDen D f).2).2 h1⟩) (isPresentedFunctionWithResidue_evalAtPoint D (numDen D f).2) (by
      rw [← map_mul, ← map_one C, ← map_sub]
      have : (⟨((residueEval 𝒜 D.s D.r (numDen D f).2 : 𝒜.R j) : K)⁻¹, 𝒜.inv_mem j _ (residueEval 𝒜 D.s D.r (numDen D f).2).2 h1⟩ : 𝒜.R j)
          * residueEval 𝒜 D.s D.r (numDen D f).2 - 1 = 0 := by
        rw [sub_eq_zero]; exact Subtype.ext (by simp [h0])
      rw [this, map_zero]; exact Ideal.zero_mem _)
  have hm := (hR.2.1 _ _ _ _ (isPresentedFunctionWithResidue_evalAtPoint D (numDen D f).1) hinv).2.1
  rw [← map_mul] at hm
  exact hR.2.2.2.1 _ _ _ hm fun π hπ => by rw [transferMap_eq_of_admissible D hL π hπ]; rfl

end
end Desingularization.LogResolution.PushedBall.PointExtension

end TransferMap

section ResidueMap

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {𝒜 : ChartAtlas k K v} {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (hL : HasIsometricGaussPoints k v F)

theorem mk_C_eq_mk_C_residueOf (f : 𝒜.R i) (r : 𝒜.R j)
    (h : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => transferMap D hL π f) (C r)) :
    Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C r) = Ideal.Quotient.mk _ (C (residueOf D hL f)) := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have hu := valuation_sub_lt_one_of_isPresentedFunctionWithResidue j D.ν h (isPresentedFunctionWithResidue_transferMap D hL f) hP hs₀.1
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.subset_span ⟨_, hu, rfl⟩

noncomputable def residueMap : 𝒜.R i →+* MvPolynomial (Fin e) (𝒜.R j) ⧸ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e where
  toFun f := Ideal.Quotient.mk _ (C (residueOf D hL f))
  map_one' := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    rw [← mk_C_eq_mk_C_residueOf D hL 1 1 (hR.2.2.2.1 _ _ _ (hR.1 (C 1)) fun π _ => by simp), map_one, map_one]
  map_mul' f g := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    have h := (hR.2.1 _ _ _ _ (isPresentedFunctionWithResidue_transferMap D hL f) (isPresentedFunctionWithResidue_transferMap D hL g)).2.1
    rw [← map_mul] at h
    have h' := hR.2.2.2.1 _ (fun π => transferMap D hL π (f * g)) _ h fun π _ => by simp
    rw [← map_mul, ← map_mul, mk_C_eq_mk_C_residueOf D hL (f * g) _ h']
  map_zero' := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    rw [← mk_C_eq_mk_C_residueOf D hL 0 0 (hR.2.2.2.1 _ _ _ (hR.1 (C 0)) fun π _ => by simp), map_zero, map_zero]
  map_add' f g := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    have h := (hR.2.1 _ _ _ _ (isPresentedFunctionWithResidue_transferMap D hL f) (isPresentedFunctionWithResidue_transferMap D hL g)).1
    rw [← map_add] at h
    have h' := hR.2.2.2.1 _ (fun π => transferMap D hL π (f + g)) _ h fun π _ => by simp
    rw [← map_add, ← map_add, mk_C_eq_mk_C_residueOf D hL (f + g) _ h']

theorem transferMap_point (P : K →ₐ[k] F) (σ : Fin e → F) (hP : IsIsometricPoint v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    transferMap D hL (point 𝒜 j D.ν P σ) = restrictPoint (ℓ.act P σ) (𝒜.R i) := by
  ext f
  rw [transferMap_eq_of_admissible D hL _ (isAdmissible_point j D.ν hP hσ), transferValue]
  obtain ⟨hq, hpq⟩ := fractionRepr_spec D f
  have hq0 : evalInField 𝒜 D.s (numDen D f).2 ≠ 0 := by intro h; rw [h] at hq; simp at hq
  have h1 := evalAtPoint_point D P σ hP hσ
  simp only [h1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← hpq, map_mul, mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hq0), mul_one]
  rfl

theorem valuation_residueOf_lt_one (f : 𝒜.R i) (hf : v (f : K) < 1) : v ((residueOf D hL f : 𝒜.R j) : K) < 1 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  refine valuation_lt_one_of_norm_lt_one j D.ν (isPresentedFunctionWithResidue_transferMap D hL f) hP hs₀.1 ?_
  rw [transferMap_point D hL P s₀ hP hs₀.1]
  have hn : ‖restrictPoint (ℓ.act P s₀) (𝒜.R i) f‖ = v (f : K) := norm_apply_eq_valuation (isIsometricPoint_act ℓ hP hs₀.1) f
  rw [hn]
  exact_mod_cast hf

theorem isLetterExtension_transferMap : IsLetterExtension 𝒜 ℓ i j D.ν (transferMap D hL) := by
  have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  have hgr : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π → ∀ c (hc : c ∈ 𝒜.gr),
      transferMap D hL π ⟨c, 𝒜.gr_mem i c hc⟩ = D.χ π ⟨c, hc⟩ := fun π hπ c hc => by
    rw [transferMap_eq_of_admissible D hL _ hπ, eq_evalAtPoint_mul_inv D hL _ hπ _ (C ⟨c, hc⟩) 1 (by rw [eval_one, map_one]) (by simp [evalInField])]
    simp only [evalAtPoint, eval₂Hom_C, map_one, inv_one, mul_one]
  refine ⟨⟨residueMap D hL, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b a hab
    refine hR.2.2.1 _ _ _ (isPresentedFunctionWithResidue_transferMap D hL b) ?_
    have hq : Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C (residueOf D hL b)) = Ideal.Quotient.mk _ a :=
      hab.symm
    exact Ideal.Quotient.eq.1 hq
  · intro b hb
    show Ideal.Quotient.mk _ (C (residueOf D hL b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨_, valuation_residueOf_lt_one D hL b hb, rfl⟩
  · intro b; exact ⟨residueOf D hL b, rfl⟩
  · intro c hc
    exact (mk_C_eq_mk_C_residueOf D hL _ _ (hR.2.2.2.1 _ _ _ (D.hχ ⟨c, hc⟩) fun π hπ => hgr π hπ c hc)).symm
  · intro π hπ
    obtain ⟨θ, hθ, h⟩ := D.χl π hπ
    exact ⟨θ, hθ, fun c hc => by rw [hgr π hπ c hc]; exact h ⟨c, hc⟩⟩
  · intro π hπ σ hσ
    have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
    refine ⟨fun c => ?_, fun f => ⟨?_, fun hf => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
      have h := eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j D.ν D.hν (f := fun π => transferMap D hL π ⟨_, 𝒜.k_mem i c⟩)
        (f' := fun π => π (C (scalarsToChart 𝒜 j c))) ⟨_, isPresentedFunctionWithResidue_transferMap D hL _⟩ ⟨_, IsPresentedFunction.const _⟩ (by
          change transferMap D hL (point 𝒜 j D.ν P s₀) _ = point 𝒜 j D.ν P s₀ _
          rw [transferMap_point D hL P s₀ hP hs₀.1, point_C, coe_algebraMap_chartRing, AlgHom.commutes]
          exact (ℓ.act P s₀).commutes c) _ hadm
      rw [h, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]
      exact hπ.1 c
    · exact (hR.2.2.2.2.1 _ _ (isPresentedFunctionWithResidue_transferMap D hL f) _ hadm).2
    · have h1 := (hR.2.2.2.2.1 _ _ (isPresentedFunctionWithResidue_transferMap D hL f) _ hadm).1
      have h2 := hadm.2 _ (Ideal.subset_span ⟨_, valuation_residueOf_lt_one D hL f hf, rfl⟩)
      exact norm_lt_one_of_norm_sub_lt_one h1 h2
    · obtain ⟨hxs, hxn⟩ := D.hX x hx
      rw [transferMap_eq_of_admissible D hL _ hadm,
        eq_evalAtPoint_mul_inv D hL _ hadm _ (X ⟨x, hxs⟩) 1 (by rw [eval_one, map_one]) (by simp [evalInField])]
      simp only [evalAtPoint, eval₂Hom_X', map_one, inv_one, mul_one]
      exact hxn π hπ σ hσ
  · intro P s hP hs
    exact transferMap_point D hL P s hP hs

end Desingularization.LogResolution.PushedBall.PointExtension

end ResidueMap
