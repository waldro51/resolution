module

public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DoubleCoeffBounds

@[expose] public section

section ResidueMap

section ExtensionData

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v) {e : ℕ}

noncomputable def scalarsToChart (j : 𝒜.ι) : k →+* 𝒜.R j := (algebraMap k K).codRestrict (𝒜.R j) (𝒜.k_mem j)

noncomputable def groundToChart (j : 𝒜.ι) : 𝒜.gr →+* 𝒜.R j := Subring.inclusion (groundField_le_chartRing 𝒜 j)

noncomputable def evalInField (s : Finset K) : MvPolynomial s 𝒜.gr →+* K := eval₂Hom 𝒜.gr.subtype fun g : s => (g : K)

noncomputable def point (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) :
    MvPolynomial (Fin e) (𝒜.R j) →+* F :=
  Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l

structure ExtensionData (ℓ : ParametrizedPointMap k v F e) (i j : 𝒜.ι) where
  ν : 𝒜.R j
  hν : (ν : K) ≠ 0
  s : Finset K
  hs : ∀ g ∈ s, g ∈ 𝒜.R i
  gen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial s 𝒜.gr, v (evalInField 𝒜 s q) = 1 ∧ f * evalInField 𝒜 s q = evalInField 𝒜 s p
  z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F
  r : K → 𝒜.R j
  hz : ∀ g ∈ s, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (z g) (C (r g))
  hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ s,
    z g (point 𝒜 j ν P σ) = ℓ.act P σ g
  hX : ∀ x ∈ 𝒜.X i, x ∈ s ∧ ∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) → ‖z x (Desingularization.HenselianFunctions.evalPoint π σ)‖₊ = v x
  χ : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.gr →+* F)
  hχ : ∀ c : 𝒜.gr, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => χ π c) (C (groundToChart 𝒜 j c))
  χl : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π → ∃ θ : ℝ, θ < 1 ∧ ∀ c : 𝒜.gr, ‖χ π c - π (C (groundToChart 𝒜 j c))‖ ≤ θ
  χa : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ c : 𝒜.gr,
    χ (point 𝒜 j ν P σ) c = ℓ.act P σ c

noncomputable def evalAtPoint {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j)
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) : MvPolynomial D.s 𝒜.gr →+* F :=
  eval₂Hom (D.χ π) fun g => D.z g π

noncomputable def residueEval {j : 𝒜.ι} (s : Finset K) (r : K → 𝒜.R j) : MvPolynomial s 𝒜.gr →+* 𝒜.R j :=
  eval₂Hom (groundToChart 𝒜 j) fun g => r g

variable {𝒜}

theorem coe_algebraMap_chartRing (j : 𝒜.ι) (c : k) : ((scalarsToChart 𝒜 j c : 𝒜.R j) : K) = algebraMap k K c := rfl

theorem point_C (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) (r : 𝒜.R j) :
    point 𝒜 j ν P s (C r) = P (r : K) := by
  simp [point, Desingularization.HenselianFunctions.evalPoint, restrictPoint]

theorem evalAtPoint_point {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (P : K →ₐ[k] F) (σ : Fin e → F)
    (hP : IsIsometricPoint v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    evalAtPoint 𝒜 D (point 𝒜 j D.ν P σ) = (ℓ.act P σ).toRingHom.comp (evalInField 𝒜 D.s) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [evalAtPoint, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalInField]
    exact D.χa P σ hP hσ c
  · intro g
    simp only [evalAtPoint, eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalInField]
    exact D.hact P σ hP hσ g g.2

section
variable [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem norm_sub_lt_one {a b : F} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))

theorem henselianFunctionRing_chartRing (j : 𝒜.ι) : ApproxRingClosedForAllSubrings (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) :=
  IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 _ F _

theorem isPresentedFunctionWithResidue_evalAtPoint {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (p : MvPolynomial D.s 𝒜.gr) :
    IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => evalAtPoint 𝒜 D π p) (C (residueEval 𝒜 D.s D.r p)) := by
  have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalAtPoint 𝒜 D π (C c) = D.χ π c :=
      fun π => by simp [evalAtPoint]
    have e2 : residueEval 𝒜 D.s D.r (C c) = groundToChart 𝒜 j c := by simp [residueEval]
    simp only [e1, e2]
    exact D.hχ c
  | add p q hp hq =>
    simp only [map_add]
    exact (hR.2.1 _ _ _ _ hp hq).1
  | mul_X p g hp =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalAtPoint 𝒜 D π (X g) = D.z g π :=
      fun π => by simp [evalAtPoint]
    have e2 : residueEval 𝒜 D.s D.r (X g) = D.r g := by simp [residueEval]
    simp only [map_mul, e1, e2]
    exact (hR.2.1 _ _ _ _ hp (D.hz g g.2)).2.1

theorem exists_isIsometricPoint_with_gaussPoint (hL : HasIsometricGaussPoints k v F) :
    ∃ P : K →ₐ[k] F, IsIsometricPoint v P ∧ ∃ s : Fin e → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s := by
  obtain ⟨⟨P, hP⟩, h2⟩ := hL
  obtain ⟨s, hs⟩ := h2 P hP e
  exact ⟨P, hP, s, hs⟩

theorem isAdmissible_point (j : 𝒜.ι) (ν : 𝒜.R j) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (point 𝒜 j ν P σ) := by
  refine isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) _ fun l => ?_
  rw [norm_mul]
  exact mul_le_one₀ (norm_restrictPoint_le_one hP (𝒜.R j) (𝒜.R_le j) ν) (norm_nonneg _) (hσ l)

theorem evalAtPoint_eq_zero_of_eval_eq_zero (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j)
    (p : MvPolynomial D.s 𝒜.gr) (hp : evalInField 𝒜 D.s p = 0) (π : MvPolynomial (Fin e) (𝒜.R j) →+* F)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : evalAtPoint 𝒜 D π p = 0 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have h := eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j D.ν D.hν (f := fun π => evalAtPoint 𝒜 D π p) (f' := fun π => π 0) ⟨_, isPresentedFunctionWithResidue_evalAtPoint D p⟩
    ⟨_, IsPresentedFunction.const 0⟩ ?_ π hπ
  · simpa using h
  rw [map_zero]
  have h1 := congrArg (fun g => g p) (evalAtPoint_point D P s₀ hP hs₀.1)
  simp only [RingHom.comp_apply] at h1
  change evalAtPoint 𝒜 D (point 𝒜 j D.ν P s₀) p = 0
  rw [h1]
  simp [hp]

theorem norm_sub_lt_one_of_isPresentedFunctionWithResidue (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : ‖f (point 𝒜 j ν P σ) - P (r : K)‖ < 1 := by
  have h := ((henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j).2.2.2.2.1 f _ hf _ (isAdmissible_point j ν hP hσ)).1
  rwa [point_C] at h

theorem norm_apply_eq_valuation {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (x : K) : ‖P x‖ = v x := by
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) (hP x)
  simpa using this

theorem valuation_lt_one_of_norm_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (point 𝒜 j ν P σ)‖ < 1) : v (r : K) < 1 := by
  have h1 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf hP hσ
  have h2 : ‖P (r : K)‖ < 1 := by
    have : P (r : K) = f (point 𝒜 j ν P σ) - (f (point 𝒜 j ν P σ) - P (r : K)) := by ring
    rw [this]
    exact norm_sub_lt_one h h1
  rw [norm_apply_eq_valuation hP] at h2
  exact_mod_cast h2

theorem valuation_eq_one_of_norm_eq_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (point 𝒜 j ν P σ)‖ = 1) : v (r : K) = 1 := by
  have h1 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf hP hσ
  rw [← norm_neg, neg_sub, ← h] at h1
  have h2 := (norm_eq_of_norm_sub_lt h1).trans h
  rw [norm_apply_eq_valuation hP] at h2
  exact_mod_cast h2

theorem valuation_sub_lt_one_of_isPresentedFunctionWithResidue (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r r' : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) (hf' : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r'))
    {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F} (hσ : ∀ l, ‖σ l‖ ≤ 1) : v ((r - r' : 𝒜.R j) : K) < 1 := by
  have h1 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf hP hσ
  have h2 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf' hP hσ
  have h3 : ‖P ((r - r' : 𝒜.R j) : K)‖ < 1 := by
    have : P ((r - r' : 𝒜.R j) : K) = (f (point 𝒜 j ν P σ) - P (r' : K)) - (f (point 𝒜 j ν P σ) - P (r : K)) := by
      rw [show ((r - r' : 𝒜.R j) : K) = (r : K) - r' from rfl, map_sub]; ring
    rw [this]
    exact norm_sub_lt_one h2 h1
  rw [norm_apply_eq_valuation hP] at h3
  exact_mod_cast h3

end
end Desingularization.LogResolution.PushedBall.PointExtension

end ExtensionData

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

end ResidueMap

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

omit [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] in
theorem presentedFunctionOverconvergence : PresentedFunctionOverconvergence.{u} :=
  presentedFunctionOverconvergence_of_descendsToCharts fun K _ v γ hγ _ F _ _ _ _ e f hf => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence.hasOverconvergenceRescaling K v γ hγ F e f hf

theorem exists_unit_presentedFunction_act (hL : HasIsometricGaussPoints k v F) (ℓ : ParametrizedPointMap k v F e) (hr : ∃ r : K, r ≠ 0 ∧ v r < 1) (g : K) :
    ∃ c : v.integer, v (c : K) = 1 ∧ ∃ ρg : ℝ≥0, ρg < 1 ∧ ∀ ν : v.integer, ρg < v (ν : K) →
      ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧ ∀ (R : Subring K) (_hR : R ≤ v.integer), ℓ.gr.toSubring ≤ R → (↑S : Set K) ⊆ R →
        ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
          ∀ P : K →ₐ[k] F, IsIsometricPoint v P → ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
            ℓ.act P σ g = P g * (P (c : K) + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P (ν : K) * σ l)) := by
  classical
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) v.integer) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e)
  obtain ⟨c, hc, G, hG, hact⟩ : ∃ c : v.integer, v (c : K) = 1 ∧
      ∃ G : (MvPolynomial (Fin e) v.integer →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) G (C c) ∧
        ∀ P s, IsIsometricPoint v P → (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s g = P g * G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) := by
    by_cases hg : g = 0
    · exact ⟨1, by simp, fun _ => 1, hR.2.2.2.1 _ _ _ (hR.1 (C 1)) fun π _ => by simp,
        fun P s _ _ => by simp [hg]⟩
    · exact ℓ.hf g hg
  obtain ⟨P₀, hP₀, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (K := K) (k := k) (v := v) (F := F) (e := e) hL
  obtain ⟨f, hfdef⟩ : ∃ f : (MvPolynomial (Fin e) v.integer →+* F) → F, ∀ π, f π = G π + -π (C c) :=
    ⟨_, fun _ => rfl⟩
  have hneg := IsPresentedFunction.neg (IsPresentedFunction.const (F := F) (g := groundPolynomial ℓ.gr v.integer e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (C c))
  have hf : IsPresentedFunctionWithResidue (groundPolynomial ℓ.gr v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f (C c + -C c) :=
    hR.2.2.2.1 _ _ _ (hR.2.1 _ _ _ _ hG hneg).1 fun π _ => hfdef π
  have hadm0 := Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P₀ v.integer) (fun r => hP₀ r) s₀ hs₀.1
  have hθ : ‖f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ v.integer) s₀)‖₊ < 1 := by
    have := (hR.2.2.2.2.1 _ _ hf _ hadm0).1
    rw [add_neg_cancel, map_zero, sub_zero] at this
    exact_mod_cast this
  obtain ⟨ρg, hρg, hov⟩ := presentedFunctionOverconvergence K v ℓ.gr (fun c hc h0 => by
      have h1 := ℓ.gr_ok.2 c hc
      have h2 := ℓ.gr_ok.2 _ (ℓ.gr.inv_mem hc)
      rw [map_inv₀] at h2
      exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 ((v.ne_zero_iff).2 h0))).1 h2)) F e f ⟨_, hf⟩ (restrictPoint P₀ v.integer) s₀ _ 1
    (fun r => hP₀ r) hs₀ le_rfl (by simpa using hθ) hr
  refine ⟨c, hc, ρg, hρg, fun ν hν => ?_⟩
  obtain ⟨S, hS, hSR⟩ := hov ν hν
  refine ⟨S, hS, fun R hRV hγR hSsub => ?_⟩
  obtain ⟨f', hf', hfe⟩ := hSR R hRV hγR hSsub
  refine ⟨f', hf', fun P hP σ hσ => ?_⟩
  have h1 := hfe (restrictPoint P v.integer) σ (fun r => hP r) hσ
  rw [show (restrictPoint P v.integer).comp (Subring.inclusion hRV) = restrictPoint P R from RingHom.ext fun _ => rfl,
    map_one, one_mul] at h1
  have h2 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ) = G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ) - P (c : K) := by
    rw [hfdef, sub_eq_add_neg]; simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [hact P σ hP hσ]
  calc P g * G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ) = P g * (P (c : K) + f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) σ)) := by
        rw [h2]; ring
    _ = _ := by rw [h1]; rfl

end Desingularization.LogResolution.PushedBall.PointExtension

namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.PushedBall.PointExtension

theorem letterExtendsUpTower : LetterExtendsUpTower.{u} := by
  intro k K _ _ _ v F _ _ _ _ _ 𝒜 e ℓ hℓ hL hr i
  classical
  choose c hc ρg hρg hov using fun g : K => exists_unit_presentedFunction_act (e := e) hL ℓ hr g
  obtain ⟨s₁, hs₁R, hs₁gen⟩ := 𝒜.gensG i
  obtain ⟨sγ, hsγ, htw⟩ := PBasis.exists_finset_determining_twisted_ringHom (F := F) 𝒜.gr_fgr
  obtain ⟨S', hS'⟩ : ∃ S' : Finset K, S' = (s₁ ∪ sγ) ∪ 𝒜.X i := ⟨_, rfl⟩
  have hS'R : ∀ g ∈ S', g ∈ 𝒜.R i := by
    intro g hg
    rw [hS'] at hg
    rcases Finset.mem_union.1 hg with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hs₁R h
      · exact 𝒜.gr_mem i g (hsγ g h)
    · exact (𝒜.X_mem i g h).1
  refine ⟨S'.sup ρg, (Finset.sup_lt_iff (by simp)).2 fun g _ => hρg g, fun ν hρν hν1 => ?_⟩
  let ν' : v.integer := ⟨ν, hν1⟩
  have hgν : ∀ g ∈ S', ρg g < v (ν' : K) := fun g hg => lt_of_le_of_lt (Finset.le_sup hg) hρν
  choose S hS hSR using fun (g : K) (hg : g ∈ S') => hov g ν' (hgν g hg)
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hρν
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Finset K, Ψ = ((S'.attach.biUnion fun g => S g.1 g.2) ∪
      S'.image (fun g => ((c g : v.integer) : K)) ∪ {ν}).erase 0 := ⟨_, rfl⟩
  obtain ⟨j₀, hij₀, hΨ⟩ := 𝒜.elu i Ψ (by rw [hΨdef]; exact Finset.notMem_erase 0 _)
  refine ⟨j₀, hij₀, fun j hj => ?_⟩
  have hj₀j : 𝒜.R j₀ ≤ 𝒜.R j := 𝒜.le_R j₀ j hj
  have hij : 𝒜.le i j := 𝒜.le_trans i j₀ j hij₀ hj
  have hin : ∀ x ∈ Ψ, v x ≤ 1 → x ∈ 𝒜.R j := fun x hx hv => hj₀j ((hΨ x hx).1 hv)
  have hνΨ : ν ∈ Ψ := by rw [hΨdef]; exact Finset.mem_erase.2 ⟨hν0, by simp⟩
  have hνj : ν ∈ 𝒜.R j := hin ν hνΨ hν1
  have hSj : ∀ g (hg : g ∈ S'), (↑(S g hg) : Set K) ⊆ 𝒜.R j := by
    intro g hg r hr
    by_cases hr0 : r = 0
    · rw [hr0]; exact (𝒜.R j).zero_mem
    · refine hin r ?_ (hS g hg r hr)
      rw [hΨdef]
      exact Finset.mem_erase.2 ⟨hr0, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hr⟩))⟩
  have hcj : ∀ g ∈ S', ((c g : v.integer) : K) ∈ 𝒜.R j := by
    intro g hg
    have h0 : ((c g : v.integer) : K) ≠ 0 := by
      intro h; have := hc g; rw [h] at this; simp at this
    refine hin _ ?_ ((v.mem_integer_iff _).1 (c g).2)
    rw [hΨdef]
    exact Finset.mem_erase.2 ⟨h0, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hg))⟩
  have hnorm : ∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ν, hνj⟩‖₊ = v ν := by
    intro π hπ
    obtain ⟨u, hu, hv, a, hνa⟩ := (hΨ ν hνΨ).2
    have hν₀ : ν ∈ 𝒜.R j₀ := (hΨ ν hνΨ).1 hν1
    exact nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 (comp_inclusion_mem_centredPoints 𝒜 hj hπ) hν₀ hu hv a hνa
  choose f' hf' hfe using fun (g : K) (hg : g ∈ S') => hSR g hg (𝒜.R j) (𝒜.R_le j) (hℓ ▸ groundField_le_chartRing 𝒜 j) (hSj g hg)
  rw [hℓ] at hf'
  have hRj := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  obtain ⟨z, hzdef⟩ : ∃ z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F, ∀ g (hg : g ∈ S') π,
      z g π = π (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩) * (π (C ⟨_, hcj g hg⟩) + f' g hg π) :=
    ⟨fun g π => if hg : g ∈ S' then
      π (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩) * (π (C ⟨_, hcj g hg⟩) + f' g hg π) else 0,
      fun g hg π => dif_pos hg⟩
  obtain ⟨r, hrdef⟩ : ∃ r : K → 𝒜.R j, ∀ g (hg : g ∈ S'),
      r g = ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩ * ⟨_, hcj g hg⟩ :=
    ⟨fun g => if hg : g ∈ S' then ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩ * ⟨_, hcj g hg⟩ else 0,
      fun g hg => dif_pos hg⟩
  have hz : ∀ g ∈ S', IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (z g) (C (r g)) := by
    intro g hg
    have h1 := IsPresentedFunction.const (F := F) (g := groundPolynomial 𝒜.gr (𝒜.R j) e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C ⟨g, 𝒜.le_R i j hij (hS'R g hg)⟩)
    have h2 := IsPresentedFunction.const (F := F) (g := groundPolynomial 𝒜.gr (𝒜.R j) e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C ⟨_, hcj g hg⟩)
    have h3 := (hRj.2.1 _ _ _ _ h2 (hf' g hg)).1
    have h4 := (hRj.2.1 _ _ _ _ h1 h3).2.1
    rw [add_zero, ← map_mul] at h4
    rw [hrdef g hg]
    exact hRj.2.2.2.1 _ _ _ h4 fun π _ => hzdef g hg π
  have hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ S',
      z g (point 𝒜 j ⟨ν, hνj⟩ P σ) = ℓ.act P σ g := by
    intro P σ hP hσ g hg
    rw [hzdef g hg, hfe g hg P hP σ hσ, point_C, point_C]
    rfl
  have hX : ∀ x ∈ 𝒜.X i, x ∈ S' ∧ ∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) →
      ‖z x (Desingularization.HenselianFunctions.evalPoint π σ)‖₊ = v x := by
    intro x hx
    have hxS : x ∈ S' := by rw [hS']; exact Finset.mem_union_right _ hx
    refine ⟨hxS, fun π hπ σ hσ => ?_⟩
    have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
    have hC : ∀ a, Desingularization.HenselianFunctions.evalPoint π σ (C a) = π a := fun a => by simp [Desingularization.HenselianFunctions.evalPoint]
    rw [hzdef x hxS, hC, hC, nnnorm_mul]
    obtain ⟨u, hu, hv, a, hxa⟩ := 𝒜.le_X i j hij x hx
    rw [nnnorm_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ _ hu hv a hxa]
    have hc1 := norm_eq_one_of_valuation_eq_one 𝒜 hπ (hcj x hxS) (hc x)
    have hf1 := (hRj.2.2.2.2.1 _ _ (hf' x hxS) _ hadm).1
    rw [map_zero, sub_zero] at hf1
    have : ‖π ⟨_, hcj x hxS⟩ + f' x hxS (Desingularization.HenselianFunctions.evalPoint π σ)‖ = 1 := by
      refine (norm_eq_of_norm_sub_lt ?_).trans hc1
      rw [add_sub_cancel_left, hc1]; exact hf1
    rw [nnnorm_eq_one_of_norm_eq_one this, mul_one]
  have hgen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial S' 𝒜.gr, v (evalInField 𝒜 S' q) = 1 ∧ f * evalInField 𝒜 S' q = evalInField 𝒜 S' p := by
    intro f hf
    obtain ⟨a, ha, b, hb, hvb, hfab⟩ := hs₁gen f hf
    have hsub : Subring.closure ((𝒜.gr : Set K) ∪ ↑s₁) ≤ (evalInField 𝒜 S').range := by
      rw [Subring.closure_le]
      rintro x (hx | hx)
      · exact ⟨C ⟨x, hx⟩, by simp [evalInField]⟩
      · exact ⟨X ⟨x, by rw [hS']; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩, by simp [evalInField]⟩
    obtain ⟨p, hp⟩ := hsub ha
    obtain ⟨q, hq⟩ := hsub hb
    have hb0 : b ≠ 0 := by intro h; rw [h] at hvb; simp at hvb
    refine ⟨p, q, by rw [hq]; exact hvb, ?_⟩
    rw [hp, hq, hfab, div_mul_cancel₀ _ hb0]
  have hγS : ∀ x ∈ sγ, x ∈ S' := fun x hx => by
    rw [hS']; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  let xj : K → 𝒜.R j := fun x => if hx : x ∈ 𝒜.R j then ⟨x, hx⟩ else 0
  have hxj : ∀ x (hx : x ∈ 𝒜.R j), xj x = ⟨x, hx⟩ := fun x hx => dif_pos hx
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := htw (𝒜.R j) (groundField_le_chartRing 𝒜 j) e (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
    (fun x π => z x π + -π (C (xj x))) (fun x hx => by
      have h1 := IsPresentedFunction.add (hz x (hγS x hx))
        (IsPresentedFunction.neg (IsPresentedFunction.const (g := groundPolynomial 𝒜.gr (𝒜.R j) e) (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (F := F) (C (xj x))))
      rw [← map_neg, ← map_add] at h1
      obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
      have h2 := valuation_lt_one_of_norm_lt_one j ⟨ν, hνj⟩ h1 hP hs₀.1 (by
        obtain ⟨θ, hθ, h⟩ := ℓ.lnk P s₀ hP hs₀.1
        beta_reduce
        rw [hact P s₀ hP hs₀.1 x (hγS x hx), point_C, hxj x (𝒜.gr_mem j x (hsγ x hx)), ← sub_eq_add_neg]
        exact (h x (hℓ ▸ hsγ x hx)).trans_lt hθ)
      exact IsPresentedFunction.of_sub_mem h1 (by rw [sub_zero]; exact Ideal.subset_span ⟨_, h2, rfl⟩))
  have hχa : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ c : 𝒜.gr,
      χ (point 𝒜 j ⟨ν, hνj⟩ P σ) c = ℓ.act P σ c := by
    intro P σ hP hσ c
    obtain ⟨θ, hθ, h⟩ := ℓ.lnk P σ hP hσ
    rw [hχ3 _ (isAdmissible_point j ⟨ν, hνj⟩ hP hσ) ((ℓ.act P σ : K →+* F).comp 𝒜.gr.subtype)
      ⟨θ, hθ, fun c => by rw [point_C]; exact h c (by rw [hℓ]; exact c.2)⟩ (fun c hc => by
        beta_reduce
        rw [hact P σ hP hσ c (hγS c hc), hxj c (𝒜.gr_mem j c c.2)]
        simp)]
    rfl
  let D : ExtensionData 𝒜 ℓ i j := ⟨⟨ν, hνj⟩, hν0, S', hS'R, hgen, z, r, hz, hact, hX, χ, hχ1, hχ2, hχa⟩
  exact ⟨hνj, hnorm, transferMap D hL, isLetterExtension_transferMap D hL⟩

end Desingularization.LogResolution.PushedBall
