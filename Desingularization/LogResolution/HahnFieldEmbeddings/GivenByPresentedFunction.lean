module

public import Desingularization.LogResolution.HahnFieldEmbeddings.ExtensionValuation
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
public import Desingularization.LogResolution.StableChartRefinement.FourthChartPointMap

@[expose] public section

section ScaledParameters

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.HenselianFunctions.HenselLemma

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_scaledParams_adjoinTuple (Y : PushedValuationWithFamilies X) : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val Y.s' 1 := by
  have h1 := GaussTupleAppend.isGaussTuple_mono (le_sup_left : K ≤ adjoinTuple K a) Y.gauss
  have h2 := GaussTupleAppend.isGaussTuple_of_append h1
  exact MonomialElements.isGaussTuple_of_append_left h2

theorem isGaussTuple_scaledParams_extensionField (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) (extensionField Z).val Y.s' 1 := by
  have hle : adjoinTuple (adjoinTuple K ![Y.u]) Y.s' ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    have hK : K ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
      le_trans le_sup_left le_sup_left
    have hT : ∀ j, Fin.append ![Y.u] (Fin.append Y.s' Y.c) j ∈
        adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := fun j =>
      (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K a) _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    refine sup_le (sup_le hK ?_) ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := hT (Fin.castAdd (X.e + X.e) 0)
      simp only [Fin.append_left] at this
      simpa using this
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have := hT (Fin.natAdd 1 (Fin.castAdd X.e i))
      simp only [Fin.append_right, Fin.append_left] at this
      exact this
  have h2 := GaussTupleAppend.isGaussTuple_mono hle Z.gauss
  exact MonomialElements.isGaussTuple_adjoinTuple_swap (isGaussTuple_scaledParams_adjoinTuple Y) h2

theorem isGaussPoint_integerInclusion_scaledParams (Z : GaussExtension Y) : Desingularization.HenselianFunctions.IsGaussPoint (integerInclusion Z) Y.s' := by
  have hG := isGaussTuple_scaledParams_extensionField Z
  refine ⟨fun i => ?_, fun q d => ?_⟩
  · have := hG.1 i
    rw [NormedField.valuation_apply] at this
    have h : ‖Y.s' i‖ = 1 := by rw [← coe_nnnorm, this]; simp
    exact h.le
  · have h := hG.2 (MvPolynomial.map (extensionValuation Z).integer.subtype q) d
    rw [coeff_map, eval₂_map] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one,
      NormedField.valuation_apply] at h
    have h' : ‖integerInclusion Z (q.coeff d)‖₊ ≤ ‖Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) Y.s' q‖₊ := h
    exact_mod_cast h'

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps

end ScaledParameters

section ScaledPointMaps

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_le_norm_gaussVariable_of_radius_mul_le_one {ν : K} (hν : X.ρ * ‖(ν : Ω)‖₊ ≤ 1) : ‖(ν : Ω)‖ ≤ ‖Y.u‖ := by
  have hu : ‖Y.u‖₊ = Y.ru := by
    have := normValuation_gaussVariable Y
    rwa [NormedField.valuation_apply] at this
  have h : X.ρ * ‖(ν : Ω)‖₊ < X.ρ * Y.ru := lt_of_le_of_lt hν Y.ru_gt
  have h2 : ‖(ν : Ω)‖₊ < Y.ru := lt_of_mul_lt_mul_left h (by positivity)
  rw [← coe_nnnorm, ← coe_nnnorm (Y.u), hu]
  exact_mod_cast h2.le

noncomputable def secondScaleDivGaussVariable (Z : GaussExtension Y) : (extensionValuation Z).integer := divGaussVariable Z (X.ν₂ : K) (norm_le_norm_gaussVariable_of_radius_mul_le_one X.ν_le.1)
noncomputable def fourthScaleDivGaussVariable (Z : GaussExtension Y) : (extensionValuation Z).integer := divGaussVariable Z (X.ν₄ : K) (norm_le_norm_gaussVariable_of_radius_mul_le_one X.ν_le.2.2)

noncomputable def secondPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₁) (π : MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) : Ω :=
  X.T₂ true (π.comp (scaleVarsHom Z X.C₂ X.e (secondScaleDivGaussVariable Z))) b
noncomputable def fourthPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₃) (π : MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) : Ω :=
  X.T₄ (π.comp (scaleVarsHom Z X.C₄ X.e (fourthScaleDivGaussVariable Z))) b

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isPresentedFunction_secondPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₁) : Desingularization.LogResolution.PushedBall.IsPresentedFunction (PushedBall.groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer X.e) (secondPointMapAtScaled Z b) := by
  let b' : centerSubring X.C₂ := ⟨(b : K), (X.h₂ true).le.1.1 b.2⟩
  exact ⟨_, isPresentedFunctionWithResidue_comp_scaleVarsHom Z X.C₂ X.e (secondScaleDivGaussVariable Z) (GroundSubfield.isPresentedFunctionWithResidue_secondChart X true b b' rfl)⟩

theorem isPresentedFunction_fourthPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₃) : Desingularization.LogResolution.PushedBall.IsPresentedFunction (PushedBall.groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer X.e) (fourthPointMapAtScaled Z b) := by
  let b' : centerSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 b.2⟩
  exact ⟨_, isPresentedFunctionWithResidue_comp_scaleVarsHom Z X.C₄ X.e (fourthScaleDivGaussVariable Z) (GroundSubfield.isPresentedFunctionWithResidue_fourthChart X b b' rfl)⟩

theorem isIsometricPoint_val : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) (K.val) := fun f => by
  simp [Desingularization.restrict, NormedField.valuation_apply]

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h0
  have := normValuation_gaussVariable Y
  rw [h0, map_zero] at this
  exact (ne_of_lt Y.ru_pos) this

theorem secondPointMapAtScaled_evalPoint_gaussVariable_mul (Z : GaussExtension Y) (b : centerSubring X.C₁) :
    secondPointMapAtScaled Z b (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_integerInclusion_scaledParams Z).1
  have h := (X.h₂ true).act K.val Y.s' isIsometricPoint_val hs
  have e1 : (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i).comp (scaleVarsHom Z X.C₂ X.e (secondScaleDivGaussVariable Z)) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun l => K.val (X.ν₂ : K) * Y.s' l := by
    rw [evalPoint_comp_scaleVarsHom]
    congr 1
    funext i
    show ((X.ν₂ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₂ : K) : Ω) * Y.s' i
    field_simp [gaussVariable_ne_zero Y]
  rw [secondPointMapAtScaled, e1, h]
  rfl

theorem fourthPointMapAtScaled_evalPoint_gaussVariable_mul (Z : GaussExtension Y) (b : centerSubring X.C₃) :
    fourthPointMapAtScaled Z b (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i) = X.Θ.act K.val Y.s' (b : K) := by
  have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_integerInclusion_scaledParams Z).1
  have h := X.h₄.act K.val Y.s' isIsometricPoint_val hs
  have e1 : (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) fun i => Y.u * Y.s' i).comp (scaleVarsHom Z X.C₄ X.e (fourthScaleDivGaussVariable Z)) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun l => K.val (X.ν₄ : K) * Y.s' l := by
    rw [evalPoint_comp_scaleVarsHom]
    congr 1
    funext i
    show ((X.ν₄ : K) : Ω) / Y.u * (Y.u * Y.s' i) = ((X.ν₄ : K) : Ω) * Y.s' i
    field_simp [gaussVariable_ne_zero Y]
  rw [fourthPointMapAtScaled, e1, h]
  rfl

theorem secondPointMapAtScaled_eq_fourthPointMapAtScaled (Z : GaussExtension Y) (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hb : (b : K) = b₃) :
    ∀ σ : Fin X.e → Ω, (∀ i, ‖σ i‖ ≤ 1) → secondPointMapAtScaled Z b (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) σ) = fourthPointMapAtScaled Z b₃ (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) σ) := by
  intro σ hσ
  obtain ⟨a₁, h1⟩ := isPresentedFunction_secondPointMapAtScaled Z b
  obtain ⟨a₂, h2⟩ := isPresentedFunction_fourthPointMapAtScaled Z b₃
  have hu : ‖Y.u‖₊ = Y.ru := Y.nnnorm_gaussVariable
  have hG := PushedPoint.isGaussTuple_mul (isGaussTuple_scaledParams_extensionField Z) (fun _ => (⟨Y.u, gaussVariable_mem_extensionField Z⟩ : extensionField Z))
  have e1 : (fun i => (1 : Fin X.e → ℝ≥0) i * ‖(((⟨Y.u, gaussVariable_mem_extensionField Z⟩ : extensionField Z) : extensionField Z) : Ω)‖₊) = fun _ => Y.ru := by
    funext i
    simp [hu]
  rw [e1] at hG
  have hG' := PushedPoint.isGaussTupleOver_of_isGaussTuple hG
  have e2 : (fun i => Y.s' i * (((⟨Y.u, gaussVariable_mem_extensionField Z⟩ : extensionField Z) : extensionField Z) : Ω)) = fun i => Y.u * Y.s' i := by
    funext i
    exact mul_comm _ _
  rw [e2] at hG hG'
  have := GroundSubfield.eq_zero_on_fiber_of_eq_zero_at_gaussPoint (v := extensionValuation Z) (isGround_groundIn_extensionValuation Z) ⟨_, IsPresentedFunction.add h1 (IsPresentedFunction.neg h2)⟩ (integerInclusion Z)
    (fun r => (mem_integer_extensionValuation_iff Z _).1 r.2) (fun r hr => by rw [extensionValuation_apply] at hr; exact_mod_cast hr) (extensionField Z).toSubfield
    (fun x => (x : extensionField Z).2) _ Y.ru (by exact_mod_cast Y.ru_pos) (by exact_mod_cast Y.ru_lt.le) hG'
    (fun i => ((GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hG).1 i).le) (by simp only [secondPointMapAtScaled_evalPoint_gaussVariable_mul, fourthPointMapAtScaled_evalPoint_gaussVariable_mul, hb, add_neg_cancel]) σ hσ
  exact add_neg_eq_zero.1 this

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps

end ScaledPointMaps

section GivenByPresentedFunction

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def IsGivenByPresentedFunction (Z : GaussExtension Y) (x : extensionField Z) : Prop :=
  ∃ f : (MvPolynomial (Fin X.e) (extensionValuation Z).integer →+* Ω) → Ω, Desingularization.LogResolution.PushedBall.IsPresentedFunction (PushedBall.groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer X.e) f ∧
    (∀ j c ϑ, IsSpecialisationAt Z j c ϑ → ϑ x = f (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) (constantsAtRatio Z j c))) ∧ Z.Qb x = f (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) Y.s')

theorem integerInclusion_comp_centerSubringToInteger (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) : (integerInclusion Z).comp (centerSubringToInteger Z Ch) = restrictPoint K.val (centerSubring Ch) :=
  RingHom.ext fun _ => rfl

variable [CompleteSpace Ω] [IsAlgClosed Ω]

section
variable (Z : GaussExtension Y)

theorem isGivenByPresentedFunction_add {x y : extensionField Z} (hx : IsGivenByPresentedFunction Z x) (hy : IsGivenByPresentedFunction Z y) : IsGivenByPresentedFunction Z (x + y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  refine ⟨fun π => f π + g π, ⟨_, IsPresentedFunction.add hf hg⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_add, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_add, hf2, hg2]

theorem isGivenByPresentedFunction_mul {x y : extensionField Z} (hx : IsGivenByPresentedFunction Z x) (hy : IsGivenByPresentedFunction Z y) : IsGivenByPresentedFunction Z (x * y) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  obtain ⟨g, ⟨a₂, hg⟩, hg1, hg2⟩ := hy
  refine ⟨fun π => f π * g π, ⟨_, IsPresentedFunction.mul hf hg⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_mul, hf1 j c ϑ h, hg1 j c ϑ h]
  · rw [map_mul, hf2, hg2]

theorem isGivenByPresentedFunction_neg {x : extensionField Z} (hx : IsGivenByPresentedFunction Z x) : IsGivenByPresentedFunction Z (-x) := by
  obtain ⟨f, ⟨a₁, hf⟩, hf1, hf2⟩ := hx
  refine ⟨fun π => - f π, ⟨_, IsPresentedFunction.neg hf⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [map_neg, hf1 j c ϑ h]
  · rw [map_neg, hf2]

theorem isGivenByPresentedFunction_of_integer (r : (extensionValuation Z).integer) (hϑ : ∀ j c ϑ, IsSpecialisationAt Z j c ϑ → ϑ (r : extensionField Z) = ((r : extensionField Z) : Ω))
    (hQ : Z.Qb (r : extensionField Z) = ((r : extensionField Z) : Ω)) : IsGivenByPresentedFunction Z (r : extensionField Z) := by
  refine ⟨fun π => π (C r), ⟨_, IsPresentedFunction.const (C r)⟩, fun j c ϑ h => ?_, ?_⟩
  · rw [hϑ j c ϑ h]; show _ = (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) _) (C r); rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl
  · rw [hQ]; show _ = (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) _) (C r); rw [Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl

theorem isGivenByPresentedFunction_zero : IsGivenByPresentedFunction Z 0 := by
  have := isGivenByPresentedFunction_of_integer Z 0 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByPresentedFunction_one : IsGivenByPresentedFunction Z 1 := by
  have := isGivenByPresentedFunction_of_integer Z 1 (fun j c ϑ _ => by simp) (by simp)
  simpa using this

theorem isGivenByPresentedFunction_variables (i : Fin (Z.m + 1)) : IsGivenByPresentedFunction Z ⟨ChartDynamics.allGaussVars Z i, variables_mem_extensionField Z i⟩ := by
  have hr : (⟨ChartDynamics.allGaussVars Z i, variables_mem_extensionField Z i⟩ : extensionField Z) ∈ (extensionValuation Z).integer :=
    (mem_integer_extensionValuation_iff Z _).2 (by
      have := normValuation_variables_lt_one Z i
      rw [NormedField.valuation_apply] at this
      exact (show ‖ChartDynamics.allGaussVars Z i‖ < 1 by exact_mod_cast this).le)
  refine isGivenByPresentedFunction_of_integer Z ⟨_, hr⟩ (fun j c ϑ h => h.2 i _ rfl) ?_
  show Z.Qb ⟨ChartDynamics.allGaussVars Z i, variables_mem_extensionField Z i⟩ = ChartDynamics.allGaussVars Z i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ (by simp [ChartDynamics.allGaussVars]), Y.Q_u _ rfl]
    simp [ChartDynamics.allGaussVars]
  · rw [Z.Qb_b j _ (by simp [ChartDynamics.allGaussVars])]
    simp [ChartDynamics.allGaussVars]

theorem isGivenByPresentedFunction_of_eq_firstChart (b : centerSubring X.C₁) (x : extensionField Z) (hx : (x : Ω) = ((b : K) : Ω)) : IsGivenByPresentedFunction Z x := by
  refine ⟨secondPointMapAtScaled Z b, isPresentedFunction_secondPointMapAtScaled Z b, fun j c ϑ h => ?_, ?_⟩
  · rw [h.1 (restrictPoint K.val (centerSubring X.C₂)) (fun _ => rfl) b x hx, secondPointMapAtScaled, evalPoint_comp_scaleVarsHom, integerInclusion_comp_centerSubringToInteger]
    have e : (fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u)) =
        fun i => integerInclusion Z (secondScaleDivGaussVariable Z) * constantsAtRatio Z j c i := funext fun i => by
      show ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u) = ((X.ν₂ : K) : Ω) / Y.u * constantsAtRatio Z j c i
      ring
    rw [e]
  · have hx' : ((b : K) : Ω) ∈ adjoinTuple K ![Y.u] := (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (b : K).2
    let b₃ : centerSubring X.C₃ := ⟨(b : K), (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 b.2)⟩
    rw [Z.Qb_Q ⟨_, hx'⟩ x hx.symm, Y.Q_eq b₃ ⟨_, hx'⟩ rfl]
    have hs : ∀ i, ‖Y.s' i‖ ≤ 1 := (isGaussPoint_integerInclusion_scaledParams Z).1
    rw [secondPointMapAtScaled_eq_fourthPointMapAtScaled Z b b₃ rfl _ hs, fourthPointMapAtScaled, evalPoint_comp_scaleVarsHom,
      integerInclusion_comp_centerSubringToInteger]
    have e : (fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) = fun i => integerInclusion Z (fourthScaleDivGaussVariable Z) * Y.s' i :=
      funext fun i => by
        show ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) = ((X.ν₄ : K) : Ω) / Y.u * Y.s' i
        ring
    rw [e]

end

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps

end GivenByPresentedFunction
