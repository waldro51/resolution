module

public import Desingularization.LogResolution.StableChartRefinement.DynamicsBallAndTransport
public import Desingularization.HenselianFunctions.OverconvergentEvaluation
public import Desingularization.LogResolution.StableChartRefinement.ApproximationOnFiber
public import Desingularization.LogResolution.AdjoinedVariables.OpenUnitBallIdeal
public import Desingularization.LogResolution.StableChartRefinement.GroundSubfieldInCharts
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
public import Desingularization.LogResolution.StableChartRefinement.FourthChartPointMap

@[expose] public section

section PresentedFunctionApproximation

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.HenselLifting Desingularization.HenselianFunctions.Overconvergence

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_eq_of_norm_sub_lt {a b : F} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖b - a‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a)
    rwa [add_sub_cancel] at this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b)
    rwa [add_sub_cancel] at this
  rw [norm_sub_rev] at h1
  refine le_antisymm (h1.trans (max_le le_rfl h.le)) ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 h)

theorem norm_evalPoint_lt_of_norm_coeff_lt {R : Type u} [CommRing R] {e : ℕ} (P : R →+* F) (s : Fin e → F) (hs : ∀ i, ‖s i‖ ≤ 1)
    (p : MvPolynomial (Fin e) R) {θ : ℝ} (hθ : 0 < θ) (h : ∀ d, ‖P (p.coeff d)‖ < θ) : ‖Desingularization.HenselianFunctions.evalPoint P s p‖ < θ := by
  classical
  rw [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_eq]
  rcases p.support.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]
    exact hθ
  obtain ⟨d, -, hd⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun d => P (p.coeff d) * ∏ i ∈ d.support, s i ^ d i)
  refine hd.trans_lt ?_
  rw [norm_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hs i)
end

variable {K : Type u} [Field K] {γg : Subfield K} (v : Valuation K ℝ≥0)
  {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_mvPolynomial_approx_of_isPresentedFunction (hγ : IsGround (groundIn γg v.integer)) {e : ℕ} (P : K →+* F) (hP : ∀ r, ‖P r‖₊ = v r) (P₀ : v.integer →+* F) (hP₀ : P₀ = P.comp v.integer.subtype)
    (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint P₀ s₀)
    (f : (MvPolynomial (Fin e) v.integer →+* F) → F) (hf : IsPresentedFunction (PushedBall.groundPolynomial γg v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f)
    (h0 : f (Desingularization.HenselianFunctions.evalPoint P₀ s₀) ≠ 0) :
    ∃ q : MvPolynomial (Fin e) v.integer, (∃ d₀, ‖P₀ (q.coeff d₀)‖ = ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      (∀ d, ‖P₀ (q.coeff d)‖ ≤ ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s) - Desingularization.HenselianFunctions.evalPoint P₀ s q‖ < ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
  set θ := ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ with hθdef
  have hθ : 0 < θ := norm_pos_iff.2 h0
  obtain ⟨q, hq⟩ := GroundSubfield.exists_mvPolynomial_approx_on_fiber hγ hf P hP (half_pos hθ)
  rw [← hP₀] at hq
  have happ : ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s) - Desingularization.HenselianFunctions.evalPoint P₀ s q‖ < θ := fun s hs =>
    (hq s hs).trans_lt (half_lt_self hθ)
  have hq0 : ‖Desingularization.HenselianFunctions.evalPoint P₀ s₀ q‖ = θ := norm_eq_of_norm_sub_lt (happ s₀ hs₀.1)
  have hle : ∀ d, ‖P₀ (q.coeff d)‖ ≤ θ := fun d => hq0 ▸ hs₀.2 q d
  refine ⟨q, ?_, hle, happ⟩
  by_contra hno
  push Not at hno
  have := norm_evalPoint_lt_of_norm_coeff_lt P₀ s₀ hs₀.1 q hθ fun d => lt_of_le_of_ne (hle d) (hno d)
  rw [hq0] at this
  exact lt_irrefl _ this

theorem exists_polynomial_point_norm_isPresentedFunction_eq (hγ : IsGround (groundIn γg v.integer)) {k : Type u} [Field k] [Algebra k F] {ω : F}
    (hω : ∀ g : Polynomial k, g ≠ 0 → ‖Polynomial.aeval ω g‖ = 1) {e : ℕ} (P : K →+* F) (hP : ∀ r, ‖P r‖₊ = v r) (P₀ : v.integer →+* F)
    (hP₀ : P₀ = P.comp v.integer.subtype) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint P₀ s₀)
    {ι : Type*} (S : Finset ι) (f : ι → (MvPolynomial (Fin e) v.integer →+* F) → F)
    (hf : ∀ j ∈ S, IsPresentedFunction (PushedBall.groundPolynomial γg v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (f j)) (h0 : ∀ j ∈ S, f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀) ≠ 0) :
    ∃ c : Fin e → Polynomial k, ∀ j ∈ S, ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ fun i => Polynomial.aeval ω (c i))‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
  classical
  have hex : ∀ j, j ∈ S → ∃ q : MvPolynomial (Fin e) v.integer, (∃ d₀, ‖P₀ (q.coeff d₀)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      (∀ d, ‖P₀ (q.coeff d)‖ ≤ ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s) - Desingularization.HenselianFunctions.evalPoint P₀ s q‖ < ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ :=
    fun j hj => exists_mvPolynomial_approx_of_isPresentedFunction v hγ P hP P₀ hP₀ s₀ hs₀ (f j) (hf j hj) (h0 j hj)
  choose! q hq1 hq2 hq3 using hex
  have hex2 : ∀ j, j ∈ S → ∃ d₀, ‖P₀ ((q j).coeff d₀)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := hq1
  choose! d₀ hd₀ using hex2
  let γ : ι → F := fun j => (P₀ ((q j).coeff (d₀ j)))⁻¹
  let qh : ι → MvPolynomial (Fin e) F := fun j => C (γ j) * map P₀ (q j)
  have hθ : ∀ j ∈ S, 0 < ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := fun j hj => norm_pos_iff.2 (h0 j hj)
  have hγ' : ∀ j ∈ S, ‖γ j‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖⁻¹ := fun j hj => by
    simp only [γ, norm_inv, hd₀ j hj]
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.exists_polynomial_norm_eval_eq_one hω S qh
    (fun j hj d => by
      simp only [qh, coeff_C_mul, coeff_map, norm_mul, hγ' j hj]
      rw [inv_mul_le_iff₀ (hθ j hj), mul_one]
      exact hq2 j hj d)
    (fun j hj => ⟨d₀ j, by
      simp only [qh, coeff_C_mul, coeff_map, norm_mul, hγ' j hj, hd₀ j hj]
      exact inv_mul_cancel₀ (hθ j hj).ne'⟩)
  refine ⟨c, fun j hj => ?_⟩
  have hs1 : ∀ i, ‖Polynomial.aeval ω (c i)‖ ≤ 1 := fun i => by
    by_cases h : c i = 0
    · simp [h]
    · exact (hω _ h).le
  have hv : ‖Desingularization.HenselianFunctions.evalPoint P₀ (fun i => Polynomial.aeval ω (c i)) (q j)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
    have := hc j hj
    simp only [qh, map_mul, eval_C, eval_map, norm_mul, hγ' j hj] at this
    have h2 : ‖eval₂ P₀ (fun i => Polynomial.aeval ω (c i)) (q j)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
      rw [inv_mul_eq_one₀ (hθ j hj).ne'] at this
      exact this.symm
    exact h2
  have h3 := hq3 j hj _ hs1
  rw [← hv] at h3
  rw [norm_eq_of_norm_sub_lt (a := Desingularization.HenselianFunctions.evalPoint P₀ (fun i => Polynomial.aeval ω (c i)) (q j)) (by rwa [norm_sub_rev]), hv]

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps

end PresentedFunctionApproximation

section ExtensionValuation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable abbrev extensionField (Z : GaussExtension Y) : IntermediateField k Ω := adjoinTuple (adjoinTuple K ![Y.u]) Z.b

noncomputable abbrev extensionValuation (Z : GaussExtension Y) : Valuation (extensionField Z) ℝ≥0 := Desingularization.restrict (normValuation Ω) (extensionField Z)

theorem le_extensionField (Z : GaussExtension Y) : K ≤ extensionField Z := le_trans le_sup_left le_sup_left

theorem gaussVariable_mem_extensionField (Z : GaussExtension Y) : Y.u ∈ extensionField Z :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))

theorem gaussVars_mem_extensionField (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ extensionField Z :=
  (le_sup_right : _ ≤ extensionField Z) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem variables_mem_extensionField (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : ChartDynamics.allGaussVars Z i ∈ extensionField Z := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [ChartDynamics.allGaussVars] using gaussVariable_mem_extensionField Z
  · simpa [ChartDynamics.allGaussVars] using gaussVars_mem_extensionField Z j

theorem extensionValuation_apply (Z : GaussExtension Y) (x : extensionField Z) : extensionValuation Z x = ‖(x : Ω)‖₊ := by
  simp [extensionValuation, Desingularization.restrict, NormedField.valuation_apply]

theorem mem_integer_extensionValuation_iff (Z : GaussExtension Y) (x : extensionField Z) : x ∈ (extensionValuation Z).integer ↔ ‖(x : Ω)‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, extensionValuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_le_one_of_mem_centerRing {L : IntermediateField k Ω} (Ch : ValuationChart (normValuation Ω) L) {x : Ω} (hx : x ∈ Ch.R) :
    ‖x‖ ≤ 1 := by
  exact_mod_cast Ch.valuation_le_one hx

noncomputable def centerSubringToInteger (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) : centerSubring Ch →+* (extensionValuation Z).integer :=
  ((IntermediateField.inclusion (le_extensionField Z)).toRingHom.comp (centerSubring Ch).subtype).codRestrict (extensionValuation Z).integer
    fun b => (mem_integer_extensionValuation_iff Z _).2 (norm_le_one_of_mem_centerRing Ch b.2)

noncomputable def integerInclusion (Z : GaussExtension Y) : (extensionValuation Z).integer →+* Ω :=
  (algebraMap (extensionField Z) Ω).comp (extensionValuation Z).integer.subtype

noncomputable def divGaussVariable (Z : GaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) : (extensionValuation Z).integer :=
  ⟨IntermediateField.inclusion (le_extensionField Z) ν / ⟨Y.u, gaussVariable_mem_extensionField Z⟩, (mem_integer_extensionValuation_iff Z _).2 (by
    have hu : Y.u ≠ 0 := by
      intro h0; have := normValuation_gaussVariable Y; rw [h0, map_zero] at this; exact (ne_of_lt Y.ru_pos) this
    show ‖(ν : Ω) / Y.u‖ ≤ 1
    rw [norm_div]; exact div_le_one_of_le₀ hν (norm_nonneg _))⟩

noncomputable def scaleVarsHom (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) :
    MvPolynomial (Fin e) (centerSubring Ch) →+* MvPolynomial (Fin e) (extensionValuation Z).integer :=
  eval₂Hom (C.comp (centerSubringToInteger Z Ch)) fun i => C w * MvPolynomial.X i

theorem evalPoint_comp_scaleVarsHom (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer)
    (σ : Fin e → Ω) :
    (Desingularization.HenselianFunctions.evalPoint (integerInclusion Z) σ).comp (scaleVarsHom Z Ch e w) = Desingularization.HenselianFunctions.evalPoint ((integerInclusion Z).comp (centerSubringToInteger Z Ch)) fun i => integerInclusion Z w * σ i := by
  ext <;> simp [Desingularization.HenselianFunctions.evalPoint, scaleVarsHom]

theorem maximalIdealMvPolynomial_le_comap_scaleVarsHom (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring Ch) e ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer e).comap (scaleVarsHom Z Ch e w) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  refine Ideal.subset_span ⟨centerSubringToInteger Z Ch r, ?_, by simp [scaleVarsHom]⟩
  rw [extensionValuation_apply]
  have : Desingularization.restrict (normValuation Ω) K (r : K) = ‖((r : K) : Ω)‖₊ := by simp [Desingularization.restrict, NormedField.valuation_apply]
  rw [this] at hr
  exact hr

theorem groundComapSubfield_le_integer (Z : GaussExtension Y) : (groundComapSubfield κg (extensionField Z)).toSubring ≤ (extensionValuation Z).integer := fun c hc =>
  (mem_integer_extensionValuation_iff Z _).2 (X.vff.1.norm_le_one _ hc)

theorem isFFiniteSubfield_groundComapSubfield_extensionField (Z : GaussExtension Y) : IsFFiniteSubfield (groundComapSubfield κg (extensionField Z)) := by
  have h := GroundSubfield.isFFiniteSubfield_groundComapSubfield X
  refine IsPresentedFunction.RingEquivTransfer.of_ringEquiv (RingEquiv.ofBijective (((IntermediateField.inclusion (le_extensionField Z)).toRingHom.comp
    (groundComapSubfield κg K).subtype).codRestrict (groundComapSubfield κg (extensionField Z)) fun c => c.2) ⟨fun x y e => ?_, fun y => ?_⟩) h
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : groundComapSubfield κg (extensionField Z) => ((z : extensionField Z) : Ω)) e))
  · exact ⟨⟨⟨y, X.vff.1.mem_of_mem_ground _ y.2⟩, y.2⟩, rfl⟩

theorem isGround_groundIn_extensionValuation (Z : GaussExtension Y) : IsGround (groundIn (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer) :=
  (IsPresentedFunction.isGround_groundIn_iff (groundComapSubfield_le_integer Z)).2 (isFFiniteSubfield_groundComapSubfield_extensionField Z)

theorem isPresentedFunctionWithResidue_comp_scaleVarsHom [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ)
    (w : (extensionValuation Z).integer)
    {g : (MvPolynomial (Fin e) (centerSubring Ch) →+* Ω) → Ω} {b}
    (hg : IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg K) (centerSubring Ch) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring Ch) e) g b) :
    IsPresentedFunctionWithResidue (groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer e)
      (fun π => g (π.comp (scaleVarsHom Z Ch e w)))
      (scaleVarsHom Z Ch e w b) :=
  IsPresentedFunction.comp_ringHom (g' := groundPolynomial (groundComapSubfield κg (extensionField Z)) (extensionValuation Z).integer e) (J := Desingularization.HenselianFunctions.maximalIdealMvPolynomial (extensionValuation Z) (extensionValuation Z).integer e)
    (scaleVarsHom Z Ch e w)
    (fun _ hx => maximalIdealMvPolynomial_le_comap_scaleVarsHom Z Ch e w hx) (fun _ => ⟨(IsPresentedFunction.isGround_groundPolynomial_iff (groundComapSubfield_le_integer Z) e).2 (isFFiniteSubfield_groundComapSubfield_extensionField Z), by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨centerSubringToInteger Z Ch r, hr, by simp [scaleVarsHom]⟩⟩) hg

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps

end ExtensionValuation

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
