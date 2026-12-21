module

public import Desingularization.LogResolution.StableChartRefinement.ThetaMapConjugacy
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleIsometryExtension
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfConjugate
public import Desingularization.LogResolution.StableChartRefinement.IsometricExtension

@[expose] public section

section SmallAdjoinedTuples

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isSmall_adjoinTuple_gaussVars (Z : GaussExtension Y) : IsSmall (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) :=
  (X.isSmall.adjoinTuple _).adjoinTuple _

theorem isSmall_adjoinTuple_extendedPoint_fieldRange (Z : GaussExtension Y) : IsSmall (adjoinTuple Z.Qb.fieldRange a) :=
  ((isSmall_adjoinTuple_gaussVars Z).fieldRange Z.Qb).adjoinTuple _

theorem isOverOfGenericIsOver_of_exists_algEquiv [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hGc : IsGaussTuple (normValuation Ω) (adjoinTuple Z.Qb.fieldRange a).val Y.c 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) : IsOverOfGenericIsOver Z := by
  intro Q c hQ hgen
  obtain ⟨j, hj, hja, ho⟩ := hQ
  obtain ⟨g, hgi, hgΘ, hgb, -⟩ := hg
  set L₁ := adjoinTuple Z.Qb.fieldRange a
  have hσ : ∀ z : L₁, ‖((j : Ω →ₐ[k] Ω).comp L₁.val) z‖ = ‖(z : Ω)‖ := fun z => hj _
  have hx' := isGaussTuple_of_isConjugateOverChartPoint hB Z Q j hj hja ho c hgen
  obtain ⟨ι, hι, hιL, hιc⟩ := exists_isometry_extending_of_isGaussTuple hB (isSmall_adjoinTuple_extendedPoint_fieldRange Z) _ hσ Y.c (fun i => c i * Q.2 0) hGc hx'
  have hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z := fun z hz =>
    hιL ⟨z, (le_sup_left : Z.Qb.fieldRange ≤ L₁) hz⟩
  have hιa : ∀ i, ι (a i) = a i := fun i => by
    rw [hιL ⟨a i, (le_sup_right : _ ≤ L₁) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)⟩]
    exact hja i
  exact isConjugateOverChartPoint_thetaMap hB Z hGaussTupleAdjoin hGQ g hgi hgΘ hgb Q j hj hja ho c (mem_closedBallSubgroup_of_isGenericParam Z Q c hgen) ι hι hιF hιa hιc

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end SmallAdjoinedTuples

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_scaledParams_eq_one (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖Y.s' i‖ = 1 := by
  have h := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e i))
  rw [normValuation_apply, Fin.append_right, Fin.append_left, Fin.append_right] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by rw [← coe_nnnorm, nnnorm_gaussVariable]

theorem nnnorm_scaledParams_div_le_radius (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖Y.s' i / Y.u‖₊ ≤ X.ρ := by
  have h : ‖Y.s' i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, norm_scaledParams_eq_one, norm_gaussVariable]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have h2 : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    rw [div_le_iff₀ hr]; linarith
  exact_mod_cast h

theorem norm_secondScale_mul_scaledParams_div_le_one (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖((X.ν₂ : K) : Ω) * (Y.s' i / Y.u)‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by exact_mod_cast X.ν_le.1
  have h2 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast nnnorm_scaledParams_div_le_radius Y i
  nlinarith [norm_nonneg ((X.ν₂ : K) : Ω), norm_nonneg (Y.s' i / Y.u)]

theorem isAdmissible_evalPoint_restrictPoint (C : ValuationChart (normValuation Ω) K) {e : ℕ} (t : Fin e → Ω) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) t) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring C) _ (fun r => ⟨?_, fun hr => ?_⟩) t ht
  · have := MonomialElements.nnnorm_le_one_of_mem_centerRing C r.2; exact_mod_cast this
  · have : normValuation Ω ((r : K) : Ω) < 1 := hr
    rw [normValuation_apply] at this; exact_mod_cast this

theorem isAdmissible_span_norm_lt_one_restrictPoint (C : ValuationChart (normValuation Ω) K) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring C | ‖((f : K) : Ω)‖ < 1}) (restrictPoint K.val (centerSubring C)) := by
  refine ⟨fun r => by have := MonomialElements.nnnorm_le_one_of_mem_centerRing C r.2; exact_mod_cast this, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy hz)
  | smul r y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    have h1 : ‖restrictPoint K.val (centerSubring C) r‖ ≤ 1 := by have := MonomialElements.nnnorm_le_one_of_mem_centerRing C r.2; exact_mod_cast this
    calc _ ≤ 1 * ‖restrictPoint K.val (centerSubring C) y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy
