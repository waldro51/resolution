module

public import Desingularization.LogResolution.StableChartRefinement.GaussNormPreservationStatements
public import Desingularization.LogResolution.StableChartRefinement.NormValuationCompleteness

@[expose] public section

section CenteredPointExtension

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem algHom_ext_firstChart (X : ChartTower p K a FF ℓA) (π π' : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (h1 : ∀ f (hf : f ∈ X.C₁.R), π ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ = π' ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩)
    (h2 : ∀ i, π ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ = π' ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩) : π = π' := by
  have hS : X.C₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ equalizerSubalgebra π π' := by
    refine sup_le (fun f hf => (mem_equalizerSubalgebra π π').2 ⟨_, h1 f hf⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (mem_equalizerSubalgebra π π').2 ⟨_, h2 i⟩
  refine AlgHom.ext fun z => ?_
  obtain ⟨_, h⟩ := (mem_equalizerSubalgebra π π').1 (mem_equalizerSubalgebra_of_centerSubalgebra π π' rfl hS z z.2)
  exact h

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (f : Ω) (hf : f ∈ centerSubalgebraSupAdjoin C a) : ‖f‖ ≤ 1 := by
  have h := centerSubalgebra_le_one (sup_adjoin_le_one (normValuation_algebraMap_eq_one hB) (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [normValuation_apply]; exact_mod_cast (ha i))) f hf
  rw [normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_of_norm_eq (hB : IsLargeHahnField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hπ : ∀ f, ‖π f‖ = ‖(f : Ω)‖) : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π := by
  refine ⟨fun f => ?_, fun i f hf => by rw [hπ, hf]⟩
  rw [hπ]
  exact ⟨norm_le_one_of_mem_centerSubalgebraAdjoin hB ha C f f.2, id⟩

theorem exists_algEquiv_extend_of_isGaussTuple (hB : IsLargeHahnField k Ω) {L : IntermediateField k Ω} (hL : IsSmall L) (P : L →ₐ[k] Ω)
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) {e : ℕ} (z z' : Fin e → Ω) (r : Fin e → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) L.val z r) (hG' : IsGaussTuple (normValuation Ω) P z' r) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧ (∀ f : L, j f = P f) ∧ ∀ i, j (z i) = z' i := by
  have hM2 : ∀ i, z i ∈ L ⊔ adjoin k (Set.range z) := fun i =>
    (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨ψ, h1, h2, h3⟩ := Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.exists_isometric_extension_of_isGaussTuple (le_sup_left : L ≤ L ⊔ adjoin k (Set.range z)) hM2 le_rfl
    hr hG hP hG'
  have htr := hL.adjoinTuple z
  obtain ⟨j, hj, hjψ⟩ := hB.ext (L ⊔ adjoin k (Set.range z)) htr ψ h3
  refine ⟨j, hj, fun f => ?_, fun i => ?_⟩
  · have := hjψ (IntermediateField.inclusion le_sup_left f)
    rw [h1] at this
    exact this
  · have := hjψ ⟨z i, hM2 i⟩
    rw [h2] at this
    exact this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end CenteredPointExtension

section NormalizedParameterBounds

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem pointLevel_subset_of_le (X : ChartTower p K a FF ℓA) {m l : ℕ} (h : l ≤ m) : X.Lev m ⊆ X.Lev l := by
  induction m with
  | zero => rw [Nat.le_zero.1 h]
  | succ m ih =>
    rcases Nat.lt_or_ge l (m + 1) with hl | hl
    · exact (X.lev_anti m).trans (ih (Nat.lt_succ_iff.1 hl))
    · rw [le_antisymm h hl]

theorem nnnorm_normalizedParameter_eq (Y : PushedValuation X) (i : Fin X.e) : ‖normalizedParameter Y i‖₊ = Y.ru⁻¹ := by
  obtain ⟨hu, hs, -⟩ := nnnorm_gaussVariable_scaledParams_familyParams Y
  simp [normalizedParameter, nnnorm_div, hu, hs i]

theorem nnnorm_normalizedParameter_le_radius (Y : PushedValuation X) (i : Fin X.e) : ‖normalizedParameter Y i‖₊ ≤ X.ρ := by
  rw [nnnorm_normalizedParameter_eq]
  have h := Y.ru_gt
  have hr := Y.ru_pos
  rw [inv_le_iff_one_le_mul₀' hr]
  rw [mul_comm]
  exact h.le

theorem norm_secondScale_mul_normalizedParameter_le_one (Y : PushedValuation X) (i : Fin X.e) : ‖((X.ν₂ : K) : Ω) * normalizedParameter Y i‖ ≤ 1 := by
  have h1 := X.ν_le.1
  have h2 : ‖((X.ν₂ : K) : Ω) * normalizedParameter Y i‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖((X.ν₂ : K) : Ω)‖₊ * ‖normalizedParameter Y i‖₊ ≤ ‖((X.ν₂ : K) : Ω)‖₊ * X.ρ :=
          mul_le_mul_of_nonneg_left (nnnorm_normalizedParameter_le_radius Y i) zero_le
      _ = X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := mul_comm _ _
      _ ≤ 1 := h1
  exact_mod_cast h2

theorem isAdmissible_evalPoint_restrictPoint (X : ChartTower p K a FF ℓA) (σ : Fin X.e → Ω) (hσ : ∀ i, ‖σ i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) σ) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) (restrictPoint K.val (centerSubring X.C₂))
    (fun r => ⟨?_, fun hr => ?_⟩) σ hσ
  · exact norm_le_one_of_mem_centerRing X.C₂ r.2
  · have : normValuation Ω ((r : K) : Ω) < 1 := hr
    rw [normValuation_apply] at this
    show ‖((r : K) : Ω)‖ < 1
    exact_mod_cast this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end NormalizedParameterBounds
