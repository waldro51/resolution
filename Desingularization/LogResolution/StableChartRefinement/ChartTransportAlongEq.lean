module

public import Desingularization.LogResolution.StableChartRefinement.FlowConfigurationAppend
public import Desingularization.LogResolution.StableChartRefinement.TranslationCoeffUniqueness
public import Desingularization.LogResolution.StableChartRefinement.AppendExponents

@[expose] public section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {F₁ F₂ : IntermediateField k Ω}

irreducible_def chartOfEq (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) : ValuationChart (normValuation Ω) F₂ := h ▸ C

theorem hasMonomialDenominators_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (A : Subalgebra k Ω) :
    (chartOfEq h C).HasMonomialDenominators A ↔ C.HasMonomialDenominators A := by
  rw [chartOfEq_def]
  subst h
  rfl

theorem isAdaptedMonomial_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (ψ : Ω) :
    (chartOfEq h C).IsAdaptedMonomial ψ ↔ C.IsAdaptedMonomial ψ := by
  rw [chartOfEq_def]
  subst h
  rfl

theorem isStableAt_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) {N : ℕ} (a : Fin N → Ω)
    (g : Ω ≃ₐ[k] Ω) :
    IsStableAt κg (chartOfEq h C) a g ↔ IsStableAt κg C a g := by
  rw [chartOfEq_def]
  subst h
  rfl

theorem scaledCoeffsIntegral_axisOfEq_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (A : FormalFlow F₁) (z : Ω) :
    ScaledCoeffsIntegral (axisOfEq h A) (chartOfEq h C) z ↔ ScaledCoeffsIntegral A C z := by
  rw [chartOfEq_def, axisOfEq_def]
  subst h
  rfl

theorem existsScaledCoeffUnit_axisOfEq_chartOfEq_iff (h : F₁ = F₂) (C : ValuationChart (normValuation Ω) F₁) (A : FormalFlow F₁) (z : Ω) :
    ExistsScaledCoeffUnit (axisOfEq h A) (chartOfEq h C) z ↔ ExistsScaledCoeffUnit A C z := by
  rw [chartOfEq_def, axisOfEq_def]
  subst h
  rfl

theorem axisOfEq_axisOfEq_symm (h : F₁ = F₂) (A : FormalFlow F₂) : axisOfEq h (axisOfEq h.symm A) = A := by
  rw [axisOfEq_def, axisOfEq_def]
  subst h
  rfl

theorem apply_eq_self_of_mem_adjoinTuple (g : Ω ≃ₐ[k] Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    (hK : ∀ f ∈ K₀, g f = f) (hT : ∀ i, g (T i) = T i) : ∀ f ∈ adjoinTuple K₀ T, g f = f := by
  intro f hf
  let E : IntermediateField k Ω :=
    ((g : Ω →+* Ω).eqLocusField (RingHom.id Ω)).toIntermediateField (fun c => g.commutes c)
  have hle : adjoinTuple K₀ T ≤ E := sup_le (fun x hx => hK x hx)
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hT i))
  exact hle hf

theorem adjoinTuple_adjoinTuple_append_single (K₀ : IntermediateField k Ω) {j s : ℕ} (T : Fin j → Ω) (u₀ : Ω)
    (u : Fin s → Ω) :
    adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u) := by
  rw [← adjoinTuple_adjoinTuple_eq_append, adjoinTuple_adjoinTuple_eq_append (adjoinTuple K₀ T)]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall

end
