module

public import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
public import Desingularization.LogResolution.StableChartRefinement.MonomialDenominatorsTransitivity
public import Desingularization.LogResolution.StableChartRefinement.TranslationSeries
public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraSupAdjoin
public import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
public import Desingularization.LogResolution.StableChartRefinement.FlowTransportAlongEq

@[expose] public section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_large_coeff_ratio_of_radius_lt_cap {L : IntermediateField k Ω} (A : FormalFlow L)
    (hth : 0 < A.radius) (hcap : A.radius < A.cap) {γ : ℝ≥0} (hγ : 1 < γ) :
    ∃ (f : L) (e : ℕ), 1 < ‖A.coeff e f / (f : Ω)‖₊ * (A.radius * γ) ^ e := by
  let t := min A.cap (A.radius * γ)
  have ht : A.radius < t := lt_min hcap (lt_mul_of_one_lt_right hth hγ)
  have htcap : t ≤ A.cap := min_le_left _ _
  have hnf : ¬ A.NormNonincreasingOnDisc t := by
    intro hF
    have hbdd : BddAbove {t : ℝ≥0 | t ≤ 1 ∧ A.NormNonincreasingOnDisc t} := ⟨1, fun s hs => hs.1⟩
    exact ht.not_ge (le_min htcap (le_csSup hbdd ⟨htcap.trans A.cap_lt.le, hF⟩))
  unfold FormalFlow.NormNonincreasingOnDisc at hnf
  push Not at hnf
  obtain ⟨f, e, hfe⟩ := hnf
  have hf : (f : Ω) ≠ 0 := by
    intro h0
    have : f = 0 := Subtype.ext h0
    simp [this, FormalFlow.coeff, axisCoeff] at hfe
  refine ⟨f, e, ?_⟩
  rw [nnnorm_div, div_mul_eq_mul_div, one_lt_div₀ (nnnorm_pos.mpr hf)]
  exact hfe.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (min_le_right _ _) e) zero_le)

theorem scaledCoeffsIntegral_congr_coeff {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ e f, A.coeff e f = A'.coeff e f)
    (C : ValuationChart (normValuation Ω) L) (z : Ω) : ScaledCoeffsIntegral A C z ↔ ScaledCoeffsIntegral A' C z := by
  unfold ScaledCoeffsIntegral; simp only [h]

theorem existsScaledCoeffUnit_congr_coeff {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ e f, A.coeff e f = A'.coeff e f)
    (C : ValuationChart (normValuation Ω) L) (z : Ω) : ExistsScaledCoeffUnit A C z ↔ ExistsScaledCoeffUnit A' C z := by
  unfold ExistsScaledCoeffUnit; simp only [h]

theorem range_append_singleton_eq_insert {m : ℕ} (u : Ω) (b : Fin m → Ω) :
    Set.range (Fin.append ![u] b) = insert u (Set.range b) := by
  rw [ChartCast.range_append]
  ext x; simp [Set.mem_insert_iff, eq_comm]

theorem isExtensionTo_castExpansion {L L₁ L₂ : IntermediateField k Ω} (A₀ : FormalFlow L) (h : L₁ = L₂) (h₁ : L ≤ L₁) (h₂ : L ≤ L₂)
    (Z : Set Ω) (A : FormalFlow L₁) (hA : A₀.IsExtensionTo h₁ Z A) : A₀.IsExtensionTo h₂ Z (ChartCast.castExpansion h A) := by
  subst h; unfold ChartCast.castExpansion; exact hA

theorem eqRec_eq_castChart {L L' : IntermediateField k Ω} (h : L = L') (C : ValuationChart (normValuation Ω) L) : h ▸ C = ChartCast.castChart h C := by
  subst h; unfold ChartCast.castChart; rfl

theorem isAffineModel_of_eq {L L' : IntermediateField k Ω} (h : L = L') {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) L A) :
    IsAffineModel κg (normValuation Ω) L' A := h ▸ hA

theorem range_eq_union_of_eq_append_cast {m s t : ℕ} (b : Fin m → Ω) (u : Fin s → Ω) (hm : t = m + s) (B : Fin t → Ω)
    (hB : ∀ i, B i = Fin.append b u (Fin.cast hm i)) : Set.range B = Set.range b ∪ Set.range u := by
  rw [← ChartCast.range_append]
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, (hB i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hm.symm i, by rw [hB]; rfl⟩

end PushedRefinement
end Desingularization.LogResolution.PushedBall

end
