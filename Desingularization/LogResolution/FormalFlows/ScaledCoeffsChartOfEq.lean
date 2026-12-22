module

public import Desingularization.LogResolution.FormalFlows.ChartOfEq
public import Desingularization.LogResolution.PushedValuations.TightTranslation

@[expose] public section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace ScaledCoefficients

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem scaledCoeffs_chartOfEq_of_isExtensionTo {L F₁ : IntermediateField k Ω} {m : ℕ} (bb : Fin m → Ω) (hG : F₁ = adjoinTuple L bb)
    (A : FormalFlow L) (h₁ : L ≤ F₁) (Zs : Set Ω) (hZ : Zs = Set.range bb) (A' : FormalFlow F₁) (hA' : A.IsExtensionTo h₁ Zs A')
    (A'' : FormalFlow (adjoinTuple L bb)) (hA'' : A.IsExtensionTo le_sup_left (Set.range bb) A'') (C' : ValuationChart (normValuation Ω) F₁) (z : Ω) :
    (ScaledCoeffsIntegral A' C' z → ScaledCoeffsIntegral A'' (StabilizingChartTheoremCorankSucc.chartOfEq hG C') z) ∧
    (ExistsScaledCoeffUnit A' C' z → ExistsScaledCoeffUnit A'' (StabilizingChartTheoremCorankSucc.chartOfEq hG C') z) := by
  subst F₁ Zs
  rw [StabilizingChartTheoremCorankSucc.chartOfEq_def]
  have hco := ExtensionCoefficients.coeff_eq_of_isExtensionTo hA' hA''
  exact ⟨(scaledCoeffsIntegral_congr_coeff (A := A') (A' := A'') (fun e f => hco f e) C' z).mp,
    (existsScaledCoeffUnit_congr_coeff (A := A') (A' := A'') (fun e f => hco f e) C' z).mp⟩

end ScaledCoefficients
end PushedRefinement
end Desingularization.LogResolution.PushedBall

end
