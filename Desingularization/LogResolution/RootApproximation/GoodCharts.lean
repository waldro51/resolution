module

public import Desingularization.LogResolution.ValuationCharts.ChartDefs
public import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

open scoped NNReal

universe u

namespace Desingularization.LogResolution.GoodCharts

section

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def IsLastDominantIndex (r : ℝ≥0) (F : PowerSeries Ω) (n : ℕ) (γ : ℝ≥0) : Prop :=
  w (PowerSeries.coeff n F) * r ^ n = γ ∧ (∀ i, w (PowerSeries.coeff i F) * r ^ i ≤ γ) ∧
    ∀ i, n < i → w (PowerSeries.coeff i F) * r ^ i < γ

end

end Desingularization.LogResolution.GoodCharts
