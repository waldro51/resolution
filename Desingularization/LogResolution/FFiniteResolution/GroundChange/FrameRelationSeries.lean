module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.LimitFrameDatum

@[expose] public section

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries

variable {p : ℕ} {E κ H : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] [NormedField H]

noncomputable def frameRelationSeries (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H)
    (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (i : Fin F.nf) : MvPowerSeries (Fin F.m) H :=
  restrictYZero (MvPolynomial.eval₂ al₂ (frameLinearForms B (F.a.map τ)) (F.f i))

noncomputable def residueNorm (F : FrobeniusFiniteFrame p E κ) (τ : E →+* H) (B : Matrix (Fin F.m) (Fin F.m) H)
    (al₂ : κ →+* MvPowerSeries (Fin F.m ⊕ Fin F.M1) H) (g : MvPowerSeries (Fin F.m) H) : ℝ :=
  ⨅ q : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2},
    Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q.1.1 i * frameRelationSeries F τ B al₂ i + q.1.2 * (X ⟨0, F.m_pos⟩ - 1))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.AmbientFrame
