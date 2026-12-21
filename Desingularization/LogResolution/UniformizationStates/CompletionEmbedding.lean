module

public import Desingularization.LogResolution.UniformizationStates.GaussNormMultiplicative
public import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation

@[expose] public section

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {F : Type*} [Field F] (σ : Ω →+* F)

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def toCompletion : Ω →+* Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w :=
  UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv (Desingularization.LogResolution.Henselization.SpectralValuation.absoluteValueOfValuation w)).symm.toRingHom

theorem nnnorm_toCompletion (x : Ω) : ‖toCompletion w x‖₊ = w x := by
  apply NNReal.eq
  rw [coe_nnnorm]
  exact Desingularization.LogResolution.Henselization.SpectralValuation.norm_coe_toAbs_eq_valuation w x

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm
