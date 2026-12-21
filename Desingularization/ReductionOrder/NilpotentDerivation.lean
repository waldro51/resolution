module

public import Desingularization.CompleteValuedFields.AffineLineFibrationDefs
public import Desingularization.ReductionOrder.DerivationKernel

@[expose] public section

universe u

namespace Desingularization.NilpotentDerivations

theorem nilpotentDerivationHasSlice {p : ℕ} [Fact p.Prime] : NonarchimedeanAnalysis.NilpotentDerivationHasSlice.{u} p := by
  intro O _ _ _ σ _ _ v i hnil hu
  exact OrderFiltration.exists_kernel_eq_range_subst_of_iterate_eq_zero p v i hnil hu

end Desingularization.NilpotentDerivations
