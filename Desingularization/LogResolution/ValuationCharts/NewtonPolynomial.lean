module

public import Desingularization.LogResolution.ValuationCharts.Monomials

@[expose] public section

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.NewtonIteration

variable {Ω : Type u} [Field Ω]

theorem coe_aeval {k : Type u} [Field k] [Algebra k Ω] (E : IntermediateField k Ω) {m : ℕ}
    (W : Fin m → E) (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : E) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P :=
  MvPolynomial.comp_aeval_apply (f := W) E.val P

end Desingularization.LogResolution.LocalUniformizationCharts.NewtonIteration
