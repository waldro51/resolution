module

public import Desingularization.LogResolution.AbhyankarInequality.TypeFourSeparableExtension

@[expose] public section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.SeparableClosureField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def closureField (w : Valuation Ω ℝ≥0) (F : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {a | IsInClosure w F a}
  mul_mem' ha hb := HenselizationField.isInClosure_mul ha hb
  one_mem' := HenselizationField.isInClosure_of_mem F.one_mem
  add_mem' ha hb := HenselizationField.isInClosure_add ha hb
  zero_mem' := HenselizationField.isInClosure_of_mem F.zero_mem
  algebraMap_mem' c := HenselizationField.isInClosure_of_mem (F.algebraMap_mem c)
  inv_mem' _ ha := HenselizationField.isInClosure_inv ha

end Desingularization.LogResolution.Henselization.SeparableClosureField
