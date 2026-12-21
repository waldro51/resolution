module

public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick

@[expose] public section

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

open Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def IsThick (K : IntermediateField k Ω) : Prop := Desingularization.LogResolution.ThickLocalUniformization.IsThick (ringExpChar Ω) (Desingularization.restrict w K)

def movedGround (κ : Subfield Ω) {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) : Subfield Ω :=
  (κ.comap (K.val : K →+* Ω)).map (Q : K →+* Ω)

def IsGround (κ : Subfield Ω) (K : IntermediateField k Ω) : Prop :=
  (∀ c ∈ κ, c ∈ K) ∧ (∀ c ∈ κ, c ≠ 0 → w c = 1) ∧
    (∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) ∧
    ∃ S : Finset Ω, (K : Set Ω) ⊆ Subfield.closure ((κ : Set Ω) ∪ ↑S)

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
