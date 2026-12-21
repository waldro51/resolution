module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public section

section SeparablePrimitiveElementDefs

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

def ExistsSeparablePrimitiveElement : Prop :=
  ∀ (Ω : Type u) [Field Ω] (κ' : Subfield Ω) {m : ℕ} (t₀ : Fin m → Ω) {ι : Type} [Fintype ι] (h : ι → Ω),
    (∀ i, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) (h i) ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) (h i)) →
    ∃ y : Ω, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) =
        (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range h) : Set Ω)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end SeparablePrimitiveElementDefs

section SeparablePrimitiveElement

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open IntermediateField

theorem existsSeparablePrimitiveElement : ExistsSeparablePrimitiveElement.{u} := by
  intro Ω _ κ' m t₀ ι _ h hh
  set E := IntermediateField.adjoin κ' (Set.range t₀) with hE
  set K := IntermediateField.adjoin E (Set.range h) with hK
  have : Finite (Set.range h) := Set.finite_range h |>.to_subtype
  have : FiniteDimensional E K :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hh i).1)
  have : Algebra.IsSeparable E K :=
    (isSeparable_adjoin_iff_isSeparable E Ω).2 (by rintro _ ⟨i, rfl⟩; exact (hh i).2)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E K
  have hsepα : IsSeparable E (α : Ω) :=
    IsSeparable.map K.val Subtype.val_injective (Algebra.IsSeparable.isSeparable E α)
  have hKy : IntermediateField.adjoin E {(α : Ω)} = K := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact α.2
    · intro x hx
      have hmem : (⟨x, hx⟩ : K) ∈ (IntermediateField.adjoin E {α} : IntermediateField E K) := by
        rw [hα]; exact IntermediateField.mem_top
      have h2 : x ∈ (IntermediateField.adjoin E {α}).map K.val := ⟨⟨x, hx⟩, hmem, rfl⟩
      rw [adjoin_map, Set.image_singleton] at h2
      exact h2
  refine ⟨(α : Ω), hsepα.isIntegral, hsepα, ?_⟩
  have e1 := adjoin_adjoin_left κ' (Set.range t₀) {(α : Ω)}
  have e2 := adjoin_adjoin_left κ' (Set.range t₀) (Set.range h)
  rw [Set.insert_eq, Set.union_comm, ← e1, ← e2, hKy]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end SeparablePrimitiveElement
