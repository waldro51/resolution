module

public import Desingularization.LogResolution.UniformizationStates.RelativeAlgebraicClosureTower

@[expose] public section

section RelativeAlgebraicClosureAlgebraic

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section

theorem isAlgebraic_adjoin_relativeAlgebraicClosure_singleton {K S : Type u} [NormedField K] [NormedField S] [IsUltrametricDist S] [NormedAlgebra K S]
    (b : S) (y : relativeAlgebraicClosure K S {b}) :
    IsAlgebraic (IntermediateField.adjoin K {(⟨b, mem_relativeAlgebraicClosure_singleton_self b⟩ : relativeAlgebraicClosure K S {b})}) y := by
  set b' : relativeAlgebraicClosure K S {b} := ⟨b, mem_relativeAlgebraicClosure_singleton_self b⟩
  have halg : IsAlgebraic (IntermediateField.adjoin K {b}) (y : S) := mem_relativeAlgebraicClosure_iff.1 y.2
  have hmap : (IntermediateField.adjoin K {b'}).map (relativeAlgebraicClosure K S {b}).val = IntermediateField.adjoin K {b} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let f : IntermediateField.adjoin K {b'} →+* IntermediateField.adjoin K {b} :=
    ((IntermediateField.equivOfEq hmap).toRingEquiv.toRingHom).comp
      (IntermediateField.equivMap (IntermediateField.adjoin K {b'}) (relativeAlgebraicClosure K S {b}).val).toRingEquiv.toRingHom
  refine IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := ((relativeAlgebraicClosure K S {b}).val : relativeAlgebraicClosure K S {b} →+* S))
    halg ?_ Subtype.val_injective ?_
  · intro z
    obtain ⟨w, hw⟩ := (IntermediateField.equivMap (IntermediateField.adjoin K {b'}) (relativeAlgebraicClosure K S {b}).val).surjective
      ((IntermediateField.equivOfEq hmap).symm z)
    refine ⟨w, ?_⟩
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, hw, AlgEquiv.apply_symm_apply]
  · ext z
    rfl

theorem isAlgebraic_intermediateField_map {C M S : Type u} [Field C] [Field M] [Field S] [Algebra C M] [Algebra C S]
    (f : M →ₐ[C] S) (K : IntermediateField C M) {x : M} (hx : IsAlgebraic K x) :
    IsAlgebraic (K.map f) (f x) := by
  refine IsAlgebraic.ringHom_of_comp_eq (f := (IntermediateField.equivMap K f).toRingEquiv.toRingHom)
    (g := (f : M →+* S)) hx (IntermediateField.equivMap K f).injective ?_
  ext z
  rfl

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end RelativeAlgebraicClosureAlgebraic

section ImmediateIntermediateField

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

theorem tensorSpectrumConnected_of_hereditary_singleton {p : ℕ} (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u})
    (Cond : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], Prop)
    (hered : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M),
      Cond C → @Cond C₁ _ (normedAlgebraIntermediateField C₁))
    (one : ∀ (C : Type u) [NormedField C] [NormedAlgebra C M], IsCompleteAlgClosedBase p C → Cond C →
      ∀ a : M, TensorSpectrumConnected C (relativeAlgebraicClosure C M {a}))
    {C : Type u} [NormedField C] [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) (hc : Cond C) : TensorSpectrumConnected C M := by
  refine isConnected_tensorSpectrum_of_adjoinFinset fun s => ?_
  let e : Fin s.card → M := fun i => (s.equivFin.symm i : M)
  refine tensorSpectrumConnected_of_le hAm ?_ (tensorSpectrumConnected_relativeAlgebraicClosure_range hAm hCl Cond (fun C _ _ C₁ h => hered C C₁ h) one s.card C hC hc e)
  intro x hx
  have hs : (s : Set M) ⊆ Set.range e := by
    intro y hy
    exact ⟨s.equivFin ⟨y, hy⟩, by simp [e]⟩
  have hx' : x ∈ IntermediateField.adjoin C (Set.range e) :=
    IntermediateField.adjoin.mono _ _ _ hs hx
  rw [mem_relativeAlgebraicClosure_iff]
  exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (Set.range e)) (A := M) ⟨x, hx'⟩

def IsImmediate (C : Type u) [NormedField C] [NormedAlgebra C M] : Prop :=
  ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isImmediate_intermediateField {C : Type u} [NormedField C] [NormedAlgebra C M] (C₁ : IntermediateField C M)
    (h : IsImmediate (M := M) C) : @IsImmediate M _ C₁ _ (normedAlgebraIntermediateField C₁) := by
  intro x hx
  obtain ⟨c, hc⟩ := h x hx
  exact ⟨algebraMap C C₁ c, hc⟩

omit [CompleteSpace M] [IsAlgClosed M] in
theorem tensorSpectrumConnected_singleton_of_isImmediate {p : ℕ} (hOne : TensorConnectedOfSimpleAdjoin.{u} p) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (hC : IsCompleteAlgClosedBase p C) (h : IsImmediate (M := M) C) (a : M) : TensorSpectrumConnected C (relativeAlgebraicClosure C M {a}) := by
  refine hOne C (relativeAlgebraicClosure C M {a}) ⟨a, mem_relativeAlgebraicClosure_singleton_self a⟩ hC (Or.inr fun x hx => ?_) (isAlgebraic_adjoin_relativeAlgebraicClosure_singleton a)
  have hx' : (x : M) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨c, hc⟩ := h x hx'
  exact ⟨c, hc⟩

theorem tensorSpectrumConnected_of_isImmediate {p : ℕ} (hOne : TensorConnectedOfSimpleAdjoin.{u} p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u})
    {C : Type u} [NormedField C] [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) (h : IsImmediate (M := M) C) :
    TensorSpectrumConnected C M :=
  tensorSpectrumConnected_of_hereditary_singleton hAm hCl (fun C _ _ => IsImmediate (M := M) C) (fun C _ _ C₁ hc => isImmediate_intermediateField C₁ hc)
    (fun C _ _ hC hc a => tensorSpectrumConnected_singleton_of_isImmediate hOne hC hc a) hC h

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end ImmediateIntermediateField
