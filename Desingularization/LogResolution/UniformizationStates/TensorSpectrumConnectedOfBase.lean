module

public import Desingularization.LogResolution.UniformizationStates.SphericallyCompleteBase

@[expose] public section

section RelativeAlgebraicClosureConnectedness

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

omit [CompleteSpace M] [IsAlgClosed M] in
theorem tensorSpectrumConnected_relativeAlgebraicClosure_singleton {p : ℕ} (hOne : TensorConnectedOfSimpleAdjoin.{u} p) (hMax : ExistsMaximalImmediate.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (hC : IsCompleteAlgClosedBase p C) (a : M) : TensorSpectrumConnected C (relativeAlgebraicClosure C M {a}) := by
  have := hC.um
  obtain ⟨Ĉ, _, _, _, hsph, himm⟩ := hMax C
  have hB : IsCompleteAlgClosedBase p Ĉ := isCompleteAlgClosedBase_of_sphericallyComplete hAmb hC hsph himm
  have : CompleteSpace Ĉ := hB.cpl
  have : IsAlgClosed Ĉ := hB.ac
  have hCĈ : TensorSpectrumConnected C Ĉ := tensorSpectrumConnected_of_isImmediate hOne hAm hCl (M := Ĉ) hC himm
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ := hAm C Ĉ M (algebraMap C Ĉ) (algebraMap C M)
    (fun x => ⟨norm_algebraMap' _ _, norm_algebraMap' _ _⟩)
  letI nĈS : NormedAlgebra Ĉ S :=
    { f₁.toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f₁ c * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, h₁] }
  letI nCS : NormedAlgebra C S :=
    { (f₁.comp (algebraMap C Ĉ)).toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f₁ (algebraMap C Ĉ c) * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, h₁, norm_algebraMap'] }
  haveI : IsScalarTower C Ĉ S := IsScalarTower.of_algebraMap_eq fun c => rfl
  let f₂' : M →ₐ[C] S :=
    { f₂ with
      commutes' := fun c => by
        show f₂ (algebraMap C M c) = f₁ (algebraMap C Ĉ c)
        exact (RingHom.congr_fun hc c).symm }
  have hE := tensorSpectrumConnected_singleton_of_sphericallyComplete (C := C) hOne hCĈ hB hsph (f₂' a)
  letI := normedAlgebraOfScalarTower (C := C) (relativeAlgebraicClosure Ĉ S {f₂' a})
  let g : relativeAlgebraicClosure C M {a} →ₐ[C] relativeAlgebraicClosure Ĉ S {f₂' a} :=
    { toFun := fun x => ⟨f₂' x, map_mem_relativeAlgebraicClosure_singleton f₂' h₂ a x.2⟩
      map_one' := Subtype.ext (map_one f₂')
      map_mul' := fun x y => Subtype.ext (map_mul f₂' (x : M) y)
      map_zero' := Subtype.ext (map_zero f₂')
      map_add' := fun x y => Subtype.ext (map_add f₂' (x : M) y)
      commutes' := fun c => Subtype.ext (by
        rw [IsScalarTower.algebraMap_apply C Ĉ (relativeAlgebraicClosure Ĉ S {f₂' a})]
        exact f₂'.commutes c) }
  exact isConnected_tensorSpectrum_of_isometry hAm g (fun x => h₂ x) hE

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end RelativeAlgebraicClosureConnectedness

section TensorSpectrumConnectedOfBase

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

theorem tensorSpectrumConnectedOfBase_of_tensorConnected {p : ℕ} (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (hOne : TensorConnectedOfSimpleAdjoin.{u} p) (hMax : ExistsMaximalImmediate.{u}) : TensorSpectrumConnectedOfBase.{u} p := by
  intro C N _ _ _ _ hC
  obtain ⟨S, _, _, _, _, f, hf⟩ := hAmb N
  letI nCS : NormedAlgebra C S :=
    { (f.comp (algebraMap C N)).toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f (algebraMap C N c) * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, hf, norm_algebraMap'] }
  let f' : N →ₐ[C] S := { f with commutes' := fun c => rfl }
  refine isConnected_tensorSpectrum_of_isometry hAm f' hf ?_
  exact tensorSpectrumConnected_of_hereditary_singleton hAm hCl (fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun C _ _ hC _ a => tensorSpectrumConnected_relativeAlgebraicClosure_singleton hOne hMax hAm hCl hAmb hC a) hC trivial

end Desingularization.LogResolution.AlgClosedValuedFields

end TensorSpectrumConnectedOfBase
