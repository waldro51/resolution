module

public import Desingularization.LogResolution.UniformizationStates.ConnectedFibers

@[expose] public section

section TensorBaseChangeResidueField

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_tensorProduct_eq_tmul_one (c : C₁) : algebraMap C₁ (C₁ ⊗[C] N') c = c ⊗ₜ 1 := by
  rw [Algebra.TensorProduct.algebraMap_apply]; rfl

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem algebraMap_tmul_one_eq_one_tmul_algebraMap (c : C) : (algebraMap C C₁ c ⊗ₜ[C] (1 : N')) = (1 : C₁) ⊗ₜ algebraMap C N' c := by
  rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C C₁ N')

include hx in
omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem apply_algebraMap_eq_norm (c : C₁) : x (algebraMap C₁ (C₁ ⊗[C] N') c) = ‖c‖ := by
  rw [algebraMap_tensorProduct_eq_tmul_one, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one]

noncomputable def tensorBaseChangeResidueField : E ⊗[C] N' →+* E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) :=
  tensorProductLift Algebra.TensorProduct.includeLeftRingHom
    ((Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))).toRingHom.comp
      ((toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)).comp
        (Algebra.TensorProduct.includeRight : N' →ₐ[C] C₁ ⊗[C] N').toRingHom)) (by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [IsScalarTower.algebraMap_apply C C₁ E c, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply', algebraMap_fractionRing_quotient_kerIdeal, algebraMap_tensorProduct_eq_tmul_one, algebraMap_tmul_one_eq_one_tmul_algebraMap])

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem tensorBaseChangeResidueField_tmul (e : E) (n : N') :
    tensorBaseChangeResidueField (E := E) hx (e ⊗ₜ n) = e ⊗ₜ toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx) ((1 : C₁) ⊗ₜ n) := by
  simp [tensorBaseChangeResidueField, tensorProductLift_tmul]

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem tensorBaseChangeResidueField_tensorMapLeft (t : C₁ ⊗[C] N') :
    tensorBaseChangeResidueField (E := E) hx (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t) =
      (1 : E) ⊗ₜ toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx) t := by
  have e : (tensorBaseChangeResidueField (E := E) hx).comp (tensorMapLeft (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom =
      (Algebra.TensorProduct.includeRight : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) →ₐ[C₁] E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))).toRingHom.comp
        (toResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) := by
    refine tensorProduct_ringHom_ext fun c n => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorMapLeft,
      Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
      tensorBaseChangeResidueField_tmul, Algebra.TensorProduct.includeRight_apply]
    have h1 : (c ⊗ₜ[C] n : C₁ ⊗[C] N') = algebraMap C₁ (C₁ ⊗[C] N') c * ((1 : C₁) ⊗ₜ n) := by
      rw [algebraMap_tensorProduct_eq_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, map_mul, ← algebraMap_fractionRing_quotient_kerIdeal, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  exact RingHom.congr_fun e t

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem comp_tensorBaseChangeResidueField_mem {z : E ⊗[C₁] FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) → ℝ}
    (hz : z ∈ tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)))) :
    (fun t => z (tensorBaseChangeResidueField hx t)) ∈ tensorSpectrum C E N' ∧
      (fun t => z (tensorBaseChangeResidueField hx (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t))) = x := by
  refine ⟨⟨fun a b => by simp [apply_mul_of_mem_tensorSpectrum hz], fun a b => by simp only [map_add]; exact apply_add_le_max_of_mem_tensorSpectrum hz _ _,
    fun e n => ?_⟩, ?_⟩
  · simp only [tensorBaseChangeResidueField_tmul, apply_tmul_of_mem_tensorSpectrum hz, norm_toResidueField, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]
  · funext t
    simp only [tensorBaseChangeResidueField_tensorMapLeft, apply_tmul_of_mem_tensorSpectrum hz, norm_toResidueField, norm_one, one_mul]

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end TensorBaseChangeResidueField

section TensorSpectrumConnectedTower

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C C₁ E N' : Type u} [NormedField C] [NormedField C₁] [NormedField E] [NormedField N']
  [IsUltrametricDist C₁] [IsUltrametricDist E] [IsUltrametricDist N']
  [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
  [NormedAlgebra C N']

variable {x : C₁ ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C C₁ N')

omit [IsUltrametricDist C₁] [IsUltrametricDist N'] in
theorem exists_eq_comp_tensorBaseChangeResidueField {y : E ⊗[C] N' → ℝ} (hy : y ∈ tensorSpectrum C E N')
    (hyx : (fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)) = x) :
    ∃ z ∈ tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))),
      (fun t => z (tensorBaseChangeResidueField hx t)) = y := by
  have hx' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx
  have hy' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hy
  let φ := (toResidueField hy').comp (tensorMapLeft (N' := N') (IsScalarTower.toAlgHom C C₁ E)).toRingHom
  have hφ : ∀ t, ‖φ t‖ = x t := by
    intro t
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_toResidueField]
    exact congrFun hyx t
  let φb : (C₁ ⊗[C] N') ⧸ kerIdeal x hx' →+* FractionRing ((E ⊗[C] N') ⧸ kerIdeal y hy') :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)) →+*
      FractionRing ((E ⊗[C] N') ⧸ kerIdeal y hy') := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (toResidueField hx' t) = φ t := by
    intro t
    simp only [θ, toResidueField, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb,
      Ideal.Quotient.lift_mk]
  have hθ : ∀ q, ‖θ q‖ = ‖q‖ := by
    intro q
    obtain ⟨a, b, -, rfl⟩ := exists_eq_toResidueField_div hx' q
    rw [map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_toResidueField, norm_toResidueField]
  have hΛ : ((toResidueField hy').comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap C₁ E) =
      θ.comp (algebraMap C₁ (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)))) := by
    ext c
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [algebraMap_fractionRing_quotient_kerIdeal, hθι]
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algebraMap_tensorProduct_eq_tmul_one,
      tensorMapLeft, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq]
  let Λ := tensorProductLift ((toResidueField hy').comp Algebra.TensorProduct.includeLeftRingHom) θ hΛ
  refine ⟨fun s => ‖Λ s‖, mem_tensorSpectrum_of_ringHom Λ fun e h => ?_, ?_⟩
  · simp only [Λ, tensorProductLift_tmul, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      norm_mul, norm_toResidueField, hθ, apply_tmul_of_mem_tensorSpectrum hy, norm_one, mul_one]
  · have e : Λ.comp (tensorBaseChangeResidueField hx) = toResidueField hy' := by
      refine tensorProduct_ringHom_ext fun e n => ?_
      simp only [RingHom.comp_apply, tensorBaseChangeResidueField_tmul, Λ, tensorProductLift_tmul,
        Algebra.TensorProduct.includeLeftRingHom_apply, hθι, φ, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, tensorMapLeft, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    simp only [← RingHom.comp_apply, e, norm_toResidueField]

omit [IsUltrametricDist C₁] in
theorem fiber_eq_image_tensorBaseChangeResidueField : tensorSpectrum C E N' ∩
    (fun y : E ⊗[C] N' → ℝ => fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)) ⁻¹' {x} =
    (fun z : E ⊗[C₁] (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))) → ℝ =>
      fun t => z (tensorBaseChangeResidueField hx t)) ''
      tensorSpectrum C₁ E (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))) := by
  ext y
  constructor
  · rintro ⟨hy, hyx⟩
    obtain ⟨z, hz, rfl⟩ := exists_eq_comp_tensorBaseChangeResidueField hx hy hyx
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(comp_tensorBaseChangeResidueField_mem hx hz).1, (comp_tensorBaseChangeResidueField_mem hx hz).2⟩

end

theorem tensorSpectrumConnected_trans {C C₁ E : Type u} [NormedField C] [NormedField C₁] [NormedField E]
    [IsUltrametricDist C₁] [IsUltrametricDist E]
    [NormedAlgebra C C₁] [NormedAlgebra C₁ E] [NormedAlgebra C E] [IsScalarTower C C₁ E]
    (h1 : TensorSpectrumConnected C C₁) (h2 : TensorSpectrumConnected C₁ E) : TensorSpectrumConnected C E := by
  intro N' _ _ _
  let f := fun y : E ⊗[C] N' → ℝ => fun t => y (tensorMapLeft (IsScalarTower.toAlgHom C C₁ E) t)
  have hf : Continuous f := continuous_pi fun t => continuous_apply _
  have hfib : ∀ x ∈ tensorSpectrum C C₁ N', IsConnected (tensorSpectrum C E N' ∩ f ⁻¹' {x}) := by
    intro x hx
    let _ := normedAlgebraResidueField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx) (apply_algebraMap_eq_norm hx)
    have : IsUltrametricDist (FractionRing ((C₁ ⊗[C] N') ⧸ kerIdeal x (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx))) :=
      instIsUltrametricDistFractionField (isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx)
    rw [fiber_eq_image_tensorBaseChangeResidueField hx]
    exact (h2 _).image _ (continuous_pi fun t => continuous_apply _).continuousOn
  refine isConnected_of_isPreconnected_fibers hf isCompact_tensorSpectrum ?_ (h1 N') fun x hx => (hfib x hx).isPreconnected
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact comp_tensorMapLeft_mem_tensorSpectrum _ (fun a => by simp [norm_algebraMap']) hy
  · intro hx
    obtain ⟨y, hy, hy2⟩ := (hfib x hx).nonempty
    exact ⟨y, hy, hy2⟩

end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end TensorSpectrumConnectedTower
