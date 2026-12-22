module

public import Desingularization.LogResolution.UniformizationStates.FractionFieldAbsoluteValue
public import Desingularization.CompleteValuedFields.AmalgamationDefs
public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis

@[expose] public section

section TensorMapLeft

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C A B T : Type u} [CommRing C] [CommRing A] [CommRing B] [CommRing T] [Algebra C A]
  [Algebra C B]

noncomputable def tensorProductLift (α : A →+* T) (β : B →+* T)
    (h : α.comp (algebraMap C A) = β.comp (algebraMap C B)) : A ⊗[C] B →+* T :=
  letI : Algebra C T := (α.comp (algebraMap C A)).toAlgebra
  (Algebra.TensorProduct.productMap ({ α with commutes' := fun _ => rfl } : A →ₐ[C] T)
    ({ β with commutes' := fun c => (RingHom.congr_fun h c).symm } : B →ₐ[C] T)).toRingHom

theorem tensorProductLift_tmul (α : A →+* T) (β : B →+* T) (h : α.comp (algebraMap C A) = β.comp (algebraMap C B))
    (a : A) (b : B) : tensorProductLift α β h (a ⊗ₜ b) = α a * β b := by
  simp [tensorProductLift]

theorem tensorProduct_funext_of_map_add {M : Type u} [AddCommGroup M] {f g : A ⊗[C] B → M}
    (hf : ∀ s t, f (s + t) = f s + f t) (hg : ∀ s t, g (s + t) = g s + g t)
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  have f0 : f 0 = 0 := by have := hf 0 0; simp at this; exact this
  have g0 : g 0 = 0 := by have := hg 0 0; simp at this; exact this
  funext t
  induction t using TensorProduct.induction_on with
  | zero => rw [f0, g0]
  | tmul a b => exact h a b
  | add s t hs ht => rw [hf, hg, hs, ht]

theorem tensorProduct_ringHom_ext {f g : A ⊗[C] B →+* T} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  RingHom.ext (congrFun (tensorProduct_funext_of_map_add (fun s t => map_add f s t) (fun s t => map_add g s t) h))

end

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

theorem isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') : IsMultiplicativeUltrametricSeminorm x :=
  ⟨apply_mul_of_mem_tensorSpectrum hx, apply_add_le_max_of_mem_tensorSpectrum hx, apply_one_of_mem_tensorSpectrum hx, apply_zero_of_mem_tensorSpectrum hx, apply_nonneg_of_mem_tensorSpectrum hx, apply_neg_of_mem_tensorSpectrum hx⟩

theorem mem_tensorSpectrum_of_ringHom {S : Type u} [NormedField S] [IsUltrametricDist S] (φ : N ⊗[C] N' →+* S)
    (h : ∀ a b, ‖φ (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖) : (fun t => ‖φ t‖) ∈ tensorSpectrum C N N' :=
  ⟨fun a b => by simp, fun a b => by
    show ‖φ (a + b)‖ ≤ max ‖φ a‖ ‖φ b‖
    rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _, h⟩

end

section
variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

noncomputable def tensorMapLeft (f : N →ₐ[C] N₂) : N ⊗[C] N' →ₐ[C] N₂ ⊗[C] N' :=
  Algebra.TensorProduct.map f (AlgHom.id C N')

theorem comp_tensorMapLeft_mem_tensorSpectrum (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖) {y : N₂ ⊗[C] N' → ℝ}
    (hy : y ∈ tensorSpectrum C N₂ N') : (fun t => y (tensorMapLeft f t)) ∈ tensorSpectrum C N N' :=
  ⟨fun a b => by simp [apply_mul_of_mem_tensorSpectrum hy], fun a b => by simp only [map_add]; exact apply_add_le_max_of_mem_tensorSpectrum hy _ _,
    fun a b => by simp [tensorMapLeft, apply_tmul_of_mem_tensorSpectrum hy, hf]⟩

theorem exists_comp_tensorMapLeft_eq_of_mem (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖) {x : N ⊗[C] N' → ℝ}
    (hx : x ∈ tensorSpectrum C N N') : ∃ y ∈ tensorSpectrum C N₂ N', (fun t => y (tensorMapLeft f t)) = x := by
  have hx' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx
  let g₂ : N →+* FractionRing ((N ⊗[C] N') ⧸ kerIdeal x hx') :=
    (toResidueField hx').comp Algebra.TensorProduct.includeLeftRingHom
  have hg₂ : ∀ a, ‖g₂ a‖ = ‖a‖ := by
    intro a
    simp only [g₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [norm_toResidueField, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one]
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ :=
    hAm N N₂ _ f.toRingHom g₂ (fun a => ⟨hf a, hg₂ a⟩)
  let β : N' →+* S := f₂.comp ((toResidueField hx').comp Algebra.TensorProduct.includeRight.toRingHom)
  have hcomp : f₁.comp (algebraMap C N₂) = β.comp (algebraMap C N') := by
    ext c
    have e1 := RingHom.congr_fun hc (algebraMap C N c)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e1
    simp only [β, g₂, RingHom.comp_apply, e1, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  let Φ := tensorProductLift f₁ β hcomp
  refine ⟨fun t => ‖Φ t‖, mem_tensorSpectrum_of_ringHom Φ fun a b => ?_, ?_⟩
  · rw [tensorProductLift_tmul, norm_mul, h₁]
    simp only [β, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, h₂, norm_toResidueField, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]
  · have e : Φ.comp (tensorMapLeft f).toRingHom = f₂.comp (toResidueField hx') := by
      refine tensorProduct_ringHom_ext fun a b => ?_
      have e1 := RingHom.congr_fun hc a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1
      simp only [Φ, tensorMapLeft, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, tensorProductLift_tmul, e1, β, g₂,
        Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    have := RingHom.congr_fun e t
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    simp only [this, h₂, norm_toResidueField]

theorem isConnected_tensorSpectrum_of_isometry (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (h : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C N₂ N')) :
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C N N') := by
  intro N' _ _ _
  have e : tensorSpectrum C N N' = (fun y : N₂ ⊗[C] N' → ℝ => fun t => y (tensorMapLeft f t)) '' tensorSpectrum C N₂ N' := by
    ext x
    constructor
    · intro hx; exact exists_comp_tensorMapLeft_eq_of_mem hAm f hf hx
    · rintro ⟨y, hy, rfl⟩; exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
  rw [e]
  exact (h N').image _ (continuous_pi fun t => continuous_apply _).continuousOn

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end TensorMapLeft

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

theorem isConnected_of_isPreconnected_fibers {f : α → β} (hf : Continuous f) {X : Set α} {Y : Set β}
    (hX : IsCompact X) (hXY : f '' X = Y) (hY : IsConnected Y)
    (hfib : ∀ y ∈ Y, IsPreconnected (X ∩ f ⁻¹' {y})) : IsConnected X := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := hY.nonempty
    rw [← hXY] at hy
    obtain ⟨x, hx, -⟩ := hy
    exact ⟨x, hx⟩
  intro u v hu hv hXuv ⟨a, haX, hau⟩ ⟨b, hbX, hbv⟩
  by_contra hne
  have hdis : ∀ x ∈ X, x ∈ u → x ∈ v → False := fun x hx h1 h2 => hne ⟨x, hx, h1, h2⟩
  set A := f '' (X ∩ vᶜ)
  set B := f '' (X ∩ uᶜ)
  have hA : IsClosed A := ((hX.inter_right hv.isClosed_compl).image hf).isClosed
  have hB : IsClosed B := ((hX.inter_right hu.isClosed_compl).image hf).isClosed
  have hcov : Y ⊆ A ∪ B := by
    rw [← hXY]
    rintro _ ⟨x, hx, rfl⟩
    rcases hXuv hx with h | h
    · exact Or.inl ⟨x, ⟨hx, fun h' => hdis x hx h h'⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, fun h' => hdis x hx h' h⟩, rfl⟩
  have hYA : (Y ∩ A).Nonempty :=
    ⟨f a, hXY ▸ ⟨a, haX, rfl⟩, a, ⟨haX, fun h => hdis a haX hau h⟩, rfl⟩
  have hYB : (Y ∩ B).Nonempty :=
    ⟨f b, hXY ▸ ⟨b, hbX, rfl⟩, b, ⟨hbX, fun h => hdis b hbX h hbv⟩, rfl⟩
  obtain ⟨y, hyY, ⟨a', ⟨ha'X, ha'v⟩, ha'y⟩, ⟨b', ⟨hb'X, hb'u⟩, hb'y⟩⟩ :=
    isPreconnected_closed_iff.1 hY.isPreconnected A B hA hB hcov hYA hYB
  have hF := hfib y hyY
  have hsub : X ∩ f ⁻¹' {y} ⊆ u ∪ v := fun x hx => hXuv hx.1
  have hdisj : X ∩ f ⁻¹' {y} ∩ (u ∩ v) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx h1 h2
    exact hdis x hx.1 h1 h2
  have ha'u : a' ∈ u := (hXuv ha'X).resolve_right ha'v
  have hb'v : b' ∈ v := (hXuv hb'X).resolve_left hb'u
  have := hF u v hu hv hsub ⟨a', ⟨ha'X, ha'y⟩, ha'u⟩ ⟨b', ⟨hb'X, hb'y⟩, hb'v⟩
  rw [hdisj] at this
  exact Set.not_nonempty_empty this

end

section
variable {𝕜 R : Type u} [NormedField 𝕜] [CommRing R] [Algebra 𝕜 R] {x : R → ℝ} (hx : IsMultiplicativeUltrametricSeminorm x)

theorem algebraMap_fractionRing_quotient_kerIdeal (c : 𝕜) :
    algebraMap 𝕜 (FractionRing (R ⧸ kerIdeal x hx)) c = toResidueField hx (algebraMap 𝕜 R c) := by
  rw [IsScalarTower.algebraMap_apply 𝕜 (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))]
  rfl

@[instance_reducible] noncomputable def normedAlgebraResidueField (h𝕜 : ∀ c, x (algebraMap 𝕜 R c) = ‖c‖) :
    NormedAlgebra 𝕜 (FractionRing (R ⧸ kerIdeal x hx)) where
  norm_smul_le c q := by
    rw [Algebra.smul_def, norm_mul, algebraMap_fractionRing_quotient_kerIdeal, norm_toResidueField, h𝕜]

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
