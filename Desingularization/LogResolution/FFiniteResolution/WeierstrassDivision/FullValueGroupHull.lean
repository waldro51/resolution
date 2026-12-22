module

public import Desingularization.LogResolution.UniformizationStates.DiagonalClopenNeighborhood
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
public import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.RestrictedSystems
public import Desingularization.LogResolution.UniformizationStates.ClopenDiagonalNeighborhood
public import Desingularization.LogResolution.UniformizationStates.SeparableDiagonalLocus
public import Desingularization.CompleteValuedFields.NormedFieldRingHomNorm
public import Desingularization.LogResolution.UniformizationStates.ClosureAlgebraicClosure
public import Desingularization.CompleteValuedFields.PurelyInseparablePowers
public import Desingularization.CompleteValuedFields.AmalgamationDefs
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

@[expose] public section

section TensorSpectrumConnected

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.TensorSpectrumConnected
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem norm_lmul_mem_tensorSpectrum {C N : Type u} [NormedField C] [NormedField N] [IsUltrametricDist N] [NormedAlgebra C N] :
    (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ tensorSpectrum C N N := by
  refine ⟨fun a b => by simp, fun a b => ?_, fun a b => by simp⟩
  simp only [map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem mem_range_algebraMap_of_isSeparable {C N : Type u} [Field C] [Field N] [Algebra C N] [IsAlgClosed C] {a : N}
    (ha : IsSeparable C a) : a ∈ Set.range (algebraMap C N) :=
  minpoly.mem_range_of_degree_eq_one C a
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible ha.isIntegral))

theorem isConnected_tensorSpectrum_of_clopenNbhdDiagonalFinite {p : ℕ} (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (C N : Type u) [NormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [NormedField N] [IsUltrametricDist N] [CompleteSpace N]
    [NormedAlgebra C N] [CharP C p] [IsAlgClosed C] (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : C, ‖c‖ = r) :
    IsConnected (tensorSpectrum C N N) := by
  set x0 : N ⊗[C] N → ℝ := fun z => ‖Algebra.TensorProduct.lmul' C z‖ with hx0def
  have hx0 : x0 ∈ tensorSpectrum C N N := norm_lmul_mem_tensorSpectrum
  have key : ∀ s : Set (tensorSpectrum C N N), IsClopen s → (⟨x0, hx0⟩ : tensorSpectrum C N N) ∈ s → s = Set.univ := by
    intro s hs hmem
    have hpre : ((↑) ⁻¹' (Subtype.val '' s) : Set (tensorSpectrum C N N)) = s :=
      Subtype.val_injective.preimage_image s
    obtain ⟨t, ht, hall⟩ := hCF C N (Subtype.val '' s) honto (by rw [hpre]; exact hs) ⟨_, hmem, rfl⟩
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y.1 ∈ Subtype.val '' s := hall y.1 y.2 fun a ha => by
      obtain ⟨c, rfl⟩ := mem_range_algebraMap_of_isSeparable (ht a ha)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
      exact TensorSpectrumClopen.apply_zero_of_mem_tensorSpectrum y.2
    obtain ⟨y', hy', hyy⟩ := hy
    rwa [← Subtype.ext hyy]
  rw [isConnected_iff_connectedSpace, connectedSpace_iff_clopen]
  refine ⟨⟨⟨x0, hx0⟩⟩, fun s hs => ?_⟩
  by_cases h : (⟨x0, hx0⟩ : tensorSpectrum C N N) ∈ s
  · exact Or.inr (key s hs h)
  · left
    have := key sᶜ hs.compl h
    simpa using this

end Desingularization.LogResolution.PBasisDegree.TensorSpectrumConnected

end TensorSpectrumConnected

section SeparableDiagonalLift

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.SeparableDiagonalLift
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness

variable {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
  [IsUltrametricDist N] [CompleteSpace N]
  [NormedField Nh] [IsUltrametricDist Nh] [CompleteSpace Nh] [IsAlgClosed Nh]

theorem exists_tensorSpectrum_lift_of_mem_separableDiagonalLocus (p : ℕ) [Fact p.Prime] [CharP C p] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hnt : ∃ c : C, 1 < ‖c‖)
    (j : N →+* Nh) (hj : ∀ x, ‖j x‖ = ‖x‖) (x : N ⊗[C] N → ℝ) (hx : x ∈ separableDiagonalLocus C N) :
    ∃ y ∈ tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh, (fun z => y (tensorProductMap j z)) = x := by
  have hx1 : x 1 = 1 := by
    have := hx.1.2.2 1 1
    rw [← Algebra.TensorProduct.one_def] at this
    simpa using this
  obtain ⟨K, _, _, ψ, hψ⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_normedField_norm_comp_eq x hx.1.1 hx.1.2.1 hx1 (apply_zero_of_mem_tensorSpectrum hx.1) (apply_nonneg_of_mem_tensorSpectrum hx.1)
  obtain ⟨Ω, _, _, _, _, e₀, he₀⟩ := hAmb K
  let ι₁ : N →+* Ω := e₀.comp (ψ.comp Algebra.TensorProduct.includeLeftRingHom)
  let ι₂ : N →+* Ω :=
    e₀.comp (ψ.comp (Algebra.TensorProduct.includeRight (R := C) (A := N) (B := N)).toRingHom)
  have hι₁ : ∀ a, ‖ι₁ a‖ = ‖a‖ := fun a => by
    simp only [ι₁, RingHom.comp_apply, he₀, hψ, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [hx.1.2.2]; simp
  have hι₂ : ∀ a, ‖ι₂ a‖ = ‖a‖ := fun a => by
    simp only [ι₂, RingHom.comp_apply, he₀, hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [hx.1.2.2]; simp
  have hι : ∀ a : N, IsSeparable C a → ι₁ a = ι₂ a := fun a ha => by
    have h0 := hx.2 a ha
    rw [← hψ, norm_eq_zero, map_sub, sub_eq_zero] at h0
    simp only [ι₁, ι₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, h0]
  obtain ⟨S₁, _, _, _, _, f₁, f₂, hf₁, hf₂, hf⟩ := hAm N Nh Ω j ι₁ (fun a => ⟨hj a, hι₁ a⟩)
  letI : Algebra N Nh := j.toAlgebra
  let D0 := algebraicClosure N Nh
  have : IsAlgClosed D0 := IsAlgClosure.isAlgClosed N
  obtain ⟨ρ, hρN, hρC⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_extend_eq_on_isAlgebraic (C := C) (N := N) (E := D0) (S := S₁) p
    (f₁.comp (algebraMap D0 Nh)) (f₂.comp ι₂) (fun a ha => by
      show f₁ (j a) = f₂ (ι₂ a)
      rw [← hι a ha]
      exact RingHom.congr_fun hf a)
  obtain ⟨c2, hc2⟩ := hnt
  letI : NontriviallyNormedField N := NontriviallyNormedField.ofNormNeOne
    ⟨algebraMap C N c2, by rw [ne_eq, ← norm_eq_zero, norm_algebraMap']; linarith,
      by rw [norm_algebraMap']; exact hc2.ne'⟩
  have hρiso : ∀ e : D0, ‖ρ e‖ = ‖(e : Nh)‖ := by
    intro e
    let v₁ : AbsoluteValue D0 ℝ :=
      { toFun := fun e => ‖ρ e‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (ρ a) (ρ b) }
    let v₂ : AbsoluteValue D0 ℝ :=
      { toFun := fun e => ‖(e : Nh)‖
        map_mul' := fun a b => by simp
        nonneg' := fun a => norm_nonneg _
        eq_zero' := fun a => by simp
        add_le' := fun a b => by simpa using norm_add_le (a : Nh) (b : Nh) }
    have h1 := spectralNorm_unique_field_norm_ext (K := N) (L := D0) (f := v₁) (fun a => by
      show ‖ρ (algebraMap N D0 a)‖ = ‖a‖
      rw [hρN]; exact (hf₂ _).trans (hι₂ a)) e
    have h2 := spectralNorm_unique_field_norm_ext (K := N) (L := D0) (f := v₂) (fun a => by
      show ‖j a‖ = ‖a‖
      exact hj a) e
    exact h1.trans h2.symm
  obtain ⟨S₂, _, _, _, _, h₁, h₂, hh₁, hh₂, hh⟩ :=
    hAm D0 Nh S₁ (algebraMap D0 Nh) ρ (fun e => ⟨rfl, hρiso e⟩)
  let σ₁ : Nh →+* S₂ := h₂.comp f₁
  have hσ₁ : ∀ a, ‖σ₁ a‖ = ‖a‖ := fun a => (hh₂ _).trans (hf₁ a)
  have hagree0 : Set.EqOn σ₁ h₁ (relativeAlgebraicClosure (C := C) j : Set Nh) := by
    intro e he
    rw [SetLike.mem_coe, mem_relativeAlgebraicClosure_iff] at he
    letI : Algebra C Nh := algebraOfEmbedding (C := C) j
    have : IsScalarTower C N Nh := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have heN : IsAlgebraic N e := he.tower_top N
    let e' : D0 := ⟨e, mem_algebraicClosure_iff.mpr heN⟩
    letI : Algebra C D0 := ((algebraMap N D0).comp (algebraMap C N)).toAlgebra
    let ι : D0 →ₐ[C] Nh := { algebraMap D0 Nh with commutes' := fun _ => rfl }
    have he' : IsAlgebraic C e' := (isAlgebraic_algHom_iff ι Subtype.val_injective).mp he
    have h1 := hρC e' he'
    have h2 := RingHom.congr_fun hh e'
    simp only [RingHom.comp_apply] at h1 h2
    show h₂ (f₁ e) = h₁ e
    rw [show h₁ e = h₂ (ρ e') from h2, show ρ e' = f₁ e from h1]
  have hagree : ∀ s ∈ topologicalClosureAlgebraicClosure (C := C) j, σ₁ s = h₁ s := by
    intro s hs
    have hc1 : Continuous σ₁ := (AddMonoidHomClass.isometry_of_norm σ₁ hσ₁).continuous
    have hc2 : Continuous h₁ := (AddMonoidHomClass.isometry_of_norm h₁ hh₁).continuous
    exact hagree0.closure hc1 hc2 hs
  letI : Algebra (topologicalClosureAlgebraicClosure (C := C) j) S₂ := (σ₁.comp (topologicalClosureAlgebraicClosure (C := C) j).subtype).toAlgebra
  let A₁ : Nh →ₐ[topologicalClosureAlgebraicClosure (C := C) j] S₂ := { σ₁ with commutes' := fun _ => rfl }
  let A₂ : Nh →ₐ[topologicalClosureAlgebraicClosure (C := C) j] S₂ := { h₁ with commutes' := fun s => (hagree s s.2).symm }
  let Φ := Algebra.TensorProduct.productMap A₁ A₂
  refine ⟨fun w => ‖Φ w‖, ⟨fun a b => by simp, fun a b => ?_, fun a b => ?_⟩, ?_⟩
  · simp only [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  · simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul, norm_mul]
    exact congrArg₂ _ (hσ₁ a) (hh₁ b)
  funext z
  show ‖Φ (tensorProductMap j z)‖ = x z
  rw [← hψ, ← he₀, ← hf₂, ← hh₂]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [tensorProductMap_tmul]
    simp only [Φ, Algebra.TensorProduct.productMap_apply_tmul]
    show h₂ (f₁ (j a)) * h₁ (j b) = _
    have e1 : f₁ (j a) = f₂ (ι₁ a) := RingHom.congr_fun hf a
    have e2 : h₁ (j b) = h₂ (f₂ (ι₂ b)) := by
      have := RingHom.congr_fun hh (algebraMap N D0 b)
      simp only [RingHom.comp_apply] at this
      rw [hρN] at this
      exact this
    rw [e1, e2, ← map_mul, ← map_mul]
    congr 2
    simp only [ι₁, ι₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end Desingularization.LogResolution.PBasisDegree.SeparableDiagonalLift

end SeparableDiagonalLift

section AlgClosedTensorSpectrum

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.ClopenDiagonalNeighborhood
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen Desingularization.NonarchimedeanAnalysis.LinearDisjointness

def IsConnectedTensorSpectrumAlgClosedNontrivial (p : ℕ) : Prop :=
  ∀ (K M : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K p]
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [NormedAlgebra K M],
    (∃ c : K, 1 < ‖c‖) → IsConnected (tensorSpectrum K M M)

def ClopenNbhdDiagonalFiniteNontrivialBase (p : ℕ) : Prop :=
  ∀ (C N : Type u) [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [NormedField N] [IsUltrametricDist N] [CompleteSpace N] [NormedAlgebra C N] [CharP C p]
    (U : Set (N ⊗[C] N → ℝ)), (∃ c : C, 1 < ‖c‖) →
    IsClopen ((↑) ⁻¹' U : Set (tensorSpectrum C N N)) →
    (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ U →
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ tensorSpectrum C N N, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U

theorem completeSpace_isAlgClosed_charP_topologicalClosure {C N Nh : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]
    [NormedField Nh] [IsUltrametricDist Nh] [CompleteSpace Nh] [IsAlgClosed Nh]
    (p : ℕ) [Fact p.Prime] [CharP C p] (j : N →+* Nh) (hj : ∀ x, ‖j x‖ = ‖x‖) (hnt : ∃ c : C, 1 < ‖c‖) :
    CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) ∧ IsAlgClosed (topologicalClosureAlgebraicClosure (C := C) j) ∧ CharP (topologicalClosureAlgebraicClosure (C := C) j) p ∧
      ∃ c : topologicalClosureAlgebraicClosure (C := C) j, 1 < ‖c‖ := by
  let _ := algebraOfEmbedding (C := C) j
  have hCN : CharP Nh p := charP_of_injective_algebraMap (algebraMap C Nh).injective p
  have hnorm : ∀ c : C, ‖j (algebraMap C N c)‖ = ‖c‖ := fun c => by rw [hj, norm_algebraMap']
  have hcl : IsClosed ((topologicalClosureAlgebraicClosure (C := C) j : Subfield Nh) : Set Nh) :=
    Subfield.isClosed_topologicalClosure _
  have hcpl : CompleteSpace (topologicalClosureAlgebraicClosure (C := C) j) := hcl.completeSpace_coe
  obtain ⟨c, hc⟩ := hnt
  let t : topologicalClosureAlgebraicClosure (C := C) j := ⟨_, algebraMap_mem_topologicalClosureAlgebraicClosure j c⟩
  have ht : 1 < ‖t‖ := by
    show 1 < ‖j (algebraMap C N c)‖
    rw [hnorm]; exact hc
  refine ⟨hcpl, ?_, inferInstance, t, ht⟩
  letI : NontriviallyNormedField (topologicalClosureAlgebraicClosure (C := C) j) :=
    NontriviallyNormedField.ofNormNeOne ⟨t, by rintro h; rw [h, norm_zero] at ht; linarith, ht.ne'⟩
  letI : Algebra (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j) :=
    (Subfield.inclusion (relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure (C := C) j)).toAlgebra
  have hL0 : IsAlgClosed (relativeAlgebraicClosure (C := C) j) :=
    (inferInstance : IsAlgClosure C (algebraicClosure C Nh)).isAlgClosed
  have hdense : DenseRange (algebraMap (relativeAlgebraicClosure (C := C) j) (topologicalClosureAlgebraicClosure (C := C) j)) := by
    intro y
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    rw [Set.mem_preimage]
    have hy : (y : Nh) ∈ closure (relativeAlgebraicClosure (C := C) j : Set Nh) := y.2
    convert hy using 2
    · ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      · intro hz
        exact ⟨⟨z, relativeAlgebraicClosure_le_topologicalClosureAlgebraicClosure j hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
  exact Desingularization.NonarchimedeanAnalysis.LinearDisjointness.isAlgClosed_of_denseRange p hdense

theorem clopenNbhdDiagonalFiniteNontrivialBase_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hCA : IsConnectedTensorSpectrumAlgClosedNontrivial.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u})
    (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) : ClopenNbhdDiagonalFiniteNontrivialBase.{u} p := by
  intro C N _ _ _ _ _ _ _ _ U hnt hU hx0
  obtain ⟨Nh, _, _, _, _, j, hj⟩ := hAmb N
  obtain ⟨hcpl, hac, hchr, hntC⟩ := completeSpace_isAlgClosed_charP_topologicalClosure (C := C) p j hj hnt
  have hconn : IsConnected (tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh) := hCA (topologicalClosureAlgebraicClosure (C := C) j) Nh hntC
  have himg : separableDiagonalLocus C N = (fun y z => y (tensorProductMap j z)) '' tensorSpectrum (topologicalClosureAlgebraicClosure (C := C) j) Nh Nh := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := SeparableDiagonalLift.exists_tensorSpectrum_lift_of_mem_separableDiagonalLocus p hAmb hAm hnt j hj x hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact comp_tensorProductMap_mem_separableDiagonalLocus j hj y hy
  have hpc : IsPreconnected (separableDiagonalLocus C N) := by
    rw [himg]
    exact (hconn.image _ (continuous_comp_tensorProductMap j).continuousOn).isPreconnected
  have hx0M : (fun z => ‖Algebra.TensorProduct.lmul' C z‖) ∈ separableDiagonalLocus C N :=
    ⟨TensorSpectrumConnected.norm_lmul_mem_tensorSpectrum, fun a _ => by simp⟩
  exact exists_finset_isSeparable_of_isClopen U hU _ hx0M hx0 hpc

theorem clopenNbhdDiagonalFiniteNontrivialBase_of_isConnected {p : ℕ} [Fact p.Prime] (hCA : IsConnectedTensorSpectrumAlgClosedNontrivial.{u} p) : ClopenNbhdDiagonalFiniteNontrivialBase.{u} p :=
  clopenNbhdDiagonalFiniteNontrivialBase_of_amalgamationProperty hCA existsIsometricCompleteAlgClosed amalgamationProperty

end Desingularization.LogResolution.PBasisDegree.ClopenDiagonalNeighborhood

end AlgClosedTensorSpectrum

section FullValueGroupHull

open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.PBasisDegree.FullValueGroupHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

def ExistsFullValueGroupHull (p : ℕ) : Prop :=
  ∀ (K M : Type u) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K p]
    [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [NormedAlgebra K M],
    (∃ c : K, 1 < ‖c‖) →
    ∃ (K' M' : Type u) (_ : NormedField K') (_ : IsUltrametricDist K') (_ : CompleteSpace K')
      (_ : IsAlgClosed K') (_ : CharP K' p) (_ : NormedField M') (_ : IsUltrametricDist M')
      (_ : CompleteSpace M') (_ : NormedAlgebra K' M') (e : M →+* M') (φ : M ⊗[K] M →+* M' ⊗[K'] M'),
      (∀ r : ℝ, 0 ≤ r → ∃ c : K', ‖c‖ = r) ∧ (∀ a, ‖e a‖ = ‖a‖) ∧ (∀ a b, φ (a ⊗ₜ b) = e a ⊗ₜ e b) ∧
      ∀ y ∈ tensorSpectrum K M M, ∃ y' ∈ tensorSpectrum K' M' M', (fun z => y' (φ z)) = y

theorem isConnectedTensorSpectrumAlgClosedNontrivial_of_existsFullValueGroupHull {p : ℕ} (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (hH : ExistsFullValueGroupHull.{u} p) : ClopenDiagonalNeighborhood.IsConnectedTensorSpectrumAlgClosedNontrivial.{u} p := by
  intro K M _ _ _ _ _ _ _ _ _ hnt
  obtain ⟨K', M', _, _, _, _, _, _, _, _, _, e, φ, honto, he, hφ, hlift⟩ := hH K M hnt
  have hc : IsConnected (tensorSpectrum K' M' M') := TensorSpectrumConnected.isConnected_tensorSpectrum_of_clopenNbhdDiagonalFinite hCF K' M' honto
  have himg : tensorSpectrum K M M = (fun (y' : M' ⊗[K'] M' → ℝ) z => y' (φ z)) '' tensorSpectrum K' M' M' := by
    ext y
    constructor
    · intro hy
      obtain ⟨y', hy', h⟩ := hlift y hy
      exact ⟨y', hy', h⟩
    · rintro ⟨y', hy', rfl⟩
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · simp only [map_mul]; exact hy'.1 _ _
      · simp only [map_add]; exact hy'.2.1 _ _
      · simp only [hφ]; rw [hy'.2.2, he, he]
  rw [himg]
  exact hc.image _ (continuous_pi fun z => continuous_apply _).continuousOn

theorem clopenNbhdDiagonalFiniteNontrivialBase_of_existsFullValueGroupHull {p : ℕ} [Fact p.Prime] (hCF : LinearCompactness.ClopenNbhdDiagonalFinite.{u} p) (hH : ExistsFullValueGroupHull.{u} p) :
    ClopenDiagonalNeighborhood.ClopenNbhdDiagonalFiniteNontrivialBase.{u} p :=
  ClopenDiagonalNeighborhood.clopenNbhdDiagonalFiniteNontrivialBase_of_isConnected (isConnectedTensorSpectrumAlgClosedNontrivial_of_existsFullValueGroupHull hCF hH)

end Desingularization.LogResolution.PBasisDegree.FullValueGroupHull

end FullValueGroupHull
