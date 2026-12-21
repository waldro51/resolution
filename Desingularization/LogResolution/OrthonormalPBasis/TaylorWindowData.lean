module

public import Desingularization.LogResolution.OrthonormalPBasis.WeightedCoeffBound
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrum
public import Desingularization.CompleteValuedFields.NormedFieldRingHomNorm

@[expose] public section

section TensorSpectrum

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

section
variable {Kb : Type u} [Field Kb] (Kc : Subfield Kb)

noncomputable def tensorProductMap {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) :
    Kb ⊗[Kc] Kb →+* Ω :=
  letI : Algebra Kc Ω := (ι₁.comp Kc.subtype).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ ι₁ with commutes' := fun _ => rfl } : Kb →ₐ[Kc] Ω)
    ({ ι₂ with commutes' := fun c => (h c c.2).symm } : Kb →ₐ[Kc] Ω)).toRingHom

theorem tensorProductMap_tmul {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a b : Kb) :
    tensorProductMap Kc ι₁ ι₂ h (a ⊗ₜ b) = ι₁ a * ι₂ b := rfl

theorem ringHom_tensorProduct_ext {Ω : Type u} [Field Ω] (f g : Kb ⊗[Kc] Kb →+* Ω)
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) (t : Kb ⊗[Kc] Kb) : f t = g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add s t hs ht => rw [map_add, map_add, hs, ht]

end

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb)

theorem norm_tensorProductMap_mem_tensorSpectrum {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (ι₁ ι₂ : Kb →+* Ω)
    (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) :
    (fun t => ‖tensorProductMap Kc ι₁ ι₂ h t‖) ∈ tensorSpectrum Kc Kb Kb := by
  refine ⟨fun a b => by simp [map_mul], fun a b => by
      beta_reduce
      rw [map_add]
      exact IsUltrametricDist.norm_add_le_max _ _,
    fun a b => by
      beta_reduce
      rw [tensorProductMap_tmul, norm_mul, h₁, h₂]⟩

theorem exists_isometric_embeddings_of_mem_tensorSpectrum (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (x : Kb ⊗[Kc] Kb → ℝ) (hx : x ∈ tensorSpectrum Kc Kb Kb) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω)
      (_ : IsAlgClosed Ω) (ι₁ ι₂ : Kb →+* Ω) (_ : ∀ x, ‖ι₁ x‖ = ‖x‖) (_ : ∀ x, ‖ι₂ x‖ = ‖x‖)
      (h : ∀ y ∈ Kc, ι₁ y = ι₂ y), ∀ t, x t = ‖tensorProductMap Kc ι₁ ι₂ h t‖ := by
  obtain ⟨K, iK, iKU, ψ, hψ⟩ := Desingularization.NonarchimedeanAnalysis.LinearDisjointness.exists_ringHom_normedField_norm_comp_eq x (TowerConnectedness.apply_mul_of_mem_tensorSpectrum hx) (TowerConnectedness.apply_add_le_max_of_mem_tensorSpectrum hx)
    (TowerConnectedness.apply_one_of_mem_tensorSpectrum hx) (TowerConnectedness.apply_zero_of_mem_tensorSpectrum hx) (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx)
  obtain ⟨S, iS, iSU, iSC, iSA, f, hf⟩ := hAmb K
  let g : Kb ⊗[Kc] Kb →+* S := f.comp ψ
  have hg : ∀ t, ‖g t‖ = x t := fun t => by simp [g, hf, hψ]
  let ι₁ : Kb →+* S := g.comp Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : Kb →+* S := g.comp (Algebra.TensorProduct.includeRight : Kb →ₐ[Kc] Kb ⊗[Kc] Kb).toRingHom
  have h₁ : ∀ y, ‖ι₁ y‖ = ‖y‖ := fun y => by
    simp only [ι₁, RingHom.comp_apply, hg, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    simp
  have h₂ : ∀ y, ‖ι₂ y‖ = ‖y‖ := fun y => by
    simp only [ι₂, RingHom.comp_apply, hg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    simp
  have h : ∀ y ∈ Kc, ι₁ y = ι₂ y := fun y hy => by
    simp only [ι₁, ι₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    congr 1
    have e1 := Algebra.TensorProduct.algebraMap_apply (R := Kc) (A := Kb) (B := Kb) (⟨y, hy⟩ : Kc)
    have e2 := Algebra.TensorProduct.algebraMap_apply' (R := Kc) (A := Kb) (B := Kb) (⟨y, hy⟩ : Kc)
    exact e1.symm.trans e2
  refine ⟨S, iS, iSU, iSC, iSA, ι₁, ι₂, h₁, h₂, h, fun t => ?_⟩
  rw [← hg t]
  congr 1
  refine ringHom_tensorProduct_ext Kc g (tensorProductMap Kc ι₁ ι₂ h) (fun a b => ?_) t
  rw [tensorProductMap_tmul]
  simp only [ι₁, ι₂, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end TensorSpectrum

section WeightedTensorCoeffBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb) {n m : ℕ}
  (tay : Kb →+* MvPowerSeries (Fin n) Kb) (M : Matrix (Fin m) (Fin m) Kb)

noncomputable def tensorEntryCoeff (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.1 (tay (M a c)) ⊗ₜ[Kc] coeff q.2 (tay (M⁻¹ c l))

noncomputable def tensorEntryCoeffSwap (a l : Fin m) (I : Fin n →₀ ℕ) : Kb ⊗[Kc] Kb :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, coeff q.2 (tay (M⁻¹ c l)) ⊗ₜ[Kc] coeff q.1 (tay (M a c))

theorem tensorProductMap_tensorEntryCoeff {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    tensorProductMap Kc ι₁ ι₂ h (tensorEntryCoeff Kc tay M a l I) = coeff I (taylorMatrixQuotientEntry tay ι₁ ι₂ M a l) := by
  simp only [tensorEntryCoeff, taylorMatrixQuotientEntry, map_sum, tensorProductMap_tmul, coeff_mul, coeff_map]

theorem tensorProductMap_tensorEntryCoeffSwap {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l I) :
    tensorProductMap Kc ι₁ ι₂ h (tensorEntryCoeffSwap Kc tay M a l I) = coeff I (taylorMatrixQuotientEntry tay ι₂ ι₁ M a l) := by
  simp only [tensorEntryCoeffSwap, taylorMatrixQuotientEntry, map_sum, tensorProductMap_tmul, coeff_mul, coeff_map]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => mul_comm _ _

theorem sum_le_of_mem_tensorSpectrum {x : Kb ⊗[Kc] Kb → ℝ} (hx : x ∈ tensorSpectrum Kc Kb Kb) {ι : Type*} (s : Finset ι)
    (f : ι → Kb ⊗[Kc] Kb) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, x (f i) ≤ C) : x (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, TowerConnectedness.apply_zero_of_mem_tensorSpectrum hx]; exact hC
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (TowerConnectedness.apply_add_le_max_of_mem_tensorSpectrum hx _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

noncomputable def entryNormBound (M : Matrix (Fin m) (Fin m) Kb) : ℝ := 1 + ∑ a, ∑ c, ‖M a c‖

theorem norm_apply_le_entryNormBound (M : Matrix (Fin m) (Fin m) Kb) (a c) : ‖M a c‖ ≤ entryNormBound M := by
  have h1 : ‖M a c‖ ≤ ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun c => ‖M a c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
  have h2 : ∑ c, ‖M a c‖ ≤ ∑ a, ∑ c, ‖M a c‖ :=
    Finset.single_le_sum (f := fun a => ∑ c, ‖M a c‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  unfold entryNormBound; linarith

theorem one_le_entryNormBound (M : Matrix (Fin m) (Fin m) Kb) : 1 ≤ entryNormBound M := by
  unfold entryNormBound
  have : 0 ≤ ∑ a, ∑ c, ‖M a c‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem tensorEntryCoeff_le_entryNormBound_mul (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖) {x : Kb ⊗[Kc] Kb → ℝ}
    (hx : x ∈ tensorSpectrum Kc Kb Kb) (a l I) :
    x (tensorEntryCoeff Kc tay M a l I) ≤ entryNormBound M * entryNormBound M⁻¹ ∧ x (tensorEntryCoeffSwap Kc tay M a l I) ≤ entryNormBound M * entryNormBound M⁻¹ := by
  have h0 : 0 ≤ entryNormBound M * entryNormBound M⁻¹ := mul_nonneg (by linarith [one_le_entryNormBound M]) (by linarith [one_le_entryNormBound M⁻¹])
  unfold tensorEntryCoeff tensorEntryCoeffSwap
  constructor
  · refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx]
    exact mul_le_mul ((htay _ _).trans (norm_apply_le_entryNormBound M a c)) ((htay _ _).trans (norm_apply_le_entryNormBound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_entryNormBound M])
  · refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, mul_comm]
    exact mul_le_mul ((htay _ _).trans (norm_apply_le_entryNormBound M a c)) ((htay _ _).trans (norm_apply_le_entryNormBound M⁻¹ c l))
      (norm_nonneg _) (by linarith [one_le_entryNormBound M])

def WeightedTensorCoeffBounded (x : Kb ⊗[Kc] Kb → ℝ) (μ β : ℝ) : Prop :=
  ∀ a l (I : Fin n →₀ ℕ), x (tensorEntryCoeff Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β ∧
    x (tensorEntryCoeffSwap Kc tay M a l I) * Real.exp (-μ) ^ I.degree ≤ β

theorem weightedTensorCoeffBounded_iff {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (x : Kb ⊗[Kc] Kb → ℝ) (hx : ∀ t, x t = ‖tensorProductMap Kc ι₁ ι₂ h t‖) (μ β : ℝ) :
    WeightedTensorCoeffBounded Kc tay M x μ β ↔ WeightedCoeffBounded tay ι₁ ι₂ M μ β := by
  unfold WeightedTensorCoeffBounded WeightedCoeffBounded
  simp only [hx, tensorProductMap_tensorEntryCoeff, tensorProductMap_tensorEntryCoeffSwap]

end

theorem mul_exp_pow_le_interpolate {y B μ q K : ℝ} (hy0 : 0 ≤ y) (hyB : y ≤ B) (hB : 1 ≤ B) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (d : ℕ) (h : y * Real.exp (-μ) ^ d ≤ Real.exp K) :
    y * Real.exp (-(q * μ)) ^ d ≤ Real.exp (q * K + (1 - q) * Real.log B) := by
  set E := Real.exp (-μ) ^ d with hE
  have hE0 : 0 ≤ E := by positivity
  have e1 : Real.exp (-(q * μ)) ^ d = E ^ q := by
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_mul]; ring_nf
  have e2 : y = y ^ q * y ^ (1 - q) := by
    rw [← Real.rpow_add' hy0 (by norm_num : q + (1 - q) ≠ 0)]; simp
  have hB0 : 0 < B := by linarith
  calc y * Real.exp (-(q * μ)) ^ d = (y * E) ^ q * y ^ (1 - q) := by
        rw [e1, Real.mul_rpow hy0 hE0]; nth_rewrite 1 [e2]; ring
    _ ≤ Real.exp K ^ q * B ^ (1 - q) := by
        apply mul_le_mul (Real.rpow_le_rpow (by positivity) h hq0)
          (Real.rpow_le_rpow hy0 hyB (by linarith)) (by positivity) (by positivity)
    _ = Real.exp (q * K + (1 - q) * Real.log B) := by
        rw [← Real.exp_mul, Real.rpow_def_of_pos hB0, ← Real.exp_add]; ring_nf

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

end WeightedTensorCoeffBound

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPowerSeries Filter Topology
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor

variable {p : ℕ} [hp : Fact p.Prime]

theorem le_one_of_forall_mul_exp_pow_le_exp {y q μ₁ Cc : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ)
    (h : ∀ k : ℕ, y * Real.exp (-(q ^ k * μ₁)) ^ d ≤ Real.exp (Cc * (q ^ k * μ₁))) : y ≤ 1 := by
  have ht : Tendsto (fun k : ℕ => q ^ k * μ₁) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const μ₁
  have h1 : Tendsto (fun k : ℕ => y * Real.exp (-(q ^ k * μ₁)) ^ d) atTop
      (𝓝 (y * Real.exp (-0) ^ d)) :=
    ((continuous_const.mul ((Real.continuous_exp.comp continuous_neg).pow d)).tendsto 0).comp ht
  have h2 : Tendsto (fun k : ℕ => Real.exp (Cc * (q ^ k * μ₁))) atTop (𝓝 (Real.exp (Cc * 0))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0).comp ht
  have := le_of_tendsto_of_tendsto' h1 h2 h
  simpa using this

structure TaylorWindowData (p : ℕ) (E Kb : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p]
    [NormedField Kb] [IsUltrametricDist Kb] (Kc : Subfield Kb) (n : ℕ) where
  F : PerfectPBasisTriangularFrame p E
  e : ℕ
  C₀ : ℝ
  t₀ : ℝ
  hC₀ : 0 < C₀
  ht₀ : 0 < t₀
  hW : WindowEstimate F e C₀ t₀
  T : E →+* Kb
  hT : ∀ x, ‖T x‖ = ‖x‖
  embedding_mem_of_mem : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc
  z : Fin n → Kb
  hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z
  b : Fin e → Kb
  hf : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => T (F.u s)) b)
  taylor : Kb →+* MvPowerSeries (Fin n) Kb
  htay : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  htay0 : ∀ x, constantCoeff (taylor x) = x
  htayz : ∀ s, taylor (z s) = C (z s) + X s
  hK : ∀ x ∈ Kc, ∀ I (Ω : Type u) [Field Ω] (ι₁ ι₂ : Kb →+* Ω), (∀ y ∈ Kc, ι₁ y = ι₂ y) →
      ι₁ (coeff I (taylor x)) = ι₂ (coeff I (taylor x))

namespace TaylorWindowData
variable {E Kb : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
  [IsUltrametricDist Kb] {Kc : Subfield Kb} {n : ℕ} (S : TaylorWindowData p E Kb Kc n)

noncomputable def frameMatrix : Matrix (Fin S.F.m) (Fin S.F.m) Kb := S.F.M.map S.T

end TaylorWindowData

end Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor
