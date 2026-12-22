module

public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Desingularization.LogResolution.IsometricExtensions.ProjectiveTensorNorm
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField

@[expose] public section

section ProjectiveTensorNormMultiplicative

section ProjectiveTensorNormUltrametric

open scoped NNReal TensorProduct
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]

theorem projectiveTensorNorm_le_of_eq_sum_tmul_fintype {z : E ⊗[P] N} {ι : Type*} [Fintype ι] {y : ι → E} {n : ι → N}
    (h : z = ∑ i, y i ⊗ₜ[P] n i) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖y i‖ * ‖n i‖ ≤ C) :
    projectiveTensorNorm P z ≤ C := by
  let e := Fintype.equivFin ι
  refine projectiveTensorNorm_le_of_eq_sum_tmul (y := y ∘ e.symm) (n := n ∘ e.symm) ?_ hC fun t => hb _
  rw [h]
  exact (Fintype.sum_equiv e.symm (fun t => y (e.symm t) ⊗ₜ[P] n (e.symm t))
    (fun i => y i ⊗ₜ[P] n i) (fun t => rfl)).symm

theorem projectiveTensorNorm_le_of_isOrthonormal {a : ℕ} {v : Fin a → E} (hv : IsOrthonormal (P := P) v) {mm : Fin a → N}
    {z : E ⊗[P] N} (h : z = ∑ r, v r ⊗ₜ[P] mm r) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, ‖mm r‖ ≤ C) :
    projectiveTensorNorm P z ≤ C :=
  projectiveTensorNorm_le_of_eq_sum_tmul h hC fun r => (mul_le_of_le_one_left (norm_nonneg _) (hv.1 r)).trans (hb r)

theorem projectiveTensorNorm_zero : projectiveTensorNorm P (0 : E ⊗[P] N) = 0 :=
  le_antisymm (projectiveTensorNorm_le_of_eq_sum_tmul (m := 0) (y := Fin.elim0) (n := Fin.elim0) (by simp) le_rfl
    (fun t => t.elim0)) (projectiveTensorNorm_nonneg _)

variable (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)

include hE in
theorem isOrthonormal_single {u : E} (hu : ‖u‖ = 1) : IsOrthonormal (P := P) (fun _ : Fin 1 => u) := by
  refine ⟨fun _ => hu.le, fun c i => ?_⟩
  rw [Fin.sum_univ_one, norm_smul_eq_mul_norm hE, hu, mul_one, Subsingleton.elim i 0]

include hE hN hsph hon

theorem projectiveTensorNorm_tmul (x : E) (n : N) : projectiveTensorNorm P (x ⊗ₜ[P] n) = ‖x‖ * ‖n‖ := by
  by_cases hx : x = 0
  · subst hx; rw [TensorProduct.zero_tmul, norm_zero, zero_mul]; exact projectiveTensorNorm_zero
  obtain ⟨l, hl⟩ := hon ‖x‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by
    rintro rfl; rw [norm_zero] at hl; exact hx (norm_eq_zero.1 hl.symm)
  set u := l⁻¹ • x with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul_eq_mul_norm hE, norm_inv, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hor : IsOrthonormal (P := P) (fun _ : Fin 1 => u) := isOrthonormal_single hE hu
  have heq : x ⊗ₜ[P] n = ∑ r : Fin 1, (fun _ => u) r ⊗ₜ[P] (fun _ => l • n) r := by
    simp only [Fin.sum_univ_one]
    rw [← TensorProduct.smul_tmul, hu_def, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  refine le_antisymm (projectiveTensorNorm_le_of_isOrthonormal hor heq (by positivity) fun _ => ?_) ?_
  · rw [norm_smul_eq_mul_norm hN, hl]
  · have := norm_coeff_le_projectiveTensorNorm hE hN hsph hon _ hor _ heq 0
    rwa [norm_smul_eq_mul_norm hN, hl] at this

theorem projectiveTensorNorm_add_le_max (z z' : E ⊗[P] N) : projectiveTensorNorm P (z + z') ≤ max (projectiveTensorNorm P z) (projectiveTensorNorm P z') := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z'
  refine projectiveTensorNorm_le_of_eq_sum_tmul (y := Fin.append v v') (n := Fin.append mm mm') ?_
    (le_max_of_le_left (projectiveTensorNorm_nonneg _)) fun t => ?_
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  · induction t using Fin.addCases with
    | left r =>
      simp only [Fin.append_left]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv.1 r)).trans
        ((norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl r).trans (le_max_left _ _))
    | right r =>
      simp only [Fin.append_right]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv'.1 r)).trans
        ((norm_coeff_le_projectiveTensorNorm hE hN hsph hon v' hv' mm' rfl r).trans (le_max_right _ _))

theorem eq_zero_of_projectiveTensorNorm_eq_zero {z : E ⊗[P] N} (h : projectiveTensorNorm P z = 0) : z = 0 := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z
  have hm : ∀ r, mm r = 0 := fun r =>
    norm_le_zero_iff.1 ((norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl r).trans h.le)
  simp [hm]

theorem projectiveTensorNorm_mul_le (z z' : E ⊗[P] N) : projectiveTensorNorm P (z * z') ≤ projectiveTensorNorm P z * projectiveTensorNorm P z' := by
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z'
  refine projectiveTensorNorm_le_of_eq_sum_tmul_fintype (ι := Fin d × Fin d') (y := fun p => v p.1 * v' p.2)
    (n := fun p => mm p.1 * mm' p.2) ?_ (mul_nonneg (projectiveTensorNorm_nonneg _) (projectiveTensorNorm_nonneg _)) fun p => ?_
  · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  · rw [norm_mul, norm_mul]
    have h1 := norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl p.1
    have h2 := norm_coeff_le_projectiveTensorNorm hE hN hsph hon v' hv' mm' rfl p.2
    calc ‖v p.1‖ * ‖v' p.2‖ * (‖mm p.1‖ * ‖mm' p.2‖) ≤ 1 * 1 * (‖mm p.1‖ * ‖mm' p.2‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hv.1 _) (hv'.1 _) (norm_nonneg _) zero_le_one)
            (by positivity)
      _ ≤ _ := by
          rw [one_mul, one_mul]
          exact mul_le_mul h1 h2 (norm_nonneg _) (projectiveTensorNorm_nonneg _)

end
end Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

end ProjectiveTensorNormUltrametric

section ProjectiveTensorNormResidue

open scoped NNReal TensorProduct
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

theorem sum_tmul_mul_sum_tmul {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {d d' : ℕ} (a : Fin d → A) (b : Fin d → B) (a' : Fin d' → A) (b' : Fin d' → B) :
    (∑ s, a s ⊗ₜ[K] b s) * (∑ t, a' t ⊗ₜ[K] b' t) =
      ∑ k : Fin (d * d'), (a (finProdFinEquiv.symm k).1 * a' (finProdFinEquiv.symm k).2) ⊗ₜ[K]
        (b (finProdFinEquiv.symm k).1 * b' (finProdFinEquiv.symm k).2) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by simp)

theorem sum_tmul_ne_zero_of_linearIndependent {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {d : ℕ} {e : Fin d → V} (he : LinearIndependent K e) (f : Fin d → W) (r : Fin d)
    (hr : f r ≠ 0) : (∑ i, e i ⊗ₜ[K] f i) ≠ 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_eq_ite he r
  intro h
  have h1 := congrArg (contract (W := W) φ) h
  simp only [map_sum, contract_tmul, map_zero, hφ, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact hr h1

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)

include hE in
theorem eq_zero_of_sum_residueFieldMap_mul_residue_eq_zero {d : ℕ} {v : Fin d → E} (hv : IsOrthonormal (P := P) v) (g : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (hg : ∑ s, residueFieldMap hE (g s) * residue (v s) = 0) (s : Fin d) : g s = 0 := by
  by_contra hs
  choose c hc1 hc2 using fun s => exists_norm_le_one_residue_eq (g s)
  have hcs : ‖c s‖ = 1 := (residue_ne_zero_iff (hc1 s)).1 (by rw [hc2]; exact hs)
  have hsum1 : ‖∑ s, c s • v s‖ ≤ 1 := norm_sum_smul_le_of_norm_le hE hv.1 c zero_le_one hc1
  have hres : residue (∑ s, c s • v s) = 0 := by
    rw [residue_sum _ _ (fun s _ => by
      rw [norm_smul_eq_mul_norm hE]; exact mul_le_one₀ (hc1 s) (norm_nonneg _) (hv.1 s))]
    rw [← hg]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Algebra.smul_def, residue_algebraMap_mul hE (hc1 s) (hv.1 s), hc2]
  have hlt := (residue_eq_zero_iff hsum1).1 hres
  have := hv.2 c s
  linarith

include hE hN in
theorem residue_tmul_eq_zero_of_norm_sum_smul_lt_one {ι : Type*} [Fintype ι] {K : ℕ} (U : ι → E) (hU : ∀ j, ‖U j‖ ≤ 1)
    (A : Fin K → ι → P) (hA : ∀ k j, ‖A k j‖ ≤ 1) (Mt : Fin K → N) (hM : ∀ k, ‖Mt k‖ ≤ 1)
    (hsmall : ∀ j, ‖∑ k, A k j • Mt k‖ < 1) :
    letI := (residueFieldMap hE).toAlgebra; letI := (residueFieldMap hN).toAlgebra
    ∑ k, residue (∑ j, A k j • U j) ⊗ₜ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] residue (Mt k) = (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField E ⊗[Desingularization.NonarchimedeanAnalysis.NormResidueField P] Desingularization.NonarchimedeanAnalysis.NormResidueField N) := by
  letI := (residueFieldMap hE).toAlgebra; letI := (residueFieldMap hN).toAlgebra
  have h1 : ∀ k, residue (∑ j, A k j • U j) = ∑ j, residue (A k j) • residue (U j) := fun k => by
    rw [residue_sum _ _ (fun j _ => by
      rw [norm_smul_eq_mul_norm hE]; exact mul_le_one₀ (hA k j) (norm_nonneg _) (hU j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, residue_algebraMap_mul hE (hA k j) (hU j), Algebra.smul_def,
      RingHom.algebraMap_toAlgebra]
  simp only [h1]
  rw [sum_sum_smul_tmul_eq_sum_tmul_sum_smul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 : ∑ k, residue (A k j) • residue (Mt k) = residue (∑ k, A k j • Mt k) := by
    rw [residue_sum _ _ (fun k _ => by
      rw [norm_smul_eq_mul_norm hN]; exact mul_le_one₀ (hA k j) (norm_nonneg _) (hM k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Algebra.smul_def,
      residue_algebraMap_mul hN (hA k j) (hM k)]
  rw [h2, (residue_eq_zero_iff (hsmall j).le).2 (hsmall j), TensorProduct.tmul_zero]

end

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
include hE hN hsph hon

theorem exists_norm_coeff_eq_projectiveTensorNorm {d : ℕ} (v : Fin d → E) (hv : IsOrthonormal (P := P) v) (mm : Fin d → N)
    (h0 : projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ≠ 0) :
    ∃ s0, ‖mm s0‖ = projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ∧ ∀ s, ‖mm s‖ ≤ ‖mm s0‖ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [projectiveTensorNorm_zero] at h0
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ (fun s => ‖mm s‖)
    Finset.univ_nonempty
  exact ⟨s0, le_antisymm (norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl s0)
    (projectiveTensorNorm_le_of_isOrthonormal hv rfl (norm_nonneg _) fun s => hs0 s (Finset.mem_univ _)),
    fun s => hs0 s (Finset.mem_univ _)⟩

theorem exists_normalized_coeff_norm_le_one {d : ℕ} (v : Fin d → E) (hv : IsOrthonormal (P := P) v) (mm : Fin d → N)
    (h0 : projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ≠ 0) :
    ∃ (l : P) (s0 : Fin d), ‖l‖ = projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ∧ l ≠ 0 ∧
      (∀ s, ‖algebraMap P N l⁻¹ * mm s‖ ≤ 1) ∧ ‖algebraMap P N l⁻¹ * mm s0‖ = 1 := by
  obtain ⟨s0, hs0, hsm⟩ := exists_norm_coeff_eq_projectiveTensorNorm hE hN hsph hon v hv mm h0
  obtain ⟨l, hl⟩ := hon _ (projectiveTensorNorm_nonneg (∑ s, v s ⊗ₜ[P] mm s))
  have hl0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at hl; exact h0 hl.symm
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl0
  refine ⟨l, s0, hl, hl0, fun s => ?_, ?_⟩
  · rw [norm_mul, hN, norm_inv, hl, ← hs0, inv_mul_le_iff₀ (by rw [hs0, ← hl]; exact hlpos),
      mul_one]
    exact hsm s
  · rw [norm_mul, hN, norm_inv, hl, ← hs0]
    exact inv_mul_cancel₀ (by rw [hs0, ← hl]; exact hlpos.ne')

theorem le_projectiveTensorNorm_mul [IsAlgClosed P] (z z' : E ⊗[P] N) : projectiveTensorNorm P z * projectiveTensorNorm P z' ≤ projectiveTensorNorm P (z * z') := by
  classical
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_isOrthonormal_eq_sum_tmul hE hN hsph hon z'
  by_cases h0 : projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) = 0
  · rw [h0, zero_mul]; exact projectiveTensorNorm_nonneg _
  by_cases h0' : projectiveTensorNorm P (∑ t, v' t ⊗ₜ[P] mm' t) = 0
  · rw [h0', mul_zero]; exact projectiveTensorNorm_nonneg _
  obtain ⟨l, s0, hl, hl0, hnt, hnt0⟩ := exists_normalized_coeff_norm_le_one hE hN hsph hon v hv mm h0
  obtain ⟨l', t0, hl', hl0', hnt', hnt0'⟩ := exists_normalized_coeff_norm_le_one hE hN hsph hon v' hv' mm' h0'
  have h0r : IsOrthonormal (P := P) (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, w, hw, hy, -⟩ := exists_isOrthonormal_extension_span hE hsph hon Fin.elim0 h0r (d * d')
    (fun k => v (finProdFinEquiv.symm k).1 * v' (finProdFinEquiv.symm k).2)
  choose A hA using fun k => (Submodule.mem_span_range_iff_exists_fun P).1 (hy k)
  have hzz : (∑ s, v s ⊗ₜ[P] mm s) * (∑ t, v' t ⊗ₜ[P] mm' t) = ∑ q, w q ⊗ₜ[P]
      (∑ k, A k (Sum.inr q) • (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2)) := by
    rw [sum_tmul_mul_sum_tmul]
    simp only [← hA]
    rw [sum_sum_smul_tmul_eq_sum_tmul_sum_smul, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]
    rfl
  have hbd : ∀ q, ‖∑ k, A k (Sum.inr q) •
      (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2)‖ ≤
      projectiveTensorNorm P ((∑ s, v s ⊗ₜ[P] mm s) * (∑ t, v' t ⊗ₜ[P] mm' t)) :=
    fun q => norm_coeff_le_projectiveTensorNorm hE hN hsph hon w (isOrthonormal_right_of_sumElim hw) _ hzz q
  by_contra hlt
  push_neg at hlt
  have hAle : ∀ k j, ‖A k j‖ ≤ 1 := fun k j => by
    have := hw.2 (A k) j
    rw [hA k, norm_mul, hv.norm_eq_one hE, hv'.norm_eq_one hE, mul_one] at this
    exact this
  have hsmall : ∀ j, ‖∑ k, A k j • ((algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
      (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2))‖ < 1 := by
    rintro (j | q)
    · exact j.elim0
    have heq : ∑ k, A k (Sum.inr q) • ((algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
        (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2)) = algebraMap P N (l⁻¹ * l'⁻¹) *
        ∑ k, A k (Sum.inr q) • (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [heq, norm_mul, hN, norm_mul, norm_inv, norm_inv, hl, hl']
    have hpos : 0 < projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) * projectiveTensorNorm P (∑ t, v' t ⊗ₜ[P] mm' t) :=
      mul_pos (lt_of_le_of_ne (projectiveTensorNorm_nonneg _) (Ne.symm h0)) (lt_of_le_of_ne (projectiveTensorNorm_nonneg _) (Ne.symm h0'))
    rw [← mul_inv, inv_mul_lt_iff₀ hpos, mul_one]
    exact (hbd q).trans_lt hlt
  letI := (residueFieldMap hE).toAlgebra
  letI := (residueFieldMap hN).toAlgebra
  haveI : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_normResidueField
  haveI : IsDomain (Desingularization.NonarchimedeanAnalysis.NormResidueField E ⊗[Desingularization.NonarchimedeanAnalysis.NormResidueField P] Desingularization.NonarchimedeanAnalysis.NormResidueField N) := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isDomain_tensorProduct_of_isAlgClosed
  have hli : ∀ {d : ℕ} {v : Fin d → E}, IsOrthonormal (P := P) v →
      LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun s => residue (v s)) := fun {d v} hv =>
    Fintype.linearIndependent_iff.2 fun g hg s => eq_zero_of_sum_residueFieldMap_mul_residue_eq_zero hE hv g
      (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hg) s
  have hζ := sum_tmul_ne_zero_of_linearIndependent (hli hv) (fun s => residue (algebraMap P N l⁻¹ * mm s)) s0
    ((residue_ne_zero_iff (hnt s0)).2 hnt0)
  have hζ' := sum_tmul_ne_zero_of_linearIndependent (hli hv') (fun t => residue (algebraMap P N l'⁻¹ * mm' t)) t0
    ((residue_ne_zero_iff (hnt' t0)).2 hnt0')
  refine mul_ne_zero hζ hζ' ?_
  rw [sum_tmul_mul_sum_tmul]
  have hside := residue_tmul_eq_zero_of_norm_sum_smul_lt_one hE hN (Sum.elim Fin.elim0 w) hw.1 A hAle
    (fun k => (algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
      (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2))
    (fun k => by rw [norm_mul]; exact mul_le_one₀ (hnt _) (norm_nonneg _) (hnt' _)) hsmall
  rw [← hside]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA k, residue_mul (hv.1 _) (hv'.1 _), residue_mul (hnt _) (hnt' _)]

end
end Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

end ProjectiveTensorNormResidue

section ProjectiveTensorNormMultiplicative

open scoped NNReal TensorProduct Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

section
variable {P E N : Type u} [NormedField P] [IsUltrametricDist P] [NormedField E]
  [IsUltrametricDist E] [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
include hE hN hsph hon

theorem projectiveTensorNorm_one : projectiveTensorNorm P (1 : E ⊗[P] N) = 1 := by
  rw [Algebra.TensorProduct.one_def, projectiveTensorNorm_tmul hE hN hsph hon, norm_one, norm_one, one_mul]

theorem projectiveTensorNorm_mul [IsAlgClosed P] (z z' : E ⊗[P] N) : projectiveTensorNorm P (z * z') = projectiveTensorNorm P z * projectiveTensorNorm P z' :=
  le_antisymm (projectiveTensorNorm_mul_le hE hN hsph hon z z') (le_projectiveTensorNorm_mul hE hN hsph hon z z')

theorem card_tensorProduct_le : #(E ⊗[P] N) ≤ max ℵ₀ (max #E #N) := by
  have hs : Function.Surjective
      (fun l : List (E × N) => (l.map fun p => p.1 ⊗ₜ[P] p.2).sum) := by
    intro z
    obtain ⟨m, y, n, rfl⟩ := exists_eq_sum_tmul z
    refine ⟨List.ofFn fun t => (y t, n t), ?_⟩
    simp only [List.map_ofFn, List.sum_ofFn]
    rfl
  calc #(E ⊗[P] N) ≤ #(List (E × N)) := Cardinal.mk_le_of_surjective hs
    _ ≤ max ℵ₀ #(E × N) := Cardinal.mk_list_le_max _
    _ ≤ max ℵ₀ (max #E #N) := by
        refine max_le (le_max_left _ _) ?_
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact (Cardinal.mul_le_max _ _).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem exists_normedField_isometric_ringHom_tensorProduct [IsAlgClosed P] : ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H)
    (ψ : E ⊗[P] N →+* H), (∀ z, ‖ψ z‖ = projectiveTensorNorm P z) ∧ #H ≤ max ℵ₀ (max #E #N) := by
  let vR : Valuation (E ⊗[P] N) ℝ≥0 :=
    { toFun := fun z => (projectiveTensorNorm P z).toNNReal
      map_zero' := by simp [projectiveTensorNorm_zero]
      map_one' := by simp [projectiveTensorNorm_one hE hN hsph hon]
      map_mul' := fun a b => by rw [projectiveTensorNorm_mul hE hN hsph hon, Real.toNNReal_mul (projectiveTensorNorm_nonneg _)]
      map_add_le_max' := fun a b =>
        (Real.toNNReal_le_toNNReal (projectiveTensorNorm_add_le_max hE hN hsph hon a b)).trans_eq
          (Monotone.map_max (fun _ _ h => Real.toNNReal_mono h)) }
  have hv : ∀ z, (vR z : ℝ) = projectiveTensorNorm P z := fun z => Real.coe_toNNReal _ (projectiveTensorNorm_nonneg z)
  have hv0 : ∀ z, vR z = 0 → z = 0 := fun z h =>
    eq_zero_of_projectiveTensorNorm_eq_zero hE hN hsph hon (by rw [← hv, h]; rfl)
  have : Nontrivial (E ⊗[P] N) := ⟨⟨1, 0, fun h => by
    have := projectiveTensorNorm_one hE hN hsph hon (E := E) (N := N)
    rw [h, projectiveTensorNorm_zero] at this; exact zero_ne_one this⟩⟩
  have : NoZeroDivisors (E ⊗[P] N) := ⟨fun {a b} h => by
    have := congrArg vR h
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Or.inl (hv0 _ h1)
    · exact Or.inr (hv0 _ h1)⟩
  have : IsDomain (E ⊗[P] N) := NoZeroDivisors.to_isDomain _
  have hS : nonZeroDivisors (E ⊗[P] N) ≤ vR.supp.primeCompl := by
    intro r hr hsupp
    exact nonZeroDivisors.ne_zero hr (hv0 r ((Valuation.mem_supp_iff _ _).1 hsupp))
  let w : Valuation (FractionRing (E ⊗[P] N)) ℝ≥0 := vR.extendToLocalization hS _
  have hw : ∀ r, w (algebraMap _ (FractionRing (E ⊗[P] N)) r) = vR r := fun r =>
    Valuation.extendToLocalization_apply_map_apply vR hS _ r
  let av : AbsoluteValue (FractionRing (E ⊗[P] N)) ℝ :=
    { toFun := fun a => (w a : ℝ)
      map_mul' := fun a b => by simp
      nonneg' := fun a => (w a).2
      eq_zero' := fun a => by
        simp only [NNReal.coe_eq_zero]
        exact Valuation.zero_iff w
      add_le' := fun a b => by
        have := w.map_add a b
        have h2 : (w (a + b) : ℝ) ≤ max (w a : ℝ) (w b : ℝ) := by
          rw [← NNReal.coe_max]; exact_mod_cast this
        exact h2.trans (max_le_add_of_nonneg (w a).2 (w b).2) }
  let ψ : E ⊗[P] N →+* WithAbs av :=
    (WithAbs.equiv av).symm.toRingHom.comp (algebraMap _ (FractionRing (E ⊗[P] N)))
  have hψ : ∀ z, ‖ψ z‖ = projectiveTensorNorm P z := by
    intro z
    rw [WithAbs.norm_eq_apply_ofAbs]
    show (w _ : ℝ) = _
    have : (ψ z).ofAbs = algebraMap _ (FractionRing (E ⊗[P] N)) z := rfl
    rw [this, hw, hv]
  have hum : IsUltrametricDist (WithAbs av) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => ?_
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    show (w _ : ℝ) ≤ max (w _ : ℝ) (w _ : ℝ)
    rw [← NNReal.coe_max]
    exact_mod_cast w.map_add _ _
  refine ⟨WithAbs av, inferInstance, hum, ψ, hψ, ?_⟩
  have hT := card_tensorProduct_le hE hN hsph hon (P := P) (E := E) (N := N)
  calc #(WithAbs av) = #(FractionRing (E ⊗[P] N)) :=
        Cardinal.mk_congr (WithAbs.equiv av).toEquiv
    _ ≤ #((E ⊗[P] N) × nonZeroDivisors (E ⊗[P] N)) := Cardinal.mk_le_of_surjective
        (f := fun p : (E ⊗[P] N) × nonZeroDivisors (E ⊗[P] N) =>
          IsLocalization.mk' (FractionRing (E ⊗[P] N)) p.1 p.2) (fun x => by
          obtain ⟨p, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (E ⊗[P] N)) x
          exact ⟨p, h⟩)
    _ ≤ #(E ⊗[P] N) * #(E ⊗[P] N) := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact mul_le_mul' le_rfl (Cardinal.mk_le_of_injective Subtype.val_injective)
    _ ≤ max ℵ₀ (max #E #N) :=
        (Cardinal.mul_le_max _ _).trans (max_le (max_le hT hT) (le_max_left _ _))

theorem norm_coeff_le_projectiveTensorNorm_of_lower_bound {r : ℕ} (x : Fin r → E) (hx : ∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', c s' • x s'‖)
    (c : Fin r → N) (s : Fin r) : ‖c s‖ ≤ projectiveTensorNorm P (∑ s', x s' ⊗ₜ[P] c s') := by
  classical
  have hli : LinearIndependent P x := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have := hx g i
    rw [hg, norm_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_eq_ite hli s
  have h0r : IsOrthonormal (P := P) (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, w, hw, hy, hws⟩ := exists_isOrthonormal_extension_span hE hsph hon Fin.elim0 h0r r x
  choose A hA using fun t => (Submodule.mem_span_range_iff_exists_fun P).1 (hy t)
  have hrep : ∑ s', x s' ⊗ₜ[P] c s' = ∑ q, w q ⊗ₜ[P] (∑ t, A t (Sum.inr q) • c t) := by
    calc ∑ s', x s' ⊗ₜ[P] c s' = ∑ t, (∑ j, A t j • Sum.elim Fin.elim0 w j) ⊗ₜ[P] c t := by
          simp only [hA]
      _ = _ := by rw [sum_sum_smul_tmul_eq_sum_tmul_sum_smul, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]; rfl
  have h1 := congrArg (contract (W := N) φ) hrep
  simp only [map_sum, contract_tmul, hφ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  rw [h1]
  refine norm_sum_le_of_forall_norm_le _ _ (projectiveTensorNorm_nonneg _) fun q _ => ?_
  rw [norm_smul_eq_mul_norm hN]
  have hwq : w q ∈ Submodule.span P (Set.range x) := by
    have := hws q
    rwa [Set.range_eq_empty, Set.empty_union] at this
  have hφq : ‖φ (w q)‖ ≤ 1 := (norm_coord_le_of_mem_span hx hφ hwq).trans ((isOrthonormal_right_of_sumElim hw).1 q)
  calc ‖φ (w q)‖ * ‖∑ t, A t (Sum.inr q) • c t‖ ≤ 1 * projectiveTensorNorm P (∑ s', x s' ⊗ₜ[P] c s') :=
        mul_le_mul hφq (norm_coeff_le_projectiveTensorNorm hE hN hsph hon w (isOrthonormal_right_of_sumElim hw) _ hrep q) (norm_nonneg _)
          zero_le_one
    _ = _ := one_mul _

end
end Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

end ProjectiveTensorNormMultiplicative

end ProjectiveTensorNormMultiplicative

open scoped NNReal TensorProduct Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem tensorNormMultiplicative : TensorNormMultiplicative.{u} := by
  intro P E N _ _ _ _ _ _ i j hP hi hj
  letI : Algebra P E := i.toAlgebra
  letI : Algebra P N := j.toAlgebra
  have hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖ := hi
  have hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖ := hj
  haveI := hP.ac
  obtain ⟨H, nH, uH, ψ, hψ, hcard⟩ := exists_normedField_isometric_ringHom_tensorProduct hE hN hP.sph hP.onto
  refine ⟨H, nH, uH, ψ.comp Algebra.TensorProduct.includeLeftRingHom,
    ψ.comp (Algebra.TensorProduct.includeRight (R := P) (A := E) (B := N)).toRingHom,
    fun x => ?_, fun n => ?_, fun c => ?_, hcard, fun r x hx c s => ?_⟩
  · show ‖ψ (x ⊗ₜ[P] 1)‖ = ‖x‖
    rw [hψ, projectiveTensorNorm_tmul hE hN hP.sph hP.onto, norm_one, mul_one]
  · show ‖ψ (1 ⊗ₜ[P] n)‖ = ‖n‖
    rw [hψ, projectiveTensorNorm_tmul hE hN hP.sph hP.onto, norm_one, one_mul]
  · show ψ (i c ⊗ₜ[P] 1) = ψ (1 ⊗ₜ[P] j c)
    congr 1
    rw [show i c = c • (1 : E) from Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul,
      show c • (1 : N) = j c from (Algebra.algebraMap_eq_smul_one c).symm]
  · have hx' : ∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', c s' • x s'‖ := fun c s => by
      rw [show (∑ s', c s' • x s') = ∑ s', i (c s') * x s' from
        Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _]
      exact hx c s
    have h := norm_coeff_le_projectiveTensorNorm_of_lower_bound hE hN hP.sph hP.onto x hx' c s
    rw [← hψ] at h
    convert h using 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    show ψ (1 ⊗ₜ[P] c s') * ψ (x s' ⊗ₜ[P] 1) = ψ (x s' ⊗ₜ[P] c s')
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem existsBigIsometricExtension_of_smallExtensionEmbeds {k : Type u} [Field k] (hU : SmallExtensionEmbeds.{u}) : ExistsBigIsometricExtension k := by
  classical
  intro E _ _ _ hE c
  let X := ULift.{u} ℕ ⊕ (E ⊕ Quotient.out c)
  let T := Set X
  let A := MvPolynomial T k
  let κ := AlgebraicClosure (FractionRing A)
  let f : A →ₐ[k] κ := (IsScalarTower.toAlgHom k (FractionRing A) κ).comp
    (IsScalarTower.toAlgHom k A (FractionRing A))
  have hf : Function.Injective f := (algebraMap (FractionRing A) κ).injective.comp
    (IsFractionRing.injective A (FractionRing A))
  have hx : AlgebraicIndependent k (f ∘ MvPolynomial.X) :=
    (MvPolynomial.algebraicIndependent_X T k).map' hf
  have hX0 : ℵ₀ ≤ #X := by
    have := Cardinal.mk_le_of_injective
      (Sum.inl_injective (α := ULift.{u} ℕ) (β := E ⊕ Quotient.out c))
    simpa using this
  have hXE : #E ≤ #X := Cardinal.mk_le_of_injective
    (Sum.inr_injective.comp Sum.inl_injective : Function.Injective
      (fun e : E => (Sum.inr (Sum.inl e) : X)))
  have hXc : c ≤ #X := by
    have := Cardinal.mk_le_of_injective (Sum.inr_injective.comp Sum.inr_injective :
      Function.Injective (fun e : Quotient.out c => (Sum.inr (Sum.inr e) : X)))
    rwa [Cardinal.mk_out] at this
  have hTX : #X < #T := by
    show #X < #(Set X)
    rw [Cardinal.mk_set]; exact Cardinal.cantor _
  have hκ : #T ≤ #κ := Cardinal.mk_le_of_injective hx.injective
  have hR : #κ ≤ #(Desingularization.NonarchimedeanAnalysis.NormResidueField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := card_le_card_normResidueField κ
  have hbig : #X < #(Desingularization.NonarchimedeanAnalysis.NormResidueField (Desingularization.AbsorbingWords.RealHahnSeries κ)) := hTX.trans_le (hκ.trans hR)
  obtain ⟨hac, hsph, hon⟩ := realHahnSeries_isAlgClosed_sphericallyComplete κ
  have hmax : IsMaximalValuedField (Desingularization.AbsorbingWords.RealHahnSeries κ) := ⟨hac, hsph, hon⟩
  let v0 : AbsoluteValue k ℝ := AbsoluteValue.trivial
  let iM : WithAbs v0 →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
    (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ)).comp (WithAbs.equiv v0).toRingHom
  let jM : WithAbs v0 →+* E := (algebraMap k E).comp (WithAbs.equiv v0).toRingHom
  have hv0 : ∀ x : WithAbs v0, ‖x‖ = if WithAbs.equiv v0 x = 0 then 0 else 1 := fun x => by
    rw [WithAbs.norm_eq_apply_ofAbs]; rfl
  have hiM : IsIsometric iM := fun x => by
    rw [hv0]
    show ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) (WithAbs.equiv v0 x)‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact norm_algebraMap_realHahnSeries h
  have hjM : IsIsometric jM := fun x => by
    rw [hv0]
    show ‖algebraMap k E (WithAbs.equiv v0 x)‖ = _
    split_ifs with h
    · rw [h, map_zero, norm_zero]
    · exact hE _ h
  obtain ⟨ι, hι, hιc⟩ := hU (Desingularization.AbsorbingWords.RealHahnSeries κ) hmax (WithAbs v0) E iM jM hiM hjM
    (hX0.trans_lt hbig) (hXE.trans_lt hbig)
  let iE : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
    { ι with commutes' := fun a => hιc ((WithAbs.equiv v0).symm a) }
  refine ⟨Desingularization.AbsorbingWords.RealHahnSeries κ, inferInstance, inferInstance, inferInstance, iE,
    ⟨hac, hsph, hon, fun a ha => norm_algebraMap_realHahnSeries ha, exists_uncountable_norm_aeval_eq_one_of_algebraicIndependent _ hx (hX0.trans_lt hTX)⟩,
    hι, hXc.trans_lt hbig⟩

end Desingularization.LogResolution.FiberSystems
