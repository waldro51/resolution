import Desingularization.LogResolution.IsometricExtensions.ProjectiveTensorNorm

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
