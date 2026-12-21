module

public import Desingularization.LogResolution.SphericallyCompleteFields.LowerTriangularFrame

@[expose] public section

section RowCombination

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def addRowCombination (T : Fin m) (y : Fin m → E) (B : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin m) (Fin m) E :=
  (1 + Matrix.of fun a l => if a = T then y l else 0) * B

lemma norm_mul_inv_row_sub_le_mul {P₁ P₂ Q : Matrix (Fin m) (Fin m) E} (h1 : IsLowerTriangular P₁) (h2 : IsLowerTriangular P₂)
    (hd2 : ∀ a, P₂ a a ≠ 0) (hd : ∀ a, P₁ a a = P₂ a a) (T : Fin m) {κ σ : ℝ} (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hG : ∀ k, k < T → ‖(P₁ * P₂⁻¹) T k‖ ≤ κ)
    (hR : ∀ k, k < T → ∀ l, ‖(P₂ * Q⁻¹) k l‖ ≤ σ) (l : Fin m) :
    ‖(P₁ * Q⁻¹) T l - (P₂ * Q⁻¹) T l‖ ≤ κ * σ := by
  have e : P₁ * Q⁻¹ = (P₁ * P₂⁻¹) * (P₂ * Q⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₂⁻¹, Matrix.nonsing_inv_mul _ (h2.isUnit_det hd2),
      Matrix.one_mul]
  have e2 : (P₁ * Q⁻¹) T l - (P₂ * Q⁻¹) T l = ((P₁ * P₂⁻¹ - 1) * (P₂ * Q⁻¹)) T l := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← e, Matrix.sub_apply]
  rw [e2]
  have hGd : (P₁ * P₂⁻¹) T T = 1 := h1.mul_inv_apply_diag_eq_one h2 hd2 hd T
  have hGl : IsLowerTriangular (P₁ * P₂⁻¹) := h1.mul (h2.inv hd2)
  refine norm_mul_apply_le T l (mul_nonneg hκ hσ) fun k => ?_
  rcases lt_trichotomy k T with hk | hk | hk
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul]
    exact mul_le_mul (hG k hk) (hR k hk l) (norm_nonneg _) hκ
  · rw [hk, Matrix.sub_apply, hGd, Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
    exact mul_nonneg hκ hσ
  · rw [Matrix.sub_apply, hGl T k hk, Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul,
      norm_zero]
    exact mul_nonneg hκ hσ

lemma addRowCombination_isLowerTriangular_and_norm_le {A B : Matrix (Fin m) (Fin m) E} (hAl : IsLowerTriangular A) (hBl : IsLowerTriangular B)
    (hcB : ∀ a, B a a ≠ 0) (hd : ∀ a, A a a = B a a) (T : Fin m) (y : Fin m → E)
    (hy : ∀ l, T ≤ l → y l = 0) {σ τ : ℝ} (hσ : 1 ≤ σ) (hτ : 1 ≤ τ)
    (hG : ∀ a : Fin m, a < T → ∀ l, ‖(A * B⁻¹) a l‖ ≤ σ ∧ ‖(B * A⁻¹) a l‖ ≤ σ)
    (hT : ∀ l, l < T → ‖(A * B⁻¹) T l - y l‖ ≤ τ) :
    IsLowerTriangular (addRowCombination T y B) ∧ (∀ a, addRowCombination T y B a a = B a a) ∧
    ∀ a : Fin m, a ≤ T → ∀ l,
      ‖(A * (addRowCombination T y B)⁻¹) a l‖ ≤ τ * σ ∧ ‖(addRowCombination T y B * A⁻¹) a l‖ ≤ τ * σ := by
  set N : Matrix (Fin m) (Fin m) E := Matrix.of fun a l => if a = T then y l else 0 with hN
  have hyT : y T = 0 := hy T le_rfl
  have hNN : N * N = 0 := by
    ext a l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T <;> by_cases hk : k = T <;> simp [ha, hk, hyT]
  have hEinv : (1 + N)⁻¹ = 1 - N := Matrix.inv_eq_right_inv (by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
      sub_add_cancel])
  have hEl : IsLowerTriangular (1 + N) := by
    intro a l hal
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hal)]
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T
    · rw [ha] at hal; simp [ha, hy l hal.le]
    · simp [ha]
  have hEd : ∀ a, (1 + N) a a = 1 := by
    intro a
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T
    · simp [ha, hyT]
    · simp [ha]
  have hB' : addRowCombination T y B = (1 + N) * B := rfl
  rw [hB']
  set B' := (1 + N) * B with hB'def
  have hB'l : IsLowerTriangular B' := hEl.mul hBl
  have hB'd : ∀ a, B' a a = B a a := fun a => by rw [hB'def, hEl.mul_apply_diag hBl, hEd, one_mul]
  have hcB' : ∀ a, B' a a ≠ 0 := fun a => by rw [hB'd]; exact hcB a
  refine ⟨hB'l, hB'd, ?_⟩
  intro a ha l
  have hdn : ∀ a, A a a ≠ 0 := fun a => by rw [hd a]; exact hcB a
  have hpos : 0 ≤ σ := le_trans zero_le_one hσ
  have hK : σ ≤ τ * σ := le_mul_of_one_le_left hpos hτ
  have hK1 : τ ≤ τ * σ := le_mul_of_one_le_right (le_trans zero_le_one hτ) hσ
  have h1K : 1 ≤ τ * σ := le_trans hτ hK1
  set X := A * B⁻¹ with hX
  set Y := B * A⁻¹ with hY
  have hXd : X T T = 1 := hAl.mul_inv_apply_diag_eq_one hBl hcB hd T
  have eU : A * B'⁻¹ = X - X * N := by
    rw [hB'def, Matrix.mul_inv_rev, hEinv, hX, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_assoc]
  have hXl : IsLowerTriangular X := hAl.mul (hBl.inv hcB)
  have eV : B' * A⁻¹ = (1 + N) * Y := by rw [hB'def, hY, Matrix.mul_assoc]
  have hXN : ∀ a l, (X * N) a l = X a T * y l := by
    intro a l
    rw [Matrix.mul_apply, Finset.sum_eq_single T (fun k _ hk => by simp [hN, hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hN]
  have hNY : ∀ a l, a ≠ T → ((1 + N) * Y) a l = Y a l := by
    intro a l ha
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp [hN, ha]
  have hUlow : ∀ a : Fin m, a < T → ∀ l, (A * B'⁻¹) a l = X a l := by
    intro a ha l
    rw [eU, Matrix.sub_apply, hXN, hXl a T ha, zero_mul, sub_zero]
  have hVlow : ∀ a : Fin m, a < T → ∀ l, (B' * A⁻¹) a l = Y a l := by
    intro a ha l
    rw [eV, hNY a l (ne_of_lt ha)]
  have hUT : ∀ l, l < T → ‖(A * B'⁻¹) T l‖ ≤ τ := by
    intro l hl
    rw [eU, Matrix.sub_apply, hXN, hXd, one_mul]
    exact hT l hl
  have hUT' : ∀ l, ‖(A * B'⁻¹) T l‖ ≤ τ * σ := by
    intro l
    rcases lt_trichotomy l T with hl | hl | hl
    · exact (hUT l hl).trans hK1
    · rw [hl, hAl.mul_inv_apply_diag_eq_one hB'l hcB' (fun a => by rw [hd, hB'd]) T, norm_one]
      exact h1K
    · rw [(hAl.mul (hB'l.inv hcB')) T l hl, norm_zero]
      exact le_trans zero_le_one h1K
  rcases lt_or_eq_of_le ha with ha | ha
  · rw [hUlow a ha l, hVlow a ha l]
    exact ⟨(hG a ha l).1.trans hK, (hG a ha l).2.trans hK⟩
  · rw [ha]
    refine ⟨hUT' l, ?_⟩
    have hU1 : (A * B'⁻¹) * (B' * A⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'⁻¹, Matrix.nonsing_inv_mul _ (hB'l.isUnit_det hcB'),
        Matrix.one_mul, Matrix.mul_nonsing_inv _ (hAl.isUnit_det hdn)]
    have eV2 : B' * A⁻¹ = 1 - (A * B'⁻¹ - 1) * (B' * A⁻¹) := by
      rw [Matrix.sub_mul, hU1, Matrix.one_mul, sub_sub_cancel]
    rw [eV2, Matrix.sub_apply]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs
      · rw [norm_one]; exact h1K
      · rw [norm_zero]; exact le_trans zero_le_one h1K
    · refine norm_mul_apply_le T l (le_trans zero_le_one h1K) fun k => ?_
      rcases lt_trichotomy k T with hk | hk | hk
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul,
          hVlow k hk l]
        exact mul_le_mul (hUT k hk) (hG k hk l).2 (norm_nonneg _) (le_trans zero_le_one hτ)
      · rw [hk, Matrix.sub_apply, hAl.mul_inv_apply_diag_eq_one hB'l hcB' (fun b => by rw [hd, hB'd]) T,
          Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
        exact le_trans zero_le_one h1K
      · rw [Matrix.sub_apply, (hAl.mul (hB'l.inv hcB')) T k hk,
          Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul, norm_zero]
        exact le_trans zero_le_one h1K

end

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end RowCombination

section FrameApproxOfPairInvariance

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {m : ℕ}

lemma isLowerTriangular_map {Ω : Type u} [Field Ω] (ι : N →+* Ω) {X : Matrix (Fin m) (Fin m) N} (h : IsLowerTriangular X) :
    IsLowerTriangular (X.map ι) := fun a l hal => by rw [Matrix.map_apply, h a l hal, map_zero]

lemma forallIsometricEmbeddingPairs_norm_sub_row_coord_le (K : Subfield N) (M B : Matrix (Fin m) (Fin m) N) (hMl : IsLowerTriangular M)
    (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0) (hBl : IsLowerTriangular B) (hBK : ∀ a l, B a l ∈ K)
    (hdB : ∀ a, B a a = M a a)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1)) (T : Fin m) {σ : ℝ}
    (hσ : 0 ≤ σ) (hG : ∀ k, k < T → ∀ l, ‖(M * B⁻¹) k l‖ ≤ σ) (l : Fin m) :
    ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ ((M * B⁻¹) T l) - ι₂ ((M * B⁻¹) T l)‖ ≤ σ) := by
  intro Ω _ _ ι₁ ι₂ hι hK
  have hcM : ∀ a, M a a ≠ 0 := fun a => (hMd a).2
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hdB]; exact hcM a
  have hBu := hBl.isUnit_det hcB
  have hBB : B.map ι₁ = B.map ι₂ := by
    ext a l; rw [Matrix.map_apply, Matrix.map_apply, hK _ (hBK a l)]
  have e : ∀ ι : N →+* Ω, ι ((M * B⁻¹) T l) = (M.map ι * (B.map ι)⁻¹) T l := by
    intro ι
    rw [inv_map_eq_map_inv ι B hBu, ← Matrix.map_mul, Matrix.map_apply]
  rw [e ι₁, e ι₂, hBB]
  have h := norm_mul_inv_row_sub_le_mul (P₁ := M.map ι₁) (P₂ := M.map ι₂) (Q := B.map ι₂) (isLowerTriangular_map ι₁ hMl)
    (isLowerTriangular_map ι₂ hMl) (fun a => by rw [Matrix.map_apply]; exact (map_ne_zero ι₂).2 (hcM a))
    (fun a => by rw [Matrix.map_apply, Matrix.map_apply, hK _ (hMd a).1]) T zero_le_one hσ
    (fun k _ => ((hW Ω ι₁ ι₂ hι hK) T k).1)
    (fun k hk l' => by
      rw [inv_map_eq_map_inv ι₂ B hBu, ← Matrix.map_mul, Matrix.map_apply, (hι _).2]
      exact hG k hk l') l
  rwa [one_mul] at h

lemma mul_apply_mem_of_forall_mem (K : Subfield N) {X Y : Matrix (Fin m) (Fin m) N} (hX : ∀ a l, X a l ∈ K)
    (hY : ∀ a l, Y a l ∈ K) (a l : Fin m) : (X * Y) a l ∈ K := by
  rw [Matrix.mul_apply]
  exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (hX a k) (hY k l)

variable {p : ℕ}

lemma exists_norm_rows_le_succ_of_approxOfEmbeddingPairInvariant (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) [CharP N p] (K : Subfield N) (n : ℕ) (z : Fin n → K)
    (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) (M : Matrix (Fin m) (Fin m) N)
    (hMl : IsLowerTriangular M) (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1)) {δ : ℝ} (hδ : 1 < δ)
    (B : Matrix (Fin m) (Fin m) N) (hBl : IsLowerTriangular B) (hBK : ∀ a l, B a l ∈ K)
    (hdB : ∀ a, B a a = M a a) (k : ℕ) (T : Fin m)
    (hG : ∀ a : Fin m, a < T → ∀ l, ‖(M * B⁻¹) a l‖ ≤ δ ^ k ∧ ‖(B * M⁻¹) a l‖ ≤ δ ^ k) :
    ∃ B' : Matrix (Fin m) (Fin m) N, IsLowerTriangular B' ∧ (∀ a l, B' a l ∈ K) ∧ (∀ a, B' a a = M a a) ∧
      ∀ a : Fin m, a ≤ T → ∀ l,
        ‖(M * B'⁻¹) a l‖ ≤ δ ^ (2 * k + 1) ∧ ‖(B' * M⁻¹) a l‖ ≤ δ ^ (2 * k + 1) := by
  have hδ0 : 0 ≤ δ := le_trans zero_le_one hδ.le
  have hex : ∀ l : Fin m, ∃ y ∈ K, ‖(M * B⁻¹) T l - y‖ ≤ δ ^ (k + 1) := fun l =>
    hPairInvariance N K n z hz hz' _ (δ ^ k) (δ ^ (k + 1)) (pow_nonneg hδ0 _)
      (pow_lt_pow_right₀ hδ (Nat.lt_succ_self k))
      (forallIsometricEmbeddingPairs_norm_sub_row_coord_le K M B hMl hMd hBl hBK hdB hW T (pow_nonneg hδ0 _) (fun a ha l => (hG a ha l).1) l)
  choose y hyK hy using hex
  set y' : Fin m → N := fun l => if l < T then y l else 0 with hy'
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hdB]; exact (hMd a).2
  obtain ⟨hl, hdiag, hbd⟩ := addRowCombination_isLowerTriangular_and_norm_le (A := M) (B := B) hMl hBl hcB (fun a => (hdB a).symm) T y'
    (fun l hl => by simp [hy', not_lt.2 hl]) (one_le_pow₀ hδ.le) (one_le_pow₀ hδ.le) hG
    (fun l hl => by simp only [hy', if_pos hl]; exact hy l)
  refine ⟨addRowCombination T y' B, hl, ?_, fun a => by rw [hdiag, hdB], ?_⟩
  · refine mul_apply_mem_of_forall_mem K (fun a l => ?_) hBK
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    refine Subfield.add_mem _ ?_ ?_
    · split_ifs <;> simp [Subfield.one_mem, Subfield.zero_mem]
    · simp only [hy']; split_ifs <;> simp [hyK, Subfield.zero_mem]
  · intro a ha l
    have := hbd a ha l
    rwa [← pow_add, show k + 1 + k = 2 * k + 1 by ring] at this

lemma exists_norm_rows_le_of_approxOfEmbeddingPairInvariant (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) [CharP N p] (K : Subfield N) (n : ℕ) (z : Fin n → K)
    (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) (M : Matrix (Fin m) (Fin m) N)
    (hMl : IsLowerTriangular M) (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1)) {δ : ℝ} (hδ : 1 < δ) :
    ∀ t, t ≤ m → ∃ (B : Matrix (Fin m) (Fin m) N) (k : ℕ), IsLowerTriangular B ∧ (∀ a l, B a l ∈ K) ∧
      (∀ a, B a a = M a a) ∧ k < 2 ^ t ∧
      ∀ a : Fin m, (a : ℕ) < t → ∀ l, ‖(M * B⁻¹) a l‖ ≤ δ ^ k ∧ ‖(B * M⁻¹) a l‖ ≤ δ ^ k
  | 0, _ => by
    refine ⟨Matrix.diagonal fun a => M a a, 0, fun a l h => Matrix.diagonal_apply_ne _ (ne_of_lt h),
      fun a l => ?_, fun a => Matrix.diagonal_apply_eq _ a, by norm_num,
      fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
    by_cases h : a = l
    · subst h; rw [Matrix.diagonal_apply_eq]; exact (hMd a).1
    · rw [Matrix.diagonal_apply_ne _ h]; exact K.zero_mem
  | t + 1, ht => by
    obtain ⟨B, k, hBl, hBK, hdB, hk, hG⟩ := exists_norm_rows_le_of_approxOfEmbeddingPairInvariant hPairInvariance K n z hz hz' M hMl hMd hW hδ t (by omega)
    obtain ⟨B', h1, h2, h3, h4⟩ := exists_norm_rows_le_succ_of_approxOfEmbeddingPairInvariant hPairInvariance K n z hz hz' M hMl hMd hW hδ B hBl hBK hdB k
      ⟨t, by omega⟩ (fun a ha l => hG a ha l)
    refine ⟨B', 2 * k + 1, h1, h2, h3, by rw [pow_succ]; omega,
      fun a ha l => h4 a (Nat.lt_succ_iff.1 ha) l⟩

end

theorem frameApproxOfEmbeddingInvariant_of_pairInvariant {p : ℕ} (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) : FrameApproxOfEmbeddingInvariant.{u} p := by
  intro N _ _ _ K n m z M hz hz' hMd hMl hW ρ hρ
  set δ := ρ ^ (((2 ^ m : ℕ) : ℝ)⁻¹)
  have hδ : 1 < δ := Real.one_lt_rpow hρ (inv_pos.2 (by positivity))
  obtain ⟨B, k, hBl, hBK, hdB, hk, hG⟩ := exists_norm_rows_le_of_approxOfEmbeddingPairInvariant hPairInvariance K n z hz hz' M hMl hMd hW hδ m le_rfl
  refine ⟨B, ⟨hdB, hBl, hBK⟩, fun a l => ?_⟩
  have hle : δ ^ k ≤ ρ := by
    calc δ ^ k ≤ δ ^ (2 ^ m) := pow_le_pow_right₀ hδ.le hk.le
      _ = ρ := Real.rpow_inv_natCast_pow (by linarith) (by positivity)
  exact ⟨(hG a a.2 l).2.trans hle, (hG a a.2 l).1.trans hle⟩

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

end FrameApproxOfPairInvariance
