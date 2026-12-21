module

public import Desingularization.LogResolution.IsometricExtensions.WeightedCoeffBound
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

section NewtonIterate

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma newtonIterate_succ (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (k : ℕ) :
    newtonIterate E A B (k + 1) = newtonStep E A B (newtonIterate E A B k) := rfl

lemma sum_smul_sum_smul_eq_of_mul_eq_one {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_linear_add {τ : Type} {G : σ → MvPowerSeries τ R} (hG : ∀ i, VanishesBelowDegree 1 (G i))
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_vanishesBelowDegree_one hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

variable {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
  (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma vanishesBelowDegree_one_formalInverse (m : σ) : VanishesBelowDegree 1 (formalInverse E A B m) := fun K hK => by
  rw [coeff_formalInverse]; exact vanishesBelowDegree_one_newtonIterate hE0 hE1 _ m K hK

lemma vanishesBelowDegree_formalInverse_sub_newtonIterate (j : ℕ) (m : σ) : VanishesBelowDegree (j + 1) (formalInverse E A B m - newtonIterate E A B (j + 1) m) := by
  intro K hK
  rw [map_sub, coeff_formalInverse, coeff_newtonIterate_eq_of_degree_lt hE0 hE1 K m (j + 1) (by omega), sub_self]

lemma vanishesBelowDegree_two_nonlinearPart (m : σ) : VanishesBelowDegree 2 (nonlinearPart E A m) := fun J hJ => by
  by_cases h0 : J = 0
  · subst h0; rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_nonlinearPart hE0 hE1 m
  · exact coeff_nonlinearPart_of_degree_lt_two hE0 hE1 m J h0 hJ

lemma coeff_single_one_formalInverse (m l : σ) : coeff (Finsupp.single l 1) (formalInverse E A B m) = B m l := by
  rw [coeff_formalInverse, Finsupp.degree_single, newtonIterate_succ]
  simp only [newtonStep, map_sum, coeff_smul, map_sub, coeff_X]
  have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (newtonIterate E A B 1) (nonlinearPart E A l')) = 0 := fun l' =>
    vanishesBelowDegree_two_subst_nonlinearPart hE0 hE1 l' _ (vanishesBelowDegree_one_newtonIterate hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
  simp only [h2, sub_zero, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma subst_formalInverse (hAB : A * B = 1) (m : σ) : subst (formalInverse E A B) (E m) = X m := by
  have hG0 := vanishesBelowDegree_one_formalInverse (B := B) hE0 hE1
  ext K
  have h1 := vanishesBelowDegree_subst_sub (k := K.degree + 1) (m := 1) hG0 (vanishesBelowDegree_one_newtonIterate hE0 hE1 (K.degree + 1)) le_rfl
    (fun i => vanishesBelowDegree_formalInverse_sub_newtonIterate hE0 hE1 K.degree i) (E m)
    (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ) K (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + nonlinearPart E A m := by simp [nonlinearPart]
  rw [hE, subst_linear_add (vanishesBelowDegree_one_newtonIterate hE0 hE1 (K.degree + 1))]
  have hX : X m = ∑ l, A m l • newtonIterate E A B (K.degree + 1 + 1) l +
      subst (newtonIterate E A B (K.degree + 1)) (nonlinearPart E A m) := by
    rw [newtonIterate_succ]
    simp only [newtonStep]
    rw [sum_smul_sum_smul_eq_of_mul_eq_one hAB (fun l' => X l' - subst (newtonIterate E A B (K.degree + 1)) (nonlinearPart E A l')) m]
    ring
  rw [hX, map_add, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) rfl
  rw [coeff_smul, coeff_smul]
  have := vanishesBelowDegree_newtonIterate_sub_succ hE0 hE1 (B := B) K.degree l K (by omega)
  rw [map_sub, sub_eq_zero, show K.degree + 2 = K.degree + 1 + 1 from rfl] at this
  rw [this]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end NewtonIterate

section NewtonIterateBounds

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [NormedField K] [IsUltrametricDist K]

lemma norm_det_le_one (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _) ?_
  rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_apply_le_inv_norm_det (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : σ) :
    ‖M⁻¹ i j‖ ≤ ‖M.det‖⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv,
    Matrix.adjugate_apply]
  refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) ?_
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

variable {E : σ → MvPowerSeries σ K} {A B : Matrix σ σ K}
  (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma norm_coeff_nonlinearPart_le_one (hE : ∀ m I, ‖coeff I (E m)‖ ≤ 1) (m : σ) (I : σ →₀ ℕ) :
    ‖coeff I (nonlinearPart E A m)‖ ≤ 1 := by
  by_cases hI : I.degree < 2
  · rw [vanishesBelowDegree_two_nonlinearPart hE0 hE1 m I hI, norm_zero]; exact zero_le_one
  · have hX : ∀ l, coeff I (X l : MvPowerSeries σ K) = 0 := fun l => by
      rw [coeff_X, if_neg]
      rintro rfl; rw [Finsupp.degree_single] at hI; omega
    simp only [nonlinearPart, map_sub, map_sum, coeff_smul, hX, mul_zero, Finset.sum_const_zero, sub_zero]
    exact hE m I

lemma weightedCoeffBound_newtonIterate {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hE : ∀ m I, ‖coeff I (E m)‖ ≤ 1)
    (hB : ∀ m l, ‖B m l‖ ≤ γ⁻¹) : ∀ k m, WeightedCoeffBound γ γ (newtonIterate E A B k m)
  | 0, m => by simpa [newtonIterate] using weightedCoeffBound_zero (τ := σ) (K := K) (γ := γ) hγ.le
  | k + 1, m => by
    rw [newtonIterate_succ]
    simp only [newtonStep]
    refine weightedCoeffBound_sum hγ.le hγ.le _ _ fun l _ => ?_
    have h1 : WeightedCoeffBound γ (γ ^ 2) (X l - subst (newtonIterate E A B k) (nonlinearPart E A l)) :=
      (weightedCoeffBound_X hγ.le l).sub hγ.le (weightedCoeffBound_subst hγ.le hγ1 (vanishesBelowDegree_one_newtonIterate hE0 hE1 k) (weightedCoeffBound_newtonIterate hγ hγ1 hE hB k)
        (norm_coeff_nonlinearPart_le_one hE0 hE1 hE l) (vanishesBelowDegree_two_nonlinearPart hE0 hE1 l))
    refine (h1.smul (B m l)).mono ?_
    calc ‖B m l‖ * γ ^ 2 ≤ γ⁻¹ * γ ^ 2 := mul_le_mul_of_nonneg_right (hB m l) (by positivity)
      _ = γ := by field_simp

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem exists_subst_inverse_norm_coeff_le (f : σ → MvPowerSeries σ K) (hint : ∀ m I, ‖coeff I (f m)‖ ≤ 1)
    (h0 : ∀ m, constantCoeff (f m) = 0) (hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f ≠ 0) :
    ∃ s : σ → MvPowerSeries σ K, (∀ m, constantCoeff (s m) = 0 ∧ subst s (f m) = X m ∧
      subst f (s m) = X m) ∧
      ∀ m I, ‖coeff I (s m)‖ * ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖ ^ (2 * I.degree) ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖ := by
  let A : Matrix σ σ K := Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)
  have hdet : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f = A.det := rfl
  have hAd : A.det ≠ 0 := hdet ▸ hlin
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hAd)
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hAd)
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (f m) = A m l := fun m l => rfl
  have hAint : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => hint i _
  have hs0 : ∀ m, constantCoeff (formalInverse f A A⁻¹ m) = 0 := fun m =>
    vanishesBelowDegree_one_iff.1 (vanishesBelowDegree_one_formalInverse (B := A⁻¹) h0 hE1 m)
  have hs1 : ∀ m l, coeff (Finsupp.single l 1) (formalInverse f A A⁻¹ m) = A⁻¹ m l := coeff_single_one_formalInverse h0 hE1
  have hleft : ∀ m, subst (formalInverse f A A⁻¹) (f m) = X m := subst_formalInverse h0 hE1 hAB
  have ht : ∀ m, subst (formalInverse (formalInverse f A A⁻¹) A⁻¹ A) (formalInverse f A A⁻¹ m) = X m :=
    subst_formalInverse hs0 hs1 hBA
  have hsub_s : HasSubst (formalInverse f A A⁻¹) := hasSubst_of_vanishesBelowDegree_one fun i => vanishesBelowDegree_one_iff.2 (hs0 i)
  have ht0 : ∀ m, constantCoeff (formalInverse (formalInverse f A A⁻¹) A⁻¹ A m) = 0 := fun m =>
    vanishesBelowDegree_one_iff.1 (vanishesBelowDegree_one_formalInverse (B := A) hs0 hs1 m)
  have hsub_t : HasSubst (formalInverse (formalInverse f A A⁻¹) A⁻¹ A) :=
    hasSubst_of_vanishesBelowDegree_one fun i => vanishesBelowDegree_one_iff.2 (ht0 i)
  have htf : formalInverse (formalInverse f A A⁻¹) A⁻¹ A = f := by
    funext m
    have := subst_comp_subst_apply hsub_s hsub_t (f m)
    rw [hleft m, subst_X hsub_t] at this
    rw [this]
    have hX : (fun i => subst (formalInverse (formalInverse f A A⁻¹) A⁻¹ A) (formalInverse f A A⁻¹ i)) =
        (X : σ → MvPowerSeries σ K) := funext ht
    rw [hX, subst_self]; rfl
  have hγ : 0 < ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖ := norm_pos_iff.2 hlin
  have hγ1 : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖ ≤ 1 := hdet ▸ norm_det_le_one A hAint
  refine ⟨formalInverse f A A⁻¹, fun m => ⟨hs0 m, hleft m, ?_⟩, fun m I => ?_⟩
  · have := ht m
    rwa [htf] at this
  · have hB : ∀ m l, ‖A⁻¹ m l‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖⁻¹ := fun m l => hdet ▸ norm_inv_apply_le_inv_norm_det A hAint m l
    rw [coeff_formalInverse]
    exact weightedCoeffBound_newtonIterate h0 hE1 hγ hγ1 hint hB _ m I

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end NewtonIterateBounds
