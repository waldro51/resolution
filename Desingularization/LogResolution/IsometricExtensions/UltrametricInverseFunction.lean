module

public import Desingularization.LogResolution.IsometricExtensions.WeightedCoeffBound
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Desingularization.CompleteValuedFields.EvalTsum
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels

@[expose] public section

section NewtonIterateBounds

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
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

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

end NewtonIterateBounds

section EvaluationInjectivity

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_multiset_prod_le_pow {ι : Type*} (b : ι → P) {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ ρ)
    (s : Multiset ι) : ‖(s.map b).prod‖ ≤ ρ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (hb i) ih (norm_nonneg _) hρ

lemma norm_multiset_prod_sub_le {ι : Type*} (a b : ι → P) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ ρ) (hab : ∀ i, ‖a i - b i‖ ≤ δ) (s : Multiset ι) :
    ‖(s.map a).prod - (s.map b).prod‖ ≤ ρ ^ (Multiset.card s - 1) * δ := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, norm_zero]; positivity
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, Nat.add_sub_cancel]
    have e : a i * (s.map a).prod - b i * (s.map b).prod =
        a i * ((s.map a).prod - (s.map b).prod) + (a i - b i) * (s.map b).prod := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | h0
      · rw [Multiset.card_eq_zero.1 h0]; simp; positivity
      · calc ‖a i‖ * ‖(s.map a).prod - (s.map b).prod‖ ≤ ρ * (ρ ^ (Multiset.card s - 1) * δ) :=
              mul_le_mul (ha i) ih (norm_nonneg _) hρ
          _ = ρ ^ Multiset.card s * δ := by
              rw [← mul_assoc, ← pow_succ']; congr 2; omega
    · rw [norm_mul, mul_comm]
      exact mul_le_mul (norm_multiset_prod_le_pow b hρ hb s) (hab i) (norm_nonneg _) (pow_nonneg hρ _)

lemma norm_monomialEval_sub_le {σ : Type} {z z' : σ → P} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hz : ∀ i, ‖z i‖ ≤ ρ) (hz' : ∀ i, ‖z' i‖ ≤ ρ) (hd : ∀ i, ‖z i - z' i‖ ≤ δ) (I : σ →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z' I‖ ≤ ρ ^ (I.degree - 1) * δ := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, finsuppProd_pow_eq_toMultiset_prod, finsuppProd_pow_eq_toMultiset_prod, ← card_toMultiset_eq_degree]
  exact norm_multiset_prod_sub_le z z' hρ hδ hz hz' hd _

theorem eq_of_evalTsum_eq_of_jacobianAtOrigin_ne_zero {j : ℕ} [CompleteSpace P] (f : Fin j → MvPowerSeries (Fin j) P)
    (hint : ∀ m I, ‖coeff I (f m)‖ ≤ 1) (h0 : ∀ m, constantCoeff (f m) = 0)
    (hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f ≠ 0) (z z' : Fin j → P) (hz : ‖z‖ < ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖)
    (hz' : ‖z'‖ < ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f‖) (heq : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (f m) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (f m)) : z = z' := by
  let A : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)
  have hdet : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin f = A.det := rfl
  have hAint : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => hint i _
  obtain ⟨γ, hγdef⟩ : ∃ γ, ‖A.det‖ = γ := ⟨_, rfl⟩
  rw [hdet, hγdef] at hz hz'
  have hγ1 : γ ≤ 1 := hγdef ▸ norm_det_le_one A hAint
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, max ‖z‖ ‖z'‖ = ρ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρdef ▸ le_max_of_le_left (norm_nonneg _)
  have hργ : ρ < γ := hρdef ▸ max_lt hz hz'
  have hzρ : ∀ i, ‖z i‖ ≤ ρ := fun i => (norm_le_pi_norm z i).trans (hρdef ▸ le_max_left _ _)
  have hz'ρ : ∀ i, ‖z' i‖ ≤ ρ := fun i => (norm_le_pi_norm z' i).trans (hρdef ▸ le_max_right _ _)
  have hz1 : ∀ i, ‖z i‖ < 1 := fun i => lt_of_le_of_lt (hzρ i) (hργ.trans_le hγ1)
  have hz'1 : ∀ i, ‖z' i‖ < 1 := fun i => lt_of_le_of_lt (hz'ρ i) (hργ.trans_le hγ1)
  obtain ⟨d, hd⟩ : ∃ d, z - z' = d := ⟨_, rfl⟩
  have hdi : ∀ i, d i = z i - z' i := fun i => by rw [← hd, Pi.sub_apply]
  obtain ⟨δ, hδdef⟩ : ∃ δ, ‖d‖ = δ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ norm_nonneg _
  have hdδ : ∀ i, ‖z i - z' i‖ ≤ δ := fun i => by rw [← hdi, ← hδdef]; exact norm_le_pi_norm d i
  have hu : ∀ m, ‖(A.mulVec d) m‖ ≤ ρ * δ := by
    intro m
    have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f m) := ⟨1, hint m⟩
    have hT : HasSum (fun I => coeff I (f m) * (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z' I)) 0 := by
      have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz1 hbdd).hasSum.sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz'1 hbdd).hasSum
      simp only [← mul_sub] at this
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq z (f m), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq z' (f m), heq m, sub_self] at this
      exact this
    have hL : HasSum (fun I => ∑ l, if I = Finsupp.single l 1 then A m l * d l else 0)
        (∑ l, A m l * d l) := hasSum_sum fun l _ => hasSum_ite_eq _ _
    have hmv : (A.mulVec d) m = ∑ l, A m l * d l := rfl
    have hTL := hT.sub hL
    rw [zero_sub] at hTL
    rw [hmv, ← norm_neg, ← hTL.tsum_eq]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hδ0) fun I => ?_
    by_cases h1 : ∃ l, I = Finsupp.single l 1
    · obtain ⟨l, rfl⟩ := h1
      rw [Finset.sum_eq_single l, if_pos rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, pow_one, pow_one, hdi]
      · have : coeff (Finsupp.single l 1) (f m) * (z l - z' l) - A m l * (z l - z' l) = 0 := by
          exact sub_self _
        rw [this, norm_zero]; positivity
      · intro b _ hb; rw [if_neg]; intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
    · push Not at h1
      rw [Finset.sum_eq_zero fun l _ => if_neg (h1 l), sub_zero, norm_mul]
      by_cases h0' : I = 0
      · subst h0'; rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero, zero_mul]; positivity
      have hdeg : 2 ≤ I.degree := by
        have : I.degree ≠ 0 := fun h => h0' ((Finsupp.degree_eq_zero_iff I).1 h)
        by_contra hlt
        obtain ⟨l, hl⟩ := exists_eq_single_of_degree_eq_one I (by omega)
        exact h1 l hl
      calc ‖coeff I (f m)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z' I‖ ≤ 1 * (ρ ^ (I.degree - 1) * δ) :=
            mul_le_mul (hint m I) (norm_monomialEval_sub_le hρ0 hδ0 hzρ hz'ρ hdδ I) (norm_nonneg _)
              zero_le_one
        _ ≤ ρ * δ := by
            rw [one_mul]
            refine mul_le_mul_of_nonneg_right ?_ hδ0
            calc ρ ^ (I.degree - 1) ≤ ρ ^ 1 :=
                  pow_le_pow_of_le_one hρ0 (hργ.le.trans hγ1) (by omega)
              _ = ρ := pow_one ρ
  by_contra hne
  have hδpos : 0 < δ := hδdef ▸ norm_pos_iff.2 (hd ▸ sub_ne_zero.2 hne)
  have hγ0 : 0 < γ := hρ0.trans_lt hργ
  have hAd : A.det ≠ 0 := hdet ▸ hlin
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hAd)
  have hdk : ∀ k, ‖d k‖ ≤ γ⁻¹ * (ρ * δ) := by
    intro k
    have : d k = (A⁻¹.mulVec (A.mulVec d)) k := by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    rw [this, Matrix.mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hγdef ▸ norm_inv_apply_le_inv_norm_det A hAint k l) (hu l) (norm_nonneg _) (by positivity)
  have h1 : ‖d‖ ≤ γ⁻¹ * (ρ * δ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 hdk
  rw [hδdef] at h1
  have h2 : γ⁻¹ * (ρ * δ) < δ := by
    rw [inv_mul_lt_iff₀ hγ0]; exact mul_lt_mul_of_pos_right hργ hδpos
  exact lt_irrefl _ (h1.trans_lt h2)

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end EvaluationInjectivity

section MonomialPowExpansionOfInjective

section SupportLeWithCoeffOne

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {σ : Type} {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

lemma coeff_pow_char_pow_eq_zero (a : ℕ) (g : MvPowerSeries σ R) (K : σ →₀ ℕ) (i : σ)
    (hi0 : 0 < K i) (hiq : K i < p ^ a) : coeff K (g ^ p ^ a) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : ExpChar R p := ExpChar.prime Fact.out
  rw [← map_iterateFrobenius_expand p hp g a, coeff_map,
    coeff_expand_of_not_dvd (p ^ a) (pow_ne_zero a hp) g (i := i), map_zero]
  intro h
  exact absurd (Nat.le_of_dvd hi0 h) (not_le.2 hiq)

lemma coeff_mul_pow_char_pow (a : ℕ) (A g : MvPowerSeries σ R) (K : σ →₀ ℕ)
    (hK : ∀ m, K m < p ^ a) : coeff K (A * g ^ p ^ a) = coeff K A * constantCoeff g ^ p ^ a := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (K, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨K1, K2⟩ hx hne
    have hx' : K1 + K2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h2 : K2 = 0
    · subst h2
      rw [add_zero] at hx'
      exact absurd (by rw [hx']) hne
    · obtain ⟨i, hi⟩ : ∃ i, K2 i ≠ 0 := by
        by_contra h
        push Not at h
        exact h2 (Finsupp.ext h)
      have hle : K2 i ≤ K i := by rw [← hx', Finsupp.add_apply]; omega
      rw [coeff_pow_char_pow_eq_zero p a g K2 i (Nat.pos_of_ne_zero hi) (lt_of_le_of_lt hle (hK i)),
        mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero K)) h

end

section
variable {σ : Type} {R : Type u} [CommRing R]

def SupportLeWithCoeffOne (g : MvPowerSeries σ R) (I : σ →₀ ℕ) : Prop :=
  (∀ K, coeff K g ≠ 0 → K ≤ I) ∧ coeff I g = 1

lemma supportLeWithCoeffOne_one : SupportLeWithCoeffOne (1 : MvPowerSeries σ R) 0 := by
  classical
  refine ⟨fun K hK => ?_, by simp⟩
  rw [coeff_one] at hK
  split_ifs at hK with h
  · rw [h]
  · exact absurd rfl hK

lemma SupportLeWithCoeffOne.mul {g h : MvPowerSeries σ R} {I I' : σ →₀ ℕ} (hg : SupportLeWithCoeffOne g I) (hh : SupportLeWithCoeffOne h I') :
    SupportLeWithCoeffOne (g * h) (I + I') := by
  classical
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [coeff_mul] at hK
    obtain ⟨⟨K1, K2⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
    have hx' : K1 + K2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← hx']
    exact add_le_add (hg.1 K1 (left_ne_zero_of_mul hne)) (hh.1 K2 (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (I, I')]
    · rw [hg.2, hh.2, one_mul]
    · rintro ⟨K1, K2⟩ hx hne
      have hx' : K1 + K2 = I + I' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_contra h0
      have h1 := hg.1 K1 (left_ne_zero_of_mul h0)
      have h2 := hh.1 K2 (right_ne_zero_of_mul h0)
      apply hne
      have e1 : K1 = I := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 : K1 i + K2 i = I i + I' i := by
          rw [← Finsupp.add_apply, hx', Finsupp.add_apply]
        omega
      have e2 : K2 = I' := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 : K1 i + K2 i = I i + I' i := by
          rw [← Finsupp.add_apply, hx', Finsupp.add_apply]
        omega
      rw [e1, e2]
    · intro h
      simp at h

lemma SupportLeWithCoeffOne.pow {g : MvPowerSeries σ R} {I : σ →₀ ℕ} (hg : SupportLeWithCoeffOne g I) (n : ℕ) : SupportLeWithCoeffOne (g ^ n) (n • I) := by
  induction n with
  | zero => simpa using supportLeWithCoeffOne_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hg

lemma supportLeWithCoeffOne_C_add_X [Nontrivial R] (c : R) (m : σ) : SupportLeWithCoeffOne (C c + X m : MvPowerSeries σ R) (Finsupp.single m 1) := by
  classical
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [map_add, coeff_C, coeff_X] at hK
    by_cases h0 : K = 0
    · rw [h0]; exact zero_le
    · rw [if_neg h0, zero_add] at hK
      split_ifs at hK with h1
      · rw [h1]
      · exact absurd rfl hK
  · rw [map_add, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), if_pos rfl,
      zero_add]

lemma supportLeWithCoeffOne_prod_C_add_X_pow [Nontrivial R] (c : σ → R) (e : σ → ℕ) (s : Finset σ) :
    SupportLeWithCoeffOne (∏ m ∈ s, (C (c m) + X m : MvPowerSeries σ R) ^ e m)
      (∑ m ∈ s, e m • Finsupp.single m 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportLeWithCoeffOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((supportLeWithCoeffOne_C_add_X (c a) a).pow (e a)).mul ih

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end SupportLeWithCoeffOne

section UnitriangularSystem

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j q : ℕ}

noncomputable def boxIndexToFinsupp (I : Fin j → Fin q) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma boxIndexToFinsupp_apply (I : Fin j → Fin q) (m : Fin j) : boxIndexToFinsupp I m = I m := by simp [boxIndexToFinsupp]

lemma sum_smul_single_eq_boxIndexToFinsupp (I : Fin j → Fin q) : ∑ m, (I m : ℕ) • Finsupp.single m 1 = boxIndexToFinsupp I := by
  ext i; simp [boxIndexToFinsupp_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]

def boxIndexMeasure (I : Fin j → Fin q) : ℕ := ∑ m, (q - (I m : ℕ))

lemma boxIndexMeasure_lt_of_le_of_ne {I I' : Fin j → Fin q} (hle : ∀ m, (I m : ℕ) ≤ I' m) (hne : I' ≠ I) : boxIndexMeasure I' < boxIndexMeasure I := by
  obtain ⟨m, hm⟩ : ∃ m, I' m ≠ I m := by
    by_contra h; push Not at h; exact hne (funext h)
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
  · have := hle i; omega
  · have h1 := hle m; have h2 : (I' m : ℕ) ≠ I m := fun h => hm (Fin.ext h)
    have h3 := (I' m).isLt; omega

end

section
variable {j q : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_le_of_unitriangular_system (c : (Fin j → Fin q) → (Fin j → Fin q) → H)
    (hc0 : ∀ I J, c I J ≠ 0 → ∀ m, (J m : ℕ) ≤ I m) (hc1 : ∀ I, c I I = 1)
    (hcn : ∀ I J, ‖c I J‖ ≤ 1) (w : (Fin j → Fin q) → H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ J, ‖∑ I, c I J * w I‖ ≤ B) : ∀ I, ‖w I‖ ≤ B := by
  classical
  suffices ∀ n, ∀ I, boxIndexMeasure I = n → ‖w I‖ ≤ B from fun I => this _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hI
    have hsplit : ∑ I', c I' I * w I' = w I + ∑ I' ∈ Finset.univ.erase I, c I' I * w I' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I), hc1, one_mul]
    have hw : w I = ∑ I', c I' I * w I' - ∑ I' ∈ Finset.univ.erase I, c I' I * w I' := by
      rw [hsplit]; ring
    rw [hw, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h I) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun I' hI' => ?_
    by_cases h0 : c I' I = 0
    · rw [h0, zero_mul, norm_zero]; exact hB
    · rw [norm_mul]
      have hlt : boxIndexMeasure I' < n := hI ▸ boxIndexMeasure_lt_of_le_of_ne (hc0 I' I h0) (Finset.ne_of_mem_erase hI')
      calc ‖c I' I‖ * ‖w I'‖ ≤ 1 * B := mul_le_mul (hcn I' I) (ih _ hlt I' rfl) (norm_nonneg _)
            zero_le_one
        _ = B := one_mul B

end

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]
  (f : Fin j → H) (φ : H →+* MvPowerSeries (Fin j) H)

lemma weightedCoeffBound_C {c : H} (hc : ‖c‖ ≤ 1) : WeightedCoeffBound 1 1 (C c : MvPowerSeries (Fin j) H) := fun K => by
  classical
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma weightedCoeffBound_prod {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries (Fin j) H)
    (hg : ∀ i ∈ s, WeightedCoeffBound 1 1 (g i)) : WeightedCoeffBound 1 1 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weightedCoeffBound_one : WeightedCoeffBound (1 : ℝ) 1 (1 : MvPowerSeries (Fin j) H))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).mul zero_le_one
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)) zero_le_one zero_le_one

variable (hφf : ∀ m, φ (f m) = C (f m) + X m)
include hφf

lemma map_monomial_eq_prod_C_add_X_pow {q : ℕ} (I : Fin j → Fin q) :
    φ (∏ m, f m ^ (I m : ℕ)) = ∏ m, (C (f m) + X m : MvPowerSeries (Fin j) H) ^ (I m : ℕ) := by
  rw [map_prod]; simp only [map_pow, hφf]

lemma supportLeWithCoeffOne_map_monomial {q : ℕ} (I : Fin j → Fin q) : SupportLeWithCoeffOne (φ (∏ m, f m ^ (I m : ℕ))) (boxIndexToFinsupp I) := by
  rw [map_monomial_eq_prod_C_add_X_pow f φ hφf, ← sum_smul_single_eq_boxIndexToFinsupp]
  exact supportLeWithCoeffOne_prod_C_add_X_pow (fun m => f m) (fun m => (I m : ℕ)) Finset.univ

lemma norm_coeff_map_monomial_le_one (hf : ∀ m, ‖f m‖ ≤ 1) {q : ℕ} (I : Fin j → Fin q) (J : Fin j →₀ ℕ) :
    ‖coeff J (φ (∏ m, f m ^ (I m : ℕ)))‖ ≤ 1 := by
  rw [map_monomial_eq_prod_C_add_X_pow f φ hφf]
  have hl : ∀ m, WeightedCoeffBound 1 1 (C (f m) + X m : MvPowerSeries (Fin j) H) := fun m =>
    (weightedCoeffBound_C (hf m)).add zero_le_one ((weightedCoeffBound_X zero_le_one m).mono (by norm_num))
  have hp : ∀ m (n : ℕ), WeightedCoeffBound 1 1 ((C (f m) + X m : MvPowerSeries (Fin j) H) ^ n) := by
    intro m n
    simpa using weightedCoeffBound_prod (Finset.range n) (fun _ => (C (f m) + X m : MvPowerSeries (Fin j) H))
      (fun _ _ => hl m)
  have := weightedCoeffBound_prod Finset.univ _ (fun m _ => hp m (I m : ℕ)) J
  simpa using this

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end UnitriangularSystem

section MonomialPowExpansion

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H] (p : ℕ) [Fact p.Prime] [CharP H p]
  (f : Fin j → H) (φ : H →+* MvPowerSeries (Fin j) H)
  (hφ0 : ∀ x, constantCoeff (φ x) = x) (hφf : ∀ m, φ (f m) = C (f m) + X m)
include hφ0

lemma coeff_map_sum_monomial_mul_pow (a : ℕ) (z : (Fin j → Fin (p ^ a)) → H) (J : Fin j → Fin (p ^ a)) :
    coeff (boxIndexToFinsupp J) (φ (∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a)) =
      ∑ I, coeff (boxIndexToFinsupp J) (φ (∏ m, f m ^ (I m : ℕ))) * z I ^ p ^ a := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_pow, coeff_mul_pow_char_pow p a _ _ _ (fun m => by rw [boxIndexToFinsupp_apply]; exact (J m).isLt),
    hφ0]

include hφf

lemma norm_pow_coeff_le_of_eq_sum_monomial_mul_pow {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hf : ∀ m, ‖f m‖ ≤ 1)
    (hφν : ∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) (a : ℕ) (x : H)
    (z : (Fin j → Fin (p ^ a)) → H) (hx : x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a) :
    ∀ I, ‖z I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ := by
  have hB : 0 ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ := by positivity
  intro I
  rw [← norm_pow]
  refine norm_le_of_unitriangular_system (fun I J => coeff (boxIndexToFinsupp J) (φ (∏ m, f m ^ (I m : ℕ))))
    (fun I J h m => ?_) (fun I => (supportLeWithCoeffOne_map_monomial f φ hφf I).2)
    (fun I J => norm_coeff_map_monomial_le_one f φ hφf hf I _) (fun I => z I ^ p ^ a) hB (fun J => ?_) I
  · have := (supportLeWithCoeffOne_map_monomial f φ hφf I).1 _ h m
    rwa [boxIndexToFinsupp_apply, boxIndexToFinsupp_apply] at this
  · rw [← coeff_map_sum_monomial_mul_pow p f φ hφ0, ← hx]
    have h1 := hφν x (boxIndexToFinsupp J)
    have hd : (boxIndexToFinsupp J).degree ≤ j * p ^ a := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ m, boxIndexToFinsupp J m ≤ ∑ _m : Fin j, p ^ a :=
            Finset.sum_le_sum fun m _ => by rw [boxIndexToFinsupp_apply]; exact (J m).isLt.le
        _ = j * p ^ a := by simp
    have hνd : 0 < ν ^ (boxIndexToFinsupp J).degree := pow_pos hν0 _
    calc ‖coeff (boxIndexToFinsupp J) (φ x)‖ ≤ ‖x‖ / ν ^ (boxIndexToFinsupp J).degree := by rw [le_div_iff₀ hνd]; exact h1
      _ = ν⁻¹ ^ (boxIndexToFinsupp J).degree * ‖x‖ := by rw [inv_pow, div_eq_inv_mul]
      _ ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_inv₀ hν0 |>.2 hν1) hd)
            (norm_nonneg _)

lemma eq_of_sum_monomial_mul_pow_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hf : ∀ m, ‖f m‖ ≤ 1)
    (hφν : ∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) (a : ℕ)
    (z z' : (Fin j → Fin (p ^ a)) → H)
    (h : ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z' I ^ p ^ a) :
    z = z' := by
  have h0 : (0 : H) = ∑ I, (∏ m, f m ^ (I m : ℕ)) * (z I - z' I) ^ p ^ a := by
    simp only [sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  funext I
  have := norm_pow_coeff_le_of_eq_sum_monomial_mul_pow p f φ hφ0 hφf hν0 hν1 hf hφν a 0 (fun I => z I - z' I) h0 I
  rw [norm_zero, mul_zero] at this
  have h2 : ‖z I - z' I‖ ^ p ^ a = 0 := le_antisymm this (by positivity)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero a
    (Fact.out : p.Prime).ne_zero) |>.1 h2))

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end MonomialPowExpansion

section BoxPowSuccEquiv

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [Field H] (p : ℕ)

def digitPowSuccEquiv (a : ℕ) : Fin (p ^ a) × Fin p ≃ Fin (p ^ (a + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ p a).symm)

lemma digitPowSuccEquiv_val (a : ℕ) (x : Fin (p ^ a) × Fin p) : (digitPowSuccEquiv p a x : ℕ) = x.2 + p * x.1 := by
  simp [digitPowSuccEquiv, finProdFinEquiv]

def boxPowSuccEquiv (a : ℕ) : (Fin j → Fin (p ^ a)) × (Fin j → Fin p) ≃ (Fin j → Fin (p ^ (a + 1))) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => digitPowSuccEquiv p a)

lemma boxPowSuccEquiv_apply (a : ℕ) (e : Fin j → Fin (p ^ a)) (i : Fin j → Fin p) (m : Fin j) :
    (boxPowSuccEquiv p a (e, i) m : ℕ) = i m + p * e m := by
  simp [boxPowSuccEquiv, digitPowSuccEquiv_val]

variable [Fact p.Prime] [CharP H p] (y : Fin j → H)

theorem exists_sum_monomial_mul_pow_pow_of_exists_sum_pow (hy : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p)
    (a : ℕ) : ∀ x : H, ∃ c : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p ^ a := by
  induction a with
  | zero =>
    intro x
    refine ⟨fun _ => x, ?_⟩
    have h0 : 0 < p ^ 0 := by rw [pow_zero]; exact Nat.one_pos
    have hu : ∀ I : Fin j → Fin (p ^ 0), I = fun _ => ⟨0, h0⟩ := fun I => funext fun m =>
      Fin.ext (by
        have h1 : (I m : ℕ) < 1 := by simpa using (I m).isLt
        show (I m : ℕ) = 0; omega)
    rw [Finset.sum_eq_single (fun _ => ⟨0, h0⟩)]
    · simp
    · intro b _ hb; exact absurd (hu b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ a ih =>
    intro x
    obtain ⟨c, hc⟩ := hy x
    choose d hd using fun I => ih (c I)
    refine ⟨fun E => d ((boxPowSuccEquiv p a).symm E).2 ((boxPowSuccEquiv p a).symm E).1, ?_⟩
    rw [← Equiv.sum_comp (boxPowSuccEquiv p a), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [hc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hd I, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_succ, ← mul_assoc]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [boxPowSuccEquiv_apply, ← pow_mul, ← pow_add, mul_comm p]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end BoxPowSuccEquiv

section MonomialPowExpansionOfInjective

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [Field H] (p : ℕ) [Fact p.Prime] [CharP H p] (f y : Fin j → H)

theorem exists_eq_sum_monomial_mul_pow_of_injective (hy : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p)
    (a : ℕ) (hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0) (x : H) :
    ∃ z : (Fin j → Fin (p ^ a)) → H, x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a := by
  classical
  let K : Subfield H := (iterateFrobenius H p a).fieldRange
  have hK : ∀ k : K, ∃ z : H, z ^ p ^ a = k := fun k => by
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 k.2
    exact ⟨z, by rw [← hz, iterateFrobenius_def]⟩
  have hKmem : ∀ z : H, z ^ p ^ a ∈ K := fun z =>
    RingHom.mem_fieldRange.2 ⟨z, by rw [iterateFrobenius_def]⟩
  let v : (Fin j → Fin (p ^ a)) → H := fun I => ∏ m, f m ^ (I m : ℕ)
  let w : (Fin j → Fin (p ^ a)) → H := fun I => ∏ m, y m ^ (I m : ℕ)
  have hsmul : ∀ (k : K) (h : H), k • h = (k : H) * h := fun k h => rfl
  have hw : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨c, hc⟩ := exists_sum_monomial_mul_pow_pow_of_exists_sum_pow p y hy a x
    rw [hc]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : w I * c I ^ p ^ a = (⟨c I ^ p ^ a, hKmem _⟩ : K) • w I := by rw [hsmul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    choose z hz using fun I => hK (g I)
    have h0 : ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hsmul, hz, mul_comm]
    have hzI := congrFun (hind z h0) I
    apply Subtype.ext
    rw [← hz I, hzI, Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero)]
    rfl
  have hfin : Module.Finite K H := ⟨Submodule.fg_def.2 ⟨_, Set.finite_range w, hw⟩⟩
  have hle : Module.finrank K H ≤ Fintype.card (Fin j → Fin (p ^ a)) := by
    have := finrank_range_le_card (R := K) w
    rwa [Set.finrank, hw, finrank_top] at this
  have hge := hv.fintype_card_le_finrank
  have hspan := hv.span_eq_top_of_card_eq_finrank' (le_antisymm hge hle)
  have hx : x ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  choose z hz using fun I => hK (g I)
  refine ⟨z, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hsmul, ← hz I, mul_comm]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end MonomialPowExpansionOfInjective

end MonomialPowExpansionOfInjective

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem ultrametricInverseFunction : UltrametricInverseFunction.{u} := by
  intro j E _ _ _ f hf hlin
  refine ⟨NewtonFormalInverse.exists_subst_inverse_norm_coeff_le f (fun m => (hf m).1) (fun m => (hf m).2) hlin, ?_⟩
  intro z z' hz hz' heq
  exact NewtonFormalInverse.eq_of_evalTsum_eq_of_jacobianAtOrigin_ne_zero f (fun m => (hf m).1) (fun m => (hf m).2) hlin z z' hz hz' heq

theorem almostOrthonormalPBasisOfTaylorBound (p : ℕ) [Fact p.Prime] : AlmostOrthonormalPBasisOfTaylorBound.{u} p := by
  intro H _ _ _ j a f y φ ν hν0 hν1 hf hy hφ0 hφf hφν x
  have hy' : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p := by
    intro x
    obtain ⟨c, hc⟩ := hy x
    exact ⟨c, hc⟩
  have hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0 := by
    intro z hz
    apply NewtonFormalInverse.eq_of_sum_monomial_mul_pow_eq p f φ hφ0 hφf hν0 hν1 hf hφν a z 0
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero), mul_zero]
  obtain ⟨z, hz⟩ := NewtonFormalInverse.exists_eq_sum_monomial_mul_pow_of_injective p f y hy' a hind x
  refine ⟨z, ⟨hz, NewtonFormalInverse.norm_pow_coeff_le_of_eq_sum_monomial_mul_pow p f φ hφ0 hφf hν0 hν1 hf hφν a x z hz⟩, ?_⟩
  intro z' hz'
  exact NewtonFormalInverse.eq_of_sum_monomial_mul_pow_eq p f φ hφ0 hφf hν0 hν1 hf hφν a z' z (hz'.1.symm.trans hz)

end Desingularization.LogResolution.FiberSystems
