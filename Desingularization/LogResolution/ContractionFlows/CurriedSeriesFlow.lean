module

public import Desingularization.LogResolution.ContractionFlows.CoordinateLineSubstitution
public import Desingularization.CompleteValuedFields.SubstApproxCoeffBound

@[expose] public section

section ScaledTaylorSystem

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open MvPowerSeries

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}
  (T : E →+* MvPowerSeries (Fin n) E) (bv : Fin n → E)

noncomputable def taylorSystem (m : Fin n) : MvPowerSeries (Fin n) E := T (bv m) - C (bv m)

noncomputable def linearPartMatrix : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun m l => coeff (Finsupp.single l 1) (T (bv m))

noncomputable def scaledSystem (κ : E) (m : Fin n) : MvPowerSeries (Fin n) E := C κ⁻¹ * taylorSystem T bv m

variable {T bv}

lemma constantCoeff_scaledSystem (hT : ∀ x, constantCoeff (T x) = x) (κ : E) (m : Fin n) :
    constantCoeff (scaledSystem T bv κ m) = 0 := by
  simp [scaledSystem, taylorSystem, hT]

lemma coeff_scaledSystem (κ : E) (m : Fin n) (K : Fin n →₀ ℕ) (hK : K ≠ 0) :
    coeff K (scaledSystem T bv κ m) = κ⁻¹ * coeff K (T (bv m)) := by
  rw [scaledSystem, coeff_C_mul, taylorSystem, map_sub, coeff_C, if_neg hK, sub_zero]

lemma coeff_single_one_scaledSystem (κ : E) (m l : Fin n) :
    coeff (Finsupp.single l 1) (scaledSystem T bv κ m) = (κ⁻¹ • linearPartMatrix T bv) m l := by
  rw [coeff_scaledSystem κ m _ (by simp), Matrix.smul_apply, linearPartMatrix, Matrix.of_apply, smul_eq_mul]

lemma apply_eq_C_add_C_mul_scaledSystem (κ : E) (hκ : κ ≠ 0) (m : Fin n) : T (bv m) = C (bv m) + C κ * scaledSystem T bv κ m := by
  rw [scaledSystem, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, taylorSystem]; ring

theorem exists_subst_inverse_scaledSystem (hT : ∀ x, constantCoeff (T x) = x) (hdet : (linearPartMatrix T bv).det ≠ 0) (κ : E) (hκ : κ ≠ 0) :
    ∃ D : Fin n → MvPowerSeries (Fin n) E, (∀ i, constantCoeff (D i) = 0) ∧
      (∀ i l, coeff (Finsupp.single l 1) (D i) = (κ • (linearPartMatrix T bv)⁻¹) i l) ∧
      (∀ m, subst D (scaledSystem T bv κ m) = X m) ∧ (∀ i, subst (scaledSystem T bv κ) (D i) = X i) := by
  classical
  set A := linearPartMatrix T bv
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  have hA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
  have h1 : (κ⁻¹ • A) * (κ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have h2 : (κ • A⁻¹) * (κ⁻¹ • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA', smul_smul, mul_inv_cancel₀ hκ, one_smul]
  obtain ⟨D, hD0, hD1, hDE⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one (scaledSystem T bv κ) (κ⁻¹ • A) (κ • A⁻¹)
    (constantCoeff_scaledSystem hT κ) (coeff_single_one_scaledSystem κ) h1
  obtain ⟨H, hH0, _, hHD⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one D (κ • A⁻¹) (κ⁻¹ • A) hD0 hD1 h2
  have hsD := hasSubst_of_constantCoeff_zero hD0
  have hsH := hasSubst_of_constantCoeff_zero hH0
  have hEH : scaledSystem T bv κ = H := by
    funext m
    have := subst_comp_subst_apply hsD hsH (scaledSystem T bv κ m)
    rw [hDE m, MvPowerSeries.subst_X hsH, funext hHD, subst_X] at this
    exact this.symm
  refine ⟨D, hD0, hD1, hDE, fun i => ?_⟩
  rw [hEH]; exact hHD i

theorem exists_norm_coeff_le_pow_degree_of_subst_scaledSystem {p : ℕ} [Fact p.Prime] [CharP E p]
    (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (κ : E)
    (D : Fin n → MvPowerSeries (Fin n) E) (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hT : ∀ x, constantCoeff (T x) = x)
    (hDl : ∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1) (hDE : ∀ m, subst D (scaledSystem T bv κ m) = X m) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i K, ‖coeff K (D i)‖ ≤ M ^ K.degree := by
  classical
  set β : ℝ := 1 + ‖κ‖⁻¹ * ∑ m, ‖bv m‖ with hβ
  have hβ1 : 1 ≤ β := by
    have : 0 ≤ ‖κ‖⁻¹ * ∑ m, ‖bv m‖ := mul_nonneg (inv_nonneg.2 (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  have hF : ∀ m (J : Fin n →₀ ℕ), J ≠ 0 → ‖coeff J (scaledSystem T bv κ m)‖ ≤ β ^ J.degree := by
    intro m J hJ
    rw [coeff_scaledSystem κ m J hJ, norm_mul, norm_inv]
    have hdeg : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    calc ‖κ‖⁻¹ * ‖coeff J (T (bv m))‖ ≤ ‖κ‖⁻¹ * ∑ m, ‖bv m‖ :=
          mul_le_mul_of_nonneg_left ((hTle _ _).trans
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)))
            (inv_nonneg.2 (norm_nonneg _))
      _ ≤ β := by linarith
      _ ≤ β ^ J.degree := le_self_pow₀ hβ1 hdeg
  refine ⟨β ^ 2, one_le_pow₀ hβ1, fun i K => ?_⟩
  have hb := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_coeff_inverse_le_of_coeffEqOnBox_subst (p := p) (N := K.degree + 1) (by omega) (scaledSystem T bv κ) D (constantCoeff_scaledSystem hT κ) hD0
    hβ1 hF hDl (fun m => by rw [hDE m]; exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.refl _ _ _) K
    (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isInBox_degree_add_one p (Fact.out : p.Prime).two_le K) i
  have h2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ1
  calc ‖coeff K (D i)‖ ≤ ‖coeff K (D i)‖ * β ^ 2 := le_mul_of_one_le_right (norm_nonneg _) h2
    _ ≤ (β ^ 2) ^ K.degree := hb

end

section

theorem exists_convergence_radius {ι : Type*} (δ : ι → ℕ → ℝ) (hδ0 : ∀ i d, 0 ≤ δ i d) (M : ℝ) (hM : 1 ≤ M)
    (hb : ∀ i d, δ i d ≤ M ^ d) (i₁ : ι) (h1 : 0 < δ i₁ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i d, 0 < d → δ i d * ρ ^ d ≤ 1) ∧
      ∀ r : ℝ, 1 < r → ∃ i d, 0 < d ∧ 1 < δ i d * (ρ * r) ^ d := by
  set Rad : Set ℝ := {r | 0 ≤ r ∧ ∀ i d, 0 < d → δ i d * r ^ d ≤ 1} with hRad
  have hM0 : 0 < M := by linarith
  have hmem : M⁻¹ ∈ Rad := ⟨inv_nonneg.2 hM0.le, fun i d _ => by
    calc δ i d * M⁻¹ ^ d ≤ M ^ d * M⁻¹ ^ d :=
          mul_le_mul_of_nonneg_right (hb i d) (pow_nonneg (inv_nonneg.2 hM0.le) _)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hM0.ne', one_pow]⟩
  have hbdd : BddAbove Rad := ⟨(δ i₁ 1)⁻¹, fun r hr => by
    have := hr.2 i₁ 1 one_pos
    rw [pow_one] at this
    rw [← one_div, le_div_iff₀ h1]
    linarith [mul_comm r (δ i₁ 1)]⟩
  have hne : Rad.Nonempty := ⟨_, hmem⟩
  set ρ := sSup Rad
  have hρpos : 0 < ρ := lt_of_lt_of_le (inv_pos.2 hM0) (le_csSup hbdd hmem)
  refine ⟨ρ, hρpos, fun i d hd => ?_, fun r hr => ?_⟩
  · have hc : Filter.Tendsto (fun r : ℝ => δ i d * r ^ d) (nhdsWithin ρ (Set.Iio ρ))
        (nhds (δ i d * ρ ^ d)) :=
      ((continuous_const.mul (continuous_pow d)).tendsto ρ).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hρpos] with r hr
    obtain ⟨r', hr', hrr'⟩ := exists_lt_of_lt_csSup hne hr.2
    calc δ i d * r ^ d ≤ δ i d * r' ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hrr'.le d) (hδ0 i d)
      _ ≤ 1 := hr'.2 i d hd
  · have hnot : ρ * r ∉ Rad := fun h => by
      have := le_csSup hbdd h
      nlinarith
    simp only [hRad, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    obtain ⟨i, d, hd, h⟩ := hnot (by positivity)
    exact ⟨i, d, hd, h⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

end ScaledTaylorSystem

section FlowMap

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open MvPowerSeries

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}

noncomputable def flowMap (T : E →+* MvPowerSeries (Fin n) E) (z : Fin n → PowerSeries E)
    (hz : ∀ i, constantCoeff (z i) = 0) : E →+* PowerSeries E :=
  ((substAlgHom (hasSubst_of_constantCoeff_zero hz)).toRingHom).comp T

lemma flowMap_apply (T : E →+* MvPowerSeries (Fin n) E) (z : Fin n → PowerSeries E)
    (hz : ∀ i, constantCoeff (z i) = 0) (x : E) : flowMap T z hz x = subst z (T x) := by
  simp [flowMap]

theorem exists_inverse_scaledSystem_convergent_radius {p : ℕ} [Fact p.Prime] [CharP E p] (T : E →+* MvPowerSeries (Fin n) E)
    (hT0 : ∀ x, constantCoeff (T x) = x) (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (bv : Fin n → E) (hdet : (linearPartMatrix T bv).det ≠ 0) (i₀ : Fin n) (S : Set E)
    (hS : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S, ‖x‖ = r) :
    ∃ (lam κ c : E) (D : Fin n → MvPowerSeries (Fin n) E),
      lam ∈ S ∧ lam ≠ 0 ∧ κ ≠ 0 ∧ κ * c = lam ∧ (∀ i, constantCoeff (D i) = 0) ∧
      (∀ m, subst D (scaledSystem T bv κ m) = X m) ∧ (∀ i, subst (scaledSystem T bv κ) (D i) = X i) ∧
      (∀ i d, 0 < d → ‖coeff (Finsupp.single i₀ d) (D i)‖ * ‖c‖ ^ d ≤ 1) ∧
      (∀ r : ℝ, 1 < r → ∃ i d, 0 < d ∧ 1 < ‖coeff (Finsupp.single i₀ d) (D i)‖ * (‖c‖ * r) ^ d) := by
  classical
  set A := linearPartMatrix T bv with hAdef
  set Bm : ℝ := ∑ i, ∑ l, ‖A⁻¹ i l‖ with hBm
  have hBm0 : 0 ≤ Bm := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨κ, -, hκn⟩ := hS (1 + Bm)⁻¹ (by positivity)
  have hκ : κ ≠ 0 := fun h => by
    rw [h, norm_zero] at hκn
    exact (by positivity : (0:ℝ) < (1 + Bm)⁻¹).ne hκn
  obtain ⟨D, hD0, hD1, hDE, hED⟩ := exists_subst_inverse_scaledSystem hT0 hdet κ hκ
  have hDl : ∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1 := by
    intro i l
    rw [hD1, Matrix.smul_apply, smul_eq_mul, norm_mul, hκn]
    have hle : ‖A⁻¹ i l‖ ≤ Bm :=
      (Finset.single_le_sum (f := fun l => ‖A⁻¹ i l‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun i => ∑ l, ‖A⁻¹ i l‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨M, hM, hMb⟩ := exists_norm_coeff_le_pow_degree_of_subst_scaledSystem (p := p) hTle κ D hD0 hT0 hDl hDE
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, A⁻¹ i₁ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have := congrFun (congrFun hA i₀) i₀
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by rw [h k, mul_zero]),
      Matrix.one_apply_eq] at this
    exact zero_ne_one this
  set δ : Fin n → ℕ → ℝ := fun i d => ‖coeff (Finsupp.single i₀ d) (D i)‖
  have h1 : 0 < δ i₁ 1 := by
    simp only [δ]
    rw [hD1, Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_pos (norm_pos_iff.2 hκ) (norm_pos_iff.2 hi₁)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_convergence_radius δ (fun _ _ => norm_nonneg _) M hM
    (fun i d => by simpa [δ, Finsupp.degree_single] using hMb i (Finsupp.single i₀ d)) i₁ h1
  obtain ⟨lam, hlS, hlam⟩ := hS (ρ * ‖κ‖) (by positivity)
  have hlam0 : lam ≠ 0 := fun h => by
    rw [h, norm_zero] at hlam
    exact (mul_pos hρ (norm_pos_iff.2 hκ)).ne hlam
  have hc : ‖lam * κ⁻¹‖ = ρ := by
    rw [norm_mul, norm_inv, hlam, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hκ), mul_one]
  refine ⟨lam, κ, lam * κ⁻¹, D, hlS, hlam0, hκ, by field_simp, hD0, hDE, hED,
    fun i d hd => ?_, fun r hr => ?_⟩
  · rw [hc]; exact hρ1 i d hd
  · rw [hc]; exact hρ2 r hr

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}
  {T : E →+* MvPowerSeries (Fin n) E} (hT0 : ∀ x, constantCoeff (T x) = x)

lemma constantCoeff_subst_axisLine {i₀ : Fin n} (c : E) {D : Fin n → MvPowerSeries (Fin n) E}
    (hD0 : ∀ i, constantCoeff (D i) = 0) (i : Fin n) :
    constantCoeff (subst (axisLine i₀ c) (D i)) = 0 := by
  rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_axisLine i₀ c), hD0]

include hT0 in
lemma coeff_zero_flowMap (z : Fin n → PowerSeries E) (hz : ∀ i, constantCoeff (z i) = 0) (x : E) :
    PowerSeries.coeff 0 (flowMap T z hz x) = x := by
  show coeff (Finsupp.single () 0) _ = _
  rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, flowMap_apply,
    constantCoeff_subst_of_constantCoeff_eq_zero hz, hT0]

lemma norm_coeff_flowMap_le (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (z : Fin n → PowerSeries E)
    (hz : ∀ i, constantCoeff (z i) = 0) (hz1 : ∀ i d, ‖PowerSeries.coeff d (z i)‖ ≤ 1) (x : E)
    (m : ℕ) :
    ‖PowerSeries.coeff m (flowMap T z hz x)‖ ≤ ‖x‖ := by
  rw [flowMap_apply]
  exact norm_coeff_subst_le hz (fun s e => by rw [Finsupp.unique_single e]; exact hz1 s _) (T x)
    (norm_nonneg x) (hTle x) (Finsupp.single () m)

lemma flowMap_eq_C_of_eq_C (z : Fin n → PowerSeries E) (hz : ∀ i, constantCoeff (z i) = 0) (x : E)
    (hx : T x = C x) : flowMap T z hz x = PowerSeries.C x := by
  rw [flowMap_apply, hx, subst_C]; rfl

lemma flowMap_eq_C_add_of_eq_C_add_X (z : Fin n → PowerSeries E) (hz : ∀ i, constantCoeff (z i) = 0) (u : E) (m : Fin n)
    (hu : T u = C u + X m) : flowMap T z hz u = PowerSeries.C u + z m := by
  rw [flowMap_apply, hu, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hz), map_add,
    substAlgHom_apply, substAlgHom_apply, subst_C, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hz)]
  rfl

lemma subst_subst_axisLine_scaledSystem {bv : Fin n → E} {κ c : E} {i₀ : Fin n} {D : Fin n → MvPowerSeries (Fin n) E}
    (hD0 : ∀ i, constantCoeff (D i) = 0) (hDE : ∀ m, subst D (scaledSystem T bv κ m) = X m) (m : Fin n) :
    subst (fun i => subst (axisLine i₀ c) (D i)) (scaledSystem T bv κ m) = axisLine i₀ c m := by
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hD0)
    (hasSubst_of_constantCoeff_zero (constantCoeff_axisLine i₀ c)), hDE,
    MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero (constantCoeff_axisLine i₀ c))]

lemma flowMap_basis {bv : Fin n → E} {lam κ c : E} (hκ : κ ≠ 0) (hκc : κ * c = lam) {i₀ : Fin n}
    {D : Fin n → MvPowerSeries (Fin n) E} (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hDE : ∀ m, subst D (scaledSystem T bv κ m) = X m) (m : Fin n) :
    flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0) (bv m) =
      PowerSeries.C (bv m) + if m = i₀ then PowerSeries.C lam * PowerSeries.X else 0 := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_subst_axisLine (i₀ := i₀) c hD0)
  rw [flowMap_apply, apply_eq_C_add_C_mul_scaledSystem κ hκ m, ← substAlgHom_apply hs, map_add, map_mul, substAlgHom_apply,
    substAlgHom_apply, substAlgHom_apply, subst_C, subst_C, subst_subst_axisLine_scaledSystem hD0 hDE m, axisLine]
  split_ifs
  · rw [← mul_assoc, ← hκc, map_mul]; rfl
  · rw [mul_zero]; rfl

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

end FlowMap

section CurriedSeriesFlow

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open MvPowerSeries

section
variable {R : Type*} [CommRing R]

lemma sumExponentEquiv_symm_eq_iff {σ τ : Type*} (J J' : σ →₀ ℕ) (I I' : τ →₀ ℕ) :
    Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (J, I) = Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (J', I') ↔ J = J' ∧ I = I' := by
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma curryRingEquiv_symm_eq_of_coeff {σ τ : Type*} (G : MvPowerSeries τ (MvPowerSeries σ R)) (F : MvPowerSeries (σ ⊕ τ) R)
    (h : ∀ I J, coeff J (coeff I G) = coeff (Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (J, I)) F) : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm G = F := by
  ext U
  rw [← Equiv.symm_apply_apply Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv U, Desingularization.NilpotentDerivations.TaylorFlow.coeff_curryRingEquiv_symm, h]

lemma curryRingEquiv_symm_C_C (a : R) : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm (PowerSeries.C (PowerSeries.C a) : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (C a : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryRingEquiv_symm_eq_of_coeff
  intro I J
  rw [show (PowerSeries.C (PowerSeries.C a) : MvPowerSeries Unit (MvPowerSeries Unit R)) = C (C a) from rfl,
    coeff_C, coeff_C, show (0 : Unit ⊕ Unit →₀ ℕ) = Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (0, 0) by ext (x | x) <;> rfl]
  simp only [sumExponentEquiv_symm_eq_iff]
  by_cases hI : I = 0
  · subst hI
    simp [coeff_C]
  · simp [hI]

lemma curryRingEquiv_symm_C_X : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm (PowerSeries.C PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryRingEquiv_symm_eq_of_coeff
  intro I J
  rw [show (PowerSeries.C PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) = C (X ()) from rfl,
    coeff_C, coeff_X, Desingularization.NilpotentDerivations.TaylorFlow.single_inl_eq_sumExponentEquiv_symm]
  simp only [sumExponentEquiv_symm_eq_iff]
  by_cases hI : I = 0
  · subst hI
    simp [coeff_X]
  · simp [hI]

lemma curryRingEquiv_symm_X : Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv.symm (PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) =
    (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) := by
  classical
  apply curryRingEquiv_symm_eq_of_coeff
  intro I J
  rw [show (PowerSeries.X : MvPowerSeries Unit (MvPowerSeries Unit R)) = X () from rfl,
    coeff_X, coeff_X, Desingularization.NilpotentDerivations.TaylorFlow.single_inr_eq_sumExponentEquiv_symm]
  simp only [sumExponentEquiv_symm_eq_iff]
  by_cases hI : I = Finsupp.single () 1
  · subst hI
    simp [coeff_one]
  · simp [hI]

lemma coeff_unit_eq_powerSeries_coeff (f : MvPowerSeries Unit R) (K : Unit →₀ ℕ) :
    coeff K f = PowerSeries.coeff (K ()) f := by
  conv_lhs => rw [Finsupp.unique_single K]
  rfl

lemma constantCoeff_taylorVar (s : Unit) : constantCoeff (Desingularization.NilpotentDerivations.TaylorFlow.taylorVar (R := R) s) = 0 := by simp [Desingularization.NilpotentDerivations.TaylorFlow.taylorVar]

lemma taylorExpansion_C_mul_X (c : R) : Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (PowerSeries.C c * PowerSeries.X : MvPowerSeries Unit R) =
    C c * (X (Sum.inl ()) + X (Sum.inr ())) := by
  rw [map_mul, show (PowerSeries.X : MvPowerSeries Unit R) = X () from rfl, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion_X, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion,
    substAlgHom_apply, show (PowerSeries.C c : MvPowerSeries Unit R) = C c from rfl, subst_C]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {n : ℕ}

theorem coeff_flowMap_coeff_flowMap (T : E →+* MvPowerSeries (Fin n) E) (hT0 : ∀ x, constantCoeff (T x) = x)
    (u : Fin n → E) (hu : ∀ m, T (u m) = C (u m) + X m)
    (hdec : ∀ x : E, ∃ a : (Fin n → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (bv : Fin n → E) (lam κ c : E) (hκ : κ ≠ 0) (hκc : κ * c = lam) (hlam : T lam = C lam)
    (i₀ : Fin n) (D : Fin n → MvPowerSeries (Fin n) E) (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hDE : ∀ m, subst D (scaledSystem T bv κ m) = X m) (hED : ∀ i, subst (scaledSystem T bv κ) (D i) = X i)
    (x : E) (l m : ℕ) :
    PowerSeries.coeff l (flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0)
      (PowerSeries.coeff m (flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0) x))) =
      ((l + m).choose l : E) *
        PowerSeries.coeff (l + m) (flowMap T (fun i => subst (axisLine i₀ c) (D i)) (constantCoeff_subst_axisLine c hD0) x) := by
  classical
  set z : Fin n → PowerSeries E := fun i => subst (axisLine i₀ c) (D i) with hzdef
  have hz : ∀ i, constantCoeff (z i) = 0 := constantCoeff_subst_axisLine c hD0
  set ψ := flowMap T z hz with hψ
  let H1 : E →+* MvPowerSeries (Unit ⊕ Unit) E :=
    ((Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (σ := Unit) (τ := Unit) (R := E)).symm.toRingHom).comp ((PowerSeries.map ψ).comp ψ)
  let H2 : E →+* MvPowerSeries (Unit ⊕ Unit) E := (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (R := E)).toRingHom.comp ψ
  have hH1 : ∀ y, H1 y = (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (σ := Unit) (τ := Unit) (R := E)).symm (PowerSeries.map ψ (ψ y)) :=
    fun y => rfl
  have hH1c : ∀ y, constantCoeff (H1 y) = y := by
    intro y
    rw [← coeff_zero_eq_constantCoeff_apply, show (0 : Unit ⊕ Unit →₀ ℕ) = Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (0, 0) by
      ext (x | x) <;> rfl, hH1, Desingularization.NilpotentDerivations.TaylorFlow.coeff_curryRingEquiv_symm, coeff_unit_eq_powerSeries_coeff, coeff_unit_eq_powerSeries_coeff]
    rw [show (0 : Unit →₀ ℕ) () = 0 from rfl, PowerSeries.coeff_map, coeff_zero_flowMap hT0, coeff_zero_flowMap hT0]
  set w : Fin n → MvPowerSeries (Unit ⊕ Unit) E := fun i => H1 (u i) - C (u i) with hwdef
  have hw : ∀ i, constantCoeff (w i) = 0 := fun i => by
    simp only [hwdef, map_sub, hH1c, constantCoeff_C, sub_self]
  have hsw := hasSubst_of_constantCoeff_zero hw
  have hA : H1 = ((substAlgHom hsw).toRingHom).comp T := by
    refine Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis p u hdec H1 _ (fun m => ?_) (fun y => ?_)
    · show H1 (u m) = substAlgHom hsw (T (u m))
      rw [hu, map_add, substAlgHom_apply, substAlgHom_apply, subst_C, MvPowerSeries.subst_X hsw, hwdef]
      ring
    · show constantCoeff (H1 y) = constantCoeff (substAlgHom hsw (T y))
      rw [hH1c, substAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero hw, hT0]
  set w' : Fin n → MvPowerSeries (Unit ⊕ Unit) E := fun i => Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (z i) with hw'def
  have hw' : ∀ i, constantCoeff (w' i) = 0 := fun i => by
    simp only [hw'def, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_taylorVar, hz]
  have hB : ∀ y, H2 y = subst w' (T y) := by
    intro y
    show Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (ψ y) = _
    rw [hψ, flowMap_apply, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz)
      Desingularization.NilpotentDerivations.TaylorFlow.hasSubst_taylorVar]
    congr 1
    funext i
    simp only [hw'def, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply]
  have hww : w = w' := by
    refine eq_of_subst_eq_of_rightInverse (constantCoeff_scaledSystem hT0 κ) hED hw hw' fun k => ?_
    have e1 : subst w (scaledSystem T bv κ k) = C κ⁻¹ * (H1 (bv k) - C (bv k)) := by
      rw [scaledSystem, taylorSystem, ← substAlgHom_apply hsw, map_mul, map_sub, substAlgHom_apply, substAlgHom_apply,
        substAlgHom_apply, subst_C, subst_C]
      congr 2
      rw [hA]
      exact (substAlgHom_apply hsw _).symm
    have e2 : subst w' (scaledSystem T bv κ k) = Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (axisLine i₀ c k) := by
      rw [← subst_subst_axisLine_scaledSystem (c := c) (i₀ := i₀) hD0 hDE k, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply,
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz) Desingularization.NilpotentDerivations.TaylorFlow.hasSubst_taylorVar]
      congr 1
      funext i
      simp only [hw'def, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion, substAlgHom_apply]
    have hψb : ψ (bv k) = PowerSeries.C (bv k) + if k = i₀ then PowerSeries.C lam * PowerSeries.X else 0 :=
      flowMap_basis (T := T) (i₀ := i₀) (c := c) hκ hκc hD0 hDE k
    have hψl : ψ lam = PowerSeries.C lam := flowMap_eq_C_of_eq_C z hz lam hlam
    rw [e1, e2, hH1]
    have hCC : C κ⁻¹ * C κ = (1 : MvPowerSeries (Unit ⊕ Unit) E) := by
      rw [← map_mul, inv_mul_cancel₀ hκ, map_one]
    by_cases hk : k = i₀
    · rw [if_pos hk] at hψb
      rw [hψb, axisLine, if_pos hk, taylorExpansion_C_mul_X]
      simp only [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X, hψb, hψl, curryRingEquiv_symm_C_C, curryRingEquiv_symm_C_X, curryRingEquiv_symm_X]
      rw [← hκc, map_mul]
      linear_combination (C c * (X (Sum.inl ()) + X (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit) E) * hCC
    · rw [if_neg hk, add_zero] at hψb
      rw [hψb, axisLine, if_neg hk, PowerSeries.map_C, hψb, curryRingEquiv_symm_C_C, sub_self, mul_zero, map_zero]
  have hH : H1 = H2 := by
    ext y : 1
    rw [hB, hA, RingHom.comp_apply]
    show substAlgHom hsw (T y) = _
    rw [substAlgHom_apply, hww]
  have key := congrArg (coeff (Desingularization.NilpotentDerivations.TaylorFlow.sumExponentEquiv.symm (Finsupp.single () l, Finsupp.single () m)))
    (congrFun (congrArg DFunLike.coe hH) x)
  rw [hH1, Desingularization.NilpotentDerivations.TaylorFlow.coeff_curryRingEquiv_symm, coeff_unit_eq_powerSeries_coeff, coeff_unit_eq_powerSeries_coeff, PowerSeries.coeff_map] at key
  rw [show H2 x = Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Unit) (ψ x) from rfl, Desingularization.NilpotentDerivations.TaylorFlow.coeff_taylorExpansion, coeff_unit_eq_powerSeries_coeff] at key
  simp only [Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply, Desingularization.NilpotentDerivations.TaylorFlow.prodChoose, Finset.univ_unique,
    Finset.prod_singleton] at key
  rw [key, Nat.choose_symm_add]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem

end CurriedSeriesFlow
