module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.LogResolution.UniformizationStates.LowDegreeEvaluationBound
public import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow

@[expose] public section

section RecenteredVirtualCoordinates

section OrthogonalTaylorChart

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasOrthogonalTaylorCharts (p : ℕ) (v : Valuation K ℝ≥0) (n : ℕ) : Prop :=
  ∀ c : ℝ≥0, 1 < c → ∃ (τ : Fin n → K) (T : K →ₐ[k] MvPowerSeries (Fin n) K),
    (∀ g, constantCoeff (T g) = g) ∧ (∀ i, T (τ i) = C (τ i) + X i) ∧ (∀ i, τ i ≠ 0) ∧
    IsOrthoPBasis v p τ c ∧
    ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

theorem hasOrthogonalTaylorCharts_of_isSeparatingBasis {p : ℕ} [Fact p.Prime] [CharP K p] (hO : ExistsOrthoPBasisOfThick k p) (hT : TaylorMapBound k p) (v : Valuation K ℝ≥0)
    (hK : HasFinitePBasis K) (hth : HasBoundedDerivations k v) {n : ℕ} (t : Fin n → K)
    (ht : IsSeparatingBasis k t) : HasOrthogonalTaylorCharts (k := k) p v n := by
  intro c hc
  obtain ⟨n', τ, hopb, hsep⟩ := hO K v hK hth c hc
  obtain rfl := card_eq_of_isSeparatingBasis (p := p) hsep ht
  obtain ⟨T, hT0, hT1, hTb⟩ := hT K n' τ hsep
  exact ⟨τ, T, hT0, hT1, fun i => ne_zero_of_isOrthoPBasis hopb i, hopb, hTb v c hc.le hopb⟩

lemma hasTaylorCharts_of_hasOrthogonalTaylorCharts {p : ℕ} {v : Valuation K ℝ≥0} {n : ℕ} (h : HasOrthogonalTaylorCharts (k := k) p v n) :
    HasTaylorCharts (k := k) p v n := fun c hc => by
  obtain ⟨τ, T, h0, h1, h2, hopb, hb⟩ := h c hc
  exact ⟨τ, T, h0, h1, h2, fun g => by obtain ⟨a, ha, -⟩ := hopb.2 g; exact ⟨a, ha⟩, hb⟩

lemma exists_one_lt_pow_six_mul_lt_one {d : ℝ} (hd : d < 1) (hd0 : 0 ≤ d) : ∃ s : ℝ, 1 < s ∧ s ^ 6 * d < 1 := by
  by_contra h
  push Not at h
  have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.le_of_forall_one_lt_le_pow_mul (k := 6) hd0 fun s hs => h s hs
  linarith

lemma DistLE.mono {F P : Type u} [NormedField P] {η Q : F → P} {d d' : ℝ} (h : Desingularization.NonarchimedeanAnalysis.DistLE η Q d) (hdd : d ≤ d') :
    Desingularization.NonarchimedeanAnalysis.DistLE η Q d' := fun x => (h x).trans (mul_le_mul_of_nonneg_right hdd (norm_nonneg _))

theorem exists_mem_openUnitPolydisc_evalTsum_eq {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP P p] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P)
    (hη : ∀ g, ‖η g‖ = v g) {n : ℕ} (hch : HasOrthogonalTaylorCharts (k := k) p v n)
    (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (Q : K →ₐ[k] P)
    (hQ : Desingularization.NonarchimedeanAnalysis.DistLtOne (⇑η) (⇑Q)) : ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨d, hd1, hQd⟩ := hQ
  have hd0 : 0 ≤ d := by
    have := hQd 1; simp only [map_one, sub_self, norm_zero, norm_one, mul_one] at this; exact this
  obtain ⟨s, hs1, hs6⟩ := exists_one_lt_pow_six_mul_lt_one hd1 hd0
  have hs0 : 0 ≤ s := by linarith
  set c : ℝ≥0 := ⟨s, hs0⟩
  obtain ⟨τ, T, hT0, hT1, hτ0, hopb, hTb⟩ := hch c (by show (1 : ℝ) < s; exact hs1)
  set Θc := rescaledTaylor η T τ
  have hΘcc : ∀ g, constantCoeff (Θc g) = η g := constantCoeff_rescaledTaylor hT0
  have hne : ∀ i, η (τ i) ≠ 0 := fun i h => by
    have := hη (τ i); rw [h, norm_zero] at this
    exact hτ0 i ((map_eq_zero v).1 (by exact_mod_cast this.symm))
  set D : Fin n → MvPowerSeries (Fin n) P := fun i => (η (τ i))⁻¹ • (Φ (τ i) - C (η (τ i)))
  have hD0 : ∀ i, constantCoeff (D i) = 0 := fun i => by
    simp only [D, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hΦ.const, sub_self, mul_zero]
  have hD1 : ∀ i J, ‖coeff J (D i)‖ ≤ 1 := by
    intro i J
    by_cases hJ : J = 0
    · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, hD0]; simp
    · simp only [D, coeff_smul, map_sub, coeff_C, if_neg hJ, sub_zero, smul_eq_mul, norm_mul, norm_inv]
      rw [inv_mul_le_iff₀ (norm_pos_iff.2 (hne i)), mul_one]
      exact hΦ.contr _ J
  have hΦτ : ∀ i, Φ (τ i) = C (η (τ i)) + η (τ i) • D i := fun i => by
    simp only [D, smul_smul, mul_inv_cancel₀ (hne i), one_smul]; ring
  have hsD := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasSubst_of_constantCoeff_eq_zero hD0
  have hU : Φ = ((MvPowerSeries.substAlgHom hsD).restrictScalars k).comp Θc :=
    algHom_ext_of_constantCoeff (p := p) Φ _ τ (fun g => by obtain ⟨a, ha, -⟩ := hopb.2 g; exact ⟨a, ha⟩)
      (fun g => by simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          MvPowerSeries.substAlgHom_apply, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hD0, hΘcc, hΦ.const])
      (fun i => by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          MvPowerSeries.substAlgHom_apply, Θc, rescaledTaylor_apply_coord hT0 hT1, subst_add hsD, subst_C, subst_smul hsD,
          subst_X hsD, hΦτ])
  have hΦD : ∀ g, Φ g = subst D (Θc g) := fun g => by
    have := congrArg (fun F : K →ₐ[k] MvPowerSeries (Fin n) P => F g) hU
    simpa using this
  set L : Matrix (Fin n) (Fin n) P := fun i l => coeff (Finsupp.single l 1) (D i)
  have hgenM : ∀ m, ∃ F : MvPowerSeries (Fin n) P, constantCoeff F = 0 ∧
      (∀ j, ‖coeff (Finsupp.single j 1) F‖ ≤ s ^ 3) ∧
      ∀ l, ∑ j, coeff (Finsupp.single j 1) F * L j l = if m = l then 1 else 0 := by
    intro m
    obtain ⟨r, hs, as, hcost, hco⟩ := hΦ.gen 1 m s hs1
    set F := ∑ t, as t • Θc (hs t)
    have hsub : subst D F = ∑ t, as t • Φ (hs t) := by
      rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.subst_sum_smul hD0]; simp only [hΦD]
    have hF0 : constantCoeff F = 0 := by
      have := hco 0 (fun i => by simp; omega)
      rw [← hsub, coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hD0, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_X] at this
      exact this
    refine ⟨F, hF0, fun j => ?_, fun l => ?_⟩
    · rw [map_sum]
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by positivity) fun t _ => ?_
      rw [coeff_smul, norm_mul]
      have hb := norm_coeff_rescaledTaylor_le (η := η) (T := T) (τ := τ) hη hTb (hs t) (Finsupp.single j 1)
      rw [Finsupp.degree_single, pow_one] at hb
      calc ‖as t‖ * ‖coeff (Finsupp.single j 1) (Θc (hs t))‖ ≤ ‖as t‖ * (s ^ 2 * v (hs t)) :=
            mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ = s ^ 2 * (‖as t‖ * v (hs t)) := by ring
        _ ≤ s ^ 2 * s := by rw [← hη]; exact mul_le_mul_of_nonneg_left (hcost t) (by positivity)
        _ = s ^ 3 := by ring
    · have := hco (Finsupp.single l 1) (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isInBox_one_single hp2 l)
      rw [← hsub, coeff_single_subst_of_constantCoeff_eq_zero hD0 hF0 l, coeff_X] at this
      rw [this]
      by_cases h : m = l
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  choose F hF0 hFb hFL using hgenM
  set M : Matrix (Fin n) (Fin n) P := fun m j => coeff (Finsupp.single j 1) (F m)
  have hML : M * L = 1 := by
    ext m l; rw [Matrix.mul_apply, Matrix.one_apply]; exact hFL m l
  have hLM : L * M = 1 := mul_eq_one_comm.1 hML
  set y : Fin n → P := fun i => (η (τ i))⁻¹ * (Q (τ i) - η (τ i))
  have hy : ∀ i, ‖y i‖ ≤ d := fun i => by
    simp only [y, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 (hne i)), mul_comm]
    exact hQd (τ i)
  set H : Fin n → MvPowerSeries (Fin n) P := fun j => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart D L j
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (D m) = L m l := fun _ _ => rfl
  have hH2 : ∀ j (J : Fin n →₀ ℕ), J.degree < 2 → coeff J (H j) = 0 := by
    intro j J hJ
    by_cases hJ0 : J = 0
    · subst hJ0; rw [coeff_zero_eq_constantCoeff_apply]; exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_nonlinearPart hD0 hE1 j
    · exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.coeff_nonlinearPart_of_degree_lt_two hD0 hE1 j J hJ0 hJ
  have hH1 : ∀ j J, ‖coeff J (H j)‖ ≤ 1 := by
    intro j J
    by_cases hJ : J.degree < 2
    · rw [hH2 j J hJ, norm_zero]; exact zero_le_one
    · have : coeff J (H j) = coeff J (D j) := by
        simp only [H, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart, map_sub, map_sum, coeff_smul, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.coeff_X_of_two_le_degree (K := J) (by omega),
          smul_zero, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [this]; exact hD1 j J
  set β : ℝ := s ^ 3
  have hβ : 1 ≤ β := one_le_pow₀ hs1.le
  have hββ : β * β * d < 1 := by
    have : β * β = s ^ 6 := by simp only [β]; ring
    rw [this]; exact hs6
  obtain ⟨a, ha, hfix⟩ := exists_eq_sum_mul_sub_evalTsum_of_coeff_degree_lt_two H hH2 hH1 M hβ (fun i j => hFb i j) y hd0 hy hββ
  have hβd1 : β * d < 1 := lt_of_le_of_lt (by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hβ) hββ
  have hInD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => lt_of_le_of_lt (ha m) hβd1
  have hDb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D i) := fun i => ⟨1, hD1 i⟩
  have hHb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H i) := fun i => ⟨1, hH1 i⟩
  have hDa : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (D i) = y i := by
    intro i
    have e : D i = ∑ l, L i l • X l + H i := by simp [H, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart]
    have hlinb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ l, L i l • (X l : MvPowerSeries (Fin n) P)) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hInD hlinb (hHb i), evalTsum_sum_smul hInD _ _ (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)]
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have : ∑ l, L i l * a l = ∑ l, L i l * ∑ j, M l j * (y j - Desingularization.NonarchimedeanAnalysis.evalTsum a (H j)) :=
      Finset.sum_congr rfl fun l _ => by rw [← hfix l]
    rw [this]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have hLMij : ∀ j, ∑ l, L i l * M l j = (L * M) i j := fun j => (Matrix.mul_apply).symm
    simp only [hLMij, hLM, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  set Q' := evalFamily Φ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ) a hInD
  have hQτ : ∀ i, Q (τ i) = Q' (τ i) := by
    intro i
    rw [evalFamily_apply, hΦτ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hInD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hDb i)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, smul_eq_C_mul,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hInD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hDb i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hDa]
    simp only [y]
    rw [← mul_assoc, mul_inv_cancel₀ (hne i), one_mul]; ring
  have hQ' : Desingularization.NonarchimedeanAnalysis.DistLE (⇑η) (⇑Q') (β * d) :=
    distLE_evalFamily hΦ hInD (by positivity) hβd1.le ha
  have hmax : max d (β * d) = β * d := max_eq_right (le_mul_of_one_le_left hd0 hβ)
  have hc1 : (1 : ℝ≥0) ≤ c := by show (1 : ℝ) ≤ s; exact hs1.le
  have hEq := algHom_eq_of_distLE_of_apply_eq v η hη τ hc1 hopb Q Q' (d := β * d) (by positivity)
    (by
      show β * d * s < 1
      calc β * d * s = s ^ 4 * d := by simp only [β]; ring
        _ ≤ s ^ 6 * d := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs1.le (by norm_num)) hd0
        _ < 1 := hs6)
    (DistLE.mono hQd (le_mul_of_one_le_left hd0 hβ)) hQ' hQτ
  exact ⟨a, hInD, fun h => by rw [hEq]; rfl⟩

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end OrthogonalTaylorChart

section WeightedCoeffBound

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sign_zsmul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : P) :
    ‖(Equiv.Perm.sign σ : ℤ) • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma norm_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι P)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one fun σ _ => ?_
  rw [Units.smul_def, norm_sign_zsmul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hM _ _

lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → P) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : ∀ i ∈ s, ‖x i - 1‖ ≤ δ) : ‖(∏ i ∈ s, x i) - 1‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hxa : ‖x a‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (x a - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le ((hx a (Finset.mem_insert_self _ _)).trans hδ1) le_rfl)
    have e : x a * ∏ i ∈ s, x i - 1 = x a * ((∏ i ∈ s, x i) - 1) + (x a - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (hx a (Finset.mem_insert_self _ _)))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hxa).trans
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem isUnit_det_and_norm_inv_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : ∀ i j, ‖A i j - (1 : Matrix ι ι P) i j‖ ≤ δ) :
    IsUnit A.det ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 1 := by
  classical
  have hA1 : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => by
    have := IsUltrametricDist.norm_add_le_max (A i j - (1 : Matrix ι ι P) i j)
      ((1 : Matrix ι ι P) i j)
    rw [sub_add_cancel] at this
    refine this.trans (max_le ((hA i j).trans hδ.le) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hdet : ‖A.det - 1‖ ≤ δ := by
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine norm_prod_sub_one_le _ _ hδ0 hδ.le fun i _ => ?_
      have := hA i i; rwa [Matrix.one_apply_eq] at this
    · refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ hδ0 fun σ hσ => ?_
      rw [Units.smul_def, norm_sign_zsmul, norm_prod]
      have hσ1 : σ ≠ 1 := (Finset.mem_erase.1 hσ).1
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : ‖A (σ i) i‖ ≤ δ := by
        have := hA (σ i) i; rwa [Matrix.one_apply_ne hi, sub_zero] at this
      calc ‖A (σ i) i‖ * ∏ j ∈ Finset.univ.erase i, ‖A (σ j) j‖ ≤ δ * 1 :=
            mul_le_mul h1 (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hA1 _ _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hδ0
        _ = δ := mul_one δ
  have hdet1 : ‖A.det‖ = 1 := by
    have h1 : ‖A.det‖ ≤ 1 := norm_det_le_one A hA1
    refine le_antisymm h1 ?_
    by_contra hlt; push Not at hlt
    have := IsUltrametricDist.norm_add_le_max (1 - A.det) A.det
    rw [sub_add_cancel, norm_one, norm_sub_rev] at this
    have : (1 : ℝ) ≤ δ := by
      rcases le_max_iff.1 this with h | h
      · exact h.trans hdet
      · linarith
    linarith
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 (fun h => by simp [h] at hdet1)
  refine ⟨hunit, fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv,
    hdet1, inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA1 a b

section
variable {n : ℕ}

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.add_of_common_bound {f g : MvPowerSeries (Fin n) P} {α ρ : ℝ} {K : Fin n →₀ ℕ} (hf : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound f α ρ K)
    (hg : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound g α ρ K) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (f + g) α ρ K := fun K' hK' => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf K' hK') (hg K' hK'))

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.hasWeightedCoeffBound_X (K : Fin n →₀ ℕ) (i : Fin n) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (X i : MvPowerSeries (Fin n) P) 1 1 K :=
  fun K' _ => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow_sub_pow {a b : MvPowerSeries (Fin n) P} {δ : ℝ} {K : Fin n →₀ ℕ} (hδ0 : 0 ≤ δ)
    (ha : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound a 1 1 K) (hb : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound b 1 1 K) (hab : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a - b) δ 1 K) :
    ∀ e : ℕ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a ^ e - b ^ e) δ 1 K
  | 0 => fun K' _ => by simp; positivity
  | e + 1 => by
    have e1 : a ^ (e + 1) - b ^ (e + 1) = (a - b) * a ^ e + b * (a ^ e - b ^ e) := by ring
    rw [e1]
    have h1 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul hδ0 (by positivity) zero_le_one hab (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow zero_le_one zero_le_one ha e)
    have h2 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul zero_le_one hδ0 zero_le_one hb (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow_sub_pow hδ0 ha hb hab e)
    rw [one_pow, mul_one] at h1; rw [one_mul] at h2
    exact h1.add_of_common_bound h2

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.prod_pow_sub {a b : Fin n → MvPowerSeries (Fin n) P} {δ : ℝ} {K : Fin n →₀ ℕ}
    (hδ0 : 0 ≤ δ)
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a i) 1 1 K) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (b i) 1 1 K) (hab : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a i - b i) δ 1 K)
    (J : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound ((∏ i ∈ s, a i ^ J i) - ∏ i ∈ s, b i ^ J i) δ 1 K := by
  classical
  have hprod : ∀ (c : Fin n → MvPowerSeries (Fin n) P), (∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (c i) 1 1 K) →
      ∀ s : Finset (Fin n), Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (∏ i ∈ s, c i ^ J i) 1 1 K := fun c hc s => by
    have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.prod s (f := fun i => c i ^ J i) (α := fun _ => 1) (fun _ => zero_le_one)
      zero_le_one
      (fun i _ => by simpa using Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow zero_le_one zero_le_one (hc i) (J i))
    simpa using this
  induction s using Finset.induction_on with
  | empty => intro K' _; simp; positivity
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e1 : a i ^ J i * ∏ j ∈ s, a j ^ J j - b i ^ J i * ∏ j ∈ s, b j ^ J j =
        (a i ^ J i - b i ^ J i) * ∏ j ∈ s, a j ^ J j + b i ^ J i * ((∏ j ∈ s, a j ^ J j) -
          ∏ j ∈ s, b j ^ J j) := by ring
    rw [e1]
    have h1 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul hδ0 zero_le_one zero_le_one
      (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow_sub_pow hδ0 (ha i) (hb i) (hab i) (J i)) (hprod a ha s)
    have h2 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul zero_le_one hδ0 zero_le_one
      (by simpa using Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow zero_le_one zero_le_one (hb i) (J i)) ih
    rw [mul_one] at h1; rw [one_mul] at h2
    exact h1.add_of_common_bound h2

end

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end WeightedCoeffBound

section Recentering

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

lemma exists_isAdmissibleSubst_translateSubst {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) ∧
    ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact ⟨ρ, h0, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le h, h⟩

noncomputable def recentre (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h))
    (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : K →ₐ[k] MvPowerSeries (Fin n) P where
  toFun h := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  map_mul' x y := by
    obtain ⟨ρ, h0, h1, hτ, -⟩ := exists_isAdmissibleSubst_translateSubst ha
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ h0 h1 (hb x) (hb y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  map_add' x y := by
    obtain ⟨ρ, h0, h1, hτ, -⟩ := exists_isAdmissibleSubst_translateSubst ha
    rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ h0 h1 (hb x) (hb y)]
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ (algebraMap k K c)) = _
    rw [Φ.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma recentre_apply (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h))
    (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (h : K) : recentre Φ hb a ha h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h) := rfl

lemma evalTsum_zero {f : MvPowerSeries (Fin n) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, coeff_zero_eq_constantCoeff_apply]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin n → P) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm)]
      simp [zero_pow hm]
    rw [this, mul_zero]

lemma comp_sum_smul {ρ : ℝ} {τ : Fin n → MvPowerSeries (Fin n) P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries (Fin n) P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ s, c s • f s) = ∑ s, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f s) := by
  classical
  have : ∀ s : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ s ∈ s, c s • f s) = ∑ s ∈ s, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f s) ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ s, c s • f s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
    | insert t s ht ih =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht]
      have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c t • f t) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf t)
      refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hb1 ih.2⟩
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ h0 h1 hb1 ih.2, ih.1, smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, ← smul_eq_C_mul]
  exact (this _).1

omit [Algebra k P] [CompleteSpace P] in
lemma degree_le_of_isInBox {p N : ℕ} {J : Fin n →₀ ℕ} (hJ : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N J) : J.degree ≤ n * p ^ N := by
  classical
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, J i ≤ ∑ _i : Fin n, p ^ N := Finset.sum_le_sum fun i _ => (hJ i).le
    _ = n * p ^ N := by simp

omit [Algebra k P] [CompleteSpace P] in
theorem exists_coeffEqOnBox_X_sum_smul_prod_pow {p N : ℕ} (hp : 1 ≤ p) (Y : Fin n → MvPowerSeries (Fin n) P) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hY : ∀ K, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N K → ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i - X i) δ 1 K) (m : Fin n) :
    ∃ σ : {J // J ∈ Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.boxExponents p N n} → P, (∀ J, ‖σ J‖ ≤ 1) ∧
      Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p N (X m) (∑ J, σ J • ∏ i, Y i ^ J.1 i) := by
  classical
  set ι := {J // J ∈ Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.boxExponents p N n}
  set Ψ : Matrix ι ι P := fun K J => coeff K.1 (∏ i, Y i ^ J.1 i)
  have hΨ : ∀ K J, ‖Ψ K J - (1 : Matrix ι ι P) K J‖ ≤ δ := by
    intro K J
    have hK : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N K.1 := (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_boxExponents K.1).1 K.2
    have h1 : (1 : Matrix ι ι P) K J = coeff K.1 (∏ i, (X i : MvPowerSeries (Fin n) P) ^ J.1 i) := by
      rw [← Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.monomial_one_eq_prod_X_pow, coeff_monomial, Matrix.one_apply]
      by_cases h : K = J
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
    rw [h1]
    show ‖coeff K.1 (∏ i, Y i ^ J.1 i) - coeff K.1 (∏ i, (X i : MvPowerSeries (Fin n) P) ^ J.1 i)‖ ≤ δ
    rw [← map_sub]
    have hYb : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i) 1 1 K.1 := fun i => by
      have := (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.hasWeightedCoeffBound_X (P := P) K.1 i).add_of_common_bound (fun K' hK' => ((hY K.1 hK i K' hK').trans (by simp; linarith)) :
        Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i - X i) 1 1 K.1)
      simpa using this
    have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.prod_pow_sub hδ0 hYb (fun i => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.hasWeightedCoeffBound_X K.1 i) (hY K.1 hK) J.1 Finset.univ K.1 le_rfl
    simpa using this
  obtain ⟨hunit, hinv⟩ := isUnit_det_and_norm_inv_le_one Ψ hδ0 hδ hΨ
  set e : ι → P := fun K => coeff K.1 (X m : MvPowerSeries (Fin n) P)
  set σ : ι → P := Matrix.mulVec Ψ⁻¹ e
  refine ⟨σ, fun J => ?_, fun K hK => ?_⟩
  · simp only [σ, Matrix.mulVec, dotProduct]
    refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one fun K _ => ?_
    rw [norm_mul]
    refine mul_le_one₀ (hinv J K) (norm_nonneg _) ?_
    simp only [e, coeff_X]; split_ifs <;> simp
  · set K' : ι := ⟨K, (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_boxExponents K).2 hK⟩
    have h1 : coeff K (∑ J, σ J • ∏ i, Y i ^ J.1 i) = (Matrix.mulVec Ψ σ) K' := by
      simp only [map_sum, coeff_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Ψ]
      exact Finset.sum_congr rfl fun J _ => mul_comm _ _
    rw [h1]
    simp only [σ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ψ hunit, Matrix.one_mulVec, e]
    rfl

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end Recentering

section RecenteredVirtualCoordinates

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {n : ℕ}

omit [CompleteSpace P] in
lemma norm_eq_of_distLE {η Q : K → P} {d : ℝ} (hd : d < 1) (h : Desingularization.NonarchimedeanAnalysis.DistLE η Q d) (x : K) :
    ‖Q x‖ = ‖η x‖ := by
  refine le_antisymm (norm_le_of_distLE hd h x) ?_
  by_contra hlt
  push Not at hlt
  have h1 := IsUltrametricDist.norm_add_le_max (η x - Q x) (Q x)
  rw [sub_add_cancel] at h1
  have h2 : ‖η x - Q x‖ ≤ d * ‖η x‖ := by rw [norm_sub_rev]; exact h x
  rcases le_max_iff.1 h1 with h3 | h3
  · have hx : 0 < ‖η x‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    nlinarith
  · linarith

lemma exists_one_lt_pow_le {c : ℝ} (hc : 1 < c) (D : ℕ) : ∃ c₁ : ℝ, 1 < c₁ ∧ c₁ ^ D ≤ c := by
  by_contra h
  push Not at h
  have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.le_of_forall_one_lt_le_pow_mul (k := D) zero_le_one fun s hs => by rw [mul_one]; exact (h s hs).le
  linarith

theorem isVirtualCoordinates_recentre {p : ℕ} [hp : Fact p.Prime] (v : Valuation K ℝ≥0) (η : K →ₐ[k] P)
    (hη : ∀ g, ‖η g‖ = v g) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (evalFamily Φ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ) a ha) (recentre Φ (hasBoundedCoeffs_of_isVirtualCoordinates hΦ) a ha) := by
  classical
  have hb := hasBoundedCoeffs_of_isVirtualCoordinates hΦ
  set Φ' := recentre Φ hb a ha
  set Q := evalFamily Φ hb a ha
  obtain ⟨ρ, h0, h1, hτ, hρa⟩ := exists_isAdmissibleSubst_translateSubst ha
  have hQn : ∀ x, ‖Q x‖ = ‖η x‖ := norm_eq_of_distLE h1 (distLE_evalFamily hΦ ha h0 h1.le hρa)
  have hin0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin n → P) := fun m => by simp
  refine ⟨fun h => ?_, fun h I => ?_, fun N m c hc => ?_⟩
  · show constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Φ h)
    rw [← evalTsum_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst ha (hb h)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hin0 (hb h)]
    simp
  · rw [hQn]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst ha (hb h)) I).trans ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst ha (hb h)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΦ.contr h)
  · set D := n * p ^ N
    obtain ⟨c₁, hc₁, hc₁D⟩ := exists_one_lt_pow_le hc D
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by linarith : (0:ℝ) < c₁)) h1
    set N' := m₀ + D
    set δ := c₁ * ρ ^ m₀
    have hδ0 : 0 ≤ δ := by positivity
    have hδ1 : δ < 1 := by
      have := mul_lt_mul_of_pos_left hm₀ (by linarith : (0:ℝ) < c₁)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    have hgen := fun i => hΦ.gen N' i c₁ hc₁
    choose r hs as hcost hco using hgen
    set Y : Fin n → MvPowerSeries (Fin n) P := fun i =>
      (∑ s, as i s • Φ' (hs i s)) + (-(a i)) • Φ' 1
    have hsumB : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, as i s • Φ (hs i s)) := fun i =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hb _)
    have hE : ∀ i, Y i - X i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) ((∑ s, as i s • Φ (hs i s)) + C (-1) * X i) := by
      intro i
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ h0 h1 (hsumB i) (by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul (-1 : P) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin n) i)),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, comp_sum_smul hτ h0 h1 _ _ (fun s => hb _)]
      simp only [Y, Φ', recentre_apply, map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
      rw [smul_eq_C_mul, mul_one, map_neg, map_neg, map_one]
      ring
    have hR : ∀ i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ c₁ (p ^ N') ((∑ s, as i s • Φ (hs i s)) + C (-1) * X i) := by
      intro i J
      by_cases hJ : ∀ m', J m' < p ^ N'
      · have := hco i J hJ
        rw [map_add, this, coeff_C_mul, neg_one_mul, add_neg_cancel, norm_zero]
        positivity
      · push Not at hJ
        obtain ⟨i', hi'⟩ := hJ
        have : p ^ N' - J.degree = 0 := by have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_le_degree (n := n) J i'; omega
        rw [this, pow_zero, mul_one, map_add]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [map_sum]
          refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ (by linarith) fun s _ => ?_
          rw [coeff_smul, norm_mul]
          exact (mul_le_mul_of_nonneg_left (hΦ.contr _ J) (norm_nonneg _)).trans (hcost i s)
        · rw [coeff_C_mul, coeff_X]; split_ifs <;> simp <;> linarith
    have hWeightedCoeffBound : ∀ K, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p N K → ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (Y i - X i) δ 1 K := by
      intro K hK i K' hK'
      rw [hE i, one_pow, mul_one]
      have hfil := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ h0 h1.le (by linarith) (hR i) K'
      refine hfil.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le ?_) (by linarith))
      have := degree_le_of_isInBox (hK.of_le hK')
      have : N' ≤ p ^ N' := (Nat.lt_pow_self hp.out.one_lt).le
      omega
    obtain ⟨σ, hσ, hEq⟩ := exists_coeffEqOnBox_X_sum_smul_prod_pow (p := p) (N := N) hp.out.one_lt.le Y hδ0 hδ1 hWeightedCoeffBound m
    have hY1 : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N c₁ (Y i) := by
      intro i
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.add ⟨r i, hs i, as i, fun s => by rw [← hη]; exact hcost i s, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.refl _ _ _⟩ ?_
      refine (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator N (-(a i)) 1).mono ?_
      rw [map_one, NNReal.coe_one, mul_one, norm_neg]
      exact (ha i).le.trans hc₁.le
    have hone : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N 1 (1 : MvPowerSeries (Fin n) P) := by
      have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator (v := v) (Θ := Φ') (p := p) N 1 1
      simpa using this
    have hpow : ∀ i (e : ℕ), Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N (c₁ ^ e) (Y i ^ e) := by
      intro i e
      induction e with
      | zero => simpa using hone
      | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul (by positivity) (by linarith) (hY1 i)
    have hprod : ∀ (J : Fin n →₀ ℕ) (s : Finset (Fin n)),
        Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N (c₁ ^ (∑ i ∈ s, J i)) (∏ i ∈ s, Y i ^ J i) := by
      intro J s
      induction s using Finset.induction_on with
      | empty => simpa using hone
      | insert t s ht ih =>
        rw [Finset.prod_insert ht, Finset.sum_insert ht, pow_add]
        exact (hpow t (J t)).mul (by positivity) (by positivity) ih
    have hZ : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE v Φ' p N (c₁ ^ D) (∑ J, σ J • ∏ i, Y i ^ J.1 i) := by
      refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.sum _ fun J _ => ?_
      have h1' := (hprod J.1 Finset.univ).smul (σ J)
      refine h1'.mono ?_
      rw [← Finsupp.degree_eq_sum]
      calc ‖σ J‖ * c₁ ^ J.1.degree ≤ 1 * c₁ ^ D :=
            mul_le_mul (hσ J) (pow_le_pow_right₀ hc₁.le (degree_le_of_isInBox ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_boxExponents J.1).1 J.2)))
              (by positivity) zero_le_one
        _ = c₁ ^ D := one_mul _
    obtain ⟨r', h', a', hcost', hEq'⟩ := hZ.congr hEq
    refine ⟨r', h', a', fun s => ?_, fun I hI => (hEq' I hI).symm⟩
    rw [hQn, hη]
    exact (hcost' s).trans hc₁D

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts

end RecenteredVirtualCoordinates

end RecenteredVirtualCoordinates

open scoped NNReal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsVirtualCoordinatesPolydisc {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ExistsOrthoPBasisOfThick k p) (hT : TaylorMapBound k p) : ExistsVirtualCoordinatesPolydisc k p := by
  intro K _ _ v hvff hth n t ht P _ _ _ hbig η hη
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hbig.sph
  have hch : HasOrthogonalTaylorCharts (k := k) p v n := hasOrthogonalTaylorCharts_of_isSeparatingBasis hO hT v hvff.2.1 hth t ht
  refine ⟨exists_isVirtualCoordinates hbig.sph hbig.onto η hη (hasTaylorCharts_of_hasOrthogonalTaylorCharts hch), fun Φ hΦ => ⟨fun Q hQ => ?_, fun a ha => ?_⟩⟩
  · obtain ⟨a, ha, hQa⟩ := exists_mem_openUnitPolydisc_evalTsum_eq v η hη hch Φ hΦ Q hQ
    refine ⟨a, ⟨ha, hQa⟩, fun a' ⟨ha', hQa'⟩ => ?_⟩
    exact (eq_of_evalTsum_eq_of_isVirtualCoordinates hΦ ha ha' (fun g => by rw [← hQa, ← hQa'])).symm
  · have hb := hasBoundedCoeffs_of_isVirtualCoordinates hΦ
    obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    refine ⟨evalFamily Φ hb a ha, recentre Φ hb a ha, fun h => rfl, ⟨ρ, h1, distLE_evalFamily hΦ ha h0 h1.le hρ⟩,
      isVirtualCoordinates_recentre v η hη Φ hΦ a ha, fun h b hbb => ?_⟩
    show Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (Φ h)) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hbb (hb h)]
    rfl

end Desingularization.LogResolution.AlgClosedValuedFields
