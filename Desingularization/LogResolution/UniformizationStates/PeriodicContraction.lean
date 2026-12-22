module

public import Desingularization.LogResolution.UniformizationStates.OrderPTranslation

@[expose] public section

section OrderPComposition

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ}

noncomputable def compRingHom (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : BoundedSeries j P →+* BoundedSeries j P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le f.2)).toRingHom

lemma coe_compRingHom (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (f : BoundedSeries j P) :
    ((compRingHom hτ hρ0 hρ1 f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := rfl

lemma coe_compRingHom_iterate (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) (f : BoundedSeries j P) :
    (((compRingHom hτ hρ0 hρ1)^[n] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[n] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_compRingHom, ih]

lemma comp_iterate_eq_self_of_X (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] f = f := by
  let τn : ℕ → Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n m => (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[n] (X m)
  have hA : ∀ n, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (τn n) := by
    intro n
    induction n with
    | zero => exact fun m => ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, by simp [τn, hρ0]⟩
    | succ n ih =>
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hτ ih hρ0 hρ1.le
      convert this using 1
      funext m; simp only [τn]; rw [Function.iterate_succ_apply']
  have key : ∀ n, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[n] f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (τn n) f := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero, id]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτ (hA n) hρ0 hρ1 hf]
      congr 1; funext m; simp only [τn]; rw [Function.iterate_succ_apply']
  rw [key p]
  have : τn p = fun m => X m := funext hper
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

variable (π : P)

noncomputable def ordPComp (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hper : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p where
  T := compRingHom hτ hρ0 hρ1
  π := algebraMap P (BoundedSeries j P) π
  D := fun f => algebraMap P (BoundedSeries j P) π⁻¹ * (compRingHom hτ hρ0 hρ1 f - f)
  hT := fun f => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring
  hπ := fun x hx => by
    have : algebraMap P (BoundedSeries j P) π⁻¹ * (algebraMap P (BoundedSeries j P) π * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← this, hx, mul_zero]
  Dπ := by
    have : compRingHom hτ hρ0 hρ1 (algebraMap P (BoundedSeries j P) π) = algebraMap P (BoundedSeries j P) π := by
      apply Subtype.ext; rw [coe_compRingHom]
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    rw [this, sub_self, mul_zero]
  hp := fun f => Subtype.ext (by rw [coe_compRingHom_iterate, comp_iterate_eq_self_of_X hτ hρ0 hρ1 hper f.2])

lemma coe_ordPComp_divDiff (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0)
    (hper : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m) (f : BoundedSeries j P) :
    (((ordPComp π hτ hρ0 hρ1 hπ0 hper).D f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  show ((algebraMap P (BoundedSeries j P) π⁻¹ * (compRingHom hτ hρ0 hρ1 f - f) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, coe_compRingHom]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (π : P)

lemma isIntegralPerturbation_X (hπ0 : π ≠ 0) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation π (τ m) (X m) := by
  refine ⟨hτi m, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, C π⁻¹ * (τ m - X m), fun I => ?_, ?_⟩
  · have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (τ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, hτi m⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
    rw [coeff_C_mul, norm_mul, norm_inv]
    calc ‖π‖⁻¹ * ‖coeff I (τ m - X m)‖ ≤ ‖π‖⁻¹ * ‖π‖ :=
          mul_le_mul_of_nonneg_left ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I).trans (hd m)) (inv_nonneg.2 (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hπ0)
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring

lemma norm_coeff_comp_sub_le (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - f)‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hX : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, by simp⟩
  have hs1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J
  have hs2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hX le_rfl zero_lt_one hf J
  have e : coeff J f = coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => X m) f) := by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← hs1.tsum_sub hs2]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) (fun I => ?_)
  obtain ⟨-, -, R, hR, hRe⟩ := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation.monomialSubst hπ1 (isIntegralPerturbation_X π hπ0 (fun m => (hτ m).1) hd) I
  rw [← mul_sub, hRe, map_add, add_sub_cancel_left, coeff_C_mul, norm_mul, norm_mul, mul_comm]
  have h1 : ‖π‖ * ‖coeff J R‖ ≤ ‖π‖ :=
    le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])
  exact mul_le_mul h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (norm_nonneg _) (norm_nonneg _)

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end OrderPComposition

section SecondOrderPerturbation

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)

noncomputable def derivCoeff (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := C π⁻¹ * (τ m - X m)

noncomputable def derivation : Derivation P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  ∑ c, derivCoeff τ π c • MvPowerSeries.pderiv (R := P) c

lemma derivation_apply (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : derivation τ π f = ∑ c, derivCoeff τ π c * MvPowerSeries.pderiv (R := P) c f := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := P) (A := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (M := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun c => derivCoeff τ π c • MvPowerSeries.pderiv (R := P) c) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] at h
  exact h

lemma derivation_X (m : Fin j) : derivation τ π (X m) = derivCoeff τ π m := by
  rw [derivation_apply]
  simp [MvPowerSeries.pderiv_X, Pi.single_apply]

lemma derivation_C (a : P) : derivation τ π (C a) = 0 := by
  rw [derivation_apply]
  simp

lemma hasIntegralCoeffs_derivCoeff [CompleteSpace P] (hπ0 : π ≠ 0) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (derivCoeff τ π m) := by
  obtain ⟨-, -, R, hR, hRe⟩ := isIntegralPerturbation_X π hπ0 hτi hd m
  have hEq : derivCoeff τ π m = R := by
    unfold derivCoeff
    rw [hRe, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
  rw [hEq]
  exact hR

lemma hasIntegralCoeffs_derivation [CompleteSpace P] (hπ0 : π ≠ 0) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (derivation τ π f) := by
  rw [derivation_apply]
  refine fun I => (norm_coeff_sum_le _ _ zero_le_one (fun c _ K => ?_) I)
  refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (hasIntegralCoeffs_derivCoeff τ π hπ0 hτi hd c) ?_ K
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv hf c

def IsSecondOrderPerturbation (x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (derivation τ π y) ∧ ∃ R, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs R ∧ x = y + C π * derivation τ π y + C (π ^ 2) * R

lemma IsSecondOrderPerturbation.mul (hπ : ‖π‖ ≤ 1) {x y x' y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsSecondOrderPerturbation τ π x y)
    (h' : IsSecondOrderPerturbation τ π x' y') :
    IsSecondOrderPerturbation τ π (x * x') (y * y') := by
  obtain ⟨hy, hdy, R, hR, rfl⟩ := h
  obtain ⟨hy', hdy', R', hR', rfl⟩ := h'
  have hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C π : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C hπ
  have hc2 : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C (π ^ 2) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ)
  refine ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy hy', ?_, derivation τ π y * derivation τ π y' + y * R' + R * y' +
    C π * (derivation τ π y * R' + R * derivation τ π y') + C (π ^ 2) * (R * R'), ?_, ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy hdy') (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy' hdy)
  · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hdy hdy') (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy hR'))
      (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hR hy')) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hc (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hdy hR') (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hR hdy'))))
      (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hc2 (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hR hR'))
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_pow]
    ring

lemma IsSecondOrderPerturbation.one : IsSecondOrderPerturbation τ π (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) 1 :=
  ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_one, by rw [Derivation.map_one_eq_zero]; exact fun I => by simp, 0, fun I => by simp,
    by rw [Derivation.map_one_eq_zero]; ring⟩

lemma IsSecondOrderPerturbation.pow (hπ : ‖π‖ ≤ 1) {x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsSecondOrderPerturbation τ π x y) (n : ℕ) :
    IsSecondOrderPerturbation τ π (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using IsSecondOrderPerturbation.one τ π
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul τ π hπ h

lemma IsSecondOrderPerturbation.prod (hπ : ‖π‖ ≤ 1) {ι : Type*} (s : Finset ι) (x y : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (h : ∀ i ∈ s, IsSecondOrderPerturbation τ π (x i) (y i)) : IsSecondOrderPerturbation τ π (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSecondOrderPerturbation.one τ π
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul τ π hπ
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isSecondOrderPerturbation_monomialSubst [CompleteSpace P] (hπ0 : π ≠ 0) (hπ : ‖π‖ ≤ 1) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) (I : Fin j →₀ ℕ) :
    IsSecondOrderPerturbation τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  refine IsSecondOrderPerturbation.prod τ π hπ _ _ _ fun m _ => IsSecondOrderPerturbation.pow τ π hπ ?_ _
  refine ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, ?_, 0, fun I => by simp, ?_⟩
  · rw [derivation_X]
    exact hasIntegralCoeffs_derivCoeff τ π hπ0 hτi hd m
  · rw [derivation_X, derivCoeff, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]
    ring

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end SecondOrderPerturbation

section DifferenceError

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)

noncomputable def differenceQuotient (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - f)

noncomputable def differenceError (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := differenceQuotient τ π f - derivation τ π f

lemma monomialSubst_X_eq_monomial (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I = ((MvPolynomial.monomial I (1 : P) : MvPolynomial (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (MvPolynomial.monomial I (1 : P))
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, MvPolynomial.aeval_monomial, (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map_one, one_mul] at this
  rw [this]; rfl

lemma comp_monomialSubst_X (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I := by
  rw [monomialSubst_X_eq_monomial, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, MvPolynomial.aeval_monomial, (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map_one, one_mul]
  rfl

variable {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_coeff_differenceError_monomialSubst_le (I J : Fin j →₀ ℕ) :
    ‖coeff J (differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I))‖ ≤ ‖π‖ := by
  obtain ⟨-, -, R, hR, hRe⟩ := isSecondOrderPerturbation_monomialSubst τ π hπ0 hπ1 (fun m => (hτ m).1) hd I
  have : differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) = C π * R := by
    unfold differenceError differenceQuotient
    rw [comp_monomialSubst_X, hRe]
    have e : C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I + C π * derivation τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) +
        C (π ^ 2) * R - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) =
        C (π⁻¹ * π) * derivation τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) + C (π⁻¹ * π ^ 2) * R := by
      simp only [map_mul]; ring
    rw [e, inv_mul_cancel₀ hπ0, map_one, one_mul, pow_two, ← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
    ring
  rw [this, coeff_C_mul, norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])

omit hd in
lemma differenceQuotient_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    differenceQuotient τ π (f + g) = differenceQuotient τ π f + differenceQuotient τ π g := by
  unfold differenceQuotient; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 hf hg]; ring

omit hd in
lemma differenceError_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    differenceError τ π (f + g) = differenceError τ π f + differenceError τ π g := by
  unfold differenceError; rw [differenceQuotient_add τ π hτ hρ0 hρ1 hπ0 hπ1 hf hg, map_add]; ring

omit hτ hρ0 hρ1 hπ0 hπ1 hd in
lemma differenceError_C_mul (a : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : differenceError τ π (C a * f) = C a * differenceError τ π f := by
  unfold differenceError differenceQuotient
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Derivation.leibniz, derivation_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; ring

lemma norm_coeff_differenceError_polynomial_le (q : MvPolynomial (Fin j) P) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ I, ‖AddMonoidAlgebra.coeff q I‖ ≤ M) (J : Fin j →₀ ℕ) :
    ‖coeff J (differenceError τ π (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ ≤ ‖π‖ * M := by
  classical
  have hq' : (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ I ∈ q.support, C (AddMonoidAlgebra.coeff q I) *
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I := by
    conv_lhs => rw [q.as_sum]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, monomialSubst_X_eq_monomial, ← MvPolynomial.coe_C,
      ← MvPolynomial.coe_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hb : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (AddMonoidAlgebra.coeff q I) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) :=
    fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (by rw [monomialSubst_X_eq_monomial]; exact ⟨1, fun K => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]; split_ifs <;> simp⟩)
  have hsum : ∀ s : Finset (Fin j →₀ ℕ), differenceError τ π (∑ I ∈ s, C (AddMonoidAlgebra.coeff q I) *
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) =
      ∑ I ∈ s, C (AddMonoidAlgebra.coeff q I) * differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differenceError, differenceQuotient, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
    | insert b s hbs ih =>
      rw [Finset.sum_insert hbs, Finset.sum_insert hbs, differenceError_add τ π hτ hρ0 hρ1 hπ0 hπ1 (hb b)
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => hb I), ih, differenceError_C_mul]
  rw [hq', hsum]
  refine norm_coeff_sum_le _ _ (mul_nonneg (norm_nonneg _) hM) (fun I _ K => ?_) J
  rw [coeff_C_mul, norm_mul, mul_comm]
  exact mul_le_mul (norm_coeff_differenceError_monomialSubst_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd I K) (hq I) (norm_nonneg _) (norm_nonneg _)

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)
variable {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_coeff_differenceError_sub_truncBox_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) (K : ℕ) :
    ‖coeff J (differenceError τ π (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox (J.degree + K) f))‖ ≤
      max (‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1))) (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K) := by
  classical
  set N := J.degree + K
  set t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f
  have hA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hb : ∀ I, ‖coeff I t‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_sub_truncBox_le N f I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)
  have hFt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm f) (N + 1) t := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox N f) hρ0
  have hJt : coeff J t = 0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox N f J (by omega)
  have h1 : ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ t)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1) := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA hFt J
    rwa [show N + 1 - J.degree = K + 1 by omega] at this
  have h2 : ‖coeff J (derivation τ π t)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K := by
    rw [derivation_apply, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA (pow_nonneg hρ0 _))
      (fun c _ => ?_)
    have hc : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 (derivCoeff τ π c) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (hasIntegralCoeffs_derivCoeff τ π hπ0 (fun m => (hτ m).1) hd c)
    have hp : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm f) N (MvPowerSeries.pderiv (R := P) c t) := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow.formalPartialDeriv (by simpa using hFt) c
    have := (hc.mul hp hρ0 hρ1.le zero_le_one hA) J
    rw [one_mul, zero_add, show N - J.degree = K by omega] at this
    exact this
  unfold differenceError differenceQuotient
  rw [map_sub, coeff_C_mul, map_sub, hJt, sub_zero]
  refine le_trans (norm_sub_le_max _ _) (max_le_max ?_ h2)
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))

theorem norm_coeff_differenceError_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (differenceError τ π f)‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  have hA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  by_contra hcon
  push_neg at hcon
  have hK : ∀ K, ‖coeff J (differenceError τ π f)‖ ≤ (Desingularization.NonarchimedeanAnalysis.supNorm f * max ‖π‖⁻¹ 1) * ρ ^ K := by
    intro K
    set N := J.degree + K
    have hsplit : f = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f) := by ring
    have e : differenceError τ π f = differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + differenceError τ π (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f) := by
      conv_lhs => rw [hsplit]
      exact differenceError_add τ π hτ hρ0 hρ1 hπ0 hπ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_truncBox hf N) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub_truncBox hf N)
    have hpoly := norm_coeff_differenceError_polynomial_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f) hA
      (fun I => by rw [← MvPolynomial.coeff_coe]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_truncBox_le N f I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)) J
    have htail := norm_coeff_differenceError_sub_truncBox_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd hf J K
    have hmax : ‖coeff J (differenceError τ π f)‖ ≤ max (‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f)
        (max (‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1))) (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K)) := by
      rw [e, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hpoly htail)
    have hB : max (‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1))) (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K) ≤ (Desingularization.NonarchimedeanAnalysis.supNorm f * max ‖π‖⁻¹ 1) * ρ ^ K := by
      have hρK : ρ ^ (K + 1) ≤ ρ ^ K := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
      refine max_le ?_ ?_
      · calc ‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1)) ≤ max ‖π‖⁻¹ 1 * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K) :=
              mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hρK hA) (by positivity)
                (le_trans zero_le_one (le_max_right _ _))
          _ = _ := by ring
      · calc Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K = Desingularization.NonarchimedeanAnalysis.supNorm f * 1 * ρ ^ K := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)
              (pow_nonneg hρ0 _)
    rcases le_max_iff.1 hmax with h | h
    · exact absurd h (not_le.2 hcon)
    · exact h.trans hB
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hρ0 hρ1 hK
  rw [this, norm_zero] at hcon
  exact absurd hcon (not_lt.2 (mul_nonneg (norm_nonneg _) hA))

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end DifferenceError

section DifferenceQuotient

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra S R] (d : Derivation S R R)

lemma exists_iterate_apply_pow_eq (x : R) (n : ℕ) : ∀ k ≤ n, ∃ r : R,
    (⇑d)^[k] (x ^ n) = ((n.descFactorial k : ℕ) : R) * x ^ (n - k) * (d x) ^ k + x ^ (n - k + 1) * r := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    refine ⟨((n.descFactorial k : ℕ) : R) * ((k : R) * (d x) ^ (k - 1) * d (d x)) +
      ((m + 2 : ℕ) : R) * d x * r + x * d r, ?_⟩
    rw [Function.iterate_succ_apply', hr, hm, show n - (k + 1) = m by omega,
      show m + 1 + 1 = m + 2 by omega, show m + 1 = m + 1 from rfl]
    have hc : d ((n.descFactorial k : ℕ) : R) = 0 := by
      rw [← map_natCast (algebraMap S R)]; exact d.map_algebraMap _
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hc,
      mul_zero, add_zero, Nat.add_sub_cancel]
    rw [Nat.descFactorial_succ, hm]
    push_cast
    ring

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)
variable {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_coeff_differenceQuotient_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (differenceQuotient τ π f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold differenceQuotient
  rw [coeff_C_mul, norm_mul, norm_inv]
  have h := norm_coeff_comp_sub_le π hτ hρ0 hρ1 hπ0 hπ1 hd hf J
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  calc ‖π‖⁻¹ * ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - f)‖ ≤ ‖π‖⁻¹ * (‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hπp.le)
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := by field_simp

lemma hasIntegralCoeffs_differenceQuotient {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (differenceQuotient τ π f) := fun J =>
  (norm_coeff_differenceQuotient_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd ⟨1, hf⟩ J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf)

omit hd in
lemma differenceQuotient_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    differenceQuotient τ π (f - g) = differenceQuotient τ π f - differenceQuotient τ π g := by
  have := differenceQuotient_add τ π hτ hρ0 hρ1 hπ0 hπ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this; rw [this]; ring

lemma norm_coeff_iterate_differenceQuotient_sub_derivation_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (k : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((differenceQuotient τ π)^[k] f) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((⇑(derivation τ π))^[k] f) ∧
      ∀ J, ‖coeff J ((differenceQuotient τ π)^[k] f - (⇑(derivation τ π))^[k] f)‖ ≤ ‖π‖ := by
  have hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) := fun m => (hτ m).1
  induction k with
  | zero => exact ⟨hf, hf, fun J => by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, fun J => ?_⟩
    · rw [Function.iterate_succ_apply']; exact hasIntegralCoeffs_differenceQuotient τ π hτ hρ0 hρ1 hπ0 hπ1 hd h1
    · rw [Function.iterate_succ_apply']; exact hasIntegralCoeffs_derivation τ π hπ0 hτi hd h2
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have e : differenceQuotient τ π ((differenceQuotient τ π)^[k] f) - derivation τ π ((⇑(derivation τ π))^[k] f) =
          differenceQuotient τ π ((differenceQuotient τ π)^[k] f - (⇑(derivation τ π))^[k] f) + differenceError τ π ((⇑(derivation τ π))^[k] f) := by
        rw [differenceQuotient_sub τ π hτ hρ0 hρ1 hπ0 hπ1 ⟨1, h1⟩ ⟨1, h2⟩]; unfold differenceError; ring
      rw [e, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (norm_coeff_differenceQuotient_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, h1⟩ ⟨1, h2⟩) J).trans
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) h3)
      · exact (norm_coeff_differenceError_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd ⟨1, h2⟩ J).trans
          (mul_le_of_le_one_right (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h2))

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end DifferenceQuotient

section IteratedDerivationCoeff

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_single_X_mul (a b : Fin j) (y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff (Finsupp.single b 1) ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * y) = if b = a then constantCoeff y else 0 := by
  rw [show (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X a ^ 1 by rw [pow_one], X_pow_eq, coeff_monomial_mul, one_mul]
  by_cases h : b = a
  · subst h; rw [if_pos le_rfl, if_pos rfl, tsub_self, coeff_zero_eq_constantCoeff_apply]
  · rw [if_neg h, if_neg]
    intro hle
    have := hle a
    simp [Finsupp.single_apply, Ne.symm h] at this

lemma coeff_single_X_sq_mul (a b : Fin j) (y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff (Finsupp.single b 1) ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ 2 * y) = 0 := by
  rw [X_pow_eq, coeff_monomial_mul, if_neg]
  intro hle
  have := hle a
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
  split_ifs at this <;> omega

lemma descFactorial_sub_one_eq_factorial (n : ℕ) (hn : 1 ≤ n) : n.descFactorial (n - 1) = n.factorial := by
  have := Nat.descFactorial_succ n (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega, one_mul,
    Nat.descFactorial_self] at this
  exact this.symm

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a₀ : Fin j)

lemma constantCoeff_derivCoeff_eq_one (hπ0 : constantCoeff (τ a₀) ≠ 0) :
    constantCoeff (derivCoeff τ (constantCoeff (τ a₀)) a₀) = 1 := by
  unfold derivCoeff; simp [inv_mul_cancel₀ hπ0]

lemma constantCoeff_derivation_iterate_pred_X_pow_pred (hπ0 : constantCoeff (τ a₀) ≠ 0) :
    constantCoeff ((⇑(derivation τ (constantCoeff (τ a₀))))^[p - 1] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))) =
      ((p - 1).factorial : P) := by
  obtain ⟨r, hr⟩ := exists_iterate_apply_pow_eq (derivation τ (constantCoeff (τ a₀))) (X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (p - 1) (p - 1) le_rfl
  rw [hr, map_add, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, derivation_X, map_mul, map_pow,
    constantCoeff_derivCoeff_eq_one τ a₀ hπ0, one_pow, mul_one, map_natCast, zero_add, map_mul, map_pow, constantCoeff_X,
    zero_pow (by omega), zero_mul, add_zero]

lemma coeff_derivation_iterate_sub_two_X_pow_pred (hπ0 : constantCoeff (τ a₀) ≠ 0) (hp2 : 2 ≤ p) :
    constantCoeff ((⇑(derivation τ (constantCoeff (τ a₀))))^[p - 2] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))) = 0 ∧
    ∀ b, coeff (Finsupp.single b 1)
      ((⇑(derivation τ (constantCoeff (τ a₀))))^[p - 2] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))) =
        if b = a₀ then ((p - 1).factorial : P) else 0 := by
  obtain ⟨r, hr⟩ := exists_iterate_apply_pow_eq (derivation τ (constantCoeff (τ a₀))) (X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (p - 1) (p - 2)
    (by omega)
  rw [show p - 1 - (p - 2) = 1 by omega, show 1 + 1 = 2 by rfl, pow_one,
    show p - 2 = p - 1 - 1 by omega, descFactorial_sub_one_eq_factorial (p - 1) (by omega)] at hr
  rw [show p - 2 = p - 1 - 1 by omega, hr]
  refine ⟨?_, fun b => ?_⟩
  · rw [map_add]; simp [constantCoeff_X]
  · rw [map_add, coeff_single_X_sq_mul, add_zero,
      show (((p - 1).factorial : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * X a₀ * (derivation τ (constantCoeff (τ a₀)) (X a₀)) ^ (p - 1 - 1) =
        X a₀ * ((((p - 1).factorial : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) *
          (derivation τ (constantCoeff (τ a₀)) (X a₀)) ^ (p - 1 - 1)) by ring,
      coeff_single_X_mul, derivation_X]
    split_ifs
    · rw [map_mul, map_pow, constantCoeff_derivCoeff_eq_one τ a₀ hπ0, one_pow, mul_one, map_natCast]
    · rfl

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end IteratedDerivationCoeff

section PeriodicContraction

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma exists_hasIntegralCoeffs_mul_eq_one {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y) (h1 : ‖constantCoeff y‖ = 1) :
    ∃ z : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs z ∧ y * z = 1 := by
  have hu : IsUnit (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.liftToIntegers y hy) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff]
    have : ((constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.liftToIntegers y hy) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = constantCoeff y := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]; rfl
    rw [this, h1]
  obtain ⟨u, hu⟩ := hu
  refine ⟨map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (↑u⁻¹ : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_map_subtype _, ?_⟩
  conv_lhs => rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.map_subtype_liftToIntegers y hy, ← hu]
  rw [← map_mul, Units.mul_inv, map_one]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

structure IsPeriodicContraction (p : ℕ) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a₀ : Fin j) : Prop where
  int : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m)
  ne : constantCoeff (τ a₀) ≠ 0
  lt : ‖constantCoeff (τ a₀)‖ < 1
  disp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖constantCoeff (τ a₀)‖
  per : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m

variable {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsPeriodicContraction.isAdmissibleSubst (H : IsPeriodicContraction p τ a₀) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖constantCoeff (τ a₀)‖ τ := fun m => by
  refine ⟨H.int m, ?_⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (τ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, H.int m⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0).trans (H.disp m)
  rwa [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at this

noncomputable def IsPeriodicContraction.ordP (H : IsPeriodicContraction p τ a₀) : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p :=
  ordPComp (constantCoeff (τ a₀)) H.isAdmissibleSubst (norm_nonneg _) H.lt H.ne H.per

lemma IsPeriodicContraction.coe_divDiff (H : IsPeriodicContraction p τ a₀) (f : BoundedSeries j P) :
    ((H.ordP.D f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = differenceQuotient τ (constantCoeff (τ a₀)) f := coe_ordPComp_divDiff _ _ _ _ _ _ f

lemma IsPeriodicContraction.coe_divDiff_iterate (H : IsPeriodicContraction p τ a₀) (k : ℕ) (f : BoundedSeries j P) :
    ((H.ordP.D^[k] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (differenceQuotient τ (constantCoeff (τ a₀)))^[k] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H.coe_divDiff, ih]

lemma IsPeriodicContraction.divDiff_algebraMap (H : IsPeriodicContraction p τ a₀) (c : P) : H.ordP.D (algebraMap P (BoundedSeries j P) c) = 0 := by
  apply Subtype.ext
  rw [H.coe_divDiff]
  show differenceQuotient τ _ (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = 0
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]; unfold differenceQuotient; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, sub_self, mul_zero]

lemma IsPeriodicContraction.norm_coeff_divDiff_le (H : IsPeriodicContraction p τ a₀) (f : BoundedSeries j P) (J : Fin j →₀ ℕ) :
    ‖coeff J ((H.ordP.D f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [H.coe_divDiff]
  exact norm_coeff_differenceQuotient_le τ _ H.isAdmissibleSubst (norm_nonneg _) H.lt H.ne H.lt.le H.disp f.2 J

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end PeriodicContraction
