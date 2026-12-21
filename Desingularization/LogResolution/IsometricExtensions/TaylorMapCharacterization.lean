module

public import Desingularization.LogResolution.IsometricExtensions.TaylorCoefficientBounds

@[expose] public section

section TaylorRingHomConstruction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

universe u
namespace Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma eq_sum_monomial_mul_levelComponents_pow (N : ℕ) (x : E) :
    x = ∑ I, monomial u (fun m => (I m : ℕ)) * levelComponents u hu N x I ^ p ^ (N + 1) := eq_sum_boxBasis_mul_levelComponents_pow u hu N x

lemma mk_taylorPolynomial_mul (N : ℕ) (x y : E) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N (x * y)) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N x * taylorPolynomial u hu N y) := by
  rw [mk_taylorPolynomial_eq_of_eq_sum u hu N (x * y)
    (fun II : (σ → Fin (p ^ (N + 1))) × (σ → Fin (p ^ (N + 1))) => fun m => (II.1 m : ℕ) + II.2 m)
    (fun II => levelComponents u hu N x II.1 * levelComponents u hu N y II.2)]
  · congr 1
    simp only [taylorPolynomial, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [show (fun m => (I m : ℕ) + I' m) = (fun m => (I m : ℕ)) + (fun m => (I' m : ℕ)) from rfl,
      addXPow_add, mul_pow, map_mul]
    ring
  · conv_lhs => rw [eq_sum_monomial_mul_levelComponents_pow u hu N x, eq_sum_monomial_mul_levelComponents_pow u hu N y]
    simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [show (fun m => (I m : ℕ) + I' m) = (fun m => (I m : ℕ)) + (fun m => (I' m : ℕ)) from rfl,
      monomial_add, mul_pow]
    ring

lemma mk_taylorPolynomial_add (N : ℕ) (x y : E) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N (x + y)) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N x + taylorPolynomial u hu N y) := by
  rw [mk_taylorPolynomial_eq_of_eq_sum u hu N (x + y) (fun I : σ → Fin (p ^ (N + 1)) => fun m => (I m : ℕ))
    (fun I => levelComponents u hu N x I + levelComponents u hu N y I)]
  · congr 1
    simp only [taylorPolynomial, add_pow_char_pow, map_add, mul_add, Finset.sum_add_distrib]
  · conv_lhs => rw [eq_sum_monomial_mul_levelComponents_pow u hu N x, eq_sum_monomial_mul_levelComponents_pow u hu N y]
    simp only [add_pow_char_pow, mul_add, Finset.sum_add_distrib]

lemma mk_taylorPolynomial_one (N : ℕ) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N 1) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) 1 := by
  rw [mk_taylorPolynomial_eq_of_eq_sum u hu N 1 (fun _ : Unit => (0 : σ → ℕ)) (fun _ => 1) (by simp [monomial])]
  simp [addXPow]

lemma mk_taylorPolynomial_pBasis (N : ℕ) (m : σ) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N (u m)) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (C (u m) + X m) := by
  rw [mk_taylorPolynomial_eq_of_eq_sum u hu N (u m) (fun _ : Unit => Pi.single m 1) (fun _ => 1)
    (by simp [monomial, Pi.single_apply])]
  simp [addXPow, Pi.single_apply]

lemma lt_pow_degree_succ_of_mem_antidiagonal {J J1 J2 : σ →₀ ℕ} (h : (J1, J2) ∈ Finset.HasAntidiagonal.antidiagonal J) :
    (∀ m, J1 m < p ^ (J.degree + 1)) ∧ ∀ m, J2 m < p ^ (J.degree + 1) := by
  have h' := Finset.HasAntidiagonal.mem_antidiagonal.1 h
  refine ⟨fun m => lt_of_le_of_lt ?_ (lt_pow_degree_succ J m), fun m => lt_of_le_of_lt ?_ (lt_pow_degree_succ J m)⟩ <;>
    rw [← h'] <;> simp

noncomputable def taylorRingHom : E →+* MvPowerSeries σ E where
  toFun := taylorCoeffs u hu
  map_one' := by
    ext J
    rw [coeff_taylorCoeffs u hu 1 J J.degree (lt_pow_degree_succ J), coeff_eq_of_mk_eq (mk_taylorPolynomial_one u hu _) J (lt_pow_degree_succ J)]
  map_mul' x y := by
    ext J
    rw [coeff_taylorCoeffs u hu _ J J.degree (lt_pow_degree_succ J), coeff_eq_of_mk_eq (mk_taylorPolynomial_mul u hu _ x y) J (lt_pow_degree_succ J),
      coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨J1, J2⟩ h => ?_
    dsimp only
    rw [coeff_taylorCoeffs u hu x J1 J.degree (lt_pow_degree_succ_of_mem_antidiagonal h).1, coeff_taylorCoeffs u hu y J2 J.degree (lt_pow_degree_succ_of_mem_antidiagonal h).2]
  map_zero' := by
    ext J
    have h := coeff_eq_of_mk_eq (mk_taylorPolynomial_add u hu J.degree 0 0) J (lt_pow_degree_succ J)
    rw [add_zero, map_add] at h
    rw [coeff_taylorCoeffs u hu 0 J J.degree (lt_pow_degree_succ J), map_zero]
    linear_combination -h
  map_add' x y := by
    ext J
    rw [map_add, coeff_taylorCoeffs u hu _ J J.degree (lt_pow_degree_succ J), coeff_taylorCoeffs u hu x J J.degree (lt_pow_degree_succ J),
      coeff_taylorCoeffs u hu y J J.degree (lt_pow_degree_succ J), coeff_eq_of_mk_eq (mk_taylorPolynomial_add u hu _ x y) J (lt_pow_degree_succ J),
      map_add]

lemma taylorRingHom_apply (x : E) : taylorRingHom u hu x = taylorCoeffs u hu x := rfl

end Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

end TaylorRingHomConstruction

section TaylorMapCharacterization

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

universe u
namespace Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma constantCoeff_addXPow (e : σ → ℕ) : constantCoeff (addXPow u e) = monomial u e := by
  simp [addXPow, monomial, map_prod, map_pow]

omit hu in
lemma norm_le_one_of_isOrthonormalPBasis (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : σ) : ‖u m‖ ≤ 1 :=
  (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma isTaylorMap_taylorRingHom : IsTaylorMap u (taylorRingHom u hu) := by
  refine ⟨fun x => ?_, fun m => ?_, fun x J => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, taylorRingHom_apply,
      coeff_taylorCoeffs u hu x 0 0 (fun m => by simp [hp.out.pos]), coeff_taylorPolynomial]
    simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_addXPow]
    exact (eq_sum_monomial_mul_levelComponents_pow u hu 0 x).symm
  · ext J
    rw [taylorRingHom_apply, coeff_taylorCoeffs u hu _ J J.degree (lt_pow_degree_succ J),
      coeff_eq_of_mk_eq (mk_taylorPolynomial_pBasis u hu _ m) J (lt_pow_degree_succ J)]
  · rw [taylorRingHom_apply, coeff_taylorCoeffs u hu x J J.degree (lt_pow_degree_succ J), coeff_taylorPolynomial]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun I _ => ?_
    have h1 : ‖coeff J (addXPow u fun m => (I m : ℕ))‖ ≤ 1 :=
      coeffNormLeOne_prod _ _ (fun m _ => coeffNormLeOne_pow (coeffNormLeOne_C_add_X (norm_le_one_of_isOrthonormalPBasis u hu m) m) _) J
    have h2 := (isPowOrthonormalBasis_boxBasis_pow_succ hu J.degree).orth (levelComponents u hu J.degree x) I
    rw [← eq_sum_boxBasis_mul_levelComponents_pow] at h2
    rw [norm_mul, norm_pow]
    calc ‖coeff J (addXPow u fun m => (I m : ℕ))‖ * ‖levelComponents u hu J.degree x I‖ ^ p ^ (J.degree + 1)
        ≤ 1 * ‖x‖ := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = ‖x‖ := one_mul _

lemma coeff_eq_coeff_taylorRingHom_of_isTaylorMap (T' : E →+* MvPowerSeries σ E) (h : IsTaylorMap u T') (x : E) (J : σ →₀ ℕ) :
    coeff J (T' x) = coeff J (taylorRingHom u hu x) := by
  rw [taylorRingHom_apply, coeff_taylorCoeffs u hu x J J.degree (lt_pow_degree_succ J), coeff_taylorPolynomial]
  conv_lhs => rw [eq_sum_monomial_mul_levelComponents_pow u hu J.degree x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hT : T' (monomial u fun m => (I m : ℕ)) = addXPow u fun m => (I m : ℕ) := by
    simp [monomial, addXPow, map_prod, map_pow, h.gen]
  rw [map_mul, map_pow, hT, coeff_mul_pow_char_pow (J.degree + 1) _ _ J (lt_pow_degree_succ J), h.const]

end Desingularization.LogResolution.FiberSystems.TaylorLevelComponents

end TaylorMapCharacterization
