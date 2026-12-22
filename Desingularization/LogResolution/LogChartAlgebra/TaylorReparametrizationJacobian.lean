module

public import Desingularization.LogResolution.LogChartAlgebra.UnitJacobianParameters
public import Desingularization.LogResolution.LogChartAlgebra.LinearCoeffDerivation
public import Desingularization.CommutativeAlgebra.MonomialRowMatrix

@[expose] public section

section DerivationsOfUnits

open MvPowerSeries
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_units_mul (D : Derivation k K K) (u w : Kˣ) :
    D ((u * w : Kˣ) : K) = ((u * w : Kˣ) : K) * (D u / u + D w / w) := by
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_units_inv (D : Derivation k K K) (u : Kˣ) : D ((u⁻¹ : Kˣ) : K) = ((u⁻¹ : Kˣ) : K) * (-(D u / u)) := by
  have h1 : D ((u : K) * ((u⁻¹ : Kˣ) : K)) = 0 := by rw [Units.mul_inv]; exact D.map_one_eq_zero
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hu := u.ne_zero
  rw [Units.val_inv_eq_inv_val] at h1 ⊢
  field_simp at h1 ⊢
  linear_combination h1

theorem derivation_units_zpow (D : Derivation k K K) (u : Kˣ) (n : ℤ) :
    D ((u ^ n : Kˣ) : K) = ((u ^ n : Kˣ) : K) * ((n : K) * (D u / u)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, derivation_units_mul, ih]
    have hm := (u ^ m).ne_zero
    push_cast
    field_simp
  | pred m ih =>
    rw [zpow_sub_one, derivation_units_mul, ih, derivation_units_inv]
    have hm := (u ^ m).ne_zero
    have hu := u.ne_zero
    push_cast
    have hu' : (u : K) ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ hu
    field_simp
    ring

theorem derivation_units_prod {ι : Type} (D : Derivation k K K) (s : Finset ι) (f : ι → Kˣ) :
    D ((∏ i ∈ s, f i : Kˣ) : K) = ((∏ i ∈ s, f i : Kˣ) : K) * ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivation_units_mul, ih, Finset.sum_insert ha]
    have h1 := (∏ i ∈ s, f i).ne_zero
    have h2 := (f a).ne_zero
    rw [Units.val_mul]
    field_simp

theorem derivation_laurentMonomial (D : Derivation k K K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    D (laurentMonomial e a) = laurentMonomial e a * ∑ i, (a i : K) * (D (e i) / e i) := by
  unfold laurentMonomial
  rw [derivation_units_prod]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [derivation_units_zpow]
  have := (e i ^ a i).ne_zero
  field_simp
end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts

end DerivationsOfUnits

open MvPowerSeries
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem linearCoeff_taylorReparametrization_inl {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K) (j : Fin r') (m : σ') :
    coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inl j)) = linearCoeffDerivation τ h0 m (e' j) / e' j := by
  classical
  simp [taylorReparametrization, coeff_mul_C, coeff_one, linearCoeffDerivation, div_eq_mul_inv]

theorem linearCoeff_taylorReparametrization_inr_inl {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K) (j : Fin c') (m : σ') :
    coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inr (Sum.inl j))) = linearCoeffDerivation τ h0 m (y' j) := by
  classical
  simp [taylorReparametrization, coeff_C, linearCoeffDerivation]

theorem linearCoeff_taylorReparametrization_inr_inr {σ' : Type} {r' c' d' : ℕ} (τ : K →ₐ[k] MvPowerSeries σ' K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K) (j : Fin d') (m : σ') :
    coeff (Finsupp.single m 1) (taylorReparametrization τ e' y' W' (Sum.inr (Sum.inr j))) = linearCoeffDerivation τ h0 m (W' j) := by
  classical
  simp [taylorReparametrization, coeff_C, linearCoeffDerivation]

theorem linearCoeffDerivation_laurentMonomial {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (a : Fin r → ℤ) (m : Fin r ⊕ Fin c ⊕ Fin d) :
    linearCoeffDerivation τ hτ.1 m (laurentMonomial e a) = laurentMonomial e a * (match m with | Sum.inl i => (a i : K) | Sum.inr _ => 0) := by
  classical
  rw [derivation_laurentMonomial]
  congr 1
  rcases m with i | t
  · rw [Finset.sum_eq_single i]
    · rw [linearCoeffDerivation_apply_inl hτ, if_pos rfl, div_self (e i).ne_zero, mul_one]
    · intro i' _ hi'; rw [linearCoeffDerivation_apply_inl hτ, if_neg (by simpa [eq_comm] using hi'), zero_div, mul_zero]
    · simp
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [linearCoeffDerivation_apply_inl hτ, if_neg (by simp), zero_div, mul_zero]

theorem isUnitIn_det_of_mul_eq {R : Subalgebra k K} {σ σ' ι : Type} [Fintype σ] [Fintype σ'] [Fintype ι]
    [DecidableEq σ] [DecidableEq σ'] [DecidableEq ι]
    (M : Matrix σ σ' K) (X : Matrix σ ι K) (Y : Matrix ι σ' K) (hM : M = X * Y) (eι : σ ≃ ι) (ε : ι ≃ σ')
    (hX : Desingularization.LogRegularModels.IsUnitIn R (X.submatrix id eι).det) (hY : Desingularization.LogRegularModels.IsUnitIn R (Y.submatrix id ε).det) :
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => M i ((ε.symm.trans eι.symm).symm l))) := by
  have h1 : (Matrix.of fun i l => M i ((ε.symm.trans eι.symm).symm l)) =
      X.submatrix id eι * (Y.submatrix id ε).submatrix eι eι := by
    rw [hM]
    ext i l
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact (Fintype.sum_equiv eι _ _ (fun _ => rfl)).symm
  rw [h1, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
  exact isUnitIn_mul hX hY

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
