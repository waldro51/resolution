module

public import Desingularization.LogResolution.LogChartAlgebra.UnitJacobianParameters
public import Desingularization.LogResolution.LogChartAlgebra.DerivationsOfUnits
public import Desingularization.CommutativeAlgebra.MonomialRowMatrix

@[expose] public section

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
