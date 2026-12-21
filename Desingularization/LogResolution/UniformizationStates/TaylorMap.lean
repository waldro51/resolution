module

public import Desingularization.LogResolution.UniformizationStates.PolynomialActions
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} (τ : Fin n → K)

noncomputable def polynomialTaylorMap : MvPolynomial (Fin n) k →ₐ[k] MvPowerSeries (Fin n) K :=
  MvPolynomial.aeval fun i => MvPowerSeries.C (τ i) + MvPowerSeries.X i

lemma constantCoeff_polynomialTaylorMap (P : MvPolynomial (Fin n) k) :
    MvPowerSeries.constantCoeff (polynomialTaylorMap τ P) = MvPolynomial.aeval (R := k) τ P := by
  have : (MvPowerSeries.constantCoeff (σ := Fin n) (R := K)).comp (polynomialTaylorMap τ).toRingHom =
      (MvPolynomial.aeval (R := k) τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [polynomialTaylorMap, MvPowerSeries.algebraMap_apply]
    · intro i; simp [polynomialTaylorMap]
  exact RingHom.congr_fun this P

lemma isUnit_polynomialTaylorMap (hτ : AlgebraicIndependent k τ) (P : nonZeroDivisors (MvPolynomial (Fin n) k)) :
    IsUnit (polynomialTaylorMap τ (P : MvPolynomial (Fin n) k)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polynomialTaylorMap, isUnit_iff_ne_zero]
  intro h
  have hinj := algebraicIndependent_iff_injective_aeval.1 hτ
  have : (P : MvPolynomial (Fin n) k) = 0 := hinj (by rw [h, map_zero])
  exact nonZeroDivisors.coe_ne_zero P this

noncomputable def taylorMap (hτ : AlgebraicIndependent k τ) :
    adjoin k (Set.range τ) →ₐ[k] MvPowerSeries (Fin n) K :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors (MvPolynomial (Fin n) k))
    (S := FractionRing (MvPolynomial (Fin n) k)) (isUnit_polynomialTaylorMap τ hτ)).comp
    hτ.aevalEquivField.symm.toAlgHom

def TaylorSeriesRing (n : ℕ) (K : Type u) [Field K] : Type u := MvPowerSeries (Fin n) K

noncomputable instance instCommRingTaylorSeriesRing (n : ℕ) (K : Type u) [Field K] : CommRing (TaylorSeriesRing n K) :=
  inferInstanceAs (CommRing (MvPowerSeries (Fin n) K))

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
