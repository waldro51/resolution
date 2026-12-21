module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
public import Desingularization.LogResolution.ValuationCharts.EvalAt
public import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence

@[expose] public section

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
namespace GaussTupleHead
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem finSuccEquiv_rename_succ {R : Type u} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

theorem isGaussTuple_tail {N : ℕ} {a : Fin (N + 1) → Ω} (hG : IsGaussTuple w K.val a 1) :
    IsGaussTuple w K.val (Fin.tail a) 1 := by
  refine ⟨fun i => hG.1 i.succ, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename Fin.succ p) (d.mapDomain Fin.succ)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective _), MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

end GaussTupleHead
end Desingularization.LogResolution.PushedBall
