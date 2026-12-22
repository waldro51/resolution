module

public import Desingularization.LocalUniformization.PerfectBaseField
public import Desingularization.ReductionOrder.PrimePowApprox
public import Desingularization.ReductionOrder.CurriedTaylor
public import Desingularization.ReductionOrder.IteratedOrderIdeal
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Desingularization.ReductionOrder.QuotientBasisCoordinates
public import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Desingularization.LogResolution.ContractionFlows.ScaledLineExpansion
public import Desingularization.HahnEmbedding.ResidueAutomorphism

@[expose] public section

section JacobianOfTaylorMap

section TaylorMapInCoords

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

noncomputable def jacobianMatrix : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Matrix.of fun m l => pderiv (R := P) l (β m)

lemma det_jacobianMatrix : (jacobianMatrix β).det = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianMatrix
  congr 1; ext a b; simp only [Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]

noncomputable def taylorDifference (m : Fin j) : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried (β m) - C (β m)

lemma constantCoeff_taylorDifference (m : Fin j) : constantCoeff (taylorDifference β m) = 0 := by
  simp [taylorDifference, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_taylorCurried]

lemma coeff_single_taylorDifference (m l : Fin j) : coeff (Finsupp.single l 1) (taylorDifference β m) = jacobianMatrix β m l := by
  classical
  rw [taylorDifference, map_sub, Desingularization.NilpotentDerivations.OrderIdeals.coeff_single_taylorCurried, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero]
  rfl

noncomputable def jacobianRightInverse : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)⁻¹ • (jacobianMatrix β).adjugate

variable {β} in
lemma jacobianMatrix_mul_jacobianRightInverse (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : jacobianMatrix β * jacobianRightInverse β = 1 := by
  rw [jacobianRightInverse, Matrix.mul_smul, Matrix.mul_adjugate, det_jacobianMatrix, smul_smul,
    MvPowerSeries.inv_mul_cancel _ hJ.1, one_smul]

noncomputable def taylorInverseCoords : Fin j → MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.compInverse (taylorDifference β) (jacobianMatrix β) (jacobianRightInverse β)

variable {β}

lemma constantCoeff_taylorInverseCoords_and_subst_eq_X (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    (∀ m, constantCoeff (taylorInverseCoords β m) = 0) ∧ ∀ m, subst (taylorInverseCoords β) (taylorDifference β m) = X m :=
  Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_compInverse_eq_zero_and_subst_eq_X (constantCoeff_taylorDifference β) (coeff_single_taylorDifference β) (jacobianMatrix_mul_jacobianRightInverse hJ)

lemma algebraMap_eq_C_C (a : P) :
    algebraMap P (MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a = C (C a) := by
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

noncomputable def taylorMap (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  toFun f := subst (taylorInverseCoords β) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried f)
  map_one' := by
    rw [map_one, show (1 : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = C 1 from (map_one C).symm, MvPowerSeries.subst_C]
  map_mul' f g := by rw [map_mul, subst_mul (Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (constantCoeff_taylorInverseCoords_and_subst_eq_X hJ).1)]
  map_zero' := by
    rw [map_zero, show (0 : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = C 0 from (map_zero C).symm, MvPowerSeries.subst_C]
  map_add' f g := by rw [map_add, subst_add (Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (constantCoeff_taylorInverseCoords_and_subst_eq_X hJ).1)]
  commutes' a := by
    show subst (taylorInverseCoords β) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) a)) = _
    rw [algebraMap_eq_C_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried_C, MvPowerSeries.subst_C]

lemma taylorMap_apply (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    taylorMap hJ f = subst (taylorInverseCoords β) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried f) := rfl

theorem isTaylorExpansionInCoords_taylorMap (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : IsTaylorExpansionInCoords β (taylorMap hJ) := by
  refine ⟨fun f => ?_, fun m => ?_⟩
  · rw [taylorMap_apply, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_taylorInverseCoords_and_subst_eq_X hJ).1, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_taylorCurried]
  · have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (constantCoeff_taylorInverseCoords_and_subst_eq_X hJ).1
    have e : Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried (β m) = C (β m) + taylorDifference β m := by rw [taylorDifference]; ring
    rw [taylorMap_apply, e, subst_add hs, MvPowerSeries.subst_C, (constantCoeff_taylorInverseCoords_and_subst_eq_X hJ).2 m]

theorem eq_taylorMap_of_isTaylorExpansionInCoords (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : IsTaylorExpansionInCoords β T) : T = taylorMap hJ := by
  have hT' := isTaylorExpansionInCoords_taylorMap hJ
  refine Desingularization.NilpotentDerivations.OrderIdeals.algHom_eq_of_isUnit_jacobian T (taylorMap hJ) Desingularization.NilpotentDerivations.OrderIdeals.iteratedOrderIdeal (fun M x y hx hy => by simpa [add_comm] using Desingularization.NilpotentDerivations.OrderIdeals.mul_mem_iteratedOrderIdeal_add hx hy)
    Desingularization.NilpotentDerivations.OrderIdeals.mem_iteratedOrderIdeal_zero Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_of_approx_iteratedOrderIdeal ?_ ?_ β (fun m => by rw [hT.2, hT'.2]) ?_
  · intro l K J h
    have hK : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
    have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
    rw [hK, hJ0, coeff_zero_eq_constantCoeff_apply (T (X l)), hT.1, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X]
  · intro l; rw [hT.1, hT'.1]
  · have : (Matrix.of fun m l => constantCoeff (taylorMap hJ (pderiv (R := P) l (β m)))) = jacobianMatrix β := by
      ext m l; rw [Matrix.of_apply, hT'.1]; rfl
    rw [this, det_jacobianMatrix]; exact Desingularization.NilpotentDerivations.OrderIdeals.isUnit_of_hasConstantNorm hJ

noncomputable abbrev boundedSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring

lemma norm_prodChoose_le_one (J I : Fin j →₀ ℕ) : ‖(Desingularization.NilpotentDerivations.OrderIdeals.prodChoose J I : P)‖ ≤ 1 := by
  rw [Desingularization.NilpotentDerivations.OrderIdeals.prodChoose, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s _ => IsUltrametricDist.norm_natCast_le_one _ _

lemma coeffsMem_taylorCurried {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NilpotentDerivations.OrderIdeals.CoeffsMem (boundedSubring j P) (Desingularization.NilpotentDerivations.OrderIdeals.taylorCurried f) := fun I => by
  show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs _
  refine ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun J => ?_⟩
  rw [Desingularization.NilpotentDerivations.OrderIdeals.coeff_coeff_taylorCurried, norm_mul]
  calc ‖(Desingularization.NilpotentDerivations.OrderIdeals.prodChoose J I : P)‖ * ‖coeff (J + I) f‖ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm f :=
        mul_le_mul (norm_prodChoose_le_one J I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _) (norm_nonneg _) zero_le_one
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := one_mul _

theorem hasBoundedCoeffs_coeff_taylorMap (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (K : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorMap hJ f)) := by
  have hA : ∀ m l, jacobianMatrix β m l ∈ boundedSubring j P := fun m l => by
    show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs _
    rw [jacobianMatrix, Matrix.of_apply, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hb m) l
  have hB : ∀ m l, jacobianRightInverse β m l ∈ boundedSubring j P := by
    intro m l
    let A' : Matrix (Fin j) (Fin j) (boundedSubring j P) := Matrix.of fun m l => ⟨jacobianMatrix β m l, hA m l⟩
    have hadj : (jacobianMatrix β).adjugate = (boundedSubring j P).subtype.mapMatrix A'.adjugate := by
      rw [RingHom.map_adjugate]; rfl
    rw [jacobianRightInverse, Matrix.smul_apply, hadj, smul_eq_mul]
    exact (boundedSubring j P).mul_mem (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_inv hJ) (A'.adjugate m l).2
  have hE : ∀ m, Desingularization.NilpotentDerivations.OrderIdeals.CoeffsMem (boundedSubring j P) (taylorDifference β m) := fun m =>
    Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_sub (coeffsMem_taylorCurried (hb m)) (Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_C (hb m))
  have hG : ∀ m, Desingularization.NilpotentDerivations.OrderIdeals.CoeffsMem (boundedSubring j P) (taylorInverseCoords β m) :=
    Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_compInverse (boundedSubring j P) (constantCoeff_taylorDifference β) (coeff_single_taylorDifference β) hE hA hB
  rw [taylorMap_apply]
  exact Desingularization.NilpotentDerivations.OrderIdeals.coeffsMem_subst (constantCoeff_taylorInverseCoords_and_subst_eq_X hJ).1 hG (coeffsMem_taylorCurried hf) K

theorem hasBoundedCoeffs_coeff_of_isTaylorExpansionInCoords (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : IsTaylorExpansionInCoords β T) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := by
  rw [eq_taylorMap_of_isTaylorExpansionInCoords hJ T hT]; exact hasBoundedCoeffs_coeff_taylorMap hb hJ hf K

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion

end TaylorMapInCoords

section JacobianOfTaylorMap

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

theorem jacobian_comp_of_hasBoundedCoeffs [CompleteSpace P] {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := by
  have hent : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a))) =
      (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a))) * Matrix.of fun c b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun a c => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a)).det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

lemma hasBoundedCoeffs_jacobian {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  let M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun a b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (σ' a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ a) b⟩
  have h1 : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (σ' a)).det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]; exact (M.det).2

lemma supNorm_eq_norm_constantCoeff_of_hasConstantNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.supNorm f = ‖constantCoeff f‖ :=
  le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hf.2) (by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨_, hf.2⟩ 0)

theorem hasConstantNorm_jacobian_of_isQuotientPolydisc {p : ℕ} [CompleteSpace P] {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w)
    (hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => subst w (β' m)))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := by
  have hw := hq.1
  have hwq : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := hq.2.1
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => subst w (β' m)) = subst w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w := by
    have := jacobian_comp_of_hasBoundedCoeffs (Desingularization.NilpotentDerivations.OrderIdeals.isAdmissibleSubst_zero hw) hb' le_rfl zero_lt_one
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0] at this
    exact this
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := hasBoundedCoeffs_jacobian hb'
  have hbs : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw hb
  have hs1 : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => subst w (β' m))) = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ := by
    rw [hj, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hbs ⟨_, hwq.2⟩, supNorm_eq_norm_constantCoeff_of_hasConstantNorm hwq,
      le_antisymm (Desingularization.NilpotentDerivations.OrderIdeals.supNorm_subst_le hw hb) (Desingularization.NilpotentDerivations.OrderIdeals.supNorm_le_supNorm_subst hq hb)]
  have hc1 : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => subst w (β' m))) =
      constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') * constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) := by
    rw [hj, map_mul, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero hw0]
  have hpos : 0 < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ := norm_pos_iff.2 hwq.1
  have hne : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0 := by
    intro h; apply hJ.1; rw [hc1, h, zero_mul]
  have heq : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')‖ := by
    have h := supNorm_eq_norm_constantCoeff_of_hasConstantNorm hJ
    rw [hs1, hc1, norm_mul] at h
    exact mul_right_cancel₀ hpos.ne' h
  exact ⟨hne, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I).trans heq.le⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def mapSubstAlgHom {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : HasSubst w)
    (T' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  { toRingHom := (MvPowerSeries.map (MvPowerSeries.substAlgHom hs).toRingHom).comp T'.toRingHom
    commutes' := fun a => by
      show MvPowerSeries.map (MvPowerSeries.substAlgHom hs).toRingHom (T' (algebraMap P _ a)) = _
      rw [T'.commutes, algebraMap_eq_C_C, MvPowerSeries.map_C]
      congr 1
      show MvPowerSeries.substAlgHom hs (C a) = C a
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C] }

lemma mapSubstAlgHom_apply {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : HasSubst w)
    (T' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    mapSubstAlgHom hs T' g = MvPowerSeries.map (MvPowerSeries.substAlgHom hs).toRingHom (T' g) := rfl

theorem coeff_apply_subst_eq_subst_coeff_of_isTaylorExpansionInCoords {p : ℕ} {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) (hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β'))
    {T T' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hT : IsTaylorExpansionInCoords (fun m => subst w (β' m)) T)
    (hT' : IsTaylorExpansionInCoords β' T') (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (T (subst w g)) = subst w (coeff K (T' g)) := by
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hq.1 m).2
  have hs : HasSubst w := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw0
  have key : T.comp (MvPowerSeries.substAlgHom hs) = mapSubstAlgHom hs T' := by
    refine Desingularization.NilpotentDerivations.OrderIdeals.algHom_eq_of_isUnit_jacobian (T.comp (MvPowerSeries.substAlgHom hs)) (mapSubstAlgHom hs T') Desingularization.NilpotentDerivations.OrderIdeals.iteratedOrderIdeal
      (fun M x y hx hy => by simpa [add_comm] using Desingularization.NilpotentDerivations.OrderIdeals.mul_mem_iteratedOrderIdeal_add hx hy) Desingularization.NilpotentDerivations.OrderIdeals.mem_iteratedOrderIdeal_zero Desingularization.NilpotentDerivations.OrderIdeals.mem_orderIdeal_of_approx_iteratedOrderIdeal ?_ ?_ β'
      (fun m => ?_) ?_
    · intro l K J h
      have hK : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
      have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
      rw [hK, hJ0, AlgHom.comp_apply, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hs,
        coeff_zero_eq_constantCoeff_apply (T (w l)), hT.1, coeff_zero_eq_constantCoeff_apply, hw0]
    · intro l
      rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hs, hT.1, mapSubstAlgHom_apply,
        MvPowerSeries.constantCoeff_map, hT'.1]
      show _ = MvPowerSeries.substAlgHom hs (X l)
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X hs]
    · rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_apply, hT.2, mapSubstAlgHom_apply, hT'.2, map_add,
        MvPowerSeries.map_C, MvPowerSeries.map_X]
      congr 2
      exact (MvPowerSeries.substAlgHom_apply hs (β' m)).symm
    · have hM : (Matrix.of fun m l => constantCoeff (mapSubstAlgHom hs T' (pderiv (R := P) l (β' m)))) =
          (MvPowerSeries.substAlgHom hs).toRingHom.mapMatrix (jacobianMatrix β') := by
        ext m l
        rw [Matrix.of_apply, mapSubstAlgHom_apply, MvPowerSeries.constantCoeff_map, hT'.1]
        rfl
      rw [hM, ← RingHom.map_det, det_jacobianMatrix, MvPowerSeries.isUnit_iff_constantCoeff]
      show IsUnit (constantCoeff (MvPowerSeries.substAlgHom hs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')))
      rw [MvPowerSeries.substAlgHom_apply, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero hw0]
      exact isUnit_iff_ne_zero.2 hJ'.1
  have := congrArg (fun φ => coeff K (φ g)) key
  simp only [AlgHom.comp_apply, MvPowerSeries.substAlgHom_apply, mapSubstAlgHom_apply, MvPowerSeries.coeff_map] at this
  rw [this]
  exact MvPowerSeries.substAlgHom_apply hs _

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion

end JacobianOfTaylorMap

end JacobianOfTaylorMap

section TaylorBasisCoordinates

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {S : Type*} [CommRing S] {j : ℕ}

noncomputable def axisRestrictionRingHom (i : Fin j) : MvPowerSeries (Fin j) S →+* PowerSeries S where
  toFun F := PowerSeries.mk fun n => coeff (Finsupp.single i n) F
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_one, PowerSeries.coeff_one, Finsupp.single_eq_zero]
  map_mul' F G := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp
  map_add' F G := by ext n; simp

lemma coeff_axisRestrictionRingHom (i : Fin j) (F : MvPowerSeries (Fin j) S) (n : ℕ) :
    PowerSeries.coeff n (axisRestrictionRingHom i F) = coeff (Finsupp.single i n) F := by
  simp [axisRestrictionRingHom]

end

section
variable {S : Type*} [CommRing S]

noncomputable abbrev idealSpanXPow (q : ℕ) : Ideal (PowerSeries S) := Ideal.span {PowerSeries.X ^ q}

lemma quotient_mk_idealSpanXPow_eq_zero_iff {q : ℕ} (φ : PowerSeries S) :
    Ideal.Quotient.mk (idealSpanXPow q) φ = 0 ↔ ∀ n < q, PowerSeries.coeff n φ = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

lemma quotient_mk_idealSpanXPow_eq_iff {q : ℕ} (φ ψ : PowerSeries S) :
    Ideal.Quotient.mk (idealSpanXPow q) φ = Ideal.Quotient.mk (idealSpanXPow q) ψ ↔
      ∀ n < q, PowerSeries.coeff n φ = PowerSeries.coeff n ψ := by
  rw [← sub_eq_zero, ← map_sub, quotient_mk_idealSpanXPow_eq_zero_iff]
  simp only [map_sub, sub_eq_zero]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma eq_zero_of_sum_subst_mul_eq_zero (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) {c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i))
    (h : ∑ i, subst w (c i) * bas i = 0) : c = 0 := by
  funext i
  have := hQ.hiso c hc i
  rw [h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hc i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))

lemma eq_of_sum_subst_mul_eq (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) {c c' : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i))
    (hc' : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c' i)) (h : ∑ i, subst w (c i) * bas i = ∑ i, subst w (c' i) * bas i) :
    c = c' := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero (fun m => (hQ.hw m).2)
  have e := eq_zero_of_sum_subst_mul_eq_zero hQ (c := c - c') (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hc i) (hc' i)) (by
    simp only [Pi.sub_apply, ← MvPowerSeries.substAlgHom_apply hs, map_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [MvPowerSeries.substAlgHom_apply hs]
    rw [h, sub_self])
  funext i
  exact sub_eq_zero.1 (congrFun e i)

noncomputable def substRingHom (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hw : ∀ m, constantCoeff (w m) = 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (MvPowerSeries.substAlgHom (Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw)).toRingHom

lemma substRingHom_apply (hw : ∀ m, constantCoeff (w m) = 0) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : substRingHom w hw g = subst w g := by
  simp [substRingHom, MvPowerSeries.substAlgHom_apply]

def CoeffIsBounded (φ : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Prop := ∀ n, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.coeff n φ)

lemma coeffIsBounded_sub {φ ψ : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (h1 : CoeffIsBounded φ) (h2 : CoeffIsBounded ψ) : CoeffIsBounded (φ - ψ) :=
  fun n => by rw [map_sub]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (h1 n) (h2 n)

lemma coeffIsBounded_mul {φ ψ : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (h1 : CoeffIsBounded φ) (h2 : CoeffIsBounded ψ) : CoeffIsBounded (φ * ψ) :=
  fun n => by
    rw [PowerSeries.coeff_mul]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun x _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (h1 _) (h2 _)

lemma coeffIsBounded_C {a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) : CoeffIsBounded (PowerSeries.C a) :=
  fun n => by rw [PowerSeries.coeff_C]; split_ifs; exacts [ha, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]

lemma coeffIsBounded_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (h : ∀ i ∈ s, CoeffIsBounded (f i)) :
    CoeffIsBounded (∑ i ∈ s, f i) := fun n => by
  rw [map_sum]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i hi => h i hi n

lemma quotient_mk_eq_zero_of_sum_map_mul_eq_zero (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (q : ℕ) (z : Fin d → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hz : ∀ r, CoeffIsBounded (z r))
    (h : ∑ r, Ideal.Quotient.mk (idealSpanXPow q) (PowerSeries.map (substRingHom w fun m => (hQ.hw m).2) (z r)) *
      Ideal.Quotient.mk (idealSpanXPow q) (PowerSeries.C (bas r)) = 0) :
    ∀ r, Ideal.Quotient.mk (idealSpanXPow q) (z r) = 0 := by
  simp only [← map_mul] at h
  rw [← map_sum, quotient_mk_idealSpanXPow_eq_zero_iff] at h
  simp only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, substRingHom_apply] at h
  intro r
  rw [quotient_mk_idealSpanXPow_eq_zero_iff]
  intro n hn
  exact congrFun (eq_zero_of_sum_subst_mul_eq_zero hQ (c := fun r => PowerSeries.coeff n (z r)) (fun r => hz r n) (h n hn)) r

end

section
variable {R' A : Type*} [CommRing R'] [CommRing A] {d : ℕ}

lemma sum_map_mul_sum_eq_sum_map_matrix_mul (ω : R' →+* A) (X Y : Matrix (Fin d) (Fin d) R') (γ : Fin d → A) (t : Fin d) :
    ∑ s, ω (Y s t) * ∑ r, ω (X r s) * γ r = ∑ r, ω ((X * Y) r t) * γ r := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

noncomputable def taylorBasisCoordMatrix (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) :
    Matrix (Fin d) (Fin d) (PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  Matrix.of fun s t => PowerSeries.mk fun n => Desingularization.NilpotentDerivations.OrderIdeals.coordinates w bas (coeff (Finsupp.single i n) (T (bas t))) s

variable {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j}

lemma coeffIsBounded_taylorBasisCoordMatrix (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (s t : Fin d) :
    CoeffIsBounded (taylorBasisCoordMatrix w bas T i s t) := fun n => by
  simp only [taylorBasisCoordMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
  exact (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ (hTb _ (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)) _)).1 s

lemma axisRestrictionRingHom_apply_basis (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f))) (t : Fin d) :
    axisRestrictionRingHom i (T (bas t)) = ∑ s, PowerSeries.map (substRingHom w fun m => (hQ.hw m).2) (taylorBasisCoordMatrix w bas T i s t) *
      PowerSeries.C (bas s) := by
  refine PowerSeries.ext fun n => ?_
  simp only [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, substRingHom_apply, coeff_axisRestrictionRingHom, taylorBasisCoordMatrix,
    Matrix.of_apply, PowerSeries.coeff_mk]
  exact (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ (hTb _ (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)) _)).2

lemma coordinates_basis (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (t : Fin d) : Desingularization.NilpotentDerivations.OrderIdeals.coordinates w bas (bas t) = Pi.single t 1 := by
  have hw : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.hw m).2
  have hb := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)
  refine eq_of_sum_subst_mul_eq hQ (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ hb).1 (fun s => ?_) ?_
  · rw [Pi.single_apply]; split_ifs; exacts [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]
  · rw [← (Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ hb).2]
    rw [Finset.sum_eq_single t (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ← substRingHom_apply hw, map_zero,
      zero_mul]) (by simp), Pi.single_eq_same, ← substRingHom_apply hw, map_one, one_mul]

lemma isUnit_det_taylorBasisCoordMatrix (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas) (hT0 : ∀ f, constantCoeff (T f) = f) :
    IsUnit (taylorBasisCoordMatrix w bas T i).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  have : (PowerSeries.constantCoeff (R := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).mapMatrix (taylorBasisCoordMatrix w bas T i) = 1 := by
    refine Matrix.ext fun s t => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, taylorBasisCoordMatrix, Matrix.of_apply,
      PowerSeries.constantCoeff_mk, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hT0,
      coordinates_basis hQ, Pi.single_apply, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact isUnit_one

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}

theorem isKilledByHasseDerivatives_subst_relNorm {p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas)
    {T T' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (i : Fin j)
    (hT0 : ∀ f, constantCoeff (T f) = f)
    (hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)))
    (hT'b : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T' g)))
    (hcomp : ∀ g K, coeff K (T (subst w g)) = subst w (coeff K (T' g)))
    {N : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hk : Desingularization.LogResolution.ArtinSchreierFlows.IsKilledByHasseDerivatives T i (p ^ N) f) :
    Desingularization.LogResolution.ArtinSchreierFlows.IsKilledByHasseDerivatives T i (p ^ N) (subst w (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) := by
  have hw : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.hw m).2
  let π := Ideal.Quotient.mk (idealSpanXPow (S := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (p ^ N))
  let ω : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →+* _ := π.comp (PowerSeries.map (substRingHom w hw))
  let γ : Fin d → _ := fun r => π (PowerSeries.C (bas r))
  let M := Desingularization.NilpotentDerivations.OrderIdeals.mulMatrix w bas f
  let B := taylorBasisCoordMatrix w bas T i
  let Mc := M.map PowerSeries.C
  let ψ' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (axisRestrictionRingHom i).comp T'.toRingHom
  let M' := M.map ψ'
  have hbas : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas s) := fun s => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas s)
  have hMd : ∀ t, (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M s t)) ∧ f * bas t = ∑ s, subst w (M s t) * bas s :=
    fun t => Desingularization.NilpotentDerivations.OrderIdeals.isCoordinates_coordinates hQ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf (hbas t))
  have hcomp' : ∀ g, axisRestrictionRingHom i (T (subst w g)) = PowerSeries.map (substRingHom w hw) (axisRestrictionRingHom i (T' g)) :=
    fun g => PowerSeries.ext fun n => by
      rw [coeff_axisRestrictionRingHom, PowerSeries.coeff_map, coeff_axisRestrictionRingHom, hcomp, substRingHom_apply]
  have E1 : π (axisRestrictionRingHom i (T f)) = π (PowerSeries.C f) := by
    rw [quotient_mk_idealSpanXPow_eq_iff]
    intro n hn
    rw [coeff_axisRestrictionRingHom, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [if_pos rfl, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hT0]
    · rw [if_neg hn0.ne', hk n hn0 hn]
  have hβ : ∀ t, π (axisRestrictionRingHom i (T (bas t))) = ∑ s, ω (B s t) * γ s := fun t => by
    rw [axisRestrictionRingHom_apply_basis hQ hTb t, map_sum]
    simp only [map_mul]
    rfl
  have E2 : ∀ s, π (PowerSeries.C f) * γ s = ∑ r, ω (Mc r s) * γ r := fun s => by
    show π (PowerSeries.C f) * π (PowerSeries.C (bas s)) =
      ∑ r, π (PowerSeries.map (substRingHom w hw) (PowerSeries.C (M r s))) * π (PowerSeries.C (bas r))
    rw [← map_mul, ← map_mul, (hMd s).2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, PowerSeries.map_C, substRingHom_apply]
  have E3 : ∀ t, axisRestrictionRingHom i (T (f * bas t)) =
      ∑ s, PowerSeries.map (substRingHom w hw) (M' s t) * axisRestrictionRingHom i (T (bas s)) := fun t => by
    rw [(hMd t).2, map_sum, map_sum]
    simp only [map_mul, hcomp']
    rfl
  have hcol : ∀ t, ∑ r, ω ((Mc * B) r t) * γ r = ∑ r, ω ((B * M') r t) * γ r := fun t => by
    rw [← sum_map_mul_sum_eq_sum_map_matrix_mul, ← sum_map_mul_sum_eq_sum_map_matrix_mul]
    have h1 : π (axisRestrictionRingHom i (T (f * bas t))) = π (PowerSeries.C f) * π (axisRestrictionRingHom i (T (bas t))) := by
      rw [map_mul, map_mul, map_mul, E1]
    calc ∑ s, ω (B s t) * ∑ r, ω (Mc r s) * γ r
        = π (PowerSeries.C f) * π (axisRestrictionRingHom i (T (bas t))) := by
          rw [hβ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [← E2]; ring
      _ = π (axisRestrictionRingHom i (T (f * bas t))) := h1.symm
      _ = ∑ s, ω (M' s t) * ∑ r, ω (B r s) * γ r := by
          rw [E3, map_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hβ]; rfl
  have hM' : ∀ s t, CoeffIsBounded (M' s t) := fun s t n => by
    show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.coeff n (axisRestrictionRingHom i (T' (M s t))))
    rw [coeff_axisRestrictionRingHom]
    exact hT'b _ ((hMd t).1 s) _
  have hz : ∀ t r, π ((Mc * B) r t) = π ((B * M') r t) := by
    intro t
    have := quotient_mk_eq_zero_of_sum_map_mul_eq_zero hQ (p ^ N) (fun r => (Mc * B) r t - (B * M') r t)
      (fun r => coeffIsBounded_sub
        (by rw [Matrix.mul_apply]; exact coeffIsBounded_sum _ _ fun s _ =>
          coeffIsBounded_mul (coeffIsBounded_C ((hMd s).1 r)) (coeffIsBounded_taylorBasisCoordMatrix hQ hTb s t))
        (by rw [Matrix.mul_apply]; exact coeffIsBounded_sum _ _ fun s _ =>
          coeffIsBounded_mul (coeffIsBounded_taylorBasisCoordMatrix hQ hTb r s) (hM' s t)))
      (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 (hcol t))
    intro r
    exact sub_eq_zero.1 (by rw [← map_sub]; exact this r)
  have hmat : π.mapMatrix (Mc * B) = π.mapMatrix (B * M') := Matrix.ext fun r t => hz t r
  have hdet := congrArg Matrix.det hmat
  rw [map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, ← RingHom.map_det,
    ← RingHom.map_det] at hdet
  have hu : IsUnit (π B.det) := (isUnit_det_taylorBasisCoordMatrix hQ hT0).map π
  have hN : π (PowerSeries.C (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) = π (axisRestrictionRingHom i (T' (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f))) := by
    have e1 : Mc.det = PowerSeries.C (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f) := by rw [Desingularization.NilpotentDerivations.OrderIdeals.relNorm, RingHom.map_det]; rfl
    have e2 : M'.det = axisRestrictionRingHom i (T' (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) := by
      rw [Desingularization.NilpotentDerivations.OrderIdeals.relNorm, show axisRestrictionRingHom i (T' (Desingularization.NilpotentDerivations.OrderIdeals.mulMatrix w bas f).det) = ψ' (Desingularization.NilpotentDerivations.OrderIdeals.mulMatrix w bas f).det from rfl, RingHom.map_det]
      rfl
    rw [← e1, ← e2]
    rw [mul_comm (π B.det)] at hdet
    exact hu.mul_right_cancel hdet
  rw [quotient_mk_idealSpanXPow_eq_iff] at hN
  intro n hn0 hnq
  rw [← coeff_axisRestrictionRingHom, hcomp', PowerSeries.coeff_map, ← hN n hnq, PowerSeries.coeff_C, if_neg hn0.ne',
    map_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion

end TaylorBasisCoordinates

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion Desingularization.NilpotentDerivations.OrderIdeals

theorem existsOrderFunctionOfVisibleFlow_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsOrderFunctionOfVisibleFlow k p := by
  intro j P _ _ _ β β' w T i lam U hBig hq hβ' hJ hT _hlam hU hUl hUn
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, e, c, hc1, hrad⟩ := id hq
  have hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas := ⟨hw, hbas, hdec, hiso⟩
  have hβeq : β = fun m => subst w (β' m) := funext fun m => (hβ' m).2
  subst hβeq
  have hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) := fun m => (hβ' m).1
  have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := hasConstantNorm_jacobian_of_isQuotientPolydisc hq hb' hJ
  have hT' : IsTaylorExpansionInCoords β' (taylorMap hJ') := isTaylorExpansionInCoords_taylorMap hJ'
  have hbβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w (β' m)) := fun m => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw (hb' m)
  have hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := fun f hf K => hasBoundedCoeffs_coeff_of_isTaylorExpansionInCoords hbβ hJ T hT hf K
  have hT'b : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorMap hJ' g)) := fun g hg K =>
    hasBoundedCoeffs_coeff_taylorMap hb' hJ' hg K
  have hcomp := coeff_apply_subst_eq_subst_coeff_of_isTaylorExpansionInCoords hq hJ' hT hT'
  have hc0 : 0 ≤ c := by
    obtain ⟨g, _, hb⟩ := hrad 0 (fun I => by simp)
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans hb
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨cc, _, h1⟩ := hdec 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
    simp at h1
  have hr : Desingularization.NilpotentDerivations.OrderIdeals.PowApproxByPullback w (p ^ (e + d)) c := Desingularization.NilpotentDerivations.OrderIdeals.powApproxByPullback_prime_pow_add hw hc0 hc1.le hrad d
  have hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0 := fun m => (hU m).1
  have hUi : ∀ m, Desingularization.NilpotentDerivations.OrderIdeals.HasIntegralCoeffs (U m) := fun m => (hU m).2
  have hqk : p ^ (e + d) = p ^ (e + d) := rfl
  refine ⟨Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder w U (p ^ (e + d)) c, fun f g hf hg => ⟨Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder_mul hq hU0 hUi hr hc1 hqk hf hg,
    Desingularization.NilpotentDerivations.OrderIdeals.min_reductionLineOrder_le_add hq hU0 hUi hr hc1 hqk hf hg⟩, fun f hf => Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder_eq_zero_iff hq hU0 hUi hr hc1 hqk hf,
    fun f hf hs => Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder_eq_top_of_forall_norm_coeff_lt_one hq hU0 hUi hr hc1 hqk hf hs, ?_, Desingularization.NilpotentDerivations.OrderIdeals.exists_reductionLineOrder_X_ne_top hq hU0 hUi hr hc1 hqk hUn⟩
  intro N f hf hk m hm
  have hkN := isKilledByHasseDerivatives_subst_relNorm hQ i hT.1 hTb hT'b hcomp (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs hf) hk
  have hx := coeff_scaledLineAlgHom_eq_zero_of_isKilledByHasseDerivatives hT hJ.1 i lam hkN
  rw [scaledLineAlgHom_subst (fun m => (hw m).2) hT hJ'.1 hU0 hUl] at hx
  have hrel := Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder_eq_of_isCloseCoeffwise (Desingularization.NilpotentDerivations.OrderIdeals.isCloseCoeffwise_subst_relNorm_pow hQ hU0 hUi hr hc1 hf)
  rw [Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder_pow (Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_subst_of_norm_coeff_le_one hU0 hUi (Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_relNorm hQ hf)), Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder_pow (Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_lineRestriction hq hU0 hUi hr hf)] at hrel
  have hm' : Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder (Desingularization.NilpotentDerivations.OrderIdeals.lineRestriction w U (p ^ (e + d)) c f) = m := hm
  rw [hm'] at hrel
  have hq0 : (p ^ (e + d) : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hfin : Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder (subst U (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) ≠ ⊤ := by
    intro htop
    rw [htop, ENat.mul_top (by exact_mod_cast hq0)] at hrel
    have e2 : (d : ℕ∞) * m = ((d * m : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e2] at hrel
    exact ENat.coe_ne_top _ hrel.symm
  obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hm'] at hrel
  have hnat : p ^ (e + d) * m' = d * m := by exact_mod_cast hrel
  exact Desingularization.NilpotentDerivations.OrderIdeals.pow_dvd_of_mul_eq_pow_mul (Fact.out : p.Prime) hd (by omega) hnat.symm (Desingularization.NilpotentDerivations.OrderIdeals.dvd_reductionOrder_of_coeff_eq_zero hx hm'.symm)

end Desingularization.LogResolution.ArtinSchreierFlows
