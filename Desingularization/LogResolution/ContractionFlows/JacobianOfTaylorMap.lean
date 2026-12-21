module

public import Desingularization.ReductionOrder.CurriedTaylor
public import Desingularization.ReductionOrder.IteratedOrderIdeal
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem

@[expose] public section

section TaylorMapInCoords

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineTaylorExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

noncomputable def jacobianMatrix : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Matrix.of fun m l => pderiv P l (β m)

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
  · have : (Matrix.of fun m l => constantCoeff (taylorMap hJ (pderiv P l (β m)))) = jacobianMatrix β := by
      ext m l; rw [Matrix.of_apply, hT'.1]; rfl
    rw [this, det_jacobianMatrix]; exact Desingularization.NilpotentDerivations.OrderIdeals.isUnit_of_hasConstantNorm hJ

noncomputable abbrev boundedSubring (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring

lemma norm_prodChoose_le_one (J I : Fin j →₀ ℕ) : ‖(Desingularization.NilpotentDerivations.OrderIdeals.prodChoose J I : P)‖ ≤ 1 := by
  rw [Desingularization.NilpotentDerivations.OrderIdeals.prodChoose, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => IsUltrametricDist.norm_natCast_le_one _ _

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
    · have hM : (Matrix.of fun m l => constantCoeff (mapSubstAlgHom hs T' (pderiv P l (β' m)))) =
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
