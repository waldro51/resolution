module

public import Desingularization.LogResolution.OrthonormalFrames.AdjoinImageIntegrality
public import Desingularization.LogResolution.OrthonormalFrames.OrthonormalExpansionNormBound
public import Desingularization.LogResolution.OrthonormalFrames.Reduction

@[expose] public section

section ReductionHom

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

noncomputable def reductionHom (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) where
  toFun F := reduction (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)
  map_one' := by
    have := reduction_C (σ := Fin m) (Q := Q) (a := 1) (by simp)
    rw [map_one, residue_one, map_one] at this; exact this
  map_mul' F G := by
    classical
    exact reduction_mul (fun I => F.2 I) (fun I => G.2 I)
  map_zero' := by
    have := reduction_C (σ := Fin m) (Q := Q) (a := 0) (by simp)
    rw [map_zero, residue_zero, map_zero] at this; exact this
  map_add' F G := reduction_add (fun I => F.2 I) (fun I => G.2 I)

theorem reductionHom_apply (F : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q) : reductionHom m Q F = reduction (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := rfl

theorem reduction_aeval {s : ℕ} (T : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (hT : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (T l))
    (G : MvPolynomial (Fin s) Q) (hG : ∀ d, ‖G.coeff d‖ ≤ 1) (Gb : MvPolynomial (Fin s) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
    (hGb : ∀ d, Gb.coeff d = residue (G.coeff d)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (MvPolynomial.aeval T G) ∧
      reduction (MvPolynomial.aeval T G) = MvPolynomial.aeval (fun l => reduction (T l)) Gb := by
  classical
  let c' : (Fin s →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q := fun d => ⟨C (G.coeff d), fun I => by
      rw [coeff_C]; split_ifs
      · exact hG d
      · simp⟩
  let T' : Fin s → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q := fun l => ⟨T l, hT l⟩
  let E' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m Q := ∑ d ∈ G.support, c' d * ∏ i ∈ d.support, T' i ^ d i
  have hE : (E' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = MvPolynomial.aeval T G := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [E', c', T', AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨hE ▸ E'.2, ?_⟩
  rw [← hE, ← reductionHom_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp only [E', map_sum, map_mul, map_prod, map_pow]
  rw [Finset.sum_subset (s₁ := Gb.support) (s₂ := G.support)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    · rw [reductionHom_apply, reduction_C (hG d), hGb, MvPowerSeries.algebraMap_apply]; rfl
  · intro d hd
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0; apply hd; rw [hGb, h0, residue_zero]
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff] at hd
    rw [hd, map_zero, zero_mul]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem liftedTaylor_eval (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK)
    (G : MvPolynomial (Fin s) E.Q) (hG : ∀ d, G.coeff d ∈ L.K') (h : MvPolynomial.eval y G ∈ L.KK) :
    liftedTaylor Z ⟨_, h⟩ = MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, hy l⟩) G := by
  classical
  have e : (⟨_, h⟩ : L.KK) = ∑ d ∈ G.support, (⟨G.coeff d, L.le₂ (hG d)⟩ : L.KK) *
      ∏ i ∈ d.support, (⟨y i, hy i⟩ : L.KK) ^ d i := by
    apply Subtype.ext
    simp only [MvPolynomial.eval_eq, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul,
      SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  rw [e, ← liftedTaylorHom_apply, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, liftedTaylorHom_apply, liftedTaylor_baseField Z ⟨G.coeff d, hG d⟩, MvPowerSeries.algebraMap_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, liftedTaylorHom_apply]
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end ReductionHom

section LiftedTaylorIntegrality

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem hasIntegralCoeffs_liftedTaylor (Z : Y.OriginHull) (x : L.KK) (hx : ‖(x : E.Q)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (liftedTaylor Z x) :=
  fun I => (norm_coeff_liftedTaylor_le Z x I).trans hx

theorem isAlgebraic_reduction_liftedTaylor (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hyW : ∀ l, InSpanOfImage L Y.S.M (y l))
    (hy : ∀ l, ‖y l‖ ≤ 1)
    (hAI : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)))
    (v : L.KK) (hv1 : ‖(v : E.Q)‖ ≤ 1)
    (halg : IsAlgebraic (Algebra.adjoin (residueSubfield L) (Set.range fun l => residue (y l))) (residue (v : E.Q))) :
    IsAlgebraic (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)))
      (reduction (liftedTaylor Z v)) := by
  classical
  set T : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩ with hTdef
  set ρ : Fin s → MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := fun l => reduction (T l) with hρdef
  obtain ⟨Pl, hP0, hPv⟩ := halg
  have hcoef : ∀ i, ∃ Qi : MvPolynomial (Fin s) (residueSubfield L),
      MvPolynomial.aeval (fun l => residue (y l)) Qi = (Pl.coeff i : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    intro i
    have h2 : (Pl.coeff i : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) ∈ (MvPolynomial.aeval (R := residueSubfield L) (fun l => residue (y l))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (Pl.coeff i).2
    obtain ⟨Qi, hQi⟩ := (AlgHom.mem_range _).1 h2
    exact ⟨Qi, hQi⟩
  choose Qs hQs using hcoef
  have hlift : ∀ i d, ∃ c : E.Q, c ∈ L.K' ∧ ‖c‖ ≤ 1 ∧ residue c = (((Qs i).coeff d : ↥(residueSubfield L)) : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    intro i d
    obtain ⟨c, hc1, hc2⟩ := (mem_residueFieldOfImage_iff L.K'.subtype _).1 ((Qs i).coeff d).2
    exact ⟨c, c.2, hc1, hc2⟩
  choose c hcK hc1 hcr using hlift
  let G : ℕ → MvPolynomial (Fin s) E.Q := fun i =>
    ∑ d ∈ (Qs i).support, MvPolynomial.monomial d (c i d)
  have hGc : ∀ i d, (G i).coeff d = if d ∈ (Qs i).support then c i d else 0 := by
    intro i d
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    split_ifs with hd
    · rw [Finset.sum_eq_single d (fun b _ hb => if_neg hb) (fun h => absurd hd h), if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => if_neg (fun (h : b = d) => hd (h ▸ hb))
  have hGK : ∀ i d, (G i).coeff d ∈ L.K' := fun i d => by
    rw [hGc]; split_ifs
    · exact hcK i d
    · exact L.K'.zero_mem
  have hG1 : ∀ i d, ‖(G i).coeff d‖ ≤ 1 := fun i d => by
    rw [hGc]; split_ifs
    · exact hc1 i d
    · simp
  have hGr : ∀ i d, (((Qs i).coeff d : residueSubfield L) : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) = residue ((G i).coeff d) := fun i d => by
    rw [hGc]; split_ifs with hd
    · rw [hcr]
    · rw [MvPolynomial.notMem_support_iff] at hd; rw [hd, residue_zero]; rfl
  have hw : ∀ i, InSpanOfImage L Y.S.M (MvPolynomial.eval y (G i)) := fun i => InSpanOfImage.eval hyW (G i) (hGK i)
  have hwK : ∀ i, MvPolynomial.eval y (G i) ∈ L.KK := fun i => mem_completeField_of_inSpanOfImage Y (hw i)
  have hwr : ∀ i, ‖MvPolynomial.eval y (G i)‖ ≤ 1 ∧
      residue (MvPolynomial.eval y (G i)) = (Pl.coeff i : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) := by
    intro i
    have := UnitBallResidue.residue_eval y hy (G i) (hG1 i) (Qs i) (fun d => hGr i d)
    exact ⟨this.1, this.2.trans (hQs i)⟩
  set N := Pl.natDegree
  let Ev : L.KK := ∑ i ∈ Finset.range (N + 1), (⟨MvPolynomial.eval y (G i), hwK i⟩ : L.KK) * v ^ i
  have hterm : ∀ i, ‖MvPolynomial.eval y (G i) * (v : E.Q) ^ i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hwr i).1 (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hv1)
  have hEvc : (Ev : E.Q) = ∑ i ∈ Finset.range (N + 1), MvPolynomial.eval y (G i) * (v : E.Q) ^ i := by
    simp [Ev]
  have hEv1 : ‖(Ev : E.Q)‖ ≤ 1 := by
    rw [hEvc]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm i
  have hEvr : residue (Ev : E.Q) = 0 := by
    rw [hEvc, residue_sum _ _ fun i _ => hterm i, ← hPv, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hwr i).1 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1),
      residue_pow hv1, (hwr i).2, Algebra.smul_def]
    rfl
  have hEvs : ‖(Ev : E.Q)‖ < 1 := (residue_eq_zero_iff hEv1).1 hEvr
  have hred0 : reduction (liftedTaylor Z Ev) = 0 :=
    (reduction_eq_zero_iff (hasIntegralCoeffs_liftedTaylor Z Ev hEv1)).2 fun I => (norm_coeff_liftedTaylor_le Z Ev I).trans_lt hEvs
  have hTint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (T l) := fun l => hasIntegralCoeffs_liftedTaylor Z _ (hy l)
  have hRA : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (MvPolynomial.aeval T (G i)) ∧ reduction (MvPolynomial.aeval T (G i)) =
      MvPolynomial.aeval ρ ((Qs i).map (residueSubfield L).subtype) := fun i =>
    reduction_aeval T hTint (G i) (hG1 i) _ (fun d => by rw [MvPolynomial.coeff_map]; exact hGr i d)
  have hθ : liftedTaylor Z Ev = ∑ i ∈ Finset.range (N + 1), MvPolynomial.aeval T (G i) * liftedTaylor Z v ^ i := by
    rw [← liftedTaylorHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, liftedTaylorHom_apply, liftedTaylorHom_apply,
      liftedTaylor_eval Z y (fun l => mem_completeField_of_inSpanOfImage Y (hyW l)) (G i) (hGK i) (hwK i)]
  let Fi : ℕ → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := fun i => ⟨MvPolynomial.aeval T (G i), (hRA i).1⟩
  let Vs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := ⟨liftedTaylor Z v, hasIntegralCoeffs_liftedTaylor Z v hv1⟩
  have hsum0 : ∑ i ∈ Finset.range (N + 1), MvPolynomial.aeval ρ ((Qs i).map (residueSubfield L).subtype) *
      reduction (liftedTaylor Z v) ^ i = 0 := by
    have h1 : ((∑ i ∈ Finset.range (N + 1), Fi i * Vs ^ i : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) =
        liftedTaylor Z Ev := by
      rw [hθ]; simp [Fi, Vs]
    rw [← hred0, ← h1, ← reductionHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, reductionHom_apply, reductionHom_apply]
    exact congrArg₂ _ (hRA i).2.symm rfl
  have hmem : ∀ i, MvPolynomial.aeval ρ ((Qs i).map (residueSubfield L).subtype) ∈
      Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ) := fun i => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  let Pρ : Polynomial (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) :=
    ∑ i ∈ Finset.range (N + 1), Polynomial.C ⟨_, hmem i⟩ * Polynomial.X ^ i
  refine ⟨Pρ, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun f => Polynomial.coeff f N) h0
    simp only [Pρ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single N (fun b _ hb => if_neg (Ne.symm hb))
      (fun h => absurd (Finset.self_mem_range_succ N) h), if_pos rfl] at hc
    have hc' : MvPolynomial.aeval ρ ((Qs N).map (residueSubfield L).subtype) = 0 := congrArg Subtype.val hc
    have hQ0 := (algebraicIndependent_iff.1 hAI) _ hc'
    have hQsEqZero : Qs N = 0 := MvPolynomial.map_injective _ Subtype.val_injective (by rw [hQ0, map_zero])
    have := hQs N
    rw [hQsEqZero, map_zero] at this
    have hlc : Pl.coeff N = 0 := Subtype.ext this.symm
    exact hP0 (Polynomial.leadingCoeff_eq_zero.1 hlc)
  · simp only [Pρ, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact hsum0
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end LiftedTaylorIntegrality
