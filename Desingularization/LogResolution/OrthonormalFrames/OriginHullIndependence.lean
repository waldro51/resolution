module

public import Desingularization.LogResolution.OrthonormalFrames.AdjoinImageIntegrality
public import Desingularization.LogResolution.OrthonormalFrames.OrthonormalExpansionNormBound
public import Desingularization.LogResolution.OrthonormalFrames.Reduction
public import Desingularization.LogResolution.OrthonormalFrames.InSpanOfImage
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesEvaluation

@[expose] public section

section LiftedTaylorIntegrality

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
    have hc := congrArg (fun f => AddMonoidAlgebra.coeff f N) h0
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

end LiftedTaylorIntegrality

section CoeffsInUnitBall

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

namespace LiftedTaylor
section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type}

def CoeffsInUnitBall (F : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I F‖ ≤ 1

lemma coeffsInUnitBall_C {a : Q} (ha : ‖a‖ ≤ 1) : CoeffsInUnitBall (C a : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

lemma coeffsInUnitBall_one : CoeffsInUnitBall (1 : MvPowerSeries σ Q) := by
  simpa using coeffsInUnitBall_C (σ := σ) (a := (1 : Q)) (by simp)

lemma coeffsInUnitBall_zero : CoeffsInUnitBall (0 : MvPowerSeries σ Q) := fun I => by simp

lemma coeffsInUnitBall_add {F G : MvPowerSeries σ Q} (hF : CoeffsInUnitBall F) (hG : CoeffsInUnitBall G) : CoeffsInUnitBall (F + G) := fun I => by
  rw [map_add]
  exact norm_add_le_one (hF I) (hG I)

lemma coeffsInUnitBall_mul {F G : MvPowerSeries σ Q} (hF : CoeffsInUnitBall F) (hG : CoeffsInUnitBall G) : CoeffsInUnitBall (F * G) := fun I => by
  classical
  rw [coeff_mul]
  exact (UnitBallResidue.norm_sum_le_one_and_residue_sum _ _ fun p _ => norm_mul_le_one (hF p.1) (hG p.2)).1

lemma reduction_one : reduction (1 : MvPowerSeries σ Q) = 1 := by
  have h := reduction_C (σ := σ) (a := (1 : Q)) (by simp)
  rwa [map_one, residue_one, map_one] at h

lemma reduction_zero : reduction (0 : MvPowerSeries σ Q) = 0 := by
  ext I
  change residue (coeff I (0 : MvPowerSeries σ Q)) = coeff I (0 : MvPowerSeries σ (Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
  simp [residue_zero]

lemma coeffsInUnitBall_prod_and_reduction_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, CoeffsInUnitBall (f i)) :
    CoeffsInUnitBall (∏ i ∈ s, f i) ∧ reduction (∏ i ∈ s, f i) = ∏ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨coeffsInUnitBall_one, reduction_one⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨coeffsInUnitBall_mul h1 i1, by rw [reduction_mul h1 i1, i2]⟩

lemma coeffsInUnitBall_sum_and_reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i ∈ s, CoeffsInUnitBall (f i)) :
    CoeffsInUnitBall (∑ i ∈ s, f i) ∧ reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨coeffsInUnitBall_zero, reduction_zero⟩
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨coeffsInUnitBall_add h1 i1, by rw [reduction_add h1 i1, i2]⟩

lemma coeffsInUnitBall_pow_and_reduction_pow {F : MvPowerSeries σ Q} (hF : CoeffsInUnitBall F) (n : ℕ) : CoeffsInUnitBall (F ^ n) ∧ reduction (F ^ n) = reduction F ^ n := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨coeffsInUnitBall_one, reduction_one⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨coeffsInUnitBall_mul ih.1 hF, by rw [reduction_mul ih.1 hF, ih.2]⟩

theorem reduction_aeval {τ : Type} (f : τ → MvPowerSeries σ Q) (hf : ∀ l, CoeffsInUnitBall (f l))
    (G : MvPolynomial τ Q) (hG : ∀ d, ‖G.coeff d‖ ≤ 1) (P : MvPolynomial τ (Desingularization.NonarchimedeanAnalysis.NormResidueField Q))
    (hP : ∀ d, P.coeff d = residue (G.coeff d)) :
    CoeffsInUnitBall (MvPolynomial.aeval f G) ∧
      reduction (MvPolynomial.aeval f G) = MvPolynomial.aeval (fun l => reduction (f l)) P := by
  classical
  have e1 : MvPolynomial.aeval f G =
      ∑ d ∈ G.support ∪ P.support, C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [MvPolynomial.aeval_def, UnitBallResidue.eval₂_eq_sum_of_support_subset _ _ _ (G.support ∪ P.support) Finset.subset_union_left]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have e2 : MvPolynomial.aeval (fun l => reduction (f l)) P =
      ∑ d ∈ G.support ∪ P.support, C (P.coeff d) * ∏ i ∈ d.support, reduction (f i) ^ d i := by
    rw [MvPolynomial.aeval_def, UnitBallResidue.eval₂_eq_sum_of_support_subset _ _ _ (G.support ∪ P.support) Finset.subset_union_right]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have ht : ∀ d : τ →₀ ℕ, CoeffsInUnitBall (C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i) ∧
      reduction (C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i) =
        C (P.coeff d) * ∏ i ∈ d.support, reduction (f i) ^ d i := by
    intro d
    have hp := coeffsInUnitBall_prod_and_reduction_prod d.support (fun i => f i ^ d i) fun i _ => (coeffsInUnitBall_pow_and_reduction_pow (hf i) (d i)).1
    refine ⟨coeffsInUnitBall_mul (coeffsInUnitBall_C (hG d)) hp.1, ?_⟩
    rw [reduction_mul (coeffsInUnitBall_C (hG d)) hp.1, reduction_C (hG d), hp.2, hP d]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (coeffsInUnitBall_pow_and_reduction_pow (hf i) (d i)).2
  have hs := coeffsInUnitBall_sum_and_reduction_sum (G.support ∪ P.support) _ fun d _ => (ht d).1
  rw [e1, e2]
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  exact Finset.sum_congr rfl fun d _ => (ht d).2
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {M : IntermediateField k K}

theorem exists_common_pointEmbedding_combination : ∀ (N : ℕ) (x : Fin N → E.Q), (∀ b, InSpanOfImage L M (x b)) →
    ∃ (r : ℕ) (A : Fin N → Fin r → E.Q) (g : Fin r → M), (∀ b l, A b l ∈ L.K') ∧
      ∀ b, x b = ∑ l, A b l * L.η (g l)
  | 0, _, _ => ⟨0, fun b => b.elim0, Fin.elim0, fun b => b.elim0, fun b => b.elim0⟩
  | N + 1, x, hx => by
    obtain ⟨r0, a0, g0, ha0, h0⟩ := hx 0
    obtain ⟨r, A, g, hA, hr⟩ := exists_common_pointEmbedding_combination N (Fin.tail x) fun b => hx b.succ
    refine ⟨r0 + r, Fin.cons (α := fun _ => Fin (r0 + r) → E.Q) (Fin.append a0 0)
      (fun b => Fin.append 0 (A b)), Fin.append g0 g, ?_, ?_⟩
    · intro b l
      refine Fin.cases ?_ (fun b => ?_) b <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;>
        simp [Fin.append_left, Fin.append_right, ha0, hA]
    · intro b
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [h0, Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
      · rw [show x b.succ = Fin.tail x b from rfl, hr b, Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
end
end LiftedTaylor
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end CoeffsInUnitBall

section LiftedTaylorEvaluation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

namespace LiftedTaylor
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem liftedTaylor_prod_pow (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK) (J : Fin s →₀ ℕ) :
    liftedTaylor Z ⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ =
      ∏ i ∈ J.support, liftedTaylor Z ⟨y i, hy i⟩ ^ J i := by
  have e : (⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ : L.KK) =
      ∏ i ∈ J.support, (⟨y i, hy i⟩ : L.KK) ^ J i := by
    apply Subtype.ext; simp
  rw [e, ← liftedTaylorHom_apply, map_prod]
  simp only [map_pow, liftedTaylorHom_apply]

theorem aeval_liftedTaylor_eq_sum (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hy : ∀ l, y l ∈ L.KK)
    (G : MvPolynomial (Fin s) E.Q) :
    MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, hy l⟩) G =
      ∑ J ∈ G.support, G.coeff J •
        liftedTaylor Z ⟨∏ i ∈ J.support, y i ^ J i, prod_mem fun i _ => pow_mem (hy i) _⟩ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [liftedTaylor_prod_pow, smul_eq_C_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem isRestricted_liftedTaylor (Z : Y.OriginHull) {x : E.Q} (hx : InSpanOfImage L Y.S.M x) (hK : x ∈ L.KK) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (liftedTaylor Z ⟨x, hK⟩) := by
  obtain ⟨r, a, g, ha, hxe⟩ := hx
  rw [liftedTaylor_eq_sum_smul_expansion Z a (fun i => baseField_le_firstVarsField L (ha i)) (fun i => (g i : K)) ⟨x, hK⟩ hxe]
  exact Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_sum _ _ fun i _ =>
    Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_smul _ (Z.H.restr _)

theorem isRestricted_aeval_liftedTaylor (Z : Y.OriginHull) {s : ℕ} (y : Fin s → E.Q) (hyW : ∀ l, InSpanOfImage L Y.S.M (y l))
    (G : MvPolynomial (Fin s) E.Q) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G) := by
  rw [aeval_liftedTaylor_eq_sum Z y (fun l => mem_completeField_of_inSpanOfImage Y (hyW l)) G]
  exact Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_sum _ _ fun J _ => Desingularization.LogResolution.AnalyticFrames.GenericExpansion.isRestricted_smul _
    (isRestricted_liftedTaylor Z (InSpanOfImage.prod _ _ fun i _ => (hyW i).pow _) _)

theorem norm_coeff_le_supNorm_aeval_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G) := by
  classical
  by_cases hI : I ∈ G.support
  swap
  · rw [MvPolynomial.notMem_support_iff.mp hI, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  let e := G.support.equivFin
  let Jb : Fin G.support.card → (Fin s →₀ ℕ) := fun b => (e.symm b : Fin s →₀ ℕ)
  have hJinj : Function.Injective Jb := fun a b h => e.symm.injective (Subtype.ext h)
  have hmW : ∀ J : Fin s →₀ ℕ, InSpanOfImage L Y.S.M (∏ i ∈ J.support, y i ^ J i) :=
    fun J => InSpanOfImage.prod _ _ fun i _ => (hyW i).pow _
  obtain ⟨r, A, g, hA, hrep⟩ := exists_common_pointEmbedding_combination _ (fun b => ∏ i ∈ (Jb b).support, y i ^ (Jb b) i)
    fun b => hmW _
  have hAj : ∀ b l, A b l ∈ L.Kj := fun b l => baseField_le_firstVarsField L (hA b l)
  have hONb : ∀ y' : Fin G.support.card → E.Q, (∀ b, y' b ∈ L.Kj) → ∀ a,
      ‖y' a‖ ≤ ‖∑ b, y' b * ∑ l, A b l * L.η (g l)‖ := by
    intro y' hy' a
    have hs : ∑ b, y' b * ∑ l, A b l * L.η (g l) =
        ∑ b, y' b * ∏ i ∈ (Jb b).support, y i ^ (Jb b) i :=
      Finset.sum_congr rfl fun b _ => by rw [← hrep b]
    rw [hs]
    let G' : MvPolynomial (Fin s) E.Q := ∑ b, MvPolynomial.monomial (Jb b) (y' b)
    have hc : ∀ J, G'.coeff J = ∑ b, if Jb b = J then y' b else 0 := fun J => by
      simp only [G', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hca : G'.coeff (Jb a) = y' a := by
      rw [hc, Finset.sum_eq_single a (fun b _ hb => if_neg (fun h => hb (hJinj h)))
        (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]
    have hev : MvPolynomial.eval y G' = ∑ b, y' b * ∏ i ∈ (Jb b).support, y i ^ (Jb b) i := by
      simp only [G', map_sum, MvPolynomial.eval_monomial]; rfl
    have := norm_coeff_le_norm_eval_of_mem_firstVarsField hv y hy hON G' (fun J => by
      rw [hc]; exact sum_mem fun b _ => by split_ifs; exacts [hy' b, L.Kj.zero_mem]) (Jb a)
    rwa [hca, hev] at this
  have key := norm_le_supNorm_sum_smul_expansion_of_orthonormal hJ Z hv g A hAj hONb (fun b => G.coeff (Jb b)) (e ⟨I, hI⟩)
  have hJI : Jb (e ⟨I, hI⟩) = I := by simp [Jb]
  rw [hJI] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [aeval_liftedTaylor_eq_sum Z y (fun l => mem_completeField_of_inSpanOfImage Y (hyW l)) G]
  have hth : ∀ b, ∑ l, A b l • Z.H.ex ⟨(g l : K), trivial⟩ =
      liftedTaylor Z ⟨∏ i ∈ (Jb b).support, y i ^ (Jb b) i,
        prod_mem fun i _ => pow_mem (mem_completeField_of_inSpanOfImage Y (hyW i)) _⟩ := fun b =>
    (liftedTaylor_eq_sum_smul_expansion Z (A b) (hAj b) (fun l => (g l : K)) _ (hrep b)).symm
  simp only [hth]
  rw [← Finset.sum_coe_sort G.support]
  exact Fintype.sum_equiv e.symm _ _ (fun b => rfl)

theorem algebraicIndependent_reduction_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)) := by
  classical
  rw [algebraicIndependent_iff]
  intro Pp hP
  by_contra hP0
  obtain ⟨I0, hI0⟩ := MvPolynomial.ne_zero_iff.1 hP0
  choose lf hlf1 hlf2 using fun r : Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q => exists_residue_eq r
  let G : MvPolynomial (Fin s) E.Q := ∑ d ∈ Pp.support, MvPolynomial.monomial d (lf (Pp.coeff d))
  have hGc : ∀ d, G.coeff d = if d ∈ Pp.support then lf (Pp.coeff d) else 0 := fun d => by
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hG1 : ∀ d, ‖G.coeff d‖ ≤ 1 := fun d => by
    rw [hGc]; split_ifs
    · exact hlf1 _
    · simp
  have hGP : ∀ d, Pp.coeff d = residue (G.coeff d) := fun d => by
    rw [hGc]; split_ifs with h
    · exact (hlf2 _).symm
    · rw [residue_zero]; exact MvPolynomial.notMem_support_iff.mp h
  have hθ : ∀ l, CoeffsInUnitBall (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) := fun l I =>
    (norm_coeff_liftedTaylor_le Z _ I).trans (hy l)
  obtain ⟨hFi, hFr⟩ := reduction_aeval _ hθ G hG1 Pp hGP
  have hlt := (reduction_eq_zero_iff hFi).1 (hFr.trans hP)
  have hlb := norm_coeff_le_supNorm_aeval_liftedTaylor hJ Z hv y hyW hy hON G I0
  have hn1 : ‖G.coeff I0‖ = 1 := norm_eq_one_of_residue_ne_zero (hG1 I0) (by rw [← hGP]; exact hI0)
  rw [hn1] at hlb
  by_cases hF0 : MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G = 0
  · rw [hF0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hlb; linarith
  obtain ⟨I, hI⟩ := Desingularization.LogResolution.AnalyticFrames.GenericExpansion.exists_norm_coeff_eq_supNorm (isRestricted_aeval_liftedTaylor Z y hyW G) hF0
  linarith [hlt I]
end
end LiftedTaylor
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end LiftedTaylorEvaluation

section LiftedTaylorIndependence

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem norm_coeff_le_supNorm_aeval_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G) :=
  Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.LiftedTaylor.norm_coeff_le_supNorm_aeval_liftedTaylor hJ Z hv y hyW hy hON G I

theorem algebraicIndependent_reduction_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)) :=
  Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.LiftedTaylor.algebraicIndependent_reduction_liftedTaylor hJ Z hv y hyW hy hON
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end LiftedTaylorIndependence

section LiftedTaylorSpan

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

theorem exists_fin_sum_smul_of_mem_span {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {f : ι → M} {x : M}
    (hx : x ∈ Submodule.span R (Set.range f)) :
    ∃ (T : ℕ) (c : Fin T → R) (g : Fin T → ι), x = ∑ i, c i • f (g i) := by
  classical
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  let e := c.support.equivFin
  refine ⟨c.support.card, fun i => c (e.symm i), fun i => e.symm i, ?_⟩
  rw [Finsupp.sum, ← Finset.sum_coe_sort c.support]
  exact (Equiv.sum_comp e.symm (fun i : c.support => c i • f i)).symm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem liftedTaylor_eq_sum_smul (Z : Y.OriginHull) {N : ℕ} (c : Fin N → E.Q) (hc : ∀ b, c b ∈ L.Kj) (w : Fin N → L.KK)
    (x : L.KK) (hx : (x : E.Q) = ∑ b, c b * (w b : E.Q)) :
    liftedTaylor Z x = ∑ b, c b • liftedTaylor Z (w b) := by
  have e : x = ∑ b, (⟨c b, firstVarsField_le_completeField (hc b)⟩ : L.KK) * w b := by
    apply Subtype.ext; rw [hx]; simp
  rw [e, ← liftedTaylorHom_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, liftedTaylorHom_apply, liftedTaylorHom_apply, liftedTaylor_firstVarsField Z _ (hc b), smul_eq_C_mul]

theorem sub_le_of_algebraicIndependent_reduction [hp : Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hAI : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)))
    (hW : ∀ z, InSpanOfImage L Y.S.M z → ‖z‖ ≤ 1 →
      IsAlgebraic (Algebra.adjoin (residueSubfield L) (Set.range fun l => residue (y l))) (residue z)) :
    n - j ≤ s := by
  classical
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have hinj : Function.Injective (algebraMap E.Q (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)) := fun x y hxy => by
    have := congrArg constantCoeff hxy
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, constantCoeff_C,
      constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at this
  have hCS : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) p := charP_of_injective_algebraMap hinj p
  set ρ : Fin s → MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) :=
    fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) with hρ
  set q := p ^ Y.S.a with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have : IsDomain (MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) := NoZeroDivisors.to_isDomain _
  refine Desingularization.FiniteGeneration.AlgebraicIndependenceBounds.le_of_algebraicIndependent_isAlgebraic (R := Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)
    (fun l => (X l : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) ^ q) ρ (algebraicIndependent_X_pow _ _ q hq0) (fun l => ?_)
  obtain ⟨T, e, g, hX⟩ := exists_fin_sum_smul_of_mem_span (Z.H.coord l)
  let g' : Fin T → Y.S.M := fun i => ⟨((g i : (⊤ : IntermediateField k K)) : K) ^ q, Y.S.pow_mem _⟩
  have hXq : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) ^ q = ∑ i, e i ^ q • Z.H.ex ⟨(g' i : K), trivial⟩ := by
    rw [hX, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow, ← map_pow]; rfl
  obtain ⟨Nb, A, hA, hON, hnorm, B, hB, hBeq⟩ := exists_orthonormal_coords_span_pointEmbedding hv g'
  have hvbK : ∀ b, (∑ i, A b i * L.η (g' i)) ∈ L.KK := fun b =>
    sum_mem fun i _ => mul_mem (firstVarsField_le_completeField (hA b i)) (Y.L_le _)
  let vk : Fin Nb → L.KK := fun b => ⟨_, hvbK b⟩
  have hθv : ∀ b, liftedTaylor Z (vk b) = ∑ i, A b i • Z.H.ex ⟨(g' i : K), trivial⟩ := fun b =>
    liftedTaylor_eq_sum_smul_expansion Z (A b) (hA b) (fun i => (g' i : K)) (vk b) rfl
  have hθg : ∀ i, Z.H.ex ⟨(g' i : K), trivial⟩ = ∑ b, B i b • liftedTaylor Z (vk b) := by
    intro i; rw [← liftedTaylor_pointEmbedding]; exact liftedTaylor_eq_sum_smul Z (B i) (hB i) vk _ (hBeq i)
  let d : Fin Nb → E.Q := fun b => ∑ i, e i ^ q * B i b
  have hXd : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) ^ q = ∑ b, d b • liftedTaylor Z (vk b) := by
    rw [hXq]
    simp_rw [hθg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [d, Finset.sum_smul]
  have hd1 : ∀ b, ‖d b‖ ≤ 1 := by
    intro b
    have := norm_le_supNorm_sum_smul_expansion_of_orthonormal hJ Z hv g' A hA hON d b
    have heq : ∑ b, d b • ∑ i, A b i • Z.H.ex ⟨(g' i : K), trivial⟩ = (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) ^ q := by
      rw [hXd]; simp only [hθv]
    rw [heq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l) q, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X, one_pow] at this
    exact this
  have hvb1 : ∀ b, ‖((vk b : L.KK) : E.Q)‖ ≤ 1 := fun b => (hnorm b).le
  let Cd : Fin Nb → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := fun b => ⟨C (d b), fun I => by
    rw [coeff_C]; split_ifs
    · exact hd1 b
    · simp⟩
  let Vb : Fin Nb → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := fun b => ⟨liftedTaylor Z (vk b), hasIntegralCoeffs_liftedTaylor Z _ (hvb1 b)⟩
  let Xs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q := ⟨X l, fun I => by
    rw [coeff_X]; split_ifs
    · simp
    · simp⟩
  have h1 : Xs ^ q = ∑ b, Cd b * Vb b := by
    apply Subtype.ext
    simp only [Xs, Cd, Vb, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    rw [hXd]
    simp only [smul_eq_C_mul]
  have h2 := congrArg (reductionHom (n - j) E.Q) h1
  rw [map_pow, map_sum, reductionHom_apply] at h2
  have hXr : (X l : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) ^ q =
      ∑ b, C (residue (d b)) * reduction (liftedTaylor Z (vk b)) := by
    rw [show Xs = (⟨X l, Xs.2⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q) from rfl] at h2
    rw [show reduction ((⟨X l, Xs.2⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) E.Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) = X l from reduction_X l] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, reductionHom_apply, reductionHom_apply]
    exact congrArg₂ _ (reduction_C (hd1 b)) rfl
  show IsAlgebraic _ ((X l : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) ^ q)
  rw [hXr]
  have halg_b : ∀ b, IsAlgebraic (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) (reduction (liftedTaylor Z (vk b))) :=
    fun b => isAlgebraic_reduction_liftedTaylor Z y hyW hy hAI (vk b) (hvb1 b)
      (isAlgebraic_residue_of_isIntegral hv hW (isIntegral_adjoinImage_sum_mul_pointEmbedding (A b) (hA b) g') (hvb1 b))
  have hmem : ∑ b, C (residue (d b)) * reduction (liftedTaylor Z (vk b)) ∈
      Subalgebra.algebraicClosure (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ))
        (MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) := by
    refine sum_mem fun b _ => mul_mem ?_ (halg_b b)
    have : (C (residue (d b)) : MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q)) =
        algebraMap (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) _
          (algebraMap (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (Set.range ρ)) (residue (d b))) := by
      rw [← IsScalarTower.algebraMap_apply, MvPowerSeries.algebraMap_apply]; rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  exact hmem
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end LiftedTaylorSpan

section OriginHullIndependence

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem hasOrthonormalFamily_model [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : HasOrthonormalFamily L Y.S.M (n - j) := by
  classical
  set m := n - j
  have h0 : HasOrthonormalFamily L Y.S.M 0 := hasOrthonormalFamily_zero
  set s := Nat.findGreatest (HasOrthonormalFamily L Y.S.M) m with hs
  have hgs : HasOrthonormalFamily L Y.S.M s := Nat.findGreatest_spec (Nat.zero_le m) h0
  rcases (Nat.findGreatest_le (P := HasOrthonormalFamily L Y.S.M) m).lt_or_eq with hlt | heq
  · exfalso
    have hmax : ¬ HasOrthonormalFamily L Y.S.M (s + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (Nat.succ_le_of_lt hlt)
    obtain ⟨y, hyW, hy, hON⟩ := hgs
    have hAI := algebraicIndependent_residue_of_norm_coeff_le_norm_eval L.K' y hy hON
    have hW := fun z (hz : InSpanOfImage L Y.S.M z) (hz1 : ‖z‖ ≤ 1) =>
      isAlgebraic_residue_of_not_hasOrthonormalFamily_succ hAI (fun y' hy' hAI' => norm_coeff_le_norm_eval_of_algebraicIndependent L.K' hv y' hy' hAI') hyW hy hmax hz hz1
    have hc := sub_le_of_algebraicIndependent_reduction hJ Z hv y hyW hy (algebraicIndependent_reduction_liftedTaylor hJ Z hv y hyW hy hON) hW
    omega
  · rw [← heq]
    exact hgs

theorem hasNormIndependentCoordinates_of_smoothModelHull [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) : Z.HasNormIndependentCoordinates := by
  obtain ⟨y, hyW, hy, hON⟩ := hasOrthonormalFamily_model hJ Z hv
  refine ⟨fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩, fun l => ⟨?_, hasIntegralCoeffs_liftedTaylor Z _ (hy l)⟩,
    fun G I => norm_coeff_le_supNorm_aeval_liftedTaylor hJ Z hv y hyW hy hON G I⟩
  obtain ⟨r, a, g, ha, hyl⟩ := hyW l
  show liftedTaylor Z _ ∈ _
  rw [liftedTaylor_eq_sum_smul_expansion Z a (fun i => baseField_le_firstVarsField L (ha i)) (fun i => (g i : K)) _ hyl]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : a i • Z.H.ex ⟨(g i : K), trivial⟩ = (⟨a i, ha i⟩ : L.K') • Z.H.ex ⟨(g i : K), trivial⟩ := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

namespace Desingularization.LogResolution.DeckTransformations

theorem everyOriginHullIndependent {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    EveryOriginHullIndependent k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hvι hfr hsj hbig hSJ _ _ hst E L Y hJ Z
  refine OrthonormalFamilies.hasNormIndependentCoordinates_of_smoothModelHull hJ Z fun r hr => ?_
  obtain ⟨a, ha⟩ := hbig.onto r hr.le
  exact ⟨E.i a, L.le₁ a, by rw [E.iso, ha]⟩
end Desingularization.LogResolution.DeckTransformations

end OriginHullIndependence
