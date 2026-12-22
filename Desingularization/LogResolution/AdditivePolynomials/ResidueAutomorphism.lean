module

public import Desingularization.LogResolution.AdditivePolynomials.FlowResidue

@[expose] public section

section IntegralTaylorReduction

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def integralSubring : Subring U.O where
  carrier := {c | HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
  one_mem' := fun I => by
    change ‖MvPowerSeries.coeff I (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1
    rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  mul_mem' := by
    intro a b ha hb I
    classical
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one ha hb I
    simpa using this
  zero_mem' := fun I => by simp
  add_mem' := by
    intro a b ha hb I
    change ‖MvPowerSeries.coeff I ((a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ ≤ 1
    rw [map_add]; exact norm_add_le_one (ha I) (hb I)
  neg_mem' := by
    intro a ha I
    change ‖MvPowerSeries.coeff I (-(a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ ≤ 1
    rw [map_neg, norm_neg]; exact ha I

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one h

noncomputable def constantCoeffResidueHom : integralSubring U →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P where
  toFun c := residueOfNormLeOne (MvPowerSeries.constantCoeff ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  map_one' := by simp [residueOfNormLeOne_one]
  map_mul' a b := by
    have ha : ‖MvPowerSeries.constantCoeff ((a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := a.2 0; simpa using this
    have hb : ‖MvPowerSeries.constantCoeff ((b : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := b.2 0; simpa using this
    simp only [Subring.coe_mul, Subalgebra.coe_mul, map_mul]
    exact residueOfNormLeOne_mul ha hb
  map_zero' := by simp [residueOfNormLeOne_zero]
  map_add' a b := by
    have ha : ‖MvPowerSeries.constantCoeff ((a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := a.2 0; simpa using this
    have hb : ‖MvPowerSeries.constantCoeff ((b : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
      have := b.2 0; simpa using this
    simp only [Subring.coe_add, Subalgebra.coe_add, map_add]
    exact residueOfNormLeOne_add ha hb

lemma constantCoeffResidueHom_apply (c : integralSubring U) : constantCoeffResidueHom U c = residueOfNormLeOne (MvPowerSeries.constantCoeff ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := rfl

lemma norm_constantCoeff_integralSubring_le_one (c : integralSubring U) : ‖MvPowerSeries.constantCoeff ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ 1 := by
  have := c.2 0; simpa using this

lemma norm_ofBoundedSeries_le_supNorm (c : U.O) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖U.jO c‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp) (fun c' _ i => by simp [Fin.fin_one_eq_zero i]) (fun _ => c)
    (Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  have h2 := h.2 fun _ => le_refl _
  simpa using h2

lemma norm_ofBoundedSeries_le_one (c : integralSubring U) : ‖U.jO c‖ ≤ 1 :=
  (norm_ofBoundedSeries_le_supNorm U c (hasBoundedCoeffs_of_hasIntegralCoeffs c.2)).trans (supNorm_le_one_of_hasIntegralCoeffs c.2)

lemma norm_ofAdjoinRange_le (w : U.AA) : ‖U.jA w‖ ≤ ‖(w : P)‖ := by
  by_cases hw : (w : P) = 0
  · have : w = 0 := Subtype.ext hw
    simp [this]
  obtain ⟨c, hcP, hc⟩ := U.scal.2 ‖(w : P)‖ (norm_nonneg _)
  have hcK : c ∈ U.K' := U.le₁ hcP
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; exact hw (norm_eq_zero.1 hc.symm)
  have hcA : c ∈ U.AA := U.aff.2.2.1 hcK
  have hciA : c⁻¹ ∈ U.AA := U.aff.2.2.1 (U.K'.inv_mem hcK)
  let m : U.AA := w * ⟨c⁻¹, hciA⟩
  have hm : ‖(m : P)‖ = 1 := by
    simp only [m, Subring.coe_mul, norm_mul, norm_inv, hc]; field_simp [norm_ne_zero_iff.2 hw]
  have horth : ∀ c' : Fin 1 → P, (∀ i, c' i ∈ U.K') → ∀ i, ‖c' i‖ ≤ ‖∑ i, c' i * (fun _ => m) i‖ := by
    intro c' _ i; simp [hm, Fin.fin_one_eq_zero i]
  have h := U.orthO 1 (fun _ => m) (fun _ => hm.le) horth (fun _ => U.taylor ⟨c, hcK⟩) ‖(w : P)‖ (norm_nonneg _)
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm ((U.taylor ⟨c, hcK⟩ : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ‖(w : P)‖ := by
    rw [← hc]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => U.norm_coeff_taylor_le _ I
  have h2 := h.2 fun _ => hs
  have hprod : U.jO (U.taylor ⟨c, hcK⟩) * U.jA m = U.jA w := by
    rw [← U.compat, ← map_mul]; congr 1
    apply Subtype.ext
    simp only [m, Subring.coe_mul]
    field_simp
  simpa [hprod] using h2
end
section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E}

def IsReductionHomOnIntegral (U : FramedSeriesSetting k p η j) (red : U.O → E) : Prop :=
  ∀ c c' : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) →
    red (c + c') = red c + red c' ∧ red (c * c') = red c * red c' ∧ (red c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1)

variable (hred : IsReductionHomOnIntegral U red)
include hred

lemma reduction_zero : red 0 = 0 := by
  have h := (hred 0 0 (integralSubring U).zero_mem (integralSubring U).zero_mem).1
  simp only [add_zero] at h
  exact left_eq_add.1 h

lemma reduction_one : red 1 = 1 := by
  have h1 := (hred 1 1 (integralSubring U).one_mem (integralSubring U).one_mem).2.1
  simp only [mul_one] at h1
  have h2 : red 1 ≠ 0 := fun h => by
    have := ((hred 1 1 (integralSubring U).one_mem (integralSubring U).one_mem).2.2).1 h
    rw [OneMemClass.coe_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one] at this
    exact lt_irrefl _ this
  have : red 1 * (red 1 - 1) = 0 := by rw [mul_sub, ← h1]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h h2
  · exact sub_eq_zero.1 h

noncomputable def reductionHom : integralSubring U →+* E where
  toFun c := red c
  map_one' := reduction_one hred
  map_mul' a b := (hred a b a.2 b.2).2.1
  map_zero' := reduction_zero hred
  map_add' a b := (hred a b a.2 b.2).1

lemma reductionHom_apply (c : integralSubring U) : reductionHom hred c = red c := rfl

lemma reductionHom_eq_zero_iff (c : integralSubring U) : reductionHom hred c = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm ((c : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 :=
  (hred c c c.2 c.2).2.2

set_option synthInstance.maxHeartbeats 80000 in
lemma constantCoeffResidueHom_eq_of_reductionHom_eq {a b : integralSubring U} (h : reductionHom hred a = reductionHom hred b) : constantCoeffResidueHom U a = constantCoeffResidueHom U b := by
  have h0 : reductionHom hred (a - b) = 0 := by rw [map_sub, h, sub_self]
  have h1 := (reductionHom_eq_zero_iff hred _).1 h0
  have h2 : ‖MvPowerSeries.constantCoeff (((a - b : integralSubring U) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ < 1 :=
    lt_of_le_of_lt (by
      have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_hasIntegralCoeffs (a - b).2) 0
      simpa using this) h1
  rw [constantCoeffResidueHom_apply, constantCoeffResidueHom_apply]
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_constantCoeff_integralSubring_le_one U a) (norm_constantCoeff_integralSubring_le_one U b) ?_
  simpa using h2
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def integralTaylorHom : coeffValuationSubring U.K' →+* integralSubring U where
  toFun a := ⟨U.taylor (a : U.K'), fun I => (U.norm_coeff_taylor_le _ I).trans (norm_coeffValuationSubring_le_one U.K' a)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp
  map_zero' := by ext1; simp
  map_add' a b := by ext1; simp

lemma coe_integralTaylorHom (a : coeffValuationSubring U.K') : ((integralTaylorHom U a : integralSubring U) : U.O) = U.taylor (a : U.K') := rfl

lemma constantCoeffResidueHom_integralTaylorHom (a : coeffValuationSubring U.K') : constantCoeffResidueHom U (integralTaylorHom U a) = residueOfNormLeOne (((a : U.K') : P)) := by
  rw [constantCoeffResidueHom_apply, coe_integralTaylorHom, U.constantCoeff_taylor]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end IntegralTaylorReduction

section FrameEvaluation

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def algebraMapOfValuationSubring : coeffValuationSubring U.K' →+* U.AA where
  toFun a := ⟨((a : U.K') : P), U.aff.2.2.1 (a : U.K').2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def framePoint (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

noncomputable def evalFrame (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : U.AA := eval₂ (algebraMapOfValuationSubring U) (framePoint U) G

lemma coe_evalFrame (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : ((evalFrame U G : U.AA) : P) = evalIntegral U.K' U.x G := by
  have key : (U.AA.subtype.comp (eval₂Hom (algebraMapOfValuationSubring U) (framePoint U)) : MvPolynomial (Fin U.M) (coeffValuationSubring U.K') →+* P) =
      eval₂Hom ((U.K'.subtype).comp (coeffValuationSubring U.K').subtype) U.x := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [algebraMapOfValuationSubring]
    · intro a; simp [framePoint]
  exact congrArg (fun f => f G) key

lemma ofAdjoinRange_algebraMapOfValuationSubring (a : coeffValuationSubring U.K') : U.jA (algebraMapOfValuationSubring U a) = U.jO (U.taylor (a : U.K')) := U.compat _

variable {U} (H : U.OO ≃+* U.OO) (Θ : Matrix (Fin U.M) (Fin U.M) (integralSubring U)) (cc : coeffValuationSubring U.K' → integralSubring U)

noncomputable def matrixRowLinearForm (a : Fin U.M) : MvPolynomial (Fin U.M) (integralSubring U) := ∑ l, C (Θ a l) * X l

noncomputable def substitutedPolynomial (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : MvPolynomial (Fin U.M) (integralSubring U) :=
  ∑ d ∈ G.support, C (cc (G.coeff d)) * ∏ i ∈ d.support, matrixRowLinearForm Θ i ^ d i

lemma eval₂_substitutedPolynomial (hΘ : ∀ a, H (U.jA (framePoint U a)) = ∑ l, U.jO (Θ a l) * U.jA (framePoint U l))
    (hcc : ∀ a, U.jO (cc a) = H (U.jO (U.taylor (a : U.K')))) (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) (substitutedPolynomial Θ cc G) = H (U.jA (evalFrame U G)) := by
  conv_rhs => rw [evalFrame, eval₂_eq, map_sum, map_sum]
  rw [substitutedPolynomial, eval₂_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval₂_mul, eval₂_C, map_mul, map_mul, ofAdjoinRange_algebraMapOfValuationSubring, ← hcc, map_prod, map_prod, eval₂_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval₂_pow, map_pow, map_pow, hΘ, matrixRowLinearForm, eval₂_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X]; rfl

variable {E : Type u} [Field E] {red : U.O → E} (hred : IsReductionHomOnIntegral U red) (φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)

lemma map_reductionHom_eq_linearSubst_of_residue (hcc : ∀ a, red (cc a) = φ₂ (IsLocalRing.residue _ a)) (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    map (reductionHom hred) (substitutedPolynomial Θ cc G) =
      linearSubst (Matrix.of fun a l => red (Θ a l)) (map φ₂ (reduceCoeffs U.K' G)) := by
  rw [linearSubst, reduceCoeffs, map_map, aeval_def, eval₂_map, eval₂_eq, substitutedPolynomial, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_C, map_prod, RingHom.comp_apply, RingHom.comp_apply, reductionHom_apply, hcc,
    MvPolynomial.algebraMap_eq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, matrixRowLinearForm, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_C, map_X, reductionHom_apply, Matrix.of_apply]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end FrameEvaluation

section SmallEvaluationIdeal

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {κ E : Type u} [Field κ] [Field E] {M : ℕ} (φ₁ : κ →+* E) (I : Ideal (MvPolynomial (Fin M) κ))

lemma X_mul_mem_span_image (i : Fin M) (y : MvPolynomial (Fin M) E) (hy : y ∈ Submodule.span E (map φ₁ '' (I : Set _))) :
    X i * y ∈ Submodule.span E (map φ₁ '' (I : Set _)) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨G, hG, rfl⟩ := hz
    exact Submodule.subset_span ⟨X i * G, I.mul_mem_left _ hG, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

lemma mul_mem_span_image (a y : MvPolynomial (Fin M) E) (hy : y ∈ Submodule.span E (map φ₁ '' (I : Set _))) :
    a * y ∈ Submodule.span E (map φ₁ '' (I : Set _)) := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ c hy
  | add a b ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | mul_X a i ha => rw [mul_comm a, mul_assoc]; exact X_mul_mem_span_image φ₁ I i _ ha

lemma mem_span_image_of_mem_map_ideal (y : MvPolynomial (Fin M) E) (hy : y ∈ I.map (map φ₁)) :
    y ∈ Submodule.span E (map φ₁ '' (I : Set _)) := by
  rw [Ideal.map] at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => simp
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_eq_mul]; exact mul_mem_span_image φ₁ I c a ha

lemma mem_span_image_subalgebra_of_mem_map_ideal (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (hCb : ∀ G ∈ I, G ∈ Cb)
    (y : MvPolynomial (Fin M) E) (hy : y ∈ I.map (map φ₁)) :
    y ∈ Submodule.span E (map φ₁ '' (Cb : Set _)) :=
  Submodule.span_mono (Set.image_mono fun G hG => hCb G hG) (mem_span_image_of_mem_map_ideal φ₁ I y hy)
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E)

def EvalSmallIffMemMapIdeal (U : FramedSeriesSetting k p η j) (red : U.O → E) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) : Prop :=
  ∀ (G : MvPolynomial (Fin U.M) U.O), (∀ α, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((G.coeff α : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) →
    ∀ Gb : MvPolynomial (Fin U.M) E, (∀ α, Gb.coeff α = red (G.coeff α)) →
    (‖MvPolynomial.eval₂ U.jO (fun a => U.jA ⟨U.x a, (U.aff.1 a).1⟩) G‖ < 1 ↔
      Gb ∈ U.I.map (MvPolynomial.map φ₁))

lemma norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal (hL : EvalSmallIffMemMapIdeal U red φ₁) (T : MvPolynomial (Fin U.M) (integralSubring U)) :
    ‖eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) T‖ < 1 ↔
      map (reductionHom hred) T ∈ U.I.map (map φ₁) := by
  have h := hL (map (integralSubring U).subtype T) (fun α => by rw [coeff_map]; exact (T.coeff α).2)
    (map (reductionHom hred) T) (fun α => by rw [coeff_map, coeff_map]; rfl)
  rw [eval₂_map] at h
  exact h

lemma eval₂_map_integralTaylorHom (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) (map (integralTaylorHom U) G) = U.jA (evalFrame U G) := by
  have key : ((eval₂Hom (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a))).comp (map (integralTaylorHom U)) :
      MvPolynomial (Fin U.M) (coeffValuationSubring U.K') →+* U.OO) = U.jA.comp (eval₂Hom (algebraMapOfValuationSubring U) (framePoint U)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ofAdjoinRange_algebraMapOfValuationSubring, coe_integralTaylorHom]
    · intro a; simp
  exact congrArg (fun f => f G) key

lemma map_reductionHom_map_integralTaylorHom (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
    (G : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) : map (reductionHom hred) (map (integralTaylorHom U) G) = map φ₁ (reduceCoeffs U.K' G) := by
  have hf : (reductionHom hred).comp (integralTaylorHom U) = φ₁.comp (IsLocalRing.residue (coeffValuationSubring U.K')) :=
    RingHom.ext fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, reductionHom_apply, coe_integralTaylorHom, hφ]
  rw [map_map, reduceCoeffs, map_map, hf]
end
section
variable {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]

lemma norm_sum_lt_one_of_isUltrametricDist {ι : Type*} (s : Finset ι) (f : ι → G) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_lt_one_of_isUltrametricDist {a b : G} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

lemma norm_sub_sum_lt_one_of_congr (H : U.OO ≃+* U.OO) (hH : ∀ f, ‖H f‖ = ‖f‖) {s : ℕ} (c : Fin s → integralSubring U)
    (a a' : U.AA) (b b' : Fin s → U.AA) (ha : ‖((a - a' : U.AA) : P)‖ < 1)
    (hb : ∀ i, ‖((b i - b' i : U.AA) : P)‖ < 1)
    (h : ‖H (U.jA a) - ∑ i, U.jO (c i) * U.jA (b i)‖ < 1) :
    ‖H (U.jA a') - ∑ i, U.jO (c i) * U.jA (b' i)‖ < 1 := by
  have e : H (U.jA a') - ∑ i, U.jO (c i) * U.jA (b' i) =
      (H (U.jA a) - ∑ i, U.jO (c i) * U.jA (b i)) - H (U.jA (a - a')) +
        ∑ i, U.jO (c i) * U.jA (b i - b' i) := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e]
  refine norm_add_lt_one_of_isUltrametricDist (by
    rw [sub_eq_add_neg]
    exact norm_add_lt_one_of_isUltrametricDist h (by rw [norm_neg, hH]; exact (norm_ofAdjoinRange_le U _).trans_lt ha)) ?_
  refine norm_sum_lt_one_of_isUltrametricDist _ _ fun i _ => ?_
  exact lt_of_le_of_lt (norm_mul_le _ _) (by
    calc ‖U.jO (c i)‖ * ‖U.jA (b i - b' i)‖ ≤ 1 * ‖U.jA (b i - b' i)‖ :=
          mul_le_mul_of_nonneg_right (norm_ofBoundedSeries_le_one U (c i)) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact (norm_ofAdjoinRange_le U _).trans_lt (hb i))
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end SmallEvaluationIdeal

section IsometricAutomorphism

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}

structure IsometricAutomorphismData (U : FramedSeriesSetting k p η j) (E : Type u) [Field E] (red : U.O → E) (φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) where
  H : U.OO ≃+* U.OO
  iso : ∀ f, ‖H f‖ = ‖f‖
  Θ : Matrix (Fin U.M) (Fin U.M) (integralSubring U)
  hΘ : ∀ a, H (U.jA (framePoint U a)) = ∑ l, U.jO (Θ a l) * U.jA (framePoint U l)
  cc : coeffValuationSubring U.K' → integralSubring U
  hcc : ∀ a, U.jO (cc a) = H (U.jO (U.taylor (a : U.K')))
  hcc_red : ∀ a, red (cc a) = φ₂ (IsLocalRing.residue _ a)

variable {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂)

def IsometricAutomorphismData.residueMatrix : Matrix (Fin U.M) (Fin U.M) E := Matrix.of fun a l => red (Dh.Θ a l)

variable (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
include hred hL

lemma IsometricAutomorphismData.eval₂_substitutedPolynomial (Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) (substitutedPolynomial Dh.Θ Dh.cc Y) = Dh.H (U.jA (evalFrame U Y)) :=
  Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.eval₂_substitutedPolynomial Dh.H Dh.Θ Dh.cc Dh.hΘ Dh.hcc Y

lemma IsometricAutomorphismData.map_reductionHom_eq_linearSubst_residueMatrix (Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K')) :
    map (reductionHom hred) (substitutedPolynomial Dh.Θ Dh.cc Y) = linearSubst Dh.residueMatrix (map φ₂ (reduceCoeffs U.K' Y)) :=
  map_reductionHom_eq_linearSubst_of_residue Dh.Θ Dh.cc hred φ₂ Dh.hcc_red Y

theorem IsometricAutomorphismData.linearSubst_map_mem_map_ideal (hI : IsReductionKernelIdeal U.K' U.x U.I) (G : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hG : G ∈ U.I) :
    linearSubst Dh.residueMatrix (map φ₂ G) ∈ U.I.map (map φ₁) := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 G).1 hG
  obtain ⟨Y, rfl, rfl⟩ := exists_reduceCoeffs_eq_of_isReduction U.K' hR
  rw [← Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, ← norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL, Dh.eval₂_substitutedPolynomial hred φ₁ hL, Dh.iso]
  refine (norm_ofAdjoinRange_le U _).trans_lt ?_
  rw [coe_evalFrame, evalIntegral_eq_evalCoeffField]; exact hlt
end
section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂) (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
  (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
  {CC : Subring P} (hCCA : CC ≤ U.AA) {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))}
  (hCbI : ∀ G ∈ U.I, G ∈ Cb)
  (hCbL : ∀ Gb ∈ Cb, ∃ Y : MvPolynomial (Fin U.M) (coeffValuationSubring U.K'), reduceCoeffs U.K' Y = Gb ∧ ∃ y ∈ CC,
    ‖evalIntegral U.K' U.x Y - y‖ < 1)
  (hcl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, IsCongrLiftModIdeal U.K' U.x U.I z W)
  (hstab : U.StabilizesSubringUnitBall CC Dh.H)
include hred hL hφ hCCA hCbI hCbL hcl hstab

theorem IsometricAutomorphismData.linearSubst_map_mem_span_image (hI : IsReductionKernelIdeal U.K' U.x U.I) (W : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) (hW : W ∈ Cb) :
    linearSubst Dh.residueMatrix (map φ₂ W) ∈ Submodule.span E (map φ₁ '' (Cb : Set _)) := by
  obtain ⟨Y, rfl, y, hyC, hy⟩ := hCbL W hW
  have hy1 : ‖y‖ ≤ 1 := by
    have : y = evalIntegral U.K' U.x Y - (evalIntegral U.K' U.x Y - y) := by ring
    rw [this]; exact norm_sub_le_one (norm_evalIntegral_le_one U.K' hI.1 Y) hy.le
  obtain ⟨s, c, m, hcm, hlt⟩ := hstab ⟨y, hCCA hyC⟩ hyC hy1
  choose Wk hWk hRk using fun i => hcl (m i) (hcm i).2.1 (hcm i).2.2
  choose Yk hYk1 hYk2 using fun i => (hRk i).2
  let cI : Fin s → integralSubring U := fun i => ⟨c i, (hcm i).1⟩
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    substitutedPolynomial Dh.Θ Dh.cc Y - ∑ i, C (cI i) * map (integralTaylorHom U) (Yk i)
  have hT : ‖eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (framePoint U a)) T‖ < 1 := by
    simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval₂_substitutedPolynomial hred φ₁ hL, eval₂_map_integralTaylorHom]
    refine norm_sub_sum_lt_one_of_congr Dh.H Dh.iso cI ⟨y, hCCA hyC⟩ (evalFrame U Y) m (fun i => evalFrame U (Yk i)) ?_ (fun i => ?_) hlt
    · push_cast; rw [coe_evalFrame, norm_sub_rev]; exact hy
    · push_cast; rw [coe_evalFrame, norm_sub_rev]; exact hYk1 i
  have hmem := (norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL T).1 hT
  simp only [T, map_sub, map_sum, map_mul, map_C, Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, map_reductionHom_map_integralTaylorHom hred φ₁ hφ] at hmem
  have e : linearSubst Dh.residueMatrix (map φ₂ (reduceCoeffs U.K' Y)) =
      (linearSubst Dh.residueMatrix (map φ₂ (reduceCoeffs U.K' Y)) - ∑ i, C (reductionHom hred (cI i)) * map φ₁ (reduceCoeffs U.K' (Yk i))) +
        ∑ i, C (reductionHom hred (cI i)) * map φ₁ (reduceCoeffs U.K' (Yk i)) := by ring
  rw [e]
  refine Submodule.add_mem _ (mem_span_image_subalgebra_of_mem_map_ideal φ₁ U.I Cb hCbI _ hmem) (Submodule.sum_mem _ fun i _ => ?_)
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨reduceCoeffs U.K' (Yk i), ?_, rfl⟩)
  have : reduceCoeffs U.K' (Yk i) = Wk i - (Wk i - reduceCoeffs U.K' (Yk i)) := by ring
  rw [SetLike.mem_coe, this]
  exact Cb.sub_mem (hWk i) (hCbI _ (hYk2 i))
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end IsometricAutomorphism

section LiftedMatrixEntry

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂) (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
  (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))} (F : WeightEchelonBasis U.I Cb)
  (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Yx : Fin F.m → MvPolynomial (Fin U.M) (coeffValuationSubring U.K'))

noncomputable def residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : coeffValuationSubring U.K' := Classical.choose (IsLocalRing.residue_surjective c)

lemma residue_residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : IsLocalRing.residue _ (residueLift c) = c :=
  Classical.choose_spec (IsLocalRing.residue_surjective c)

noncomputable def liftedMatrixEntry (i i' : Fin F.m) : integralSubring U :=
  (l i').sum fun β c => integralTaylorHom U (residueLift c) * (substitutedPolynomial Dh.Θ Dh.cc (Yx i)).coeff β

include hred hL hφ

set_option synthInstance.maxHeartbeats 80000 in
lemma reductionHom_liftedMatrixEntry (hY : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i) (i i' : Fin F.m) :
    reductionHom hred (liftedMatrixEntry Dh F l Yx i i') = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) := by
  rw [liftedMatrixEntry, coeffPairing, map_finsuppSum, ← hY i, ← Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only []
  rw [map_mul, coeff_map, reductionHom_apply, coe_integralTaylorHom, ← hφ, residue_residueLift]

theorem norm_equiv_sub_liftedMatrixEntry_lt_one (hI : IsReductionKernelIdeal U.K' U.x U.I) (hY : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i)
    (Θ' : Matrix (Fin F.m) (Fin F.m) E) (hΘ' : ∀ i i', Θ' i i' = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))))
    (h3 : ∀ i, linearSubst Dh.residueMatrix (map φ₂ (F.y i)) - ∑ i', C (Θ' i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁))
    (yt : Fin F.m → U.AA) (hyt : ∀ i, IsCongrLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i)) (i : Fin F.m) :
    ‖Dh.H (U.jA (yt i)) - ∑ i', U.jO (liftedMatrixEntry Dh F l Yx i i') * U.jA (yt i')‖ < 1 := by
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    substitutedPolynomial Dh.Θ Dh.cc (Yx i) - ∑ i', C (liftedMatrixEntry Dh F l Yx i i') * map (integralTaylorHom U) (Yx i')
  have hmem : map (reductionHom hred) T ∈ U.I.map (map φ₁) := by
    simp only [T, map_sub, map_sum, map_mul, map_C, Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, map_reductionHom_map_integralTaylorHom hred φ₁ hφ, hY,
      reductionHom_liftedMatrixEntry Dh hred φ₁ hL hφ F l Yx hY, ← hΘ']
    exact h3 i
  have hT := (norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL T).2 hmem
  simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval₂_substitutedPolynomial hred φ₁ hL, eval₂_map_integralTaylorHom] at hT
  have hc : ∀ i, ‖((evalFrame U (Yx i) - yt i : U.AA) : P)‖ < 1 := fun i => by
    push_cast; rw [coe_evalFrame]
    have h1 := IsCongrLiftModIdeal.evalIntegral hI (Yx i)
    rw [hY] at h1
    exact h1.norm_sub_lt_one hI (hyt i)
  exact norm_sub_sum_lt_one_of_congr Dh.H Dh.iso (fun i' => liftedMatrixEntry Dh F l Yx i i') _ _ _ _ (hc i) hc hT
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end LiftedMatrixEntry

section LowerTriangularSystem

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {S : Type u} [Field S] {m : ℕ}

theorem eq_of_mulVec_eq_of_isLowerTriangular (Ω : Matrix (Fin m) (Fin m) S) (htri : ∀ i i', i < i' → Ω i i' = 0) (hd : ∀ i, Ω i i ≠ 0)
    (X Y : Fin m → S) (h : ∀ i, ∑ l, Ω i l * X l = ∑ l, Ω i l * Y l) : X = Y := by
  have hZ : ∀ i, ∑ l, Ω i l * (X l - Y l) = 0 := fun i => by
    simp only [mul_sub, Finset.sum_sub_distrib, h i, sub_self]
  suffices ∀ n : ℕ, ∀ i : Fin m, i.val = n → X i = Y i from funext fun i => this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    have h1 := hZ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ l ∈ Finset.univ.erase i, Ω i l * (X l - Y l) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with hlt | hlt
      · rw [ih l.val (hi ▸ hlt) l rfl, sub_self, mul_zero]
      · rw [htri i l hlt, zero_mul]
    rw [h2, add_zero] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hd i))

variable {κ : Type u} [Field κ]

lemma eval₂_eq_sum_range (f : κ →+* S) (T : S) (q : Polynomial κ) (N : ℕ) (hN : q.natDegree < N) :
    q.eval₂ f T = ∑ n ∈ Finset.range N, f (q.coeff n) * T ^ n :=
  Polynomial.eval₂_eq_sum_range' f hN T

theorem eq_sum_eval₂_mul_of_isLowerTriangular (Ω : Matrix (Fin m) (Fin m) S) (htri : ∀ i i', i < i' → Ω i i' = 0) (hd : ∀ i, Ω i i ≠ 0)
    (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε hε : κ →+* S) (χ T : S)
    (hcanon : ∀ n i i', ∑ l, hε ((γ i l).coeff n) * Ω l i' = χ ^ n * ∑ l, Ω i l * ε ((γ l i').coeff n))
    (r X : Fin m → S) (hX : ∀ i, ∑ i', Ω i i' * X i' = ∑ l, (γ i l).eval₂ hε T * ∑ i', Ω l i' * r i') :
    ∀ l, X l = ∑ i', (γ l i').eval₂ ε (χ * T) * r i' := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ a b, (γ a b).natDegree < N :=
    ⟨(∑ a, ∑ b, (γ a b).natDegree) + 1, fun a b => Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun b => (γ a b).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (γ a b).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)))⟩
  have key := eq_of_mulVec_eq_of_isLowerTriangular Ω htri hd X (fun l => ∑ i', (γ l i').eval₂ ε (χ * T) * r i') fun i => by
    rw [hX i]
    have eL : ∑ l, (γ i l).eval₂ hε T * ∑ i', Ω l i' * r i' =
        ∑ i', (∑ n ∈ Finset.range N, T ^ n * ∑ l, hε ((γ i l).coeff n) * Ω l i') * r i' := by
      simp only [eval₂_eq_sum_range _ _ _ N (hN _ _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have eR : ∑ l, Ω i l * ∑ i', (γ l i').eval₂ ε (χ * T) * r i' =
        ∑ i', (∑ n ∈ Finset.range N, T ^ n * (χ ^ n * ∑ l, Ω i l * ε ((γ l i').coeff n))) * r i' := by
      simp only [eval₂_eq_sum_range _ _ _ N (hN _ _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [eL, eR]
    simp only [hcanon]
  intro l
  exact congrFun key l
end
section
variable {R : Type*} [CommRing R] {E S : Type u} [Field E] [Field S] {m : ℕ}

theorem sum_mul_eq_div_pow_mul_of_factor_through (ρ : R →+* E) (ω : R →+* S) (hρω : ∀ a b, ρ a = ρ b → ω a = ω b)
    (a b c d : Fin m → Fin m → R) (u v : R) (hv : ρ v ≠ 0) (hωv : ω v ≠ 0) (n : ℕ)
    (h : ∀ i i', ∑ l, ρ (a i l) * ρ (b l i') = (ρ u / ρ v) ^ n * ∑ l, ρ (c i l) * ρ (d l i')) :
    ∀ i i', ∑ l, ω (a i l) * ω (b l i') = (ω u / ω v) ^ n * ∑ l, ω (c i l) * ω (d l i') := by
  intro i i'
  have h2 : ρ (v ^ n * ∑ l, a i l * b l i') = ρ (u ^ n * ∑ l, c i l * d l i') := by
    simp only [map_mul, map_pow, map_sum]
    rw [h i i', div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hv)]
  have h3 := hρω _ _ h2
  simp only [map_mul, map_pow, map_sum] at h3
  rw [div_pow, div_mul_eq_mul_div, ← h3, mul_div_cancel_left₀ _ (pow_ne_zero n hωv)]
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end LowerTriangularSystem

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

noncomputable def valuationSubringMap : ambientValuationSubring P →+* ambientValuationSubring P where
  toFun a := ⟨h a, mem_valuationSubring_iff_norm_le_one.2 (by rw [hiso]; exact mem_valuationSubring_iff_norm_le_one.1 a.2)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp
  map_zero' := by ext1; simp
  map_add' a b := by ext1; simp

instance instIsLocalHomValuationSubringMap : IsLocalHom (valuationSubringMap h hiso) where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    change ‖h (a : P)‖ = 1 at ha
    rwa [hiso] at ha

noncomputable def residueAutomorphism : Desingularization.NonarchimedeanAnalysis.NormResidueField P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.ResidueField.map (valuationSubringMap h hiso)

lemma residueAutomorphism_residueOfNormLeOne {z : P} (hz : ‖z‖ ≤ 1) : residueAutomorphism h hiso (residueOfNormLeOne z) = residueOfNormLeOne (h z) := by
  rw [residueOfNormLeOne_eq_residue hz, residueAutomorphism, IsLocalRing.ResidueField.map_residue, residueOfNormLeOne_eq_residue (by rw [hiso]; exact hz)]; rfl
end

lemma mul_lt_one_of_lt_one_of_le_one {c r : ℝ} (hc : c < 1) (hr0 : 0 ≤ r) (hr : r ≤ 1) : c * r < 1 := by
  rcases le_or_gt c 0 with h0 | h0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h0 hr0) one_pos
  · exact lt_of_le_of_lt (mul_le_of_le_one_right h0.le hr) hc

lemma norm_eq_of_norm_sub_le_mul {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P} {c : ℝ} (hc : c < 1)
    (h : ‖a - b‖ ≤ c * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_cases hb0 : b = 0
  · subst hb0; rw [sub_zero, norm_zero, mul_zero] at h; rw [norm_zero]; exact le_antisymm h (norm_nonneg _)
  have hb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hlt : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
  have : a = b + (a - b) := by ring
  rw [this]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt) |>.trans (max_eq_left hlt.le)

lemma charP_normResidueField {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {p : ℕ} [CharP k p] [CharP P p] (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1) (K' : Subfield P) :
    CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField K') p := by
  refine ⟨fun n => ?_⟩
  have e : (n : Desingularization.NonarchimedeanAnalysis.NormResidueField K') = IsLocalRing.residue (coeffValuationSubring K') (n : coeffValuationSubring K') := by simp
  rw [e, residue_eq_zero_iff_norm_lt_one]
  have e2 : ‖(((n : coeffValuationSubring K') : K') : P)‖ = ‖(n : P)‖ := by simp
  change ‖(((n : coeffValuationSubring K') : K') : P)‖ < 1 ↔ p ∣ n
  rw [e2]
  constructor
  · intro hlt
    by_contra hnd
    have hk : (n : k) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff k p]
    have := htriv _ hk
    rw [map_natCast] at this
    rw [this] at hlt; exact lt_irrefl _ hlt
  · intro hd
    rw [(CharP.cast_eq_zero_iff P p n).2 hd, norm_zero]; exact one_pos
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
