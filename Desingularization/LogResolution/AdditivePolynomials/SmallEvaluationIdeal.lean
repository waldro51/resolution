import Desingularization.LogResolution.AdditivePolynomials.FlowResidue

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
