module

public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
public import Desingularization.HahnEmbedding.LeadingTermGraph
public import Desingularization.LogResolution.PurelyInseparableApproximation.TotalDegreeTruncation
public import Desingularization.LogResolution.AdditivePolynomials.BaseFiberDecomposition

@[expose] public section

section UltrametricNormEstimates

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → Q) {M : ℝ} (hM : 0 < M)
    (h : ∀ i ∈ s, ‖f i‖ < M) : ‖∑ i ∈ s, f i‖ < M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Q) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM h

lemma norm_add_eq_left_of_lt {x y : Q} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ :=
  (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)).trans (max_eq_left h.le)

lemma norm_eq_of_norm_sub_lt {x y : Q} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have e : y = x + -(x - y) := by ring
  rw [e, norm_add_eq_left_of_lt (by rwa [norm_neg])]

lemma le_rpow_one_div_mul_of_pow_le {A B c : ℝ} {q : ℕ} (hq : q ≠ 0) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : A ^ q ≤ c * B ^ q) : A ≤ c ^ (1 / (q : ℝ)) * B := by
  have h1 : (c ^ (1 / (q : ℝ)) * B) ^ q = c * B ^ q := by
    rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hq), Real.rpow_one]
  exact le_of_pow_le_pow_left₀ hq (mul_nonneg (Real.rpow_nonneg hc _) hB) (h1 ▸ h)

lemma rpow_one_div_lt_one {c : ℝ} {q : ℕ} (hq : q ≠ 0) (hc : 0 ≤ c) (h1 : c < 1) :
    c ^ (1 / (q : ℝ)) < 1 :=
  Real.rpow_lt_one hc h1 (by positivity)

lemma rpow_one_div_nonneg {c : ℝ} {q : ℕ} (hc : 0 ≤ c) : 0 ≤ c ^ (1 / (q : ℝ)) :=
  Real.rpow_nonneg hc _

lemma charP_of_algebra {k : Type u} [Field k] {p : ℕ} [CharP k p] (R : Type u) [Field R]
    [Algebra k R] : CharP R p :=
  charP_of_injective_algebraMap (algebraMap k R).injective p
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {σ : Type} [LinearOrder σ] [Finite σ]

lemma norm_evalTsum_sub_constantCoeff_le {z : σ → Q} {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hz : ∀ m, ‖z m‖ ≤ ρ)
    (hB : 0 ≤ B) {F : MvPowerSeries σ Q} (hF : ∀ I, ‖coeff I F‖ ≤ B) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z F - constantCoeff F‖ ≤ ρ * B := by
  classical
  have hzl : ∀ m, ‖z m‖ < 1 := fun m => (hz m).trans_lt hρ1
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := ⟨B, hF⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C z (constantCoeff F), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzl hFb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hB) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    rw [show coeff 0 (F - C (constantCoeff F)) = 0 by
      simp [coeff_zero_eq_constantCoeff_apply], zero_mul, norm_zero]
    exact mul_nonneg hρ0 hB
  · rw [norm_mul]
    have h1 : ‖coeff I (F - C (constantCoeff F))‖ ≤ B := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]
      exact hF I
    have h2 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I‖ ≤ ρ := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hz I).trans ?_
      have hd : 1 ≤ I.degree :=
        Nat.one_le_iff_ne_zero.2 fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h)
      calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hd
        _ = ρ := pow_one ρ
    calc _ ≤ B * ρ := mul_le_mul h1 h2 (norm_nonneg _) hB
      _ = ρ * B := mul_comm _ _
end

end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end UltrametricNormEstimates

section BaseQuotientData

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame (baseToAll_mul baseToAll_add baseToAll_sum baseToAll_one hasBoundedCoeffs_baseToAll supNorm_baseToAll coeff_mapDomain_castLE_baseToAll)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind}

noncomputable def boundedEvalExt (Y : DescentLevel p η t j hj κ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) : P := by
  classical exact if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f then Y.ξ ⟨f, (Y.O_eq f).2 h⟩ else 0

variable (Y : DescentLevel p η t j hj κ)

lemma boundedEvalExt_coe (f : Y.O) : boundedEvalExt Y f = Y.ξ f := by
  classical
  rw [boundedEvalExt, dif_pos ((Y.O_eq f).1 f.2)]

lemma boundedEvalExt_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : boundedEvalExt Y (f + g) = boundedEvalExt Y f + boundedEvalExt Y g := by
  classical
  rw [boundedEvalExt, boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg), dif_pos hf, dif_pos hg, ← map_add]; rfl

lemma boundedEvalExt_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : boundedEvalExt Y (f - g) = boundedEvalExt Y f - boundedEvalExt Y g := by
  classical
  rw [boundedEvalExt, boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg), dif_pos hf, dif_pos hg, ← map_sub]; rfl

lemma boundedEvalExt_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : boundedEvalExt Y (f * g) = boundedEvalExt Y f * boundedEvalExt Y g := by
  classical
  rw [boundedEvalExt, boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg), dif_pos hf, dif_pos hg, ← map_mul]; rfl

lemma boundedEvalExt_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : ℕ) : boundedEvalExt Y (f ^ m) = boundedEvalExt Y f ^ m := by
  classical
  rw [boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf m), dif_pos hf, ← map_pow]; rfl

lemma boundedEvalExt_one : boundedEvalExt Y 1 = 1 := by
  classical
  rw [boundedEvalExt, dif_pos Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, ← map_one Y.ξ]; rfl

lemma boundedEvalExt_zero : boundedEvalExt Y 0 = 0 := by
  classical
  rw [boundedEvalExt, dif_pos Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, ← map_zero Y.ξ]; rfl

lemma norm_boundedEvalExt {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖boundedEvalExt Y f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  rw [boundedEvalExt, dif_pos hf, Y.ξ_iso]

lemma boundedEvalExt_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) (h : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    boundedEvalExt Y (∑ i ∈ s, f i) = ∑ i ∈ s, boundedEvalExt Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedEvalExt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, boundedEvalExt_add Y (h a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => h i), ih]

lemma hasBoundedCoeffs_of_norm_coeff_le_one {σ : Type} {E : Type u} [NormedField E] {f : MvPowerSeries σ E}
    (h : ∀ I, ‖coeff I f‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

structure BaseQuotientData where
  d : ℕ
  bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀
  hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0
  hint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)
  hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    f = ∑ i, subst Y.w₀ (c i) * bas i
  horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
    Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst Y.w₀ (c i') * bas i')
  e : ℕ
  c : ℝ
  hc : c < 1
  hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst Y.w₀ g) ≤ c
  hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = Desingularization.NonarchimedeanAnalysis.supNorm g

variable {Y} (D : BaseQuotientData Y)
include D

noncomputable def evalBaseSubst (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : P := boundedEvalExt Y (baseToAll hj (subst Y.w₀ g))

noncomputable def basisElem (i : Fin D.d) : P := boundedEvalExt Y (baseToAll hj (D.bas i))

lemma hasSubst_baseCoordChange : HasSubst Y.w₀ := hasSubst_of_constantCoeff_zero fun m => (D.hw m).2

lemma subst_baseCoordChange_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : (subst Y.w₀ (f * g) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = subst Y.w₀ f * subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_baseCoordChange D), map_mul]

lemma subst_baseCoordChange_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : (subst Y.w₀ (f + g) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = subst Y.w₀ f + subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_baseCoordChange D), map_add]

lemma subst_baseCoordChange_one : (subst Y.w₀ (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 1 := by
  rw [← coe_substAlgHom (hasSubst_baseCoordChange D), map_one]

lemma hasBoundedCoeffs_baseToAll_subst {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀)) :=
  hasBoundedCoeffs_baseToAll hj (D.hsub g hg).1

lemma evalBaseSubst_mem_coeffField {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : evalBaseSubst g ∈ Y.T.K' := by
  have h := Y.K'_O ⟨_, (Y.O_eq _).2 (hasBoundedCoeffs_baseToAll_subst D hg)⟩ g hg rfl
  rwa [← boundedEvalExt_coe] at h

lemma norm_evalBaseSubst {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖evalBaseSubst g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [evalBaseSubst, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll_subst D hg), supNorm_baseToAll hj (D.hsub g hg).1, (D.hsub g hg).2]

lemma evalBaseSubst_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : evalBaseSubst (f * g) = evalBaseSubst f * evalBaseSubst g := by
  rw [evalBaseSubst, evalBaseSubst, evalBaseSubst, subst_baseCoordChange_mul D, baseToAll_mul, boundedEvalExt_mul Y (hasBoundedCoeffs_baseToAll_subst D hf) (hasBoundedCoeffs_baseToAll_subst D hg)]

lemma evalBaseSubst_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : evalBaseSubst (f + g) = evalBaseSubst f + evalBaseSubst g := by
  rw [evalBaseSubst, evalBaseSubst, evalBaseSubst, subst_baseCoordChange_add D, baseToAll_add, boundedEvalExt_add Y (hasBoundedCoeffs_baseToAll_subst D hf) (hasBoundedCoeffs_baseToAll_subst D hg)]

lemma evalBaseSubst_zero : evalBaseSubst (Y := Y) (hj := hj) 0 = 0 := by
  rw [evalBaseSubst, ← coe_substAlgHom (hasSubst_baseCoordChange D), map_zero, Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.baseToAll_zero, boundedEvalExt_zero]

lemma evalBaseSubst_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : evalBaseSubst (-f) = -evalBaseSubst f := by
  have h := evalBaseSubst_add D (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf) hf
  rw [neg_add_cancel, evalBaseSubst_zero D] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma evalBaseSubst_one : evalBaseSubst (Y := Y) (hj := hj) 1 = 1 := by
  rw [evalBaseSubst, subst_baseCoordChange_one D, baseToAll_one, boundedEvalExt_one]

lemma norm_basisElem_le_one (i : Fin D.d) : ‖basisElem D i‖ ≤ 1 := by
  rw [basisElem, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i))), supNorm_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i))]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (D.hint i)

lemma sum_evalBaseSubst_mul_basisElem (c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) :
    ∑ i, evalBaseSubst (c i) * basisElem D i = boundedEvalExt Y (baseToAll hj (∑ i, subst Y.w₀ (c i) * D.bas i)) := by
  rw [baseToAll_sum, boundedEvalExt_sum Y _ _ fun i => hasBoundedCoeffs_baseToAll hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [baseToAll_mul, boundedEvalExt_mul Y (hasBoundedCoeffs_baseToAll_subst D (hc i)) (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)))]; rfl

lemma boundedEvalExt_baseToAll_eq_sum {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    boundedEvalExt Y (baseToAll hj f) = ∑ i, evalBaseSubst (c i) * basisElem D i := by
  obtain ⟨c, hc, rfl⟩ := D.hspan f hf
  exact ⟨c, hc, (sum_evalBaseSubst_mul_basisElem D c hc).symm⟩

lemma norm_evalBaseSubst_le_norm_sum_mul_basisElem (c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) (i : Fin D.d) :
    ‖evalBaseSubst (c i)‖ ≤ ‖∑ i', evalBaseSubst (c i') * basisElem D i'‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', subst Y.w₀ (c i') * D.bas i') :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i))
  rw [sum_evalBaseSubst_mul_basisElem D c hc, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll hj hb), supNorm_baseToAll hj hb, norm_evalBaseSubst D (hc i)]
  exact D.horth c hc i

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end BaseQuotientData

section SubstSubring

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame (baseToAll_mul baseToAll_add baseToAll_sub baseToAll_sum baseToAll_one hasBoundedCoeffs_baseToAll supNorm_baseToAll coeff_mapDomain_castLE_baseToAll liftAlgHom liftAlgHom_apply)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {Y : DescentLevel p η t j hj κ} (D : BaseQuotientData Y)
include D

noncomputable def substSubring : Subring P where
  carrier := {x | ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = evalBaseSubst (Y := Y) (hj := hj) g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg, (evalBaseSubst_mul D hf hg).symm⟩
  one_mem' := ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, (evalBaseSubst_one D).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg, (evalBaseSubst_add D hf hg).symm⟩
  zero_mem' := ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, (evalBaseSubst_zero D).symm⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨-f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf, (evalBaseSubst_neg D hf).symm⟩

lemma norm_le_norm_sum_mul_basisElem_of_mem_substSubring (r : Fin D.d → P) (hr : ∀ i, r i ∈ substSubring D) (i : Fin D.d) :
    ‖r i‖ ≤ ‖∑ i', r i' * basisElem D i'‖ := by
  choose c hc hrc using hr
  have e : r = fun i => evalBaseSubst (c i) := funext hrc
  subst e
  exact norm_evalBaseSubst_le_norm_sum_mul_basisElem D c hc i

lemma norm_le_norm_sum_mul_basisElem_of_div_substSubring (q : Fin D.d → P) (hq : ∀ i, ∃ A ∈ substSubring D, ∃ B ∈ substSubring D, B ≠ 0 ∧ q i = A / B) (i : Fin D.d) :
    ‖q i‖ ≤ ‖∑ i', q i' * basisElem D i'‖ := by
  classical
  choose A hA B hB hB0 hq using hq
  have hBp0 : (∏ l, B l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  have hmem : ∀ i, (∏ l, B l) * q i ∈ substSubring D := by
    intro i
    have e : (∏ l, B l) * q i = A i * ∏ l ∈ Finset.univ.erase i, B l := by
      rw [hq i, ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)]
      field_simp [hB0 i]
    rw [e]
    exact mul_mem (hA i) (prod_mem fun l _ => hB l)
  have h := norm_le_norm_sum_mul_basisElem_of_mem_substSubring D (fun i => (∏ l, B l) * q i) hmem i
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 hBp0)

lemma exists_div_substSubring_norm_sub_lt (x : P) (hx : x ∈ Y.T.K') : ∃ q : P, (∃ A ∈ substSubring D, ∃ B ∈ substSubring D, B ≠ 0 ∧ q = A / B) ∧
    (‖x - q‖ < ‖x‖ ∨ x - q = 0) := by
  by_cases h0 : x = 0
  · exact ⟨0, ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩, Or.inr (by simp [h0])⟩
  obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := Y.K'_imm x hx h0
  have ea : Y.ξ a = evalBaseSubst g := by rw [evalBaseSubst, ← ha, boundedEvalExt_coe]
  have eb : Y.ξ b = evalBaseSubst g' := by rw [evalBaseSubst, ← hb, boundedEvalExt_coe]
  have hb0 : Y.ξ b ≠ 0 := by
    intro h
    rw [h, div_zero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  exact ⟨_, ⟨_, ⟨g, hg, ea⟩, _, ⟨g', hg', eb⟩, hb0, rfl⟩, Or.inl hlt⟩

lemma norm_le_norm_sum_mul_basisElem_of_mem_coeffField (c : Fin D.d → P) (hc : ∀ i, c i ∈ Y.T.K') (i : Fin D.d) :
    ‖c i‖ ≤ ‖∑ i', c i' * basisElem D i'‖ := by
  classical
  by_cases hci : c i = 0
  · rw [hci, norm_zero]; exact norm_nonneg _
  choose q hq hcl using fun l => exists_div_substSubring_norm_sub_lt D (c l) (hc l)
  have : Nonempty (Fin D.d) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun l => ‖c l‖
  set M := ‖c i0‖
  have hM : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 hci) (hi0 i)
  have hqn : ∀ l, ‖q l‖ = ‖c l‖ := fun l => by
    rcases hcl l with h | h
    · exact norm_eq_of_norm_sub_lt h
    · rw [sub_eq_zero] at h; rw [h]
  have hS : M ≤ ‖∑ l, q l * basisElem D l‖ := by
    have h := norm_le_norm_sum_mul_basisElem_of_div_substSubring D q hq i0
    rw [hqn] at h
    exact h
  have hDl : ‖∑ l, (c l - q l) * basisElem D l‖ < M := by
    refine norm_sum_lt_of_forall_lt _ _ hM fun l _ => ?_
    rw [norm_mul]
    have h1 : ‖c l - q l‖ < M := by
      rcases hcl l with h | h
      · exact lt_of_lt_of_le h (hi0 l)
      · rw [h, norm_zero]; exact hM
    calc ‖c l - q l‖ * ‖basisElem D l‖ ≤ ‖c l - q l‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_basisElem_le_one D l) (norm_nonneg _)
      _ < M := by rw [mul_one]; exact h1
  have hsum : ∑ l, c l * basisElem D l = ∑ l, q l * basisElem D l + ∑ l, (c l - q l) * basisElem D l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum, norm_add_eq_left_of_lt (lt_of_lt_of_le hDl hS)]
  exact (hi0 i).trans hS

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end SubstSubring

section BasisSpan

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame (baseToAll_mul baseToAll_add baseToAll_sub baseToAll_sum baseToAll_one hasBoundedCoeffs_baseToAll supNorm_baseToAll coeff_mapDomain_castLE_baseToAll liftAlgHom liftAlgHom_apply)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {Y : DescentLevel p η t j hj κ} (D : BaseQuotientData Y)
include D

noncomputable def basisSpan : Submodule Y.T.K' P := Submodule.span Y.T.K' (Set.range (basisElem D))

omit D in
lemma smul_eq_coe_mul (c : Y.T.K') (x : P) : c • x = (c : P) * x := rfl

lemma mem_basisSpan_iff {x : P} : x ∈ basisSpan D ↔ ∃ c : Fin D.d → P, (∀ i, c i ∈ Y.T.K') ∧ x = ∑ i, c i * basisElem D i := by
  rw [basisSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

lemma boundedEvalExt_baseToAll_mem_basisSpan {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : boundedEvalExt Y (baseToAll hj f) ∈ basisSpan D := by
  obtain ⟨c, hc, h⟩ := boundedEvalExt_baseToAll_eq_sum D hf
  exact (mem_basisSpan_iff D).2 ⟨_, fun i => evalBaseSubst_mem_coeffField D (hc i), h⟩

lemma one_mem_basisSpan : (1 : P) ∈ basisSpan D := by
  have := boundedEvalExt_baseToAll_mem_basisSpan D (f := 1) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  rwa [baseToAll_one, boundedEvalExt_one] at this

lemma basisElem_mul_basisElem_mem_basisSpan (i l : Fin D.d) : basisElem D i * basisElem D l ∈ basisSpan D := by
  have := boundedEvalExt_baseToAll_mem_basisSpan D (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)) (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint l)))
  rwa [baseToAll_mul, boundedEvalExt_mul Y (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)))
    (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint l)))] at this

lemma mul_mem_basisSpan {x y : P} (hx : x ∈ basisSpan D) (hy : y ∈ basisSpan D) : x * y ∈ basisSpan D := by
  have h : x * y ∈ basisSpan D * basisSpan D := Submodule.mul_mem_mul hx hy
  rw [basisSpan, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  exact basisElem_mul_basisElem_mem_basisSpan D i l

lemma mem_basisSpan_of_mem_coeffField {x : P} (hx : x ∈ Y.T.K') : x ∈ basisSpan D := by
  have := Submodule.smul_mem (basisSpan D) (⟨x, hx⟩ : Y.T.K') (one_mem_basisSpan D)
  rwa [smul_eq_coe_mul, mul_one] at this

lemma inv_mem_basisSpan {x : P} (hx : x ∈ basisSpan D) : x⁻¹ ∈ basisSpan D := by
  let S : Subalgebra Y.T.K' P := (basisSpan D).toSubalgebra (one_mem_basisSpan D) fun _ _ => mul_mem_basisSpan D
  have hFG : S.toSubmodule.FG := by
    show (basisSpan D).FG
    exact Submodule.fg_span (Set.finite_range _)
  have hi : IsIntegral Y.T.K' x := IsIntegral.of_mem_of_fg S hFG x hx
  exact Subalgebra.inv_mem_of_algebraic (A := S) (x := ⟨x, hx⟩) hi.isAlgebraic

noncomputable def basisSpanSubfield : Subfield P where
  carrier := (basisSpan D : Set P)
  mul_mem' := mul_mem_basisSpan D
  one_mem' := one_mem_basisSpan D
  add_mem' := fun ha hb => (basisSpan D).add_mem ha hb
  zero_mem' := (basisSpan D).zero_mem
  neg_mem' := fun hx => (basisSpan D).neg_mem hx
  inv_mem' := fun _ hx => inv_mem_basisSpan D hx

lemma coeffField_le_basisSpanSubfield : Y.Kj ≤ basisSpanSubfield D := by
  rw [Y.Kj_eq]
  refine sup_le (fun x hx => mem_basisSpan_of_mem_coeffField D hx) (Subfield.closure_le.2 ?_)
  rintro x ⟨f, g, hfg, rfl⟩
  have hbf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) := (Y.O_eq f).1 f.2
  have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
    obtain ⟨C, hC⟩ := hbf
    exact ⟨C, fun d => by rw [← coeff_mapDomain_castLE_baseToAll hj g d, ← hfg]; exact hC _⟩
  have := boundedEvalExt_baseToAll_mem_basisSpan D hg
  rw [← hfg, boundedEvalExt_coe] at this
  exact this

section
variable [CharP k p] [Fact p.Prime]

noncomputable def uniformConst : ℝ := (max D.c 0) ^ (1 / ((p ^ D.e : ℕ) : ℝ))

lemma uniformConst_nonneg : 0 ≤ uniformConst D := rpow_one_div_nonneg (le_max_right _ _)

lemma uniformConst_lt_one : uniformConst D < 1 :=
  rpow_one_div_lt_one (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (le_max_right _ _) (max_lt D.hc one_pos)

lemma norm_sub_basisElem_le_uniformConst (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q) (hσ : IsIsometryFixing (E.i '' Y.T.K') σ) (l : Fin D.d) :
    ‖σ (E.i (basisElem D l)) - E.i (basisElem D l)‖ ≤ uniformConst D := by
  have := charP_of_algebra (k := k) (p := p) E.Q
  obtain ⟨g, hg, hle⟩ := D.hrad (D.bas l) (D.hint l)
  have hbl := hasBoundedCoeffs_of_norm_coeff_le_one (D.hint l)
  have hgb := hasBoundedCoeffs_of_norm_coeff_le_one hg
  have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D.bas l ^ p ^ D.e - subst Y.w₀ g) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hbl _) (D.hsub g hgb).1
  have hr : basisElem D l ^ p ^ D.e - evalBaseSubst g = boundedEvalExt Y (baseToAll hj (D.bas l ^ p ^ D.e - subst Y.w₀ g)) := by
    have hup : baseToAll hj (D.bas l ^ p ^ D.e) = baseToAll hj (D.bas l) ^ p ^ D.e := by
      rw [← liftAlgHom_apply, map_pow, liftAlgHom_apply]
    rw [baseToAll_sub, hup, boundedEvalExt_sub Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hasBoundedCoeffs_baseToAll hj hbl) _) (hasBoundedCoeffs_baseToAll_subst D hgb), basisElem, evalBaseSubst,
      boundedEvalExt_pow Y (hasBoundedCoeffs_baseToAll hj hbl)]
  have hrn : ‖basisElem D l ^ p ^ D.e - evalBaseSubst g‖ ≤ max D.c 0 := by
    rw [hr, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll hj hsb), supNorm_baseToAll hj hsb]
    exact hle.trans (le_max_left _ _)
  have hfix : σ (E.i (evalBaseSubst g)) = E.i (evalBaseSubst g) := hσ.2 _ ⟨_, evalBaseSubst_mem_coeffField D hgb, rfl⟩
  have key : (σ (E.i (basisElem D l)) - E.i (basisElem D l)) ^ p ^ D.e =
      σ (E.i (basisElem D l ^ p ^ D.e - evalBaseSubst g)) - E.i (basisElem D l ^ p ^ D.e - evalBaseSubst g) := by
    rw [sub_pow_char_pow, map_sub, map_sub, map_pow, map_pow, hfix]
    ring
  have h : ‖σ (E.i (basisElem D l)) - E.i (basisElem D l)‖ ^ (p ^ D.e) ≤ max D.c 0 * 1 ^ (p ^ D.e) := by
    rw [← norm_pow, key, one_pow, mul_one]
    refine (sub_eq_add_neg (σ _) _ ▸ IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hσ.1, E.iso]
      exact hrn
    · rw [norm_neg, E.iso]
      exact hrn
  have := le_rpow_one_div_mul_of_pow_le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) zero_le_one (le_max_right _ _) h
  rwa [mul_one] at this

lemma norm_sub_le_uniformConst_mul_of_mem_coeffField (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q) (hσ : IsIsometryFixing (E.i '' Y.T.K') σ) {x : P}
    (hx : x ∈ Y.Kj) : ‖σ (E.i x) - E.i x‖ ≤ uniformConst D * ‖x‖ := by
  obtain ⟨c, hc, rfl⟩ := (mem_basisSpan_iff D).1 (coeffField_le_basisSpanSubfield D hx)
  have e : σ (E.i (∑ l, c l * basisElem D l)) - E.i (∑ l, c l * basisElem D l) =
      ∑ l, E.i (c l) * (σ (E.i (basisElem D l)) - E.i (basisElem D l)) := by
    simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hσ.2 _ ⟨_, hc l, rfl⟩]
    ring
  rw [e]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg (uniformConst_nonneg D) (norm_nonneg _)) fun l _ => ?_
  rw [norm_mul, E.iso]
  calc ‖c l‖ * ‖σ (E.i (basisElem D l)) - E.i (basisElem D l)‖ ≤ ‖∑ l, c l * basisElem D l‖ * uniformConst D :=
        mul_le_mul (norm_le_norm_sum_mul_basisElem_of_mem_coeffField D c hc l) (norm_sub_basisElem_le_uniformConst D E σ hσ l) (norm_nonneg _) (norm_nonneg _)
    _ = uniformConst D * ‖∑ l, c l * basisElem D l‖ := mul_comm _ _

end

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end BasisSpan

section CompletedCoordinates

open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

lemma charP_subfield {R : Type u} [Field R] {p : ℕ} [CharP R p] (S : Subfield R) : CharP S p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff R p x]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext (by simpa using h)⟩

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} [CharP k p]

lemma nonempty_baseQuotientData (hTL : FiberSystems.TowerProperties.{u} p) (Y : DescentLevel p η t j hj κ) : Nonempty (BaseQuotientData Y) := by
  have := charP_of_algebra (k := k) (p := p) Y.P₀
  obtain ⟨hw, -, ⟨d, bas, hint, hspan, horth⟩, ⟨e, c, hc, hrad⟩⟩ := Y.st₀.quot
  obtain ⟨r, hr⟩ := Y.st₀.tow
  have hM : FiberSystems.IsMaximalValuedField Y.P₀ := ⟨Y.big₀.ac, Y.big₀.sph, Y.big₀.onto⟩
  have hT := hTL j Y.P₀ hM r Y.w₀ hr
  exact ⟨⟨d, bas, hw, hint, hspan, horth, e, c, hc, hrad, hT.2.1⟩⟩

variable (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P)

lemma norm_extendByZero_le {a : Fin j → E.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ha : ∀ m, ‖a m‖ ≤ ρ) (m : Fin n) :
    ‖extendByZero n a m‖ ≤ ρ := by
  unfold extendByZero; split_ifs
  · exact ha _
  · simpa using hρ0

lemma extendByZero_castLE (a : Fin j → E.Q) (m : Fin j) : extendByZero n a (Fin.castLE hj m) = a m := by
  unfold extendByZero; rw [dif_pos (by simp)]; rfl

lemma norm_coeff_map_taylorCompleted_le (x : Y.KKj) (I : Fin n →₀ ℕ) : ‖coeff I (map (E.i : P →+* E.Q) (Y.tayj x))‖ ≤ ‖x‖ := by
  rw [coeff_map]; exact (E.iso _).trans_le (Y.tayj_le x I)

lemma hasBoundedCoeffs_map_taylorCompleted (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.tayj x)) := ⟨_, norm_coeff_map_taylorCompleted_le Y E x⟩

lemma coeffCoords_eq_completedCoords_castLE (m : Fin j) : (Y.uj m : P) = (Y.εj (Fin.castLE hj m) : P) := by
  let f : Y.O := ⟨X (Fin.castLE hj m), (Y.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)⟩
  rw [Y.uj_eq m f rfl, Y.εj_eq _ f rfl]

variable [CompleteSpace E.Q]

lemma norm_extendByZero_lt_one {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) : ∀ m, ‖extendByZero n a m‖ < 1 := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact fun m => (norm_extendByZero_le E h0 hρ m).trans_lt h1

noncomputable def evalHom {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) : Y.KKj →+* E.Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x))
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one _
  map_mul' x y := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul (norm_extendByZero_lt_one E ha) (hasBoundedCoeffs_map_taylorCompleted Y E x) (hasBoundedCoeffs_map_taylorCompleted Y E y)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero _
  map_add' x y := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one E ha) (hasBoundedCoeffs_map_taylorCompleted Y E x) (hasBoundedCoeffs_map_taylorCompleted Y E y)

lemma evalHom_apply {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) (x : Y.KKj) :
    evalHom Y E ha x = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x)) := rfl

lemma norm_evalHom_sub_le {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hρ : ∀ m, ‖a m‖ ≤ ρ) (x : Y.KKj) : ‖evalHom Y E ha x - E.i x‖ ≤ ρ * ‖x‖ := by
  have h := norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le E hρ0 hρ) (norm_nonneg _) (norm_coeff_map_taylorCompleted_le Y E x)
  rwa [constantCoeff_map, Y.tayj_c] at h

lemma evalHom_completedCoords {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) (m : Fin n) :
    evalHom Y E ha (Y.εj m) = E.i (Y.εj m) + extendByZero n a m := by
  rw [evalHom_apply, Y.tayj_ε, map_add, map_C, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one E ha) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; rfl

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end CompletedCoordinates

section ConjugateShift

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} [CharP k p] [Fact p.Prime] {Y : DescentLevel p η t j hj κ}

lemma exists_trivialOnGraded_extension (E : BigIsometricExtension k P) (ψ : Y.KKj →+* E.Q) {ρ : ℝ} (hρ1 : ρ < 1)
    (hψ : ∀ y, ‖ψ y - E.i y‖ ≤ ρ * ‖y‖)
    (hk : ∀ (c : k) (hc : algebraMap k P c ∈ Y.KKj), ψ ⟨_, hc⟩ = algebraMap k E.Q c) :
    ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ y : Y.KKj, g (E.i y) = ψ y := by
  have := E.big.ac
  let L : Subfield E.Q := Y.KKj.map (E.i : P →+* E.Q)
  have inj : ∀ y y' : Y.KKj, E.i y = E.i y' → y = y' := fun y y' h =>
    Subtype.ext ((E.i : P →+* E.Q).injective h)
  have hpre : ∀ x : L, ∃ y : Y.KKj, E.i y = x := fun x => by
    obtain ⟨y, hy, e⟩ := Subfield.mem_map.1 x.2
    exact ⟨⟨y, hy⟩, e⟩
  choose pre hpre using hpre
  have pre_i : ∀ (y : Y.KKj) (h : E.i y ∈ L), pre ⟨E.i y, h⟩ = y := fun y h => inj _ _ (hpre _)
  let s : L →+* E.Q :=
    { toFun := fun x => ψ (pre x)
      map_one' := by rw [inj (pre 1) 1 (by rw [hpre]; simp), map_one]
      map_mul' := fun x y => by
        rw [inj (pre (x * y)) (pre x * pre y) (by rw [hpre]; simp [hpre]), map_mul]
      map_zero' := by rw [inj (pre 0) 0 (by rw [hpre]; simp), map_zero]
      map_add' := fun x y => by
        rw [inj (pre (x + y)) (pre x + pre y) (by rw [hpre]; simp [hpre]), map_add] }
  have hs : ∀ x : L, x ≠ 0 → ‖s x - x‖ < ‖(x : E.Q)‖ := by
    intro x hx
    have hy : pre x ≠ 0 := by
      intro h
      apply hx
      apply Subtype.ext
      rw [← hpre x, h]
      simp
    show ‖ψ (pre x) - x‖ < _
    rw [← hpre x, E.iso]
    have : 0 < ‖pre x‖ := norm_pos_iff.2 hy
    have h3 : ρ * ‖pre x‖ < ‖pre x‖ := by nlinarith
    exact (hψ (pre x)).trans_lt h3
  obtain ⟨r, hr, hext⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv E.Q E.big.sph L s hs
  have hri : ∀ y : Y.KKj, r (E.i y) = ψ y := fun y => by
    have h := hext ⟨E.i y, Subfield.mem_map.2 ⟨y, y.2, rfl⟩⟩
    rw [h]
    show ψ (pre _) = _
    rw [pre_i]
  have hkm : ∀ c : k, algebraMap k P c ∈ Y.KKj := fun c => by
    have h1 : algebraMap k P c ∈ Y.T.K' := Y.T.le₁ (Y.T.P₀_k c)
    have h2 : algebraMap k P c ∈ Y.Kj := by
      rw [Y.Kj_eq]
      exact (le_sup_left : Y.T.K' ≤ _) h1
    exact Y.Kj_le h2
  have hf : ∀ c : k, r (algebraMap k E.Q c) = algebraMap k E.Q c := fun c => by
    have h := hri ⟨_, hkm c⟩
    rw [hk c (hkm c)] at h
    calc r (algebraMap k E.Q c) = r (E.i (algebraMap k P c)) := by rw [E.i.commutes]
      _ = _ := h
  exact ⟨AlgEquiv.ofRingEquiv (f := r) hf, fun a ha => hr a ha, fun y => hri y⟩

section
variable (D : BaseQuotientData Y) (E : BigIsometricExtension k P) [CompleteSpace E.Q] (σ : E.Q ≃ₐ[k] E.Q)

omit [CharP k p] in
lemma norm_coeffCoords_le_one (m : Fin j) : ‖(Y.uj m : P)‖ ≤ 1 :=
  (Y.opbj.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

noncomputable def conjugateShift (m : Fin j) : E.Q := σ (E.i (Y.uj m)) - E.i (Y.uj m)

variable (hσ : IsIsometryFixing (E.i '' Y.T.K') σ)
include D hσ

lemma norm_conjugateShift_le (m : Fin j) : ‖conjugateShift (Y := Y) E σ m‖ ≤ uniformConst D :=
  (norm_sub_le_uniformConst_mul_of_mem_coeffField D E σ hσ (Y.uj m).2).trans (mul_le_of_le_one_right (uniformConst_nonneg D) (norm_coeffCoords_le_one m))

lemma norm_conjugateShift_lt_one (m : Fin j) : ‖conjugateShift (Y := Y) E σ m‖ < 1 := (norm_conjugateShift_le D E σ hσ m).trans_lt (uniformConst_lt_one D)

lemma evalHom_conjugateShift_of_mem_coeffField (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) {x : P} (hx : x ∈ Y.Kj) :
    evalHom Y E (norm_conjugateShift_lt_one D E σ hσ) ⟨x, Y.Kj_le hx⟩ = σ (E.i x) := by
  have := charP_of_algebra (k := k) (p := p) P
  have := charP_subfield (p := p) Y.Kj
  set ψ := evalHom Y E (norm_conjugateShift_lt_one D E σ hσ)
  let φ : Y.Kj →+* E.Q := ((σ : E.Q →+* E.Q).comp (E.i : P →+* E.Q)).comp Y.Kj.subtype
  let φ' : Y.Kj →+* E.Q := ψ.comp (Subfield.inclusion Y.Kj_le)
  have hφ : ∀ y, ‖φ y‖ ≤ ‖y‖ := fun y => by
    show ‖σ (E.i y)‖ ≤ ‖(y : P)‖
    rw [hσ.1, E.iso]
  have hclose : ∀ y, ‖φ' y - φ y‖ ≤ uniformConst D * ‖y‖ := fun y => by
    have h1 := norm_evalHom_sub_le Y E (norm_conjugateShift_lt_one D E σ hσ) (uniformConst_nonneg D) (uniformConst_lt_one D) (norm_conjugateShift_le D E σ hσ)
      (Subfield.inclusion Y.Kj_le y)
    have h2 := norm_sub_le_uniformConst_mul_of_mem_coeffField D E σ hσ y.2
    have e : φ' y - φ y = (ψ (Subfield.inclusion Y.Kj_le y) - E.i y) + -(σ (E.i y) - E.i y) := by
      show ψ _ - σ (E.i y) = _
      ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact h2))
  have hagree : ∀ m, φ' (Y.uj m) = φ (Y.uj m) := fun m => by
    show ψ ⟨(Y.uj m : P), _⟩ = σ (E.i (Y.uj m))
    have e : (⟨(Y.uj m : P), Y.Kj_le (Y.uj m).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj m) :=
      Subtype.ext (coeffCoords_eq_completedCoords_castLE Y m)
    rw [e, evalHom_completedCoords, extendByZero_castLE, ← coeffCoords_eq_completedCoords_castLE, conjugateShift]
    ring
  have key := (hUU Y.Kj (Fin j) Y.uj Y.opbj E.Q φ hφ).1 φ' (uniformConst D) (uniformConst_lt_one D) hclose hagree
  exact congrArg (fun f : Y.Kj →+* E.Q => f ⟨x, hx⟩) key
end

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end ConjugateShift

section AmbientFieldApproximation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} [CharP k p] [Fact p.Prime] {Y : DescentLevel p η t j hj κ}

lemma pow_mem_completedField_of_mem_ambientField (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) {x : P} (hx : x ∈ Y.T.KK) :
    x ^ p ^ Y.S.a ∈ Y.KKj := by
  have := charP_of_algebra (k := k) (p := p) P
  have hp : p ^ Y.S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let F : Subfield P :=
    { carrier := {x | x ^ p ^ Y.S.a ∈ Y.KKj}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, mul_pow] at *; exact mul_mem ha hb
      one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact one_mem _
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [add_pow_char_pow]; exact add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq]; rw [zero_pow hp]; exact zero_mem _
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [neg_pow]
        exact mul_mem (pow_mem (neg_mem (one_mem _)) _) ha
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at *; rw [inv_pow]; exact inv_mem ha }
  have hle : Y.T.KK ≤ F := by
    rw [Y.KK_eq]
    refine sup_le (fun y hy => pow_mem hy _) ?_
    intro y hy
    obtain ⟨h, rfl⟩ := (AlgHom.mem_fieldRange).1 hy
    show (η h) ^ p ^ Y.S.a ∈ Y.KKj
    rw [← map_pow]
    exact hM ⟨h ^ p ^ Y.S.a, Y.S.pow_mem h⟩
  exact hle hx

lemma norm_sub_le_rpow_mul_of_mem_ambientField (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) (E : BigIsometricExtension k P) (ψ : Y.KKj →+* E.Q) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hψ : ∀ y, ‖ψ y - E.i y‖ ≤ ρ * ‖y‖) (g : E.Q ≃ₐ[k] E.Q) (hg : ∀ y : Y.KKj, g (E.i y) = ψ y)
    {x : P} (hx : x ∈ Y.T.KK) :
    ‖g (E.i x) - E.i x‖ ≤ ρ ^ (1 / ((p ^ Y.S.a : ℕ) : ℝ)) * ‖x‖ := by
  have := charP_of_algebra (k := k) (p := p) E.Q
  have hq := pow_mem_completedField_of_mem_ambientField hM hx
  apply le_rpow_one_div_mul_of_pow_le (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (norm_nonneg _) hρ0
  rw [← norm_pow, sub_pow_char_pow, ← map_pow, ← map_pow]
  have e : g (E.i (x ^ p ^ Y.S.a)) = ψ ⟨_, hq⟩ := hg ⟨_, hq⟩
  rw [e, ← norm_pow]
  exact hψ _

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end AmbientFieldApproximation

section AmbientCoordinates

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} [CharP k p] [Fact p.Prime] {Y : DescentLevel p η t j hj κ}

omit [CharP k p] in
lemma norm_ambientCoords_le_one (m : Fin n ⊕ Fin 0) : ‖(Y.T.ε m : P)‖ ≤ 1 :=
  (Y.T.opbK.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

omit [CharP k p] [Fact p.Prime] [IsUltrametricDist P] in
lemma map_baseToAll {Q : Type u} [NormedField Q] (i : P →+* Q) (W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map i (baseToAll hj W) = subst (fun m => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) (map i W) := by
  rw [baseToAll, map_subst (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasSubst_X_castLE hj)]
  congr 1; funext m; simp [map_X]

lemma evalTsum_coordChange_eq_zero (hTP : TaylorPointsDetermined.{u} k p) (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) (E : BigIsometricExtension k P) [CompleteSpace E.Q]
    {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hψ : ∀ y, ‖evalHom Y E ha y - E.i y‖ ≤ ρ * ‖y‖) (g : E.Q ≃ₐ[k] E.Q)
    (hg : ∀ y : Y.KKj, g (E.i y) = evalHom Y E ha y) (hu : ∀ l, g (E.i (Y.T.u l : P)) = E.i (Y.T.u l : P))
    (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.w m)) = 0 := by
  have hq : p ^ Y.S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set C' := ρ ^ (1 / ((p ^ Y.S.a : ℕ) : ℝ)) with hC'
  have hC'0 : 0 ≤ C' := rpow_one_div_nonneg hρ0
  have hC'1 : C' < 1 := rpow_one_div_lt_one hq hρ0 hρ1
  have hgK : ∀ x ∈ Y.T.KK, ‖g (E.i x) - E.i x‖ ≤ C' * ‖x‖ := fun x hx =>
    norm_sub_le_rpow_mul_of_mem_ambientField hM E (evalHom Y E ha) hρ0 hψ g hg hx
  let _ : LinearOrder (Fin n ⊕ Fin 0) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  let φ : Y.T.KK →+* E.Q := ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)).comp Y.T.KK.subtype
  have hφ : ∀ x, ‖φ x - E.i x‖ ≤ C' * ‖x‖ := fun x => hgK x x.2
  have hTay := (hTP K P η n 0 j Y.T.toUltrametricSetting Y.T.big E).2 φ C' hC'1 hφ
  set b : Fin n ⊕ Fin 0 → E.Q := fun m => φ (Y.T.ε m) - E.i (Y.T.ε m) with hbdef
  have hb : ∀ m, ‖b m‖ < 1 := fun m =>
    (hφ _).trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right hC'0 (norm_ambientCoords_le_one m)) hC'1)
  have hbddT : ∀ x : Y.T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.T.taylor x)) := fun x =>
    ⟨‖x‖, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (Y.T.norm_coeff_taylor_le x I)⟩
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hεKK : ∀ l, (Y.εj l : P) ∈ Y.T.KK := fun l => by
    rw [Y.KK_eq]; exact (le_sup_left : Y.KKj ≤ _) (Y.εj l).2
  have hcl : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (Y.c l)) = extendByZero n a l := by
    intro l
    have e1 : Y.c l = Y.T.taylor ⟨_, hεKK l⟩ - C (Y.εj l : P) := by
      rw [Y.taylor_eq_subst_coordSeries_taylorCompleted (Y.εj l) (hεKK l), Y.tayj_ε, subst_add hcs, subst_C, subst_X hcs]; ring
    rw [e1, map_sub, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbddT _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← hTay]
    show g (E.i (Y.εj l)) - E.i (Y.εj l) = _
    rw [hg, evalHom_completedCoords]; ring
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (Y.T.st m)) = 0 := by
    rw [Y.T.st_eq, map_sub, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbddT _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← hTay]
    show g (E.i (Y.T.u m : P)) - E.i (Y.T.u m : P) = 0
    rw [hu, sub_self]
  have hwq := Y.st.quot.1 m
  have hupb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (baseToAll hj (Y.w m))) := ⟨1, fun I => by
    rw [coeff_map]
    exact (E.iso _).trans_le (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.norm_coeff_baseToAll_le hj _ I 1 zero_le_one hwq.1)⟩
  rw [Y.w_eq, map_subst hcs, ShiftedMonomials.evalTsum_subst (fun l => by rw [constantCoeff_map, (Y.c_int l).2, map_zero])
    (fun l I => by rw [coeff_map]; exact (E.iso _).trans_le ((Y.c_int l).1 I)) hb hupb] at e2
  have hf : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (Y.c l))) = extendByZero n a := funext hcl
  rw [hf, map_baseToAll, ShiftedMonomials.evalTsum_subst (fun l => constantCoeff_X _)
    (fun l I => by rw [coeff_X]; split_ifs <;> simp) (norm_extendByZero_lt_one E ha)
    ⟨1, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (hwq.1 I)⟩] at e2
  simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, extendByZero_castLE] using e2

theorem exists_evalTsum_trivialOnGraded_eq_on_coeffField (hTL : FiberSystems.TowerProperties.{u} p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTP : TaylorPointsDetermined.{u} k p)
    (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q)
    (hσ : IsIsometryFixing (E.i '' Y.T.K') σ) :
    ∃ (a : Fin j → E.Q) (g : E.Q ≃ₐ[k] E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.w m)) = 0) ∧
      (∀ x : Y.KKj, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x))) ∧
      ∀ x ∈ Y.Kj, g (E.i x) = σ (E.i x) := by
  have := completeSpace_of_sphericallyComplete E.big.sph
  obtain ⟨D⟩ := nonempty_baseQuotientData hTL Y
  have ha := norm_conjugateShift_lt_one D E σ hσ
  have hψ := norm_evalHom_sub_le Y E ha (uniformConst_nonneg D) (uniformConst_lt_one D) (norm_conjugateShift_le D E σ hσ)
  have hKj : ∀ x (hx : x ∈ Y.Kj), evalHom Y E ha ⟨x, Y.Kj_le hx⟩ = σ (E.i x) := fun x hx =>
    evalHom_conjugateShift_of_mem_coeffField D E σ hσ hUU hx
  have hk : ∀ (c : k) (hc : algebraMap k P c ∈ Y.KKj), evalHom Y E ha ⟨_, hc⟩ = algebraMap k E.Q c := by
    intro c hc
    have h1 : algebraMap k P c ∈ Y.Kj := by
      rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) (Y.T.le₁ (Y.T.P₀_k c))
    exact (hKj _ h1).trans (by rw [E.i.commutes, AlgEquiv.commutes])
  obtain ⟨g, hgG, hg⟩ := exists_trivialOnGraded_extension E (evalHom Y E ha) (uniformConst_lt_one D) hψ hk
  have hgKj : ∀ x ∈ Y.Kj, g (E.i x) = σ (E.i x) := fun x hx =>
    (hg ⟨x, Y.Kj_le hx⟩).trans (hKj x hx)
  have hu : ∀ l, g (E.i (Y.T.u l : P)) = E.i (Y.T.u l : P) := fun l => by
    have h1 : (Y.T.u l : P) ∈ Y.Kj := by rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) (Y.T.u l).2
    rw [hgKj _ h1]; exact hσ.2 _ ⟨_, (Y.T.u l).2, rfl⟩
  exact ⟨conjugateShift (Y := Y) E σ, g, ha, hgG, evalTsum_coordChange_eq_zero hTP hM E ha (uniformConst_nonneg D) (uniformConst_lt_one D) hψ g hg hu, hg,
    hgKj⟩

end

lemma evalTsum_zero_eq_constantCoeff {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation

end AmbientCoordinates
