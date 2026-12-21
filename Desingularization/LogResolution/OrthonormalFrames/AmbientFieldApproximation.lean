import Desingularization.LogResolution.OrthonormalFrames.BaseQuotientData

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
