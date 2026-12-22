module

public import Desingularization.LogResolution.AdditivePolynomials.MatrixLinearSubstitution
public import Desingularization.LogResolution.AdditivePolynomials.ResidueOfNormLeOne
public import Desingularization.CompleteValuedFields.EvalTsum

@[expose] public section

section CongruentLift

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

noncomputable abbrev coeffValuationSubring := (NormedField.valuation (K := K')).valuationSubring

noncomputable def evalIntegral (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : P :=
  eval₂ ((K'.subtype).comp (coeffValuationSubring K').subtype) x G

noncomputable def reduceCoeffs (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') :=
  map (IsLocalRing.residue (coeffValuationSubring K')) G

lemma norm_coeffValuationSubring_le_one (a : coeffValuationSubring K') : ‖((a : K') : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2

lemma evalIntegral_eq_evalCoeffField (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x G = evalCoeffField K' x (map (coeffValuationSubring K').subtype G) := by
  rw [evalIntegral, evalCoeffField, eval₂_map]

@[simp] lemma evalIntegral_add (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x (G + H) = evalIntegral K' x G + evalIntegral K' x H :=
  eval₂_add _ _
@[simp] lemma evalIntegral_mul (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x (G * H) = evalIntegral K' x G * evalIntegral K' x H :=
  eval₂_mul _ _
@[simp] lemma evalIntegral_sub (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : evalIntegral K' x (G - H) = evalIntegral K' x G - evalIntegral K' x H :=
  (eval₂Hom _ x).map_sub G H
@[simp] lemma evalIntegral_C (a : coeffValuationSubring K') : evalIntegral K' x (C a) = ((a : K') : P) := eval₂_C _ _ _
@[simp] lemma reduceCoeffs_add (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : reduceCoeffs K' (G + H) = reduceCoeffs K' G + reduceCoeffs K' H :=
  map_add _ _ _
@[simp] lemma reduceCoeffs_mul (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : reduceCoeffs K' (G * H) = reduceCoeffs K' G * reduceCoeffs K' H :=
  map_mul _ _ _
@[simp] lemma reduceCoeffs_sub (G H : MvPolynomial (Fin M) (coeffValuationSubring K')) : reduceCoeffs K' (G - H) = reduceCoeffs K' G - reduceCoeffs K' H :=
  map_sub _ _ _
@[simp] lemma reduceCoeffs_C (a : coeffValuationSubring K') : reduceCoeffs K' (C a : MvPolynomial (Fin M) (coeffValuationSubring K')) = C (IsLocalRing.residue _ a) :=
  map_C _ _

variable {x}

lemma norm_evalIntegral_le_one (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : ‖evalIntegral K' x G‖ ≤ 1 :=
  norm_eval₂_le_one _ (fun c => norm_coeffValuationSubring_le_one K' c) x hx G

lemma norm_evalIntegral_lt_one (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) (coeffValuationSubring K'))
    (hG : ∀ d, ‖(((G.coeff d : coeffValuationSubring K') : K') : P)‖ < 1) : ‖evalIntegral K' x G‖ < 1 :=
  norm_eval₂_lt_one _ x hx G hG

lemma isReduction_map_subtype_reduceCoeffs (G : MvPolynomial (Fin M) (coeffValuationSubring K')) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (coeffValuationSubring K').subtype G : MvPolynomial (Fin M) K') : MvPowerSeries (Fin M) K') (reduceCoeffs K' G) :=
  fun d => ⟨G.coeff d, by simp [MvPolynomial.coeff_coe, coeff_map], by simp [reduceCoeffs, coeff_map]⟩

lemma exists_reduceCoeffs_eq_of_isReduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) :
    ∃ Gi : MvPolynomial (Fin M) (coeffValuationSubring K'), map (coeffValuationSubring K').subtype Gi = G ∧ reduceCoeffs K' Gi = Gb := by
  classical
  choose a ha hr using h
  refine ⟨∑ d ∈ G.support, monomial d (a d), ?_, ?_⟩
  · ext d
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', map_sum]
    split_ifs with hd
    · simpa [MvPolynomial.coeff_coe] using ha d
    · rw [notMem_support_iff.1 hd]; simp
  · ext d
    rw [reduceCoeffs, coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hd
    · exact hr d
    · have h0 : a d = 0 := Subtype.ext (by
        have := ha d; simp only [MvPolynomial.coeff_coe] at this
        rw [this, notMem_support_iff.1 hd]; rfl)
      rw [← hr d, h0, map_zero]

end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} {x : Fin M → P}
  (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))

def IsReductionKernelIdeal (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) : Prop :=
  (∀ a, ‖x a‖ ≤ 1) ∧ ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K',
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalCoeffField K' x G‖ < 1

variable {K' I}

theorem reduceCoeffs_mem_iff_norm_evalIntegral_lt_one (hI : IsReductionKernelIdeal K' x I) (G : MvPolynomial (Fin M) (coeffValuationSubring K')) :
    reduceCoeffs K' G ∈ I ↔ ‖evalIntegral K' x G‖ < 1 := by
  constructor
  · intro h
    obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
    obtain ⟨Gi, rfl, hGi⟩ := exists_reduceCoeffs_eq_of_isReduction K' hR
    have h1 : ‖evalIntegral K' x Gi‖ < 1 := by rwa [evalIntegral_eq_evalCoeffField]
    have h2 : ‖evalIntegral K' x (G - Gi)‖ < 1 := by
      refine norm_evalIntegral_lt_one K' hI.1 _ fun d => ?_
      have h0 : reduceCoeffs K' (G - Gi) = 0 := by rw [reduceCoeffs_sub, hGi, sub_self]
      have := congrArg (AddMonoidAlgebra.coeff · d) h0
      rw [reduceCoeffs, coeff_map, MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
      exact (residue_eq_zero_iff_norm_lt_one _).1 this
    have : evalIntegral K' x G = evalIntegral K' x Gi + evalIntegral K' x (G - Gi) := by rw [evalIntegral_sub]; ring
    rw [this]; exact norm_add_lt_one h1 h2
  · intro h
    exact (hI.2 _).2 ⟨_, isReduction_map_subtype_reduceCoeffs K' G, by rwa [← evalIntegral_eq_evalCoeffField]⟩

def IsCongrLiftModIdeal (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) (w : P)
    (W : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : Prop :=
  ‖w‖ ≤ 1 ∧ ∃ G : MvPolynomial (Fin M) (coeffValuationSubring K'), ‖evalIntegral K' x G - w‖ < 1 ∧ W - reduceCoeffs K' G ∈ I

variable (hI : IsReductionKernelIdeal K' x I)
include hI

lemma IsCongrLiftModIdeal.evalIntegral (G : MvPolynomial (Fin M) (coeffValuationSubring K')) : IsCongrLiftModIdeal K' x I (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G) (reduceCoeffs K' G) :=
  ⟨norm_evalIntegral_le_one K' hI.1 G, G, by simp, by simp⟩

lemma IsCongrLiftModIdeal.add {w w' : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W') : IsCongrLiftModIdeal K' x I (w + w') (W + W') := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  obtain ⟨hw', G', hG', hGI'⟩ := h'
  refine ⟨norm_add_le_one hw hw', G + G', ?_, ?_⟩
  · have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x (G + G') - (w + w') = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) + (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G' - w') := by rw [evalIntegral_add]; ring
    rw [this]; exact norm_add_lt_one hG hG'
  · have : W + W' - reduceCoeffs K' (G + G') = (W - reduceCoeffs K' G) + (W' - reduceCoeffs K' G') := by rw [reduceCoeffs_add]; ring
    rw [this]; exact I.add_mem hGI hGI'

lemma IsCongrLiftModIdeal.neg {w : P} {W} (h : IsCongrLiftModIdeal K' x I w W) : IsCongrLiftModIdeal K' x I (-w) (-W) := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨by rwa [norm_neg], -G, ?_, ?_⟩
  · have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x (-G) - -w = -(Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) := by
      rw [show -G = 0 - G by ring, evalIntegral_sub]; simp [Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral]; ring
    rw [this, norm_neg]; exact hG
  · have : -W - reduceCoeffs K' (-G) = -(W - reduceCoeffs K' G) := by
      rw [show -G = 0 - G by ring, reduceCoeffs_sub]; simp [reduceCoeffs]; ring
    rw [this]; exact I.neg_mem hGI

lemma IsCongrLiftModIdeal.sub {w w' : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W') : IsCongrLiftModIdeal K' x I (w - w') (W - W') := by
  simpa [sub_eq_add_neg] using h.add hI (h'.neg hI)

lemma IsCongrLiftModIdeal.mul {w w' : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W') : IsCongrLiftModIdeal K' x I (w * w') (W * W') := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  obtain ⟨hw', G', hG', hGI'⟩ := h'
  refine ⟨norm_mul_le_one hw hw', G * G', ?_, ?_⟩
  · have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x (G * G') - w * w' = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) * Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G' + w * (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G' - w') := by
      rw [evalIntegral_mul]; ring
    rw [this]
    exact norm_add_lt_one (norm_mul_lt_one_of_lt_of_le hG (norm_evalIntegral_le_one K' hI.1 _)) (norm_mul_lt_one_of_le_of_lt hw hG')
  · have : W * W' - reduceCoeffs K' (G * G') = (W - reduceCoeffs K' G) * W' + reduceCoeffs K' G * (W' - reduceCoeffs K' G') := by
      rw [reduceCoeffs_mul]; ring
    rw [this]; exact I.add_mem (I.mul_mem_right _ hGI) (I.mul_mem_left _ hGI')

lemma IsCongrLiftModIdeal.of_norm_sub_lt_one {w w' : P} {W} (h : IsCongrLiftModIdeal K' x I w W) (hw' : ‖w'‖ ≤ 1) (hd : ‖w - w'‖ < 1) : IsCongrLiftModIdeal K' x I w' W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨hw', G, ?_, hGI⟩
  have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w' = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) + (w - w') := by ring
  rw [this]; exact norm_add_lt_one hG hd

lemma IsCongrLiftModIdeal.of_sub_mem {w : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (hW : W' - W ∈ I) : IsCongrLiftModIdeal K' x I w W' := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  refine ⟨hw, G, hG, ?_⟩
  have : W' - reduceCoeffs K' G = (W' - W) + (W - reduceCoeffs K' G) := by ring
  rw [this]; exact I.add_mem hW hGI

lemma IsCongrLiftModIdeal.mem_iff_norm_lt_one {w : P} {W} (h : IsCongrLiftModIdeal K' x I w W) : W ∈ I ↔ ‖w‖ < 1 := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have e1 : W ∈ I ↔ reduceCoeffs K' G ∈ I := by
    constructor
    · intro hW; have := I.sub_mem hW hGI; simpa using this
    · intro hR; have := I.add_mem hGI hR; simpa using this
  rw [e1, reduceCoeffs_mem_iff_norm_evalIntegral_lt_one hI]
  have : w = Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) := by ring
  constructor
  · intro h1; rw [this]; rw [sub_eq_add_neg]; exact norm_add_lt_one h1 (by rwa [norm_neg])
  · intro h1
    have : Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G = (Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral K' x G - w) + w := by ring
    rw [this]; exact norm_add_lt_one hG h1

lemma IsCongrLiftModIdeal.sub_mem {w : P} {W W'} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w W') : W - W' ∈ I :=
  ((h.sub hI h').mem_iff_norm_lt_one hI).2 (by simp)

lemma IsCongrLiftModIdeal.norm_sub_lt_one {w w' : P} {W} (h : IsCongrLiftModIdeal K' x I w W) (h' : IsCongrLiftModIdeal K' x I w' W) : ‖w - w'‖ < 1 :=
  ((h.sub hI h').mem_iff_norm_lt_one hI).1 (by simp)

lemma IsCongrLiftModIdeal.one : IsCongrLiftModIdeal K' x I 1 1 := by
  have := IsCongrLiftModIdeal.evalIntegral hI (1 : MvPolynomial (Fin M) (coeffValuationSubring K'))
  rwa [Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral, eval₂_one, reduceCoeffs, map_one] at this

lemma IsCongrLiftModIdeal.zero : IsCongrLiftModIdeal K' x I 0 0 := by
  have := IsCongrLiftModIdeal.evalIntegral hI (0 : MvPolynomial (Fin M) (coeffValuationSubring K'))
  rwa [Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.evalIntegral, eval₂_zero, reduceCoeffs, map_zero] at this
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}

theorem exists_norm_evalIntegral_sub_evalTsum_lt_one [CompleteSpace P] (hx : ∀ a, ‖x a‖ ≤ 1) (c : MvPowerSeries (Fin M) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hK : ∀ I, MvPowerSeries.coeff I c ∈ K' ∧ ‖MvPowerSeries.coeff I c‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin M) (coeffValuationSubring K'), ‖evalIntegral K' x G - Desingularization.NonarchimedeanAnalysis.evalTsum x c‖ < 1 := by
  classical
  set t : (Fin M →₀ ℕ) → P := fun I => MvPowerSeries.coeff I c * I.prod fun m e => x m ^ e with ht
  have hmono : ∀ I : Fin M →₀ ℕ, ‖I.prod fun m e => x m ^ e‖ ≤ 1 := fun I =>
    norm_prod_le_one _ _ fun m _ => norm_pow_le_one (hx m) _
  have htle : ∀ I, ‖t I‖ ≤ ‖MvPowerSeries.coeff I c‖ := fun I => by
    rw [ht, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hmono I)
  have hsum : Summable t := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε =>
    (hc ε hε).subset fun I hI => le_trans hI (htle I)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin M →₀ ℕ), (S : Set _) = {I | (1 / 2 : ℝ) ≤ ‖MvPowerSeries.coeff I c‖} :=
    ⟨(hc (1 / 2) (by norm_num)).toFinset, by simp⟩
  let a : (Fin M →₀ ℕ) → coeffValuationSubring K' := fun I => ⟨⟨MvPowerSeries.coeff I c, (hK I).1⟩, mem_valuationSubring_iff_norm_le_one.2 (hK I).2⟩
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (a I), ?_⟩
  have hev : evalIntegral K' x (∑ I ∈ S, MvPolynomial.monomial I (a I)) = ∑ I ∈ S, t I := by
    rw [evalIntegral, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.eval₂_monomial]; rfl
  have hsplit := hsum.sum_add_tsum_compl (s := S)
  rw [hev, Desingularization.NonarchimedeanAnalysis.evalTsum, ← hsplit]
  have : ∑ I ∈ S, t I - (∑ I ∈ S, t I + ∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I) =
      -(∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I) := by ring
  rw [this, norm_neg]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 2) fun I => ?_) (by norm_num)
  have hI : (I : Fin M →₀ ℕ) ∉ (S : Set _) := I.2
  have hI' : (I : Fin M →₀ ℕ) ∉ {I | (1 / 2 : ℝ) ≤ ‖MvPowerSeries.coeff I c‖} := hS ▸ hI
  simp only [Set.mem_setOf_eq] at hI'
  exact (htle I).trans (le_of_lt (not_le.1 hI'))
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (hI : IsReductionKernelIdeal K' x I)
include hI

lemma IsCongrLiftModIdeal.of_isReduction {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) : IsCongrLiftModIdeal K' x I (evalCoeffField K' x G) Gb := by
  obtain ⟨Gi, rfl, rfl⟩ := exists_reduceCoeffs_eq_of_isReduction K' h
  rw [← evalIntegral_eq_evalCoeffField]; exact IsCongrLiftModIdeal.evalIntegral hI Gi

lemma IsCongrLiftModIdeal.of_isReduction_of_norm_sub_lt_one {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) {y : P} (hy : ‖evalCoeffField K' x G - y‖ < 1) : IsCongrLiftModIdeal K' x I y Gb := by
  have h1 := IsCongrLiftModIdeal.of_isReduction hI h
  refine h1.of_norm_sub_lt_one hI ?_ hy
  have : y = evalCoeffField K' x G - (evalCoeffField K' x G - y) := by ring
  rw [this]; exact norm_sub_le_one h1.1 hy.le

lemma IsCongrLiftModIdeal.exists_reduceCoeffs_of_isAffinoidGenerated [CompleteSpace P] {AA : Subring P} (hA : IsAffinoidGenerated K' AA x) {w : P} (hw : w ∈ AA)
    (hw1 : ‖w‖ ≤ 1) : ∃ G : MvPolynomial (Fin M) (coeffValuationSubring K'), IsCongrLiftModIdeal K' x I w (reduceCoeffs K' G) ∧
      ‖evalCoeffField K' x (MvPolynomial.map (coeffValuationSubring K').subtype G) - w‖ < 1 := by
  obtain ⟨c, hc, hK, rfl⟩ := hA.2.2.2 w hw
  obtain ⟨G, hG⟩ := exists_norm_evalIntegral_sub_evalTsum_lt_one hI.1 c hc fun I => ⟨(hK I).1, (hK I).2.trans hw1⟩
  exact ⟨G, (IsCongrLiftModIdeal.evalIntegral hI G).of_norm_sub_lt_one hI hw1 hG, by rwa [← evalIntegral_eq_evalCoeffField]⟩

lemma IsCongrLiftModIdeal.const (c : coeffValuationSubring K') : IsCongrLiftModIdeal K' x I ((c : K') : P) (MvPolynomial.C (IsLocalRing.residue _ c)) := by
  have := IsCongrLiftModIdeal.evalIntegral hI (MvPolynomial.C c : MvPolynomial (Fin M) (coeffValuationSubring K'))
  rwa [evalIntegral_C, reduceCoeffs_C] at this

lemma IsCongrLiftModIdeal.sum {ι : Type*} (s : Finset ι) {w : ι → P} {W : ι → MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : ∀ i ∈ s, IsCongrLiftModIdeal K' x I (w i) (W i)) : IsCongrLiftModIdeal K' x I (∑ i ∈ s, w i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCongrLiftModIdeal.zero hI
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hI (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma IsCongrLiftModIdeal.natCast (n : ℕ) : IsCongrLiftModIdeal K' x I (n : P) (n : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) := by
  induction n with
  | zero => simpa using IsCongrLiftModIdeal.zero hI
  | succ n ih => push_cast; exact ih.add hI (IsCongrLiftModIdeal.one hI)
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end CongruentLift

section LiftedAction

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}

structure ActionLiftConditions (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (CC : Subring P) (Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) (F : WeightEchelonBasis I Cb)
    (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) : Prop where
  hI : IsReductionKernelIdeal K' x I
  Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
    ∃ y ∈ CC, ‖evalCoeffField K' x G - y‖ < 1
  cl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, IsCongrLiftModIdeal K' x I z W
  stab : MemUnitriangularStabilizer Polynomial.C F.boundedDegreeRelations γ
  one : IsOneParameterSubgroup γ
  ne1 : γ ≠ 1

variable {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftConditions K' x I CC Cb F γ)
include H

lemma ActionLiftConditions.aeval_basis_mem (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : aeval F.y Q ∈ Cb := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Cb.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact Cb.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact Cb.mul_mem hp (F.mem i)

lemma ActionLiftConditions.exists_aeval_of_norm_le_one (z : CC) (hz : ‖(z : P)‖ ≤ 1) :
    ∃ Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'), IsCongrLiftModIdeal K' x I z (aeval F.y Q) := by
  obtain ⟨W, hW, hR⟩ := H.cl z z.2 hz
  obtain ⟨Q, hQ⟩ := F.gen W hW
  exact ⟨Q, hR.of_sub_mem H.hI (by rw [← neg_sub]; exact I.neg_mem hQ)⟩

lemma ActionLiftConditions.exists_isCongrLiftModIdeal_aeval (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : ∃ y : CC, IsCongrLiftModIdeal K' x I y (aeval F.y Q) := by
  obtain ⟨G, hG, y, hy, hlt⟩ := (H.Cb_eq _).1 (H.aeval_basis_mem Q)
  exact ⟨⟨y, hy⟩, IsCongrLiftModIdeal.of_isReduction_of_norm_sub_lt_one H.hI hG hlt⟩

open Classical in
noncomputable def ActionLiftConditions.residuePolynomial (z : CC) : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') :=
  if h : ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_aeval_of_norm_le_one z h) else 0

open Classical in
noncomputable def ActionLiftConditions.liftedActionCoeff (m : ℕ) (z : CC) : CC :=
  if m = 0 then z else
    if ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_isCongrLiftModIdeal_aeval ((linearSubstOfMatrix γ (H.residuePolynomial z)).coeff m)) else 0

lemma ActionLiftConditions.linearSubstOfMatrix_coeff_sub_mem (Q Q' : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) (h : aeval F.y Q - aeval F.y Q' ∈ I) (m : ℕ) :
    aeval F.y ((linearSubstOfMatrix γ Q).coeff m) - aeval F.y ((linearSubstOfMatrix γ Q').coeff m) ∈ I := by
  have h1 : Q - Q' ∈ Ideal.span F.boundedDegreeRelations := F.rel _ (by rwa [map_sub])
  have h2 := linearSubstOfMatrix_coeff_mem_ideal_span γ F.boundedDegreeRelations H.stab _ h1 m
  have h3 : Ideal.span F.boundedDegreeRelations ≤ I.comap (aeval F.y).toRingHom :=
    Ideal.span_le.2 fun Q hQ => hQ.2
  have := h3 h2
  simpa [map_sub, Polynomial.coeff_sub] using this

lemma ActionLiftConditions.isCongrLiftModIdeal_liftedActionCoeff (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) : IsCongrLiftModIdeal K' x I (H.liftedActionCoeff m z) (aeval F.y ((linearSubstOfMatrix γ Q).coeff m)) := by
  have hQz : IsCongrLiftModIdeal K' x I z (aeval F.y (H.residuePolynomial z)) := by
    rw [ActionLiftConditions.residuePolynomial, dif_pos hz]; exact Classical.choose_spec (H.exists_aeval_of_norm_le_one z hz)
  by_cases hm : m = 0
  · subst hm
    rw [ActionLiftConditions.liftedActionCoeff, if_pos rfl, linearSubstOfMatrix_coeff_zero γ H.one.1]; exact hQ
  · rw [ActionLiftConditions.liftedActionCoeff, if_neg hm, if_pos hz]
    refine (Classical.choose_spec (H.exists_isCongrLiftModIdeal_aeval ((linearSubstOfMatrix γ (H.residuePolynomial z)).coeff m))).of_sub_mem H.hI ?_
    exact H.linearSubstOfMatrix_coeff_sub_mem Q (H.residuePolynomial z) (hQ.sub_mem H.hI hQz) m
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftConditions K' x I CC Cb F γ)
include H

lemma ActionLiftConditions.norm_liftedActionCoeff_lt_one (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) (hW : aeval F.y ((linearSubstOfMatrix γ Q).coeff m) ∈ I) :
    ‖(H.liftedActionCoeff m z : P)‖ < 1 :=
  ((H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).mem_iff_norm_lt_one H.hI).1 hW

theorem ActionLiftConditions.isLiftedGaAction (K'' : Subfield P)
    (hbase : ∀ z : CC, (z : P) ∈ K'' → ‖(z : P)‖ ≤ 1 → ∃ c : Desingularization.NonarchimedeanAnalysis.NormResidueField K', IsCongrLiftModIdeal K' x I z (C c)) :
    IsLiftedGaAction K'' CC H.liftedActionCoeff where
  le m z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one z hz
    refine ⟨(H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).1, fun hlt => H.norm_liftedActionCoeff_lt_one z hz Q hQ m ?_⟩
    have h0 : aeval F.y Q - aeval F.y (0 : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) ∈ I := by
      rw [map_zero, sub_zero]; exact (hQ.mem_iff_norm_lt_one H.hI).2 hlt
    have := H.linearSubstOfMatrix_coeff_sub_mem Q 0 h0 m
    simpa using this
  zero z := by simp [ActionLiftConditions.liftedActionCoeff]
  fin z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one z hz
    refine ⟨(linearSubstOfMatrix γ Q).natDegree, fun m hm => H.norm_liftedActionCoeff_lt_one z hz Q hQ m ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]; exact I.zero_mem
  add m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_aeval_of_norm_le_one a ha
    obtain ⟨Qb, hQb⟩ := H.exists_aeval_of_norm_le_one b hb
    have hab : ‖((a + b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_add_le_one ha hb
    have hQab : IsCongrLiftModIdeal K' x I ((a + b : CC) : P) (aeval F.y (Qa + Qb)) := by
      push_cast; rw [map_add]; exact hQa.add H.hI hQb
    have h := ((H.isCongrLiftModIdeal_liftedActionCoeff _ hab _ hQab m).sub H.hI (H.isCongrLiftModIdeal_liftedActionCoeff a ha Qa hQa m)).sub H.hI (H.isCongrLiftModIdeal_liftedActionCoeff b hb Qb hQb m)
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  mul m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_aeval_of_norm_le_one a ha
    obtain ⟨Qb, hQb⟩ := H.exists_aeval_of_norm_le_one b hb
    have hab : ‖((a * b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_mul_le_one ha hb
    have hQab : IsCongrLiftModIdeal K' x I ((a * b : CC) : P) (aeval F.y (Qa * Qb)) := by
      push_cast; rw [map_mul]; exact hQa.mul H.hI hQb
    have hs := IsCongrLiftModIdeal.sum H.hI (Finset.range (m + 1)) (w := fun i => (H.liftedActionCoeff i a : P) * H.liftedActionCoeff (m - i) b)
      (W := fun i => aeval F.y ((linearSubstOfMatrix γ Qa).coeff i) * aeval F.y ((linearSubstOfMatrix γ Qb).coeff (m - i)))
      fun i _ => (H.isCongrLiftModIdeal_liftedActionCoeff a ha Qa hQa i).mul H.hI (H.isCongrLiftModIdeal_liftedActionCoeff b hb Qb hQb (m - i))
    have h := (H.isCongrLiftModIdeal_liftedActionCoeff _ hab _ hQab m).sub H.hI hs
    rw [map_mul, Polynomial.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  iter l m a ha := by
    obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one a ha
    have h1 := H.isCongrLiftModIdeal_liftedActionCoeff a ha Q hQ m
    have h2 := H.isCongrLiftModIdeal_liftedActionCoeff _ h1.1 _ h1 l
    have h3 := (IsCongrLiftModIdeal.natCast H.hI ((l + m).choose l)).mul H.hI (H.isCongrLiftModIdeal_liftedActionCoeff a ha Q hQ (l + m))
    have h := h2.sub H.hI h3
    rw [linearSubstOfMatrix_coeff_comp_coeff H.one, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_natCast,
      ← Nat.choose_symm_add] at h
    have h0 := (h.mem_iff_norm_lt_one H.hI).1 (by simp)
    push_cast; exact h0
  base m z hm hz hz1 := by
    obtain ⟨c, hc⟩ := hbase z hz hz1
    have hc' : IsCongrLiftModIdeal K' x I z (aeval F.y (C c)) := by rwa [aeval_C, MvPolynomial.algebraMap_eq]
    refine H.norm_liftedActionCoeff_lt_one z hz1 _ hc' m ?_
    rw [linearSubstOfMatrix_C, Polynomial.coeff_C, if_neg hm.ne', map_zero]; exact I.zero_mem
  ne := by
    obtain ⟨n, a, hn, hnot⟩ := exists_aeval_linearSubstOfMatrix_X_coeff_notMem F γ H.one.1 H.ne1
    obtain ⟨z, hz⟩ := H.exists_isCongrLiftModIdeal_aeval (X a)
    have h := H.isCongrLiftModIdeal_liftedActionCoeff z hz.1 _ hz n
    refine ⟨n, z, hn, hz.1, le_antisymm h.1 (not_lt.1 fun hlt => hnot ((h.mem_iff_norm_lt_one H.hI).2 hlt))⟩
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

end LiftedAction

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P)

noncomputable abbrev ambientValuationSubring (P : Type u) [NormedField P] [IsUltrametricDist P] := (NormedField.valuation (K := P)).valuationSubring

noncomputable def valuationSubringInclusion : coeffValuationSubring K' →+* ambientValuationSubring P where
  toFun a := ⟨((a : K') : P), mem_valuationSubring_iff_norm_le_one.2 (norm_coeffValuationSubring_le_one K' a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instIsLocalHomValuationSubringInclusion : IsLocalHom (valuationSubringInclusion K') where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    exact ha

noncomputable def residueFieldMapOfSubfield : Desingularization.NonarchimedeanAnalysis.NormResidueField K' →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.ResidueField.map (valuationSubringInclusion K')

lemma residueFieldMapOfSubfield_residue (a : coeffValuationSubring K') : residueFieldMapOfSubfield K' (IsLocalRing.residue _ a) = residueOfNormLeOne ((a : K') : P) := by
  rw [residueFieldMapOfSubfield, IsLocalRing.ResidueField.map_residue, ← residueOfNormLeOne_coe]; rfl

variable {K'} {M : ℕ} {x : Fin M → P} {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))}

noncomputable def residueEvalHom (K' : Subfield P) (x : Fin M → P) : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K') →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  eval₂Hom (residueFieldMapOfSubfield K') fun a => residueOfNormLeOne (x a)

lemma residueEvalHom_reduceCoeffs (hI : IsReductionKernelIdeal K' x I) (G : MvPolynomial (Fin M) (coeffValuationSubring K')) :
    residueEvalHom K' x (reduceCoeffs K' G) = residueOfNormLeOne (evalIntegral K' x G) := by
  rw [evalIntegral, residueOfNormLeOne_eval₂ _ ((residueFieldMapOfSubfield K').comp (IsLocalRing.residue _)) (fun c => norm_coeffValuationSubring_le_one K' c)
    (fun c => by simp [residueFieldMapOfSubfield_residue]) x hI.1, residueEvalHom, reduceCoeffs, coe_eval₂Hom, eval₂_map]

lemma residueEvalHom_eq_zero_of_mem (hI : IsReductionKernelIdeal K' x I) {Gb} (h : Gb ∈ I) : residueEvalHom K' x Gb = 0 := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
  obtain ⟨Gi, rfl, rfl⟩ := exists_reduceCoeffs_eq_of_isReduction K' hR
  rw [residueEvalHom_reduceCoeffs hI, residueOfNormLeOne_eq_zero_iff (norm_evalIntegral_le_one K' hI.1 Gi)]
  rwa [evalIntegral_eq_evalCoeffField]

lemma IsCongrLiftModIdeal.residueOfNormLeOne_eq_residueEvalHom (hI : IsReductionKernelIdeal K' x I) {w : P} {W} (h : IsCongrLiftModIdeal K' x I w W) : residueOfNormLeOne w = residueEvalHom K' x W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have h1 : residueEvalHom K' x W = residueEvalHom K' x (reduceCoeffs K' G) := by
    rw [← sub_eq_zero, ← map_sub]; exact residueEvalHom_eq_zero_of_mem hI hGI
  rw [h1, residueEvalHom_reduceCoeffs hI]
  exact (residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_evalIntegral_le_one K' hI.1 G) hw hG).symm
end
section
variable {κ S : Type u} [Field κ] [CommRing S] {m : ℕ}

lemma eval₂_linearSubstOfMatrix (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε : κ →+* S) (v : Fin m → S) (s : S)
    (Q : MvPolynomial (Fin m) κ) :
    Polynomial.eval₂ (eval₂Hom ε v) s (linearSubstOfMatrix γ Q) = eval₂ ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) Q := by
  have key : ((Polynomial.eval₂RingHom (eval₂Hom ε v) s).comp (linearSubstOfMatrix γ).toRingHom :
      MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [linearSubstOfMatrix_C]
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearSubstOfMatrix_X,
        Polynomial.coe_eval₂RingHom, coe_eval₂Hom, eval₂_X]
      rw [Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, coe_eval₂Hom, eval₂_X]
      congr 2
      ext c; simp
  exact congrArg (fun f => f Q) key

lemma map_aeval_eq_eval₂_of_map_C {M : ℕ} (Φ : MvPolynomial (Fin M) κ →+* S) (ε : κ →+* S)
    (hε : ∀ c, Φ (C c) = ε c) (y : Fin m → MvPolynomial (Fin M) κ) (Q : MvPolynomial (Fin m) κ) :
    Φ (aeval y Q) = eval₂ ε (fun l => Φ (y l)) Q := by
  have key : (Φ.comp (aeval y).toRingHom : MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun l => Φ (y l)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq, hε]
    · intro a; simp
  exact congrArg (fun f => f Q) key
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {CC : Subring P}
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} {F : WeightEchelonBasis I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))} (H : ActionLiftConditions K' x I CC Cb F γ)
  (yt : Fin F.m → CC) (hy : ∀ l, IsCongrLiftModIdeal K' x I (yt l : P) (F.y l))
include H hy

lemma ActionLiftConditions.residueOfNormLeOne_liftedActionCoeff (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) (m : ℕ) :
    residueOfNormLeOne (H.liftedActionCoeff m z : P) = eval₂ (residueFieldMapOfSubfield K') (fun l => residueOfNormLeOne (yt l : P)) ((linearSubstOfMatrix γ Q).coeff m) := by
  rw [(H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).residueOfNormLeOne_eq_residueEvalHom H.hI, map_aeval_eq_eval₂_of_map_C (residueEvalHom K' x) (residueFieldMapOfSubfield K') (fun c => by simp [residueEvalHom])]
  congr 1; funext l; exact ((hy l).residueOfNormLeOne_eq_residueEvalHom H.hI).symm

lemma ActionLiftConditions.residueOfNormLeOne_sum_liftedActionCoeff_mul_pow (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))
    (hQ : IsCongrLiftModIdeal K' x I z (aeval F.y Q)) {s : P} (hs : ‖s‖ ≤ 1) (N : ℕ) (hN : (linearSubstOfMatrix γ Q).natDegree < N) :
    residueOfNormLeOne (∑ m ∈ Finset.range N, (H.liftedActionCoeff m z : P) * s ^ m) =
      eval₂ (residueFieldMapOfSubfield K') (fun i => ∑ l, (γ i l).eval₂ (residueFieldMapOfSubfield K') (residueOfNormLeOne s) * residueOfNormLeOne (yt l : P)) Q := by
  have hD : ∀ m, ‖(H.liftedActionCoeff m z : P)‖ ≤ 1 := fun m => (H.isCongrLiftModIdeal_liftedActionCoeff z hz Q hQ m).1
  rw [residueOfNormLeOne_sum _ _ fun m _ => norm_mul_le_one (hD m) (norm_pow_le_one hs m), ← eval₂_linearSubstOfMatrix,
    Polynomial.eval₂_eq_sum_range' _ hN]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [residueOfNormLeOne_mul (hD m) (norm_pow_le_one hs m), residueOfNormLeOne_pow hs, H.residueOfNormLeOne_liftedActionCoeff yt hy z hz Q hQ m, coe_eval₂Hom]

theorem ActionLiftConditions.residue_basis_of_isFlowResidue (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖) {s : P} (hs : ‖s‖ ≤ 1)
    (hz : IsFlowResidue H.liftedActionCoeff s z) (i : Fin F.m) :
    residueOfNormLeOne (z (yt i)) = ∑ l, (γ i l).eval₂ (residueFieldMapOfSubfield K') (residueOfNormLeOne s) * residueOfNormLeOne (yt l : P) := by
  have hQ : IsCongrLiftModIdeal K' x I (yt i : P) (aeval F.y (X i : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))) := by
    rw [aeval_X]; exact hy i
  obtain ⟨M₀, hM₀⟩ := hz (yt i) (hy i).1
  set N := max M₀ ((linearSubstOfMatrix γ (X i : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K'))).natDegree + 1)
  have h1 := hM₀ N (le_max_left _ _)
  have hS : ‖∑ m ∈ Finset.range N, (H.liftedActionCoeff m (yt i) : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.isCongrLiftModIdeal_liftedActionCoeff _ (hy i).1 _ hQ m).1 (norm_pow_le_one hs m)
  rw [(residueOfNormLeOne_eq_iff ((hle _).trans (hy i).1) hS).2 h1,
    H.residueOfNormLeOne_sum_liftedActionCoeff_mul_pow yt hy _ (hy i).1 _ hQ hs N (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), eval₂_X]

lemma ActionLiftConditions.exists_lift_residue_eq_eval₂ (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : Desingularization.NonarchimedeanAnalysis.NormResidueField K', ∃ c : CC, IsCongrLiftModIdeal K' x I (c : P) (C q) ∧ residueOfNormLeOne (z c) = residueFieldMapOfSubfield K' q)
    (Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) : ∃ c : CC, IsCongrLiftModIdeal K' x I (c : P) (aeval F.y Q) ∧
      residueOfNormLeOne (z c) = eval₂ (residueFieldMapOfSubfield K') (fun i => residueOfNormLeOne (z (yt i))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨c, hc, hcz⟩ := hK q
    exact ⟨c, by rwa [aeval_C, MvPolynomial.algebraMap_eq], by rw [hcz, eval₂_C]⟩
  | add p q hp hq =>
    obtain ⟨c, hc, hcz⟩ := hp
    obtain ⟨d, hd, hdz⟩ := hq
    refine ⟨c + d, by push_cast; rw [map_add]; exact hc.add H.hI hd, ?_⟩
    rw [map_add, residueOfNormLeOne_add ((hle c).trans hc.1) ((hle d).trans hd.1), hcz, hdz, eval₂_add]
  | mul_X p i hp =>
    obtain ⟨c, hc, hcz⟩ := hp
    refine ⟨c * yt i, by push_cast; rw [map_mul, aeval_X]; exact hc.mul H.hI (hy i), ?_⟩
    rw [map_mul, residueOfNormLeOne_mul ((hle c).trans hc.1) ((hle _).trans (hy i).1), hcz, eval₂_mul, eval₂_X]

theorem ActionLiftConditions.isFlowResidue_of_residue_basis (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : Desingularization.NonarchimedeanAnalysis.NormResidueField K', ∃ c : CC, IsCongrLiftModIdeal K' x I (c : P) (C q) ∧ residueOfNormLeOne (z c) = residueFieldMapOfSubfield K' q) {s : P} (hs : ‖s‖ ≤ 1)
    (hgen : ∀ i, residueOfNormLeOne (z (yt i)) = ∑ l, (γ i l).eval₂ (residueFieldMapOfSubfield K') (residueOfNormLeOne s) * residueOfNormLeOne (yt l : P)) : IsFlowResidue H.liftedActionCoeff s z := by
  intro w hw
  obtain ⟨Q, hQ⟩ := H.exists_aeval_of_norm_le_one w hw
  refine ⟨(linearSubstOfMatrix γ Q).natDegree + 1, fun N hN => ?_⟩
  obtain ⟨c, hc, hcz⟩ := H.exists_lift_residue_eq_eval₂ yt hy z hle hK Q
  have hS : ‖∑ m ∈ Finset.range N, (H.liftedActionCoeff m w : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.isCongrLiftModIdeal_liftedActionCoeff _ hw _ hQ m).1 (norm_pow_le_one hs m)
  refine (residueOfNormLeOne_eq_iff ((hle w).trans hw) hS).1 ?_
  have hwc : residueOfNormLeOne (z w) = residueOfNormLeOne (z c) := by
    refine residueOfNormLeOne_eq_of_norm_sub_lt_one ((hle w).trans hw) ((hle c).trans hc.1) ?_
    rw [← map_sub]
    exact lt_of_le_of_lt (hle _) (by push_cast; exact hQ.norm_sub_lt_one H.hI hc)
  rw [hwc, hcz, H.residueOfNormLeOne_sum_liftedActionCoeff_mul_pow yt hy w hw Q hQ hs N hN]
  congr 1; funext i; exact hgen i
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
