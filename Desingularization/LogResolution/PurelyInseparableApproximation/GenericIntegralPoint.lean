module

public import Desingularization.CompleteValuedFields.RingOfIntegersResidue
public import Desingularization.LogResolution.UniformizationStates.TangentModels
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound

@[expose] public section

section IntegralRestrictedSeries

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def residueOrZero (x : E) : Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

lemma residueOrZero_coe (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) : residueOrZero (x : E) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) x := by
  rw [residueOrZero, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2)]

lemma residueOrZero_add {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOrZero (x + y) = residueOrZero x + residueOrZero y := by
  have := residueOrZero_coe (⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ + ⟨y, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hy⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
  rw [map_add, ← residueOrZero_coe, ← residueOrZero_coe] at this; exact this

lemma residueOrZero_mul {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOrZero (x * y) = residueOrZero x * residueOrZero y := by
  have := residueOrZero_coe (⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ * ⟨y, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hy⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
  rw [map_mul, ← residueOrZero_coe, ← residueOrZero_coe] at this; exact this

lemma residueOrZero_neg (x : E) : residueOrZero (-x) = - residueOrZero x := by
  by_cases hx : ‖x‖ ≤ 1
  · have := residueOrZero_coe (-⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
    rw [map_neg, ← residueOrZero_coe] at this; exact this
  · have hx' : ¬ ‖-x‖ ≤ 1 := by rwa [norm_neg]
    simp [residueOrZero, hx, hx']

lemma residueOrZero_sub {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOrZero (x - y) = residueOrZero x - residueOrZero y := by
  rw [sub_eq_add_neg, residueOrZero_add hx (by rwa [norm_neg]), residueOrZero_neg, sub_eq_add_neg]

lemma residueOrZero_zero : residueOrZero (0 : E) = 0 := by
  have := residueOrZero_coe (0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E); rw [map_zero] at this; exact this

lemma residueOrZero_one : residueOrZero (1 : E) = 1 := by
  have := residueOrZero_coe (1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E); rw [map_one] at this; exact this

lemma residueOrZero_eq_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residueOrZero x = 0 ↔ ‖x‖ < 1 := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
  rw [← residueOrZero_coe] at h
  constructor
  · intro h0; exact lt_of_le_of_ne hx fun h1 => h.2 h1 h0
  · intro hlt; by_contra h0; exact absurd (h.1 h0) (ne_of_lt hlt)

lemma residueOrZero_eq_zero_of_norm_lt_one {x : E} (hx : ‖x‖ < 1) : residueOrZero x = 0 := (residueOrZero_eq_zero_iff hx.le).2 hx

lemma residueOrZero_of_not_norm_le_one {x : E} (hx : ¬ ‖x‖ ≤ 1) : residueOrZero x = 0 := by simp [residueOrZero, hx]

lemma norm_eq_one_of_residueOrZero_ne_zero {x : E} (h : residueOrZero x ≠ 0) : ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · exact le_antisymm hx (not_lt.1 fun hlt => h ((residueOrZero_eq_zero_iff hx).2 hlt))
  · exact absurd (residueOrZero_of_not_norm_le_one hx) h

lemma residueOrZero_eq_of_norm_sub_lt_one {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residueOrZero x = residueOrZero y := by
  have := residueOrZero_eq_zero_of_norm_lt_one h
  rw [residueOrZero_sub hx hy, sub_eq_zero] at this; exact this

lemma exists_residueOrZero_eq (z : Desingularization.NonarchimedeanAnalysis.NormResidueField E) : ∃ x : E, ‖x‖ ≤ 1 ∧ residueOrZero x = z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2, residueOrZero_coe x⟩

lemma residueOrZero_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueOrZero (∑ i ∈ s, f i) = ∑ i ∈ s, residueOrZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueOrZero_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residueOrZero_add (hf a (Finset.mem_insert_self _ _)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma residueOrZero_ne_zero_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : residueOrZero x ≠ 0 := by
  intro h; rw [residueOrZero_eq_zero_iff hx.le] at h; exact absurd hx (ne_of_lt h)

end

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma coeffNormLeOne_mul [DecidableEq σ] {f g : MvPowerSeries σ E} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) :=
  fun I => by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

def integralRestrictedSeries (σ : Type) (E : Type u) [NormedField E] [IsUltrametricDist E] : Subring (MvPowerSeries σ E) where
  carrier := {f | CoeffNormLeOne f ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted f}
  mul_mem' {f g} hf hg := by classical exact ⟨coeffNormLeOne_mul hf.1 hg.1, isRestricted_mul hf.2 hg.2⟩
  one_mem' := ⟨fun I => by
      classical
      rw [coeff_one]; split_ifs <;> simp, by simpa using Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) (1 : E)⟩
  add_mem' {f g} hf hg := ⟨fun I => by
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf.1 I) (hg.1 I)),
    isRestricted_add hf.2 hg.2⟩
  zero_mem' := ⟨fun I => by simp, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero⟩
  neg_mem' {f} hf := ⟨fun I => by rw [map_neg, norm_neg]; exact hf.1 I, isRestricted_neg hf.2⟩

lemma mem_integralRestrictedSeries_iff {f : MvPowerSeries σ E} : f ∈ integralRestrictedSeries σ E ↔ CoeffNormLeOne f ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted f := Iff.rfl

lemma C_mem_integralRestrictedSeries {c : E} (hc : ‖c‖ ≤ 1) : (C c : MvPowerSeries σ E) ∈ integralRestrictedSeries σ E := by
  classical
  refine ⟨fun I => ?_, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c⟩
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma X_mem_integralRestrictedSeries (l : σ) : (X l : MvPowerSeries σ E) ∈ integralRestrictedSeries σ E := by
  classical
  refine ⟨fun I => ?_, ?_⟩
  · rw [coeff_X]; split_ifs <;> simp
  · intro δ hδ
    apply (Set.finite_singleton (Finsupp.single l 1)).subset
    intro I hI
    simp only [Set.mem_setOf_eq, coeff_X] at hI
    by_contra h
    rw [Set.mem_singleton_iff] at h
    rw [if_neg h, norm_zero] at hI; linarith

lemma smul_mem_integralRestrictedSeries {c : E} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) :
    c • f ∈ integralRestrictedSeries σ E := by
  rw [smul_eq_C_mul]; exact (integralRestrictedSeries σ E).mul_mem (C_mem_integralRestrictedSeries hc) hf

lemma supNorm_le_one_of_mem {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf.1

lemma mem_integralRestrictedSeries_of_supNorm_le_one {f : MvPowerSeries σ E} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hb : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : f ∈ integralRestrictedSeries σ E :=
  ⟨fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hr) I).trans hb, hr⟩

lemma finite_residueOrZero_coeff_ne_zero {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    {I : σ →₀ ℕ | residueOrZero (coeff I f) ≠ 0}.Finite :=
  (hf 1 one_pos).subset fun I hI => (norm_eq_one_of_residueOrZero_ne_zero hI).ge

noncomputable def reduction (f : MvPowerSeries σ E) : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E) :=
  open Classical in
  if h : Desingularization.NonarchimedeanAnalysis.IsRestricted f then AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun I => residueOrZero (coeff I f)) (finite_residueOrZero_coeff_ne_zero h)) else 0

lemma coeff_reduction {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (I : σ →₀ ℕ) :
    (reduction f).coeff I = residueOrZero (coeff I f) := by
  classical
  rw [reduction, dif_pos hf]; rfl

lemma reduction_add {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) (hg : g ∈ integralRestrictedSeries σ E) :
    reduction (f + g) = reduction f + reduction g := by
  ext I
  rw [MvPolynomial.coeff_add, coeff_reduction ((integralRestrictedSeries σ E).add_mem hf hg).2, coeff_reduction hf.2, coeff_reduction hg.2,
    map_add, residueOrZero_add (hf.1 I) (hg.1 I)]

lemma reduction_neg {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) : reduction (-f) = - reduction f := by
  ext I
  rw [MvPolynomial.coeff_neg, coeff_reduction ((integralRestrictedSeries σ E).neg_mem hf).2, coeff_reduction hf.2, map_neg, residueOrZero_neg]

lemma reduction_sub {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) (hg : g ∈ integralRestrictedSeries σ E) :
    reduction (f - g) = reduction f - reduction g := by
  rw [sub_eq_add_neg, reduction_add hf ((integralRestrictedSeries σ E).neg_mem hg), reduction_neg hg, sub_eq_add_neg]

lemma reduction_mul {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) (hg : g ∈ integralRestrictedSeries σ E) :
    reduction (f * g) = reduction f * reduction g := by
  classical
  ext I
  rw [MvPolynomial.coeff_mul, coeff_reduction ((integralRestrictedSeries σ E).mul_mem hf hg).2, coeff_mul,
    residueOrZero_sum _ _ fun x _ => by rw [norm_mul]; exact mul_le_one₀ (hf.1 _) (norm_nonneg _) (hg.1 _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [residueOrZero_mul (hf.1 _) (hg.1 _), coeff_reduction hf.2, coeff_reduction hg.2]

lemma reduction_C {c : E} (hc : ‖c‖ ≤ 1) : reduction (C c : MvPowerSeries σ E) = MvPolynomial.C (residueOrZero c) := by
  classical
  ext I
  rw [coeff_reduction (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c), MvPolynomial.coeff_C, coeff_C]
  by_cases h : I = 0
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), residueOrZero_zero]

lemma reduction_one : reduction (1 : MvPowerSeries σ E) = 1 := by
  have := reduction_C (σ := σ) (c := (1 : E)) (by simp); rwa [map_one, residueOrZero_one, map_one] at this

lemma reduction_zero : reduction (0 : MvPowerSeries σ E) = 0 := by
  have := reduction_C (σ := σ) (c := (0 : E)) (by simp); rwa [map_zero, residueOrZero_zero, map_zero] at this

lemma reduction_X (l : σ) : reduction (X l : MvPowerSeries σ E) = MvPolynomial.X l := by
  classical
  ext I
  rw [coeff_reduction (X_mem_integralRestrictedSeries l).2, MvPolynomial.coeff_X, coeff_X]
  split_ifs with h1 h2 h2
  · exact residueOrZero_one
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact residueOrZero_zero

lemma reduction_smul {c : E} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) :
    reduction (c • f) = MvPolynomial.C (residueOrZero c) * reduction f := by
  rw [smul_eq_C_mul, reduction_mul (C_mem_integralRestrictedSeries hc) hf, reduction_C hc]

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ E) (hf : ∀ i ∈ s, f i ∈ integralRestrictedSeries σ E) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add (hf a (Finset.mem_insert_self _ _))
      ((integralRestrictedSeries σ E).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma reduction_eq_zero_iff {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) : reduction f = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  constructor
  · intro h0
    have hlt : ∀ I, ‖coeff I f‖ < 1 := fun I => by
      have := congrArg (MvPolynomial.coeff I) h0
      rw [coeff_reduction hf.2, MvPolynomial.coeff_zero] at this
      exact (residueOrZero_eq_zero_iff (hf.1 I)).1 this
    set F := (hf.2 (1 / 2) (by norm_num)).toFinset
    set t : ℝ≥0 := F.sup fun I => ‖coeff I f‖₊
    have ht : t < 1 := by
      rw [Finset.sup_lt_iff (by norm_num)]
      intro I _; rw [← NNReal.coe_lt_coe]; simpa using hlt I
    have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (le_max_of_le_right (by norm_num)) fun I => ?_)
      (max_lt ht' (by norm_num : (1 / 2 : ℝ) < 1))
    by_cases hI : I ∈ F
    · have : ‖coeff I f‖₊ ≤ t := Finset.le_sup (f := fun I => ‖coeff I f‖₊) hI
      exact le_max_of_le_left (by exact_mod_cast this)
    · have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
      exact le_max_of_le_right (not_le.1 this).le
  · intro h
    ext I
    rw [coeff_reduction hf.2, MvPolynomial.coeff_zero]
    exact residueOrZero_eq_zero_of_norm_lt_one ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf.2) I).trans_lt h)

lemma reduction_congr_of_supNorm_sub_lt_one {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) (hg : g ∈ integralRestrictedSeries σ E) (h : Desingularization.NonarchimedeanAnalysis.supNorm (f - g) < 1) :
    reduction f = reduction g := by
  rw [← sub_eq_zero, ← reduction_sub hf hg, reduction_eq_zero_iff ((integralRestrictedSeries σ E).sub_mem hf hg)]; exact h

noncomputable def reductionHom : integralRestrictedSeries σ E →+* MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E) where
  toFun f := reduction (f : MvPowerSeries σ E)
  map_one' := reduction_one
  map_mul' f g := reduction_mul f.2 g.2
  map_zero' := reduction_zero
  map_add' f g := reduction_add f.2 g.2

lemma reductionHom_apply (f : integralRestrictedSeries σ E) : reductionHom f = reduction (f : MvPowerSeries σ E) := rfl

lemma isRestricted_coe (G : MvPolynomial σ E) : Desingularization.NonarchimedeanAnalysis.IsRestricted (G : MvPowerSeries σ E) := by
  intro δ hδ
  apply (G.support.finite_toSet).subset
  intro I hI
  simp only [Set.mem_setOf_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at hI; linarith

def IsIntegralCoeffs (G : MvPolynomial σ E) : Prop := ∀ I, ‖G.coeff I‖ ≤ 1

lemma coe_mem_integralRestrictedSeries {G : MvPolynomial σ E} (hG : IsIntegralCoeffs G) : (G : MvPowerSeries σ E) ∈ integralRestrictedSeries σ E :=
  ⟨fun I => by rw [MvPolynomial.coeff_coe]; exact hG I, isRestricted_coe G⟩

lemma isIntegralCoeffs_map_subtype (G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) : IsIntegralCoeffs (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G) := fun I => by
  rw [MvPolynomial.coeff_map]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (G.coeff I).2

lemma reduction_coe_map_subtype (G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) :
    reduction ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G : MvPolynomial σ E) : MvPowerSeries σ E) =
      MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) G := by
  ext I
  rw [coeff_reduction (isRestricted_coe _), MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact residueOrZero_coe _

lemma exists_map_subtype_eq_of_isIntegralCoeffs {G : MvPolynomial σ E} (hG : IsIntegralCoeffs G) :
    ∃ G' : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G' = G := by
  have : G ∈ Set.range (MvPolynomial.map (σ := σ) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hG I)⟩, rfl⟩
  obtain ⟨G', hG'⟩ := this; exact ⟨G', hG'⟩

lemma exists_map_residue_eq (x : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) :
    ∃ G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E), MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) G = x :=
  MvPolynomial.map_surjective _ IsLocalRing.residue_surjective x

end

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F] [IsUltrametricDist F]
  (i : E →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

noncomputable def residueOfIntegers : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F where
  toFun x := residueOrZero (i x)
  map_one' := by rw [OneMemClass.coe_one, map_one, residueOrZero_one]
  map_mul' x y := by
    rw [MulMemClass.coe_mul, map_mul, residueOrZero_mul (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2) (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 y.2)]
  map_zero' := by rw [ZeroMemClass.coe_zero, map_zero, residueOrZero_zero]
  map_add' x y := by
    rw [AddMemClass.coe_add, map_add, residueOrZero_add (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2) (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 y.2)]

lemma maximalIdeal_le_ker_residueOfIntegers : IsLocalRing.maximalIdeal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) ≤ RingHom.ker (residueOfIntegers i hi) := by
  intro x hx
  rw [RingHom.mem_ker]
  have h1 : ‖(x : E)‖ ≠ 1 := fun h => hx ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff x).2 h)
  show residueOrZero (i x) = 0
  exact residueOrZero_eq_zero_of_norm_lt_one (by rw [hi]; exact lt_of_le_of_ne (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2) h1)

noncomputable def residueFieldMap : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F := Ideal.Quotient.lift _ (residueOfIntegers i hi) (maximalIdeal_le_ker_residueOfIntegers i hi)

lemma residueFieldMap_residueOrZero (x : E) : residueFieldMap i hi (residueOrZero x) = residueOrZero (i x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [residueOrZero, dif_pos hx]
    exact Ideal.Quotient.lift_mk _ _ _
  · rw [residueOrZero_of_not_norm_le_one hx, map_zero, residueOrZero_of_not_norm_le_one (by rwa [hi])]

lemma isRestricted_map {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (map i f) :=
  fun δ hδ => by simpa [coeff_map, hi] using hf δ hδ

lemma reduction_map {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    reduction (map i f) = MvPolynomial.map (residueFieldMap i hi) (reduction f) := by
  ext I
  rw [coeff_reduction (isRestricted_map i hi hf), MvPolynomial.coeff_map, coeff_reduction hf, coeff_map, residueFieldMap_residueOrZero]

lemma map_mem_integralRestrictedSeries {σ : Type} {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) : map i f ∈ integralRestrictedSeries σ F :=
  ⟨fun I => by rw [coeff_map, hi]; exact hf.1 I, isRestricted_map i hi hf.2⟩

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end IntegralRestrictedSeries

section GenericIntegralPoint

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma exists_polynomial_norm_coeff_sub_lt {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSeries σ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E), ∀ I, ‖coeff I (f - ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g :
      MvPolynomial σ E) : MvPowerSeries σ E))‖ < δ := by
  classical
  set S := ((mem_integralRestrictedSeries_iff.1 hf).2 δ hδ).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 ((mem_integralRestrictedSeries_iff.1 hf).1 I)⟩, fun I => ?_⟩
  rw [map_sub, MvPolynomial.coeff_coe, map_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]
  by_cases hI : I ∈ S
  · rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => absurd hI h), if_pos rfl]
    simpa using hδ
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by intro h; subst h; exact hI hb)), sub_zero]
    have : ¬ δ ≤ ‖coeff I f‖ := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact not_le.1 this

end

section
variable {m : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

lemma residueOrZero_eval_map_subtype (g : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) (z : Fin m → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) :
    residueOrZero (MvPolynomial.eval (fun l => (z l : E)) (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g)) =
      MvPolynomial.eval (fun l => IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (z l))
        (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) g) := by
  have h1 : MvPolynomial.eval (fun l => (z l : E)) (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g) =
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype (MvPolynomial.eval z g) := by
    rw [MvPolynomial.eval_map]
    show _ = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype (MvPolynomial.eval₂ (RingHom.id _) z g)
    rw [MvPolynomial.hom_eval₂]; rfl
  have h2 : MvPolynomial.eval (fun l => IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (z l))
      (MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) g) =
      IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (MvPolynomial.eval z g) := by
    rw [MvPolynomial.eval_map]
    show _ = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) (MvPolynomial.eval₂ (RingHom.id _) z g)
    rw [MvPolynomial.hom_eval₂]; rfl
  rw [h1, h2]; exact residueOrZero_coe _

theorem residueOrZero_evalTsum {f : MvPowerSeries (Fin m) E} (hf : f ∈ integralRestrictedSeries (Fin m) E) {z : Fin m → E}
    (hz : ∀ l, ‖z l‖ ≤ 1) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ 1 ∧ residueOrZero (Desingularization.NonarchimedeanAnalysis.evalTsum z f) = MvPolynomial.eval (fun l => residueOrZero (z l)) (reduction f) := by
  have hle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz f (hasBoundedCoeffs_of_isRestricted (mem_integralRestrictedSeries_iff.1 hf).2)).trans (supNorm_le_one_of_mem hf)
  refine ⟨hle, ?_⟩
  obtain ⟨g, hg⟩ := exists_polynomial_norm_coeff_sub_lt hf (by norm_num : (0 : ℝ) < 1 / 2)
  set G : MvPowerSeries (Fin m) E := ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g : MvPolynomial (Fin m) E) :
    MvPowerSeries (Fin m) E)
  have hG : G ∈ integralRestrictedSeries (Fin m) E := coe_mem_integralRestrictedSeries (isIntegralCoeffs_map_subtype g)
  have hd : f - G ∈ integralRestrictedSeries (Fin m) E := (integralRestrictedSeries (Fin m) E).sub_mem hf hG
  have hsd : Desingularization.NonarchimedeanAnalysis.supNorm (f - G) < 1 :=
    lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hg I).le) (by norm_num)
  have hrd : reduction f = MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) g := by
    rw [reduction_congr_of_supNorm_sub_lt_one hf hG hsd]; exact reduction_coe_map_subtype g
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum z f = Desingularization.NonarchimedeanAnalysis.evalTsum z G + Desingularization.NonarchimedeanAnalysis.evalTsum z (f - G) := by
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hz (mem_integralRestrictedSeries_iff.1 hf).2 (mem_integralRestrictedSeries_iff.1 hG).2]; ring
  have hsmall : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (f - G)‖ < 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz _ (hasBoundedCoeffs_of_isRestricted (mem_integralRestrictedSeries_iff.1 hd).2)).trans_lt hsd
  have hGv : Desingularization.NonarchimedeanAnalysis.evalTsum z G = MvPolynomial.eval z (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype g) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; rfl
  have hGle : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z G‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hz G (hasBoundedCoeffs_of_isRestricted (mem_integralRestrictedSeries_iff.1 hG).2)).trans (supNorm_le_one_of_mem hG)
  rw [residueOrZero_eq_of_norm_sub_lt_one hle hGle (by rw [hev]; simpa using hsmall), hGv, hrd]
  have := residueOrZero_eval_map_subtype g (fun l => ⟨z l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hz l)⟩)
  simp only at this
  rw [this]
  congr 2
  funext l
  exact (residueOrZero_coe _).symm

end

section
variable {m : ℕ} {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] (i : E →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)

def IsGenericIntegralPoint (z : Fin m → F) : Prop :=
  (∀ l, ‖z l‖ ≤ 1) ∧ ∀ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E), G ≠ 0 →
    MvPolynomial.eval (fun l => residueOrZero (z l)) (MvPolynomial.map (residueFieldMap i hi) G) ≠ 0

lemma exists_coeff_ne_zero_norm_coeff_le {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h0 : f ≠ 0) :
    ∃ I₀, coeff I₀ f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖coeff I₀ f‖ := by
  classical
  obtain ⟨I₁, hI₁⟩ : ∃ I, coeff I f ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (MvPowerSeries.ext fun I => by simp [h I])
  have hpos : 0 < ‖coeff I₁ f‖ := norm_pos_iff.2 hI₁
  set S := (hf _ hpos).toFinset
  have hS : S.Nonempty := ⟨I₁, (Set.Finite.mem_toFinset _).2 (Set.mem_setOf.2 le_rfl)⟩
  obtain ⟨I₀, hI₀S, hmax⟩ := S.exists_max_image (fun I => ‖coeff I f‖) hS
  have h₀ : ‖coeff I₁ f‖ ≤ ‖coeff I₀ f‖ := Set.mem_setOf.1 ((Set.Finite.mem_toFinset (hf _ hpos)).1 hI₀S)
  refine ⟨I₀, norm_pos_iff.1 (hpos.trans_le h₀), fun I => ?_⟩
  by_cases hI : I ∈ S
  · exact hmax I hI
  · have : ¬ ‖coeff I₁ f‖ ≤ ‖coeff I f‖ := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
    exact (not_le.1 this).le.trans h₀

include hi in
theorem norm_evalTsum_map_eq_supNorm {f : MvPowerSeries (Fin m) E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {z : Fin m → F}
    (hz : IsGenericIntegralPoint i hi z) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f)‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  by_cases h0 : f = 0
  · subst h0; rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, norm_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  obtain ⟨I₀, hI₀, hmax⟩ := exists_coeff_ne_zero_norm_coeff_le hf h0
  set c := coeff I₀ f
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm f = ‖c‖ :=
    le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hmax) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I₀)
  set f' := c⁻¹ • f
  have hf' : f' ∈ integralRestrictedSeries (Fin m) E := by
    refine ⟨fun I => ?_, isRestricted_smul _ hf⟩
    rw [coeff_smul, norm_mul, norm_inv]
    rw [inv_mul_le_one₀ (norm_pos_iff.2 hI₀)]; exact hmax I
  have hrd : reduction f' ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff I₀) h
    rw [coeff_reduction hf'.2, MvPolynomial.coeff_zero, coeff_smul, inv_mul_cancel₀ hI₀] at this
    exact residueOrZero_ne_zero_of_norm_eq_one (norm_one) this
  have hQ : map i f' ∈ integralRestrictedSeries (Fin m) F := map_mem_integralRestrictedSeries i hi hf'
  obtain ⟨hle, hrc⟩ := residueOrZero_evalTsum hQ hz.1
  rw [reduction_map i hi hf'.2] at hrc
  have hne : residueOrZero (Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f')) ≠ 0 := by rw [hrc]; exact hz.2 _ hrd
  have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f')‖ = 1 := norm_eq_one_of_residueOrZero_ne_zero hne
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f') = i c⁻¹ * Desingularization.NonarchimedeanAnalysis.evalTsum z (map i f) := by
    have : map i f' = i c⁻¹ • map i f := by
      ext I; simp [f', coeff_map]
    rw [this, evalTsum_smul hz.1]
  rw [h2, norm_mul, hi, norm_inv] at h1
  rw [hsup]
  have hc : 0 < ‖c‖ := norm_pos_iff.2 hI₀
  field_simp at h1
  linarith

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end GenericIntegralPoint
