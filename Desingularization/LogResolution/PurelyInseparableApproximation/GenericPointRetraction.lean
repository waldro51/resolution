module

public import Desingularization.CompleteValuedFields.RingOfIntegersResidue
public import Desingularization.LogResolution.UniformizationStates.TangentModels
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

section GenericIntegralPoint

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
      have := congrArg (AddMonoidAlgebra.coeff · I) h0
      rw [coeff_reduction hf.2, MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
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
    rw [coeff_reduction hf.2, MvPolynomial.coeff_zero, Finsupp.zero_apply]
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
    have := congrArg (AddMonoidAlgebra.coeff · I₀) h
    rw [coeff_reduction hf'.2, MvPolynomial.coeff_zero, Finsupp.zero_apply, coeff_smul, inv_mul_cancel₀ hI₀] at this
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

end GenericIntegralPoint

open MvPolynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

section
variable {κ₀ κ : Type u} [Field κ₀] [Field κ] (ι : κ₀ →+* κ) {m : ℕ}

def IsGenericOver (w : Fin m → κ) : Prop :=
  ∀ G : MvPolynomial (Fin m) κ₀, G ≠ 0 → eval w (map ι G) ≠ 0

lemma bind_sub_C_bind_add_C {R : Type u} [CommRing R] (c : Fin m → R) (G : MvPolynomial (Fin m) R) :
    bind₁ (fun l => X l - C (c l)) (bind₁ (fun l => X l + C (c l)) G) = G := by
  rw [bind₁_bind₁]
  have : (fun l => bind₁ (fun l => X l - C (c l)) (X l + C (c l) : MvPolynomial (Fin m) R)) = X := by
    funext l; simp [bind₁_X_right]
  rw [this, bind₁_X_left]; rfl

lemma eval_bind {R : Type u} [CommRing R] (w : Fin m → R) (f : Fin m → MvPolynomial (Fin m) R)
    (G : MvPolynomial (Fin m) R) : eval w (bind₁ f G) = eval (fun l => eval w (f l)) G := by
  have := eval₂Hom_bind₁ (RingHom.id R) w f G
  show eval₂ (RingHom.id R) w _ = eval₂ (RingHom.id R) (fun l => eval₂ (RingHom.id R) w (f l)) G
  simpa only [coe_eval₂Hom] using this

lemma isGenericOver_add_map {w : Fin m → κ} (hw : IsGenericOver ι w) (c : Fin m → κ₀) :
    IsGenericOver ι (fun l => w l + ι (c l)) := by
  intro G hG
  set G' := bind₁ (fun l => X l + C (c l)) G
  have hG' : G' ≠ 0 := by
    intro h0; apply hG
    rw [← bind_sub_C_bind_add_C c G]; simp only [G'] at h0; rw [h0, map_zero]
  have : eval (fun l => w l + ι (c l)) (map ι G) = eval w (map ι G') := by
    rw [eval_map, eval_map]
    have := eval₂Hom_bind₁ ι w (fun l => X l + C (c l)) G
    simp only [coe_eval₂Hom] at this
    rw [this]; congr 1; funext l; simp
  rw [this]; exact hw G' hG'

theorem eq_C_eval_zero_of_isGenericOver [Infinite κ₀] {t : Fin m → κ} (ht : IsGenericOver ι t) (F : MvPolynomial (Fin m) κ)
    (hF : ∀ w, IsGenericOver ι w → eval w F = eval 0 F) : F = C (eval 0 F) := by
  classical
  set H := bind₁ (fun l => C (t l) + X l) F - C (eval 0 F)
  have hH : ∀ c : Fin m → κ₀, eval (fun l => ι (c l)) H = 0 := by
    intro c
    have h1 := hF _ (isGenericOver_add_map ι ht c)
    simp only [H, map_sub, eval_C, eval_bind]
    rw [sub_eq_zero, ← h1]; congr 2; funext l; simp
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq κ₀ (H.totalDegree + 1)
  have hH0 : H = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => S.map ⟨ι, ι.injective⟩)
      (fun i => ?_) (fun x hx => ?_)
    · rw [Finset.card_map, hS]; exact Nat.lt_succ_of_le (degreeOf_le_totalDegree H i)
    · have : ∀ i, ∃ c ∈ S, ι c = x i := fun i => by
        simpa using hx i
      choose c _ hc using this
      have := hH c
      simp only [hc] at this; exact this
  have h2 : bind₁ (fun l => C (t l) + X l) F = C (eval 0 F) := sub_eq_zero.1 hH0
  have h3 := bind_sub_C_bind_add_C t F
  have h4 : (fun l => X l + C (t l)) = fun l => (C (t l) + X l : MvPolynomial (Fin m) κ) := by
    funext l; ring
  rw [h4, h2] at h3
  rw [← h3]; simp

end

section
variable {κ₀ κ : Type u} [Field κ₀] [Field κ] (ι : κ₀ →+* κ)

theorem exists_isGenericOver [Infinite κ₀] (hcard : Cardinal.mk κ₀ < Cardinal.mk κ) (m : ℕ) :
    ∃ t : Fin m → κ, IsGenericOver ι t := by
  classical
  letI := ι.toAlgebra
  haveI : FaithfulSMul κ₀ κ := (faithfulSMul_iff_algebraMap_injective κ₀ κ).2 ι.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ₀ κ
  have hinf : s.Infinite := by
    intro hfin
    haveI := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin κ₀ (Set.range ((↑) : s → κ))) κ
    have h2 : Cardinal.mk (Algebra.adjoin κ₀ (Set.range ((↑) : s → κ))) ≤ Cardinal.mk κ₀ := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine (Cardinal.mk_range_le).trans ((MvPolynomial.cardinalMk_le_max).trans ?_)
      haveI : Finite s := hfin.to_subtype
      have hs' : Cardinal.mk (↥s) ≤ Cardinal.mk κ₀ :=
        (Cardinal.mk_le_aleph0).trans (Cardinal.aleph0_le_mk κ₀)
      exact max_le (max_le le_rfl hs') (Cardinal.aleph0_le_mk κ₀)
    have := h1.trans (max_le h2 (Cardinal.aleph0_le_mk κ₀))
    exact absurd hcard (not_lt.2 this)
  let e : ℕ ↪ s := hinf.natEmbedding
  refine ⟨fun l => (e l : κ), fun G hG => ?_⟩
  let f : Fin m → s := fun l => e l
  have hf : Function.Injective f := fun a b h => Fin.ext (e.injective h)
  have hind : AlgebraicIndependent κ₀ (fun l : Fin m => (e l : κ)) := hs.1.comp f hf
  intro h0
  apply hG
  apply hind.eq_zero_of_aeval_eq_zero
  rw [aeval_def]
  rw [eval_map] at h0
  exact h0

end

section
variable {κ₀ κ : Type u} [Field κ₀] [Field κ] (ι : κ₀ →+* κ) {σ : Type}
  (ρ : κ → κ₀) (hadd : ∀ a b, ρ (a + b) = ρ a + ρ b) (hmul : ∀ a b, ρ (a * ι b) = ρ a * b)
  (hone : ∀ b, ρ (ι b) = b)

noncomputable def mapCoeffsRetraction (F : MvPolynomial σ κ) : MvPolynomial σ κ₀ :=
  ∑ I ∈ F.support, monomial I (ρ (F.coeff I))

include hadd in
lemma retraction_zero : ρ 0 = 0 := by
  have h := hadd 0 0; rw [add_zero] at h; linear_combination -h

include hadd in
lemma coeff_mapCoeffsRetraction (F : MvPolynomial σ κ) (I : σ →₀ ℕ) : (mapCoeffsRetraction ρ F).coeff I = ρ (F.coeff I) := by
  classical
  simp only [mapCoeffsRetraction, coeff_sum, coeff_monomial]
  by_cases hI : I ∈ F.support
  · rw [Finset.sum_eq_single I (fun b _ hb => if_neg hb) (fun h => absurd hI h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by intro h; subst h; exact hI hb)),
      notMem_support_iff.1 hI, retraction_zero ρ hadd]

include hadd in
lemma mapCoeffsRetraction_add (F G : MvPolynomial σ κ) : mapCoeffsRetraction ρ (F + G) = mapCoeffsRetraction ρ F + mapCoeffsRetraction ρ G := by
  ext I; rw [MvPolynomial.coeff_add, coeff_mapCoeffsRetraction ρ hadd, coeff_mapCoeffsRetraction ρ hadd, coeff_mapCoeffsRetraction ρ hadd, MvPolynomial.coeff_add, hadd]

include hadd in
lemma mapCoeffsRetraction_zero : mapCoeffsRetraction ρ (0 : MvPolynomial σ κ) = 0 := by
  ext I; rw [coeff_mapCoeffsRetraction ρ hadd, MvPolynomial.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_zero, Finsupp.zero_apply, retraction_zero ρ hadd]

include hadd in
lemma mapCoeffsRetraction_sum {ι' : Type*} (s : Finset ι') (F : ι' → MvPolynomial σ κ) :
    mapCoeffsRetraction ρ (∑ i ∈ s, F i) = ∑ i ∈ s, mapCoeffsRetraction ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapCoeffsRetraction_zero ρ hadd]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapCoeffsRetraction_add ρ hadd, ih]

include hadd hmul in
lemma mapCoeffsRetraction_C_mul_map (a : κ) (F : MvPolynomial σ κ₀) : mapCoeffsRetraction ρ (C a * map ι F) = C (ρ a) * F := by
  ext I; rw [coeff_mapCoeffsRetraction ρ hadd, coeff_C_mul, coeff_C_mul, coeff_map, hmul]

include hadd hmul hone in
lemma mapCoeffsRetraction_aeval_mul_map {M : ℕ} (q : MvPolynomial (Fin M) κ) (x : Fin M → MvPolynomial σ κ₀)
    (F : MvPolynomial σ κ₀) :
    mapCoeffsRetraction ρ (aeval (fun a => map ι (x a)) q * map ι F) = aeval x (mapCoeffsRetraction ρ q) * F := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum, Finset.sum_mul, mapCoeffsRetraction_sum ρ hadd,
    show mapCoeffsRetraction ρ q = ∑ J ∈ q.support, monomial J (ρ (q.coeff J)) from rfl, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, aeval_monomial, algebraMap_eq, algebraMap_eq, mul_assoc, mul_assoc]
  have : (J.prod fun a k => (map ι (x a)) ^ k) * map ι F = map ι ((J.prod fun a k => x a ^ k) * F) := by
    simp only [Finsupp.prod, map_mul, map_prod, map_pow]
  rw [this, mapCoeffsRetraction_C_mul_map ι ρ hadd hmul]

include hadd hone in
lemma mapCoeffsRetraction_map (F : MvPolynomial σ κ₀) : mapCoeffsRetraction ρ (map ι F) = F := by
  ext I; rw [coeff_mapCoeffsRetraction ρ hadd, coeff_map, hone]

include hadd hmul hone in
theorem isIntegral_adjoin_of_isIntegral_map {M : ℕ} (x : Fin M → MvPolynomial σ κ₀) (y : MvPolynomial σ κ₀)
    (h : IsIntegral (Algebra.adjoin κ (Set.range fun a => map ι (x a))) (map ι y)) :
    IsIntegral (Algebra.adjoin κ₀ (Set.range x)) y := by
  classical
  obtain ⟨p, hp, h0⟩ := h
  set d := p.natDegree
  have hq : ∀ i, ∃ q : MvPolynomial (Fin M) κ, aeval (fun a => map ι (x a)) q = (p.coeff i : MvPolynomial σ κ) := by
    intro i
    have h1 : ((p.coeff i : _) : MvPolynomial σ κ) ∈ (aeval (R := κ) fun a => map ι (x a)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff i).2
    obtain ⟨q, hq⟩ := h1; exact ⟨q, hq⟩
  choose q hq using hq
  rw [Polynomial.eval₂_eq_sum_range] at h0
  have hR : ∑ i ∈ Finset.range (d + 1), aeval (fun a => map ι (x a)) (q i) * map ι (y ^ i) = 0 := by
    rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, map_pow]; rfl
  have hR' : ∑ i ∈ Finset.range (d + 1), aeval x (mapCoeffsRetraction ρ (q i)) * y ^ i = 0 := by
    have := congrArg (mapCoeffsRetraction ρ) hR
    rw [mapCoeffsRetraction_sum ρ hadd, mapCoeffsRetraction_zero ρ hadd] at this
    rw [← this]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mapCoeffsRetraction_aeval_mul_map ι ρ hadd hmul hone]
  have hmem : ∀ i, aeval x (mapCoeffsRetraction ρ (q i)) ∈ Algebra.adjoin κ₀ (Set.range x) := by
    intro i; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have hd : aeval x (mapCoeffsRetraction ρ (q d)) = 1 := by
    have h1 : aeval (fun a => map ι (x a)) (q d) = 1 := by
      rw [hq]; rw [hp.coeff_natDegree]; rfl
    have := mapCoeffsRetraction_aeval_mul_map ι ρ hadd hmul hone (q d) x 1
    rw [h1, one_mul, mapCoeffsRetraction_map ι ρ hadd hone, mul_one] at this
    exact this.symm
  let p' : Polynomial (Algebra.adjoin κ₀ (Set.range x)) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i ⟨_, hmem i⟩
  have hcoeff : ∀ n, p'.coeff n = if n < d + 1 then ⟨_, hmem n⟩ else 0 := by
    intro n
    simp only [p', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    split_ifs with hn
    · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_range.2 hn) h),
        if_pos rfl]
    · exact Finset.sum_eq_zero fun b hb => if_neg (by intro h; subst h; exact hn (Finset.mem_range.1 hb))
  refine ⟨p', ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
      rw [hcoeff, if_neg (by omega)]
    · rw [hcoeff, if_pos (by omega)]; exact Subtype.ext hd
  · rw [Polynomial.eval₂_finsetSum, ← hR']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_monomial]; rfl

end

section
variable {κ₀ : Type u} [Field κ₀] {m M : ℕ}

theorem exists_finite_generators_of_isIntegral (x : Fin M → MvPolynomial (Fin m) κ₀)
    (h : ∀ l, IsIntegral (Algebra.adjoin κ₀ (Set.range x)) (X l : MvPolynomial (Fin m) κ₀)) :
    ∃ (s : ℕ) (b : Fin s → MvPolynomial (Fin m) κ₀), ∀ G : MvPolynomial (Fin m) κ₀,
      ∃ q : Fin s → MvPolynomial (Fin M) κ₀, G = ∑ i, aeval x (q i) * b i := by
  classical
  set A₀ := Algebra.adjoin κ₀ (Set.range x)
  haveI : Algebra.IsIntegral A₀ (MvPolynomial (Fin m) κ₀) := by
    constructor
    intro G
    induction G using MvPolynomial.induction_on with
    | C a =>
      have : (C a : MvPolynomial (Fin m) κ₀) = algebraMap A₀ _ ⟨C a, A₀.algebraMap_mem a⟩ := rfl
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => exact hp.add hq
    | mul_X p l hp => exact hp.mul (h l)
  haveI : Algebra.FiniteType A₀ (MvPolynomial (Fin m) κ₀) :=
    Algebra.FiniteType.of_restrictScalars_finiteType κ₀ A₀ _
  haveI : Module.Finite A₀ (MvPolynomial (Fin m) κ₀) := Algebra.IsIntegral.finite
  obtain ⟨s, b, hb⟩ := Module.Finite.exists_fin (R := A₀) (M := MvPolynomial (Fin m) κ₀)
  refine ⟨s, b, fun G => ?_⟩
  have hG : G ∈ Submodule.span A₀ (Set.range b) := by rw [hb]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A₀).1 hG
  have : ∀ i, ∃ q : MvPolynomial (Fin M) κ₀, aeval x q = (c i : MvPolynomial (Fin m) κ₀) := by
    intro i
    have h1 : ((c i : _) : MvPolynomial (Fin m) κ₀) ∈ (aeval (R := κ₀) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (c i).2
    obtain ⟨q, hq⟩ := h1; exact ⟨q, hq⟩
  choose q hq using this
  refine ⟨q, ?_⟩
  rw [← hc]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq]; rfl

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
