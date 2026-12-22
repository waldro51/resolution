module

public import Desingularization.SeparableResidueExtensions.SumRepresentationInClosure
public import Desingularization.SeparableResidueExtensions.NormedFieldResidue
public import Desingularization.LogResolution.ContractionFlows.BaseVariableInclusion
public import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation
public import Desingularization.ReductionOrder.AdmissibleSubst
public import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
public import Desingularization.SeparableResidueExtensions.ResidueSubfield
public import Desingularization.LogResolution.PurelyInseparableApproximation.GroundFieldApproximation
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Desingularization.SeparableResidueExtensions.SubfieldCoefficientLift
public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems

@[expose] public section

section CoeffFieldBasisNorm

section BaseCoordChangeImage

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateChange
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma coeff_baseToAll_embDomain (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (Finsupp.embDomain (BaseChangeConjugation.baseEmbedding hj) d) (baseToAll hj g) = coeff d g := by
  rw [BaseChangeConjugation.baseToAll_eq_rename]
  exact coeff_embDomain_rename _ _ _

lemma hasBoundedCoeffs_of_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun d => ?_⟩
  rw [← coeff_baseToAll_embDomain hj g d]
  exact hB _

lemma supNorm_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  classical
  have hu := DescendedModel.hasBoundedCoeffs_baseToAll hj hg
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_
    rw [DescendedModel.coeff_baseToAll]
    split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg _
    · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => ?_
    rw [← coeff_baseToAll_embDomain hj g d]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hu _

lemma baseToAll_mul (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f * g) = baseToAll hj f * baseToAll hj g := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_mul]

lemma baseToAll_add (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f + g) = baseToAll hj f + baseToAll hj g := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_add]

lemma baseToAll_sub (hj : j ≤ n) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (f - g) = baseToAll hj f - baseToAll hj g := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_sub]

lemma baseToAll_one (hj : j ≤ n) : baseToAll hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_one]

lemma baseToAll_zero (hj : j ≤ n) : baseToAll hj (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_zero]

lemma baseToAll_pow (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (e : ℕ) : baseToAll hj (f ^ e) = baseToAll hj f ^ e := by
  simp only [← DescendedModel.baseToAllAlgHom_apply, map_pow]

end

section
variable {P : Type u} [NormedField P] {j : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma subst_mul_of_constantCoeff_eq_zero (hw : ∀ m, constantCoeff (w m) = 0) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst w (f * g) = subst w f * subst w g := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_mul]

lemma subst_one_of_constantCoeff_eq_zero (hw : ∀ m, constantCoeff (w m) = 0) : subst w (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_one]

lemma subst_zero_of_constantCoeff_eq_zero (hw : ∀ m, constantCoeff (w m) = 0) : subst w (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasSubst_of_constantCoeff_eq_zero hw
  simp only [← MvPowerSeries.substAlgHom_apply hs, map_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ)

noncomputable def boundedEvalBaseToAll (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : P := by
  classical
  exact if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g) then Y.ξ ⟨baseToAll hj g, (Y.O_eq _).2 h⟩ else 0

lemma boundedEval_eq_boundedEvalBaseToAll (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (h : (f : MvPowerSeries (Fin n) Y.P₀) = baseToAll hj g) :
    Y.ξ f = boundedEvalBaseToAll Y g := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g) := h ▸ (Y.O_eq _).1 f.2
  rw [boundedEvalBaseToAll, dif_pos hb]
  congr 1
  exact Subtype.ext h

lemma boundedEvalBaseToAll_eq_boundedEval {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    boundedEvalBaseToAll Y g = Y.ξ ⟨baseToAll hj g, (Y.O_eq _).2 (DescendedModel.hasBoundedCoeffs_baseToAll hj hg)⟩ :=
  (boundedEval_eq_boundedEvalBaseToAll Y _ g rfl).symm

lemma norm_boundedEvalBaseToAll {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖boundedEvalBaseToAll Y g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, Y.ξ_iso]
  exact supNorm_baseToAll hj hg

lemma boundedEvalBaseToAll_mul {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : boundedEvalBaseToAll Y (g * g') = boundedEvalBaseToAll Y g * boundedEvalBaseToAll Y g' := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y hg', boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg'), ← map_mul]
  congr 1
  exact Subtype.ext (baseToAll_mul hj g g')

lemma boundedEvalBaseToAll_add {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : boundedEvalBaseToAll Y (g + g') = boundedEvalBaseToAll Y g + boundedEvalBaseToAll Y g' := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y hg', boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hg hg'), ← map_add]
  congr 1
  exact Subtype.ext (baseToAll_add hj g g')

lemma boundedEvalBaseToAll_sub {g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g') : boundedEvalBaseToAll Y (g - g') = boundedEvalBaseToAll Y g - boundedEvalBaseToAll Y g' := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y hg', boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hg hg'), ← map_sub]
  congr 1
  exact Subtype.ext (baseToAll_sub hj g g')

lemma boundedEvalBaseToAll_pow {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (e : ℕ) : boundedEvalBaseToAll Y (g ^ e) = boundedEvalBaseToAll Y g ^ e := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y hg, boundedEvalBaseToAll_eq_boundedEval Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hg e), ← map_pow]
  congr 1
  exact Subtype.ext (baseToAll_pow hj g e)

lemma boundedEvalBaseToAll_one : boundedEvalBaseToAll Y (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 1 := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, ← map_one Y.ξ]
  congr 1
  exact Subtype.ext (baseToAll_one hj)

lemma boundedEvalBaseToAll_zero : boundedEvalBaseToAll Y (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 0 := by
  rw [boundedEvalBaseToAll_eq_boundedEval Y Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, ← map_zero Y.ξ]
  congr 1
  exact Subtype.ext (baseToAll_zero hj)

lemma boundedEvalBaseToAll_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    boundedEvalBaseToAll Y (∑ i ∈ s, f i) = ∑ i ∈ s, boundedEvalBaseToAll Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedEvalBaseToAll_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      boundedEvalBaseToAll_add Y (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

def IsInBaseCoordChangeImage (x : P) : Prop := ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = boundedEvalBaseToAll Y (subst Y.w₀ g)

lemma baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0 := Y.st₀.quot.1

lemma isInBaseCoordChangeImage_mul {x y : P} (hx : IsInBaseCoordChangeImage Y x) (hy : IsInBaseCoordChangeImage Y y) : IsInBaseCoordChangeImage Y (x * y) := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨g', hg', rfl⟩ := hy
  refine ⟨g * g', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg', ?_⟩
  rw [subst_mul_of_constantCoeff_eq_zero (fun m => (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y m).2), boundedEvalBaseToAll_mul Y (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg)
    (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg')]

lemma isInBaseCoordChangeImage_one : IsInBaseCoordChangeImage Y (1 : P) :=
  ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, by rw [subst_one_of_constantCoeff_eq_zero (fun m => (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y m).2), boundedEvalBaseToAll_one]⟩

lemma isInBaseCoordChangeImage_zero : IsInBaseCoordChangeImage Y (0 : P) :=
  ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [subst_zero_of_constantCoeff_eq_zero (fun m => (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y m).2), boundedEvalBaseToAll_zero]⟩

lemma isInBaseCoordChangeImage_prod {ι : Type*} (s : Finset ι) (f : ι → P) (hf : ∀ i, IsInBaseCoordChangeImage Y (f i)) : IsInBaseCoordChangeImage Y (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsInBaseCoordChangeImage Y) (fun _ _ => isInBaseCoordChangeImage_mul Y) (isInBaseCoordChangeImage_one Y) fun i _ => hf i

lemma mem_coeffField_of_isInBaseCoordChangeImage {x : P} (hx : IsInBaseCoordChangeImage Y x) : x ∈ Y.T.K' := by
  obtain ⟨g, hg, rfl⟩ := hx
  have hb := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg
  rw [boundedEvalBaseToAll_eq_boundedEval Y hb]
  exact Y.K'_O _ g hg rfl

lemma norm_boundedEvalBaseToAll_subst_le_supNorm {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖boundedEvalBaseToAll Y (subst Y.w₀ g)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [norm_boundedEvalBaseToAll Y (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg)]
  exact Desingularization.NilpotentDerivations.OrderIdeals.supNorm_subst_le (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) hg

end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateChange

end BaseCoordChangeImage

section CoeffFieldBasisNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateChange
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → P) {M : ℝ} (hM : 0 < M) (h : ∀ i ∈ s, ‖f i‖ < M) :
    ‖∑ i ∈ s, f i‖ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma le_norm_of_norm_sub_lt {x y : P} (h : ‖x - y‖ < ‖x‖) : ‖x‖ ≤ ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖y‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y)
    rwa [add_sub_cancel] at this
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd (h2.trans_lt h) (lt_irrefl _)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ)
    {d : ℕ} (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hbas : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i))
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst Y.w₀ (c i') * bas i'))

include hbas in
lemma norm_boundedEvalBaseToAll_basis_le_one (l : Fin d) : ‖boundedEvalBaseToAll Y (bas l)‖ ≤ 1 := by
  rw [norm_boundedEvalBaseToAll Y ⟨1, hbas l⟩]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbas l)

include hbas hiso in
lemma norm_le_norm_sum_mul_basis_of_hasBoundedCoeffs (a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (ha : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a l)) (i : Fin d) :
    ‖boundedEvalBaseToAll Y (subst Y.w₀ (a i))‖ ≤ ‖∑ l, boundedEvalBaseToAll Y (subst Y.w₀ (a l)) * boundedEvalBaseToAll Y (bas l)‖ := by
  have hs : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Y.w₀ (a l)) := fun l => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst (baseCoordChange_hasIntegralCoeffs_constantCoeff_eq_zero Y) (ha l)
  have hb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas l) := fun l => ⟨1, hbas l⟩
  have e : ∑ l, boundedEvalBaseToAll Y (subst Y.w₀ (a l)) * boundedEvalBaseToAll Y (bas l) = boundedEvalBaseToAll Y (∑ l, subst Y.w₀ (a l) * bas l) := by
    rw [boundedEvalBaseToAll_sum Y _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l)]
    exact Finset.sum_congr rfl fun l _ => (boundedEvalBaseToAll_mul Y (hs l) (hb l)).symm
  rw [e, norm_boundedEvalBaseToAll Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l))]
  exact (norm_boundedEvalBaseToAll_subst_le_supNorm Y (ha i)).trans (hiso a ha i)

include hbas hiso in
lemma norm_div_le_norm_sum_div_mul_basis (r s : Fin d → P) (hr : ∀ l, IsInBaseCoordChangeImage Y (r l)) (hs : ∀ l, IsInBaseCoordChangeImage Y (s l)) (hs0 : ∀ l, s l ≠ 0)
    (i : Fin d) : ‖r i / s i‖ ≤ ‖∑ l, r l / s l * boundedEvalBaseToAll Y (bas l)‖ := by
  classical
  have hS0 : (∏ l, s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs0 l
  have hmem : ∀ l, IsInBaseCoordChangeImage Y (r l / s l * ∏ l, s l) := by
    intro l
    have : r l / s l * ∏ l, s l = r l * ∏ m ∈ Finset.univ.erase l, s m := by
      rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ l)]
      field_simp [hs0 l]
    rw [this]
    exact isInBaseCoordChangeImage_mul Y (hr l) (isInBaseCoordChangeImage_prod Y _ _ hs)
  choose a ha hae using hmem
  have h := norm_le_norm_sum_mul_basis_of_hasBoundedCoeffs Y bas hbas hiso a ha i
  simp_rw [← hae] at h
  have e2 : ∑ l, r l / s l * (∏ l, s l) * boundedEvalBaseToAll Y (bas l) = (∏ l, s l) * ∑ l, r l / s l * boundedEvalBaseToAll Y (bas l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e2, norm_mul, norm_mul, mul_comm ‖∏ l, s l‖] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hS0)

lemma exists_norm_sub_div_lt_of_mem_coeffField (x : P) (hx : x ∈ Y.T.K') : ∃ r s : P, IsInBaseCoordChangeImage Y r ∧ IsInBaseCoordChangeImage Y s ∧ s ≠ 0 ∧
    ((x = 0 ∧ r = 0) ∨ ‖x - r / s‖ < ‖x‖) := by
  by_cases h0 : x = 0
  · exact ⟨0, 1, isInBaseCoordChangeImage_zero Y, isInBaseCoordChangeImage_one Y, one_ne_zero, Or.inl ⟨h0, rfl⟩⟩
  obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := Y.K'_imm x hx h0
  refine ⟨Y.ξ a, Y.ξ b, ⟨g, hg, boundedEval_eq_boundedEvalBaseToAll Y a _ ha⟩, ⟨g', hg', boundedEval_eq_boundedEvalBaseToAll Y b _ hb⟩, ?_, Or.inr hlt⟩
  intro hb0
  rw [hb0, div_zero, sub_zero] at hlt
  exact lt_irrefl _ hlt

include hbas hiso in
lemma norm_le_norm_sum_mul_basis_of_mem_coeffField (c : Fin d → P) (hc : ∀ i, c i ∈ Y.T.K') (i : Fin d) :
    ‖c i‖ ≤ ‖∑ l, c l * boundedEvalBaseToAll Y (bas l)‖ := by
  classical
  choose r s hr hs hs0 hap using fun l => exists_norm_sub_div_lt_of_mem_coeffField Y (c l) (hc l)
  by_contra hlt
  rw [not_le] at hlt
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun l => ‖c l‖
  set M := ‖c i₀‖
  have hM : 0 < M := (norm_nonneg _).trans_lt (hlt.trans_le (hi₀ i))
  have hc0 : c i₀ ≠ 0 := norm_pos_iff.1 hM
  have hap₀ : ‖c i₀ - r i₀ / s i₀‖ < M := by
    rcases hap i₀ with h | h
    · exact absurd h.1 hc0
    · exact h
  have h1 : M ≤ ‖∑ l, r l / s l * boundedEvalBaseToAll Y (bas l)‖ :=
    (le_norm_of_norm_sub_lt hap₀).trans (norm_div_le_norm_sum_div_mul_basis Y bas hbas hiso r s hr hs hs0 i₀)
  have hD : ‖∑ l, (r l / s l - c l) * boundedEvalBaseToAll Y (bas l)‖ < M := by
    refine norm_sum_lt_of_forall_norm_lt _ _ hM fun l _ => ?_
    rw [norm_mul]
    rcases hap l with h | h
    · rw [h.1, h.2, zero_div, sub_zero, norm_zero, zero_mul]
      exact hM
    · rw [norm_sub_rev]
      calc ‖c l - r l / s l‖ * ‖boundedEvalBaseToAll Y (bas l)‖ ≤ ‖c l - r l / s l‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_boundedEvalBaseToAll_basis_le_one Y bas hbas l) (norm_nonneg _)
        _ < M := by
            rw [mul_one]
            exact h.trans_le (hi₀ l)
  have e : ∑ l, r l / s l * boundedEvalBaseToAll Y (bas l) =
      ∑ l, c l * boundedEvalBaseToAll Y (bas l) + ∑ l, (r l / s l - c l) * boundedEvalBaseToAll Y (bas l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 := (IsUltrametricDist.norm_add_le_max (∑ l, c l * boundedEvalBaseToAll Y (bas l))
    (∑ l, (r l / s l - c l) * boundedEvalBaseToAll Y (bas l))).trans_lt (max_lt (hlt.trans_le (hi₀ i)) hD)
  rw [← e] at h2
  exact lt_irrefl _ (h1.trans_lt h2)

end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateChange

end CoeffFieldBasisNorm

end CoeffFieldBasisNorm

section OrthogonalBasisOfBaseImage

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

def boundedEvalBaseImage {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ) : Set P :=
  {x | ∃ (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀), (f : MvPowerSeries (Fin n) Y.P₀) = baseToAll hj g ∧ x = Y.ξ f}

theorem exists_orthogonalBasis_boundedEvalBaseImage {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ) [Fact p.Prime] [CharP P p] :
    (1 : P) ∈ boundedEvalBaseImage Y ∧ (∀ x ∈ boundedEvalBaseImage Y, ∀ y ∈ boundedEvalBaseImage Y, x * y ∈ boundedEvalBaseImage Y) ∧ (boundedEvalBaseImage Y ⊆ (Y.Kj : Set P)) ∧
    ∃ (d : ℕ) (E : Fin d → P), (∀ i, E i ∈ boundedEvalBaseImage Y ∧ ‖E i‖ ≤ 1) ∧
      (∀ c : Fin d → P, (∀ i, c i ∈ Y.T.K') → ∀ i, ‖c i‖ ≤ ‖∑ l, c l * E l‖) ∧
      (∀ x ∈ boundedEvalBaseImage Y, ∃ c : Fin d → P, (∀ l, c l ∈ Y.T.K') ∧ x = ∑ l, c l * E l) ∧
      ∃ e : ℕ, ∀ i, ∃ c ∈ Y.T.K', ‖c‖ ≤ 1 ∧ ‖E i ^ p ^ e - c‖ < 1 := by
  classical
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, ⟨e, cc, hcc, hpow⟩⟩ := Y.st₀.quot
  have hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas i) := fun i => ⟨1, hbas i⟩
  have memDY : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → BaseCoordinateChange.boundedEvalBaseToAll Y g ∈ boundedEvalBaseImage Y := fun g hg =>
    ⟨⟨baseToAll hj g, (Y.O_eq _).2 (DescendedModel.hasBoundedCoeffs_baseToAll hj hg)⟩, g, rfl, BaseCoordinateChange.boundedEvalBaseToAll_eq_boundedEval Y hg⟩
  have ofDY : ∀ x ∈ boundedEvalBaseImage Y, ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ x = BaseCoordinateChange.boundedEvalBaseToAll Y g := by
    rintro x ⟨f, g, hf, rfl⟩
    exact ⟨g, BaseCoordinateChange.hasBoundedCoeffs_of_baseToAll hj (hf ▸ (Y.O_eq _).1 f.2), BaseCoordinateChange.boundedEval_eq_boundedEvalBaseToAll Y f g hf⟩
  refine ⟨?_, ?_, ?_, d, fun i => BaseCoordinateChange.boundedEvalBaseToAll Y (bas i),
    fun i => ⟨memDY _ (hb i), BaseCoordinateChange.norm_boundedEvalBaseToAll_basis_le_one Y bas hbas i⟩,
    fun c hc i => BaseCoordinateChange.norm_le_norm_sum_mul_basis_of_mem_coeffField Y bas hbas hiso c hc i, ?_, e, fun i => ?_⟩
  · rw [← BaseCoordinateChange.boundedEvalBaseToAll_one Y]; exact memDY 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  · intro x hx y hy
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨g', hg', rfl⟩ := ofDY y hy
    rw [← BaseCoordinateChange.boundedEvalBaseToAll_mul Y hg hg']; exact memDY _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg hg')
  · intro x hx
    rw [Y.Kj_eq]
    exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure hx)
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := ofDY x hx
    obtain ⟨c, hc, hgc⟩ := hdec g hg
    refine ⟨fun l => BaseCoordinateChange.boundedEvalBaseToAll Y (MvPowerSeries.subst Y.w₀ (c l)),
      fun l => BaseCoordinateChange.mem_coeffField_of_isInBaseCoordChangeImage Y ⟨c l, hc l, rfl⟩, ?_⟩
    have hs : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.subst Y.w₀ (c l)) := fun l => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw (hc l)
    rw [hgc, BaseCoordinateChange.boundedEvalBaseToAll_sum Y _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hs l) (hb l)]
    exact Finset.sum_congr rfl fun l _ => BaseCoordinateChange.boundedEvalBaseToAll_mul Y (hs l) (hb l)
  · obtain ⟨g, hg, hle⟩ := hpow (bas i) (hbas i)
    have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
    have hs := Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw hgb
    refine ⟨BaseCoordinateChange.boundedEvalBaseToAll Y (MvPowerSeries.subst Y.w₀ g), BaseCoordinateChange.mem_coeffField_of_isInBaseCoordChangeImage Y ⟨g, hgb, rfl⟩, ?_, ?_⟩
    · exact (BaseCoordinateChange.norm_boundedEvalBaseToAll_subst_le_supNorm Y hgb).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg)
    · rw [← BaseCoordinateChange.boundedEvalBaseToAll_pow Y (hb i), ← BaseCoordinateChange.boundedEvalBaseToAll_sub Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hb i) _) hs,
        BaseCoordinateChange.norm_boundedEvalBaseToAll Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hb i) _) hs)]
      exact hle.trans_lt hcc

end Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

end OrthogonalBasisOfBaseImage

section CompletedFieldPowers

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

theorem exists_pow_prime_pow_mem_completedField {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
    (Y : DescentLevel p η t j hj κ) [Fact p.Prime] [CharP P p] :
    ∃ a : ℕ, ∀ x ∈ Y.T.KK, x ^ p ^ a ∈ Y.KKj := by
  have : ExpChar P p := ExpChar.prime (Fact.out : p.Prime)
  refine ⟨Y.S₀.a, fun x hx => ?_⟩
  set F : P →+* P := iterateFrobenius P p Y.S₀.a with hF
  have hFx : ∀ y, F y = y ^ p ^ Y.S₀.a := fun y => by rw [hF, iterateFrobenius_def]
  have h1 : Y.KKj.map F ≤ Y.KKj := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hFx]
    exact Y.KKj.pow_mem hy _
  have h2 : η.fieldRange.toSubfield.map F ≤ Y.KKj := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, rfl⟩ := (AlgHom.mem_fieldRange (f := η)).1 hy
    rw [hFx, ← map_pow]
    have hg : g ^ p ^ Y.S₀.a ∈ Y.S₀.M := Y.S₀.pow_mem g
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ ⟨_, hg⟩) := ⟨‖Y.ι₀ (g ^ p ^ Y.S₀.a)‖, fun I => Y.S₀.vc.contr _ I⟩
    have hO : Y.S₀.Φ ⟨_, hg⟩ ∈ Y.O := (Y.O_eq _).2 hb
    have hξ := Y.ξ_L ⟨_, hg⟩ ⟨_, hO⟩ rfl
    rw [← hξ]
    exact Y.O_le _
  have h3 : Y.T.KK.map F ≤ Y.KKj := by
    rw [Y.KK_eq, Subfield.map_sup]
    exact sup_le h1 h2
  have hx' := h3 ⟨x, hx, rfl⟩
  rwa [hFx] at hx'

end Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

end CompletedFieldPowers

section TranscendentalResidue

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

theorem exists_norm_one_transcendental_residue {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (B : Subfield Q) (S : Set Q)
    (hBS : (B : Set Q) ⊆ S) (hS : Desingularization.LogResolution.DeckTransformations.CardLtResidueField S) :
    ∃ u : Q, ‖u‖ = 1 ∧ Transcendental (Desingularization.NilpotentDerivations.PrimitiveElements.residueSubfield B.subtype) (Desingularization.NilpotentDerivations.PrimitiveElements.residue u) := by
  classical
  set F := Desingularization.NilpotentDerivations.PrimitiveElements.residueSubfield B.subtype
  have hF : Cardinal.mk F ≤ Cardinal.mk S := by
    have h1 : Cardinal.mk F ≤ Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.integralSubring B.subtype) :=
      Cardinal.mk_le_of_surjective (f := Desingularization.NilpotentDerivations.PrimitiveElements.integralResidueToSubfield B.subtype) (by
        rintro ⟨_, ⟨a, rfl⟩⟩; exact ⟨a, rfl⟩)
    have h2 : Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.integralSubring B.subtype) ≤ Cardinal.mk B := Cardinal.mk_subtype_le _
    have h3 : Cardinal.mk B ≤ Cardinal.mk S := Cardinal.mk_le_mk_of_subset hBS
    exact h1.trans (h2.trans h3)
  have hlt : max (Cardinal.mk F) Cardinal.aleph0 < Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q) :=
    max_lt (lt_of_le_of_lt hF hS.1) hS.2
  have hex : ∃ θ : Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q, ¬ IsAlgebraic F θ := by
    by_contra hall
    push Not at hall
    have : Module.IsTorsionFree F (algebraicClosure F (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q)) :=
      DivisionSemiring.to_moduleIsTorsionFree
    have hle : Cardinal.mk (algebraicClosure F (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q)) ≤ max (Cardinal.mk F) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max F _
    have heq : Cardinal.mk (algebraicClosure F (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q)) = Cardinal.mk (Desingularization.NilpotentDerivations.PrimitiveElements.ResidueField Q) := by
      refine Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun θ => ?_)
      exact mem_algebraicClosure_iff.2 (hall θ)
    exact absurd (heq ▸ hle) (not_le.2 hlt)
  obtain ⟨θ, hθ⟩ := hex
  obtain ⟨x, hx, rfl⟩ := Desingularization.NilpotentDerivations.PrimitiveElements.exists_norm_le_one_residue_eq θ
  refine ⟨x, (Desingularization.NilpotentDerivations.PrimitiveElements.residue_ne_zero_iff hx).1 ?_, hθ⟩
  intro h0
  exact hθ (h0 ▸ isAlgebraic_zero)

end Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

end TranscendentalResidue

section SimpleRootsNearRange

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}

theorem exists_norm_pow_prime_pow_sub_lt_one (Y : DescentLevel p η t j hj κ) [Fact p.Prime] [CharP P p] :
    ∃ e : ℕ, ∀ x ∈ Y.Kj, ‖x‖ ≤ 1 → ∃ c ∈ Y.T.K', ‖c‖ ≤ 1 ∧ ‖x ^ p ^ e - c‖ < 1 := by
  obtain ⟨h1, hmul, -, d, E, hE, horth, hspan, e, hpow⟩ := exists_orthogonalBasis_boundedEvalBaseImage Y
  refine ⟨e, fun x hx hx1 => ?_⟩
  rw [Y.Kj_eq] at hx
  obtain ⟨c, hcK, rfl⟩ := Desingularization.NilpotentDerivations.PrimitiveElements.exists_sum_eq_of_mem_sup_closure Y.T.K' (boundedEvalBaseImage Y) h1 hmul d E (fun i => (hE i).1) hspan x hx
  have hc1 : ∀ l, ‖c l‖ ≤ 1 := fun l => (horth c hcK l).trans hx1
  choose c' hc'K hc'1 hc'E using hpow
  have : ExpChar P p := ExpChar.prime (Fact.out : p.Prime)
  refine ⟨∑ l, c l ^ p ^ e * c' l,
    Y.T.K'.sum_mem fun l _ => Y.T.K'.mul_mem (Y.T.K'.pow_mem (hcK l) _) (hc'K l),
    Desingularization.NilpotentDerivations.PrimitiveElements.norm_sum_le_one _ _ fun l _ => ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hc1 l)) (norm_nonneg _) (hc'1 l)
  · have hfr : (∑ l, c l * E l) ^ p ^ e = ∑ l, c l ^ p ^ e * E l ^ p ^ e := by
      rw [← iterateFrobenius_def (R := P) p e, map_sum]
      simp only [map_mul, iterateFrobenius_def]
    rw [hfr, ← Finset.sum_sub_distrib]
    refine Desingularization.NilpotentDerivations.PrimitiveElements.norm_sum_lt_one _ _ fun l _ => ?_
    rw [← mul_sub, norm_mul, norm_pow]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hc1 l))) (hc'E l)

theorem simpleRootsNearRange_coeffField_ambientField (Y : DescentLevel p η t j hj κ) [Fact p.Prime] [CharP k p] :
    Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.T.KK : Set P) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hK'Kj : Y.T.K' ≤ Y.Kj := by rw [Y.Kj_eq]; exact le_sup_left
  have hKjKK : (Y.Kj : Set P) ⊆ Y.T.KK := by
    intro x hx; rw [Y.KK_eq]; exact (le_sup_left : Y.KKj ≤ _) (Y.Kj_le hx)
  have h0 : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.T.K' : Set P) := fun z hz _ _ _ _ _ =>
    ⟨⟨z, hz⟩, by simp⟩
  obtain ⟨e, he⟩ := exists_norm_pow_prime_pow_sub_lt_one Y
  have h1 : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.Kj : Set P) := Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_pow_char_pow_near _ p e _ _ h0 he
  have h2 : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.KKj : Set P) := by
    refine Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_boundedSeries_dense (σ := Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Y.Kj (Y.KKj : Set P) (fun f => (Y.ζ f : P))
      (fun f g h hh => by rw [Y.ζ_add f g h hh]; rfl)
      (fun f g h hh => by rw [Y.ζ_mul f g h hh]; rfl)
      (fun f => Y.ζ_iso f) (fun c f hf => Y.ζ_C c f hf)
      (fun x hx => ?_) Y.T.K'.subtype Y.T.K'.subtype (fun _ => rfl) (fun a => hK'Kj a.2)
      (fun a => ⟨MvPowerSeries.C ⟨(a : P), hK'Kj a.2⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩)
      (fun a => by
        show ((Y.ζ _ : Y.KKj) : P) = (a : P)
        exact Y.ζ_C ⟨(a : P), hK'Kj a.2⟩ ⟨MvPowerSeries.C ⟨(a : P), hK'Kj a.2⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl)
      (fun a => by simp)
      (fun a I => ?_) (fun r hr0 hr1 => ?_) ?_ h1
    · obtain ⟨f, g, hfg⟩ := Y.ζ_dense ⟨x, hx⟩ 1 one_pos
      exact ⟨f, g, hfg⟩
    · classical
      rw [MvPowerSeries.coeff_C]; split_ifs
      · exact le_rfl
      · simp
    · obtain ⟨a, haP, ha⟩ := Y.T.P₀_onto r hr0.le
      exact ⟨a, hK'Kj (Y.T.le₁ haP), ha⟩
    · exact exists_norm_one_transcendental_residue Y.Kj (Y.T.KK : Set P) hKjKK Y.T.small
  obtain ⟨a, ha⟩ := exists_pow_prime_pow_mem_completedField Y
  refine Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_pow_char_pow_near _ p a _ _ h2 fun x hx hx1 => ⟨x ^ p ^ a, ha x hx, ?_, by simp⟩
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1

end

end Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation

end SimpleRootsNearRange

open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.SimpleRootApproximation Desingularization.NilpotentDerivations.PrimitiveElements

theorem coeffFieldSeparablyClosedInResidue {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    CoeffFieldSeparablyClosedInResidue k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hfr hsj Y _ _ _ W Z
  have : CompleteSpace Z.E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  have hKK : ∀ a : Y.T.K', (a : P) ∈ Y.T.KK := fun a => Y.T.le₂ a.2
  have hN₀ : ∀ x : P, x ∈ Y.T.KK → Z.E.i x ∈ Z.N₀ := fun x hx => by
    rw [Z.N₀_eq]; exact ⟨x, hx, rfl⟩
  set ι : Y.T.K' →+* Z.E.Q := (Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype with hιdef
  have hιB : ∀ a, ι a ∈ Z.N₀ := fun a => hN₀ _ (hKK a)
  have hmemψ : ∀ (a : Y.T.K') (m : ℕ),
      (-1) ^ m * Z.E.i (PowerSeries.coeff m (W.ψ a) : Y.T.K') ∈ Z.N₀ :=
    fun a m => Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem Z.N₀.one_mem) m) (hN₀ _ (hKK _))
  let Λs : Y.T.K' → MvPowerSeries Unit Z.N₀ := fun a I =>
    ⟨(-1) ^ (I ()) * Z.E.i (PowerSeries.coeff (I ()) (W.ψ a) : Y.T.K'), hmemψ a (I ())⟩
  have hΛc : ∀ a I, ((MvPowerSeries.coeff I (Λs a) : Z.N₀) : Z.E.Q) =
      (-1) ^ (I ()) * Z.E.i (PowerSeries.coeff (I ()) (W.ψ a) : Y.T.K') := fun a I => rfl
  have hΛn : ∀ a I, ‖((MvPowerSeries.coeff I (Λs a) : Z.N₀) : Z.E.Q)‖ ≤ ‖ι a‖ := by
    intro a I
    rw [hΛc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
    exact (W.le a (I ())).trans (Z.E.iso (a : P)).symm.le
  have hΛb : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Λs a) := fun a => ⟨‖ι a‖, fun I => hΛn a I⟩
  set Λ : Y.T.K' → {f : MvPowerSeries Unit Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := fun a => ⟨Λs a, hΛb a⟩
  have hB : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange ι (Z.N₀ : Set Z.E.Q) := by
    have h := Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_map Y.T.K'.subtype (Z.E.i : P →+* Z.E.Q) Z.E.iso _ (simpleRootsNearRange_coeffField_ambientField Y)
    have he : (Z.E.i : P →+* Z.E.Q) '' (Y.T.KK : Set P) = (Z.N₀ : Set Z.E.Q) := by
      rw [Z.N₀_eq]; rfl
    rwa [he] at h
  have hPrim : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Z.κ (Z.N : Set Z.E.Q) := by
    refine Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_boundedSeries_dense (σ := Unit) Z.N₀ (Z.N : Set Z.E.Q) Z.Z.ζ Z.Z.add Z.Z.mul Z.Z.iso
      Z.Z.cst (fun x hx => Z.Z.dense x hx 1 one_pos) ι Z.κ (fun a => ?_) hιB Λ (fun a => ?_)
      (fun a => ?_) (fun a I => hΛn a I) (fun r hr0 hr1 => ?_) ?_ hB
    · rw [Z.κ_iso]; exact (Z.E.iso (a : P)).symm
    · refine (Z.κ_eq a (Λ a) fun m => ?_).symm
      show ((MvPowerSeries.coeff (Finsupp.single () m) (Λs a) : Z.N₀) : Z.E.Q) = _
      rw [hΛc, Finsupp.single_eq_same]
    · show ((MvPowerSeries.coeff 0 (Λs a) : Z.N₀) : Z.E.Q) = ι a
      rw [hΛc]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, one_mul, W.const]
      rfl
    · obtain ⟨x, hxP, hx⟩ := Y.T.P₀_onto r hr0.le
      exact ⟨Z.E.i x, hN₀ _ (Y.T.le₂ (Y.T.le₁ hxP)), by rw [Z.E.iso, hx]⟩
    · refine exists_norm_one_transcendental_residue Z.N₀ (Z.N : Set Z.E.Q) (fun c hc => ?_) Z.small
      have hc' := Z.Z.cst ⟨c, hc⟩ ⟨MvPowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
      have hm := Z.Z.mem ⟨MvPowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
      rw [hc'] at hm
      exact hm
  exact Desingularization.NilpotentDerivations.PrimitiveElements.exists_near_fieldRange_of_simpleRootsNearRange Z.κ (Z.N : Set Z.E.Q) hPrim

end Desingularization.LogResolution.ArtinSchreierFlows
