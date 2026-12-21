module

public import Desingularization.LogResolution.ContractionFlows.BaseVariableInclusion
public import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation
public import Desingularization.ReductionOrder.AdmissibleSubst

@[expose] public section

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
