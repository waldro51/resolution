import Desingularization.LogResolution.OrthonormalFrames.SupNormTransfer
import Desingularization.LogResolution.AdditivePolynomials.BlockNormTensorNorm
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation

section EvalFlagTaylor

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

def basePoint {Q : Type u} [Zero Q] {n j : ℕ} (a : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0

lemma norm_basePoint_lt_one {Q : Type u} [NormedField Q] {n j : ℕ} {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin n) :
    ‖basePoint (n := n) a m‖ < 1 := by
  unfold basePoint
  split_ifs
  · exact ha _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

lemma hasBoundedCoeffs_map_flagTaylor (x : L.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) :=
  ⟨‖(x : E.Q)‖, fun I => by rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I⟩

noncomputable def evalFlagTaylorAt : L.KKj →+* E'.Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum (basePoint (n := n) a) (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul (norm_basePoint_lt_one ha) (hasBoundedCoeffs_map_flagTaylor Y E' x) (hasBoundedCoeffs_map_flagTaylor Y E' y)
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_basePoint_lt_one ha) (hasBoundedCoeffs_map_flagTaylor Y E' x) (hasBoundedCoeffs_map_flagTaylor Y E' y)

lemma taylorPoint_eq_evalFlagTaylorAt (f : L.O) : Y.taylorPoint E' a f = evalFlagTaylorAt Y E' ha ⟨L.ξ f, L.O_le f⟩ := rfl

lemma norm_evalFlagTaylorAt (x : L.KKj) : ‖evalFlagTaylorAt Y E' ha x‖ = ‖(x : E.Q)‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (norm_basePoint_lt_one (n := n) ha)
  have hf : ∀ I, ‖coeff I (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))‖ ≤ ‖(x : E.Q)‖ := fun I => by
    rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I
  have h := RestrictTaylor.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ hf
  have hc : constantCoeff (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) = E'.i (x : E.Q) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
  rw [hc] at h
  have hxpos : 0 < ‖(x : E.Q)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
  have hlt : ‖evalFlagTaylorAt Y E' ha x - E'.i (x : E.Q)‖ < ‖E'.i (x : E.Q)‖ := by
    rw [E'.iso]; exact h.trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, E'.iso] at this
  exact this

noncomputable def baseToAllBounded : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O where
  toFun g := ⟨baseToAll hj g.1, (L.O_eq _).2 (hasBoundedCoeffs_baseToAll hj g.2)⟩
  map_one' := Subtype.ext (baseToAll_one hj)
  map_mul' f g := Subtype.ext (baseToAll_mul hj f.1 g.1)
  map_zero' := Subtype.ext (baseToAll_zero hj)
  map_add' f g := Subtype.ext (baseToAll_add hj f.1 g.1)

noncomputable def evalFlagTaylorBaseToAll : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* E'.Q :=
  (evalFlagTaylorAt Y E' ha).comp ((L.ξ.codRestrict L.KKj L.O_le).comp baseToAllBounded)

lemma norm_evalFlagTaylorBaseToAll (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : ‖evalFlagTaylorBaseToAll Y E' ha g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
  unfold evalFlagTaylorBaseToAll
  rw [RingHom.comp_apply, norm_evalFlagTaylorAt]
  show ‖L.ξ (baseToAllBounded g)‖ = _
  rw [L.ξ_iso]
  exact supNorm_baseToAll hj g.2

lemma taylorPoint_eq_evalFlagTaylorBaseToAll (f : L.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g) :
    Y.taylorPoint E' a f = evalFlagTaylorBaseToAll Y E' ha ⟨g, hg⟩ := by
  have hfe : f = baseToAllBounded (L := L) ⟨g, hg⟩ := Subtype.ext hf
  subst hfe
  rfl

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end EvalFlagTaylor

section TensorNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

lemma exists_common_denominator {F : Type u} [Field F] (R : Subring F) {r : ℕ} (c : Fin r → F)
    (hc : ∀ s, c s ∈ Subfield.closure (R : Set F)) : ∃ d ∈ R, d ≠ 0 ∧ ∀ s, d * c s ∈ R := by
  classical
  have h1 : ∀ s, ∃ d ∈ R, d ≠ 0 ∧ d * c s ∈ R := by
    intro s
    obtain ⟨x, hx, y, hy, hxy⟩ := Subfield.mem_closure_iff.1 (hc s)
    rw [Subring.closure_eq] at hx hy
    by_cases hy0 : y = 0
    · refine ⟨1, R.one_mem, one_ne_zero, ?_⟩
      rw [← hxy, hy0, div_zero, mul_zero]; exact R.zero_mem
    · refine ⟨y, hy, hy0, ?_⟩
      rw [← hxy, mul_div_cancel₀ _ hy0]; exact hx
  choose d hd hd0 hdc using h1
  refine ⟨∏ s, d s, R.prod_mem fun s _ => hd s, Finset.prod_ne_zero_iff.2 fun s _ => hd0 s, fun s => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), mul_assoc]
  exact R.mul_mem (R.prod_mem fun t _ => hd t) (hdc s)

lemma supNorm_le_iff_forall_norm_coeff_le {σ : Type} {E : Type u} [NormedField E] {F : MvPowerSeries σ E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (ρ : ℝ) :
    Desingularization.NonarchimedeanAnalysis.supNorm F ≤ ρ ↔ ∀ K, ‖coeff K F‖ ≤ ρ :=
  ⟨fun h K => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF K).trans h, fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((norm_nonneg _).trans (h 0)) h⟩

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma supNorm_comp_eq {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  refine le_antisymm (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hδ hF) ?_
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) = F := by
    rw [comp_comp_of_hasBoundedCoeffs hσ hδ hF]; simp only [h2]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F
  calc Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F)) := by rw [e]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ F) := Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hσ (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hδ hF)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  (S : TangentModelData p ι t j) (hj : j ≤ n)

lemma fiberCoeff_liftCombination {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (liftCombination S hj c h) I = ∑ s, c s * fiberCoeff hj (S.Φ (h s)) I := by
  unfold liftCombination
  rw [← fiberCoeffLinearMap_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [fiberCoeffLinearMap_apply, fiberCoeff_baseToAll_mul]

lemma tensorNorm_le_iff {r : ℕ} {c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) (ρ : ℝ) :
    tensorNorm S hj c h ≤ ρ ↔ ∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s * fiberCoeff hj (S.Φ (h s)) I) ≤ ρ := by
  have hE := hasBoundedCoeffs_liftCombination (S := S) (hj := hj) hc h
  rw [tensorNorm_eq_supNorm_liftCombination, supNorm_le_iff_forall_norm_coeff_le hE]
  simp_rw [← fiberCoeff_liftCombination S hj c h]
  constructor
  · intro H I
    rw [supNorm_le_iff_forall_norm_coeff_le (hasBoundedCoeffs_fiberCoeff hj hE I)]
    intro J; rw [coeff_fiberCoeff]; exact H _
  · intro H K
    rw [coeff_eq_coeff_fiberCoeff hj]
    exact (supNorm_le_iff_forall_norm_coeff_le (hasBoundedCoeffs_fiberCoeff hj hE _) ρ).1 (H _) _

lemma forall_supNorm_sum_fiberCoeff_comp_le_iff {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ} {g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s)) (h : Fin r → S.M) (ρ : ℝ) :
    (∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g s * fiberCoeff hj (S.Φ (h s)) I) ≤ ρ) ↔
      ∀ I, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g s * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (fiberCoeff hj (S.Φ (h s)) I)) ≤ ρ := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  set g' : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (g s)
  have hg' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g' s) := fun s => Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hσ (hg s)
  have hgg : ∀ s, g s = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (g' s) := fun s => by
    simp only [g']; rw [comp_comp_of_hasBoundedCoeffs hδ.1 hσ (hg s)]; simp only [h1]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
  have hV : ∀ s I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj (S.Φ (h s)) I) := fun s I => hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap S _) I
  have hsum : ∀ I, ∑ s, g s * Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (fiberCoeff hj (S.Φ (h s)) I) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (∑ s, g' s * fiberCoeff hj (S.Φ (h s)) I) := fun I => by
    rw [comp_sum_of_hasBoundedCoeffs hδ.1 _ _ fun s => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg' s) (hV s I)]
    exact Finset.sum_congr rfl fun s _ => by rw [comp_mul_of_hasBoundedCoeffs hδ.1 (hg' s) (hV s I), ← hgg]
  have hbd : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, g' s * fiberCoeff hj (S.Φ (h s)) I) := fun I =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg' s) (hV s I)
  simp_rw [hsum, supNorm_comp_eq hδ.1 (hbd _)]
  have hw : tensorNorm S hj g h = tensorNorm S hj g' h := by
    have := hδ.2.2 r g' h hg'
    rw [← this]; congr 1; funext s; exact hgg s
  rw [← tensorNorm_le_iff S hj hg h, ← tensorNorm_le_iff S hj hg' h, hw]

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end TensorNorm

section SeriesMapFiberCoefficient

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

noncomputable def seriesMapFiberCoeff (S : TangentModelData p ι t j) (hj : j ≤ n) {r : ℕ} (h₀ : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (s : Fin r) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ⟨fiberCoeff hj (S.Φ (h₀ s)) I, hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap S _) I⟩

noncomputable def seriesMapFiberCoeffComp (S : TangentModelData p ι t j) (hj : j ≤ n) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {r : ℕ}
    (h₀ : Fin r → S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (s : Fin r) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P :=
  ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (seriesMapFiberCoeff S hj h₀ I s).1, Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hδ (seriesMapFiberCoeff S hj h₀ I s).2⟩

lemma norm_sum_mul_evalFlagTaylorBaseToAll_mul_norm {r : ℕ} (c : Fin r → E'.Q) (d : E'.Q) (g W : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (hg : ∀ s, evalFlagTaylorBaseToAll Y E' ha (g s) = d * c s) :
    ‖∑ s, c s * evalFlagTaylorBaseToAll Y E' ha (W s)‖ * ‖d‖ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, (g s).1 * (W s).1) := by
  rw [mul_comm, ← norm_mul, Finset.mul_sum]
  have e : ∑ s, d * (c s * evalFlagTaylorBaseToAll Y E' ha (W s)) = evalFlagTaylorBaseToAll Y E' ha (∑ s, g s * W s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hg]; ring
  rw [e, norm_evalFlagTaylorBaseToAll]
  congr 1
  simp

lemma norm_sum_fiberCoeffBounded_le_iff_fiberCoeffComp (hL : SupNormEquivTransferOfBounded.{u}) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S₀ hj δ) {r : ℕ} (h₀ : Fin r → S₀.M)
    (c : Fin r → E'.Q) (ρ : ℝ) :
    (∀ I, ‖∑ s, c s * evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeff S₀ hj h₀ I s)‖ ≤ ρ) ↔
      ∀ I, ‖∑ s, c s * evalFlagTaylorBaseToAll Y E' ha (seriesMapFiberCoeffComp S₀ hj hδ.1 h₀ I s)‖ ≤ ρ := by
  set R := (evalFlagTaylorBaseToAll Y E' ha).range
  set K₀ := Subfield.closure (R : Set E'.Q)
  have hmem : ∀ g, evalFlagTaylorBaseToAll Y E' ha g ∈ K₀ := fun g => Subfield.subset_closure ⟨g, rfl⟩
  set C : ℝ := ∑ s, Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ (h₀ s))
  have hVC : ∀ I s, Desingularization.NonarchimedeanAnalysis.supNorm (seriesMapFiberCoeff S₀ hj h₀ I s).1 ≤ C := fun I s =>
    (supNorm_fiberCoeff_le hj (hasBoundedCoeffs_seriesMap S₀ _) I).trans
      (Finset.single_le_sum (f := fun s => Desingularization.NonarchimedeanAnalysis.supNorm (S₀.Φ (h₀ s))) (fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ s))
  refine hL K₀ E'.Q K₀.subtype (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) r (fun I s => ⟨_, hmem (seriesMapFiberCoeff S₀ hj h₀ I s)⟩)
    (fun I s => ⟨_, hmem (seriesMapFiberCoeffComp S₀ hj hδ.1 h₀ I s)⟩) C (fun y => rfl) (fun I s => ⟨?_, ?_⟩) ?_ c ρ
  · show ‖evalFlagTaylorBaseToAll Y E' ha _‖ ≤ C
    rw [norm_evalFlagTaylorBaseToAll]; exact hVC I s
  · show ‖evalFlagTaylorBaseToAll Y E' ha _‖ ≤ C
    rw [norm_evalFlagTaylorBaseToAll]; exact (Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.supNorm_comp_le hδ.1 (seriesMapFiberCoeff S₀ hj h₀ I s).2).trans (hVC I s)
  intro c0 ρ0
  obtain ⟨d, hdR, hd0, hdc⟩ := exists_common_denominator R (fun s => (c0 s : E'.Q)) (fun s => (c0 s).2)
  choose g hg using fun s => (hdc s)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hn : ∀ W : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, (hW : ∀ s, evalFlagTaylorBaseToAll Y E' ha (W s) ∈ K₀) →
      (‖∑ s, c0 s * (⟨_, hW s⟩ : K₀)‖ ≤ ρ0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, (g s).1 * (W s).1) ≤ ρ0 * ‖d‖) := by
    intro W hW
    rw [← norm_sum_mul_evalFlagTaylorBaseToAll_mul_norm Y E' ha (fun s => (c0 s : E'.Q)) d g W hg, mul_le_mul_iff_left₀ hdpos]
    have : ((∑ s, c0 s * (⟨_, hW s⟩ : K₀) : K₀) : E'.Q) = ∑ s, (c0 s : E'.Q) * evalFlagTaylorBaseToAll Y E' ha (W s) := by
      simp
    rw [← this]; rfl
  simp_rw [hn]
  have hg' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s).1 := fun s => (g s).2
  exact forall_supNorm_sum_fiberCoeff_comp_le_iff S₀ hj hδ hg' h₀ (ρ0 * ‖d‖)

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers

end SeriesMapFiberCoefficient
