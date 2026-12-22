module

public import Desingularization.LogResolution.AdditivePolynomials.BaseSupportedSeries
public import Desingularization.BoundedPowerSeries.UnitPolydiscAut

@[expose] public section

section CoordinateChange

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F)

lemma constantCoeff_coordChange (m : Fin j) : constantCoeff (Y.w m) = 0 := (Y.st.quot.1 m).2

lemma hasSubst_coordChange : HasSubst Y.w := hasSubst_of_constantCoeff_zero (constantCoeff_coordChange Y)

lemma constantCoeff_baseToAll (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (baseToAll hj f) = constantCoeff f := by
  have h0 : SupportInBase j (0 : Fin n →₀ ℕ) := fun m hm => by simp at hm
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_baseToAll, if_pos h0,
    ← coeff_zero_eq_constantCoeff_apply]
  congr 1; ext m; simp [restrictBase]

lemma hasSubst_baseToAll_coordChange : HasSubst (fun i => baseToAll hj (Y.w i)) :=
  hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_baseToAll, constantCoeff_coordChange]

lemma hasSubst_coordSeries : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma baseToAll_subst_coordChange (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (subst Y.w G) = subst (fun i => baseToAll hj (Y.w i)) G := by
  unfold baseToAll
  rw [subst_comp_subst_apply (hasSubst_coordChange Y) (hasSubst_X_castLE hj)]

lemma subst_baseSeries (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst Y.T.st G = subst Y.c (baseToAll hj (subst Y.w G)) := by
  rw [baseToAll_subst_coordChange, subst_comp_subst_apply (hasSubst_baseToAll_coordChange Y) (hasSubst_coordSeries Y)]
  congr 1; funext i; exact Y.w_eq i

variable (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
include hw

lemma comp_coordChange_eq_subst (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w G = subst Y.w G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_coordChange Y) G

include Fr in
lemma eq_zero_of_subst_coordSeries_baseToAll_eq_zero {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (h : subst Y.c (baseToAll hj F) = 0) : F = 0 := by
  have := completeSpace_of_framedSeriesSetting U
  obtain ⟨winv, hwinv, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hw
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hwinv
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 h21
  have ha1' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Y.w := fun m => ⟨(ha1 m).1, (ha1 m).2.trans (le_max_left _ _)⟩
  have ha2' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ winv := fun m => ⟨(ha2 m).1, (ha2 m).2.trans (le_max_right _ _)⟩
  set G := Desingularization.NonarchimedeanAnalysis.Polydisc.comp winv F
  have hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha2' hρ0 hρ1.le hF
  have hFG : F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w G := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp ha1' ha2' hρ0 hρ1 hF]; simp only [h1]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self F).symm
  have hst : subst Y.T.st G = 0 := by rw [subst_baseSeries, ← comp_coordChange_eq_subst Y hw, ← hFG, h]
  have hG0 : G = 0 := by
    have := Y.T.st_iso G hG
    rw [hst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hG this.symm
  rw [hFG, hG0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

omit hw in
lemma hasBoundedCoeffs_fiberCoeff_taylorCompleted (x' : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj (Y.tayj x') 0) :=
  ⟨‖x'‖, fun J => Y.tayj_le x' _⟩

include Fr in
theorem fiberCoeff_taylorCompleted_eq_comp_taylor (hKj : Y.Kj = Y.T.K')
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    fiberCoeff hj (Y.tayj x') 0 = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have := completeSpace_of_framedSeriesSetting U
  have hxK : (x : P) ∈ Y.T.K' := by rw [← Fr.K']; exact x.2
  have hxKK : (x : P) ∈ Y.T.KK := Y.T.le₂ hxK
  have h1 : Fr.e (U.jA (toAffinoid U x)) = Y.T.taylor ⟨x, hxKK⟩ := Fr.e_A (toAffinoid U x) hxKK
  have h2 : Fr.e (U.jO (U.taylor x)) = subst Y.T.st ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Fr.e_O _
  have hc : U.jA (toAffinoid U x) = U.jO (U.taylor x) := U.compat x
  have h3 : Y.T.taylor ⟨x, hxKK⟩ = subst Y.c (Y.tayj x') := by
    have := Y.taylor_eq_subst_coordSeries_taylorCompleted x' (hx ▸ hxKK)
    rw [← this]; congr 1; exact Subtype.ext hx.symm
  have h4 : Y.tayj x' = baseToAll hj (fiberCoeff hj (Y.tayj x') 0) :=
    (baseToAll_fiberCoeff_zero_of_varsSubset hj (hOnly x' (by rw [hKj, hx]; exact hxK))).symm
  have hb1 := hasBoundedCoeffs_fiberCoeff_taylorCompleted Y x'
  obtain ⟨ρ, hρ0, hρ1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha hρ0 hρ1.le (hasBoundedCoeffs_taylor U x)
  have key : subst Y.c (baseToAll hj (fiberCoeff hj (Y.tayj x') 0 - Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) = 0 := by
    rw [baseToAll_sub, ← coe_substAlgHom (hasSubst_coordSeries Y), map_sub, coe_substAlgHom, ← h4, ← h3, ← h1, hc, h2,
      subst_baseSeries, comp_coordChange_eq_subst Y hw, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_subst_coordSeries_baseToAll_eq_zero Y Fr hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 hb2) key)

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end CoordinateChange

section BoundedSeriesCoordinateChange

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F) (D : DeckGroupAction U)

lemma norm_ofBoundedSeries (g : U.O) : ‖U.jO g‖ = Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h1 := U.orthO 1 (fun _ => 1) (by intro i; simp) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => g)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h1
  exact le_antisymm ((h1 _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun _ => le_rfl) ((h1 _ (norm_nonneg _)).1 le_rfl 0)

lemma eq_of_ofBoundedSeries_eq {f g : U.O} (h : U.jO f = U.jO g) : f = g := by
  have hz : U.jO (f - g) = 0 := by rw [map_sub, h, sub_self]
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm ((f - g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by rw [← norm_ofBoundedSeries, hz, norm_zero]
  exact sub_eq_zero.1 (Subtype.ext (by
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_boundedSeries U (f - g)) h0
    simpa using h2))

variable (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include Fr hKj hw hOnly

lemma coe_mem_completedField (x : U.K') : (x : P) ∈ Y.KKj := Y.Kj_le (by rw [hKj, ← Fr.K']; exact x.2)

theorem comp_coordChange_substSeries_eq_comp {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₁)
    (hcorr : IsTaylorExpansionOfDeck Y U δ δ₁) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w (substSeries (isBoundedMove_displacement D hδ) m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (Y.w m) := by
  have := completeSpace_of_framedSeriesSetting U
  have hu := coe_mem_completedField Y Fr hKj hw hOnly (U.u m)
  have hdu := coe_mem_completedField Y Fr hKj hw hOnly (restrictSubfield (isBoundedMove_displacement D hδ) (U.u m))
  have hc := hcorr (toAffinoid U (U.u m)) ⟨_, hu⟩ ⟨_, hdu⟩ (U.u m).2 rfl rfl
  rw [fiberCoeff_taylorCompleted_eq_comp_taylor Y Fr hw hKj hOnly (U.u m) _ rfl, fiberCoeff_taylorCompleted_eq_comp_taylor Y Fr hw hKj hOnly _ _ rfl] at hc
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ₁
  rw [U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add ha1 h10 h11 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add ha2 h20 h21 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (ha1 m).1.hasBoundedCoeffs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C] at hc
  rw [substSeries, comp_sub_of_hasBoundedCoeffs ha1 h10 h11 (hasBoundedCoeffs_taylor U _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← hc]
  ring

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end BoundedSeriesCoordinateChange

section VanishingConstantCoeffs

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def ConstantCoeffsZero (a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P) : Prop := ∀ m, constantCoeff (a.1 m) = 0

lemma constantCoeff_comp_of_constantCoeffsZero (b : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P) (hb : ConstantCoeffsZero b) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp b.1 f) = constantCoeff f := by
  obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism b.2
  rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.constantCoeff_comp ha h0 h1 hf]
  have e : (fun m => constantCoeff (b.1 m)) = fun _ => (0 : P) := funext hb
  rw [e]
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.evalTsum_zero f

lemma constantCoeffsZero_mul {a b : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P} (ha : ConstantCoeffsZero a) (hb : ConstantCoeffsZero b) : ConstantCoeffsZero (a * b) := fun m => by
  rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.unitPolydiscAut_mul_val, constantCoeff_comp_of_constantCoeffsZero b hb (a.2.1 m).1.hasBoundedCoeffs, ha]

lemma constantCoeffsZero_inv {a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P} (ha : ConstantCoeffsZero a) : ConstantCoeffsZero a⁻¹ := fun m => by
  have h := congrArg (fun b : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P => constantCoeff (b.1 m)) (inv_mul_cancel a)
  simp only [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.unitPolydiscAut_mul_val, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.unitPolydiscAut_one_val, constantCoeff_X] at h
  rwa [constantCoeff_comp_of_constantCoeffsZero a ha ((a⁻¹).2.1 m).1.hasBoundedCoeffs] at h

lemma constantCoeffsZero_mapAutOfIsometry (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P} (ha : ConstantCoeffsZero a) : ConstantCoeffsZero (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg a) :=
  fun m => by
    rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry_val, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_zero]

lemma mapAutOfIsometry_symm_conj_mul_eq (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hg' : ∀ x, ‖g.symm x‖ = ‖x‖)
    (W Sg T D1 : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P) (r2 : T * (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W) = 1) :
    Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (Sg * (W * D1 * W⁻¹) * Sg⁻¹) * W = W * Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (T⁻¹ * D1 * T) := by
  have hx : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W = T⁻¹ := eq_inv_of_mul_eq_one_right r2
  have hT : T = (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W)⁻¹ := by rw [hx, inv_inv]
  rw [hT]
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry_symm_apply]
  group

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end VanishingConstantCoeffs
