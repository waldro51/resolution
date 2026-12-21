module

public import Desingularization.LogResolution.OrthonormalFrames.TaylorPointComposition
public import Desingularization.LogResolution.OrthonormalFrames.SeriesRename
public import Desingularization.LogResolution.OrthonormalFrames.BaseToAllEvaluation

@[expose] public section

section TowerEvaluation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem baseToAll_tower (Y : TaylorData L) (hw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i)) (hYw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i)) (i : Fin j) :
    baseToAll hj (Y.w i) = Y.tayj ⟨L.ξ (baseToAllBounded L (w₀ i) (hw i)), L.O_le _⟩ - C (L.ξ (baseToAllBounded L (w₀ i) (hw i))) := by
  set f := baseToAllBounded L (w₀ i) (hw i)
  set x : L.KKj := ⟨L.ξ f, L.O_le f⟩ with hxdef
  have hu : ((L.u i : L.K') : E.Q) = L.ξ f := L.u_eq i f rfl
  have hx : (x : E.Q) ∈ L.KK := by
    rw [show (x : E.Q) = L.ξ f from rfl, ← hu]
    exact L.le₂ (L.u i).2
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hC : MvPowerSeries.substAlgHom hcs (C (L.ξ f) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) = C (L.ξ f) := by
    have h := AlgHom.commutes (MvPowerSeries.substAlgHom (R := E.Q) hcs) (L.ξ f)
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C] at h
  have h1 : subst Y.c (baseToAll hj (Y.w i)) = subst Y.c (Y.tayj x - C (L.ξ f)) := by
    rw [← Y.w_eq i, Y.st_eq i,
      show (⟨((L.u i : L.K') : E.Q), L.le₂ (L.u i).2⟩ : L.KK) = ⟨x, hx⟩ from Subtype.ext hu,
      Y.taylor_eq_subst_coordChange x hx, ← coe_substAlgHom hcs, map_sub, hC, hu]
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (Y.w i) - (Y.tayj x - C (L.ξ f))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.hasBoundedCoeffs_baseToAll hj (hYw i)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖x‖, Y.tayj_le x⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
  have h2 : subst Y.c (baseToAll hj (Y.w i) - (Y.tayj x - C (L.ξ f))) = 0 := by
    rw [← coe_substAlgHom hcs, map_sub, coe_substAlgHom, h1, sub_self]
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hR.1.1 m).2
  have hsL := Desingularization.LogResolution.DeckTransformations.RenameVariables.hasSubst_X_comp (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  set G := baseToAll hj (Y.w i) - (Y.tayj x - C (L.ξ f)) with hGdef
  have h3 : Desingularization.LogResolution.DeckTransformations.RenameVariables.rename (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' G) = 0 := by
    rw [← h2]
    unfold Desingularization.LogResolution.DeckTransformations.RenameVariables.rename
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1
    funext m
    rw [hc m]
  have h4 : subst c' G = 0 := by
    ext d
    rw [← Desingularization.LogResolution.DeckTransformations.RenameVariables.coeff_rename_mapDomain Sum.inl_injective, h3, map_zero, map_zero]
  have h5 : G = 0 := by
    ext I
    obtain ⟨I', hI'⟩ := hR.1.2 G hGb I
    rw [h4, map_zero, norm_zero] at hI'
    rw [map_zero]
    exact norm_le_zero_iff.1 hI'
  exact sub_eq_zero.1 h5

theorem evalTsum_map_tower (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (hw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w₀ i))
    (hYw : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.w i)) {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Y.taylorPoint E' b (baseToAllBounded L (w₀ i) (hw i)) - E'.i (L.ξ (baseToAllBounded L (w₀ i) (hw i))) := by
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hb' : ∀ m, ‖extendByZero (n := n) b m‖ < 1 := norm_extendByZero_lt_one hb
  have hmb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.w i)) := by
    obtain ⟨C0, hC⟩ := hYw i
    exact ⟨C0, fun I => by rw [coeff_map]; exact (E'.iso _).trans_le (hC I)⟩
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E'.i : E.Q →+* E'.Q) (Y.w i)) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero b) (baseToAll hj (map (E'.i : E.Q →+* E'.Q) (Y.w i))) := by
    rw [Desingularization.LogResolution.DeckTransformations.SeparatingRelations.evalTsum_baseToAll hj hb' hmb]
    congr 1
    funext m
    exact (extendByZero_castLE hj b m).symm
  have hT : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj ⟨L.ξ (baseToAllBounded L (w₀ i) (hw i)), L.O_le _⟩)) :=
    hasBoundedCoeffs_taylorExtension Y E' (baseToAllBounded L (w₀ i) (hw i))
  rw [e1, ← Desingularization.LogResolution.DeckTransformations.SeparatingRelations.map_baseToAll, baseToAll_tower Y hw hYw i, map_sub, map_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' hT (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rfl

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end TowerEvaluation

section DeckTransformation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma comp_tower_of_isDeckTransformation {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {S : TangentModelData p ι t j}
    {hj : j ≤ n} {w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hst : IsQuotientCoordinates S hj .inv w β) (hdeck : DeckTransformProperties S hj)
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨ρ, hρ0, hρ1, hAdm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
  have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := (hst.quot.1 m).1.hasBoundedCoeffs
  have hcb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hwb
  refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hcb hwb) fun b hb => ?_)
  obtain ⟨ρb, hρb0, hρb1, hρb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hcb hwb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hAdm (le_max_left ρ ρb)) (le_max_of_le_left hρ0)
    (max_lt hρ1 hρb1) (fun l => (hρb l).trans (le_max_right _ _)) hwb]
  have hS := hdeck.same δ hδ b hb
  have hw := (hst.sep b _ hb hS.1.2.1).2 hS
  rw [← hw m, sub_self]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma shiftedPoint_injective (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m)) (hδ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m))
    (h : shiftedPoint Y E' a δ hδ = shiftedPoint Y E' a δ' hδ') : δ = δ' := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  funext m
  have e := congrFun h m
  simp only [shiftedPoint, sub_left_inj] at e
  have e2 : Y.taylorPoint E' a (baseToAllBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m))) = 0 := by
    rw [baseToAllBounded_sub _ _ (hδ m) (hδ' m), ← taylorPointHom_apply Y E' a ha, map_sub, taylorPointHom_apply, taylorPointHom_apply, e, sub_self]
  have h1 := norm_taylorPoint_sub_le Y E' hρ0 hρ1 hρ (baseToAllBounded L (δ m - δ' m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)))
  rw [e2, zero_sub, norm_neg, E'.iso, L.ξ_iso, supNorm_baseToAllBounded] at h1
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (δ m - δ' m)
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (δ m - δ' m) = 0 := by nlinarith
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ m) (hδ' m)) h0)

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

end DeckTransformation
