module

public import Desingularization.LogResolution.ContractionFlows.IsometricRingEquivMap
public import Desingularization.LogResolution.ContractionFlows.FlatQuotientConditions
public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower

@[expose] public section

section FlatBaseChangeConjugatePair

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {Q : Type u} [NormedField Q] {j : ℕ}

lemma map_symm_map (g : Q ≃+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    map (g.symm : Q →+* Q) (map (g : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma map_map_symm (g : Q ≃+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    map (g : Q →+* Q) (map (g.symm : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma constantCoeff_subst_of_constantCoeff_eq_zero [IsUltrametricDist Q] {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hw : ∀ m, constantCoeff (w m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    constantCoeff (subst w f) = constantCoeff f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw, constantCoeff_comp]
  simp only [hw]
  exact evalTsum_zero f

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem exists_isConjugatePair_baseChange_flat (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k) (hCF : DescendsOfConstantOnFibers k p)
    (hPts : QuotientSurjectiveFiniteFibers k p) (hQBC : QuotientStableUnderBaseChange k p) (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y))
    (hF : IsFiberSystem (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ)
    (hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj))) {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hSt : DeckTransformations.IsQuotientCoordinates S hj .flat w β') (hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) (E : DeckTransformations.BigIsometricExtension k P)
    (S' : AlgClosedValuedFields.TangentModelData p (E.i.comp η) t j) (hS' : DeckTransformations.IsBaseChange S E S') (a' : Fin j → E.Q)
    (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    ∃ (g : E.Q ≃+* E.Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), (∀ m, constantCoeff (τ m) = a' m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map (E.i : P →+* E.Q) (β' m)) (fun m => map (E.i : P →+* E.Q) (β' m))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (E.i : P →+* E.Q) (δ m)) ''
          (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (E.i : P →+* E.Q) (δ m)) ''
          (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  let ι : P →+* E.Q := E.i
  let wt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map ι (w m)
  let bt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map ι (β' m)
  let Bt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map ι (DeckTransformations.baseMap S hj m)
  have hQw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p wt := hQBC j P w E hP hSt.quot
  have hwt0 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (wt m) ∧ constantCoeff (wt m) = 0 := hQw.1
  have hwc : ∀ m, constantCoeff (wt m) = 0 := fun m => (hwt0 m).2
  obtain ⟨hiso, hpts⟩ := hPts j E.Q wt E.big hQw
  obtain ⟨b, hb, hbw⟩ := (hpts a' ha').1
  obtain ⟨g, τ, hτc, hgiso, hτA, hτβ, -, -⟩ :=
    exists_isConjugatePair_baseMap hVol hFH S hj hP hSm y hR hF hCN E.i E.iso E.big b hb
  have hgiso' : ∀ x, ‖(g : E.Q →+* E.Q) x‖ = ‖x‖ := hgiso
  have hgs : ∀ x, ‖(g.symm : E.Q →+* E.Q) x‖ = ‖x‖ := norm_symm_apply g hgiso
  have hbt : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bt m) := fun m => hasBoundedCoeffs_map _ E.iso (hSt.fac m).1
  have hBtb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Bt m) := fun m => hasBoundedCoeffs_map _ E.iso (hasBoundedCoeffs_baseMap S hj m)
  have hwtb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (wt m) := fun m => ⟨1, (hwt0 m).1⟩
  have hS0 : HasSubst wt := hasSubst_of_constantCoeff_zero hwc
  have hBt : ∀ m, Bt m = subst wt (bt m) := fun m => by
    show map ι (DeckTransformations.baseMap S hj m) = subst wt (map ι (β' m))
    rw [(hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero fun l => (hSt.quot.1 l).2)]
  have hsep : ∀ c c' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' →
      ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (wt m) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (wt m)) ↔ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (Bt m) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (Bt m)) := by
    intro c c' hc hc'
    refine (hSt.sepE E S' hS' c c' hc hc').trans ?_
    show DeckTransformations.SameBetaValues S' hj c c' ↔ _
    unfold DeckTransformations.SameBetaValues
    simp only [baseMap_of_isBaseChange S hj E S' hS']
    exact ⟨fun h => h.2.2, fun h => ⟨hc, hc', h⟩⟩
  have hτpt : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum c (τ m)) ∧
      ∀ F, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.evalTsum c (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum c (τ m)) F := by
    intro c hc
    obtain ⟨ρ', h0, h1, hb', hc'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc hb hc
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ' τ := fun m => ⟨(hτA.1 m).1, by rw [hτc]; exact hb' m⟩
    exact ⟨fun m => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA h0 h1.le hc' m) h1,
      fun F hF => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hc' hF⟩
  obtain ⟨ρ, hρ0, hρ1, hρb, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc hb ha'
  have hadmτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτA.1 m).1, by rw [hτc]; exact hρb m⟩
  have hadmw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ wt := fun m => ⟨(hwt0 m).1, by rw [hwc, norm_zero]; exact hρ0⟩
  let Fm : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m))
  have hFb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Fm m) := fun m =>
    hasBoundedCoeffs_map _ hgs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadmτ hρ0 hρ1.le (hwtb m))
  have hgpt : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => g (c m)) :=
    fun c hc m => by rw [hgiso]; exact hc m
  have hconst : ∀ m, ∀ c c' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' →
      (∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum c (wt l) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (wt l)) → Desingularization.NonarchimedeanAnalysis.evalTsum c (Fm m) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (Fm m) := by
    intro m c c' hc hc' hcc
    have hX := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadmτ hρ0 hρ1.le (hwtb m)
    simp only [Fm]
    rw [evalTsum_map_ringEquiv g.symm (norm_symm_apply g hgiso) hc hX,
      evalTsum_map_ringEquiv g.symm (norm_symm_apply g hgiso) hc' hX]
    congr 1
    simp only [RingEquiv.symm_symm]
    have hgc := hgpt c hc
    have hgc' := hgpt c' hc'
    rw [(hτpt _ hgc).2 _ (hwtb m), (hτpt _ hgc').2 _ (hwtb m)]
    have hB : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum c (Bt l) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (Bt l) := (hsep c c' hc hc').1 hcc
    have key : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (c m)) (τ m)) (Bt l) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (c' m)) (τ m)) (Bt l) := by
      intro l
      rw [← (hτpt _ hgc).2 _ (hBtb l), ← (hτpt _ hgc').2 _ (hBtb l), hτβ l,
        evalTsum_map_ringEquiv g hgiso hgc (hBtb l), evalTsum_map_ringEquiv g hgiso hgc' (hBtb l)]
      simp only [RingEquiv.symm_apply_apply]
      rw [hB l]
    exact (hsep _ _ (hτpt _ hgc).1 (hτpt _ hgc').1).2 key m
  choose hh hhb hhs hhe using fun m => hCF j E.Q wt (Fm m) E.big hQw (hFb m) (hconst m)
  let τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map (g : E.Q →+* E.Q) (hh m)
  let Wg : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l => map (g : E.Q →+* E.Q) (wt l)
  have hWc : ∀ l, constantCoeff (Wg l) = 0 := fun l => by
    simp only [Wg]; rw [constantCoeff_map, hwc, map_zero]
  have hSW : HasSubst Wg := hasSubst_of_constantCoeff_zero hWc
  have hadmW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Wg := fun l => ⟨fun I => by
    simp only [Wg]; rw [coeff_map, hgiso']; exact (hwt0 l).1 I, by rw [hWc, norm_zero]; exact hρ0⟩
  have hτw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m) = subst Wg (τ' m) := fun m => by
    have : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m) = map (g : E.Q →+* E.Q) (Fm m) := (map_map_symm g _).symm
    rw [this, hhe m, map_subst hS0]
  have hτ'c : ∀ m, constantCoeff (τ' m) = a' m := fun m => by
    have h1 : constantCoeff (hh m) = constantCoeff (Fm m) := by
      rw [hhe m, constantCoeff_subst_of_constantCoeff_eq_zero hwc]
    have h2 : constantCoeff (Fm m) = (g.symm : E.Q →+* E.Q) (a' m) := by
      simp only [Fm]
      rw [constantCoeff_map, constantCoeff_comp]
      simp only [hτc]
      rw [hbw m]
    simp only [τ']
    rw [constantCoeff_map, h1, h2]
    simp
  have hτ'i : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' m) := fun m I => by
    simp only [τ']
    rw [coeff_map, hgiso']
    calc ‖coeff I (hh m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (hh m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hhb m) I
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (Fm m) := hhs m
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m)) := supNorm_map_of_isometry _ hgs _
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (wt m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadmτ hρ0 hρ1.le (hwtb m)
      _ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hwt0 m).1
  have hadmτ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ' := fun m => ⟨hτ'i m, by rw [hτ'c]; exact hρa m⟩
  have hmsub : ∀ X, map (g.symm : E.Q →+* E.Q) (subst Wg X) =
      subst wt (map (g.symm : E.Q →+* E.Q) X) := by
    intro X
    rw [map_subst hSW]
    congr 1
    funext i
    exact map_symm_map g (wt i)
  have hconj : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l) = map (g : E.Q →+* E.Q) (bt l) := by
    intro l
    have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Bt l) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Wg (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l)) := by
      rw [hBt l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hwc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hadmτ hadmw hρ0 hρ1 (hbt l)]
      rw [show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp Wg (τ' m) from
        funext fun m => by rw [hτw m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hWc]]
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hadmW hadmτ' hρ0 hρ1 (hbt l)]
    have h2 : map (g : E.Q →+* E.Q) (Bt l) = subst Wg (map (g : E.Q →+* E.Q) (bt l)) := by
      rw [hBt l, map_subst hS0]
    rw [hτβ l, h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hWc] at h1
    have h3 := congrArg (map (g.symm : E.Q →+* E.Q)) h1
    rw [hmsub, hmsub, map_symm_map] at h3
    have hX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l))) :=
      hasBoundedCoeffs_map _ hgs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadmτ' hρ0 hρ1.le (hbt l))
    have h4 : bt l = map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l)) := by
      have hd : subst wt (bt l - map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l))) = 0 := by
        rw [subst_sub hS0, h3, sub_self]
      have hs := hiso _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hbt l) hX)
      rw [hd, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hs
      exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hbt l) hX) hs.symm)
    calc Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l) = map (g : E.Q →+* E.Q) (map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l))) :=
          (map_map_symm g _).symm
      _ = map (g : E.Q →+* E.Q) (bt l) := by rw [← h4]
  have hJt : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian bt) := by
    have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian bt = map ι (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := jacobian_map ι β'
    rw [this]; exact hasConstantNorm_map ι E.iso hJ'
  have hjac := norm_constantCoeff_jacobian_eq_one hadmτ' hρ0 hρ1 hbt hJt (g : E.Q →+* E.Q) hgiso' hconj
    (fun m => by rw [hτ'c]; exact ha' m)
  exact ⟨g, τ', hτ'c, hgiso, ⟨fun m => ⟨hτ'i m, by rw [hτ'c]; exact ha' m⟩, hjac⟩, hconj,
    by simp, by simp⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

end FlatBaseChangeConjugatePair

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem baseMapHomogeneous_of_fiberSystemHomogeneous {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k) : BaseMapHomogeneous k p := by
  intro K P _ _ _ _ _ v G η hV hT hη hSm n t j hj S hP ht
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht S.pow_mem
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]
    exact isRelativePBasis_comp_equiv hy _
  have hF := (hVC S.M P n _ S.Φ S.vc (Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm)).1 _
    (isSeparatingBasis_of_isRelativePBasis_bot hR)
  have hCN := hasConstantNorm_jacobian_baseMap hVC hFH S hj hP hSm y hy
  refine ⟨hasBoundedCoeffs_baseMap S hj, hCN, ?_⟩
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := isLargeValuedField_of_isometry hP i' hi hac hsph hon
  obtain ⟨g, τ, hc, hconj⟩ := exists_isConjugatePair_baseMap hVol hFH S hj hP hSm y hR hF hCN i' hi hQ' a ha
  exact ⟨g, τ, hc, hconj⟩

theorem flatLevelEtaleInjective_of_quotientStableUnderBaseChange {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPts : QuotientSurjectiveFiniteFibers k p) (hQBC : QuotientStableUnderBaseChange k p) (hBC : DeckTransformations.StateBaseChangeExists k p) : FlatLevelEtaleInjective k p := by
  intro K P _ _ _ _ _ v G η hV hT hη hSm n t j hj S w β' hP hJ hSt
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = DeckTransformations.baseMap S hj := funext fun m => ((hSt.fac m).2).symm
  refine ⟨hasConstantNorm_jacobian_of_jacobian_subst hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hJ), ?_⟩
  intro E a a' ha ha' heq
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have hQ := hQBC j P w E hP hSt.quot
  obtain ⟨⟨b, hb, hbw⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a ha
  obtain ⟨⟨b', hb', hbw'⟩, -⟩ := (hPts j E.Q _ E.big hQ).2 a' ha'
  obtain ⟨S', hS', -⟩ := hBC K P v G η hV hT hη hSm n t j S E hP
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hSt.quot.1 m).2
  have hval : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (DeckTransformations.baseMap S' hj m) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum c (map (E.i : P →+* E.Q) (w l))) (map (E.i : P →+* E.Q) (β' m)) := by
    intro c hc m
    rw [baseMap_of_isBaseChange S hj E S' hS', (hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero hw0)]
    exact evalTsum_subst hQ.1 hc (hasBoundedCoeffs_map _ E.iso (hSt.fac m).1)
  have hpair : DeckTransformations.QuotientRel S' hj .flat b b' := by
    show DeckTransformations.SameBetaValues S' hj b b'
    refine ⟨hb, hb', fun m => ?_⟩
    rw [hval b hb, hval b' hb', show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (w l))) = a from
      funext hbw, show (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b' (map (E.i : P →+* E.Q) (w l))) = a' from funext hbw']
    exact heq m
  have hww := (hSt.sepE E S' hS' b b' hb hb').2 hpair
  funext m
  rw [← hbw m, ← hbw' m]
  exact hww m

theorem homogeneousOfFlatQuotientCoordinates_of_constantOnFibers {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k)
    (hCF : DescendsOfConstantOnFibers k p) (hPts : QuotientSurjectiveFiniteFibers k p) (hQBC : QuotientStableUnderBaseChange k p) (hBC : DeckTransformations.StateBaseChangeExists k p) :
    HomogeneousOfFlatQuotientCoordinates k p := by
  intro K P _ _ _ _ _ v G η hV hT hη hSm n t j hj S hP ht w β' hSt
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M S.base_mem ht S.pow_mem
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]
    exact isRelativePBasis_comp_equiv hy _
  have hF := (hVC S.M P n _ S.Φ S.vc (Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm)).1 _
    (isSeparatingBasis_of_isRelativePBasis_bot hR)
  have hCN := hasConstantNorm_jacobian_baseMap hVC hFH S hj hP hSm y hy
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hP.sph
  have hfac : (fun m => subst w (β' m)) = DeckTransformations.baseMap S hj := funext fun m => ((hSt.fac m).2).symm
  have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') :=
    hasConstantNorm_jacobian_of_jacobian_subst hSt.quot (fun m => (hSt.fac m).1) (by rw [hfac]; exact hCN)
  intro Q _ _ instQ i hQ hi a ha
  obtain ⟨hac, hsph, hon, -, -⟩ := hQ
  clear instQ
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  let i' : P →ₐ[k] Q := { i with commutes' := fun _ => rfl }
  have hQ' : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q := isLargeValuedField_of_isometry hP i' hi hac hsph hon
  let E : DeckTransformations.BigIsometricExtension k P := ⟨Q, hQ', i', hi⟩
  obtain ⟨S', hS', -⟩ := hBC K P v G η hV hT hη hSm n t j S E hP
  obtain ⟨g, τ, hc, hconj⟩ :=
    exists_isConjugatePair_baseChange_flat hVol hFH hCF hPts hQBC S hj hP hSm y hR hF hCN hSt hJ' E S' hS' a ha
  exact ⟨g, τ, hc, hconj⟩

end Desingularization.LogResolution.ArtinSchreierFlows
