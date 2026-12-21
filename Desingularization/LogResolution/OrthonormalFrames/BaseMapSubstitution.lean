module

public import Desingularization.LogResolution.OrthonormalFrames.RadicialSubstitutionInverse

@[expose] public section

section RadicialSubstitutionSumEmpty

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation Desingularization.LogResolution.DeckTransformations.RenameVariables

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Q : Type u} [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {p n j : ℕ} {t : Fin n → K}

lemma renameSumEmptyEquiv_subst {c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q} (hc0 : ∀ m, constantCoeff (c m) = 0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : renameSumEmptyEquiv Q n (subst c f) = subst (fun m => renameSumEmptyEquiv Q n (c m)) f := by
  have hc : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  show MvPowerSeries.rename (sumEmptyEquiv n) (subst c f) = subst (fun m => MvPowerSeries.rename (sumEmptyEquiv n) (c m)) f
  simp only [rename_eq_subst]
  exact subst_comp_subst_apply hc (HasSubst.X_comp _) f

theorem exists_isRadicialSubst_eq_subst_inl [Fact p.Prime] [CharP Q p] (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration.{u} k p) (hVol : FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p)
    (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hEssFiniteType : HasFinitePBasis K) (ht : IsSeparatingBasis k t) (η : K →ₐ[k] Q) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (hfib : FiberSystems.IsFiberSystem (⊥ : IntermediateField k K) t η Φ)
    (S : TangentModelData p η t j) (y : Fin n → S.M) (hRM : FiberSystems.IsRelativePBasis (⊥ : IntermediateField k S.M) y)
    (hfibM : FiberSystems.IsFiberSystem (⊥ : IntermediateField k S.M) y (η.comp S.M.val) S.Φ)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hΦc : ∀ h : S.M, Φ h = renameSumEmptyEquiv Q n (subst c (S.Φ h))) :
    ∃ c' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, ArtinSchreierFlows.IsRadicialSubst p c' ∧
      ∀ m, c m = subst (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) (c' m) := by
  have hRt : FiberSystems.IsRelativePBasis (⊥ : IntermediateField k K) t := Desingularization.LogResolution.FiberSystems.GenericTaylorMap.isRelativePBasis_bot_of_isSeparatingBasis t ht
  have hRt' : FiberSystems.IsRelativePBasis ((⊥ : IntermediateField k S.M).map S.M.val) t := by
    rw [IntermediateField.map_bot]; exact hRt
  have hpow : ∀ g : K, g ^ p ^ S.a ∈ (S.M.val).fieldRange := fun g => ⟨⟨_, S.pow_mem g⟩, rfl⟩
  obtain ⟨Ψ', c'', hfib', hrad, hcomp, -⟩ :=
    hFiberExtendsInsep S.M K Q S.M.val n S.a ⊥ y t η S.Φ hQ hEssFiniteType hpow hRM hRt' hfibM hsm
  rw [IntermediateField.map_bot] at hfib'
  have hvc' : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Ψ' := (hVol K Q n ⊥ t η Ψ' hQ hRt hfib' hsm).2.2.2 rfl Φ hvc
  have hmapid : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, MvPowerSeries.map ((AlgHom.id k Q : Q →ₐ[k] Q) : Q →+* Q) f = f := by
    intro f; ext; simp
  have hid : (AlgHom.id k Q).comp η = η := AlgHom.id_comp η
  have hctrΦ : FiberSystems.IsContractingPolydisc (⊥ : IntermediateField k K) ((AlgHom.id k Q).comp η) Φ := hid ▸ hfib.ctr
  have hctrΨ : FiberSystems.IsContractingPolydisc (⊥ : IntermediateField k K) ((AlgHom.id k Q).comp η) Ψ' := hid ▸ hfib'.ctr
  obtain ⟨τ, hτ, hΦτ⟩ := hfib'.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n) Φ hctrΦ
  obtain ⟨τ', hτ', hΨτ⟩ := hfib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n) Ψ' hctrΨ
  simp only [hmapid] at hΦτ hΨτ
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero (fun m => (hτ m).2)
  have hτ's : HasSubst τ' := hasSubst_of_constantCoeff_zero (fun m => (hτ' m).2)
  have hX0 : ∀ m, constantCoeff (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) = 0 := fun m => constantCoeff_X m
  have hsubX : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q, subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) f = f := fun f => by
    rw [subst_self]; rfl
  have hinv : ∀ m, subst τ (τ' m) = X m := by
    have := eq_of_subst_eq_of_isVirtualCoordinates (p := p) hvc (a := fun m => subst τ (τ' m)) (b := fun m => X m)
      (fun m => by rw [RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hτ m).2), (hτ' m).2]) hX0
      (fun h => by rw [hsubX, ← subst_comp_subst_apply hτ's hτs, ← hΨτ, ← hΦτ])
    exact fun m => congrFun this m
  have hinv' : ∀ m, subst τ' (τ m) = X m := by
    have := eq_of_subst_eq_of_isVirtualCoordinates (p := p) hvc' (a := fun m => subst τ' (τ m)) (b := fun m => X m)
      (fun m => by rw [RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hτ' m).2), (hτ m).2]) hX0
      (fun h => by rw [hsubX, ← subst_comp_subst_apply hτs hτ's, ← hΦτ, ← hΨτ])
    exact fun m => congrFun this m
  have hc''0 : ∀ m, constantCoeff (c'' m) = 0 := fun m => (hrad.1.1 m).2
  have hc''s : HasSubst c'' := hasSubst_of_constantCoeff_zero hc''0
  have heq : (fun m => renameSumEmptyEquiv Q n (c m)) = fun m => subst τ (c'' m) := by
    apply eq_of_subst_eq_of_isVirtualCoordinates (p := p) S.vc
    · intro m; rw [constantCoeff_renameSumEmptyEquiv, hc0]
    · intro m; rw [RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hτ m).2), hc''0]
    · intro h
      rw [← renameSumEmptyEquiv_subst hc0, ← hΦc, ← subst_comp_subst_apply hc''s hτs, ← hcomp, hΦτ]
      rfl
  refine ⟨fun m => renameSumEmptyEquiv Q n (c m), ?_, fun m => ?_⟩
  · rw [heq]; exact isRadicialSubst_subst_of_subst_inverse hrad hτ hτ' hinv hinv'
  · rw [← renameSumEmptyEquiv_symm_apply]; exact ((renameSumEmptyEquiv Q n).symm_apply_apply _).symm
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end RadicialSubstitutionSumEmpty

section BaseMapSubstitution

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation Desingularization.LogResolution.DeckTransformations.RenameVariables

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P}

lemma seriesMap_base_eq_baseToAll_baseMap (hj : j ≤ n) (S : TangentModelData p ι t j) (m : Fin j) :
    S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ = baseToAll hj (baseMap S hj m) := by
  rw [Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, baseMap, fiberCoeff_zero, rename_killCompl_of_varsSubset hj (S.base ⟨Fin.castLE hj m, m.2⟩)]

theorem exists_hasBoundedCoeffs_baseMap_eq_subst (L : FieldTower S₀ hj w₀ E) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hfac₀ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) ∧ baseMap S₀ hj m = subst w₀ (β m))
    (S : TangentModelData p L.η t j) (hModelEq : S.M = S₀.M)
    (tayj : L.KKj →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q)
    (hSΦ : ∀ (h : S.M) (hh : L.η h ∈ L.KKj), S.Φ h = tayj ⟨L.η h, hh⟩)
    (tay : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q)
    (c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) (hc0 : ∀ m, constantCoeff (c m) = 0)
    (hct : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), tay ⟨x, hx⟩ = subst c (tayj x))
    (tay' : L.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q) (ht'le : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖)
    (ht'eq : ∀ x : L.K', tay ⟨x, L.le₂ x.2⟩ =
        subst (fun i => tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q)) (tay' x))
    (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q)
    (hweq : ∀ i, tay ⟨L.u i, L.le₂ (L.u i).2⟩ - C ((L.u i : L.K') : E.Q) = subst c (baseToAll hj (w i)))
    (hw0 : ∀ i, constantCoeff (w i) = 0) (hwint : ∀ i, CoeffNormLeOne (w i))
    (c' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (hrad : ArtinSchreierFlows.IsRadicialSubst p c')
    (hcc' : ∀ m, c m = subst (fun a => (X (Sum.inl a) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (c' m)) :
    ∃ β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ baseMap S hj m = subst w (β' m) := by
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc'0 : ∀ m, constantCoeff (c' m) = 0 := fun m => (hrad.1.1 m).2
  have hc's : HasSubst c' := hasSubst_of_constantCoeff_zero hc'0
  have hws : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hinj : ∀ f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → subst c f = subst c g → f = g := by
    intro f g hf hg hfg
    have e1 : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q, subst c f = (renameSumEmptyEquiv E.Q n).symm (subst c' f) := by
      intro f
      rw [renameSumEmptyEquiv_symm_apply]
      show subst c f = subst ((X : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E.Q) ∘ Sum.inl)
        (subst c' f)
      rw [subst_comp_subst_apply hc's (HasSubst.X_comp _)]
      congr 1
      funext m
      rw [hcc' m]
      rfl
    rw [e1, e1] at hfg
    have h2 : subst c' (f - g) = 0 := by
      rw [subst_sub hc's, (renameSumEmptyEquiv E.Q n).symm.injective hfg, sub_self]
    rw [← sub_eq_zero]
    ext I
    obtain ⟨I', hI'⟩ := hrad.1.2 (f - g) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) I
    rw [h2, map_zero, norm_zero] at hI'
    rw [map_zero]
    exact norm_le_zero_iff.1 hI'
  have hmemK' : ∀ m : Fin j, L.η (t (Fin.castLE hj m)) ∈ L.K' := by
    intro m
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S₀.Φ ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) :=
      ⟨_, S₀.vc.contr _⟩
    have := L.K'_O ⟨_, (L.O_eq _).2 hb⟩ (β m) (hfac₀ m).1
      (by show S₀.Φ _ = _; rw [seriesMap_base_eq_baseToAll_baseMap hj S₀ m, (hfac₀ m).2])
    rwa [L.ξ_L _ _ rfl] at this
  refine ⟨fun m => tay' ⟨_, hmemK' m⟩, fun m => ⟨⟨_, ht'le _⟩, ?_⟩⟩
  set b := tay' ⟨_, hmemK' m⟩ with hb
  have hbB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b := ⟨_, ht'le _⟩
  have hS : t (Fin.castLE hj m) ∈ S.M := S.base_mem ⟨Fin.castLE hj m, m.2⟩
  have hKKj : L.η (t (Fin.castLE hj m)) ∈ L.KKj :=
    pointEmbedding_mem_completedFirstVarsField L ⟨_, S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hupw : HasSubst (fun i => baseToAll hj (w i)) := hasSubst_of_constantCoeff_zero (fun i => by
    rw [Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, constantCoeff_rename, hw0])
  have key : S.Φ ⟨_, hS⟩ = baseToAll hj (subst w b) := by
    apply hinj
    · exact ⟨_, S.vc.contr _⟩
    · exact hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_subst_and_supNorm_le hwint hw0 hbB).1
    · rw [hSΦ ⟨_, hS⟩ hKKj, ← hct _ (completedFirstVarsField_le_completeField L hKKj)]
      have e2 := ht'eq ⟨_, hmemK' m⟩
      rw [show (⟨L.η (t (Fin.castLE hj m)), completedFirstVarsField_le_completeField L hKKj⟩ : L.KK) =
        ⟨((⟨_, hmemK' m⟩ : L.K') : E.Q), L.le₂ (hmemK' m)⟩ from rfl, e2]
      have hXc : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q)) :=
        hasSubst_of_constantCoeff_zero (fun m => constantCoeff_X _)
      rw [show baseToAll hj (subst w b) = subst (fun i => baseToAll hj (w i)) b from
        subst_comp_subst_apply hws hXc b, subst_comp_subst_apply hupw hcs]
      congr 1
      funext i
      rw [hweq i]
  show fiberCoeff hj (S.Φ ⟨_, hS⟩) 0 = subst w b
  rw [key, fiberCoeff_zero, Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, killCompl_rename_app]
end

end Desingularization.LogResolution.DeckTransformations.TaylorCoordinates

end BaseMapSubstitution
