module

public import Desingularization.LogResolution.IsometricExtensions.SeriesComposition
public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
public import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs

@[expose] public section

section IdentitySubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isPolydiscAutomorphism_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩

lemma isAutFixingOrigin_X : IsAutFixingOrigin (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := ⟨isPolydiscAutomorphism_X, fun m => by simp⟩

lemma isArtinSchreierTower_zero_X (p : ℕ) : IsArtinSchreierTower p 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := IsArtinSchreierTower.base _ isAutFixingOrigin_X

lemma mapPoint_X [CompleteSpace P] (a : Fin j → P) : mapPoint (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a = a := by
  funext m
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X a m

lemma zero_mem_fiberThroughOrigin [CompleteSpace P] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (0 : Fin j → P) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin β :=
  ⟨fun m => by simp, fun m => Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero _⟩

lemma norm_lt_one_of_inOpenUnitPolydisc {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : ‖a‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 ha

end

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma eq_of_evalTsum_map_eq_of_isLargeValuedField (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hFE : FibersUnderBaseChange k p)
    (hfib : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ {0})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) : a = a' := by
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hH.big.sph
  obtain ⟨g, τ, hτ0, hg, hτ, hτβ, -, -⟩ := hH.all Q i hQ hi a ha
  obtain ⟨σ', hσ', -, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
    DeckSetTranslation.hasBoundedCoeffs_map i hi ((G.O_eq _).1 (β m).2)
  set a'' := mapPoint σ' a' with ha''
  have hA'' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a'' := inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ') ha'
  have hτa'' : mapPoint τ a'' = a' := by
    rw [ha'', ← mapPoint_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ') (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) ha']
    have : Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp σ' τ = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := funext hστ
    rw [this, mapPoint_X]
  have hτ0' : mapPoint τ 0 = a := by
    rw [mapPoint_zero]
    funext m
    exact hτ0 m
  have key : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a'' (map (g : Q →+* Q) (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
      g (constantCoeff (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
    intro m
    rw [← hτβ m, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hA'' (hβb m), hτa'', ← h m, ← hτ0',
      ← Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) inOpenUnitPolydisc_zero (hβb m), hτβ m, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]
    rfl
  set b : Fin j → Q := fun m => g.symm (a'' m) with hb
  have hab : a'' = fun m => g (b m) := by
    funext m
    simp [hb]
  have hbF : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    refine ⟨inOpenUnitPolydisc_map g.symm (norm_symm_apply g hg) hA'', fun m => ?_⟩
    have := key m
    rw [hab, evalTsum_map g hg] at this
    exact g.injective this
  rw [((hFE j P G β hH).1 Q i hi)] at hbF
  obtain ⟨c, hc, hcb⟩ := hbF
  have hc0 : c = 0 := hfib hc
  have hb0 : b = 0 := by
    rw [← hcb, hc0]
    funext m
    simp
  have ha0 : a'' = 0 := by
    rw [hab, hb0]
    funext m
    simp
  rw [← hτa'', ha0, hτ0']

lemma eq_of_evalTsum_map_eq_of_isIsometric (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hFE : FibersUnderBaseChange k p)
    (hBE : ExistsBigIsometricExtension k) (hfib : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ {0})
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (i : P →+* Q) (hi : IsIsometric i) (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a')
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) : a = a' := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hH.big.sph
  letI : Algebra k Q := (i.comp (algebraMap k P)).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k Q c‖ = 1 := fun c hc => by
    change ‖i (algebraMap k P c)‖ = 1
    rw [hi]
    exact hH.big.triv c hc
  obtain ⟨Q', _, _, _, ι, hQ', hι, -⟩ := hBE Q htriv 0
  set ιr : Q →+* Q' := (ι : Q →+* Q') with hιr
  have hι' : ∀ x, ‖ιr x‖ = ‖x‖ := hι
  have hbi : ∀ x, ‖(ιr.comp i) x‖ = ‖x‖ := fun x => by
    rw [RingHom.comp_apply, hι', hi x]
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
    DeckSetTranslation.hasBoundedCoeffs_map i hi ((G.O_eq _).1 (β m).2)
  have hmm : ∀ m, map (ιr.comp i) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = map ιr (map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
    fun m => by
      ext I
      simp [MvPowerSeries.coeff_map]
  have key := eq_of_evalTsum_map_eq_of_isLargeValuedField G β hH hFE hfib Q' hQ' (ιr.comp i) hbi
    (fun m => ιr (a m)) (fun m => ιr (a' m)) (fun m => by rw [hι']; exact ha m)
    (fun m => by rw [hι']; exact ha' m) (fun m => by
      rw [hmm, DeckSetTranslation.evalTsum_map ιr hι' ha (hβb m),
        DeckSetTranslation.evalTsum_map ιr hι' ha' (hβb m), h m])
  funext m
  exact ιr.injective (congrFun key m)

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

end IdentitySubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isPolydiscAutomorphism_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ') := by
  refine ⟨isIntegralConstantCoeffLtOne_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ') (inOpenUnitPolydisc_zero (P := P))
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ') = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, constantCoeff_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ)
    (ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ')),
    GenericTaylorFiberSystem.norm_evalTsum_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

lemma supNorm_comp_sub_X_le {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') {ρ : ℝ}
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) (h' : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ' m - X m) ≤ ρ := by
  obtain ⟨ρ', h0, h1, hA, -, -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ') (inOpenUnitPolydisc_zero (P := P))
  have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ' m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ'.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have he : Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ' m - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m - X m) + (δ m - X m) := by
    have : Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ' m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ ((δ' m - X m) + X m) := by simp [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA h0 h1 hb' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; ring
  rw [he]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.hasBoundedCoeffs_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) hb') (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m))).trans
    (max_le ((Desingularization.LogResolution.FiberSystems.ConstantDisplacement.supNorm_comp_le (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hδ) hb').trans (h' m)) (h m))

lemma isFreeAutGroup_of_finite {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hfin : Δ.Finite) (hone : (fun m => X m) ∈ Δ)
    (hiff : ∀ δ, δ ∈ Δ ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m)
    (hfree : ∀ δ ∈ Δ, (∀ m, constantCoeff (δ m) = 0) → δ = fun m => X m) : IsFreeAutGroup Δ ρ where
  fin := hfin
  one := hone
  aut := fun δ hδ => ⟨((hiff δ).1 hδ).1, ((hiff δ).1 hδ).2.1⟩
  mul := fun δ hδ δ' hδ' => by
    obtain ⟨a, d, b⟩ := (hiff δ).1 hδ
    obtain ⟨a', d', b'⟩ := (hiff δ').1 hδ'
    refine (hiff _).2 ⟨isPolydiscAutomorphism_comp a a', supNorm_comp_sub_X_le a a' d d', fun m => ?_⟩
    change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.ConstantDisplacement.comp δ δ') (β m) = β m
    rw [← comp_comp_of_hasBoundedCoeffs (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism a) (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism a') (hβ m), b' m, b m]
  free := hfree

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) : IsIntegralConstantCoeffLtOne w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2)]
  exact Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_hasIntegralCoeffs hw) ha hf

lemma constantCoeff_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (subst w f) = constantCoeff f := by
  rw [← Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, evalTsum_subst hw (inOpenUnitPolydisc_zero (P := P)) hf, mapPoint_zero]
  have : (fun m => constantCoeff (w m)) = 0 := funext fun m => (hw m).2
  rw [this, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]

lemma mapPoint_zero {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) :
    mapPoint w 0 = 0 := by
  rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.mapPoint_zero]
  funext m
  exact (hw m).2

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTowerFiber
