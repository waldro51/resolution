module

public import Desingularization.LogResolution.IsometricExtensions.HomogeneousPolydiscTangent
public import Desingularization.LogResolution.IsometricExtensions.SeriesComposition
public import Desingularization.LogResolution.UniformizationStates.PolynomialActions
public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick

@[expose] public section

section BaseChangeBaseMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

universe u
namespace Desingularization.LogResolution.FiberSystems.BaseChangeMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma hasBoundedCoeffs_baseMap (S : TangentModelData p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (fun _ => S.vc.contr _ _)

lemma baseMap_eq_map_of_isBaseChange (S : TangentModelData p ι t j) (hj : j ≤ n) (E : DeckTransformations.BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp ι) t j)
    (h : DeckTransformations.IsBaseChange S E S') (m : Fin j) :
    DeckTransformations.baseMap S' hj m = map (E.i : P →+* E.Q) (DeckTransformations.baseMap S hj m) := by
  unfold DeckTransformations.baseMap
  rw [h.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    ⟨t (Fin.castLE hj m), S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]
  ext J
  rw [MvPowerSeries.coeff_map]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isPolydiscAutomorphism_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩

variable [CompleteSpace P]

lemma isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) : IsIntegralConstantCoeffLtOne w :=
  fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact one_pos⟩

lemma evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w f) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2)]
  exact Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_comp (isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero hw) ha hf

end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma forall_evalTsum_eq_iff_forall_evalTsum_subst_eq (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hinj : ∀ a a' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a')
    {a a' : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w (β m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (subst w (β m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := by
  simp only [evalTsum_subst hw ha (hb _), evalTsum_subst hw ha' (hb _)]
  constructor
  · intro h m
    have hpt : mapPoint w a = mapPoint w a' := funext h
    rw [hpt]
  · intro h m
    exact congrFun (hinj _ _ (inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero hw) ha) (inOpenUnitPolydisc_mapPoint (isIntegralConstantCoeffLtOne_of_constantCoeff_eq_zero hw) ha') h) m

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isDeckTransformation_X (S : TangentModelData p ι t j) (hj : j ≤ n) : DeckTransformations.IsDeckTransformation S hj (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
  ⟨isPolydiscAutomorphism_X, fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _, fun r c h _ => by simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]⟩

end

end Desingularization.LogResolution.FiberSystems.BaseChangeMap

end BaseChangeBaseMap

section SeparatingBasis

universe u
namespace Desingularization.LogResolution.FiberSystems.SeparatingBasis
open Desingularization.LogResolution.AlgClosedValuedFields

theorem isSeparatingBasis_of_isPBasis {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [CharP k p] {n : ℕ}
    {t : Fin n → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : IsSeparatingBasis k t := by
  have hK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have : ExpChar K p := ExpChar.prime hp
    unfold IsSeparatingBasis IsPBasis
    rw [ringExpChar.eq K p]
    exact ht
  · exfalso
    obtain ⟨a, ha, -⟩ := ht 0
    obtain ⟨b, hb, -⟩ := ht 1
    simp only [pow_zero, mul_one] at ha hb
    exact zero_ne_one (ha.trans hb.symm)

end Desingularization.LogResolution.FiberSystems.SeparatingBasis

end SeparatingBasis

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement Desingularization.LogResolution.FiberSystems.BaseChangeMap

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsFlatDescentLevel {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hFT : FlatteningTower k p) (hTangentIsHomogeneousPolydisc : TangentIsHomogeneousPolydisc k p) (hGaussField : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hTL : TowerProperties.{u} p) :
    DeckTransformations.ExistsFlatDescentLevel k p := by
  intro K P _ _ _ _ _ v Gd η hv hth hη hSm n t j hj S hP ht hfin
  obtain ⟨G⟩ := hGaussField j P hP
  obtain ⟨β, hβ, hH⟩ := hTangentIsHomogeneousPolydisc K P v Gd η hv hth hη hSm n t j hj S G hP (SeparatingBasis.isSeparatingBasis_of_isPBasis ht)
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hFib : (Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).Finite := hfin.subset fun a ha =>
    ⟨inOpenUnitPolydisc_zero, ha.1, fun m => by rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, ← hβ m]; exact (ha.2 m).symm⟩
  obtain ⟨r, w, β', hT, hfac, -, hinj⟩ := hFT j P G β hH hFib
  have hTL' := hTL j P hMx r w hT
  have hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0 := hTL'.1.1
  have hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β' m).2
  have hfac' : ∀ m, DeckTransformations.baseMap S hj m = subst w (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => by
    rw [← hβ m]; exact hfac m
  refine ⟨w, fun m => (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), hTL'.1, ⟨r, hT⟩, fun m => ⟨hb m, hfac' m⟩, ?_, ?_⟩
  · intro a a' ha ha'
    show _ ↔ DeckTransformations.SameBetaValues S hj a a'
    have hinjP : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) → a = a' :=
      fun a a' ha ha' h => hinj P (RingHom.id P) (fun _ => rfl) a a' ha ha' (by simpa using h)
    rw [forall_evalTsum_eq_iff_forall_evalTsum_subst_eq w _ hw hb hinjP ha ha']
    constructor
    · intro h
      exact ⟨ha, ha', fun m => by rw [hfac' m]; exact h m⟩
    · rintro ⟨-, -, h⟩ m
      rw [← hfac' m]
      exact h m
  · intro E S' hBC a a' ha ha'
    show _ ↔ DeckTransformations.SameBetaValues S' hj a a'
    have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    have hw' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (E.i : P →+* E.Q) (w m)) ∧
        constantCoeff (map (E.i : P →+* E.Q) (w m)) = 0 := fun m =>
      ⟨fun I => by rw [MvPowerSeries.coeff_map, hi]; exact (hw m).1 I, by
        rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,
          (hw m).2, map_zero]⟩
    have hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => by
      obtain ⟨B, hB⟩ := hb m
      exact ⟨B, fun I => by rw [MvPowerSeries.coeff_map, hi]; exact hB I⟩
    have hbeta : ∀ m, DeckTransformations.baseMap S' hj m = subst (fun l => map (E.i : P →+* E.Q) (w l))
        (map (E.i : P →+* E.Q) (β' m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => by
      rw [baseMap_eq_map_of_isBaseChange S hj E S' hBC m, hfac' m,
        map_subst (hasSubst_of_constantCoeff_zero fun l => (hw l).2)]
    rw [forall_evalTsum_eq_iff_forall_evalTsum_subst_eq _ _ hw' hb' (hinj E.Q (E.i : P →+* E.Q) hi) ha ha']
    constructor
    · intro h
      exact ⟨ha, ha', fun m => by rw [hbeta m]; exact h m⟩
    · rintro ⟨-, -, h⟩ m
      rw [← hbeta m]
      exact h m

theorem existsInvariantDescentLevel {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hQuotientIsTower : QuotientIsTower k p) (hIB : InvariantsBaseChange.{u} p) (hTL : TowerProperties.{u} p) : DeckTransformations.ExistsInvariantDescentLevel k p := by
  intro K P _ _ _ _ _ v Gd η hv hth hη hSm n t j hj S hP ht hDF hfin
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hMx : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  set Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {δ | DeckTransformations.IsDeckTransformation S hj δ} with hΔ
  have hid : (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ := isDeckTransformation_X S hj
  obtain ⟨δ₀, hδ₀, hmax⟩ := Set.exists_max_image Δ DeckTransformations.displacement hfin ⟨_, hid⟩
  have hρ : DeckTransformations.displacement δ₀ < 1 := hDF.disp δ₀ hδ₀
  have hle : ∀ δ ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ DeckTransformations.displacement δ₀ := fun δ hδ m =>
    (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m).trans (hmax δ hδ)
  have hfree : IsFreeAutGroup Δ (DeckTransformations.displacement δ₀) :=
    { fin := hfin
      one := hid
      aut := fun δ hδ => ⟨hδ.1, hle δ hδ⟩
      mul := fun δ hδ δ' hδ' => hDF.mul δ δ' hδ hδ'
      free := fun δ hδ h0 => by
        have e : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ m)) = 0 :=
          funext fun m => by rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, h0 m]; rfl
        have hs := hDF.same δ hδ 0 inOpenUnitPolydisc_zero
        rw [e] at hs
        obtain ⟨δ₁, -, hu⟩ := hDF.ex 0 0 hs
        have e1 : (0 : Fin j → P) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
          funext fun m => by rw [Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero]; simp
        rw [hu δ ⟨hδ, e.symm⟩, hu _ ⟨isDeckTransformation_X S hj, e1⟩] }
  have hset : {δ | DeckTransformations.IsDeckTransformation S hj δ ∧ DeckTransformations.displacement δ ≤ DeckTransformations.displacement δ₀} = Δ :=
    Set.ext fun δ => ⟨And.left, fun h => ⟨h, hmax δ h⟩⟩
  have hhom := hDF.hom (DeckTransformations.displacement δ₀)
  rw [hset] at hhom
  obtain ⟨r, w, hT, hcard, hinv, -⟩ := hQuotientIsTower j P hP (DeckTransformations.baseMap S hj) Δ _ hρ hfree hhom
  have hTL' := hTL j P hMx r w hT
  have hfac : ∀ m, ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ DeckTransformations.baseMap S hj m = subst w g := fun m =>
    (hinv _ (hasBoundedCoeffs_baseMap S hj m)).1 fun δ hδ => hδ.2.1 m
  choose β' hβb hβe using hfac
  have hIB' := hIB j P hMx Δ _ r w hρ hfree hT hcard hinv
  refine ⟨w, β', hTL'.1, ⟨r, hT⟩, fun m => ⟨hβb m, hβe m⟩, ?_, ?_⟩
  · intro a a' ha ha'
    show _ ↔ DeckTransformations.SameBlock S hj a a'
    have h := (hIB' P (RingHom.id P) hMx (fun _ => rfl)).2 a a' ha ha'
    simp only [map_id, RingHom.id_apply] at h
    rw [h]
    constructor
    · rintro ⟨δ, hδ, he⟩
      have hs := hDF.same δ hδ a ha
      have : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m)) = a' := funext fun m => (he m).symm
      rwa [this] at hs
    · intro hs
      obtain ⟨δ, ⟨hδ, he⟩, -⟩ := hDF.ex a a' hs
      exact ⟨δ, hδ, fun m => congrFun he m⟩
  · intro E S' hBC a a' ha ha'
    show _ ↔ DeckTransformations.SameBlock S' hj a a'
    have hMxQ : IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
    have hbc := hDF.bc E S' hBC
    rw [(hIB' E.Q (E.i : P →+* E.Q) hMxQ E.iso).2 a a' ha ha', hbc.2 a a']
    constructor
    · rintro ⟨δ, hδ, he⟩
      exact ⟨ha, _, (hbc.1 _).2 ⟨δ, hδ, rfl⟩, funext he⟩
    · rintro ⟨-, δ', hδ', he⟩
      obtain ⟨δ, hδ, rfl⟩ := (hbc.1 δ').1 hδ'
      exact ⟨δ, hδ, fun m => congrFun he m⟩

end Desingularization.LogResolution.FiberSystems
