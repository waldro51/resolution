module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TrivialPresentation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree

@[expose] public section

section StableIdealsOfCubes

section ComapDomination

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem center_of_dominates {w : SeminormPoint k K} {R R₁ : Subalgebra k K} (hw : w.HasCenterOn R) (hd : Dominates R R₁) :
    w.HasCenterOn R₁ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {S : Subalgebra k K'} {f : K} :
    IsUnitIn (S.comap i) f ↔ IsUnitIn S (i f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero_iff _ i.toRingHom.injective).2 h2, ?_⟩
    have : i f⁻¹ = (i f)⁻¹ := map_inv₀ i f
    rw [← this]
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show i f⁻¹ ∈ S
    rw [map_inv₀]
    exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {S : Subalgebra k K'} (hS : IsLocalSubalgebra S) : IsLocalSubalgebra (S.comap i) := by
  intro x hx
  rcases hS (i x) hx with h | h
  · exact Or.inl ((isUnitIn_comap_iff i).2 h)
  · refine Or.inr ((isUnitIn_comap_iff i).2 ?_)
    rwa [map_sub, map_one]

theorem dominates_comap (i : K →ₐ[k] K') {S T : Subalgebra k K'} (h : Dominates S T) :
    Dominates (S.comap i) (T.comap i) := by
  refine ⟨fun x hx => h.1 hx, fun f hf => ⟨h.1 hf.1, fun hu => ?_⟩⟩
  have h2 := h.2 ⟨hf.1, fun hu' => hf.2 ((isUnitIn_comap_iff i).2 hu')⟩
  exact h2.2 ((isUnitIn_comap_iff i).1 hu)

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {S : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates S (R.map i)) :
    Dominates (S.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf => ⟨h.1 ⟨f, hf.1, rfl⟩, fun hu => ?_⟩⟩
  have hn : i f ∈ nonUnitsIn (R.map i) := by
    refine ⟨⟨f, hf.1, rfl⟩, fun hu' => hf.2 ⟨hf.1, fun h0 => hu'.2.1 (by rw [h0, map_zero]), ?_⟩⟩
    obtain ⟨g, hg, hgf⟩ := hu'.2.2
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      show i g = i f⁻¹
      rw [map_inv₀]
      exact hgf
    rw [← this]
    exact hg
  exact (h.2 hn).2 ((isUnitIn_comap_iff i).1 hu)

theorem isFractionSubalgebra_top : IsFractionSubalgebra (⊤ : Subalgebra k K) := fun x =>
  ⟨x, Algebra.mem_top, 1, Algebra.mem_top, one_ne_zero, by rw [div_one]⟩

theorem le_normalization (S : Subalgebra k K) : S ≤ GlobalPresentations.normalization S := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral S x
  exact isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem normalization_le (hB : SubalgebraSpecProperties k) {S T : Subalgebra k K} (hST : S ≤ T) (hT : IsNormal T) :
    GlobalPresentations.normalization S ≤ T := by
  apply Algebra.adjoin_le
  intro x hx
  apply hT
  rw [hB.normal_val]
  intro O hO hTO
  exact (hB.normal_val.1 hx) O hO (hST.trans hTO)

theorem exists_forall₂_of_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {R₁ : γ → δ → Prop}
    {R₂ : β → δ → Prop} (H : ∀ a b c, P a b → Q a c → ∃ d, R₁ c d ∧ R₂ b d) :
    ∀ {as : List α} {bs : List β} {cs : List γ}, List.Forall₂ P as bs → List.Forall₂ Q as cs →
      ∃ ds : List δ, List.Forall₂ R₁ cs ds ∧ List.Forall₂ R₂ bs ds := by
  intro as bs cs h1 h2
  induction h1 generalizing cs with
  | nil =>
    cases h2
    exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hac h2' =>
      obtain ⟨d, hd1, hd2⟩ := H _ _ _ hab hac
      obtain ⟨ds, h3, h4⟩ := ih h2'
      exact ⟨d :: ds, List.Forall₂.cons hd1 h3, List.Forall₂.cons hd2 h4⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube

end ComapDomination

section GaussExtensionReindexing

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isPureTranscendentalBy_comp_equiv {ι κ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hv : IsPureTranscendentalBy i v) (e : κ ≃ ι) : IsPureTranscendentalBy i (v ∘ e) := by
  refine ⟨hv.1.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp]
  exact hv.2

theorem apply_comp_equiv_eq_mapDomain {ι κ : Type} (c : ι → ℝ) (e : κ ≃ ι) (d : κ →₀ ℕ) :
    radiusPow (c ∘ e) d = radiusPow c (Finsupp.mapDomain e d) := by
  unfold radiusPow
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

theorem coeff_rename_equiv {ι κ : Type} (e : κ ≃ ι) (P : MvPolynomial κ K) (d : ι →₀ ℕ) :
    (MvPolynomial.rename e P).coeff d = P.coeff (Finsupp.mapDomain e.symm d) := by
  have h : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  conv_lhs => rw [h]
  exact MvPolynomial.coeff_rename_mapDomain e e.injective P _

theorem gaussExtension_comp_equiv {ι κ : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (h : IsGaussExtension i v c η η') (e : κ ≃ ι) : IsGaussExtension i (v ∘ e) (c ∘ e) η η' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, ?_, fun a => h3 (e a), ?_⟩
  · rw [e.surjective.range_comp]
    exact h2
  · intro P hP d
    have hQ : ∀ d', (MvPolynomial.rename e P).coeff d' ∈ η.R := fun d' => by
      rw [coeff_rename_equiv]
      exact hP _
    have := h4 (MvPolynomial.rename e P) hQ (Finsupp.mapDomain e d)
    rwa [MvPolynomial.coeff_rename_mapDomain e e.injective, MvPolynomial.eval₂_rename, ← apply_comp_equiv_eq_mapDomain] at this

theorem kept_of_induced {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : LocalPresentation k K} {q' : LocalPresentation k K'} (hI : InducesFixingVariables i v q q')
    {η : SeminormPoint k K'} (C : LogRegularLocalRing η) {κ : Type} (e : κ → ι)
    (hK : ∀ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i (v ∘ e) q.τ τ' → C.PreservesRingAndMonomials τ') : C.PreservesRingAndMonomials q'.τ := by
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases q' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv ⊢
  subst h
  exact hK τ' ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, fun a => hv (e a)⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube

end GaussExtensionReindexing

section StableIdealsOfCubes

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.HasLogRegularGaussCenters
universe u

theorem map_mem_of_hasCenter {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (hB : SubalgebraSpecProperties k) {O R : Subalgebra k K} {T : Subalgebra k K'} {i : K →ₐ[k] K'} {η : SeminormPoint k K} {η' : SeminormPoint k K'}
    (hR : R ∈ spec O) (hc : η.HasCenterOn R) (hres : IsRestriction i η' η) (hc' : η'.HasCenterOn T)
    (hO : ∀ f ∈ O, i f ∈ T) : ∀ f ∈ R, i f ∈ T := by
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc x hx
  have hbR : b ∈ R := hbu.1
  have h1 : η.v b = 1 := le_antisymm (hc.2 b hbR).1 (not_lt.1 fun h => ((hc.2 b hbR).2.1 h) hbu)
  have h2 : η'.v (i b) = 1 := by rw [← hres.2]; exact h1
  have hbT := hO b hb
  have hbu' : IsUnitIn T (i b) := by
    by_contra hn
    have := (hc'.2 _ hbT).2.2 hn
    rw [h2] at this; exact lt_irrefl _ this
  rw [map_div₀, div_eq_mul_inv]; exact T.mul_mem (hO a ha) hbu'.2.2

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isStable_of_isCube (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hVr : VarietyProperties k)
    (hChF : ChainProperties k) (hG : GaussExtensionProperties k) (hGC : GaussPointsOfCubes k) (hCC : CentersOnCubesAndBlowups k) (hRho : RhoCriteria k)
    (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) (hFL : FamilyProperties k) (hTC : TorusCarriedAndCubeTorusOfVariables k) (hKM : StableModelOfPreservedChart k)
    (A : LocalizedFrame k) (w : A.Point) (hw : w ∈ A.F.normalizedTube) (η : A.Point) (hη : A.c.IsGaussPoint w η) (hηR : η.R = ⊤)
    (hηt : η ∈ A.F.tube A.space) (J : IdealSheaf k A.K) (hJ : A.IsStable J) (R R₁ O : Subalgebra k A.K)
    (hRW : R ∈ normalizedBlowup A.space J) (hcen : η.HasCenterOn R) (hR₁ : R₁ ∈ A.space) (hd1 : Dominates R R₁) (hRO : R ∈ spec O)
    (l' : List (LocalPresentation k A.K)) (hl'R : List.Forall₂ (fun (m : PresentationFamily A.F.X) q => q ∈ m.presentationsAt R) A.c.M l')
    (p : A.K) (hπR : A.boundaryIdeal R = spanIn R {p}) (hnm : A.idealNorm A.F.π η = η.v p) (P : List (LocalPresentation k A.K))
    (hP : ∀ q ∈ A.c.tor :: l', q ∈ P) (s N : ℕ) (c : Fin s → ℝ) (hc : ∀ a, η.v p ^ N < c a ∧ c a < 1)
    (hK : ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint k K'),
      IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → ∃ C' : LogRegularLocalRing η', C'.HasMonomialDenominators (Algebra.adjoin k (i '' (O : Set A.K) ∪ Set.range v)) ∧
        (∀ a, i p ^ N / v a ∈ C'.R) ∧ C'.IsMonomial (i p) ∧ i p / ∏ l, C'.x l ∈ C'.R ∧ PreservedByExtensionsAndAllTori P i v C')
    (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι)
    (hcube : IsCube A B i v (fun _ => N)) :
    ∃ W, B.IsStable W ∧ ∀ z ∈ B.F.normalizedTube, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
      B.IsDominatedAt W (pullbackIdeal i A.space J) z := by
  have hV : IsPureTranscendentalBy i v := ⟨hcube.indep, hcube.gen⟩
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_le_of_lt (pow_nonneg (η.nonneg p) N) (hc a).1
  set c' : ι → ℝ := c ∘ e.symm with hc'
  obtain ⟨η', hη', huniq⟩ := hG.ex i v c' η hV (by rw [hηR]; exact isFractionSubalgebra_top) (fun a => hc0 _)
  have hη'e : IsGaussExtension i (v ∘ e) c η η' := by
    have h1 := gaussExtension_comp_equiv hη' e
    have hce : c' ∘ e = c := by funext a; simp [hc']
    rwa [hce] at h1
  obtain ⟨C', hC'den, hC'pv, hC'mon, hC'x, hC'kept⟩ := hK B.K i (v ∘ e) η' (isPureTranscendentalBy_comp_equiv hV e) hη'e
  have hη'top : η'.R = ⊤ := ((hG.top hV hη' (fun a => hc0 _)).1).2 hηR
  obtain ⟨hη't, -, -⟩ := (hGC A B i ι v (fun _ => N) hcube).2 η η' c' hηt
    (fun a => ⟨by rw [hnm]; exact (hc (e.symm a)).1.le, (hc (e.symm a)).2.le⟩) hη'
  have hcf := hFL.cubeProperties A B i ι v (fun _ => N) hcube
  have hs' : B.IsStable (pullbackIdeal i A.space J) := hcf.2.2.2.1 J hJ
  have hXvB : IsNormalSeparatedVariety B.F.X := B.F.var
  have hXv : IsNormalSeparatedVariety A.F.X := A.F.var
  have hXmB : B.F.IsNormalizedBlowup B.F.X := (hM.self B.F).1
  have hWm' : B.F.IsNormalizedBlowup (normalizedBlowup B.F.X (pullbackIdeal i A.space J)) := hM.isModel_normalizedBlowup hXmB hs'.1
  obtain ⟨y', ⟨hy'W, hy'cen⟩, -⟩ := hM.centre hWm' hη't
  obtain ⟨hπy', hy'spec⟩ := hCC.1 A B i ι v (fun _ => N) hcube J hJ.1 η' hη't η R y' p hη'.1 ⟨hRW, hcen⟩
    ⟨hy'W, hy'cen⟩ hπR
  have hOC : ∀ f ∈ O, i f ∈ C'.R := fun f hf => hC'den.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hRC : ∀ f ∈ R, i f ∈ C'.R := map_mem_of_hasCenter hB hRO hcen hη'.1 C'.cen hOC
  have hvC : ∀ a, v a ∈ C'.R := fun a =>
    hC'den.1 (Algebra.subset_adjoin (Or.inr ⟨e.symm a, by simp⟩))
  have hnorm : IsNormal C'.R := (hB.pt C'.pt).2.1
  have hy'C : y' ≤ C'.R := by
    refine le_of_mem_spec_of_center hB hy'spec hy'cen C'.cen (normalization_le hB (Algebra.adjoin_le ?_) hnorm)
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact hRC f hf
    · exact hvC a
    · have h1 := hC'pv (e.symm a); simpa using h1
  have hny := (hB.spec_iff.1 hy'spec).2.1
  have hRy : ∀ f ∈ R, i f ∈ y' := fun f hf =>
    hny (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)))
  have hvy : ∀ a, v a ∈ y' := fun a =>
    hny (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl ⟨a, rfl⟩))))
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  have hbase : Algebra.adjoin k (i '' (O : Set A.K) ∪ Set.range (v ∘ e)) ≤ y' := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hRy f (hOR hf)
    · exact hvy (e a)
  have hDen : C'.HasMonomialDenominators y' := ⟨hy'C, fun f hf => by
    obtain ⟨b, hb, hm, hfb⟩ := hC'den.2 f hf
    exact ⟨b, hbase hb, hm, hbase hfb⟩⟩
  have hy'loc : IsLocalSubalgebra y' := hPt.cen_loc hy'cen
  obtain ⟨y'', hy''X, -, -, -, -, -, -, hd'⟩ := id hy'W
  have hy''loc : IsLocalSubalgebra y'' := by
    obtain ⟨A', -, hA', -⟩ := hVr.pt hXvB hy''X; exact (hB.spec_iff.1 hA').1
  have hy''m : y'' ∈ monomialCube i A.F.X A.F.π v (fun _ => N) := hcube.X_eq ▸ hy''X
  obtain ⟨R₂, hR₂, hd2, -⟩ := hy''m
  have hdomR : Dominates (y'.comap i) R := by
    refine ⟨fun f hf => hRy f hf, fun f hf => ⟨hRy f hf.1, fun hu => ?_⟩⟩
    have h1 : η.v f < 1 := (hcen.2 f hf.1).2.2 hf.2
    have h2 : η'.v (i f) < 1 := by rw [← hη'.1.2]; exact h1
    exact ((hy'cen.2 (i f) (hRy f hf.1)).2.1 h2) ((isUnitIn_comap_iff i).1 hu)
  have hd2' : Dominates (y'.comap i) R₂ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.dominates_trans (dominates_comap i hd') (dominates_comap_of_dominates_map i hd2)
  have hR12 : R₁ = R₂ :=
    hVr.dom_eq hXv hR₁ hR₂ (isLocalSubalgebra_comap i hy'loc) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.dominates_trans hdomR hd1) hd2'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  have hq : ∀ m : PresentationFamily A.F.X, ∀ q ∈ m.presentationsAt R, q ∈ m.presentationsAt (y''.comap i) := by
    intro m q hq
    rw [hChF.at_dom m hXv hR₂ (isLocalSubalgebra_comap i hy''loc) (dominates_comap_of_dominates_map i hd2), ← hR12]
    rwa [hChF.at_dom m hXv hR₁ hRloc hd1] at hq
  have H : ∀ (m : PresentationFamily A.F.X) (q : LocalPresentation k A.K) (m' : PresentationFamily B.F.X), q ∈ m.presentationsAt R →
      (∀ R' ∈ B.F.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixingVariables i v p p') ∧
        (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixingVariables i v p p')) →
      ∃ q', q' ∈ m'.presentationsAt y' ∧ InducesFixingVariables i v q q' := by
    intro m q m' hqm hl
    obtain ⟨q', hq', hind⟩ := (hl y'' hy''X).2 q (hq m q hqm)
    exact ⟨q', by rw [hChF.at_dom m' hXvB hy''X hy'loc hd']; exact hq', hind⟩
  obtain ⟨l'', hl''1, hl''2⟩ := exists_forall₂_of_forall₂ H hl'R hcube.lifts
  have hword : B.c.IsPresentationWordAt y' (B.c.tor :: l'') := ⟨l'', rfl, hl''1⟩
  have hkept : ∀ q ∈ B.c.tor :: l'', C'.PreservesRingAndMonomials q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine hTC.2 A B i ι v (fun _ => N) s e η' C' hcube ⟨fun q hq' τ' hτ' => ?_, hC'kept.2⟩
      rw [List.mem_singleton] at hq'
      subst hq'
      exact hC'kept.1 _ (hP _ List.mem_cons_self) τ' hτ'
    · obtain ⟨q₀, hq₀, hind⟩ := exists_mem_of_forall₂_of_mem_right hl''2 hq
      exact kept_of_induced hind C' e (fun τ' hτ' =>
        hC'kept.1 q₀ (hP q₀ (List.mem_cons_of_mem _ hq₀)) τ' hτ')
  obtain ⟨W, hWst, ξ, hξCn, hξgood, hξdom⟩ := hKM B (pullbackIdeal i A.space J) η' y' (B.c.tor :: l'') (i p) C' hs'
    hη'top ⟨hy'W, hy'cen⟩ hword hπy' hDen hC'mon hC'x hkept
  refine ⟨W, hWst, ?_⟩
  intro z hz w' hw' hres hrad
  have hξloc : IsLocalSubalgebra ξ := hPt.cen_loc hξCn.2
  have hGd : IsLogRegularAtCenter B.F W η' := ⟨ξ, hξCn, hξgood⟩
  have hPr : IsPrincipalAtCenter B.F W (pullbackIdeal i A.space J) η' := by
    refine ⟨ξ, hξCn, ?_⟩
    have hpy : IsPrincipalAt (pullback B.F.X (pullbackIdeal i A.space J)) y' := (hN.var hXvB hs'.1.1).2.2.1 y' hy'W
    exact isPrincipalAt_pullback_of_dominates hI hXvB hy''X hy'loc hξloc hd' hξdom hpy
  have hzt : z ∈ B.F.tube B.F.X := hz.1
  obtain ⟨⟨ζ, hζ, -⟩, -⟩ := hGaussPointExistsUnique B.K B.j B.F B.F.X B.F.X B.c hXmB (isOpenIn_self hXvB) B.F.inv z hzt
  have hXm : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hw'G : A.c.IsGaussPoint w' η :=
    ((hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hXm (isOpenIn_self hXv) A.F.inv w ⟨hw, hw.1⟩ η hη).1 w'
      ⟨hw'.1, hw'.1.1⟩).2 (fun J' hJ' => hw'.2 J' hJ')
  have hζe := (hGC A B i ι v (fun _ => N) hcube).1 z hzt w' η ζ hres hw'G hζ
  have hzc : (fun a => z.v (v a)) = c' := by
    funext a; have h1 := hrad (e.symm a); simpa [hc'] using h1
  rw [hzc] at hζe
  have hζη : ζ = η' := huniq ζ hζe
  rw [hζη] at hζ
  exact (hRho.trans B W W (pullbackIdeal i A.space J) z η' hWst hWst hs' hzt hζ).1 hGd hPr

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube

end StableIdealsOfCubes

end StableIdealsOfCubes

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.HasLogRegularGaussCenters Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube
universe u

theorem localPrincipalizationOrCube_of_existsStableChart {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ)
    (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hVr : VarietyProperties k)
    (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) (hGam : GaussPointProperties k) (hChF : ChainProperties k) (hCL : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainLiftsToBlowup k)
    (hChainMembersAtGaussPoint : ChainMembersAtGaussPoint k) (hTS : TorusSplitsAlongWeightBasis k) (hStableChart : ExistsStableChartAtMultiGaussExtension k n) (hTC : TorusCarriedAndCubeTorusOfVariables k) (hKM : StableModelOfPreservedChart k)
    (hG : GaussExtensionProperties k) (hGC : GaussPointsOfCubes k) (hCC : CentersOnCubesAndBlowups k) (hRho : RhoCriteria k) (hFL : FamilyProperties k) : LocalPrincipalizationOrCube k n := by
  intro A hn w hw η hη hηR hfb J hJ
  have hXv : IsNormalSeparatedVariety A.F.X := A.F.var
  have hXm : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenIn A.F.X A.F.X := isOpenIn_self hXv
  have hwt : w ∈ A.F.tube A.F.X := hw.1
  obtain ⟨-, hGaussPointUnique⟩ := hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c hXm hXo A.F.inv w hwt
  obtain ⟨hηt, hηn, -⟩ := hGaussPointUnique η hη
  have hηG : A.c.IsGaussPoint η η := (hGam.inv A.c hXm hXo A.F.inv w hwt η hη).2.1
  have hWm : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X J) := hM.isModel_normalizedBlowup hXm hJ.1
  obtain ⟨hWv, hWinv, -, -, -, -⟩ := hM.var hWm
  obtain ⟨R, ⟨hRW, hcen⟩, -⟩ := hM.centre hWm hηt
  have hRW' := hRW
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hRW'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  have hJpr : IsPrincipalAt (pullback A.F.X J) R := (hN.var hXv hJ.1.1).2.2.1 R hRW
  by_cases hU : ∃ m ∈ A.c.M, ∃ q ∈ m.presentationsAt R, IsUnitIn R q.T
  · obtain ⟨m, hm, q, hq, hqU⟩ := hU
    have hGc := (hCL A.c hXm hXo A.F.inv J (normalizedBlowup A.F.X J) hJ (isOpenIn_self hWv)).1 R hRW m hm q hq hqU
    exact Or.inl ⟨J, hJ, R, hRW, hcen, hGc, hJpr⟩
  push Not at hU
  obtain ⟨l, hl⟩ := hChF.word_ex A.c hXv hR₁
  obtain ⟨l', rfl, hl'⟩ := hl
  have hl'R : List.Forall₂ (fun (m : PresentationFamily A.F.X) q => q ∈ m.presentationsAt R) A.c.M l' :=
    hl'.imp fun m q h => by rwa [hChF.at_dom m hXv hR₁ hRloc hd1]
  have hwR : A.c.IsPresentationWordAt R (A.c.tor :: l') := ⟨l', rfl, hl'R⟩
  have hTunit : ∀ q ∈ l', ¬ IsUnitIn R q.T := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_of_mem_right hl'R hq
    exact hU m hm q hqm
  obtain ⟨p, hp⟩ := A.pp R₁ hR₁
  have hπR : A.boundaryIdeal R = spanIn R {p} := pullback_eq_spanIn_of_dominates hI hXv hR₁ hRloc hd1 hp
  have hIsG : IsGaussPoint A η := ⟨hηt, hηG⟩
  have hnm : A.idealNorm A.F.π η < 1 := by
    show idealNorm A.F.X A.F.π η < 1
    rw [hηn, hw.2]; exact Real.exp_lt_one_iff.2 (by norm_num)
  obtain ⟨hRpt, hRloc', hpR, hpU, ⟨hfixtor, hktor, -⟩, hl'd⟩ :=
    hChainMembersAtGaussPoint A J η R l' p hJ hIsG hnm ⟨hRW, hcen⟩ hwR hπR hTunit
  obtain ⟨O, hOch, hOinv, hRO, -⟩ := hWinv R hRW
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  obtain ⟨r, χ, t, hvars, ht, htlast⟩ := hTS A.F.G A.c.tor A.c.isTor
  have hp0 : p ≠ 0 := hpU.2.1
  have hvp : η.v p < 1 := (hcen.2 p hpR.1).2.2 hpR.2
  have hfam_t : ∀ a, IsFamily η R O (t a) := fun a => by
    obtain ⟨-, hg, hT1, hfx, hcar, -⟩ := ht a
    exact { grp := hg, T_le := by rw [hT1, η.one], isInvariantUnderUnitPolydisc := hfx η hηR hfixtor, frac := hOch.2.1,
            car := hcar O R hOinv hOR hRloc }
  have hfam_tor : IsFamily η R O A.c.tor :=
    { grp := (hChF.mapsCoeffsInto_of_isMember A.c hXv A.F.inv hR₁ (Or.inl rfl)).2.2, T_le := by rw [A.c.isTor.1, η.one],
      isInvariantUnderUnitPolydisc := hfixtor, frac := hOch.2.1, car := hTC.1 A.F.G A.c.tor O R A.c.isTor hOinv hOR hRloc }
  have hsetup : TorusInvariantData (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)) χ η O R (List.ofFn t ++ (A.c.tor :: l')) :=
    { val := hηR, nt := ⟨p, hp0, hvp⟩, fg := hOch.1, frac := hOch.2.1, mem := hRO, cen := hcen, vars := hvars,
      exists_isTorusFamily := fun i => ⟨t i, by simp [List.mem_ofFn], (ht i).1⟩,
      fam := fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hq
          exact ⟨O, hfam_t a⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨O, hfam_tor⟩
          · exact (hl'd q hq).1 }
  have htr : Algebra.trdeg k (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)) ≤ n := by
    have h1 := trdeg_le_of_injective (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)).val
      (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)).val.toRingHom.injective
    have hlt : Algebra.trdeg k (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)) < Cardinal.aleph0 :=
      lt_of_le_of_lt h1 (by
        haveI := Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hsetup.fg hsetup.frac
        exact trdeg_lt_aleph0 k A.K)
    have hn' : (Algebra.trdeg k (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K))).toNat ≤ n := hn
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt]
    exact_mod_cast hn'
  have hcen₁ : η.HasCenterOn R₁ := center_of_dominates hcen hd1
  have hpR₁ : p ∈ R₁ := (hI.at_pt (isOpenIn_self hXv) A.F.idl hR₁).1 (by rw [hp]; exact Submodule.subset_span rfl)
  have hnm : A.idealNorm A.F.π η = η.v p := by
    obtain ⟨⟨g, hg, hgv⟩, -⟩ := hPt.norm (J := A.F.π) hXv hR₁ hcen₁ (Set.finite_singleton p)
      (Set.singleton_nonempty p) (Set.singleton_subset_iff.2 hpR₁) hp
    rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
  have hvp1 : η.v p = Real.exp (-1) := by
    rw [← hnm]; show idealNorm A.F.X A.F.π η = _; rw [hηn, hw.2]
  obtain ⟨s, N, c, hN0, hc, hK⟩ := hStableChart _ χ η O R (List.ofFn t ++ (A.c.tor :: l')) hsetup htr hfb p hp0 hvp
  refine Or.inr ⟨s, N, c, hN0, fun a => ⟨?_, (hc a).2⟩, ?_⟩
  · have h1 : Real.exp (-(N : ℝ)) = η.v p ^ N := by
      rw [hvp1, ← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact (hc a).1
  · intro B i ι _ v e hcube
    exact exists_isStable_of_isCube hB hI hN hPt hM hVr hChF hG hGC hCC hRho hGaussPointExistsUnique hGaussPointSeparation hFL hTC hKM A w hw η hη hηR hηt J hJ
      R R₁ O hRW hcen hR₁ hd1 hRO l' hl'R p hπR hnm _ (fun q hq => List.mem_append_right _ hq) s N c hc hK
      B i ι v e hcube

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
