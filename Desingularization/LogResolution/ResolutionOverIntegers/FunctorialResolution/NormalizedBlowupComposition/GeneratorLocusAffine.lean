import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCoverComap

section GeneratorLocus

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

variable {W : Scheme.{u}} (L : W.IdealSheafData) (P : W.Opens) {R : Type u} [CommRing R] (ψ : R →+* Γ(W, P))

def generatorLocus (a : R) : W.Opens :=
  ⨆ V : {V : W.affineOpens // ∃ h : V.1 ≤ P, L.ideal V = Ideal.span {restrict h (ψ a)}}, V.1.1

theorem mem_generatorLocus_iff {a : R} {w : W} : w ∈ generatorLocus L P ψ a ↔
    ∃ (V : W.affineOpens) (h : V.1 ≤ P), w ∈ V.1 ∧ L.ideal V = Ideal.span {restrict h (ψ a)} := by
  unfold generatorLocus
  rw [TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, h, e⟩, hw⟩
    exact ⟨V, h, hw, e⟩
  · rintro ⟨V, h, hw, e⟩
    exact ⟨⟨V, h, e⟩, hw⟩

theorem generatorLocus_le (a : R) : generatorLocus L P ψ a ≤ P := by
  intro w hw
  obtain ⟨V, h, hw, -⟩ := (mem_generatorLocus_iff L P ψ).1 hw
  exact h hw

variable {L}

theorem map_restrict_ideal {V V' : W.affineOpens} (h : V'.1 ≤ V.1) : (L.ideal V).map (restrict h) = L.ideal V' :=
  L.map_ideal (U := V') (V := V) h

theorem ideal_eq_span_restrict {V V' : W.affineOpens} (h : V'.1 ≤ V.1) {x : Γ(W, V.1)}
    (e : L.ideal V = Ideal.span {x}) : L.ideal V' = Ideal.span {restrict h x} := by
  rw [← map_restrict_ideal h, e, Ideal.map_span, Set.image_singleton]

theorem map_germ_map_restrict {V V' : W.Opens} (h : V' ≤ V) (w : W) (hw : w ∈ V') (K : Ideal Γ(W, V)) :
    (K.map (restrict h)).map (W.presheaf.germ V' w hw).hom = K.map (W.presheaf.germ V w (h hw)).hom := by
  rw [Ideal.map_map]
  congr 1
  ext s
  exact germ_restrict h w hw s

variable {P ψ}

theorem basicOpen_le_generatorLocus {V : W.affineOpens} (hVP : V.1 ≤ P) {y : Γ(W, V.1)}
    (hy : L.ideal V = Ideal.span {y}) {a : R} {g : Γ(W, V.1)} (hg : restrict hVP (ψ a) = g * y) :
    W.basicOpen g ≤ generatorLocus L P ψ a := by
  intro w hw
  have hD : IsAffineOpen (W.basicOpen g) := V.2.basicOpen g
  have hDV : W.basicOpen g ≤ V.1 := W.basicOpen_le g
  refine (mem_generatorLocus_iff L P ψ).2 ⟨⟨_, hD⟩, hDV.trans hVP, hw, ?_⟩
  have := V.2.isLocalization_basicOpen g
  have hu : IsUnit (restrict hDV g) := IsLocalization.Away.algebraMap_isUnit g
  rw [ideal_eq_span_restrict (V := V) (V' := ⟨_, hD⟩) hDV hy, ← restrict_restrict hVP hDV, hg, map_mul,
    Ideal.span_singleton_mul_left_unit hu]

theorem ideal_eq_span_of_le_generatorLocus {Q : W.affineOpens} {a : R} (hQ : Q.1 ≤ generatorLocus L P ψ a) :
    L.ideal Q = Ideal.span {restrict (hQ.trans (generatorLocus_le L P ψ a)) (ψ a)} := by
  rw [Q.2.ideal_ext_iff]
  intro w hwQ
  obtain ⟨V, hVP, hwV, hV⟩ := (mem_generatorLocus_iff L P ψ).1 (hQ hwQ)
  obtain ⟨f, g, hfg, hwf⟩ := exists_basicOpen_le_affine_inter Q.2 V.2 w ⟨hwQ, hwV⟩
  have hBasicOpenLe : W.basicOpen f ≤ Q.1 := W.basicOpen_le f
  have hDV : W.basicOpen f ≤ V.1 := hfg ▸ W.basicOpen_le g
  let D : W.affineOpens := ⟨_, Q.2.basicOpen f⟩
  rw [← map_germ_map_restrict hBasicOpenLe w hwf, map_restrict_ideal (V := Q) (V' := D) hBasicOpenLe,
    ideal_eq_span_restrict (V := V) (V' := D) hDV hV, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, germ_restrict, germ_restrict, germ_restrict]

theorem mem_nonZeroDivisors_of_ideal_eq_span (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) {Q : W.affineOpens} {x : Γ(W, Q.1)}
    (e : L.ideal Q = Ideal.span {x}) : x ∈ nonZeroDivisors Γ(W, Q.1) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  apply ext_of_germ_eq
  intro w hw
  rw [map_zero]
  obtain ⟨V', e', hwV', he', hV'⟩ := hEC w
  obtain ⟨f, g, hfg, hwf⟩ := exists_basicOpen_le_affine_inter Q.2 V'.2 w ⟨hw, hwV'⟩
  have hBasicOpenLe : W.basicOpen g ≤ Q.1 := hfg ▸ W.basicOpen_le f
  have hDV : W.basicOpen g ≤ V'.1 := W.basicOpen_le g
  let D : W.affineOpens := ⟨_, V'.2.basicOpen g⟩
  have h1 := ideal_eq_span_restrict (V := V') (V' := D) hDV hV'
  have h2 := ideal_eq_span_restrict (V := Q) (V' := D) hBasicOpenLe e
  have hnz : restrict hDV e' ∈ nonZeroDivisors Γ(W, W.basicOpen g) := by
    have := V'.2.isLocalization_basicOpen g
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers g) _ he'
  have hmem : restrict hDV e' ∈ Ideal.span {restrict hBasicOpenLe x} := by
    rw [← h2, h1]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hz : restrict hBasicOpenLe y * restrict hDV e' = 0 := by
    rw [← hc, mul_left_comm, ← map_mul, hy, map_zero, mul_zero]
  have h0 := mem_nonZeroDivisors_iff_right.1 hnz _ hz
  have hwg : w ∈ W.basicOpen g := hfg ▸ hwf
  rw [← germ_restrict hBasicOpenLe w hwg, h0, map_zero]

theorem exists_restrict_eq_mul_of_mem {V : W.affineOpens} (hVP : V.1 ≤ P) {IA : Ideal R}
    (hL : L.ideal V = Ideal.map ((restrict hVP).comp ψ) IA) {x : Γ(W, V.1)} (e : L.ideal V = Ideal.span {x})
    {c : R} (hc : c ∈ IA) : ∃ g, restrict hVP (ψ c) = g * x := by
  have h : restrict hVP (ψ c) ∈ L.ideal V := hL ▸ Ideal.mem_map_of_mem ((restrict hVP).comp ψ) hc
  rw [e] at h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨g, hg.symm⟩

theorem exists_mem_generatorLocus (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) {IA : Ideal R}
    (hL : ∀ (V : W.affineOpens) (h : V.1 ≤ P), L.ideal V = Ideal.map ((restrict h).comp ψ) IA)
    {G : Finset R} (hG : Ideal.span (G : Set R) = IA) {w : W} (hw : w ∈ P) :
    ∃ a ∈ G, w ∈ generatorLocus L P ψ a := by
  obtain ⟨V', e', hwV', he', hV'⟩ := hEC w
  obtain ⟨r, hrP, hwr⟩ := V'.2.exists_basicOpen_le (V := P) ⟨w, hw⟩ hwV'
  let D : W.affineOpens := ⟨_, V'.2.basicOpen r⟩
  have hDV : W.basicOpen r ≤ V'.1 := W.basicOpen_le r
  have hD := ideal_eq_span_restrict (V := V') (V' := D) hDV hV'
  have hnz : restrict hDV e' ∈ nonZeroDivisors Γ(W, W.basicOpen r) := by
    have := V'.2.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) _ he'
  have hy : ∀ c ∈ G, ∃ y, restrict hrP (ψ c) = y * restrict hDV e' := fun c hc =>
    exists_restrict_eq_mul_of_mem (V := D) hrP (hL D hrP) hD (hG ▸ Ideal.subset_span hc)
  by_contra hne
  push Not at hne
  choose y hy using hy
  have hnu : ∀ c (hc : c ∈ G),
      W.presheaf.germ _ w hwr (y c hc) ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
    intro c hc
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hwy : w ∈ W.basicOpen (y c hc) := (W.mem_basicOpen _ w hwr).2 hu
    exact hne c hc (basicOpen_le_generatorLocus (V := D) hrP hD (hy c hc) hwy)
  have he : restrict hDV e' ∈ Ideal.map ((restrict hrP).comp ψ) IA := by
    rw [← hL D hrP, hD]
    exact Ideal.mem_span_singleton_self _
  have hle : Ideal.map (W.presheaf.germ _ w hwr).hom (Ideal.map ((restrict hrP).comp ψ) IA) ≤
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) *
        Ideal.span {(W.presheaf.germ _ w hwr).hom (restrict hDV e')} := by
    rw [← hG, Ideal.map_span, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    rw [RingHom.comp_apply, hy c hc, map_mul]
    exact Ideal.mul_mem_mul (hnu c hc) (Ideal.mem_span_singleton_self _)
  obtain ⟨μ, hμ, hμe⟩ := Ideal.mem_mul_span_singleton.1 (hle (Ideal.mem_map_of_mem _ he))
  have hγnz := germ_mem_nonZeroDivisors D.2 hnz w hwr
  have h0 : (1 - μ) * (W.presheaf.germ _ w hwr).hom (restrict hDV e') = 0 := by
    rw [sub_mul, one_mul, hμe, sub_self]
  have h1 := mem_nonZeroDivisors_iff_right.1 hγnz _ h0
  rw [sub_eq_zero] at h1
  rw [← h1, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hμ
  exact hμ isUnit_one

theorem isPrincipalChartCover_generatorLocus (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) {IA : Ideal R}
    (hL : ∀ (V : W.affineOpens) (h : V.1 ≤ P), L.ideal V = Ideal.map ((restrict h).comp ψ) IA)
    {G : Finset R} (hG : Ideal.span (G : Set R) = IA) (haff : ∀ a ∈ G, IsAffineOpen (generatorLocus L P ψ a)) :
    IsPrincipalChartCover P ψ IA G (generatorLocus L P ψ) where
  hG a ha := hG ▸ Ideal.subset_span ha
  hO := haff
  hle a _ := generatorLocus_le L P ψ a
  hcov w hw := exists_mem_generatorLocus hEC hL hG hw
  hnzd a ha := mem_nonZeroDivisors_of_ideal_eq_span hEC (ideal_eq_span_of_le_generatorLocus (Q := ⟨_, haff a ha⟩) le_rfl)
  hdiv a ha c hc := exists_restrict_eq_mul_of_mem (V := ⟨_, haff a ha⟩) (generatorLocus_le L P ψ a) (hL ⟨_, haff a ha⟩ _)
    (ideal_eq_span_of_le_generatorLocus (Q := ⟨_, haff a ha⟩) le_rfl) hc
  hbo a ha b hb g hg := basicOpen_le_generatorLocus (V := ⟨_, haff b hb⟩) (generatorLocus_le L P ψ b)
    (ideal_eq_span_of_le_generatorLocus (Q := ⟨_, haff b hb⟩) le_rfl) hg

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

end GeneratorLocus

section GeneratorLocusAffine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

variable {X : Scheme.{u}} (U : X.affineOpens)

theorem fromSpec_appLE_top (e : ⊤ ≤ U.2.fromSpec ⁻¹ᵁ U.1) :
    U.2.fromSpec.appLE U.1 ⊤ e = (Scheme.ΓSpecIso Γ(X, U.1)).inv := by
  rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  have : ((eqToHom U.2.fromSpec_preimage_self).op ≫ (homOfLE e).op :
      op (⊤ : (Spec Γ(X, U.1)).Opens) ⟶ op ⊤) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

theorem comap_fromSpec_eq_specIdealSheaf (I : X.IdealSheafData) :
    I.comap U.2.fromSpec = Desingularization.Blowup.specIdealSheaf (I.ideal U) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Scheme.IdealSheafData.comap_ideal_eq_map_appLE I U.2.fromSpec U
    ⟨⊤, isAffineOpen_top _⟩ U.2.fromSpec_preimage_self.ge, fromSpec_appLE_top]
  rfl

theorem appLE_congr {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens) (V : Y.Opens) (e e') :
    f.appLE U V e = g.appLE U V e' := by
  subst h
  rfl

theorem map_eq_span_singleton_iff_of_bijective {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Bijective φ)
    (K : Ideal A) (x : A) : K.map φ = Ideal.span {φ x} ↔ K = Ideal.span {x} := by
  rw [← Set.image_singleton, ← Ideal.map_span]
  constructor
  · intro h
    rw [← Ideal.comap_map_of_bijective φ hφ (I := K), h, Ideal.comap_map_of_bijective φ hφ]
  · rintro rfl
    rfl

theorem isAffineOpen_generatorLocus {W B : Scheme.{u}} (ν : W ⟶ B) (b : B ⟶ X) [IsFinite ν] (I : X.IdealSheafData)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b I) (hEC : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (ν ≫ b)))
    {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) :
    IsAffineOpen (generatorLocus (I.comap (ν ≫ b)) ((ν ≫ b) ⁻¹ᵁ U.1) ((ν ≫ b).app U.1).hom a) := by
  set fS := U.2.fromSpec with hfS
  have : IsOpenImmersion fS := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hbU : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd b fS) (Desingularization.Blowup.specIdealSheaf (I.ideal U)) := by
    have h1 := Desingularization.Blowup.IsBlowupAlongIdealSheaf.pullback_snd_of_isOpenImmersion hb fS
    rw [hfS, comap_fromSpec_eq_specIdealSheaf] at h1
    exact h1
  obtain ⟨e, he⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hbU (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (I.ideal U))
  let fW := pullback.fst (ν ≫ b) fS
  let sW := pullback.snd (ν ≫ b) fS
  let hW : pullback (ν ≫ b) fS ⟶ Desingularization.Blowup.affineBlowup (I.ideal U) :=
    (pullbackRightPullbackFstIso b fS ν).inv ≫ pullback.snd ν (pullback.fst b fS) ≫ e.hom
  have hcomp : hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U) = sW := by
    simp only [hW, Category.assoc, he, pullbackRightPullbackFstIso_inv_snd_snd, sW]
  have hrange : fW.opensRange = (ν ≫ b) ⁻¹ᵁ U.1 := by
    rw [Scheme.Hom.opensRange_pullbackFst]
    exact congrArg _ U.2.opensRange_fromSpec
  have hL1 : (Desingularization.Blowup.specIdealSheaf (I.ideal U)).comap sW = (I.comap (ν ≫ b)).comap fW := by
    rw [← comap_fromSpec_eq_specIdealSheaf, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  have hcart : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
      ((Desingularization.Blowup.specIdealSheaf (I.ideal U)).comap (hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U))) := by
    rw [hcomp, hL1]
    exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hEC fW
  have hT : ∀ (V : W.affineOpens) (V' : (pullback (ν ≫ b) fS).affineOpens) (himg : fW ''ᵁ V'.1 = V.1)
      (hVP : V.1 ≤ (ν ≫ b) ⁻¹ᵁ U.1),
      ((Desingularization.Blowup.specIdealSheaf (I.ideal U)).comap (hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U))).ideal V' =
          Ideal.span {Desingularization.Blowup.sectionsRingHom (hW ≫ Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U)) V'.1 a} ↔
        (I.comap (ν ≫ b)).ideal V = Ideal.span {restrict hVP (((ν ≫ b).app U.1).hom a)} := by
    rintro ⟨V₀, hV₀⟩ V' himg hVP
    dsimp only at himg hVP ⊢
    subst himg
    have hle' : V'.1 ≤ fW ⁻¹ᵁ (fW ''ᵁ V'.1) := (Scheme.Hom.preimage_image_eq fW V'.1).ge
    have key : (ν ≫ b).appLE U.1 (fW ''ᵁ V'.1) hVP ≫ fW.appLE (fW ''ᵁ V'.1) V'.1 hle' =
        (Scheme.ΓSpecIso Γ(X, U.1)).inv ≫ sW.appLE ⊤ V'.1 (le_top.trans (Scheme.Hom.preimage_top sW).ge) := by
      rw [Scheme.Hom.appLE_comp_appLE, ← fromSpec_appLE_top U U.2.fromSpec_preimage_self.ge,
        Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr pullback.condition _ _ _ _
    have hsec : Desingularization.Blowup.sectionsRingHom sW V'.1 a =
        (fW.appLE (fW ''ᵁ V'.1) V'.1 hle').hom (restrict hVP (((ν ≫ b).app U.1).hom a)) :=
      (congrArg (fun φ => φ.hom a) key).symm
    rw [hcomp, hL1, Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ fW ⟨_, hV₀⟩ V' hle', hsec]
    have hbij : Function.Bijective (fW.appLE (fW ''ᵁ V'.1) V'.1 hle').hom := by
      rw [← Scheme.Hom.appIso_hom']
      exact ConcreteCategory.bijective_of_isIso _
    exact map_eq_span_singleton_iff_of_bijective _ hbij _ _
  have hCa : IsAffineOpen (Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion _
  have hO' : IsAffineOpen (hW ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤)) := hCa.preimage hW
  have himle : ∀ V' : (pullback (ν ≫ b) fS).Opens, fW ''ᵁ V' ≤ (ν ≫ b) ⁻¹ᵁ U.1 := fun V' => by
    rw [← hrange, ← Scheme.Hom.image_top_eq_opensRange]
    exact Scheme.Hom.image_mono fW le_top
  have hEq : generatorLocus (I.comap (ν ≫ b)) ((ν ≫ b) ⁻¹ᵁ U.1) ((ν ≫ b).app U.1).hom a =
      fW ''ᵁ (hW ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨V, hVP, hwV, hV⟩ := (mem_generatorLocus_iff _ _ _).1 hw
      have hVr : V.1 ≤ fW.opensRange := hrange ▸ hVP
      let V' : (pullback (ν ≫ b) fS).affineOpens :=
        ⟨fW ⁻¹ᵁ V.1, V.2.preimage_of_isOpenImmersion fW hVr⟩
      have himg : fW ''ᵁ V'.1 = V.1 := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
        exact inf_eq_right.2 hVr
      obtain ⟨w', rfl⟩ : w ∈ Set.range fW.base := hVr hwV
      have hc := (hT V V' himg hVP).2 hV
      have hmem := Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span (I.ideal U) hW hcart w' ⟨a, ha⟩
        ⟨V', hwV, hc⟩
      refine ⟨w', ?_, rfl⟩
      show hW.base w' ∈ Desingularization.Blowup.affineBlowupChart (I.ideal U) ⟨a, ha⟩ ''ᵁ ⊤
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact hmem
    · rintro ⟨w', hw', rfl⟩
      obtain ⟨_, ⟨V', hV'aff, rfl⟩, hw'V', hV'le⟩ :=
        (pullback (ν ≫ b) fS).isBasis_affineOpens.exists_subset_of_mem_open hw' (hW ⁻¹ᵁ _).2
      let V'' : (pullback (ν ≫ b) fS).affineOpens := ⟨V', hV'aff⟩
      have hc := Desingularization.Blowup.comap_specIdealSheaf_ideal_eq_span (I.ideal U) hW ⟨a, ha⟩ V'' hV'le
      let V : W.affineOpens := ⟨fW ''ᵁ V', hV'aff.image_of_isOpenImmersion fW⟩
      exact (mem_generatorLocus_iff _ _ _).2 ⟨V, himle V', ⟨w', hw'V', rfl⟩, (hT V V'' rfl (himle V')).1 hc⟩
  rw [hEq]
  exact hO'.image_of_isOpenImmersion fW

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

end GeneratorLocusAffine
