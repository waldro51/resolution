module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussPointDomination
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitRadiusHypotheses

@[expose] public section

section PresentationChain

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isGenericTranslate_unique (hB : SubalgebraSpecProperties k) {σ : Type} {τ : K → MvPowerSeries σ K} {z ξ ξ' : Subalgebra k K}
    (h : IsGenericTranslate τ z ξ) (h' : IsGenericTranslate τ z ξ') : ξ = ξ' := by
  have hz : z ≤ ξ := (hB.spec_iff.1 h.1).2.1
  have hz' : z ≤ ξ' := (hB.spec_iff.1 h'.1).2.1
  obtain ⟨p, _, hp, e, -⟩ := hB.atPrime hz h.1
  obtain ⟨p', _, hp', e', -⟩ := hB.atPrime hz' h'.1
  have hpp : p = p' := by
    ext a
    rw [hp a, hp' a, h.2 a a.2, h'.2 a a.2]
  rw [e, e', hpp]

theorem hasCenter_of_dominates {w : SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x y) : w.HasCenterOn y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    have hUx : IsUnitIn x f := ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
    exact ((hw.2 f (hd.1 hf)).2.1 hlt) hUx
  · intro hn
    exact (hw.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hn⟩).2

theorem spanIn_mono {R R' : Subalgebra k K} (hR : R ≤ R') {S S' : Set K} (hS : S ⊆ S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro x hx
  unfold spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have hab : a • b = (⟨a, hR a.2⟩ : R') • b := rfl
    rw [hab]
    exact Submodule.smul_mem _ _ hb

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem pullback_subset_of_dominates {X : BirationalSpace k K} {J : IdealSheaf k K} {x y : Subalgebra k K} (hd : Dominates x y) :
    pullback X J y ⊆ pullback X J x :=
  spanIn_mono hd.1 (fun _ ⟨R, hR, hyR, hf⟩ => ⟨R, hR, dominates_trans hd hyR, hf⟩)

end

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem normalizedBlowup_isNormalSeparatedVariety_isModification (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s) :
    IsNormalSeparatedVariety A.space ∧ A.F.IsNormalizedBlowup A.space ∧ IsOpenIn A.space A.space ∧ A.F.IsNormalizedBlowup (normalizedBlowup A.space s) ∧ IsNormalSeparatedVariety (normalizedBlowup A.space s) ∧
    A.F.G.IsCoveredByGradedCharts (normalizedBlowup A.space s) ∧ IsModification (normalizedBlowup A.space s) A.space ∧ A.F.IsAdmissibleIdeal (normalizedBlowup A.space s) A.boundaryIdeal ∧
    A.F.tube (normalizedBlowup A.space s) = A.F.tube A.space ∧ IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) ∧
    ∀ R, (R ∈ normalizedBlowup A.space s ∧ (1 : A.K) ∈ A.boundaryIdeal R) ↔ (R ∈ A.space ∧ (1 : A.K) ∈ A.F.π R) := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := hL.model.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hVs, hIs, hMod, hQπ, htube, hone⟩ := hL.model.var hMs
  exact ⟨hX, hMX, isOpenIn_self hL.var hX, hMs, hVs, hIs, hMod, hQπ, htube, isOpenIn_self hL.var hVs, hone⟩

theorem exists_presentationChain_normalizedBlowup (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s) :
    ∃ c' : PresentationChain A.F (normalizedBlowup A.space s), c'.tor = A.c.tor ∧ SameFamiliesAt A.c c' ∧ IsEquivariant A.c (normalizedBlowup A.space s) ∧
      IsEquivariant c' (normalizedBlowup A.space s) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, -, -, -, hos, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (normalizedBlowup A.space s) hs hos
  have hInv : IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  exact ⟨c', htor, hsame, (hF.chainProperties.isEquivariant_and_blowup_of_isStable A.c hX A.F.inv hInv).2,
    (hF.chainProperties.isEquivariant_and_blowup_of_isStable c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1⟩

theorem exists_isPresentationWordAt_preserves (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s)
    {R : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) :
    ∃ l, A.c.IsPresentationWordAt R l ∧ (∀ p ∈ l, Preserves p.τ R) ∧ Preserves (wordExpansion l).τ R ∧
      (∀ p ∈ l, ∀ f ∈ A.boundaryIdeal R, HasCoeffsIn (radicalIn R (A.boundaryIdeal R)) (p.τ f)) ∧ (∀ p ∈ l, ∀ m ∈ monomials A.boundaryIdeal R, IsUnitMultiple R p.τ m) ∧
      (∀ J, A.IsStable J → ∀ p ∈ l, Preserves p.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback A.space J R))) := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, -, hos, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_presentationChain_normalizedBlowup hL hF A hs
  obtain ⟨l, hl⟩ := hF.chainProperties.word_ex c' hVs hR
  have hok := hF.chainProperties.word_ok c' hR hl
  have hkp : ∀ p ∈ l, Preserves p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hR (hok.1 p hp)).1
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hR
  refine ⟨l, wordAt_of_liftedChain hsame htor hR hl, hkp, hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp,
    fun p hp => (hπc p (hok.1 p hp)).1, fun p hp => (hπc p (hok.1 p hp)).2, fun J hJ p hp => ?_⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (normalizedBlowup A.space s) (pullback A.space J) :=
    (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (normalizedBlowup A.space s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (isStable_of_sameFamiliesAt hsame hInvP)).1
  exact hSI.2 R hR p (hok.1 p hp)

theorem isLogRegular_monomials_isPrincipalAt_descend (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.IsStable s) {z ζ : A.Point}
    (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) {z₀ ξ : Subalgebra k A.K} (hz₀ : IsCenterOnBlowup A.F s z z₀)
    (hξ : IsCenterOnBlowup A.F s ζ ξ) :
    (IsLogRegular A.boundaryIdeal ξ → IsLogRegular A.boundaryIdeal z₀) ∧ (∀ m ∈ monomials A.boundaryIdeal ξ, ∃ m' ∈ monomials A.boundaryIdeal z₀, IsUnitIn ξ (m / m')) ∧
    (∀ J, A.IsStable J → IsPrincipalAt (pullback A.space J) ξ → IsPrincipalAt (pullback A.space J) z₀) ∧ ξ ∈ spec z₀ := by
  obtain ⟨hX, hMX, hoX, hMs, hVs, hIs, hMod, -, htube, hos, hone⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  obtain ⟨c', htor, hsame, hEqc, hEqc'⟩ := exists_presentationChain_normalizedBlowup hL hF A hs
  have hz' : z ∈ A.F.tube (normalizedBlowup A.space s) := by rw [htube]; exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀.1 ξ hξ.1 hz₀.2 hξ.2
  refine ⟨hGaussPoint.2.1, hGaussPoint.2.2.2.1, fun J hJ hP => ?_, hGaussPoint.1⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvP : IsStable A.c (normalizedBlowup A.space s) (pullback A.space J) :=
    (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hSI : IsStrictlyStable c' (normalizedBlowup A.space s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) :=
    (hF.stability.icl_rad c' hVs hIs hEqc' (isStable_of_sameFamiliesAt hsame hInvP)).1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ.1)).2.1
  have hPξ : IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) ξ := ⟨g, integralClosureIdeal_spanIn_singleton_of_isNormal hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀.1)).2.1
  obtain ⟨hIdealSubsetRing, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀.1
  exact ⟨g', eq_spanIn_singleton_of_integralClosureIdeal_eq hL.icl hNz hIdealSubsetRing hIs' hg'⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end PresentationChain

section PolydiscBounds

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 := by
  by_contra h
  exact h ((w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl))

theorem isBoundedOnPolydisc_of_hasZeroConstantCoeffIn (hGaussBoundRules : GaussBoundRules k) {σ σ' : Type} {R : Subalgebra k K} {c : σ → MvPowerSeries σ' K} (hc : HasZeroConstantCoeffIn R c)
    {u : SeminormPoint k K} (hu : u.HasCenterOn R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ i, constantCoeff (c i) = 0 ∧ IsBoundedOnPolydisc u (fun _ => r) (c i) r := by
  intro i
  refine ⟨(hc i).2, fun d => hu.1 ((hc i).1 d), fun d => ?_⟩
  rw [hGaussBoundRules.rp_const]
  by_cases hd : d = 0
  · subst hd
    rw [coeff_zero_eq_constantCoeff_apply, (hc i).2, toFun_zero, zero_mul]; exact hr0
  · have hdeg : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
    have h1 : u.v (coeff d (c i)) ≤ 1 := (hu.2 _ ((hc i).1 d)).1
    have h2 : r ^ Finsupp.degree d ≤ r := pow_le_of_le_one hr0 hr1 hdeg
    calc u.v (coeff d (c i)) * r ^ Finsupp.degree d ≤ 1 * r :=
          mul_le_mul h1 h2 (pow_nonneg hr0 _) zero_le_one
      _ = r := one_mul r

theorem isBoundedOnPolydisc_of_hasCoeffsIn (hGaussBoundRules : GaussBoundRules k) {σ : Type} {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F)
    {u : SeminormPoint k K} (hu : u.HasCenterOn R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsBoundedOnPolydisc u (fun _ => r) F 1 := by
  refine ⟨fun d => hu.1 (hF d), fun d => ?_⟩
  rw [hGaussBoundRules.rp_const]
  calc u.v (coeff d F) * r ^ Finsupp.degree d ≤ 1 * 1 :=
        mul_le_mul (hu.2 _ (hF d)).1 (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 _) zero_le_one
    _ = 1 := one_mul 1

end

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem pullback_eq_spanIn_of_mem_spec (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.IsStable s) (hJ : IsCoherentIdeal A.space J)
    {y₀ y₁ : Subalgebra k A.K} (hy₀ : y₀ ∈ normalizedBlowup A.space s) (hy₁ : y₁ ∈ spec y₀) :
    y₁ ∈ normalizedBlowup A.space s ∧ y₀ ≤ y₁ ∧ pullback A.space J y₁ = spanIn y₁ (pullback A.space J y₀) := by
  obtain ⟨hX, -, -, -, hVs, -, hMod, -, -, hos, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hs
  have h := (hL.var.gen hVs hy₀).1 hy₁
  have hJs := (hL.idls.pull_idl hX hos hMod.1 hJ).1
  exact ⟨h.1, h.2, hL.idls.gen hVs hJs hy₀ h.1 h.2⟩

theorem ballSup_le_idealNorm_of_le_at_isGaussPoint (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hTS : TaylorMapsSubstitute k) (hGaussBoundRules : GaussBoundRules k) (A : LocalizedFrame k)
    {t W : IdealSheaf k A.K} (ht : A.IsStable t) (hW : A.IsStable W) {w u : A.Point} (hw : w ∈ A.F.tube A.space) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.space) {y₀ : Subalgebra k A.K} (hy₀ : IsCenterOnBlowup A.F t w y₀) (C₀ : LogCoordinates y₀ (A.boundaryIdeal y₀))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ballSup A.F t W r u ≤ A.idealNorm W u → ballSup A.F t W r w ≤ A.idealNorm W w := by
  intro hBu
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, -, -, hot, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, -, hkl, -, -, -⟩ := exists_isPresentationWordAt_preserves hL hF A ht hy₀.1
  have hInvt : IsStable A.c A.space t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.boundaryIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : ∀ f ∈ y₀, HasCoeffsIn y₀ (τ₀ f) := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, hcc, -, hsub, -⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have htw := ((hC.taylor A.K A.j A.F t W ht.1 hW.1 w hw y₀ hy₀ C₀ τ₀ hm₀ hT₀).2 r hr0 hr1)
  have htu := ((hC.taylor A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := pullback_eq_spanIn_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : pullback A.space W y₀ ⊆ y₀ := (exists_finite_generators_of_isCoherentIdeal hL hVt hJs hy₀.1).1
  have hsb := (hL.localResolutionHypotheses.sb A.K A.j A.F A.space A.space A.c hMX hoX A.F.inv).2.2.2 W hW.1
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hw u hgu
  obtain ⟨f, hf, d, hfd⟩ := htw.2
  rw [← hfd, hnm]
  refine le_trans ?_ hBu
  have hfy₁ : f ∈ pullback A.space W y₁ := by rw [hpg]; exact Submodule.subset_span hf
  have hBd : IsBoundedOnPolydisc u (fun _ => r) (τ₁ f) (ballSup A.F t W r u) := by
    refine ⟨fun d => ?_, fun d => ?_⟩
    · obtain ⟨τ₁', hm₁', hT₁', hk₁'⟩ := (hL.taylorPt A.K A.boundaryIdeal y₁ (isPoint_of_mem hL.var hVt hy₁) C₁).1 1
      have e : τ₁' = τ₁ := (hL.taylorPt A.K A.boundaryIdeal y₁ (isPoint_of_mem hL.var hVt hy₁) C₁).2 τ₁' τ₁ hm₁' hm₁
        (fun i => by rw [hT₁'.1 i, hT₁.1 i]) (fun i => by rw [hT₁'.2.1 i, hT₁.2.1 i])
        (fun i => by rw [hT₁'.2.2 i, hT₁.2.2 i])
      rw [← e]
      exact hu₁.1 (hk₁' y₁.one_mem f ((exists_finite_generators_of_isCoherentIdeal hL hVt hJs hy₁).1 hfy₁) d)
    · rw [hGaussBoundRules.rp_const]; exact htu.1 f hfy₁ d
  have hBd0 : IsBoundedOnPolydisc u (fun _ => r) (τ₀ f) (ballSup A.F t W r u) := by
    rw [hsub f]
    exact hGaussBoundRules.subst (fun _ => hr0) (fun _ => hr0) hBd (isBoundedOnPolydisc_of_hasZeroConstantCoeffIn hGaussBoundRules hcc hu₁ hr0 hr1)
  have h1 := hBd0.2 d
  rw [hGaussBoundRules.rp_const] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)) h1
  have hh : coeff d (τ₀ f) ∈ y₀ := hk₀' f (hfy hf) d
  rw [hgen.1 _ hh]
  have := le_gaussNorm hF.gauss hy₀.2 (hkl _ hh) 0
  rwa [coeff_zero_eq_constantCoeff_apply, isConstantCoeffSection_wordExpansion l] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end PolydiscBounds

section BallSupremumAtGaussPoint

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballSup_le_idealNorm_at_isGaussPoint_of_le (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hTS : TaylorMapsSubstitute k) (hCB : CommuteMovesBounded k)
    (hCond : NormConstantOnBallIff k) (hGaussBoundRules : GaussBoundRules k) (A : LocalizedFrame k)
    {t W : IdealSheaf k A.K} (ht : A.IsStable t) (hW : A.IsStable W) {w u : A.Point} (hw : w ∈ A.F.tube A.space) (hgu : A.c.IsGaussPoint w u)
    (hu : u ∈ A.F.tube A.space) {x₀ y₀ : Subalgebra k A.K} (hx₀ : IsCenterOnBlowup A.F W w x₀) (hy₀ : IsCenterOnBlowup A.F t w y₀)
    (hD : Dominates x₀ y₀) (C₀ : LogCoordinates y₀ (A.boundaryIdeal y₀)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ballSup A.F t W r w ≤ A.idealNorm W w → ballSup A.F t W r u ≤ A.idealNorm W u := by
  intro hBw
  obtain ⟨hX, hMX, hoX, hMt, hVt, hIt, hMod, hQπ, -, hot, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A ht
  obtain ⟨y₁, ⟨hy₁, hu₁⟩, -⟩ := hL.model.centre hMt hu
  obtain ⟨l, hl, hkp, hkl, hπl, -, hicl⟩ := exists_isPresentationWordAt_preserves hL hF A ht hy₀.1
  have hInvt : IsStable A.c A.space t := ⟨ht.1.1, ht.1.2.1, ht.2⟩
  have hgen := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hw u hgu t hInvt ht.1.2.2 y₀ hy₀.1 y₁ hy₁ hy₀.2 hu₁ l hl
  have hPt₀ : IsPoint y₀ := isPoint_of_mem hL.var hVt hy₀.1
  obtain ⟨τ₀, hm₀, hT₀, hk₀⟩ := (hL.taylorPt A.K A.boundaryIdeal y₀ hPt₀ C₀).1 1
  have hk₀' : Preserves τ₀ y₀ := hk₀ y₀.one_mem
  obtain ⟨C₁, τ₁, cc, cc', hm₁, hT₁, -, hcc', -, hsub'⟩ := hTS A t y₀ y₁ C₀ τ₀ ht hy₀.1 hy₁ hgen.2.1 hm₀ hT₀
  have hPt₁ : IsPoint y₁ := isPoint_of_mem hL.var hVt hy₁
  have hk₁ : Preserves τ₁ y₁ := by
    obtain ⟨τ₁', hm₁', hT₁', hk₁'⟩ := (hL.taylorPt A.K A.boundaryIdeal y₁ hPt₁ C₁).1 1
    have e : τ₁' = τ₁ := (hL.taylorPt A.K A.boundaryIdeal y₁ hPt₁ C₁).2 τ₁' τ₁ hm₁' hm₁
      (fun i => by rw [hT₁'.1 i, hT₁.1 i]) (fun i => by rw [hT₁'.2.1 i, hT₁.2.1 i])
      (fun i => by rw [hT₁'.2.2 i, hT₁.2.2 i])
    rw [← e]; exact hk₁' y₁.one_mem
  have htu := ((hC.taylor A.K A.j A.F t W ht.1 hW.1 u hu y₁ ⟨hy₁, hu₁⟩ C₁ τ₁ hm₁ hT₁).2 r hr0 hr1)
  obtain ⟨-, hy01, hpg⟩ := pullback_eq_spanIn_of_mem_spec hL A ht hW.1.1 hy₀.1 hgen.2.1
  have hJs := (hL.idls.pull_idl hX hot hMod.1 hW.1.1).1
  have hfy : pullback A.space W y₀ ⊆ y₀ := (exists_finite_generators_of_isCoherentIdeal hL hVt hJs hy₀.1).1
  have hsb := (hL.localResolutionHypotheses.sb A.K A.j A.F A.space A.space A.c hMX hoX A.F.inv).2.2.2 W hW.1
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hw u hgu
  have hBall := ((hCond A t W w x₀ y₀ C₀ τ₀ r ht.1 hW.1 hw hx₀ hy₀ hD hm₀ hT₀ hr0 hr1).1).1 hBw
  obtain ⟨m, hm, hxm, hnmw⟩ := hC.cn.pr_mono hW.1 hW.1 hx₀.1 ((hL.normalizedBlowup.var hX hW.1.1).2.2.1 x₀ hx₀.1)
  have hwx : w ∈ A.F.tube {x₀} := ⟨hw.1, hw.2.1, x₀, rfl, hx₀.2⟩
  have hT : A.idealNorm W w = w.v m := hnmw w hwx
  have ht0 : 0 ≤ w.v m := w.nonneg m
  obtain ⟨τω, hτω, hτωm⟩ := hF.seriesExpansion_exists.word_hom l
  have hτωf : (⇑τω) = (wordExpansion l).τ := funext hτω
  have hkτω : Preserves τω y₀ := by rw [hτωf]; exact hkl
  obtain ⟨hπy, -, -, -, -, -, hπne⟩ := exists_finite_generators_of_isCoherentIdeal hL hVt hQπ.1 hy₀.1
  have h0rad : (0 : A.K) ∈ radicalIn y₀ (A.boundaryIdeal y₀) := ⟨y₀.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hkrad : ∀ p ∈ l, Preserves p.τ (radicalIn y₀ (A.boundaryIdeal y₀)) := fun p hp => hF.keep.krad p.τ (hkp p hp) hπy (hπl p hp)
  have hrad2 := hF.seriesExpansion_exists.word_keeps l (S := radicalIn y₀ (A.boundaryIdeal y₀)) h0rad hkrad
  have hπτ : ∀ f ∈ A.boundaryIdeal y₀, HasCoeffsIn (radicalIn y₀ (A.boundaryIdeal y₀)) (τω f) := fun f hf d => by
    rw [hτω]; exact hrad2 f (mem_radicalIn_self hπy hf) d
  have hComm : SeriesCommute y₀ τω τ₀ :=
    (hF.taylorSubstitutionOfLogSubmersive A.boundaryIdeal y₀ C₀ τ₀ hPt₀ hπy hπne hm₀ hT₀ (wordExpansion l) τω hτω hτωm hkτω hπτ).2.1
  have hNx : IsNormal x₀ := (hL.base.pt (isPoint_of_mem hL.var (hL.normalizedBlowup.var hX hW.1.1).1 hx₀.1)).2.1
  have hiclm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ (pullback A.space W y₀) ⊆ spanIn x₀ {m} := by
    rw [← integralClosureIdeal_spanIn_singleton_of_isNormal hL.icl hNx hxm]
    apply hL.icl.mono hD.1
    intro x hx
    exact hL.icl.span.2.2.1 (Submodule.subset_span (pullback_subset_of_dominates hD hx))
  have h0icl : (0 : A.K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ (pullback A.space W y₀) := by
    rw [← hL.icl.span.1]; exact Submodule.zero_mem _
  have hwicl := hF.seriesExpansion_exists.word_keeps l (S := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ (pullback A.space W y₀)) h0icl (hicl W hW)
  have hBoundedOnPolydisc : ∀ s ∈ pullback A.space W y₀, IsBoundedOnPolydisc u (fun _ => r) (τ₀ s) (w.v m) := by
    intro s hs
    have hsy : s ∈ y₀ := hfy hs
    have hsicl : s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y₀ (pullback A.space W y₀) := hL.icl.span.2.2.1 (Submodule.subset_span hs)
    have hB1 : IsBoundedOnPolydisc w (Sum.elim (fun _ => r) (fun _ => 1)) (compExpansion τ₀ τω s) (w.v m) := by
      rw [hGaussBoundRules.dbl_iff]
      intro d e
      have he : coeff e (τω s) ∈ spanIn x₀ {m} := by rw [hτω]; exact hiclm (hwicl s hsicl e)
      obtain ⟨a, ha, hae⟩ := mem_spanIn_singleton_iff.1 he
      have hBa := hBall.1 a ha
      have hBm := hBall.2 m hm
      have hprod := hGaussBoundRules.mul (fun _ => hr0) hBa hBm
      rw [← map_mul, ← hae, one_mul] at hprod
      refine ⟨hprod.1 d, ?_⟩
      rw [hGaussBoundRules.rp_const, hGaussBoundRules.rp_const, one_pow, mul_one, ← hGaussBoundRules.rp_const]
      exact hprod.2 d
    have : Finite (wordExpansion l).σ := (wordExpansion l).fin
    have hB2 := hCB y₀ w τω τ₀ s r (w.v m) hy₀.2 hr0 hr1 hτωm hm₀ hkτω hk₀' hsy hComm hB1
    rw [hGaussBoundRules.dbl_iff] at hB2
    refine ⟨fun e => hu₁.1 (hy01 (hk₀' s hsy e)), fun e => ?_⟩
    have hce : coeff e (τ₀ s) ∈ y₀ := hk₀' s hsy e
    rw [hGaussBoundRules.rp_const, hgen.1 _ hce, ← hτωf]
    show (⨆ d, w.v (coeff d (τω (coeff e (τ₀ s))))) * r ^ Finsupp.degree e ≤ w.v m
    rw [Real.iSup_mul_of_nonneg (pow_nonneg hr0 _)]
    apply ciSup_le
    intro d
    have := (hB2 d e).2
    rw [hGaussBoundRules.rp_const, hGaussBoundRules.rp_const, one_pow, mul_one] at this
    exact this
  have hall : ∀ f ∈ pullback A.space W y₁, IsBoundedOnPolydisc u (fun _ => r) (τ₁ f) (w.v m) := by
    intro f hf
    rw [hpg] at hf
    unfold spanIn at hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      rw [hsub' s (hy01 (hfy hs))]
      exact hGaussBoundRules.subst (fun _ => hr0) (fun _ => hr0) (hBoundedOnPolydisc s hs) (isBoundedOnPolydisc_of_hasZeroConstantCoeffIn hGaussBoundRules hcc' hu₁ hr0 hr1)
    | zero =>
      rw [map_zero]
      refine ⟨fun d => by simp, fun d => ?_⟩
      simp only [map_zero, toFun_zero, zero_mul]; exact ht0
    | add a b _ _ ha hb => rw [map_add]; exact (hGaussBoundRules.add (fun _ => hr0) ha hb).1
    | smul a b _ hb =>
      have e : a • b = (a : A.K) * b := rfl
      rw [e, map_mul]
      have := hGaussBoundRules.mul (fun _ => hr0) (isBoundedOnPolydisc_of_hasCoeffsIn hGaussBoundRules (hk₁ a a.2) hu₁ hr0 hr1) hb
      rwa [one_mul] at this
  obtain ⟨f, hf, d, hfd⟩ := htu.2
  rw [← hfd, ← hnm, hT]
  have := (hall f hf).2 d
  rwa [hGaussBoundRules.rp_const] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end BallSupremumAtGaussPoint

section BoundCriterion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def BoundCriterionIff : Prop := ∀ (A : LocalizedFrame k) (t W : IdealSheaf k A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.space t → A.F.IsAdmissibleIdeal A.space W → z ∈ A.F.tube A.space →
    (A.HasBallRadius t W z ↔ ∃ x y, IsCenterOnBlowup A.F W z x ∧ IsCenterOnBlowup A.F t z y ∧ IsLogRegular A.boundaryIdeal x ∧ IsLogRegular A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (ballSup A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁))

variable {k}

theorem toFun_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {u : SeminormPoint k K} {ξ : Subalgebra k K} (hu : u.HasCenterOn ξ) {f : K}
    (hf : IsUnitIn ξ f) : u.v f = 1 := by
  have h := hu.2 f hf.1
  exact le_antisymm h.1 (not_lt.1 (fun hlt => h.2.1 hlt hf))

theorem rho_of_isGaussPoint (hiff : BoundCriterionIff k) (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hTS : TaylorMapsSubstitute k)
    (hCB : CommuteMovesBounded k) (hGE : ExistsGaussPoint k) (hGT : GaussPointMemTube k) (hCond : NormConstantOnBallIff k) (hGaussBoundRules : GaussBoundRules k) (A : LocalizedFrame k)
    (t W : IdealSheaf k A.K) (z ζ : A.Point) (ht : A.IsStable t) (hW : A.IsStable W) (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ)
    (hR : A.HasBallRadius t W ζ) : A.HasBallRadius t W z := by
  have hζ := hGT A z ζ hz hg
  obtain ⟨ξ, y₁, hCξ, hCy₁, hGξ, hGy₁, hDξ, m₁, hm₁, m₂, hm₂, N, hN, H⟩ := (hiff A t W ζ ht.1 hW.1 hζ).1 hR
  obtain ⟨hX, hMX, hoX, hMW, hVW, -, -, -, htubeW, -, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A hW
  obtain ⟨-, -, -, hMt, -, -, -, -, -, -, -⟩ := normalizedBlowup_isNormalSeparatedVariety_isModification hL A ht
  obtain ⟨x₀, ⟨hx₀, hzx₀⟩, -⟩ := hL.model.centre hMW hz
  obtain ⟨y₀, ⟨hy₀, hzy₀⟩, -⟩ := hL.model.centre hMt hz
  have dW := isLogRegular_monomials_isPrincipalAt_descend hL hF A hW hz hg ⟨hx₀, hzx₀⟩ hCξ
  have dt := isLogRegular_monomials_isPrincipalAt_descend hL hF A ht hz hg ⟨hy₀, hzy₀⟩ hCy₁
  have hGx : IsLogRegular A.boundaryIdeal x₀ := dW.1 hGξ
  have hGy : IsLogRegular A.boundaryIdeal y₀ := dt.1 hGy₁
  have hPξ : IsPrincipalAt (pullback A.space t) ξ := (hC.cn.dom ht.1 hW.1 hζ hCy₁ hCξ).1 hDξ
  have hD : Dominates x₀ y₀ :=
    (hC.cn.dom ht.1 hW.1 hz ⟨hy₀, hzy₀⟩ ⟨hx₀, hzx₀⟩).2 (dW.2.2.1 t ht hPξ)
  obtain ⟨m₁', hm₁', hu₁⟩ := dW.2.1 m₁ hm₁
  obtain ⟨m₂', hm₂', hu₂⟩ := dW.2.1 m₂ hm₂
  have hxξ : x₀ ≤ ξ := (hL.base.spec_iff.1 dW.2.2.2).2.1
  obtain ⟨C₀⟩ := hGy
  obtain ⟨l, hl, hkp, -, -, hsc, -⟩ := exists_isPresentationWordAt_preserves hL hF A hW hx₀
  have hInvW : IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hg2 := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv z hz ζ hg W hInvW hW.1.2.2 x₀ hx₀ ξ hCξ.1 hzx₀ hCξ.2 l hl
  have hsb := (hL.localResolutionHypotheses.sb A.K A.j A.F A.space A.space A.c hMX hoX A.F.inv).2.2.2 W hW.1
  refine (hiff A t W z ht.1 hW.1 hz).2 ⟨x₀, y₀, ⟨hx₀, hzx₀⟩, ⟨hy₀, hzy₀⟩, dW.1 hGξ, ⟨C₀⟩, hD, m₁', hm₁', m₂', hm₂',
    N, hN, fun w hw => ?_⟩
  obtain ⟨R, hRx, hwR⟩ := hw.2.2
  rw [Set.mem_singleton_iff] at hRx
  subst hRx
  have hwX : w ∈ A.F.tube A.space := by rw [← htubeW]; exact ⟨hw.1, hw.2.1, R, hx₀, hwR⟩
  obtain ⟨u, hgu⟩ := hGE A w hwX
  have hu := hGT A w u hwX hgu
  obtain ⟨x₁, ⟨hx₁, hux₁⟩, -⟩ := hL.model.centre hMW hu
  have hg1 := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hwX u hgu W hInvW hW.1.2.2 R hx₀ x₁ hx₁ hwR hux₁ l hl
  have hx₁ξ : x₁ = ξ := isGenericTranslate_unique hL.base hg1.2 hg2.2
  subst hx₁ξ
  have hut : u ∈ A.F.tube {x₁} := ⟨hu.1, hu.2.1, x₁, rfl, hux₁⟩
  obtain ⟨Hle, Hiff⟩ := H u hut
  have hval : ∀ m' ∈ monomials A.boundaryIdeal R, u.v m' = w.v m' := by
    intro m' hm'
    rw [hg1.1 m' hm'.1]
    exact hF.gauss.scales (hF.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hwR) hm'.1
      (hF.seriesExpansion_exists.word_scales l hkp (fun p hp => hsc p hp m' hm'))
  have hval2 : ∀ m ∈ monomials A.boundaryIdeal x₁, ∀ m' ∈ monomials A.boundaryIdeal R, IsUnitIn x₁ (m / m') → u.v m = w.v m' := by
    intro m hm m' hm' hU
    have e : m = m / m' * m' := by field_simp [hm'.2.1]
    rw [e, u.mul _ (hux₁.1 hU.1) _ (hux₁.1 (hxξ hm'.1)), toFun_eq_one_of_isUnitIn hux₁ hU, one_mul, hval m' hm']
  have e₁ := hval2 m₁ hm₁ m₁' hm₁' hu₁
  have e₂ := hval2 m₂ hm₂ m₂' hm₂' hu₂
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hwX u hgu
  have hwy : IsCenterOnBlowup A.F t w y₀ := ⟨hy₀, hasCenter_of_dominates hwR hD⟩
  refine ⟨by rw [← e₁, ← e₂]; exact Hle, fun r hr0 hr1 => ?_⟩
  rw [← e₁, ← e₂, ← Hiff r hr0 hr1]
  exact ⟨ballSup_le_idealNorm_at_isGaussPoint_of_le hL hF hC hTS hCB hCond hGaussBoundRules A ht hW hwX hgu hu ⟨hx₀, hwR⟩ hwy hD C₀ hr0 hr1,
    ballSup_le_idealNorm_of_le_at_isGaussPoint hL hF hC hTS hGaussBoundRules A ht hW hwX hgu hu hwy C₀ hr0 hr1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end BoundCriterion
