module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointUniqueness
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslatesInBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NonUnits
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointSeparation

@[expose] public section

section GaussPointsOfSameFamilies

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isPresentationWordAt_of_sameFamiliesAt {F' : TorusVarietyWithBoundary k K j} {V' : BirationalSpace k K} (hT : TorusPresentationProperties k) {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (hG' : F'.G = F.G) (hs : SameFamiliesAt c c') {S : Subalgebra k K} (hS : S ∈ V') {l : List (LocalPresentation k K)}
    (hl : c'.IsPresentationWordAt S l) : c.IsPresentationWordAt S l := by
  have htor : c'.tor = c.tor := by
    have h1 := c'.isTor
    rw [hG'] at h1
    exact hT.congr h1 c.isTor
  obtain ⟨l', rfl, h2⟩ := hl
  refine ⟨l', by rw [htor], ?_⟩
  exact forall₂_comp (fun m m' p (hmm' : ∀ R ∈ V', m'.presentationsAt R = m.presentationsAt R) (hp : p ∈ m'.presentationsAt S) => by
    rw [hmm' S hS] at hp; exact hp) hs h2

theorem isGaussPoint_iff_of_sameFamiliesAt_of_mem_tube (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hT : TorusPresentationProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) {W : BirationalSpace k K} {F' : TorusVarietyWithBoundary k K j}
    {V' : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F' V') (hW : F.IsNormalizedBlowup W) (ho : IsOpenIn V W)
    (hI : F.G.IsCoveredByGradedCharts V) (hV' : IsNormalSeparatedVariety V') (hov : LiesOver V' V) (hE : IsEquivariant c V') (hG' : F'.G = F.G)
    (hs : SameFamiliesAt c c') (hu : ∀ R ∈ V', (1 : K) ∈ pullback F.X F.π R → R ∈ V) {w : SeminormPoint k K} (hwt : w ∈ F.tube V')
    (η : SeminormPoint k K) : c'.IsGaussPoint w η ↔ c.IsGaussPoint w η := by
  have hMv := hM.var hW
  obtain ⟨hwX, hw1, R, hRV', hwR⟩ := hwt
  obtain ⟨R₀, hR₀V, hdom⟩ := hov R hRV'
  have hw0 : w.HasCenterOn R₀ := hasCenter_of_dominates hwR hdom
  have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV hMv.1 ho hR₀V
  have hRloc : IsLocalSubalgebra R := (hB.pt (isPoint_of_mem hV hV' hRV')).1
  have hwtV : w ∈ F.tube V := ⟨hwX, hw1, R₀, hR₀V, hw0⟩
  obtain ⟨⟨η₀, hη₀, huniq⟩, hL2⟩ := hGaussPointExistsUnique K j F W V c hW ho hI w hwtV
  obtain ⟨hη₀X, hη₀1, -⟩ := (hL2 η₀ hη₀).1
  have hR0 : ∀ {l : List (LocalPresentation k K)}, c'.IsPresentationWordAt R l → c.IsPresentationWordAt R l ∧ c.IsPresentationWordAt R₀ l ∧ Preserves (wordExpansion l).τ R :=
    fun {l} hl => by
      have hlc := isPresentationWordAt_of_sameFamiliesAt hT hG' hs hRV' hl
      refine ⟨hlc, isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hR₀V hRloc hdom) hlc, ?_⟩
      exact preserves_wordExpansion hA fun p hp => hE R hRV' p (isMember_of_isPresentationWordAt hlc p hp)
  obtain ⟨l, hl⟩ := hC.word_ex c' hV' hRV'
  obtain ⟨-, hl0, hK⟩ := hR0 hl
  obtain ⟨hle0, hη₀V, hf0⟩ := le_support_and_apply_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hVv hI hη₀ hR₀V hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwX, hw1⟩).1
  have hwspec : w.R ∈ spec R₀ := (hV.gen hMv.1 (ho.1 hR₀V)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf R₀ w.R := (hB.spec_iff.mp hwspec).2
  have hνR := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG (isNoetherianRing_of_mem hB hV hV' hRV') (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR) hK
  obtain ⟨hle, hf⟩ := le_support_and_eqOn_of_isLocalizationOf (ν := fun f => gaussNorm w.v ((wordExpansion l).τ f)) hwR.1 hloc hdom.1 hle0 hνR
    (fun b hb => le_gaussNorm_wordExpansion hA hG (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR) hK (hdom.1 hb)) hf0
  have hη₀V' : η₀.R ∈ V' := by
    obtain ⟨O, hOval, hOdom⟩ := hB.val_ex (hP.loc η₀)
    have hOloc : IsLocalSubalgebra O := (hB.val hOval).1
    obtain ⟨R', ⟨hR'spec, hOR'⟩, -⟩ := hB.centre hOloc (le_trans hle hOdom.1)
    have hR'V' : R' ∈ V' := ((hV.gen hV' hRV').1 hR'spec).1
    have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'spec).1
    obtain ⟨R₁, hR₁V, hR'R₁⟩ := hov R' hR'V'
    obtain rfl := hV.dom_eq hVv hR₁V hη₀V hOloc (dominates_trans hOR' hR'R₁) hOdom
    have h1 : (1 : K) ∈ pullback F.X F.π R' := by
      rw [hId.pull_at F.var hη₀X hR'loc hR'R₁]
      exact subset_spanIn _ _ hη₀1
    have hR'V := hu R' hR'V' h1
    obtain rfl := hV.dom_eq hVv hR'V hη₀V hOloc hOR' hOdom
    exact hR'V'
  have hA' : c'.IsGaussPoint w η₀ := ⟨R, hRV', hwR, hle, hη₀V', l, hl, hf⟩
  constructor
  · rintro ⟨R2, hR2V', hwR2, hR2le, hηV', l2, hl2, hf2⟩
    obtain rfl := hP.cen_uniq hV' hRV' hR2V' hwR hwR2
    obtain ⟨-, hl20, hK2⟩ := hR0 hl2
    have hkp : ∀ {l : List (LocalPresentation k K)}, c'.IsPresentationWordAt R l → ∀ p ∈ l, Preserves p.τ R := fun {l} hl p hp =>
      hE R hRV' p (isMember_of_isPresentationWordAt (hR0 hl).1 p hp)
    have hagree : ∀ f ∈ R, η.v f = η₀.v f := by
      intro f hfR
      rw [hf2 f hfR, hf f hfR]
      exact gaussNorm_eq_of_coeffSpan_eq hG (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR) hK2 hK hfR
        (hC.wordAt_eq c hVv hR₀V hdom.1 (hkp hl2) (hkp hl) hl20 hl0 {f})
    have e : η = η₀ :=
      hG.pt_ext ((hV.gen hV' hRV').2 ⟨hηV', hR2le⟩) ((hV.gen hV' hRV').2 ⟨hη₀V', hle⟩) hagree
    rw [e]
    exact hη₀
  · intro h
    rw [huniq η h]
    exact hA'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters

end GaussPointsOfSameFamilies

section GaussPointCenters

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem GaussPointCenters.gaussNorm_eq_and_isGenericTranslate_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hN : NormalizedBlowupProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ J, IsStable c V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ z ∈ normalizedBlowup V J, ∀ ξ ∈ normalizedBlowup V J, w.HasCenterOn z → η.HasCenterOn ξ → ∀ l, c.IsPresentationWordAt z l →
      (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  intro K _ _ j F V W c hW ho hI w hw η hg J hJ _ z hz ξ hξ hwz hηξ l hl
  exact GaussPointCenters.isGenericTranslate_of_mem_normalizedBlowup hB hV hA hG hC hP hM hN c hW ho hI hw hg hJ hz hξ hwz hηξ hl

theorem GaussPointCenters.mem_spec_and_ascends_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ → ξ ∈ spec z ∧
    (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧ ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  intro K _ _ j F V W c hW ho hI w _ η hg z hz ξ hξ hwz hηξ
  exact GaussPointCenters.center_properties_descend_of_isGaussPoint hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ

theorem GaussPointCenters.isGaussPoint_iff_of_sameFamiliesAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hT : TorusPresentationProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} {F' : TorusVarietyWithBoundary k K j} {V' : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F' V'), F.IsNormalizedBlowup W →
    IsOpenIn V W → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → LiesOver V' V → IsEquivariant c V' → F'.G = F.G → SameFamiliesAt c c' →
    (∀ R ∈ V', (1 : K) ∈ pullback F.X F.π R → R ∈ V) → ∀ w ∈ F.tube V', ∀ η, c'.IsGaussPoint w η ↔ c.IsGaussPoint w η := by
  intro K _ _ j F V W F' V' c c' hW ho hI hV' hov hE hG' hs hu w hw η
  exact GaussPointCenters.isGaussPoint_iff_of_sameFamiliesAt_of_mem_tube hB hV hA hG hC hP hM hId hT hGaussPointExistsUnique c c' hW ho hI hV' hov hE hG' hs hu hw η

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end GaussPointCenters

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussPointProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hN : NormalizedBlowupProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) (hT : TorusPresentationProperties k) : GaussPointProperties k := by
  have hGaussPointExistsUnique := gaussPointExistsUnique_of_stabilityProperties k hA hC hG hB hV hP hM hId hIc hS
  exact
    { gen := GaussPointCenters.gaussNorm_eq_and_isGenericTranslate_of_mem_normalizedBlowup k hB hV hA hG hC hP hM hN
      gen0 := GaussPoints.gaussNorm_eq_and_isGenericTranslate k hA hC hG hB hV hP hM
      inv := GaussPoints.isInvariantPoint_and_isGaussPoint_self k hA hC hG hB hV hP hM
      gaussPointOfNormalizedBlowup := GaussPointCenters.mem_spec_and_ascends_of_isGaussPoint k hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD
      same := GaussPointCenters.isGaussPoint_iff_of_sameFamiliesAt k hB hV hA hG hC hP hM hId hT hGaussPointExistsUnique }

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
