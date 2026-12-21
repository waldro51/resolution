module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PresentationWords

@[expose] public section

section GenericTranslates

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem gaussNorm_wordExpansion_congr (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (c : PresentationChain F V) (hV : IsNormalSeparatedVariety V)
    (hI : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm R ν) {l l' : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) (hl' : c.IsPresentationWordAt R l') : ∀ f ∈ R, gaussNorm ν ((wordExpansion l).τ f) = gaussNorm ν ((wordExpansion l').τ f) := by
  intro f hf
  have hk : ∀ p ∈ l, Preserves p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl p hp)).1
  have hk' : ∀ p ∈ l', Preserves p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl' p hp)).1
  exact gaussNorm_eq_of_coeffSpan_eq hG hν (preserves_wordExpansion hA hk) (preserves_wordExpansion hA hk') hf
    (hC.wordAt_eq c hV hR le_rfl hk hk' hl hl' {f})

theorem le_support_and_eqOn_of_isLocalizationOf {z0 z : Subalgebra k K} {w η : SeminormPoint k K} {ν : K → ℝ} (hz : z ≤ w.R) (hloc : IsLocalizationOf z0 w.R)
    (h0 : z0 ≤ z) (hη0 : z0 ≤ η.R) (hν : IsNonarchimedeanMulSeminorm z ν) (hge : ∀ b ∈ z0, w.v b ≤ ν b)
    (hagree : ∀ f ∈ z0, η.v f = ν f) : z ≤ η.R ∧ ∀ f ∈ z, η.v f = ν f := by
  have key : ∀ f ∈ z, f ∈ η.R ∧ η.v f = ν f := by
    intro f hf
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 f (hz hf)
    have hwb : 0 < w.v b := by
      rcases (w.nonneg b).lt_or_eq with h | h
      · exact h
      · exact absurd ((w.supp b hbu.1).1 h.symm) (not_not.mpr hbu)
    have hνb : 0 < ν b := lt_of_lt_of_le hwb (hge b hb)
    have hηb : η.v b ≠ 0 := by rw [hagree b hb]; exact hνb.ne'
    have hbη : IsUnitIn η.R b := by
      by_contra h
      exact hηb ((η.supp b (hη0 hb)).2 h)
    have hb0 : b ≠ 0 := hbu.2.1
    have hmem : a / b ∈ η.R := by
      rw [div_eq_mul_inv]; exact η.R.mul_mem (hη0 ha) hbη.2.2
    refine ⟨hmem, ?_⟩
    have e1 : a = a / b * b := by field_simp
    have m1 : η.v a = η.v (a / b) * η.v b := by
      conv_lhs => rw [e1]
      exact η.mul _ hmem _ (hη0 hb)
    have m2 : ν a = ν (a / b) * ν b := by
      conv_lhs => rw [e1]
      exact hν.mul _ hf _ (h0 hb)
    rw [hagree a ha, hagree b hb] at m1
    rw [m1] at m2
    exact mul_right_cancel₀ hνb.ne' m2
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

theorem le_support_and_apply_eq_gaussNorm_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V) (hV : IsNormalSeparatedVariety V)
    (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {z : Subalgebra k K} (hz : z ∈ V)
    (hw : w.HasCenterOn z) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    z ≤ η.R ∧ η.R ∈ V ∧ ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l₀, hl₀, hf⟩ := hg
  obtain rfl := hP.cen_uniq hV hR hz hwR hw
  refine ⟨hRη, hηV, fun f hf' => ?_⟩
  rw [hf f hf']
  exact gaussNorm_wordExpansion_congr hA hG hC c hV hI hR (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hl₀ hl f hf'

theorem isGenericTranslate_of_apply_eq_gaussNorm (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GaussNormProperties k) (hP : ValuativePointProperties k) {V' : BirationalSpace k K} (hV' : IsNormalSeparatedVariety V')
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {σ : Type} (τ : K → MvPowerSeries σ K) (hz : z ∈ V') (hξ : ξ ∈ V')
    (hle : z ≤ η.R) (hw : w.HasCenterOn z) (hη : η.HasCenterOn ξ) (hK : Preserves τ z)
    (hf : ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f)) : IsGenericTranslate τ z ξ := by
  have h1 : ∀ f ∈ z, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) (hK f hf')).2.1
  obtain ⟨ξ', hξ', hηξ'⟩ := hP.cen_ex hle h1
  have hξ'V : ξ' ∈ V' := ((hV.gen hV' hz).1 hξ').1
  obtain rfl := hP.cen_uniq hV' hξ hξ'V hη hηξ'
  exact hG.gen τ (isNoetherianRing_of_mem hB hV hV' hz) hK hw hη hξ' hf

theorem isGenericTranslate_wordExpansion_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    (hV' : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra k K}
    (hz : z ∈ V) (hξ : ξ ∈ V) (hw : w.HasCenterOn z) (hη : η.HasCenterOn ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  obtain ⟨hle, -, hf⟩ := le_support_and_apply_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hV' hI hg hz hw hl
  exact ⟨hf, isGenericTranslate_of_apply_eq_gaussNorm hB hV hG hP hV' _ hz hξ hle hw hη (preserves_wordExpansion_of_isPresentationWordAt hA hC hV' hI hz hl) hf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters

end GenericTranslates

section GenericTranslatesInBlowup

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (hN : IsNoetherianRing z)
    (hν : IsNonarchimedeanMulSeminorm z ν) {l : List (LocalPresentation k K)} (hK : Preserves (wordExpansion l).τ z) : IsNonarchimedeanMulSeminorm z fun f => gaussNorm ν ((wordExpansion l).τ f) := by
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l
  have := (wordExpansion l).fin
  have hK' : Preserves τ z := fun f hf => by rw [hτ]; exact hK f hf
  have e : (fun f => gaussNorm ν (τ f)) = fun f => gaussNorm ν ((wordExpansion l).τ f) := funext fun f => by rw [hτ]
  rw [← e]
  exact hG.isNonarchimedeanMulSeminorm_gaussNorm_comp τ hN hν hK'

theorem le_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm z ν)
    {l : List (LocalPresentation k K)} (hK : Preserves (wordExpansion l).τ z) {b : K} (hb : b ∈ z) : ν b ≤ gaussNorm ν ((wordExpansion l).τ b) := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  have h := (hG.le_gaussNorm hν (hK b hb)).1 0
  have e : coeff 0 ((wordExpansion l).τ b) = b := by rw [coeff_zero_eq_constantCoeff_apply, ← hτ, hm]
  rwa [e] at h

theorem isNormalSeparatedVariety_of_isOpenIn (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (ho : IsOpenIn V W) {R : Subalgebra k K}
    (hR : R ∈ V) : IsNormalSeparatedVariety V := hV.openVar K V W hW ho ⟨R, hR⟩

theorem isGenericTranslate_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W) (ho : IsOpenIn V W)
    (hI : F.G.IsCoveredByGradedCharts V) {w : SeminormPoint k K} (hwt : w ∈ F.tube V) {η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {J : IdealSheaf k K}
    (hJ : IsStable c V J) {z ξ : Subalgebra k K} (hz : z ∈ normalizedBlowup V J) (hξ : ξ ∈ normalizedBlowup V J) (hw : w.HasCenterOn z)
    (hη : η.HasCenterOn ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  have hMv := hM.var hW
  obtain ⟨z0, hz0, -, -, -, -, -, -, hdom⟩ := id hz
  have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV hMv.1 ho hz0
  have hNv := hN.var hVv hJ.1
  have hzloc : IsLocalSubalgebra z := (hB.pt (isPoint_of_mem hV hNv.1 hz)).1
  have hw0 : w.HasCenterOn z0 := hasCenter_of_dominates hw hdom
  have hl0 : c.IsPresentationWordAt z0 l := isPresentationWordAt_of_presentationsAt_eq (fun m => hC.at_dom m hVv hz0 hzloc hdom) hl
  obtain ⟨hle0, -, hf0⟩ := le_support_and_apply_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hVv hI hg hz0 hw0 hl0
  have hwW : w.R ∈ W := ((hMv.2.2.2.2.2 w.R).2 ⟨hwt.1, hwt.2.1⟩).1
  have hwspec : w.R ∈ spec z0 := (hV.gen hMv.1 (ho.1 hz0)).2 ⟨hwW, hw0.1⟩
  have hloc : IsLocalizationOf z0 w.R := (hB.spec_iff.mp hwspec).2
  have hK : Preserves (wordExpansion l).τ z :=
    preserves_wordExpansion hA fun p hp => (hC.isEquivariant_and_blowup_of_isStable c hVv hI hJ).2 z hz p (isMember_of_isPresentationWordAt hl p hp)
  have hνz := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG (isNoetherianRing_of_mem hB hV hNv.1 hz) (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hK
  have hz0z : z0 ≤ z := hdom.1
  obtain ⟨hle, hf⟩ := le_support_and_eqOn_of_isLocalizationOf (ν := fun f => gaussNorm w.v ((wordExpansion l).τ f)) hw.1 hloc hz0z hle0 hνz
    (fun b hb => le_gaussNorm_wordExpansion hA hG (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hK (hz0z hb)) hf0
  exact ⟨hf, isGenericTranslate_of_apply_eq_gaussNorm hB hV hG hP hNv.1 _ hz hξ hle hw hη hK hf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters

end GenericTranslatesInBlowup
