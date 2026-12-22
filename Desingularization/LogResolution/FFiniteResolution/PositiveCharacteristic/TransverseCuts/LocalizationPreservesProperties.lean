module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DominationOfLocalSubalgebras
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ExtensionFromInvariantOpen

@[expose] public section

section PullbackUnderLocalization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k : Type u} [Field k]

theorem mem_space_and_one_mem_of_one_mem_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) {J φ : IdealSheaf k A.K}
    {F' : TorusVarietyWithBoundary k A.K A.j} (hop : F'.X ⊆ normalizedBlowup A.space J) (hJ : IsCoherentIdeal A.space J) (hφ : IsCoherentIdeal A.space φ)
    (hiso : IsIsoOffLocus A φ J) {R : Subalgebra k A.K} (hR : R ∈ F'.X) (h1 : (1 : A.K) ∈ pullback A.space φ R) :
    R ∈ A.space ∧ (1 : A.K) ∈ φ R := by
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hop hR)
  have h1' := one_mem_of_one_mem_pullback_of_dominates hB hV hI A.F.var hφ hRl hR₁ hd h1
  have heq : R = R₁ :=
    hV.dom_eq (hN.var A.F.var hJ).1 (hop hR) (hiso R₁ hR₁ h1') hRl (dominates_refl R) hd
  subst heq
  exact ⟨hR₁, h1'⟩

theorem one_mem_pullback_of_one_mem (hI : IdealSheafProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} (hφ : IsCoherentIdeal A.space φ) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ φ R) : (1 : A.K) ∈ pullback A.space φ R := by
  rw [hI.pull_self A.F.var hφ hR]
  exact h1

theorem boundaryIdeal_eq_of_isLocalization (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hL : IsLocalization A.F F' A.c c' J) {R : Subalgebra k A.K} (hR : R ∈ F'.X) (hRX : R ∈ A.space) :
    F'.π R = A.F.π R := by
  rw [hL.π_eq R hR, hI.pull_self A.F.var A.F.idl hRX]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties

end PullbackUnderLocalization

section ModelAsBlowupOfFrame

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
universe u

theorem modelIsBlowupOfFrame_of_localizationProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hV : VarietyProperties k) (hM : ModelProperties k)
    (hLF : BallAppending.LocalizationProperties k) : ModelIsBlowupOfFrame k := by
  intro A J F' c' hL hX' I' hI'
  obtain ⟨htube1, -, -, -, -, -, hlast⟩ := hLF A J F' c' hL
  obtain ⟨I, d, hIst, hI⟩ := hlast I' hI'
  have hmodJ : A.F.IsNormalizedBlowup F'.X := ⟨J, hL.st.1, hX'⟩
  have hT' : F'.tube F'.X = A.F.tube A.space := by
    rw [htube1]
    exact (hM.var hmodJ).2.2.2.2.1
  refine ⟨⟨I, hIst, Set.ext fun R => ⟨fun hR => ?_, fun hR => ?_⟩⟩, fun w hw w' hw' => ?_⟩
  · have hmodI : A.F.IsNormalizedBlowup (normalizedBlowup A.space I) := ⟨I, hIst.1, rfl⟩
    obtain ⟨w, hw, -, hc⟩ := (hM.surj hmodI hR).1
    rw [← hT'] at hw
    exact ((hI w hw).2 R |>.2 ⟨hR, hc⟩).1
  · have hmod : F'.IsNormalizedBlowup (normalizedBlowup F'.X I') := hM.isModel_normalizedBlowup (hM.self F').1 hI'.1
    obtain ⟨w, hw, -, hc⟩ := (hM.surj hmod hR).1
    exact ((hI w hw).2 R |>.1 ⟨hR, hc⟩).1
  · have hwt : w ∈ A.F.tube A.space := hw.1
    have hwt' : w' ∈ A.F.tube A.space := hw'.1.1
    have hpos : 0 < A.idealNorm J w :=
      hM.pos (hM.self A.F).1 (isOpenIn_self hV A.F.var) hL.st.1.1 hL.st.1.2.2 hwt
    have e1 := (hI w (hT' ▸ hwt)).1
    have e2 := (hI w' (hT' ▸ hwt')).1
    rw [hw'.2 I hIst, hw'.2 J hL.st, e1] at e2
    exact (mul_left_cancel₀ (pow_ne_zero d hpos.ne') e2).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end ModelAsBlowupOfFrame

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
universe u

theorem localizationPreservesProperties_of_localizationProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hN : NormalizedBlowupProperties k) (hT : BallFamilies.TorusPresentationProperties k) (hSt : StrictlyStableIdealProperties k) (hLF : BallAppending.LocalizationProperties k) : LocalizationPreservesProperties k := by
  intro A J F' c' pp hL
  obtain ⟨-, -, -, hpull, hcod, hst, -⟩ := hLF A J F' c' hL
  have hop : F'.X ⊆ normalizedBlowup A.space J := hL.op.1
  have hJ : IsCoherentIdeal A.space J := hL.st.1.1
  have hSt2 : ∀ I, A.IsStable I → (withFrame A F' c' pp).IsStable (pullback A.space I) :=
    fun I hI' => (hst I hI'.1).2.1 hI'
  have hn : (withFrame A F' c' pp).effectiveDim = A.effectiveDim := by
    show F'.G.effectiveDimension.toNat = A.F.G.effectiveDimension.toNat
    rw [hL.G_eq]
  have hrk : (withFrame A F' c' pp).rank = A.rank := by
    show F'.G.rank = A.F.G.rank
    rw [hL.G_eq]
  refine ⟨fun m s hm hs => ⟨fun w hw => hcod m hm w hw, ?_⟩, hSt2, ?_,
    fun R hR => hL.π_eq R hR, ?_, ?_, ?_⟩
  · intro B hB'
    apply hs B
    rw [hn, hrk] at hB'
    exact hB'
  · intro I hI'
    refine ⟨hSt2 I hI'.1, fun R hR => ?_⟩
    obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hop hR)
    obtain ⟨g, hg⟩ := hI'.2 R₁ hR₁
    exact ⟨g, by rw [hI.pull_at A.F.var hR₁ hRl hd, hg, spanIn_spanIn_of_le hd.1]⟩
  · intro I' R hR _
    obtain ⟨hRl, z, hz, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
    exact (hpull R hRl ⟨z, hz, hd⟩).1
  · intro ξ hξ hξ' hs
    refine (hSt (withFrame A F' c' pp)).2.2.2.2.2.2.1 ξ hξ' fun p hp => ?_
    rcases hp with rfl | ⟨m', hm', hp⟩
    · have h1 : IsTorusPresentation A.F.G c'.tor := hL.G_eq ▸ c'.isTor
      have htor : c'.tor = A.c.tor := hT.congr h1 A.c.isTor
      rw [htor, ← cl_self_eq_nonUnits]
      exact hs ξ hξ A.c.tor (Or.inl rfl)
    · obtain ⟨m, hm, hmm⟩ := exists_of_forall₂_of_mem_right hL.lifts m' hm'
      rw [← cl_self_eq_nonUnits]
      exact hs ξ hξ p (Or.inr ⟨m, hm, hmm ξ hξ' ▸ hp⟩)
  · intro N E φ hPS hiso
    have hφ : IsCoherentIdeal A.space φ := hPS.phi.1.1
    have hE : ∀ l, IsCoherentIdeal A.space (E l) := fun l => (hPS.st l).1.1
    have hbk : ∀ {R}, R ∈ F'.X → (1 : A.K) ∈ pullback A.space φ R → R ∈ A.space ∧ (1 : A.K) ∈ φ R :=
      fun hR h1 => mem_space_and_one_mem_of_one_mem_pullback hB hV hI hN A hop hJ hφ hiso hR h1
    refine ⟨⟨hSt2 φ hPS.phi, fun l => hSt2 _ (hPS.st l), fun R hR h1 => ?_⟩,
      fun R hR => ⟨fun h1 => hbk hR h1, fun h => one_mem_pullback_of_one_mem hI A hφ h.1 h.2⟩, fun ξ r => ⟨?_, ?_⟩⟩
    · obtain ⟨hRX, h1'⟩ := hbk hR h1
      obtain ⟨C, α, hC, hEα, hEl⟩ := hPS.loc R hRX h1'
      change ∃ (C : LogCoordinates R (F'.π R)) (α : Fin C.r ↪ Fin N), IsSimpleNormalCrossings C ∧
        (∀ i, pullback A.space (E (α i)) R = spanIn R {(C.e i : A.K)}) ∧
        ∀ l, l ∉ Set.range α → (1 : A.K) ∈ pullback A.space (E l) R
      rw [boundaryIdeal_eq_of_isLocalization hI A hL hR hRX]
      exact ⟨C, α, hC, fun i => by rw [hI.pull_self A.F.var (hE _) hRX]; exact hEα i,
        fun l hl => one_mem_pullback_of_one_mem hI A (hE l) hRX (hEl l hl)⟩
    · rintro ⟨hξ, h1, hC⟩
      obtain ⟨hξX, h1'⟩ := hbk hξ h1
      refine ⟨hξ, hξX, h1', ?_⟩
      change ∃ C : LogCoordinates ξ (F'.π ξ), IsSimpleNormalCrossings C ∧ C.c = 0 ∧ C.r = r at hC
      rw [boundaryIdeal_eq_of_isLocalization hI A hL hξ hξX] at hC
      exact hC
    · rintro ⟨hξF, hξX, h1, hC⟩
      refine ⟨hξF, one_mem_pullback_of_one_mem hI A hφ hξX h1, ?_⟩
      change ∃ C : LogCoordinates ξ (F'.π ξ), IsSimpleNormalCrossings C ∧ C.c = 0 ∧ C.r = r
      rw [boundaryIdeal_eq_of_isLocalization hI A hL hξF hξX]
      exact hC

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
