module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GenericTranslatesInBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NonUnits

@[expose] public section

section CenterDescentAtGaussPoints

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem radicalIn_eq_nonUnitsIn (hB : SubalgebraSpecProperties k) {δ : Subalgebra k K} [IsDiscreteValuationRing δ] (hδ : IsLocalSubalgebra δ)
    {πz πδ : Set K} (hπδ : πδ = spanIn δ πz) (hsub : πz ⊆ nonUnitsIn δ) {h : K} (hh : h ∈ πz) (h0 : h ≠ 0) :
    radicalIn δ πδ = nonUnitsIn δ := by
  ext x
  constructor
  · rintro ⟨hx, n, hn⟩
    rw [hπδ, spanIn_idem] at hn
    have h1 : spanIn δ πz ⊆ nonUnitsIn δ := by
      rw [← hB.nonU_add hδ]; exact spanIn_mono hsub
    exact mem_nonUnitsIn_of_not_isUnitIn_pow hx (h1 hn).2
  · intro hx
    obtain ⟨n, a, ha, e⟩ := exists_pow_eq_mul_of_mem_nonUnitsIn hB (hsub hh).1 h0 hx
    refine ⟨hx.1, n, ?_⟩
    rw [e]
    exact mul_mem_spanIn ha (subset_spanIn _ _ (by rw [hπδ]; exact subset_spanIn _ _ hh))

theorem center_properties_descend_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) {W : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W) (ho : IsOpenIn V W)
    (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra k K} (hz : z ∈ V)
    (hξ : ξ ∈ V) (hw : w.HasCenterOn z) (hη : η.HasCenterOn ξ) :
    ξ ∈ spec z ∧
    (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z) ∧
    (∀ m ∈ monomials (pullback F.X F.π) ξ, ∃ m' ∈ monomials (pullback F.X F.π) z, IsUnitIn ξ (m / m')) ∧
    (∀ f ∈ ξ, ∀ g ∈ monomials (pullback F.X F.π) z, g * f ∈ z → f ∈ z) ∧
    (∀ J, IsStrictlyStable c V J → IsPrincipalAt J ξ → IsPrincipalAt J z) ∧
    ∀ J, IsStable c V J → (1 : K) ∈ J ξ → (1 : K) ∈ J z := by
  have hMv := hM.var hW
  have hWv := hMv.1
  have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV hWv ho hz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨-, hgen⟩ := isGenericTranslate_wordExpansion_of_isGaussPoint hB hV hA hG hC hP c hVv hI hg hz hξ hw hη hl
  obtain ⟨τ, hτ, hmove⟩ := hA.word_hom l
  have hfun : (⇑τ : K → MvPowerSeries (wordExpansion l).σ K) = (wordExpansion l).τ := funext hτ
  have := (wordExpansion l).fin
  have hgenτ : IsGenericTranslate τ z ξ := by rw [hfun]; exact hgen
  have hzpt : IsPoint z := isPoint_of_mem hV hVv hz
  have hkz : Preserves τ z := by rw [hfun]; exact preserves_wordExpansion_of_isPresentationWordAt hA hC hVv hI hz hl
  have hzξ : z ≤ ξ := ((hV.gen hVv hz).1 hgen.1).2
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := hMv.2.2.2.1.1
  have hzW : z ∈ W := ho.1 hz
  have hξW : ξ ∈ W := ho.1 hξ
  obtain ⟨hπz, -, T, -, ⟨h0, hh0T, hh0ne⟩, hπT⟩ := hId.at_pt (isOpenIn_self hV hWv) hπW hzW
  have hh0 : h0 ∈ pullback F.X F.π z := by rw [hπT]; exact subset_spanIn _ _ hh0T
  have hπξ : pullback F.X F.π ξ = spanIn ξ (pullback F.X F.π z) := hId.gen hWv hπW hzW hξW hzξ
  have hpiC := hC.pi c hW ho hI
  have hkrad : ∀ p ∈ l, Preserves p.τ (radicalIn z (pullback F.X F.π z)) := fun p hp =>
    hKp.krad p.τ (hC.mapsCoeffsInto_of_isMember c hVv hI hz (isMember_of_isPresentationWordAt hl p hp)).1 hπz
      ((hpiC.2 z hz p (isMember_of_isPresentationWordAt hl p hp)).1)
  have hrad0 : (0 : K) ∈ radicalIn z (pullback F.X F.π z) :=
    ⟨z.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hcoef : ∀ f ∈ pullback F.X F.π z, HasCoeffsIn (radicalIn z (pullback F.X F.π z)) (τ f) := fun f hf => by
    rw [hτ]
    exact hA.word_keeps l hrad0 hkrad f ⟨hπz hf, 1, by rw [pow_one]; exact subset_spanIn _ _ hf⟩
  obtain ⟨D1, -, -, D4⟩ := hGD τ z ξ (pullback F.X F.π) hmove hzpt hkz hgenτ hπz ⟨h0, hh0, hh0ne⟩ hπξ hcoef
  refine ⟨hgen.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨C⟩
    obtain ⟨c', -⟩ := D4 C
    exact ⟨c'⟩
  · rintro ⟨C, hCQ⟩
    obtain ⟨c', hr, hQ⟩ := D4 C
    refine ⟨c', fun a => ?_⟩
    rw [hQ, hCQ]
    constructor
    · intro H i
      have := H (Fin.cast hr i)
      simpa using this
    · intro H i
      exact H _
  · intro m hm
    obtain ⟨m', hm', hu, -⟩ := D1 m hm
    exact ⟨m', hm', hu⟩
  · intro f hf g hg hgf
    have hfδ : ∀ δ ∈ spec z, IsDiscreteValuationRing δ → f ∈ δ := by
      intro δ hδ hdvr
      have hzδ : z ≤ δ := (hB.spec_iff.mp hδ).2.1
      by_cases hu : IsUnitIn δ g
      · have e : f = g⁻¹ * (g * f) := by field_simp [hg.2.1]
        rw [e]
        exact δ.mul_mem hu.2.2 (hzδ hgf)
      · have hgN : g ∈ nonUnitsIn δ := ⟨hzδ hg.1, hu⟩
        have hδV : δ ∈ V := ((hV.gen hVv hz).1 hδ).1
        have hδloc : IsLocalSubalgebra δ := (hB.spec_iff.mp hδ).1
        have hsub : pullback F.X F.π z ⊆ nonUnitsIn δ := by
          intro x hx
          obtain ⟨-, n, hn⟩ := hg.2.2 hx
          obtain ⟨a, ha, e⟩ := exists_eq_mul_of_mem_spanIn_singleton hn
          exact mem_nonUnitsIn_of_not_isUnitIn_pow (hzδ (hπz hx)) (n := n) (by rw [e]; exact (mul_mem_nonUnitsIn (hzδ ha) hgN).2)
        have hπδ : pullback F.X F.π δ = spanIn δ (pullback F.X F.π z) := hId.gen hWv hπW hzW (ho.1 hδV) hzδ
        have hrad : radicalIn δ (pullback F.X F.π δ) = nonUnitsIn δ := radicalIn_eq_nonUnitsIn hB hδloc hπδ hsub hh0 hh0ne
        have hinv : IsInvariantPoint c δ := hS.minimal c hVv hI hpiC.1 hδV hrad
        have hkS : Preserves (wordExpansion l).τ (nonUnitsIn δ ∩ (z : Set K)) :=
          hA.word_keeps l ⟨⟨δ.zero_mem, fun h => h.2.1 rfl⟩, z.zero_mem⟩ (fun p hp => by
            have hm := isMember_of_isPresentationWordAt hl p hp
            have hkz' := (hC.mapsCoeffsInto_of_isMember c hVv hI hz hm).1
            have hkd := hinv p (hS.mem_up c hVv hz hδloc hzδ hm)
            intro f hf d
            exact ⟨hkd f hf.1 d, hkz' f hf.2 d⟩)
        have hnot : ∀ b ∈ nonUnitsIn δ ∩ (z : Set K), ¬ IsUnitIn ξ b := by
          intro b hb hbu
          obtain ⟨d, hd⟩ := (hgen.2 b hb.2).1 hbu
          exact (hkS b hb d).1.2 (isUnitIn_mono hzδ hd)
        have hξδ : ξ ≤ δ := by
          intro x hx
          obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.mp hgen.1).2.2 x hx
          have hbδ : IsUnitIn δ b := by
            by_contra hn
            exact hnot b ⟨⟨hzδ hb, hn⟩, hb⟩ hbu
          rw [div_eq_mul_inv]
          exact δ.mul_mem (hzδ ha) hbδ.2.2
        exact hξδ hf
    exact (hKr.mem hzpt).2 hfδ
  · intro J hJ hpr
    obtain ⟨g, hg⟩ := hpr
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ.1 hz
    have hkJ : Preserves τ (J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hJspan]; exact Submodule.zero_mem _)
        (fun p hp => hJ.2 z hz p (isMember_of_isPresentationWordAt hl p hp))
    have hJξ : spanIn ξ (J z) = spanIn ξ {g} := by rw [← hId.gen hVv hJ.1 hz hξ hzξ, hg]
    obtain ⟨g', -, hg'⟩ := hKp.exists_eq_span_singleton_of_isGenericTranslate τ hmove hzpt hkz hgenτ hJz hJspan hkJ hJξ
    exact ⟨g', hg'⟩
  · intro J hJ h1
    have hEqv : IsEquivariant c V := (hC.isEquivariant_and_blowup_of_isStable c hVv hI hJ).1
    have hsi := (hS.icl_rad c hVv hI hEqv hJ).1
    obtain ⟨hIz, hIspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hsi.1 hz
    obtain ⟨hJz, hJspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ.1 hz
    have hkI : Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z) := by
      rw [hfun]
      exact hA.word_keeps l (by rw [← hIspan]; exact Submodule.zero_mem _)
        (fun p hp => hsi.2 z hz p (isMember_of_isPresentationWordAt hl p hp))
    have hJI : J z ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z := fun x hx => (hIc.span (R := z) (I := J z)).2.2.1 (subset_spanIn _ _ hx)
    have hsp : spanIn ξ (z : Set K) ⊆ spanIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z) := by
      have h1' : (1 : K) ∈ spanIn ξ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J z) := by
        rw [hId.gen hVv hJ.1 hz hξ hzξ] at h1
        exact spanIn_mono hJI h1
      intro y hy
      have hyξ : y ∈ ξ := spanIn_subset_self_of_subset (fun x hx => hzξ hx) hy
      have := mul_mem_spanIn hyξ h1'
      rwa [mul_one] at this
    have hzI := hKp.ff τ hmove hzpt hkz hgenτ hIz subset_rfl hIspan (spanIn_self z) hkI hkz hsp
    have h1I : (1 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (J z) := hzI z.one_mem
    obtain ⟨-, n, hn⟩ := hIc.sub (R := z) (I := J z) (hB.pt hzpt).2.1 hJz h1I
    rw [one_pow, hJspan] at hn
    exact hn

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters

end CenterDescentAtGaussPoints

section IdealNormsAtCenters

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem spanIn_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) (T : Set K) : spanIn ξ (spanIn R T) = spanIn ξ T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le h)
  · exact spanIn_mono (subset_spanIn R T)

theorem exists_finite_generators_of_isCoherentIdeal (hV : VarietyProperties k) (hId : IdealSheafProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T ∧ J R ⊆ R ∧
      spanIn R (J R) = J R := by
  obtain ⟨hsub, hspan, T, hT, ⟨f, hf, -⟩, hJT⟩ := hId.at_pt (isOpenIn_self hV hVv) hJ hR
  refine ⟨T, hT, ⟨f, hf⟩, fun x hx => hsub (by rw [hJT]; exact subset_spanIn R T hx), hJT, hsub, hspan⟩

theorem exists_center_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    (hVv : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenterOn R ∧ ∃ l, c.IsPresentationWordAt R l ∧ Preserves (wordExpansion l).τ R ∧ ∃ ξ ∈ V, η.HasCenterOn ξ ∧ R ≤ ξ ∧
      ∀ f ∈ R, η.v f = gaussNorm w.v ((wordExpansion l).τ f) := by
  obtain ⟨R, hRV, hwR, hRη, -, l, hl, hf⟩ := hg
  have hK := preserves_wordExpansion_of_isPresentationWordAt hA hC hVv hI hRV hl
  have h1 : ∀ f ∈ R, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR) (hK f hf')).2.1
  obtain ⟨ξ, hξ, hηξ⟩ := hP.cen_ex hRη h1
  obtain ⟨hξV, hRξ⟩ := (hV.gen hVv hRV).1 hξ
  exact ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩

theorem exists_idealNorm_eq_of_le_center (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hP : ValuativePointProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    {R ξ : Subalgebra k K} (hR : R ∈ V) (hξ : ξ ∈ V) (hRξ : R ≤ ξ) {η : SeminormPoint k K} (hη : η.HasCenterOn ξ) :
    (∃ g ∈ J R, idealNorm V J η = η.v g) ∧ ∀ f ∈ J R, η.v f ≤ idealNorm V J η := by
  obtain ⟨T, hT, hTne, hTR, hJT, hJR, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hJ hR
  have hJξ : J ξ = spanIn ξ T := by rw [hId.gen hVv hJ hR hξ hRξ, hJT, spanIn_spanIn_of_le hRξ]
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hξ hη hT hTne (fun x hx => hRξ (hTR hx)) hJξ
  refine ⟨⟨g, by rw [hJT]; exact subset_spanIn R T hgT, hg⟩, fun f hf => hle f ?_⟩
  rw [hId.gen hVv hJ hR hξ hRξ]
  exact subset_spanIn ξ _ hf

theorem exists_idealNorm_eq_of_hasCenter (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hP : ValuativePointProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    {R : Subalgebra k K} (hR : R ∈ V) {w : SeminormPoint k K} (hw : w.HasCenterOn R) :
    (∃ g ∈ J R, idealNorm V J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm V J w := by
  obtain ⟨T, hT, hTne, hTR, hJT, -, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hJ hR
  obtain ⟨⟨g, hgT, hg⟩, hle⟩ := hP.norm hVv hR hw hT hTne hTR hJT
  exact ⟨⟨g, by rw [hJT]; exact subset_spanIn R T hgT, hg⟩, hle⟩

theorem exists_isStrictlyStable_idealNorm_eq_of_isCosupportedIn (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hId : IdealSheafProperties k)
    (hS : StabilityProperties k) (c : PresentationChain F V) (hVv : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    (hcos : IsCosupportedIn V J (pullback F.X F.π)) :
    ∃ Jst, IsStrictlyStable c V Jst ∧ c.IsStableIdeal V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
      ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V Jst w = idealNorm V J η := by
  obtain ⟨Jst, hsi, hsub, -⟩ := hS.stab c hVv hI hJ
  have hinv := ((hS.sinv c hVv hI).mp hsi).1
  refine ⟨Jst, hsi, ⟨⟨hsi.1, hinv.2.1, fun R hR x hx => ?_⟩, hinv.2.2⟩, fun R hR => (hsub R hR).1, ?_⟩
  · obtain ⟨hxR, n, hn⟩ := hcos R hR hx
    exact ⟨hxR, n, spanIn_mono (hsub R hR).1 hn⟩
  · intro w _ η hg
    obtain ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩ := exists_center_of_isGaussPoint hA hG hC hP hV c hVv hI hg
    have hDD := (hsub R hRV).2 l hl
    obtain ⟨⟨g0, hg0, ht1⟩, hle1⟩ := exists_idealNorm_eq_of_le_center hV hId hP hVv hJ hRV hξV hRξ hηξ
    obtain ⟨⟨g1, hg1, ht2⟩, hle2⟩ := exists_idealNorm_eq_of_hasCenter hV hId hP hVv hsi.1 hRV hwR
    obtain ⟨-, -, -, -, -, hJR, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hJ hRV
    have hν := hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR
    have h1 : 0 ≤ idealNorm V J η := by rw [ht1]; exact η.nonneg _
    have h2 : 0 ≤ idealNorm V Jst w := by rw [ht2]; exact w.nonneg _
    apply le_antisymm
    · rw [ht2]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hν hK hJR h1).mp (fun f hf' => by
        rw [← hf f (hJR hf')]; exact hle1 f hf')
      rw [← hDD] at this
      exact this g1 hg1
    · rw [ht1, hf g0 (hJR hg0)]
      have := (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hν hK hJR h2).mpr (fun g hg => by rw [← hDD] at hg; exact hle2 g hg)
      exact this g0 hg0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters

end IdealNormsAtCenters

open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem idealNorm_eq_of_isStableIdeal_of_isGaussPoint (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (hId : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hS : StabilityProperties k) (c : PresentationChain F V) (hVv : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {J : IdealSheaf k K}
    (hst : c.IsStableIdeal V J) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) : idealNorm V J w = idealNorm V J η := by
  have hinv : IsStable c V J := ⟨hst.1.1, hst.1.2.1, hst.2⟩
  have hE := (hC.isEquivariant_and_blowup_of_isStable c hVv hI hinv).1
  have hsi := (hS.icl_rad c hVv hI hE hinv).1
  obtain ⟨R, hRV, hwR, l, hl, hK, ξ, hξV, hηξ, hRξ, hf⟩ := exists_center_of_isGaussPoint hA hG hC hP hV c hVv hI hg
  obtain ⟨⟨g0, hg0, ht1⟩, hle1⟩ := exists_idealNorm_eq_of_le_center hV hId hP hVv hst.1.1 hRV hξV hRξ hηξ
  obtain ⟨⟨g1, hg1, ht2⟩, hle2⟩ := exists_idealNorm_eq_of_hasCenter hV hId hP hVv hst.1.1 hRV hwR
  obtain ⟨-, -, -, -, -, hJR, -⟩ := exists_finite_generators_of_isCoherentIdeal hV hId hVv hst.1.1 hRV
  obtain ⟨hIdealSubsetRing, hIspan, -⟩ := hId.at_pt (isOpenIn_self hV hVv) hsi.1 hRV
  have hν := hG.isNonarchimedeanMulSeminorm_of_hasCenter hwR
  have hKI : Preserves (wordExpansion l).τ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R) := hA.word_keeps l (by rw [← hIspan]; exact Submodule.zero_mem _)
    (fun p hp => hsi.2 R hRV p (isMember_of_isPresentationWordAt hl p hp))
  have hJI : J R ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R := fun x hx => (hIc.span (R := R) (I := J R)).2.2.1 (subset_spanIn _ _ hx)
  have h2 : 0 ≤ idealNorm V J w := by rw [ht2]; exact w.nonneg _
  apply le_antisymm
  · rw [ht2]
    calc w.v g1 ≤ gaussNorm w.v ((wordExpansion l).τ g1) := le_gaussNorm_wordExpansion hA hG hν hK (hJR hg1)
      _ = η.v g1 := (hf g1 (hJR hg1)).symm
      _ ≤ idealNorm V J η := hle1 g1 hg1
  · rw [ht1, hf g0 (hJR hg0)]
    refine (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hν hK hJR h2).mpr (fun g hg => ?_) g0 hg0
    have hgI : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R := by
      have hc : coeffSet (wordExpansion l).τ (J R) ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R := by
        rintro x ⟨f, hf', d, rfl⟩
        exact hKI f (hJI hf') d
      have := spanIn_mono (R := R) hc (show g ∈ spanIn R (coeffSet (wordExpansion l).τ (J R)) from hg)
      rwa [hIspan] at this
    exact hIc.norm hwR (fun x hx => hwR.1 (hJR hx)) (hwR.1 (hIdealSubsetRing hgI)) hgI h2 hle2
end

variable (k : Type u) [Field k]

theorem stableIdealClosureProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hS : StabilityProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hIntegralClosureEqOfNormEq : GlobalPresentations.IntegralClosureEqOfNormEq k) :
    GlobalPresentations.StableIdealClosureProperties k := by
  intro K _ _ j F W V c hW ho hI
  have hMv := hM.var hW
  by_cases hne : V.Nonempty
  · obtain ⟨R0, hR0⟩ := hne
    have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV hMv.1 ho hR0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro J hst
      have hinv : IsStable c V J := ⟨hst.1.1, hst.1.2.1, hst.2⟩
      have hE := (hC.isEquivariant_and_blowup_of_isStable c hVv hI hinv).1
      have hsi := (hS.icl_rad c hVv hI hE hinv).1
      have h2 := (hS.sinv c hVv hI).mp hsi
      exact ⟨⟨(hM.qops hW ho hst.1 hst.1).2.2.2.1, h2.1.2.2⟩, h2.2⟩
    · intro V' J hoV' hne' hI' hQ hstr
      obtain ⟨R1, hR1⟩ := hne'
      have hV'v : IsNormalSeparatedVariety V' := hV.openVar K V' V hVv hoV' ⟨R1, hR1⟩
      have hsi' : IsStrictlyStable c V' J := (hS.sinv c hV'v hI').mpr ⟨⟨hQ.1, hQ.2.1, fun m hm R hR p hp f hf d =>
        (hIc.span (R := R) (I := J R)).2.2.1 (subset_spanIn _ _ (hstr m hm R hR p hp f hf d))⟩, hstr⟩
      exact ((hS.sinv c hVv hI).mp (hS.close c hVv hI hV'v hsi')).2
    · intro J hJ hcos
      obtain ⟨Jst, -, h⟩ := exists_isStrictlyStable_idealNorm_eq_of_isCosupportedIn hV hA hG hC hP hId hS c hVv hI hJ hcos
      exact ⟨Jst, h⟩
    · intro J hQ
      constructor
      · intro hst w _ η hg
        exact idealNorm_eq_of_isStableIdeal_of_isGaussPoint hV hA hG hC hP hId hIc hS c hVv hI hst hg
      · intro H
        obtain ⟨Jst, hsi, -, hsub, hn⟩ := exists_isStrictlyStable_idealNorm_eq_of_isCosupportedIn hV hA hG hC hP hId hS c hVv hI hQ.1 hQ.2.2
        have hnorm : ∀ w ∈ F.tube V, idealNorm V Jst w = idealNorm V J w := fun w hw => by
          obtain ⟨η, hη, -⟩ := (hGaussPointExistsUnique K j F W V c hW ho hI w hw).1
          rw [hn w hw η hη, H w hw η hη]
        have hicl := (hIntegralClosureEqOfNormEq K j F W V Jst J hW ho hsi.1 hQ.1 hnorm).1
        refine ⟨hQ, fun m hm R hR p hp f hf d => ?_⟩
        have hmem : IsMember c R p := Or.inr ⟨m, hm, hp⟩
        have h1 := hsi.2 R hR p hmem f (hsub R hR hf) d
        rw [← hicl R hR]
        exact (hIc.span (R := R) (I := Jst R)).2.2.1 (subset_spanIn _ _ h1)
  · have hV0 : ∀ R, R ∉ V := fun R hR => hne ⟨R, hR⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro J hst
      exact ⟨⟨(hM.qops hW ho hst.1 hst.1).2.2.2.1, fun m _ R hR => absurd hR (hV0 R)⟩,
        fun m _ R hR => absurd hR (hV0 R)⟩
    · intro V' J hoV' hne'
      obtain ⟨R1, hR1⟩ := hne'
      exact absurd (hoV'.1 hR1) (hV0 R1)
    · intro J hJ hcos
      refine ⟨J, ⟨⟨hJ, fun A hA _ hsp => absurd (hsp (hB.top hA.2.1)) (hV0 _), hcos⟩,
        fun m _ R hR => absurd hR (hV0 R)⟩, fun R hR => absurd hR (hV0 R), ?_⟩
      rintro w ⟨-, -, R, hR, -⟩
      exact absurd hR (hV0 R)
    · intro J hQ
      refine ⟨fun _ w hw => ?_, fun _ => ⟨hQ, fun m _ R hR => absurd hR (hV0 R)⟩⟩
      obtain ⟨-, -, R, hR, -⟩ := hw
      exact absurd hR (hV0 R)

theorem gaussPointSeparation (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hIntegralClosureEqOfNormEq : GlobalPresentations.IntegralClosureEqOfNormEq k) (hSep : IdealNormsSeparateTube k) : GlobalPresentations.GaussPointSeparation k := by
  intro K _ _ j F W V c hW ho hI w hw η hg
  have hStableIdealClosure := stableIdealClosureProperties k hB hV hA hG hC hP hM hId hIc hS hGaussPointExistsUnique hIntegralClosureEqOfNormEq K j F W V c hW ho hI
  refine ⟨fun w' hw' => ⟨fun hg' J hJ => ?_, fun H => ?_⟩, fun z hz ξ hξ hwz hηξ => ?_⟩
  · rw [(hStableIdealClosure.2.2.2 J hJ.1).mp hJ w' hw'.2 η hg', (hStableIdealClosure.2.2.2 J hJ.1).mp hJ w hw.2 η hg]
  · obtain ⟨⟨η', hη', -⟩, -⟩ := hGaussPointExistsUnique K j F W V c hW ho hI w' hw'.2
    have hηt := (hGaussPointExistsUnique K j F W V c hW ho hI w hw.2).2 η hg
    have hη't := (hGaussPointExistsUnique K j F W V c hW ho hI w' hw'.2).2 η' hη'
    have hlt : idealNorm F.X F.π η < 1 := by
      rw [hηt.2.1, hw.1.2]; have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      simpa using h
    have e : η = η' := hSep hW ho hηt.1 hη't.1 hlt (fun J hJ hcos => by
      obtain ⟨Jst, hst, -, hn⟩ := hStableIdealClosure.2.2.1 J hJ hcos
      calc idealNorm V J η = idealNorm V Jst w := (hn w hw.2 η hg).symm
        _ = idealNorm V Jst w' := (H Jst hst).symm
        _ = idealNorm V J η' := hn w' hw'.2 η' hη')
    rw [e]
    exact hη'
  · have hVv : IsNormalSeparatedVariety V := isNormalSeparatedVariety_of_isOpenIn hV (hM.var hW).1 ho hz
    obtain ⟨h1, h2, h3, -⟩ := center_properties_descend_of_isGaussPoint hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD c hW ho hI hg hz hξ hwz hηξ
    exact ⟨((hV.gen hVv hz).1 h1).2, h2, h3⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
