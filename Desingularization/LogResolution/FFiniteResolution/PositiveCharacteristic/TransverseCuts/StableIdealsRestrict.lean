module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.PresentationsAtPoint

@[expose] public section

section StableRestrictedIdeals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace StableIdealsRestrict

theorem spanIn_idem {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    spanIn R (spanIn R S) = spanIn R S := by
  simp [spanIn]

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStableIdeal_restrictIdeal (hR : ClosureNormalizationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hTor : TorusPresentationProperties k)
    (hK : PreservationProperties k) (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K) (hres : IsRestrictionToClosure A.F F' A.c c' ρ φ) (hφ : A.IsStable φ)
    (σ : IdealSheaf k A.K) (hσ : A.IsStable σ) (hφσ : ∀ R ∈ A.space, φ R ⊆ radicalIn R (σ R)) :
    c'.IsStableIdeal F'.X (restrictIdeal A.space ρ σ) := by
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨-, -, -, hRc, hRf, -⟩ := hR A.space ξ ρ hXv hres.mem hres.res
  have hbel : ∀ R' ∈ F'.X, ∃ R, LiesOverInClosure A.space ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hBel, -⟩ := hR'
    exact ⟨R, hBel⟩
  have hform : ∀ J R' R, R' ∈ F'.X → LiesOverInClosure A.space ρ R' R → restrictIdeal A.space ρ J R' = spanIn R' (residueImageSet ρ (J R)) :=
    fun J R' R hR' hb => hRf J R' R (isLocalSubalgebra_of_mem hB hV F'.var hR') hb
  have hIdl : IsCoherentIdeal F'.X (restrictIdeal A.space ρ σ) := by
    apply hI.loc
    intro R' hR'
    have hR'r : R' ∈ restrictSpace A.space ρ := hres.X_eq ▸ hR'
    obtain ⟨R, hBel, -⟩ := id hR'r
    obtain ⟨hRX, hRξ, hdom⟩ := hBel
    obtain ⟨O, hO, hRO, hOX⟩ := hV.pt hXv hRX
    have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
    obtain ⟨-, hNch, hNiff, hNgen⟩ := hRc O hO hOX (hOR.trans hRξ)
    obtain ⟨S, -, hSO, -, hSgen⟩ := hσ.1.1 O hO hOX
    obtain ⟨Sφ, -, hSφO, -, hSφgen⟩ := hφ.1.1 O hO hOX
    have hR'N : R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)) := (hNiff R').2 ⟨hR'r, R, hRO, ⟨hRX, hRξ, hdom⟩⟩
    refine ⟨_, residueImageSet ρ S, hNch, hR'N, hNgen σ S ⟨hSO, hSgen⟩, ?_⟩
    by_contra hall
    push Not at hall
    have hNX : spec (GlobalPresentations.normalization (residueImage ρ O)) ⊆ F'.X := by
      rw [hres.X_eq]; exact fun R'' h => ((hNiff R'').1 h).1
    obtain ⟨S', -, -, ⟨f', hf'S, hf'0⟩, hS'gen⟩ := F'.idl _ hNch hNX
    have hf'π : f' ∈ F'.π R' := by rw [hS'gen R' hR'N]; exact Submodule.subset_span hf'S
    rw [hres.π_eq R' hR', (hNgen φ Sφ ⟨hSφO, hSφgen⟩).2 R' hR'N] at hf'π
    have hz : ∀ z ∈ residueImageSet ρ Sφ, z = 0 := by
      rintro z ⟨s, hs, rfl⟩
      have hsφ : (s : A.K) ∈ φ R := by rw [hSφgen R hRO]; exact Submodule.subset_span hs
      obtain ⟨-, n, hn⟩ := hφσ R hRX hsφ
      rw [hSgen R hRO, spanIn_idem] at hn
      obtain ⟨hx, hx'⟩ := span_le_preimageSubmodule ρ hRξ hdom.1 (hSO.trans hOR) hn
      rw [Submodule.span_eq_bot.2 hall, Submodule.mem_bot] at hx'
      have he : (⟨(s : A.K) ^ n, hx⟩ : ξ) = s ^ n := Subtype.ext (by simp)
      rw [he, map_pow] at hx'
      exact (pow_eq_zero_iff'.1 hx').1
    have hf'm : f' ∈ Submodule.span R' (residueImageSet ρ Sφ) := hf'π
    rw [Submodule.span_eq_bot.2 hz, Submodule.mem_bot] at hf'm
    exact hf'0 hf'm
  have hInv : F'.G.IsHomogeneousIdeal F'.X (restrictIdeal A.space ρ σ) := by
    refine (hTor.invIdl_iff c'.isTor F'.inv hIdl).2 fun R' hR' => ?_
    obtain ⟨R, hBel⟩ := hbel R' hR'
    rw [hform σ R' R hR' hBel]
    have hkR' : Preserves c'.tor.τ (R' : Set K') := hTor.keeps_sp c'.isTor F'.inv R' hR'
    have hkσ : Preserves A.c.tor.τ (σ R) := (hTor.invIdl_iff A.c.isTor A.F.inv hσ.1.1).1 hσ.1.2.1 R hBel.1
    intro f hf
    refine hK.kspan c'.tor.τ hkR' ?_ f hf
    rintro z ⟨g, hg, rfl⟩ d
    obtain ⟨hN, -, -, hc⟩ := hres.tor
    obtain ⟨hgξ, heq⟩ := hc g d
    rw [heq]
    exact Submodule.subset_span ⟨⟨_, hgξ⟩, hkσ g hg _, rfl⟩
  have hCos : IsCosupportedIn F'.X (restrictIdeal A.space ρ σ) (pullback F'.X F'.π) := by
    intro R' hR'
    rw [hI.pull_self F'.var F'.idl hR', hres.π_eq R' hR']
    obtain ⟨R, hBel⟩ := hbel R' hR'
    rw [hform φ R' R hR' hBel, hform σ R' R hR' hBel]
    apply spanIn_subset_radicalIn
    rintro z ⟨f, hf, rfl⟩
    obtain ⟨hfR, n, hn⟩ := hφσ R hBel.1 hf
    have hσsub := subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hσ.1.1 hBel.1
    rw [hσsub.2] at hn
    refine ⟨hBel.2.2.1 (residue_mem_residueImage ρ hfR), n, ?_⟩
    rw [spanIn_idem]
    have hn' : (f : A.K) ^ n ∈ Submodule.span R (σ R) := Submodule.subset_span hn
    obtain ⟨hx, hx'⟩ := span_le_preimageSubmodule ρ hBel.2.1 hBel.2.2.1 hσsub.1 hn'
    have he : (⟨(f : A.K) ^ n, hx⟩ : ξ) = f ^ n := Subtype.ext (by simp)
    rw [he, map_pow] at hx'
    exact hx'
  have hFam : ∀ m' ∈ c'.M, m'.StabilizesIdeal F'.X (restrictIdeal A.space ρ σ) := by
    intro m' hm' R' hR' p' hp' f hf
    obtain ⟨m, hm, hrel⟩ := forall₂_exists_of_mem_right hres.lifts hm'
    obtain ⟨R, hBel⟩ := hbel R' hR'
    obtain ⟨p, hp, hind⟩ := (hrel R' hR' R hBel).1 p' hp'
    have hkR' := preserves_of_mem_presentationsAt hB hV hK F'.var m' hR' hp'
    rw [hform σ R' R hR' hBel] at hf ⊢
    have e1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (spanIn R' (residueImageSet ρ (σ R))) = spanIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (residueImageSet ρ (σ R))) := by
      rw [hIc.span.2.1, hIc.span.1]
    rw [e1]
    refine hK.kspan p'.τ hkR' ?_ f hf
    rintro z ⟨g, hg, rfl⟩ d
    obtain ⟨hN, -, -, hc⟩ := hind
    obtain ⟨hgξ, heq⟩ := hc g d
    rw [heq]
    have hσsub := subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hσ.1.1 hBel.1
    have hicl := hσ.2 m hm R hBel.1 p hp g hg (Finsupp.equivMapDomain (finCongr hN) d)
    exact Submodule.subset_span (residue_mem_integralClosureIdeal ρ hBel.2.1 hBel.2.2.1 hσsub.1 hgξ hicl)
  exact ⟨⟨hIdl, hInv, hCos⟩, hFam⟩

end StableIdealsRestrict
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StableRestrictedIdeals

section StablePreimageOfIntegralClosure

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace StableIdealsRestrict
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_preimageIdeal_integralClosureIdeal (hR : ClosureNormalizationProperties k) (hT : StrictlyStableIdealProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hTor : TorusPresentationProperties k) (hK : PreservationProperties k) (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j)
    (c' : PresentationChain F' F'.X) (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K) (hres : IsRestrictionToClosure A.F F' A.c c' ρ φ)
    (hφ : A.IsStable φ) (J' : IdealSheaf k K') (hJ' : c'.IsStableIdeal F'.X J') :
    A.IsStable (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) ∧ IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) ∧
      ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R ∧ φ R ⊆ radicalIn R (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R) := by
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨-, -, -, -, hRf, hRq⟩ := hR A.space ξ ρ hXv hres.mem hres.res
  have hform : ∀ J R' R, R' ∈ F'.X → LiesOverInClosure A.space ρ R' R → restrictIdeal A.space ρ J R' = spanIn R' (residueImageSet ρ (J R)) :=
    fun J R' R hR' hb => hRf J R' R (isLocalSubalgebra_of_mem hB hV F'.var hR') hb
  have hJ'idl : IsCoherentIdeal F'.X J' := hJ'.1.1
  have hPidl : IsCoherentIdeal A.space (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) :=
    (hRq (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') (by rw [← hres.X_eq]; exact hIc.idl hJ'idl)).1
  obtain ⟨M, hM⟩ : ∃ M, ∀ R' ∈ F'.X, powIdeal F'.π M R' ⊆ J' R' := by
    have hcos : IsCosupportedIn F'.X J' F'.π := fun R' hR' => by
      have := hJ'.1.2.2 R' hR'
      rwa [hI.pull_self F'.var F'.idl hR'] at this
    obtain ⟨M₀, h⟩ := hI.pow_le F'.var hJ'idl F'.idl hcos
    exact ⟨M₀, h M₀ le_rfl⟩
  have hJicl : ∀ R' : Subalgebra k K', J' R' ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R') :=
    fun R' x hx => hIc.span.2.2.1 (Submodule.subset_span hx)
  have hφP : ∀ R ∈ A.space, ∀ f ∈ φ R, f ^ M ∈ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R := by
    intro R hRX f hf
    have hfR : f ∈ R := (subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hφ.1.1 hRX).1 hf
    refine ⟨R.pow_mem hfR M, fun h R' hR' hBel => ?_⟩
    have hR'F : R' ∈ F'.X := hres.X_eq ▸ hR'
    have hfξ : f ∈ ξ := hBel.2.1 hfR
    have he : (⟨f ^ M, h⟩ : ξ) = ⟨f, hfξ⟩ ^ M := Subtype.ext (by simp)
    rw [he, map_pow]
    refine hJicl R' (hM R' hR'F (Submodule.pow_mem_pow _ (Submodule.subset_span ?_) M))
    rw [hres.π_eq R' hR'F, hform φ R' R hR'F hBel]
    exact Submodule.subset_span ⟨⟨f, hfξ⟩, hf, rfl⟩
  have hφrad : ∀ R ∈ A.space, φ R ⊆ radicalIn R (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R) := fun R hRX f hf =>
    ⟨(subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hφ.1.1 hRX).1 hf, M, Submodule.subset_span (hφP R hRX f hf)⟩
  have hclP : ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R := by
    rintro R hRX f ⟨hfR, hfn⟩
    refine ⟨hfR, fun h R' hR' hBel => ?_⟩
    have hz : ρ ⟨f, h⟩ = 0 := (hres.res.2 ⟨f, h⟩).2 (hfn hBel.2.1).2
    rw [hz]
    exact zero_mem_integralClosureIdeal _ _
  have hCos : IsCosupportedIn A.space (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) A.F.π := by
    intro R hRX g hg
    have hg' : g ∈ pullback A.space A.F.π R := by rw [hI.pull_self hXv A.F.idl hRX]; exact hg
    obtain ⟨hgR, n, hn⟩ := hφ.1.2.2 R hRX hg'
    rw [(subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hφ.1.1 hRX).2] at hn
    refine ⟨hgR, n * M, Submodule.subset_span ?_⟩
    rw [pow_mul]
    exact hφP R hRX _ hn
  have hSSt : IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) := by
    intro R hRX p hp f hf e
    obtain ⟨hfR, hfP⟩ := hf
    have hkR : Preserves p.τ (R : Set A.K) := by
      rcases hp with rfl | ⟨m, hm, hpm⟩
      · exact hTor.keeps_sp A.c.isTor A.F.inv R hRX
      · exact preserves_of_mem_presentationsAt hB hV hK hXv m hRX hpm
    refine ⟨hkR f hfR e, fun h R' hR' hBel => ?_⟩
    have hR'F : R' ∈ F'.X := hres.X_eq ▸ hR'
    have hfξ : f ∈ ξ := hBel.2.1 hfR
    have hkicl : ∀ p' : LocalPresentation k K', Preserves p'.τ (R' : Set K') → (∀ g ∈ J' R', HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R')) (p'.τ g)) →
        Preserves p'.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R')) := by
      intro p' hk hg
      obtain ⟨O', hO', hR'O', -⟩ := hV.pt F'.var hR'F
      obtain ⟨-, hnorm, -, hnoeth, -⟩ := hB.pt ⟨O', hO', hR'O'⟩
      exact hK.kicl p'.τ hnoeth hnorm hk (subset_and_spanIn_eq_of_isCoherentIdeal hV hI F'.var hJ'idl hR'F).1 hg
    obtain ⟨p', hind, hkeep⟩ : ∃ p' : LocalPresentation k K', InducesPresentation ξ ρ p p' ∧ Preserves p'.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R')) := by
      rcases hp with rfl | ⟨m, hm, hpm⟩
      · refine ⟨c'.tor, hres.tor, hkicl _ (hTor.keeps_sp c'.isTor F'.inv R' hR'F) fun g hg d => hJicl R' ?_⟩
        exact (hTor.invIdl_iff c'.isTor F'.inv hJ'idl).1 hJ'.1.2.1 R' hR'F g hg d
      · obtain ⟨m', hm', hrel⟩ := forall₂_exists_of_mem_left hres.lifts hm
        obtain ⟨p', hp', hind⟩ := (hrel R' hR'F R hBel).2 p hpm
        exact ⟨p', hind, hkicl _ (preserves_of_mem_presentationsAt hB hV hK F'.var m' hR'F hp') (hJ'.2 m' hm' R' hR'F p' hp')⟩
    obtain ⟨d, hcξ, hd⟩ := exists_coeff_induced_eq_residue hind ⟨f, hfξ⟩ e
    have h1 : ρ ⟨coeff e (p.τ f), h⟩ = coeff d (p'.τ (ρ ⟨f, hfξ⟩)) := hd.symm
    rw [h1]
    exact hkeep _ (hfP hfξ R' hR' hBel) d
  obtain ⟨hT1, -⟩ := hT A
  exact ⟨hT1 _ hPidl hCos hSSt, hSSt, fun R hRX => ⟨hclP R hRX, hφrad R hRX⟩⟩

end StableIdealsRestrict
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StablePreimageOfIntegralClosure

section StableIdealsRestrict

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem stableIdealsRestrict_of_properties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hR : ClosureNormalizationProperties k) (hT : StrictlyStableIdealProperties k) (hB : SubalgebraSpecProperties k)
    (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hTor : TorusPresentationProperties k) (hK : PreservationProperties k) : StableIdealsRestrict k := by
  intro A K' _ _ F' c' ξ ρ φ hres hφ _
  refine ⟨?_, ?_⟩
  · intro σ hσ hφσ
    exact StableIdealsRestrict.isStableIdeal_restrictIdeal hR hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ σ hσ hφσ
  · intro J' hJ'
    exact StableIdealsRestrict.isStable_preimageIdeal_integralClosureIdeal hR hT hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ J' hJ'

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StableIdealsRestrict
