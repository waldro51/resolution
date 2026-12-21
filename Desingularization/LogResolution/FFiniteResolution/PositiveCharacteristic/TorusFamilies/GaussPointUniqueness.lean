module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

section GaussNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Algebra.smul_def]
    exact R.mul_mem r.2 hy

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S :=
  fun _ h => Submodule.subset_span h

theorem coeffSpan_subset {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K} (hK : Preserves τ R) (hI : I ⊆ R) :
    coeffSpan R τ I ⊆ R := by
  apply spanIn_subset
  rintro g ⟨f, hf, d, rfl⟩
  exact hK f (hI hf) d

theorem gaussNorm_le {σ : Type} {ν : K → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, ν (coeff d F) ≤ t) : gaussNorm ν F ≤ t :=
  ciSup_le h

theorem gaussNorm_congr {σ : Type} {ν ν' : K → ℝ} {F : MvPowerSeries σ K} (h : ∀ d, ν (coeff d F) = ν' (coeff d F)) :
    gaussNorm ν F = gaussNorm ν' F := by
  unfold gaussNorm
  congr 1
  funext d
  exact h d
end

variable {k : Type u} [Field k]

theorem apply_constantCoeff_le_gaussNorm (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}
    {F : MvPowerSeries σ K} (hS : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) : ν (constantCoeff F) ≤ gaussNorm ν F := by
  have := (hG.le_gaussNorm hS hF).1 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem gaussNorm_nonneg (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}
    {F : MvPowerSeries σ K} (hS : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) : 0 ≤ gaussNorm ν F := (hG.le_gaussNorm hS hF).2.2

theorem gaussNorm_le_of_coeffSpan_subset (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K}
    {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {τ' : K → MvPowerSeries σ' K} {f : K} (hS : IsNonarchimedeanMulSeminorm R ν)
    (hK : Preserves τ R) (hK' : Preserves τ' R) (hf : f ∈ R) (hsub : coeffSpan R τ' {f} ⊆ coeffSpan R τ {f}) :
    gaussNorm ν (τ' f) ≤ gaussNorm ν (τ f) := by
  have ht := gaussNorm_nonneg hG hS (hK f hf)
  have hI : ({f} : Set K) ⊆ R := Set.singleton_subset_iff.mpr hf
  have h1 := (hG.gaussNorm_le_iff_coeffSpan_le τ hS hK hI ht).mp (by intro g hg; rw [Set.mem_singleton_iff.mp hg])
  exact (hG.gaussNorm_le_iff_coeffSpan_le τ' hS hK' hI ht).mpr (fun g hg => h1 g (hsub hg)) f rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints

end GaussNorm

section GaussNormOfWordExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem isPoint_of_mem (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} {R : Subalgebra k K}
    (hVv : IsNormalSeparatedVariety V) (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, h1, h2, _⟩ := hV.pt hVv hR
  exact ⟨A, h1, h2⟩

theorem isNoetherianRing_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} {R : Subalgebra k K}
    (hVv : IsNormalSeparatedVariety V) (hR : R ∈ V) : IsNoetherianRing R := (hB.pt (isPoint_of_mem hV hVv hR)).2.2.2.1

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem preserves_wordExpansion_and_forall_mem (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {l : List (LocalPresentation k K)}
    (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hl : c.IsPresentationWordAt z l) :
    (∀ p ∈ l, Preserves p.τ z ∧ p.T ∈ z ∧ p.IsGroupLaw) ∧ Preserves (wordExpansion l).τ z := by
  have h1 : ∀ p ∈ l, Preserves p.τ z ∧ p.T ∈ z ∧ p.IsGroupLaw := fun p hp =>
    hC.mapsCoeffsInto_of_isMember c hVv hInv hz ((hC.word_ok c hz hl).1 p hp)
  exact ⟨h1, hA.word_keeps l z.zero_mem (fun p hp => (h1 p hp).1)⟩

theorem isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {z : Subalgebra k K} {ν : K → ℝ} (l : List (LocalPresentation k K))
    (hn : IsNoetherianRing z) (hS : IsNonarchimedeanMulSeminorm z ν) (hk : Preserves (wordExpansion l).τ z) :
    IsNonarchimedeanMulSeminorm z (fun f => gaussNorm ν ((wordExpansion l).τ f)) := by
  obtain ⟨τ, hτ, _⟩ := hA.word_hom l
  haveI := (wordExpansion l).fin
  have hk' : Preserves τ z := fun f hf => by rw [hτ]; exact hk f hf
  have := hG.isNonarchimedeanMulSeminorm_gaussNorm_comp τ hn hS hk'
  simpa only [hτ] using this

theorem gaussNorm_wordExpansion_eq_of_isPresentationWordAt (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {w : SeminormPoint k K}
    {l l' : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hw : w.HasCenterOn z)
    (hl : c.IsPresentationWordAt z l) (hl' : c.IsPresentationWordAt z l') :
    ∀ f ∈ z, gaussNorm w.v ((wordExpansion l).τ f) = gaussNorm w.v ((wordExpansion l').τ f) := by
  intro f hf
  obtain ⟨h1, hk⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  obtain ⟨h1', hk'⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl'
  have hS := hG.isNonarchimedeanMulSeminorm_of_hasCenter hw
  have hDD := hC.wordAt_eq c hVv hz le_rfl (fun p hp => (h1 p hp).1) (fun p hp => (h1' p hp).1) hl hl' {f}
  apply le_antisymm
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk' hk hf (by rw [hDD])
  · exact gaussNorm_le_of_coeffSpan_subset hG hS hk hk' hf (by rw [hDD])

theorem gaussNorm_expansion_eq_of_mem_word (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {w : SeminormPoint k K}
    {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hn : IsNoetherianRing z)
    (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) {p : LocalPresentation k K} (hp : p ∈ l) :
    ∀ f ∈ z, gaussNorm (fun g => gaussNorm w.v ((wordExpansion l).τ g)) (p.τ f) = gaussNorm w.v ((wordExpansion l).τ f) := by
  intro f hf
  obtain ⟨h1, hkw⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  have hSw := hG.isNonarchimedeanMulSeminorm_of_hasCenter hw
  have hSν := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG l hn hSw hkw
  have hkp : Preserves p.τ z := (h1 p hp).1
  have ht : 0 ≤ gaussNorm w.v ((wordExpansion l).τ f) := gaussNorm_nonneg hG hSw (hkw f hf)
  have hI : ({f} : Set K) ⊆ z := Set.singleton_subset_iff.mpr hf
  have e1 := (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hSw hkw hI ht).mp (fun g hg => by rw [Set.mem_singleton_iff.mp hg])
  have hpw := (hC.word_ok c hz hl).2.1
  have e2 : ∀ g ∈ coeffSpan z p.τ {f}, gaussNorm w.v ((wordExpansion l).τ g) ≤ gaussNorm w.v ((wordExpansion l).τ f) := fun g hg =>
    (hG.gaussNorm_le_iff_coeffSpan_le (wordExpansion l).τ hSw hkw (coeffSpan_subset hkp hI) ht).mpr
      (fun h hh => e1 h ((hA.coeffSpan_expansionOfList l h1 hpw p hp).2 hh)) g hg
  apply le_antisymm
  · exact (hG.gaussNorm_le_iff_coeffSpan_le p.τ hSν hkp hI ht).mpr e2 f rfl
  · have := apply_constantCoeff_le_gaussNorm hG hSν (hkp f hf)
    rwa [p.id0] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints

end GaussNormOfWordExpansion

section GaussNormAtCenter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem gaussNorm_C (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {ν : K → ℝ}
    (hS : IsNonarchimedeanMulSeminorm R ν) {f : K} (hf : f ∈ R) : gaussNorm ν (C f : MvPowerSeries σ K) = ν f := by
  classical
  have hc : HasCoeffsIn R (C f : MvPowerSeries σ K) := fun d => by
    rw [coeff_C]
    split_ifs
    · exact hf
    · exact R.zero_mem
  apply le_antisymm
  · apply gaussNorm_le
    intro d
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [hS.zero]
      exact hS.nonneg f
  · have h := apply_constantCoeff_le_gaussNorm hG hS hc
    simpa using h

theorem gaussNorm_wordExpansion_eq_of_forall_mem (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {ν : K → ℝ}
    (hS : IsNonarchimedeanMulSeminorm R ν) : ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ R ∧ ∀ g ∈ R, gaussNorm ν (p.τ g) = ν g) →
    ∀ f ∈ R, gaussNorm ν ((wordExpansion l).τ f) = ν f := by
  intro l
  induction l with
  | nil =>
    intro _ f hf
    exact gaussNorm_C hG hS hf
  | cons p l ih =>
    intro h f hf
    have hl : ∀ q ∈ l, Preserves q.τ R ∧ ∀ g ∈ R, gaussNorm ν (q.τ g) = ν g :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hkl : Preserves (wordExpansion l).τ R := hA.word_keeps l R.zero_mem (fun q hq => (hl q hq).1)
    have hp := h p (List.mem_cons_self ..)
    show gaussNorm ν (compExpansion p.τ (wordExpansion l).τ f) = ν f
    rw [hG.gaussNorm_compExpansion p.τ (wordExpansion l).τ hS hp.1 hkl f hf]
    rw [gaussNorm_congr (ν' := ν) (fun d => hp.2 _ (hkl f hf d))]
    exact ih hl f hf

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isMember_of_mem_spec (hC : ChainProperties k) (c : PresentationChain F V) {z ξ : Subalgebra k K} {p : LocalPresentation k K} (hVv : IsNormalSeparatedVariety V)
    (hz : z ∈ V) (hξ : ξ ∈ spec z) (hp : IsMember c z p) : IsMember c ξ p := by
  rcases hp with h | ⟨m, hm, hpm⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, hC.at_gen m hVv hz hξ hpm⟩

theorem gaussNorm_expansion_eq_at_center_of_mem_word (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hn : IsNoetherianRing z) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z)
    (hnξ : IsNoetherianRing ξ) (hηξ : η.HasCenterOn ξ) (hηz : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f))
    {p : LocalPresentation k K} (hp : p ∈ l) : ∀ f ∈ ξ, gaussNorm η.v (p.τ f) = η.v f := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hmz : IsMember c z p := (hC.word_ok c hz hl).1 p hp
  have hkξ : Preserves p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (isMember_of_mem_spec hC c hVv hz hξz hmz)).1
  have hkz : Preserves p.τ z := (hC.mapsCoeffsInto_of_isMember c hVv hInv hz hmz).1
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  have hS1 := hG.isNonarchimedeanMulSeminorm_gaussNorm_comp p.τ hnξ hSη hkξ
  refine hG.loc_ext hξz hS1 hSη ?_
  intro f hf
  show gaussNorm η.v (p.τ f) = η.v f
  rw [gaussNorm_congr (ν' := fun g => gaussNorm w.v ((wordExpansion l).τ g)) (fun d => hηz _ (hkz f hf d))]
  rw [gaussNorm_expansion_eq_of_mem_word hA hC hG c hVv hInv hz hn hw hl hp f hf, hηz f hf]

theorem gaussNorm_expansion_eq_at_center_of_isMember (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hn : IsNoetherianRing z) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z)
    (hnξ : IsNoetherianRing ξ) (hηξ : η.HasCenterOn ξ) (hηz : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f))
    {p : LocalPresentation k K} (hp : IsMember c ξ p) : ∀ f ∈ ξ, gaussNorm η.v (p.τ f) = η.v f := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hok := hC.word_ok c hz hl
  rcases hp with h | ⟨m, hm, hpm⟩
  · subst h
    exact gaussNorm_expansion_eq_at_center_of_mem_word hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hηz hok.2.2.1
  · obtain ⟨p0, hp0l, hp0m⟩ := hok.2.2.2 m hm
    have hp0ξ : p0 ∈ m.presentationsAt ξ := hC.at_gen m hVv hz hξz hp0m
    have h0 := gaussNorm_expansion_eq_at_center_of_mem_word hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hηz hp0l
    obtain ⟨_, cc, hcc, hτ⟩ := hC.at_rep m hVv hξV hp0ξ hpm
    have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
    have hk0 : Preserves p0.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (Or.inr ⟨m, hm, hp0ξ⟩)).1
    have hkp : Preserves p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (Or.inr ⟨m, hm, hpm⟩)).1
    intro f hf
    apply le_antisymm
    · rw [← h0 f hf]
      exact gaussNorm_le_of_coeffSpan_subset hG hSη hk0 hkp hf (hA.coeffSpan_subst_subset hcc.1 hτ)
    · have hge := apply_constantCoeff_le_gaussNorm hG hSη (hkp f hf)
      rwa [p.id0] at hge
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints

end GaussNormAtCenter

section GaussPointCharacterization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem gaussNorm_eq_gaussNorm_toFun {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F = gaussNorm w.v F := rfl

theorem constantCoeff_wordExpansion (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] (l : List (LocalPresentation k K)) (f : K) :
    constantCoeff ((wordExpansion l).τ f) = f := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  rw [← hτ]
  exact hm f

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem exists_point_eq_gaussNorm_wordExpansion (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z : Subalgebra k K} {w : SeminormPoint k K} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hw : w.HasCenterOn z) :
    ∃ η : SeminormPoint k K, η.R ∈ spec z ∧ (∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) ∧
      ∃ ξ ∈ spec z, η.HasCenterOn ξ := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  obtain ⟨_, hkw⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  have hS := isNonarchimedeanMulSeminorm_gaussNorm_wordExpansion hA hG l hn (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hkw
  obtain ⟨η, hηR, hv, ξ, hξ, hc, _⟩ := hG.exists_pt hS
  refine ⟨η, hηR, fun l' hl' f hf => ?_, ξ, hξ, hc⟩
  rw [hv f hf]
  exact gaussNorm_wordExpansion_eq_of_isPresentationWordAt hA hC hG c hVv hInv hz hw hl hl' f hf

theorem support_mem_spec_and_eq_gaussNorm_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    {z : Subalgebra k K} {w η : SeminormPoint k K} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V) (hw : w.HasCenterOn z)
    (hg : c.IsGaussPoint w η) : η.R ∈ spec z ∧ ∀ l, c.IsPresentationWordAt z l → ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l0, hl0, hv⟩ := hg
  obtain rfl : R = z := hP.cen_uniq hVv hR hz hwR hw
  refine ⟨(hV.gen hVv hR).mpr ⟨hηV, hRη⟩, fun l hl f hf => ?_⟩
  rw [hv f hf, gaussNorm_eq_gaussNorm_toFun]
  exact gaussNorm_wordExpansion_eq_of_isPresentationWordAt hA hC hG c hVv hInv hR hwR hl0 hl f hf

theorem isGaussPoint_of_eq_gaussNorm (hV : VarietyProperties k) (c : PresentationChain F V) {z : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)}
    (hVv : IsNormalSeparatedVariety V) (hz : z ∈ V) (hw : w.HasCenterOn z) (hηR : η.R ∈ spec z) (hl : c.IsPresentationWordAt z l)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : c.IsGaussPoint w η := by
  obtain ⟨h1, h2⟩ := (hV.gen hVv hz).mp hηR
  exact ⟨z, hz, hw, h2, h1, l, hl, hv⟩

theorem eq_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    {z : Subalgebra k K} {w η η' : SeminormPoint k K} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V) (hz : z ∈ V)
    (hw : w.HasCenterOn z) (hg : c.IsGaussPoint w η) (hg' : c.IsGaussPoint w η') : η = η' := by
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  obtain ⟨h1, h2⟩ := support_mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg
  obtain ⟨h1', h2'⟩ := support_mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hw hg'
  exact hG.pt_ext h1 h1' (fun f hf => by rw [h2 l hl f hf, h2' l hl f hf])
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints

end GaussPointCharacterization

section TubeIdealNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem mem_tube_and_idealNorm_eq (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hSt : StabilityProperties k) {W : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hwt : w ∈ F.tube V) (hz : z ∈ V) (hw : w.HasCenterOn z)
    (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z) (hηξ : η.HasCenterOn ξ)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) :
    η ∈ F.tube V ∧ idealNorm F.X F.π η = idealNorm F.X F.π w := by
  obtain ⟨hWv, _, hMod, hQ, _, hiff⟩ := hM.var hW
  have hIW : IsCoherentIdeal W (pullback F.X F.π) := hQ.1
  have hWW : IsOpenIn W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨hηV, hzη⟩ := (hV.gen hVv hz).mp hηR
  obtain ⟨hξV, hzξ⟩ := (hV.gen hVv hz).mp hξz
  have hzW := hVW.1 hz
  have hηW := hVW.1 hηV
  have hξW := hVW.1 hξV
  obtain ⟨h1, hkw⟩ := preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl
  have hSw := hG.isNonarchimedeanMulSeminorm_of_hasCenter hw
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  obtain ⟨hπz, _, Tz, hTzf, hTzne, hTz⟩ := hI.at_pt hWW hIW hzW
  have hge : ∀ f ∈ z, w.v f ≤ η.v f := fun f hf => by
    rw [hv f hf]; have := apply_constantCoeff_le_gaussNorm hG hSw (hkw f hf); rwa [constantCoeff_wordExpansion hA] at this
  have hwt' := hwt
  obtain ⟨hwX, hw1, _⟩ := hwt'
  obtain ⟨hwW, hw1'⟩ := (hiff w.R).mpr ⟨hwX, hw1⟩
  have hgenw := hI.gen hWv hIW hzW hwW hw.1
  have hex : ∃ g ∈ pullback F.X F.π z, IsUnitIn w.R g := by
    by_contra hne
    push Not at hne
    have hsub : pullback F.X F.π z ⊆ nonUnitsIn w.R := fun g hg => ⟨hw.1 (hπz hg), hne g hg⟩
    have h1n : (1 : K) ∈ nonUnitsIn w.R := by
      rw [← hB.nonU_add (hP.loc w)]; rw [hgenw] at hw1'
      exact Submodule.span_mono hsub hw1'
    exact h1n.2 (isUnitIn_one w.R)
  obtain ⟨g, hgπ, hgU⟩ := hex
  have hgz : g ∈ z := hπz hgπ
  have hgη : g ∈ η.R := hzη hgz
  have hwg : w.v g ≠ 0 := fun h0 => ((w.supp g (hw.1 hgz)).mp h0) hgU
  have hηg : IsUnitIn η.R g := by
    by_contra hn
    have := (η.supp g hgη).mpr hn
    have h2 := hge g hgz
    have h3 := w.nonneg g
    exact hwg (le_antisymm (by linarith) h3)
  have hη1 : (1 : K) ∈ pullback F.X F.π η.R := by
    rw [hI.gen hWv hIW hzW hηW hzη]
    have := Submodule.smul_mem (Submodule.span η.R (pullback F.X F.π z)) (⟨g⁻¹, hηg.2.2⟩ : η.R)
      (subset_spanIn (R := η.R) hgπ)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hηg.2.1] at this
  obtain ⟨hηX, hηπ⟩ := (hiff η.R).mp ⟨hηW, hη1⟩
  refine ⟨⟨hηX, hηπ, ξ, hξV, hηξ⟩, ?_⟩
  have hOver : LiesOver W F.X := hMod.1
  rw [← hP.norm_pull F.var hWv hOver F.idl ⟨ξ, hξW, hηξ⟩, ← hP.norm_pull F.var hWv hOver F.idl ⟨z, hzW, hw⟩]
  have hTzs : Tz ⊆ z := fun x hx => hπz (by rw [hTz]; exact subset_spanIn hx)
  obtain ⟨⟨g0, hg0T, hg0⟩, hwle⟩ := hP.norm hWv hzW hw hTzf (let ⟨x, hx, _⟩ := hTzne; ⟨x, hx⟩) hTzs hTz
  obtain ⟨hπξ, _, Tξ, hTξf, hTξne, hTξ⟩ := hI.at_pt hWW hIW hξW
  have hTξs : Tξ ⊆ ξ := fun x hx => hπξ (by rw [hTξ]; exact subset_spanIn hx)
  obtain ⟨⟨g1, hg1T, hg1⟩, hηle⟩ := hP.norm hWv hξW hηξ hTξf (let ⟨x, hx, _⟩ := hTξne; ⟨x, hx⟩) hTξs hTξ
  have hgenξ := hI.gen hWv hIW hzW hξW hzξ
  have ht : 0 ≤ idealNorm W (pullback F.X F.π) w := by rw [hg0]; exact w.nonneg _
  have hInvπ := (hC.pi c hW hVW hInv).1
  have hEqv := (hC.isEquivariant_and_blowup_of_isStable c hVv hInv hInvπ).1
  have hSI := (hSt.icl_rad c hVv hInv hEqv hInvπ).1
  have hki : Preserves (wordExpansion l).τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback F.X F.π z)) :=
    hA.word_keeps l ((hIc.span (R := z) (I := pullback F.X F.π z)).1 ▸ Submodule.zero_mem _)
      (fun p hp => hSI.2 z hz p ((hC.word_ok c hz hl).1 p hp))
  have hup : ∀ s ∈ pullback F.X F.π z, η.v s ≤ idealNorm W (pullback F.X F.π) w := by
    intro s hs
    rw [hv s (hπz hs)]
    apply gaussNorm_le; intro d
    have hsi : s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback F.X F.π z) := (hIc.span (R := z)).2.2.1 (subset_spanIn hs)
    exact hIc.norm hw (fun x hx => hw.1 (hπz hx)) (hw.1 (hkw s (hπz hs) d)) (hki s hsi d) ht hwle
  apply le_antisymm
  · rw [hg1]
    have hg1π : g1 ∈ pullback F.X F.π ξ := by rw [hTξ]; exact subset_spanIn hg1T
    rw [hgenξ] at hg1π
    exact (hG.span_le hSη (fun x hx => hzξ (hπz hx)) ht hup).1 g1 hg1π
  · rw [hg0]
    have hg0π : g0 ∈ pullback F.X F.π z := by rw [hTz]; exact subset_spanIn hg0T
    refine le_trans (hge g0 (hπz hg0π)) (hηle g0 ?_)
    rw [hgenξ]; exact subset_spanIn hg0π
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints

end TubeIdealNorm

section InvariantGaussPoints

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem isInvariantPoint_of_hasCenter (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hξz : ξ ∈ spec z) (hηξ : η.HasCenterOn ξ)
    (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : IsInvariantPoint c ξ := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  have hnξ := isNoetherianRing_of_mem hB hV hVv hξV
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  intro p hp f hf d
  have hkp : Preserves p.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV hp).1
  have hx := hkp f hf.1 d
  refine ⟨hx, ?_⟩
  rw [← (hηξ.2 _ hx).2]
  have h1 := (hG.le_gaussNorm hSη (hkp f hf.1)).1 d
  rw [gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv hp f hf.1] at h1
  exact lt_of_le_of_lt h1 ((hηξ.2 f hf.1).2.mpr hf.2)

theorem isInvariantPoint_support (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z)
    (hηξ : η.HasCenterOn ξ) (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : IsInvariantPoint c η.R := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hηV : η.R ∈ V := ((hV.gen hVv hz).mp hηR).1
  have hηRξ : η.R ∈ spec ξ := (hV.gen hVv hξV).mpr ⟨hηV, hηξ.1⟩
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  have hnξ := isNoetherianRing_of_mem hB hV hVv hξV
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  have hok := hC.word_ok c hz hl
  have hspan : spanIn η.R (nonUnitsIn η.R) = nonUnitsIn η.R := hB.nonU_add (hP.loc η)
  have key : ∀ p0 ∈ l, Preserves p0.τ (nonUnitsIn η.R) := by
    intro p0 hp0 f hf
    have hmξ := isMember_of_mem_spec hC c hVv hz hξz (hok.1 p0 hp0)
    have hmη := isMember_of_mem_spec hC c hVv hz hηR (hok.1 p0 hp0)
    have hkη : Preserves p0.τ η.R := (hC.mapsCoeffsInto_of_isMember c hVv hInv hηV hmη).1
    have hkξ : Preserves p0.τ ξ := (hC.mapsCoeffsInto_of_isMember c hVv hInv hξV hmξ).1
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.mp hηRξ).2.2 f hf.1
    have hbη : b ∈ η.R := hηξ.1 hb
    have hf0 : η.v (a / b) = 0 := (η.supp _ hf.1).mpr hf.2
    have hab : a = a / b * b := by field_simp [hbU.2.1]
    have ha0 : η.v a = 0 := by rw [hab, η.mul _ hf.1 _ hbη, hf0, zero_mul]
    have hgs := gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv hmξ a ha
    rw [ha0] at hgs
    have hA0 : HasCoeffsIn (spanIn η.R (nonUnitsIn η.R)) (p0.τ a) := fun d => by
      apply subset_spanIn
      have hx := hkξ a ha d
      have h1 := (hG.le_gaussNorm hSη (hkξ a ha)).1 d
      rw [hgs] at h1
      exact ⟨hηξ.1 hx, (η.supp _ (hηξ.1 hx)).mp (le_antisymm h1 (η.nonneg _))⟩
    have hinv := hA.coefIn_inv (R := η.R) (hkη b hbη) (by rw [p0.id0]; exact hbU)
    have hmul := hA.coefIn_mul hinv.1 hA0
    rw [hspan] at hmul
    have he : p0.τ a = p0.τ (a / b) * p0.τ b := by rw [← map_mul, ← hab]
    have he2 : p0.τ (a / b) = (p0.τ b)⁻¹ * p0.τ a := by
      rw [he, mul_comm, mul_assoc, hinv.2, mul_one]
    rw [he2]; exact hmul
  intro p hp
  rcases hp with h | ⟨m, hm, hpm⟩
  · subst h; exact key _ hok.2.2.1
  · obtain ⟨p0, hp0l, hp0m⟩ := hok.2.2.2 m hm
    have hp0η : p0 ∈ m.presentationsAt η.R := hC.at_gen m hVv hz hηR hp0m
    have := (hC.keeps_rep m hVv hηV (le_refl η.R) hp0η hpm (I := nonUnitsIn η.R)).1
    rw [hspan] at this
    exact this (key p0 hp0l)

theorem isGaussPoint_self (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (c : PresentationChain F V)
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {l : List (LocalPresentation k K)} (hVv : IsNormalSeparatedVariety V) (hInv : F.G.IsCoveredByGradedCharts V)
    (hz : z ∈ V) (hw : w.HasCenterOn z) (hl : c.IsPresentationWordAt z l) (hηR : η.R ∈ spec z) (hξz : ξ ∈ spec z)
    (hηξ : η.HasCenterOn ξ) (hv : ∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) : c.IsGaussPoint η η := by
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  have hηV : η.R ∈ V := ((hV.gen hVv hz).mp hηR).1
  have hn := isNoetherianRing_of_mem hB hV hVv hz
  have hnξ := isNoetherianRing_of_mem hB hV hVv hξV
  have hSη := hG.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  obtain ⟨l', hl'⟩ := hC.word_ex c hVv hξV
  have hok := hC.word_ok c hξV hl'
  refine ⟨ξ, hξV, hηξ, hηξ.1, hηV, l', hl', fun f hf => ?_⟩
  rw [gaussNorm_eq_gaussNorm_toFun]
  refine (gaussNorm_wordExpansion_eq_of_forall_mem hA hG hSη l' (fun p hp => ⟨(hC.mapsCoeffsInto_of_isMember c hVv hInv hξV (hok.1 p hp)).1,
    gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz hn hw hl hξz hnξ hηξ hv (hok.1 p hp)⟩) f hf).symm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPoints

end InvariantGaussPoints

section GaussPointUniqueness

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace GaussPoints
variable {k : Type u} [Field k]

theorem isNormalSeparatedVariety_and_exists_center_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hInv : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hwt : w ∈ F.tube V)
    (hg : c.IsGaussPoint w η) : IsNormalSeparatedVariety V ∧ ∃ z ∈ V, w.HasCenterOn z ∧ ∃ l, c.IsPresentationWordAt z l ∧ η.R ∈ spec z ∧
      (∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) ∧ ∃ ξ ∈ spec z, η.HasCenterOn ξ := by
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : IsNormalSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, ξ0, hξ0, hc0⟩ := exists_point_eq_gaussNorm_wordExpansion hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hg0 := isGaussPoint_of_eq_gaussNorm hV c hVv hz hwz hηR0 hl (hv0 l hl)
  obtain rfl : η = η0 := eq_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg hg0
  exact ⟨hVv, z, hz, hwz, l, hl, hηR0, hv0 l hl, ξ0, hξ0, hc0⟩
end GaussPoints

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussPointExistsUnique_of_stabilityProperties (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hSt : StabilityProperties k) : GlobalPresentations.GaussPointExistsUnique k := by
  intro K _ _ j F W V c hW hVW hInv w hwt
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : IsNormalSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, _, _, _⟩ := GaussPoints.exists_point_eq_gaussNorm_wordExpansion hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l0, hl0⟩ := hC.word_ex c hVv hz
  have hg0 := GaussPoints.isGaussPoint_of_eq_gaussNorm hV c hVv hz hwz hηR0 hl0 (hv0 l0 hl0)
  refine ⟨⟨η0, hg0, fun η' hg' => GaussPoints.eq_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg' hg0⟩, ?_⟩
  intro η hg
  obtain ⟨_, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussPoints.isNormalSeparatedVariety_and_exists_center_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain ⟨ht, hn⟩ := GaussPoints.mem_tube_and_idealNorm_eq hA hC hG hB hV hP hM hI hIc hSt c hW hVW hVv hInv hwt hz hwz hl hηR hξz hηξ hv
  refine ⟨ht, hn, fun ξ' hξ' hηξ' p hp f hf => ?_⟩
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  rw [GaussPoints.gaussNorm_eq_gaussNorm_toFun]
  exact GaussPoints.gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz (GaussPoints.isNoetherianRing_of_mem hB hV hVv hz) hwz hl hξz
    (GaussPoints.isNoetherianRing_of_mem hB hV hVv hξV) hηξ hv hp f hf

theorem GaussPoints.gaussNorm_eq_and_isGenericTranslate (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ →
    ∀ l, c.IsPresentationWordAt z l → (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg z' hz' ξ' hξ' hwz' hηξ' l' hl'
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussPoints.isNormalSeparatedVariety_and_exists_center_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain rfl : z' = z := hP.cen_uniq hVv hz' hz hwz' hwz
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  have hform := (GaussPoints.support_mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg).2 l' hl'
  refine ⟨fun f hf => by rw [GaussPoints.gaussNorm_eq_gaussNorm_toFun]; exact hform f hf, ?_⟩
  exact hG.gen (wordExpansion l').τ (GaussPoints.isNoetherianRing_of_mem hB hV hVv hz) (GaussPoints.preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl').2 hwz hηξ hξz
    (fun f hf => by rw [GaussPoints.gaussNorm_eq_gaussNorm_toFun]; exact hform f hf)

theorem GaussPoints.isInvariantPoint_and_isGaussPoint_self (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → IsInvariantPoint c η.R ∧ c.IsGaussPoint η η ∧
    ∀ ξ ∈ V, η.HasCenterOn ξ → IsInvariantPoint c ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussPoints.isNormalSeparatedVariety_and_exists_center_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  refine ⟨GaussPoints.isInvariantPoint_support hA hC hG hB hV hP c hVv hInv hz hwz hl hηR hξz hηξ hv,
    GaussPoints.isGaussPoint_self hA hC hG hB hV c hVv hInv hz hwz hl hηR hξz hηξ hv, fun ξ' hξ' hηξ' => ?_⟩
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  exact GaussPoints.isInvariantPoint_of_hasCenter hA hC hG hB hV c hVv hInv hz hwz hl hξz hηξ hv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end GaussPointUniqueness
