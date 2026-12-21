module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftedPresentationAdapted

@[expose] public section

section ReparametrizationMapCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem isReparametrization_mapCoeffs (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hRR : R.map i ≤ R')
    {n n' : ℕ} (c : Fin n → MvPowerSeries (Fin n') K) (hc : IsReparametrization R c) :
    IsReparametrization R' (fun j => mapCoeffs i (c j)) := by
  obtain ⟨hc1, hN, hdet⟩ := hc
  refine ⟨fun j => ⟨fun d => ?_, ?_⟩, hN, ?_⟩
  · rw [coeff_mapCoeffs]
    exact hRR ⟨_, (hc1 j).1 d, rfl⟩
  · rw [constantCoeff_mapCoeffs, (hc1 j).2, map_zero]
  · have e : Matrix.det (Matrix.of fun j l : Fin n => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (mapCoeffs i (c j))) =
        i (Matrix.det (Matrix.of fun j l : Fin n => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (c j))) := by
      rw [AlgHom.map_det]
      congr 1
    rw [e]
    have hU := isUnitIn_map i hdet
    exact ⟨hRR hU.1, hU.2.1, hRR hU.2.2⟩

theorem eq_subst_mapCoeffs_of_eq_subst (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K')
    (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) {n n' : ℕ}
    (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K) (τ₂ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n') K)
    (τ₁' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K') (τ₂' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n') K')
    (c : Fin n → MvPowerSeries (Fin n') K) (hc0 : ∀ j, constantCoeff (c j) = 0)
    (hc : ∀ f, τ₂ f = subst c (τ₁ f)) (hi₁ : ∀ f, τ₁' (i f) = mapCoeffs i (τ₁ f)) (hi₂ : ∀ f, τ₂' (i f) = mapCoeffs i (τ₂ f))
    (hv₁ : ∀ a, τ₁' (v a) = C (v a)) (hv₂ : ∀ a, τ₂' (v a) = C (v a)) :
    ∀ f, τ₂' f = subst (fun j => mapCoeffs i (c j)) (τ₁' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n') K') := NoZeroDivisors.to_isDomain _
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hs' : HasSubst (fun j => mapCoeffs i (c j)) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [constantCoeff_mapCoeffs, hc0, map_zero])
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n') K' :=
    ((substAlgHom hs').restrictScalars (⊥ : Subfield k)).comp τ₁'
  have hψ : ∀ f, ψ f = subst (fun j => mapCoeffs i (c j)) (τ₁' f) := fun f => by simp [ψ]
  have key := hPowerSeriesHomExtensionLaws.algHom_ext_of_range_algebraMap_subset (Set.range i ∪ Set.range v) τ₂' ψ hQ2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hψ, hi₂, hi₁, hc, mapCoeffs_eq_map, map_subst hs, mapCoeffs_eq_map]
      congr 1
    · rw [hψ, hv₂, hv₁]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]
        simp
      rw [e, ← coe_substAlgHom hs', AlgHom.commutes, MvPowerSeries.algebraMap_apply]
      simp)
  intro f
  rw [key, hψ]

theorem isAffineChart_cubeChartOfGenerator_localizationAway (hB : SubalgebraSpecProperties k) (hCubeChartsOverChart : CubeChartsOverChart k) (i : K →ₐ[k] K') [Fintype ι] (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hI : IsCoherentIdeal X π)
    {A₀ : Subalgebra k K} (hA₀ : GlobalPresentations.IsAffineChart A₀) (hA₀X : spec A₀ ⊆ X) {h : K} (hh : h ∈ A₀) (h0 : h ≠ 0)
    {g : K} (hg : g ∈ localizationAway A₀ h) (hg0 : g ≠ 0) (hπ : ∀ R ∈ spec (localizationAway A₀ h), π R = spanIn R {g}) :
    GlobalPresentations.IsAffineChart (localizationAway A₀ h) ∧ spec (localizationAway A₀ h) = {R ∈ spec A₀ | IsUnitIn R h} ∧ GlobalPresentations.IsAffineChart (cubeChartOfGenerator i (localizationAway A₀ h) g v N) ∧
      spec (cubeChartOfGenerator i (localizationAway A₀ h) g v N) =
        {R' | R' ∈ monomialCube i X π v N ∧ ∃ R ∈ spec (localizationAway A₀ h), Dominates R' (R.map i)} := by
  obtain ⟨hc, hs⟩ := hB.away_chart hA₀ hh h0
  have hsX : spec (localizationAway A₀ h) ⊆ X := fun R hR => hA₀X (hs ▸ hR : R ∈ {R ∈ spec A₀ | IsUnitIn R h}).1
  obtain ⟨h1, h2, -⟩ := hCubeChartsOverChart i ι v N X π (localizationAway A₀ h) g hQ hX hI hc hsX hg hg0 hπ
  exact ⟨hc, hs, h1, h2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end ReparametrizationMapCoeffs

section ChartAlgebraPrincipalPieces

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k]

theorem exists_finite_principal_pieces_chartAlgebra (hB : SubalgebraSpecProperties k) (A : LocalizedFrame k) (m : PresentationFamily A.F.X) :
    ∃ (J : Type) (_ : Finite J) (lab : J → m.ι) (h g : J → A.K),
      (∀ s, h s ∈ m.A (lab s) ∧ h s ≠ 0 ∧ g s ∈ localizationAway (m.A (lab s)) (h s) ∧ g s ≠ 0 ∧
        ∀ R ∈ spec (localizationAway (m.A (lab s)) (h s)), A.F.π R = spanIn R {g s}) ∧
      ∀ l, ∀ R ∈ spec (m.A l), ∃ s, lab s = l ∧ IsUnitIn R (h s) := by
  classical
  choose T hTf hTA hTcov hTg using fun l => exists_finite_principal_cover_of_isAffineChart hB A.F.idl A.pp (m.chart l).1 (m.chart l).2.1
  choose n ef hef using fun l => (hTf l).fin_embedding
  have hH : ∀ s : (Σ l, Fin (n l)), ef s.1 s.2 ∈ T s.1 := fun s => hef s.1 ▸ ⟨s.2, rfl⟩
  have hfin : Finite m.ι := m.fin
  choose hT0 gg hgg using hTg
  refine ⟨Σ l, Fin (n l), inferInstance, Sigma.fst, fun s => ef s.1 s.2, fun s => gg s.1 _ (hH s),
    fun s => ⟨hTA s.1 (hH s), hT0 s.1 _ (hH s), (hgg s.1 _ (hH s)).1, (hgg s.1 _ (hH s)).2.1,
      (hgg s.1 _ (hH s)).2.2⟩, ?_⟩
  intro l R hR
  obtain ⟨h, hh, hU⟩ := hTcov l R hR
  rw [← hef l] at hh
  obtain ⟨j, rfl⟩ := hh
  exact ⟨⟨l, j⟩, rfl, hU⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end ChartAlgebraPrincipalPieces

section MonomialCubePresentationFamily

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k]

theorem exists_presentationFamily_monomialCube (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hKp : PreservationProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hAB : CarrierBaseChange k)
    (hChF : ChainProperties k) (hCubeChartsOverChart : CubeChartsOverChart k) (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K')
    (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : TorusVarietyWithBoundary k K' j') (hQ : IsCubeVariables i v N)
    (hX : F'.X = monomialCube i A.F.X A.F.π v N) (m : PresentationFamily A.F.X) (hm : m ∈ A.c.M) :
    ∃ (m' : PresentationFamily F'.X) (lab : m'.ι → m.ι) (A₁ : m'.ι → Subalgebra k A.K) (gs : m'.ι → A.K),
      (∀ s, m'.p s = liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))) ∧
      (∀ s, spec (m'.A s) = {R' | R' ∈ monomialCube i A.F.X A.F.π v N ∧ ∃ R ∈ spec (A₁ s), Dominates R' (R.map i)}) ∧
      (∀ s, spec (A₁ s) ⊆ spec (m.A (lab s))) ∧
      (∀ s, ∀ R ∈ spec (A₁ s), A.F.π R = spanIn R {gs s}) ∧ (∀ s, gs s ≠ 0) ∧
      (∀ s, IsUnitMultiple (A₁ s : Set A.K) (m.p (lab s)).τ (gs s)) ∧
      (∀ s, Preserves (m'.p s).τ (m'.A s)) ∧
      (∀ l, ∀ R ∈ spec (m.A l), ∃ s, lab s = l ∧ R ∈ spec (A₁ s)) := by
  classical
  obtain ⟨J, hJ, lab, hs, gs, hd, hcov⟩ := exists_finite_principal_pieces_chartAlgebra hB A m
  have P : ∀ s, GlobalPresentations.IsAffineChart (localizationAway (m.A (lab s)) (hs s)) ∧
      spec (localizationAway (m.A (lab s)) (hs s)) = {R ∈ spec (m.A (lab s)) | IsUnitIn R (hs s)} ∧
      GlobalPresentations.IsAffineChart (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) ∧
      spec (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) =
        {R' | R' ∈ monomialCube i A.F.X A.F.π v N ∧ ∃ R ∈ spec (localizationAway (m.A (lab s)) (hs s)), Dominates R' (R.map i)} :=
    fun s => isAffineChart_cubeChartOfGenerator_localizationAway hB hCubeChartsOverChart i v N hQ A.F.var A.F.idl (m.chart (lab s)).1 (m.chart (lab s)).2.1 (hd s).1
      (hd s).2.1 (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2
  have Psub : ∀ s, spec (localizationAway (m.A (lab s)) (hs s)) ⊆ spec (m.A (lab s)) := fun s R hR =>
    ((P s).2.1 ▸ hR : R ∈ {R ∈ spec (m.A (lab s)) | IsUnitIn R (hs s)}).1
  have PX : ∀ s, spec (localizationAway (m.A (lab s)) (hs s)) ⊆ A.F.X := fun s R hR => (m.chart (lab s)).2.1 (Psub s hR)
  have Psc : ∀ s, IsUnitMultiple (localizationAway (m.A (lab s)) (hs s) : Set A.K) (m.p (lab s)).τ (gs s) := by
    intro s
    refine isUnitMultiple_of_pullback_hasCoeffsIn hB hV hKp A.F.var (P s).1 (PX s) (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2 ?_
    intro R hR f hf
    exact A.c.πst m hm R (PX s hR) (m.p (lab s)) ⟨lab s, rfl, R, Psub s hR, dominates_refl R⟩ f hf
  have Ploc : ∀ s, IsLocalizationOf (m.A (lab s)) (localizationAway (m.A (lab s)) (hs s)) := fun s =>
    isLocalizationOf_localizationAway hB (hd s).1 (hd s).2.1
  have Pkp : ∀ s, Preserves (m.p (lab s)).τ (localizationAway (m.A (lab s)) (hs s) : Set A.K) := fun s =>
    hKp.kloc (m.p (lab s)).τ (m.p (lab s)).id0 (hKp.kalg (m.chart (lab s)).2.2.1).1 (Ploc s)
  have Pkeep : ∀ s, Preserves (liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))).τ (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) :=
    fun s => preserves_liftPres_cubeChartOfGenerator hPowerSeriesHomExtensionLaws hKp i v N hQ (m.p (lab s)) (P s).1 (Pkp s) (Psc s)
  let m' : PresentationFamily F'.X :=
    { ι := J
      fin := hJ
      A := fun s => cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N
      p := fun s => liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))
      chart := fun s => ⟨(P s).2.2.1, by rw [(P s).2.2.2, hX]; exact fun R' hR' => hR'.1,
        isAdaptedToChart_liftPres_cubeChartOfGenerator hPowerSeriesHomExtensionLaws hAB hKp i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.1 (m.chart (lab s)).1
          (Ploc s).1 (P s).2.2.1 (Pkeep s),
        isGroupLaw_liftPres hSA hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.2⟩
      cover := by
        intro R' hR'
        have hR'c := hR'
        rw [hX] at hR'c
        obtain ⟨R, hRX, hdom, -⟩ := hR'c
        obtain ⟨l, hl⟩ := m.cover R hRX
        obtain ⟨s, rfl, hU⟩ := hcov l R hl
        refine ⟨s, ?_⟩
        show R' ∈ spec (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N)
        rw [(P s).2.2.2]
        refine ⟨hX ▸ hR', R, ?_, hdom⟩
        rw [(P s).2.1]; exact ⟨hl, hU⟩
      compat := by
        intro s s' R' ⟨h1, h2⟩
        change R' ∈ spec (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) at h1
        change R' ∈ spec (cubeChartOfGenerator i (localizationAway (m.A (lab s')) (hs s')) (gs s') v N) at h2
        have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp h1).1
        rw [(P s).2.2.2] at h1
        rw [(P s').2.2.2] at h2
        obtain ⟨-, R₁, hR₁, hd₁⟩ := h1
        obtain ⟨-, R₂, hR₂, hd₂⟩ := h2
        have e12 : R₁ = R₂ := hV.dom_eq A.F.var (PX s hR₁) (PX s' hR₂) (isLocalSubalgebra_comap i hR'l)
          (dominates_comap i hd₁) (dominates_comap i hd₂)
        subst e12
        obtain ⟨hT, c, hc, hcf⟩ := m.compat (lab s) (lab s') R₁ ⟨Psub s hR₁, Psub s' hR₂⟩
        refine ⟨by show i _ = i _; rw [hT], fun j => mapCoeffs i (c j), isReparametrization_mapCoeffs i hd₁.1 c hc, ?_⟩
        exact eq_subst_mapCoeffs_of_eq_subst hPowerSeriesHomExtensionLaws i v hQ.2.2 (m.p (lab s)).τ (m.p (lab s')).τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))).τ
          (liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s'))).τ c (fun j => (hc.1 j).2) hcf (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ _)
          (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ _) (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ _) (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ _) }
  refine ⟨m', lab, fun s => localizationAway (m.A (lab s)) (hs s), gs, fun s => rfl, fun s => (P s).2.2.2, Psub,
    fun s => (hd s).2.2.2.2, fun s => (hd s).2.2.2.1, Psc, Pkeep, ?_⟩
  intro l R hR
  obtain ⟨s, rfl, hU⟩ := hcov l R hR
  exact ⟨s, rfl, by rw [(P s).2.1]; exact ⟨hR, hU⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

end MonomialCubePresentationFamily

section CubeFamilyLift

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace CubeFamilyLifts
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullback_pullbackIdeal_eq_spanIn (hV : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K}
    {X' : BirationalSpace k K'} (hX' : IsNormalSeparatedVariety X') {π' : IdealSheaf k K'} (hπ' : π' = pullbackIdeal i X π)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X') (hl : IsLocalSubalgebra R')
    (hd : Dominates R' (R₁.map i)) {g : K} (hπ : π R₁ = spanIn R₁ {g}) :
    pullback X' π' R' = spanIn R' {i g} := by
  rw [pullback_eq_spanIn hV hX' hR' hl, hπ']
  unfold pullbackIdeal
  rw [spanIn_spanIn]
  apply le_antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro _ ⟨R, hRX, hdR, f, hf, rfl⟩
    have e : R = R₁ := hV.dom_eq hX hRX hR₁ (isLocalSubalgebra_comap i hl) (dominates_comap i hdR) (dominates_comap i hd)
    subst e
    rw [hπ] at hf
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hf
    exact mem_spanIn_singleton.mpr ⟨i r, hd.1 ⟨r, hr, rfl⟩, map_mul i r g⟩
  · apply spanIn_mono
    rintro _ rfl
    exact ⟨R₁, hR₁, hd, g, by rw [hπ]; exact subset_spanIn _ _ rfl, rfl⟩

theorem hasCoeffsIn_spanIn_mapCoeffs_C_mul (i : K →ₐ[k] K') {n : ℕ} (u : MvPowerSeries (Fin n) K) {R₁ : Subalgebra k K}
    {R' : Subalgebra k K'} (hu : HasCoeffsIn (R₁ : Set K) u) (hRR : R₁.map i ≤ R') (g : K) :
    HasCoeffsIn (spanIn R' {i g}) (mapCoeffs i (C g * u)) := by
  intro d
  rw [coeff_mapCoeffs, coeff_C_mul, map_mul]
  exact mem_spanIn_singleton.mpr ⟨i (coeff d u), hRR ⟨_, hu d, rfl⟩, mul_comm _ _⟩

end CubeFamilyLifts

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts in
theorem cubeFamilyLifts (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hKp : PreservationProperties k)
    (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hAB : CarrierBaseChange k) (hChF : ChainProperties k) (hCubeChartsOverChart : CubeChartsOverChart k) : CubeFamilyLifts k := by
  intro A K' _ _ i ι _ v N j' F' hQ hX hπ m hm
  obtain ⟨m', lab, A₁, gs, P1, P2, P3, P4, P5, P6, P7, P8⟩ :=
    exists_presentationFamily_monomialCube hB hV hKp hSA hPowerSeriesHomExtensionLaws hAB hChF hCubeChartsOverChart A i ι v N F' hQ hX m hm
  have hpull : ∀ s, ∀ R' ∈ F'.X, R' ∈ spec (m'.A s) → ∃ R₁ ∈ spec (A₁ s), Dominates R' (R₁.map i) ∧
      IsLocalizationOf (m'.A s) R' ∧ pullback F'.X F'.π R' = spanIn R' {i (gs s)} := by
    intro s R' hR' hs
    obtain ⟨hl, hlo⟩ := hB.spec_iff.mp hs
    rw [P2 s] at hs
    obtain ⟨-, R₁, hR₁, hd⟩ := hs
    have hR₁X : R₁ ∈ A.F.X := (m.chart (lab s)).2.1 (P3 s hR₁)
    exact ⟨R₁, hR₁, hd, hlo, pullback_pullbackIdeal_eq_spanIn hV i A.F.var F'.var hπ hR₁X hR' hl hd (P4 s R₁ hR₁)⟩
  refine ⟨m', fun R' hR' => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p' hp'
    rw [hChF.at_iff m' F'.var hR'] at hp'
    obtain ⟨s, rfl, hs⟩ := hp'
    rw [P2 s] at hs
    obtain ⟨-, R₁, hR₁, hd⟩ := hs
    refine ⟨m.p (lab s), ⟨lab s, rfl, R₁, P3 s hR₁, dominates_comap i hd⟩, ?_⟩
    rw [P1 s]; exact liftPres_inducesFixingVariables hPowerSeriesHomExtensionLaws i v N hQ _
  · intro p hp
    have hR'm : R' ∈ monomialCube i A.F.X A.F.π v N := hX ▸ hR'
    obtain ⟨R, hRX, hdom, hspec⟩ := hR'm
    have hl : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    rw [hChF.at_dom m A.F.var hRX (isLocalSubalgebra_comap i hl) (dominates_comap i hdom), hChF.at_iff m A.F.var hRX] at hp
    obtain ⟨l, rfl, hRl⟩ := hp
    obtain ⟨s, rfl, hRs⟩ := P8 l R hRl
    refine ⟨m'.p s, ⟨s, rfl, R', ?_, dominates_refl R'⟩, ?_⟩
    · rw [P2 s]; exact ⟨hX ▸ hR', R, hRs, hdom⟩
    · rw [P1 s]; exact liftPres_inducesFixingVariables hPowerSeriesHomExtensionLaws i v N hQ _
  · intro R' hR' p' hp' f hf
    rw [hChF.at_iff m' F'.var hR'] at hp'
    obtain ⟨s, rfl, hs⟩ := hp'
    obtain ⟨R₁, hR₁, hd, hlo, hpe⟩ := hpull s R' hR' hs
    rw [hpe] at hf ⊢
    have hk : Preserves (m'.p s).τ (R' : Set K') := hKp.kloc (m'.p s).τ (m'.p s).id0 (P7 s) hlo
    have hgen : ∀ x ∈ ({i (gs s)} : Set K'), HasCoeffsIn (spanIn R' {i (gs s)}) ((m'.p s).τ x) := by
      rintro x rfl
      rw [P1 s, liftPres_expansion_map]
      obtain ⟨u, hu, -, hτ⟩ := P6 s
      rw [hτ]
      exact hasCoeffsIn_spanIn_mapCoeffs_C_mul i u (fun d => (hB.spec_iff.mp hR₁).2.1 (hu d)) hd.1 (gs s)
    intro d
    exact mem_integralClosureIdeal_of_mem_spanIn (by rw [spanIn_spanIn]; exact hKp.kspan (m'.p s).τ hk hgen f hf d)
  · intro s
    rw [P1 s, liftPres_radius]
    rcases A.c.rad m hm (lab s) with h0 | hmono
    · left; rw [h0, map_zero]
    · right
      intro R' hR'
      have hR'X : R' ∈ F'.X := (m'.chart s).2.1 hR'
      obtain ⟨R₁, hR₁, hd, -, hpe⟩ := hpull s R' hR'X hR'
      have hR₁m := P3 s hR₁
      have hT := hmono R₁ hR₁m
      have hR₁X : R₁ ∈ A.F.X := (m.chart (lab s)).2.1 hR₁m
      have hp1 : pullback A.F.X A.F.π R₁ = spanIn R₁ {gs s} := by
        rw [pullback_eq_spanIn hV A.F.var hR₁X (hB.spec_iff.mp hR₁m).1, P4 s R₁ hR₁, spanIn_spanIn]
      have hg : gs s ∈ radicalIn R₁ {(m.p (lab s)).T} := hT.2.2 (by rw [hp1]; exact subset_spanIn _ _ rfl)
      obtain ⟨hgR, n, hn⟩ := hg
      obtain ⟨t, ht, he⟩ := mem_spanIn_singleton.mp hn
      refine ⟨hd.1 ⟨_, hT.1, rfl⟩, fun h0 => hT.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0), ?_⟩
      rw [hpe]
      intro y hy
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hy
      refine ⟨R'.mul_mem hr (hd.1 ⟨_, hgR, rfl⟩), n, mem_spanIn_singleton.mpr ⟨r ^ n * i t,
        R'.mul_mem (R'.pow_mem hr n) (hd.1 ⟨t, ht, rfl⟩), ?_⟩⟩
      rw [mul_pow, ← map_pow, he, map_mul]; ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeFamilyLift
