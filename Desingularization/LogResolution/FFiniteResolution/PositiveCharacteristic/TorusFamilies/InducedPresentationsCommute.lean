module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt

@[expose] public section

section CompExpansionCoeff

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationsCommute
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem mapCoeffs_eq_map (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) :
    mapCoeffs i F = MvPowerSeries.map (i : K →+* K') F := by
  ext d
  rw [coeff_mapCoeffs, coeff_map]
  rfl

theorem mapCoeffs_X (i : K →ₐ[k] K') {σ : Type} (s : σ) : mapCoeffs i (X s : MvPowerSeries σ K) = X s := by
  rw [mapCoeffs_eq_map, map_X]

theorem coeff_compExpansion {L : Type u} [Field L] {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    coeff d (compExpansion τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) := rfl

theorem compExpansion_map_eq_mapCoeffs (i : K →ₐ[k] K') {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (τ₁' : K' → MvPowerSeries σ₁ K') (τ₂' : K' → MvPowerSeries σ₂ K')
    (h₁ : ∀ x, τ₁' (i x) = mapCoeffs i (τ₁ x)) (h₂ : ∀ x, τ₂' (i x) = mapCoeffs i (τ₂ x)) (x : K) :
    compExpansion τ₁' τ₂' (i x) = mapCoeffs i (compExpansion τ₁ τ₂ x) := by
  ext d
  rw [coeff_compExpansion, coeff_mapCoeffs, coeff_compExpansion, h₂, coeff_mapCoeffs, h₁, coeff_mapCoeffs]

theorem sumFinsuppEquivProdFinsupp_eq_zero_iff {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    ((Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) ↔ d = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    ext s
    cases s with
    | inl x =>
      have := congrArg (fun g => g x) h1
      simpa using this
    | inr y =>
      have := congrArg (fun g => g y) h2
      simpa using this
  · rintro rfl
    constructor <;> ext <;> simp

theorem compExpansion_C {L : Type u} [Field L] {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (c : L) (hz : τ₁ 0 = 0) (h₁ : τ₁ c = C c) (h₂ : τ₂ c = C c) :
    compExpansion τ₁ τ₂ c = C c := by
  classical
  ext d
  rw [coeff_compExpansion, h₂, coeff_C, coeff_C]
  by_cases hd : d = 0
  · have := (sumFinsuppEquivProdFinsupp_eq_zero_iff d).2 hd
    rw [if_pos this.2, h₁, coeff_C, if_pos this.1, if_pos hd]
  · rw [if_neg hd]
    split_ifs with h2
    · rw [h₁, coeff_C, if_neg]
      intro h1
      exact hd ((sumFinsuppEquivProdFinsupp_eq_zero_iff d).1 ⟨h1, h2⟩)
    · rw [hz, map_zero]

theorem coeff_renameEquiv {L : Type u} [Field L] {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries σ L) (d : τ →₀ ℕ) :
    coeff d (renameEquiv L e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext t
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    simp
  conv_lhs => rw [hd]
  rw [renameEquiv_apply]
  exact coeff_embDomain_rename e.toEmbedding F _

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationsCommute

end CompExpansionCoeff

section SeriesCommute

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationsCommute
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem constantCoeff_sumElim_eq_zero {L : Type u} [Field L] {σ₁ σ₂ : Type} (g : σ₂ → MvPowerSeries (σ₁ ⊕ σ₂) L)
    (hg : ∀ j, ∀ d : (σ₁ ⊕ σ₂) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g j) = 0) :
    ∀ s, constantCoeff (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) L)) g s) = 0 := by
  intro s
  cases s with
  | inl j => simp
  | inr j =>
    simp only [Sum.elim_inr]
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hg j 0 (by ext; simp)

theorem seriesCommute_of_map (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') {ι : Type} (v : ι → K')
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    {σ₁ σ₂ : Type} [Finite σ₁] [Finite σ₂] (R : Subalgebra k K) (R' : Subalgebra k K') (hR : R.map i ≤ R')
    (τ₁ : PowerSeriesHom k K σ₁) (τ₂ : PowerSeriesHom k K σ₂) (τ₁' : PowerSeriesHom k K' σ₁) (τ₂' : PowerSeriesHom k K' σ₂)
    (h₁ : ∀ x, τ₁' (i x) = mapCoeffs i (τ₁ x)) (h₂ : ∀ x, τ₂' (i x) = mapCoeffs i (τ₂ x))
    (hv₁ : ∀ a, τ₁' (v a) = C (v a)) (hv₂ : ∀ a, τ₂' (v a) = C (v a)) :
    SeriesCommute R τ₁ τ₂ → SeriesCommute R' τ₁' τ₂' := by
  rintro ⟨g, hg1, hg2, hg⟩
  refine ⟨fun j => mapCoeffs i (g j), ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · intro d
      rw [coeff_mapCoeffs]
      exact hR (Subalgebra.mem_map.2 ⟨_, (hg1 j).1 d, rfl⟩)
    · intro d hd
      rw [coeff_mapCoeffs, (hg1 j).2 d hd, ← coeff_mapCoeffs, mapCoeffs_X]
  · intro j d hd
    rw [coeff_mapCoeffs, hg2 j d hd, map_zero]
  · have hg2' : ∀ j, ∀ d : (σ₁ ⊕ σ₂) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 →
        coeff d (mapCoeffs i (g j)) = 0 := by
      intro j d hd; rw [coeff_mapCoeffs, hg2 j d hd, map_zero]
    have hcs := hasSubst_of_constantCoeff_zero (constantCoeff_sumElim_eq_zero g hg2)
    have hc's := hasSubst_of_constantCoeff_zero (constantCoeff_sumElim_eq_zero (fun j => mapCoeffs i (g j)) hg2')
    have hcc : (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) K')) (fun j => mapCoeffs i (g j))) =
        fun s => (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) K)) g s).map (i : K →+* K') := by
      funext s
      cases s with
      | inl j => simp [map_X]
      | inr j => simp [mapCoeffs_eq_map]
    obtain ⟨Φ₁, hΦ₁⟩ := hA.exists_powerSeriesHom_compose τ₂' τ₁'
    obtain ⟨Φ₂, hΦ₂⟩ := hA.exists_powerSeriesHom_compose τ₁' τ₂'
    let Ψ₁ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ₁ ⊕ σ₂) K' :=
      ((renameEquiv K' (Equiv.sumComm σ₂ σ₁)).toAlgHom.restrictScalars (⊥ : Subfield k)).comp Φ₁
    let Ψ₂ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ₁ ⊕ σ₂) K' :=
      ((substAlgHom hc's).restrictScalars (⊥ : Subfield k)).comp Φ₂
    have hΨ₁ : ∀ f, Ψ₁ f = renameEquiv K' (Equiv.sumComm σ₂ σ₁) (compExpansion τ₂' τ₁' f) := by
      intro f; rw [← hΦ₁]; rfl
    have hΨ₂ : ∀ f, Ψ₂ f = subst (Sum.elim (fun j => (X (Sum.inl j) : MvPowerSeries (σ₁ ⊕ σ₂) K'))
        (fun j => mapCoeffs i (g j))) (compExpansion τ₁' τ₂' f) := by
      intro f; rw [← hΦ₂, ← substAlgHom_apply hc's]; rfl
    have key : Ψ₁ = Ψ₂ := by
      have : IsDomain (MvPowerSeries (σ₁ ⊕ σ₂) K') := NoZeroDivisors.to_isDomain _
      have hagree : ∀ f ∈ Set.range i ∪ Set.range v, Ψ₁ f = Ψ₂ f := by
        rintro f (⟨x, rfl⟩ | ⟨a, rfl⟩)
        · rw [hΨ₁, hΨ₂, compExpansion_map_eq_mapCoeffs i τ₂ τ₁ τ₂' τ₁' h₂ h₁, compExpansion_map_eq_mapCoeffs i τ₁ τ₂ τ₁' τ₂' h₁ h₂, mapCoeffs_eq_map, mapCoeffs_eq_map, hcc,
            ← map_subst hcs, ← hg x]
          ext d
          rw [coeff_renameEquiv, coeff_map, Equiv.sumComm_symm]
          rfl
        · rw [hΨ₁, hΨ₂, compExpansion_C _ _ _ (map_zero _) (hv₂ a) (hv₁ a), compExpansion_C _ _ _ (map_zero _) (hv₁ a) (hv₂ a),
            subst_C]
          exact (renameEquiv K' (Equiv.sumComm σ₂ σ₁)).commutes (v a)
      exact hB.algHom_ext_of_eq_on_algebraMap (Set.range i ∪ Set.range v) Ψ₁ Ψ₂ hgen
        (fun c => hagree _ (Or.inl ⟨algebraMap k K c, i.commutes c⟩)) hagree
    intro f
    rw [← hΨ₂, ← key]
    ext d
    rw [hΨ₁]
    have h := coeff_renameEquiv (Equiv.sumComm σ₂ σ₁) (compExpansion τ₂' τ₁' f) d
    rw [Equiv.sumComm_symm] at h
    exact h.symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationsCommute

end SeriesCommute

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace InducedPresentationsCommute
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem expansion_map_eq_mapCoeffs (i : K →ₐ[k] K') (p : LocalPresentation k K) (τ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin p.N) K')
    (hτ : ∀ f : (⊤ : Subalgebra k K), ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain (finCongr (rfl : p.N = p.N)) d)
      (p.τ f) ∈ (⊤ : Subalgebra k K),
      coeff d (τ ((i.comp (Subalgebra.val ⊤)) f)) = (i.comp (Subalgebra.val ⊤)) ⟨_, hf⟩) :
    ∀ x, τ (i x) = mapCoeffs i (p.τ x) := by
  intro x
  ext d
  obtain ⟨_, hd⟩ := hτ ⟨x, trivial⟩ d
  rw [coeff_mapCoeffs]
  simpa using hd

end InducedPresentationsCommute

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem inducedPresentationsCommute (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : InducedPresentationsCommute k := by
  intro K K' _ _ _ _ i ι _ v N R R' p q p' q' hQ hR hC hp hq
  rcases p' with ⟨Np, τp, _, _, _, _⟩
  rcases q' with ⟨Nq, τq, _, _, _, _⟩
  obtain ⟨⟨hpN, -, -, hpτ⟩, hpv⟩ := hp
  obtain ⟨⟨hqN, -, -, hqτ⟩, hqv⟩ := hq
  dsimp only at hpN hqN hpτ hqτ hpv hqv
  subst hpN
  subst hqN
  exact InducedPresentationsCommute.seriesCommute_of_map hA hB i v hQ.2.2 R R' hR p.τ q.τ τp τq (InducedPresentationsCommute.expansion_map_eq_mapCoeffs i p τp hpτ)
    (InducedPresentationsCommute.expansion_map_eq_mapCoeffs i q τq hqτ) hpv hqv hC

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
