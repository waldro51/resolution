module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundFromGaussPoint
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionBoundOnRestriction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords

@[expose] public section

section RestrictionPresentationWords

section WordExpansionEquiv

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionReindexing
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr {α β α' β' : Type} (a : α ≃ α') (b : β ≃ β') (d : (α ⊕ β) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d) =
      (Finsupp.equivMapDomain a (Finsupp.sumFinsuppEquivProdFinsupp d).1,
        Finsupp.equivMapDomain b (Finsupp.sumFinsuppEquivProdFinsupp d).2) := by
  ext x <;> simp [Finsupp.equivMapDomain_apply]

theorem exists_forall₂_of_forall₂ {α β γ δ : Type*} {R1 : α → β → Prop} {R2 : α → γ → Prop}
    {R3 : β → δ → Prop} {R4 : γ → δ → Prop}
    (H : ∀ m m' p, R1 m m' → R2 m p → ∃ p', R3 m' p' ∧ R4 p p') :
    ∀ {M : List α} {M' : List β} {l : List γ}, List.Forall₂ R1 M M' → List.Forall₂ R2 M l →
      ∃ l' : List δ, List.Forall₂ R3 M' l' ∧ List.Forall₂ R4 l l' := by
  intro M M' l h1 h2
  induction h1 generalizing l with
  | nil => cases h2; exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | @cons m m' M M' hm _ ih =>
    cases h2 with
    | cons hp hl =>
      obtain ⟨p', h3, h4⟩ := H _ _ _ hm hp
      obtain ⟨l', h5, h6⟩ := ih hl
      exact ⟨p' :: l', List.Forall₂.cons h3 h5, List.Forall₂.cons h4 h6⟩

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_equiv_wordExpansion_of_inducesPresentation (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') :
    ∀ {l : List (LocalPresentation k K)} {l' : List (LocalPresentation k K')}, List.Forall₂ (InducesPresentation ξ ρ) l l' →
      ∃ e : (wordExpansion l).σ ≃ (wordExpansion l').σ, ∀ f : ξ, ∀ d, ∃ h : coeff d ((wordExpansion l).τ f) ∈ ξ,
        coeff (Finsupp.equivMapDomain e d) ((wordExpansion l').τ (ρ f)) = ρ ⟨_, h⟩ := by
  intro l l' hl
  induction hl with
  | nil =>
    refine ⟨Equiv.refl Empty, fun f d => ?_⟩
    have hd : d = 0 := Subsingleton.elim (α := Empty →₀ ℕ) d 0
    subst hd
    have h0 : coeff (0 : Empty →₀ ℕ) ((wordExpansion (k := k) ([] : List (LocalPresentation k K))).τ (f : K)) = f := by
      show coeff 0 (C (f : K)) = _
      simp
    refine ⟨h0 ▸ f.2, ?_⟩
    have hf : ρ ⟨_, h0 ▸ f.2⟩ = ρ f := congrArg ρ (Subtype.ext h0)
    refine Eq.trans ?_ hf.symm
    have hz : Finsupp.equivMapDomain (Equiv.refl Empty) (0 : Empty →₀ ℕ) = 0 :=
      Finsupp.equivMapDomain_zero
    show coeff (Finsupp.equivMapDomain (Equiv.refl Empty) (0 : Empty →₀ ℕ)) (C (ρ f)) = ρ f
    rw [hz]
    simp
  | @cons p p' l l' hp _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨hN, -, -, hτ⟩ := hp
    refine ⟨Equiv.sumCongr (finCongr hN.symm) e, fun f d => ?_⟩
    obtain ⟨h2, e2⟩ := he f (Finsupp.sumFinsuppEquivProdFinsupp d).2
    obtain ⟨h1, e1⟩ := hτ ⟨_, h2⟩
      (Finsupp.equivMapDomain (finCongr hN.symm) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
    have hd1 : Finsupp.equivMapDomain (finCongr hN)
        (Finsupp.equivMapDomain (finCongr hN.symm) (Finsupp.sumFinsuppEquivProdFinsupp d).1) =
          (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
      ext i; simp [Finsupp.equivMapDomain_apply]
    have hw : coeff d ((wordExpansion (p :: l)).τ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
        (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((wordExpansion l).τ f))) := rfl
    have hmem : coeff d ((wordExpansion (p :: l)).τ f) ∈ ξ := by rw [hw, ← hd1]; exact h1
    refine ⟨hmem, ?_⟩
    have key : coeff (Finsupp.equivMapDomain (finCongr hN.symm) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (p'.τ (coeff (Finsupp.equivMapDomain e (Finsupp.sumFinsuppEquivProdFinsupp d).2)
          ((wordExpansion l').τ (ρ f)))) = ρ ⟨_, hmem⟩ := by
      rw [e2, e1]
      congr 1
      apply Subtype.ext
      exact congrArg (fun q => coeff q
        (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((wordExpansion l).τ f)))) hd1
    have hs := sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr (finCongr hN.symm) e d
    have := congrArg (fun q : (Fin p'.N →₀ ℕ) × ((wordExpansion l').σ →₀ ℕ) =>
      coeff q.1 (p'.τ (coeff q.2 ((wordExpansion l').τ (ρ f))))) hs
    exact this.trans key
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.WordExpansionReindexing

end WordExpansionEquiv

section RestrictionPresentationWords

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem restrictionWordsExist : RestrictionWordsExist k := by
  intro A K' _ _ F' c' ξ ρ φ hR z' hz' z hB l hl
  obtain ⟨l₀, rfl, hl₀⟩ := hl
  obtain ⟨l₀', h3, h4⟩ := WordExpansionReindexing.exists_forall₂_of_forall₂
    (R3 := fun (m' : PresentationFamily F'.X) p' => p' ∈ m'.presentationsAt z') (R4 := InducesPresentation ξ ρ)
    (fun m m' p h1 h2 => (h1 z' hz' z hB).2 p h2) hR.lifts hl₀
  obtain ⟨e, he⟩ := WordExpansionReindexing.exists_equiv_wordExpansion_of_inducesPresentation ξ ρ (List.Forall₂.cons hR.tor h4)
  exact ⟨c'.tor :: l₀', ⟨l₀', rfl, h3⟩, e, he⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end RestrictionPresentationWords

end RestrictionPresentationWords

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codimLEOnRestriction_of_transverseCutProperties (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointProperties k) (hCh : BallFamilies.ChainProperties k) (hSA : BallFamilies.PowerSeriesMapProperties k)
    (hGD : BallFamilies.GoodnessDescendsFromGenericTranslate k) (hKp : BallFamilies.PreservationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hP : BirationalSubalgebras.ValuativePointProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hNb : BirationalSubalgebras.NormalizedBlowupProperties k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k)
    (hSnc : GaussPointCharts.RegularParameterProperties k) (hRB : GaussPointCharts.ClosureNormalizationProperties k) (hCB : GaussPointCharts.TransverseCutProperties k) : CodimLEOnRestriction k := by
  have hCod := codimLEIffRankEverywhere_of_gaussPointExistsUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointExistsUnique
  have hRank := codimLEOfRankCodim_of_gaussPointExistsUnique k hGaussPointExistsUnique hGam hM hI
  have hWord := restrictionWordsExist k
  exact codimLEOnRestriction_of_codimLEOfRankCodim k hB hV hM hCh hSA hSnc hRB hCB hCod hRank hWord
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
