module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadicalInUnits

@[expose] public section

section SncLocusInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem isStableIdeal_complementIdeal_of_descends (hStability : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheaf : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (c : PresentationChain F V)
    (P : Subalgebra k K → Prop) (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByGradedCharts V)
    (hopen : IsOpenIn {R ∈ W | P R} W) (hoff : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → P R)
    (hdesc : ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → P ξ → P z) :
    (c.IsStableIdeal V (complementIdeal V {R ∈ V | P R}) ∧ IsStrictlyStable c V (complementIdeal V {R ∈ V | P R})) ∧ F.G.IsCoveredByGradedCharts {R ∈ V | P R} := by
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hset : {R ∈ V | P R} = V ∩ {R ∈ W | P R} := by
    ext R
    exact ⟨fun h => ⟨h.1, hVW.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hUV : IsOpenIn {R ∈ V | P R} V := by
    refine isOpenIn_of_subset (W := W) ?_ (fun R hR => hR.1)
    rw [hset]
    exact hVar.inter hVW hopen
  have htop := hVar.top hVvar
  have hUne : ({R ∈ V | P R} : BirationalSpace k K).Nonempty := by
    refine ⟨⊤, htop, hoff ⊤ htop ?_⟩
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hIdealSheaf.at_pt hVV hQV.1 htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact mul_mem_spanIn Algebra.mem_top (Submodule.subset_span hfT)
  have hcl := hStability.compl c hVvar hVi hUV hUne
    (fun z hz p hp ξ hg hξ => ⟨hz, hdesc z hz p hp ξ hg hξ.1 hξ.2⟩)
  refine ⟨⟨⟨⟨hcl.1.1, (hIdealSheaf.compl hVvar hUV hUne).2.2 F.G hVi hcl.2, ?_⟩, ?_⟩, hcl.1⟩, hcl.2⟩
  · intro R hR f hf
    have hfR : f ∈ R := (hIdealSheaf.at_pt hVV hQV.1 hR).1 hf
    have hmem : f ∈ complementIdeal V {R ∈ V | P R} R := by
      refine ⟨hfR, fun R' hR' hle hnU => ⟨hle hfR, fun hU => hnU ⟨hR', hoff R' hR' ?_⟩⟩⟩
      rw [hIdealSheaf.gen hVvar hQV.1 hR hR' hle, ← inv_mul_cancel₀ hU.2.1]
      exact mul_mem_spanIn hU.2.2 (Submodule.subset_span hf)
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hmem⟩
  · intro m hm R hR p hp f hf d
    exact hIcl.span.2.2.1 (Submodule.subset_span (hcl.1.2 R hR p (Or.inr ⟨m, hm, hp⟩) f hf d))

theorem exists_logCoordinates_of_isGenericTranslate (hChF : ChainProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheaf : IdealSheafProperties k) (hGD : GoodnessDescendsFromGenericTranslate k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByGradedCharts V) :
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → ∀ C : LogCoordinates ξ (pullback F.X F.π ξ),
      ∃ C' : LogCoordinates z (pullback F.X F.π z), ∃ h : C'.r = C.r, ∀ a, a ∈ C'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ C.Q := by
  intro z hz p hp ξ hg hξ C
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hPt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hVar.pt hVvar hz
    exact ⟨A, hA, hzA⟩
  have hat := hIdealSheaf.at_pt hVV hQV.1 hz
  have hle : z ≤ ξ := ((hVar.gen hVvar hz).mp hg.1).2
  obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
  exact (hGD p.τ z ξ (pullback F.X F.π) p.id0 hPt (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hz hp).1 hg hat.1
    ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ (hIdealSheaf.gen hVvar hQV.1 hz hξ hle)
    ((hChF.pi c hW hVW hVi).2 z hz p hp).1).2.2.2 C

theorem goodSncLocusInvariant (hChF : ChainProperties k) (hStability : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheaf : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) (hGO : GoodLocusIsOpen k) : GoodSncLocusInvariant k := by
  intro K _ _ j F W V c hW hVW hne hVi
  have hWv := hModel.var hW
  have hGOW := hGO K j F W hW
  have hds := exists_logCoordinates_of_isGenericTranslate k hChF hModel hVar hIdealSheaf hGD c hW hVW hne hVi
  have hgood : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → IsLogRegular (pullback F.X F.π) R := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := (hWv.2.2.2.2.2 R).mp ⟨hVW.1 hR, h1⟩
    show Nonempty (LogCoordinates R (pullback F.X F.π R))
    rw [hIdealSheaf.pull_self F.var F.idl hRX]
    exact F.reg R hRX h1'
  have hG := isStableIdeal_complementIdeal_of_descends k hStability hModel hVar hIdealSheaf hIcl c (IsLogRegular (pullback F.X F.π)) hW hVW hne hVi hGOW.1 hgood
    (fun z hz p hp ξ hg hξ ⟨C⟩ => by
      obtain ⟨C', -⟩ := hds z hz p hp ξ hg hξ C
      exact ⟨C'⟩)
  have hS := isStableIdeal_complementIdeal_of_descends k hStability hModel hVar hIdealSheaf hIcl c (IsSimpleNormalCrossingsAt (pullback F.X F.π)) hW hVW hne hVi hGOW.2.2
    (fun R hR h1 => by
      obtain ⟨C⟩ := hgood R hR h1
      exact ⟨C, mem_monoid_iff_nonneg_of_one_mem C h1⟩)
    (fun z hz p hp ξ hg hξ ⟨C, hC⟩ => by
      obtain ⟨C', h, hiff⟩ := hds z hz p hp ξ hg hξ C
      refine ⟨C', fun a => (hiff a).trans ((hC _).trans ⟨fun H i => ?_, fun H i => H _⟩)⟩
      simpa using H (Fin.cast h i))
  exact ⟨hG.1, hS.1, hS.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting

end SncLocusInvariance

section RadiusUnitLocus

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_mul {R : Subalgebra k K} {T x : K} (hT : T ∈ R) (hx : x ∈ R) (h : IsUnitIn R (T * x)) : IsUnitIn R T := by
  have hT0 : T ≠ 0 := by rintro rfl; exact h.2.1 (zero_mul x)
  have hx0 : x ≠ 0 := by rintro rfl; exact h.2.1 (mul_zero T)
  refine ⟨hT, hT0, ?_⟩
  have : T⁻¹ = x * (T * x)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hx h.2.2

end

variable (k : Type u) [Field k]

theorem radiusUnitLocus_isOpenIn_and_descends (hChF : ChainProperties k) (hBase : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j}
    {W V : BirationalSpace k K} (c : PresentationChain F V) (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hVi : F.G.IsCoveredByGradedCharts V)
    (hVvar : IsNormalSeparatedVariety V) (m : PresentationFamily V) (hm : m ∈ c.M) :
    IsOpenIn {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} V ∧
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} →
      z ∈ {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} := by
  refine ⟨⟨fun S hS => hS.1, fun S hS => ?_⟩, fun z hz p hp ξ hg hξ => ?_⟩
  · obtain ⟨hSV, q, hq, hU⟩ := hS
    obtain ⟨i, rfl, hSA⟩ := (hChF.at_iff m hVvar hSV).mp hq
    have hch := m.chart i
    have hTA : (m.p i).T ∈ m.A i := hch.2.2.1.1
    obtain ⟨hB, hspec⟩ := hBase.away_chart hch.1 hTA hU.2.1
    refine ⟨_, hB, ?_, ?_⟩
    · rw [hspec]; exact ⟨hSA, hU⟩
    · rw [hspec]
      rintro S' ⟨hS'A, hU'⟩
      have hS'V : S' ∈ V := hch.2.1 hS'A
      exact ⟨hS'V, m.p i, (hChF.at_iff m hVvar hS'V).mpr ⟨i, rfl, hS'A⟩, hU'⟩
  · obtain ⟨hξV, q', hq', hU'⟩ := hξ
    obtain ⟨q, hq⟩ := hChF.at_ne m hVvar hz
    obtain ⟨i, rfl, hzA⟩ := (hChF.at_iff m hVvar hz).mp hq
    obtain ⟨i', rfl, -⟩ := (hChF.at_iff m hVvar hξV).mp hq'
    have hTT : (m.p i').T = (m.p i).T := (hChF.T_eq m i' i).1
    rw [hTT] at hU'
    have hTz : (m.p i).T ∈ z := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hz (Or.inr ⟨m, hm, hq⟩)).2.1
    obtain ⟨d, hd⟩ := (hg.2 _ hTz).mp hU'
    have hT0 : (m.p i).T ≠ 0 := hU'.2.1
    have hMono : (m.p i).T ∈ monomials (pullback F.X F.π) z := by
      rcases c.rad m hm i with h0 | h
      · exact absurd h0 hT0
      · exact h z hzA
    obtain ⟨u, hu, -, hτ⟩ := ((hChF.pi c hW hVW hVi).2 z hz p hp).2 _ hMono
    rw [hτ, MvPowerSeries.coeff_C_mul] at hd
    exact ⟨hz, m.p i, hq, isUnitIn_of_mul hTz (hu d) hd⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting

end RadiusUnitLocus

section LogRegularNormalizedBlowup

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem isLogRegular_normalizedBlowup_of_isUnitIn_radius (hChF : ChainProperties k) (hStabilityProperties : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hBase : SubalgebraSpecProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hNormalizedBlowupUniversal : NormalizedBlowupUniversalProperties k) (hMM : TaylorCoeffIdealMonomial k) (hST : TaylorSubstitutionOfLogSubmersive k)
    (hML : MonomialOverNormalizedChart k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hVi : F.G.IsCoveredByGradedCharts V) (J : IdealSheaf k K) (hJ : c.IsStableIdeal V J) :
    ∀ R ∈ normalizedBlowup V J, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, IsUnitIn R p.T → IsLogRegular (pullback F.X F.π) R ∧
      ∀ R₀ ∈ V, Dominates R R₀ → IsMonomialLocalizationOver (pullback F.X F.π) R₀ R := by
  intro R hRN m hm p hp hU
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW ⟨R₀, hR₀V⟩
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hp₀ : p ∈ m.presentationsAt R₀ := by rw [← hChF.at_dom m hVvar hR₀V hRloc hdom]; exact hp
  have hU₀ : IsUnitIn R₀ p.T := by
    have hT : p.T ∈ R₀ := (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hR₀V (Or.inr ⟨m, hm, hp₀⟩)).2.1
    by_contra hn
    exact (hdom.2 ⟨hT, hn⟩).2 hU
  set U : BirationalSpace k K := {S ∈ V | ∃ q ∈ m.presentationsAt S, IsUnitIn S q.T} with hUdef
  have hR₀U : R₀ ∈ U := ⟨hR₀V, p, hp₀, hU₀⟩
  obtain ⟨hUV, hclos⟩ := radiusUnitLocus_isOpenIn_and_descends k hChF hBase c hW hVW hVi hVvar m hm
  have hUvar := hVar.openVar K U V hVvar hUV ⟨R₀, hR₀U⟩
  have hUW : IsOpenIn U W := ⟨fun S hS => hVW.1 hS.1, hUV.2⟩
  have hUi := (hStabilityProperties.compl c hVvar hVi hUV ⟨R₀, hR₀U⟩ hclos).2
  have hsubm : ∀ S ∈ U, ∃ q ∈ m.presentationsAt S, IsLogSubmersive (pullback F.X F.π) S (wordExpansion [c.tor, q]) := by
    rintro S ⟨hSV, q, hq, hUq⟩
    exact ⟨q, hq, c.unit m hm S hSV q hq hUq⟩
  have hgoodU : ∀ S ∈ U, IsLogRegular (pullback F.X F.π) S := by
    intro S hS
    obtain ⟨q, -, C, -⟩ := hsubm S hS
    exact ⟨C⟩
  have hQU : F.IsAdmissibleIdeal U J := isAdmissibleIdeal_of_subset hJ.1 (fun S hS => hS.1)
  obtain ⟨MI, -, hMI, hlog⟩ := hMM K j F W U J hW hUW hUi hgoodU hQU
  have hInvJ : IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hInvπ := (hChF.pi c hW hVW hVi).1
  have hEqvV : IsEquivariant c V := (hChF.isEquivariant_and_blowup_of_isStable c hVvar hVi hInvJ).1
  have hSJ := (hStabilityProperties.icl_rad c hVvar hVi hEqvV hInvJ).1
  have hSπ := (hStabilityProperties.icl_rad c hVvar hVi hEqvV hInvπ).2
  have hmono : ∀ S ∈ U, IsMonomialIdeal (pullback F.X F.π) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) S := by
    intro S hS
    have hSV : S ∈ V := hS.1
    obtain ⟨q, hq, hsub⟩ := hsubm S hS
    obtain ⟨c₀, τ₀, hmv, hTay, -⟩ := (hMI S hS).1
    obtain ⟨τ, hτ, hτmv⟩ := hPowerSeriesMapProperties.word_hom [c.tor, q]
    have hmem : ∀ q' ∈ [c.tor, q], IsMember c S q' := by
      intro q' hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨m, hm, hq⟩
    have hτeq : (τ : K → MvPowerSeries _ K) = (wordExpansion [c.tor, q]).τ := funext hτ
    have hkS : Preserves τ S := by
      rw [hτeq]
      exact hPowerSeriesMapProperties.word_keeps _ S.zero_mem (fun q' hq' => (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hSV (hmem q' hq')).1)
    have hat := hIdealSheafProperties.at_pt hVV hQV.1 hSV
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    have hkrad : Preserves τ (radicalIn S (pullback F.X F.π S)) := by
      rw [hτeq]
      exact hPowerSeriesMapProperties.word_keeps _ ⟨S.zero_mem, 1, by rw [pow_one]; exact (Submodule.span S _).zero_mem⟩
        (fun q' hq' => hSπ.2 S hSV q' (hmem q' hq'))
    have hST' := hST (pullback F.X F.π) S c₀ τ₀ (by obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSpecEq⟩)
      hat.1 ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ hmv hTay _ τ hτ hτmv hkS
      (fun g hg => hkrad g ⟨hat.1 hg, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩)
    have hPt : IsPoint S := by obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt hVvar hSV; exact ⟨B, hB, hSpecEq⟩
    have hJS : J S ⊆ S := (hIdealSheafProperties.at_pt hVV hJ.1.1 hSV).1
    have hsubS : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal S (J S) ⊆ S := fun x hx => (hIcl.sub (hBase.pt hPt).2.1 hJS hx).1
    exact (hST'.2.2 hsub).2 (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal S (J S)) hsubS hIcl.span.1 (by
      rw [hτeq]
      exact hPowerSeriesMapProperties.word_keeps _ (hIcl.span.2.2.1 (Submodule.span S _).zero_mem)
        (fun q' hq' => hSJ.2 S hSV q' (hmem q' hq')))
  have hlb : IsLogBlowup (pullback F.X F.π) U (normalizedBlowup U (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J)) := ⟨Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J, hIcl.idl hQU.1, hmono, rfl⟩
  have hRU : R ∈ normalizedBlowup U (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) := by
    rw [← hNormalizedBlowupUniversal.icl hUvar hQU.1 (hIcl.idl hQU.1) (fun S _ => hIcl.span.2.2.2.symm),
      (hNormalizedBlowupProperties.res hVvar hJ.1.1 hUV).1]
    exact ⟨hRN, R₀, hR₀U, hdom⟩
  refine ⟨(hlog _ hlb R hRU).1, fun R₁ hR₁ hd₁ => ?_⟩
  obtain rfl : R₁ = R₀ := hVar.dom_eq hVvar hR₁ hR₀V hRloc hd₁ hdom
  have hPt₀ : IsPoint R₁ := by obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt hVvar hR₀V; exact ⟨B, hB, hSpecEq⟩
  have hPtR : IsPoint R := by
    obtain ⟨B, hB, hSpecEq, -⟩ := hVar.pt (hNormalizedBlowupProperties.var hVvar hJ.1.1).1 hRN; exact ⟨B, hB, hSpecEq⟩
  obtain ⟨T, hTsub, hTfin, hTspan⟩ := hBase.fin_span (A := R₁) (S := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R₁ ∩ monomials (pullback F.X F.π) R₁)
    (hBase.pt hPt₀).2.2.2.1 (fun x hx => hx.2.1)
  have hJT : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J R₁ = spanIn R₁ T := (hmono R₁ hR₀U).trans hTspan.symm
  obtain ⟨s, hsT, -, hSs⟩ := (hNormalizedBlowupProperties.at_pt hUvar (hIcl.idl hQU.1) hR₀U hJT).1 ⟨hRU, hdom.1⟩
  have hOverVX : BirationalSubalgebras.LiesOver V F.X := fun R hR => hWv.2.2.1.1 R (hVW.1 hR)
  have hpa : pullback F.X F.π R = spanIn R (pullback F.X F.π R₁) :=
    (hIdealSheafProperties.pull_pull F.var hVvar hOverVX hRloc ⟨R₁, hR₀V, hdom⟩).symm.trans (hIdealSheafProperties.pull_at hVvar hR₀V hRloc hdom)
  refine hML K _ R₁ R hPt₀ hPtR (hIdealSheafProperties.at_pt hVV hQV.1 hR₀V).1 (fun f hf => by rw [hpa]; exact Submodule.subset_span hf)
    hpa.le (hgoodU _ hR₀U) _ (hTfin.image _) ?_ hSs
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, (hTsub ht).2, s, (hTsub hsT).2, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting

end LogRegularNormalizedBlowup

section BlowupChainLift

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hle : Submodule.span R S ≤ 1 :=
    Submodule.span_le.mpr (fun s hs => Submodule.mem_one.mpr ⟨⟨s, h hs⟩, rfl⟩)
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp (hle hx)
  exact y.2
end

variable (k : Type u) [Field k]

theorem chainLiftsToBlowup (hChF : ChainProperties k) (hStabilityProperties : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hBase : SubalgebraSpecProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hNormalizedBlowupUniversal : NormalizedBlowupUniversalProperties k) (hMM : TaylorCoeffIdealMonomial k) (hST : TaylorSubstitutionOfLogSubmersive k)
    (hLift : ChainLiftsToEquivariant k) (hML : MonomialOverNormalizedChart k) : ChainLiftsToBlowup k := by
  intro K _ _ j F V W c hW hVW hVi J V' hJ hV'
  have hgood := fun R (hR : R ∈ V') =>
    isLogRegular_normalizedBlowup_of_isUnitIn_radius k hChF hStabilityProperties hModel hVar hIdealSheafProperties hIcl hBase hPowerSeriesMapProperties hNormalizedBlowupProperties hNormalizedBlowupUniversal hMM hST hML c hW hVW hVi J hJ R (hV'.1 hR)
  refine ⟨fun R hR m hm p hp hU => (hgood R hR m hm p hp hU).1, ?_⟩
  by_cases hne : V.Nonempty
  swap
  · have hV'e : ∀ R, R ∉ V' := fun R hR => by
      obtain ⟨R₀, hR₀, -⟩ := hV'.1 hR; exact hne ⟨R₀, hR₀⟩
    exact hLift (W := W) F V' c hW hVW hVi ⟨subset_rfl, hV'.2⟩ (fun ⟨R, hR⟩ => absurd hR (hV'e R))
      (fun R hR => absurd hR (hV'e R)) (fun R hR => absurd hR (hV'e R)) rfl (fun R hR => absurd hR (hV'e R))
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hInvJ : IsStable c V J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  obtain ⟨hNvar, -, -, hNinv⟩ := hNormalizedBlowupProperties.var hVvar hJ.1.1
  have hNi := hNinv F.G hVi hJ.1.2.1
  have hEqv := hChF.isEquivariant_and_blowup_of_isStable c hVvar hVi hInvJ
  have hOverN : BirationalSubalgebras.LiesOver (normalizedBlowup V J) V := fun R hR => by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR; exact ⟨R₀, hR₀, hd⟩
  have hpullI := (hStabilityProperties.pullI c hVvar hVi hNvar hNi hOverN hEqv.2).1 (hChF.pi c hW hVW hVi).1
  have hOverVX : BirationalSubalgebras.LiesOver V F.X := fun R hR => hWv.2.2.1.1 R (hVW.1 hR)
  refine hLift (W := W) F V' c hW hVW hVi ⟨subset_rfl, hV'.2⟩
    (fun hne' => hVar.openVar K V' (normalizedBlowup V J) hNvar hV' hne') (fun R hR => hOverN R (hV'.1 hR))
    (fun R hR => hEqv.2 R (hV'.1 hR)) rfl ?_
  intro R hR m hm p hp
  have hRN := hV'.1 hR
  obtain ⟨R₀, hR₀V, -, -, -, A, -, hRA, hdom⟩ := id hRN
  have hRloc : IsLocalSubalgebra R := (hBase.spec_iff.mp hRA).1
  have hpp : pullback V (pullback F.X F.π) R = pullback F.X F.π R :=
    hIdealSheafProperties.pull_pull F.var hVvar hOverVX hRloc ⟨R₀, hR₀V, hdom⟩
  have hpa : pullback V (pullback F.X F.π) R = spanIn R (pullback F.X F.π R₀) := hIdealSheafProperties.pull_at hVvar hR₀V hRloc hdom
  have hat := hIdealSheafProperties.at_pt hVV hQV.1 hR₀V
  have hsubR : pullback F.X F.π R ⊆ R := by
    rw [← hpp, hpa]; exact spanIn_subset (fun x hx => hdom.1 (hat.1 hx))
  have hrad : pullback F.X F.π R ⊆ radicalIn R (pullback F.X F.π R) := fun f hf =>
    ⟨hsubR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  refine ⟨?_, hrad, ?_, fun hU => ⟨(hgood R hR m hm p hp hU).1, hrad, (hgood R hR m hm p hp hU).2⟩⟩
  · have := hpullI.2.2 m hm R hRN p hp
    rw [hpp] at this
    exact this
  · obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
    refine ⟨f, ?_, hf0⟩
    rw [← hpp, hpa]
    exact Submodule.subset_span (hT ▸ Submodule.subset_span hfT)

theorem chainLiftsToBlowup_of_normalizedBlowupProperties (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hVar : VarietyProperties k) (hModel : ModelProperties k) (h : ChainLiftsToBlowup k) : GlobalPresentations.ChainLiftsToBlowup k := by
  intro K _ _ j F W V c J hW hVW hVi hJ
  have hNN : IsOpenIn (normalizedBlowup V J) (normalizedBlowup V J) := by
    by_cases hne : V.Nonempty
    · exact isOpenIn_self hVar (hNormalizedBlowupProperties.var (hVar.openVar K V W (hModel.var hW).1 hVW hne) hJ.1.1).1
    · refine ⟨subset_rfl, fun R hR => ?_⟩
      obtain ⟨R₀, hR₀, -⟩ := hR
      exact absurd ⟨R₀, hR₀⟩ hne
  obtain ⟨-, c', h1, h2⟩ := h c hW hVW hVi J (normalizedBlowup V J) hJ hNN
  exact ⟨c', h1, h2.imp (fun _ _ H R hR => (H R hR).le)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting

end BlowupChainLift
