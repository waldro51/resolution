module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MonomialBlowupsOverPoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals

@[expose] public section

section StabilityOfMonomialIdeals

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule
universe u
variable {k : Type u} [Field k]

theorem isPoint_of_mem_normalizedBlowup (H : LocalResolutionHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) {R} (hR : R ∈ normalizedBlowup A.space I) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R := by
  obtain ⟨⟨s, -, -, sch, seq⟩, -⟩ := (H.nv A.K A.j A.F A.F.X I A.F.var A.F.inv hI.1.1 hI.1.2.1).1
  rw [seq] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨B, hB, hRB⟩ := hR
  exact ⟨B, sch B hB, hRB⟩

theorem isStrictlyStable_of_isMonomialIdeal (H : LocalResolutionHypotheses k) (hC : ChainProperties k) (hK : PreservationProperties k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I)
    {V : BirationalSpace k A.K} (hVW : V ⊆ normalizedBlowup A.space I) {m : IdealSheaf k A.K} (hm : IsCoherentIdeal V m) (hM : ∀ R ∈ V, IsMonomialIdeal A.boundaryIdeal m R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IsStrictlyStable A.c V m := by
  refine ⟨hm, fun R hR p hp => ?_⟩
  have hRW := hVW hR
  have kR : Preserves p.τ R := (hC.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hI.1.1, hI.1.2.1, hI.2⟩).2 R hRW p hp
  have dom : ∃ R₀ ∈ A.F.X, Dominates R R₀ := by
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hRW
    exact ⟨R₁, h1, dm⟩
  have sc := (hC.mono_eqv A.c (H.sm A.K A.j A.F) (isOpenIn_of_subset A.F.inv subset_rfl) A.F.inv R
    (isPoint_of_mem_normalizedBlowup H A hI hRW) dom p hp kR).2
  intro f hf
  rw [hM R hR] at hf ⊢
  refine hK.kspan p.τ kR (fun g hg => ?_) f hf
  obtain ⟨u, hu, -, e⟩ := sc g hg.2
  intro d
  rw [e, MvPowerSeries.coeff_C_mul, mul_comm]
  exact Submodule.smul_mem _ (⟨MvPowerSeries.coeff d u, hu d⟩ : R) (subset_span hg)

theorem isCosupportedIn_of_isMonomialIdeal {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {V W : BirationalSpace k K} (hV : IsOpenIn V W)
    {m : IdealSheaf k K} (hm : IsCoherentIdeal V m) (hM : ∀ R ∈ V, IsMonomialIdeal π m R) : IsCosupportedIn V m π := by
  intro R hR
  obtain ⟨B, chB, hRB, sub⟩ := hV.2 R hR
  obtain ⟨S, -, -, ⟨f, hfS, f0⟩, e⟩ := hm B chB sub
  have hf : f ∈ m R := by rw [e R hRB]; exact subset_span hfS
  obtain ⟨m₀, hm₀⟩ : (m R ∩ monomials π R).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hM R hR, hne] at hf
    simp [spanIn] at hf
    exact f0 hf
  intro x hx
  obtain ⟨xR, n, hn⟩ := hm₀.2.2.2 hx
  exact ⟨xR, n, span_mono (Set.singleton_subset_iff.2 hm₀.1) hn⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus

end StabilityOfMonomialIdeals

section LogResolutionOfLogRegularLocus

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogResolutionOfLogRegularLocus
universe u

theorem logResolutionOfLogRegularLocus_of_toricResolution {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) (hT : GlobalPresentations.ToricResolution k)
    (hE : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends k) (hC : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ChainProperties k) (hK : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PreservationProperties k) (hTo : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties k) (hMo : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) :
    LogResolutionOfLogRegularLocus k := by
  intro A I hI
  have hW : A.F.IsNormalizedBlowup (normalizedBlowup A.space I) := ⟨I, hI.1, rfl⟩
  obtain ⟨oG, iG, -⟩ := H.go A.K A.j A.F _ hW
  rcases ({R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} : BirationalSpace k A.K).eq_empty_or_nonempty with he | hne
  · have no : ∀ R ∈ normalizedBlowup A.space I, ¬ IsLogRegular A.boundaryIdeal R := fun R hR g =>
      (show R ∈ (∅ : BirationalSpace k A.K) from he ▸ ⟨hR, g⟩).elim
    refine ⟨I, hI, fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩, fun R' _ R hR _ g => (no R hR g).elim,
      fun R hR s => (no R hR (let ⟨C, _⟩ := s; ⟨C⟩)).elim, fun w hw see => ?_⟩
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    exact (no R h.1 (C.isLogRegular_of_modelControlsIdealAt H hI.1 h see)).elim
  obtain ⟨V', ⟨m, hmI, hmM, rfl⟩, sV', incl⟩ := hT A.K A.j A.F _ _ hW oG (fun R h => h.2)
  have si := isStrictlyStable_of_isMonomialIdeal H hC hK A hI (Set.sep_subset _ _) hmI hmM
  have co := isCosupportedIn_of_isMonomialIdeal oG hmI hmM
  obtain ⟨I', d, sI', eN, eP⟩ := hE A I _ m hI oG hne si co
  have qM : A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} m :=
    ⟨hmI, (hTo.invIdl_iff A.c.isTor iG hmI).2 (fun R hR => si.2 R hR _ (Or.inl rfl)), co⟩
  obtain ⟨-, eC⟩ := H.cu A.K A.j A.F _ _ m hW oG hne iG qM
  refine ⟨I', sI', ?_, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hR'
    exact ⟨R₁, h1, dm⟩
  · intro R' hR' R hR dRR g
    obtain ⟨⟨w, hw, -, cw⟩, -⟩ := hMo.surj (show A.F.IsNormalizedBlowup (normalizedBlowup A.space I') from ⟨I', sI'.1, rfl⟩) hR'
    rw [eN] at hR'
    obtain ⟨R₁, h1, x, hx, x0, B, hB, s, dm⟩ := hR'
    obtain rfl : R₁ = R := (existsUnique_isCenterInBlowup H hw hI.1).unique ⟨h1, hasCenter_of_dominates cw dm⟩ ⟨hR, hasCenter_of_dominates cw dRR⟩
    have hRV : R₁ ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} := ⟨h1, g⟩
    exact sV' R' ⟨R₁, hRV, x, eC R₁ hRV ▸ hx, x0, B, eC R₁ hRV ▸ hB, s, dm⟩
  · intro R hR s
    have hRV : R ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} := ⟨hR, let ⟨C, _⟩ := s; ⟨C⟩⟩
    obtain ⟨R₁, h1, x, hx, x0, B, hB, s', dm⟩ := incl R hRV s
    rw [eN]
    exact ⟨R₁, h1.1, x, (eC R₁ h1).symm ▸ hx, x0, B, (eC R₁ h1).symm ▸ hB, s', dm⟩
  · intro w hw see
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
    obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
    have g := C.isLogRegular_of_modelControlsIdealAt H hI.1 h see
    obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube sI'.1
    have hS := h'.1
    rw [eN] at hS
    obtain ⟨R₁, h1, -, -, -, -, -, -, dm⟩ := hS
    obtain rfl : R₁ = R := (existsUnique_isCenterInBlowup H C.tube hI.1).unique ⟨h1, hasCenter_of_dominates h'.2 dm⟩ h
    have hRV : R₁ ∈ {R ∈ normalizedBlowup A.space I | IsLogRegular A.boundaryIdeal R} := ⟨h1, g⟩
    have eq : span R₁ (I' R₀) = span R₁ (I R₀) ^ d * span R₁ (m R₁) := by
      have := congrArg (span R₁) (eP R₁ hRV)
      rwa [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span, span_mulIdeal le_rfl, span_powIdeal le_rfl, C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), span_span] at this
    have mM : IsMonomialSubmodule A.boundaryIdeal R₁ (span R₁ (m R₁)) :=
      ⟨_, Set.inter_subset_right, SetLike.coe_injective ((spanIn_eq_self iG hmI hRV).trans (hmM R₁ hRV))⟩
    have mono : IsMonomialSubmodule A.boundaryIdeal R₁ (span R₁ (I' R₀)) := by
      rw [eq]; exact (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hI.1 h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup H hI.1 h)).pow_mul mM d
    have r := C.isLogRegular_of_le_of_isMonomialSubmodule H hI.1 sI'.1 h h' dm.1 g mono
    have e := seeEachOther_of_seeEquivalent H A.pp C hI.1 sI'.1 isAdmissibleIdeal_top see r.2.1
    exact ⟨e.2, e.1⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end LogResolutionOfLogRegularLocus
