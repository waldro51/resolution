module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals

@[expose] public section

section StrictStableIdealExtension

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem exists_rel_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) : (∀ a ∈ l₁, ∃ b ∈ l₂, P a b) ∧ (∀ b ∈ l₂, ∃ a ∈ l₁, P a b) := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons.2 (Or.inl rfl), hab⟩
      · obtain ⟨b', hb', h'⟩ := ih.1 x hx
        exact ⟨b', List.mem_cons.2 (Or.inr hb'), h'⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons.2 (Or.inl rfl), hab⟩
      · obtain ⟨a', ha', h'⟩ := ih.2 y hy
        exact ⟨a', List.mem_cons.2 (Or.inr ha'), h'⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isMember_iff_of_sameFamiliesAt {V V' : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SameFamiliesAt c c') {R : Subalgebra k K} (hR : R ∈ V') (p : LocalPresentation k K) : IsMember c' R p ↔ IsMember c R p := by
  obtain ⟨h1, h2⟩ := exists_rel_of_forall₂ hs
  unfold IsMember
  rw [ht]
  constructor
  · rintro (h | ⟨m', hm', hp⟩)
    · exact Or.inl h
    · obtain ⟨m, hm, he⟩ := h2 m' hm'
      exact Or.inr ⟨m, hm, by rw [← he R hR]; exact hp⟩
  · rintro (h | ⟨m, hm, hp⟩)
    · exact Or.inl h
    · obtain ⟨m', hm', he⟩ := h1 m hm
      exact Or.inr ⟨m', hm', by rw [he R hR]; exact hp⟩

theorem isStrictlyStable_of_sameFamiliesAt {V V' W : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SameFamiliesAt c c') (hW : W ⊆ V') {J : IdealSheaf k K} (h : IsStrictlyStable c W J) : IsStrictlyStable c' W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((isMember_iff_of_sameFamiliesAt c c' ht hs (hW hR) p).1 hp)⟩

theorem isStrictlyStable_of_sameFamiliesAt_symm {V V' W : BirationalSpace k K} (c : PresentationChain F V) (c' : PresentationChain F V') (ht : c'.tor = c.tor)
    (hs : SameFamiliesAt c c') (hW : W ⊆ V') {J : IdealSheaf k K} (h : IsStrictlyStable c' W J) : IsStrictlyStable c W J :=
  ⟨h.1, fun R hR p hp => h.2 R hR p ((isMember_iff_of_sameFamiliesAt c c' ht hs (hW hR) p).2 hp)⟩
end

variable (k : Type u) [Field k]

theorem strictStableIdealExtends_of_chainLiftsToBlowup (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hCG : ClosureExtensionOfIdeal k) (hSt : StabilityProperties k)
    (hCL : ChainLiftsToBlowup k) (hBB : StableNormalizedBlowupComp k) : StrictStableIdealExtends k := by
  intro A s V J hs hVo hVne hJ hcos
  have hXv : IsNormalSeparatedVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hmX hs.1
  obtain ⟨hWv, hWinv, -, hπW, -, -⟩ := hM.var hmW
  have hWo : IsOpenIn (normalizedBlowup A.F.X s) (normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (normalizedBlowup A.F.X s) hs hWo
  have hVv : IsNormalSeparatedVariety V := hV.openVar _ V _ hWv hVo hVne
  have hJ' : IsStrictlyStable c' V J := isStrictlyStable_of_sameFamiliesAt A.c c' hct hsame hVo.1 hJ
  have hcl : IsStrictlyStable c' (normalizedBlowup A.F.X s) (extendFromOpen V J) := hSt.close c' hWv hWinv hVv hJ'
  obtain ⟨hinv, -⟩ := (hSt.sinv c' hWv hWinv).1 hcl
  obtain ⟨-, hCGeq, hCGcos, -⟩ := hCG hWv hVv hJ.1
  have hcos' : IsCosupportedIn (normalizedBlowup A.F.X s) (extendFromOpen V J) (pullback A.F.X A.F.π) := by
    apply hCGcos _ hπW.1
    intro R hR
    rw [hI.pull_self hWv hπW.1 (hVo.1 hR)]
    exact hcos R hR
  have hst' : c'.IsStableIdeal (normalizedBlowup A.F.X s) (extendFromOpen V J) := ⟨⟨hinv.1, hinv.2.1, hcos'⟩, hinv.2.2⟩
  obtain ⟨I, d, hIst, hnbl, hpull⟩ := hBB A.K A.j A.F A.c s c' (extendFromOpen V J) hs
    (List.Forall₂.imp (fun m m' h R hR => by rw [h R hR]) hsame) hst'
  refine ⟨I, d, hIst, hnbl, fun R hR => ?_⟩
  rw [hpull R (hVo.1 hR)]
  simp only [mulIdeal, hCGeq R hR]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends

end StrictStableIdealExtension

section MonomialQuotientsOfStableIdeals

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (hS : S ⊆ R)
    (h : ∀ x ∈ S, ∃ n : ℕ, x ^ n ∈ spanIn R T) : spanIn R S ⊆ radicalIn R T := by
  let I : Ideal R := (Submodule.span R T).comap (Algebra.linearMap R K)
  have key : ∀ x ∈ Submodule.span R S, ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ I.radical := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hn⟩ := h x hx
      exact ⟨hS hx, n, Submodule.mem_comap.2 (by simpa [spanIn] using hn)⟩
    | zero => exact ⟨zero_mem _, I.radical.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨add_mem hx1 hy1, I.radical.add_mem hx2 hy2⟩
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨mul_mem a.2 hx1, I.radical.mul_mem_left a hx2⟩
  intro x hx
  obtain ⟨hx1, n, hn⟩ := key x hx
  exact ⟨hx1, n, by simpa [spanIn, I] using hn⟩

theorem powIdeal_eq_spanIn_pow {P : IdealSheaf k K} {R : Subalgebra k K} {x : K} (n : ℕ) (h : P R = spanIn R {x}) :
    powIdeal P n R = spanIn R {x ^ n} := by
  unfold powIdeal
  rw [h, spanIn, Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  rfl

theorem mulIdeal_eq_spanIn_mul {P Q : IdealSheaf k K} {R : Subalgebra k K} {x y : K} (hP : P R = spanIn R {x})
    (hQ : Q R = spanIn R {y}) : mulIdeal P Q R = spanIn R {x * y} := by
  unfold mulIdeal
  rw [hP, hQ]
  have : {f | ∃ a ∈ spanIn R {x}, ∃ b ∈ spanIn R {y}, f = a * b} =
      ((Submodule.span R {x} : Submodule R K) : Set K) * ((Submodule.span R {y} : Submodule R K) : Set K) := by
    ext f; simp only [spanIn, Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [this, spanIn, ← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span, Set.singleton_mul_singleton]
  rfl
end

variable (k : Type u) [Field k]

theorem monomialIsQuotientOfStable_of_stableUnderIdealOps (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hNb : NormalizedBlowupProperties k) (hM : ModelProperties k) (hCG : ClosureExtensionOfIdeal k)
    (hSt : StabilityProperties k) (hCL : ChainLiftsToBlowup k) (hBB : StableNormalizedBlowupComp k) (hSO : StableUnderIdealOps k) : MonomialIsQuotientOfStable k := by
  intro A s hs R hR m hm
  have hXv : IsNormalSeparatedVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hmX hs.1
  obtain ⟨hWv, hWinv, -, hπW, -, -⟩ := hM.var hmW
  have hWo : IsOpenIn (normalizedBlowup A.F.X s) (normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (normalizedBlowup A.F.X s) hs hWo
  have hR' := hR
  obtain ⟨R₀, hR₀, j₀, hj₀, hj₀0, -, -, -, hdom⟩ := hR'
  obtain ⟨A₁, hA₁, hRA₁, hA₁W⟩ := hV.pt hWv hR
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hπW.1 A₁ hA₁ hA₁W
  have hRloc := hB.spec_iff.1 hRA₁
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  have hex : ∀ x ∈ S, ∃ r ∈ R, ∃ n : ℕ, x ^ n = r * m := by
    intro x hx
    have hxπ : x ∈ pullback A.F.X A.F.π R := by rw [hSgen R hRA₁]; exact Submodule.subset_span hx
    obtain ⟨-, n, hn⟩ := hmrad hxπ
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨r, r.2, n, by rw [← hr, Algebra.smul_def]; rfl⟩
  choose! r hrR n hn using hex
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA₁ ((hSfin.image r).insert m) (by
    intro x hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact hmR
    · exact hrR y hy)
  obtain ⟨hA₀, hA₀spec⟩ := hB.away_chart hA₁ hfA hfU.2.1
  have hRA₀ : R ∈ spec (localizationAway A₁ f) := by rw [hA₀spec]; exact ⟨hRA₁, hfU⟩
  have hA₀A₁ : spec (localizationAway A₁ f) ⊆ spec A₁ := by rw [hA₀spec]; exact fun R' h => h.1
  have hle : ∀ R' ∈ spec (localizationAway A₁ f), localizationAway A₁ f ≤ R' := fun R' h => (hB.spec_iff.1 h).2.1
  have hle1 : ∀ R' ∈ spec A₁, A₁ ≤ R' := fun R' h => (hB.spec_iff.1 h).2.1
  have hmA₀ : m ∈ localizationAway A₁ f := hT (Set.mem_insert _ _)
  have hrA₀ : ∀ x ∈ S, r x ∈ localizationAway A₁ f := fun x hx => hT (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  have hVo : IsOpenIn (spec (localizationAway A₁ f)) (normalizedBlowup A.F.X s) :=
    ⟨hA₀A₁.trans hA₁W, fun R' h => ⟨localizationAway A₁ f, hA₀, h, subset_rfl⟩⟩
  let J : IdealSheaf k A.K := fun R' => spanIn R' {m}
  have hmono : ∀ R' ∈ spec (localizationAway A₁ f), m ∈ monomials (pullback A.F.X A.F.π) R' := by
    intro R' hR'
    refine ⟨hle R' hR' hmA₀, hm0, ?_⟩
    rw [hSgen R' (hA₀A₁ hR')]
    apply spanIn_subset_radicalIn (fun x hx => hle1 R' (hA₀A₁ hR') (hSA hx))
    intro x hx
    refine ⟨n x, ?_⟩
    rw [hn x hx]
    exact Submodule.mem_span_singleton.2 ⟨⟨r x, hle R' hR' (hrA₀ x hx)⟩, rfl⟩
  have hJidl : IsCoherentIdeal (spec (localizationAway A₁ f)) J := by
    intro A' hA' hA'V
    refine ⟨{m}, Set.finite_singleton m, ?_, ⟨m, rfl, hm0⟩, fun R' _ => rfl⟩
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hB.mem_local.2 fun R' hR' => hle R' (hA'V hR') hmA₀
  have hJmono : ∀ R' ∈ spec (localizationAway A₁ f), IsMonomialIdeal (pullback A.F.X A.F.π) J R' := by
    intro R' hR'
    apply Set.Subset.antisymm
    · exact SetLike.coe_subset_coe.2 (Submodule.span_mono
        (Set.singleton_subset_iff.2 ⟨Submodule.subset_span rfl, hmono R' hR'⟩))
    · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 fun x hx => hx.1)
  have hJ' : IsStrictlyStable c' (spec (localizationAway A₁ f)) J := hSt.mono c' hmW hWo hWinv _ J hVo hJidl hJmono
  have hJs : IsStrictlyStable A.c (spec (localizationAway A₁ f)) J := isStrictlyStable_of_sameFamiliesAt_symm A.c c' hct hsame hVo.1 hJ'
  have hcos : IsCosupportedIn (spec (localizationAway A₁ f)) J A.boundaryIdeal := fun R' hR' x hx => by
    obtain ⟨h1, n, h2⟩ := (hmono R' hR').2.2 hx
    exact ⟨h1, n, Submodule.subset_span h2⟩
  obtain ⟨I, d, hIst, -, hpull⟩ := strictStableIdealExtends_of_chainLiftsToBlowup k hV hI hM hCG hSt hCL hBB A s _ J hs hVo ⟨R, hRA₀⟩ hJs hcos
  obtain ⟨-, -, hprinc, -⟩ := hNb.var hXv hs.1.1
  obtain ⟨g, hg⟩ := hprinc R hR
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : j₀ ∈ pullback A.F.X s R := Submodule.subset_span ⟨R₀, hR₀, hdom, hj₀⟩
    rw [hg] at this
    simp [spanIn] at this
    exact hj₀0 this
  refine ⟨I, powIdeal s d, g ^ d, hIst, ((hSO A.K A.j A.F A.c).2 s s hs hs).2.2 d, pow_ne_zero _ hg0, ?_, ?_⟩
  · rw [hpull R hRA₀, mulIdeal_eq_spanIn_mul (powIdeal_eq_spanIn_pow d hg) rfl, mul_comm]
  · rw [(hI.pull_ops (I := s) (J := s) hXv hRloc.1 ⟨R₀, hR₀, hdom⟩).2.2 d]
    exact powIdeal_eq_spanIn_pow d hg

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends

end MonomialQuotientsOfStableIdeals

section StableSncRefinement

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem stableSncRefinement_of_toricResolution (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hNb : NormalizedBlowupProperties k) (hM : ModelProperties k) (hCG : ClosureExtensionOfIdeal k)
    (hSt : StabilityProperties k) (hCL : ChainLiftsToBlowup k) (hBB : StableNormalizedBlowupComp k) (hGO : GoodLocusIsOpen k) (hTR : ToricResolution k) :
    StableSncRefinement k := by
  intro A s hs
  have hXv : IsNormalSeparatedVariety A.F.X := A.F.var
  have hmX : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hXv hR⟩
  have hmW : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := hM.isModel_normalizedBlowup hmX hs.1
  obtain ⟨hWv, hWinv, -, -, -, -⟩ := hM.var hmW
  have hWo : IsOpenIn (normalizedBlowup A.F.X s) (normalizedBlowup A.F.X s) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨-, c', hct, hsame⟩ := hCL A.c hmX hXo A.F.inv s (normalizedBlowup A.F.X s) hs hWo
  have hover : ∀ (J : IdealSheaf k A.K), BirationalSubalgebras.LiesOver (normalizedBlowup (normalizedBlowup A.F.X s) J) (normalizedBlowup A.F.X s) := by
    rintro J R' ⟨R, hR, -, -, -, -, -, -, hd⟩
    exact ⟨R, hR, hd⟩
  obtain ⟨hGo, -, -⟩ := hGO A.K A.j A.F _ hmW
  by_cases hGne : ({R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} : BirationalSpace k A.K).Nonempty
  swap
  · refine ⟨s, hs, ?_, fun R hR _ => hR, fun R' _ R hR _ hgood => (hGne ⟨R, hR, hgood⟩).elim⟩
    intro R hR
    exact ⟨R, hR, le_rfl, subset_rfl⟩
  have hGv := hV.openVar _ _ _ hWv hGo hGne
  obtain ⟨V', ⟨m, hmidl, hmmono, rfl⟩, hsnc, hsub⟩ := hTR A.K A.j A.F _ _ hmW hGo (fun R hR => hR.2)
  have hJ' : IsStrictlyStable c' _ m := hSt.mono c' hmW hWo hWinv _ m hGo hmidl hmmono
  have hJs : IsStrictlyStable A.c _ m := isStrictlyStable_of_sameFamiliesAt_symm A.c c' hct hsame hGo.1 hJ'
  have hcos : IsCosupportedIn {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} m A.boundaryIdeal := by
    intro R hR
    obtain ⟨A₁, hA₁, hRA₁, hA₁G⟩ := hGo.2 R hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hSgen⟩ := hmidl A₁ hA₁ hA₁G
    have hfm : f ∈ m R := by rw [hSgen R hRA₁]; exact Submodule.subset_span hfS
    have hne : (m R ∩ monomials (pullback A.F.X A.F.π) R).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h' := hmmono R hR
      unfold IsMonomialIdeal at h'
      rw [h] at h'
      rw [h'] at hfm
      simp [spanIn] at hfm
      exact hf0 hfm
    obtain ⟨g, hgm, hgM⟩ := hne
    intro x hx
    obtain ⟨h1, n, h2⟩ := hgM.2.2 hx
    exact ⟨h1, n, SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2 hgm)) h2⟩
  obtain ⟨I, d, hIst, hnbl, -⟩ := strictStableIdealExtends_of_chainLiftsToBlowup k hV hI hM hCG hSt hCL hBB A s _ m hs hGo hGne hJs hcos
  obtain ⟨hCi, hCeq, -, -⟩ := hCG hWv hGv hmidl
  have hres := (hNb.res hWv hCi hGo).1
  have hcong := hNb.congr hCeq
  refine ⟨I, hIst, ?_, ?_, ?_⟩
  · rw [hnbl]; exact hover _
  · intro R hR hRs
    have h1 := hsub R ⟨hR, hRs.elim fun C _ => ⟨C⟩⟩ hRs
    rw [← hcong, hres] at h1
    rw [hnbl]
    exact h1.1
  · intro R' hR' R hR hdom hgood
    rw [hnbl] at hR'
    have hRG : R ∈ {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} := ⟨hR, hgood⟩
    have h1 : R' ∈ normalizedBlowup {R ∈ normalizedBlowup A.F.X s | IsLogRegular (pullback A.F.X A.F.π) R} m := by
      rw [← hcong, hres]; exact ⟨hR', R, hRG, hdom⟩
    refine ⟨hsnc R' h1, hdom, ?_⟩
    obtain ⟨A₁, hA₁, hRA₁, -⟩ := hV.pt hWv hR
    have hnoeth := (hB.pt ⟨A₁, hA₁, hRA₁⟩).2.2.2.1
    obtain ⟨S₀, hS₀sub, hS₀fin, hS₀span⟩ :=
      hB.fin_span (S := m R ∩ monomials (pullback A.F.X A.F.π) R) hnoeth (fun x hx => hx.2.1)
    have hmR : m R = spanIn R S₀ := by rw [hS₀span]; exact hmmono R hRG
    obtain ⟨s₀, hs₀S, -, hspec⟩ := (hNb.at_pt hGv hmidl hRG hmR).1 ⟨h1, hdom.1⟩
    refine ⟨(fun f => f / s₀) '' S₀, hS₀fin.image _, ?_, hspec⟩
    rintro e ⟨a, ha, rfl⟩
    exact ⟨a, (hS₀sub ha).2, s₀, (hS₀sub hs₀S).2, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStableIdealExtends

end StableSncRefinement
