module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CenterComap
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.NormalizationAdjoinConditions

@[expose] public section

section NormalizationAdjoinCenter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_dominated_hasCenter_of_mem_normalizedBlowup {W : BirationalSpace k K} {J : IdealSheaf k K} {S : Subalgebra k K} (hS : S ∈ normalizedBlowup W J) {w : SeminormPoint k K}
    (hw : w.HasCenterOn S) : ∃ R₀ ∈ W, Dominates S R₀ ∧ w.HasCenterOn R₀ := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd, hasCenter_of_dominates hw hd⟩

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun a ha =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((hB.spec_iff.1 h).2).1

theorem subset_of_mem_spec_normalization_adjoin (hB : SubalgebraSpecProperties k) {S : Set K} {R : Subalgebra k K}
    (h : R ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S))) : S ⊆ R := fun x hx =>
  le_of_mem_spec hB h (le_normalization _ (Algebra.subset_adjoin hx))

theorem pullback_eq_spanIn_pullback_of_le (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (J : IdealSheaf k K) {R₀ S S' : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hS' : IsLocalSubalgebra S') (hd : Dominates S R₀) (hd' : Dominates S' R₀) (hle : S ≤ S') :
    pullback W J S' = spanIn S' (pullback W J S) := by
  rw [hI.pull_at hW hR₀ hS' hd', hI.pull_at hW hR₀ hS hd, spanIn_spanIn_of_le hle]

theorem pullback_principalIdeal (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) (f : K) {R₀ S : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hd : Dominates S R₀) : pullback W (principalIdeal f) S = spanIn S {f} := by
  rw [hI.pull_at hW hR₀ hS hd]
  exact spanIn_spanIn_of_le hd.1 {f}

theorem mulIdeal_principalIdeal (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact spanIn_mul_spanIn_singleton R f g

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton_iff]
  simp

variable (C : OrderCalculus k)
include C

theorem isStable_principalIdeal_prod (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.oneIdeal := by
      funext R
      simp [principalIdeal, spanIn_singleton_one]
    rw [this]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem exists_isCenterOnModel_mem_spec_normalization_adjoin_div (hL : CommutativeAlgebraHypotheses k) (hCC : CentersOnCubesAndBlowups k) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinTrans k) (A : LocalizedFrame k) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {R₀ y₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space) (hwR₀ : w.HasCenterOn R₀)
    (bI : IdealSheaf k A.K) (g : A.K) (hb : A.IsStable bI)
    (hbg : ∀ S, IsLocalSubalgebra S → Dominates S R₀ → y₀ ≤ S → pullback A.space bI S = spanIn S {g})
    {β : Type} (aI : β → IdealSheaf k A.K) (f : β → A.K) (ha : ∀ b, A.IsStable (aI b))
    (haf : ∀ b S, IsLocalSubalgebra S → Dominates S R₀ → pullback A.space (aI b) S = spanIn S {f b})
    (hv : ∀ b, w.v (f b) ≤ w.v g) :
    ∀ (L : List β) (s : IdealSheaf k A.K) (y : Subalgebra k A.K) (S₀ : Set A.K), A.IsStable s → IsCenterOnBlowup A.F s w y → y₀ ≤ y →
      y ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k S₀)) →
      ∃ (s' : IdealSheaf k A.K) (R' : Subalgebra k A.K), A.IsStable s' ∧ IsCenterOnBlowup A.F s' w R' ∧ y₀ ≤ R' ∧
        R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (S₀ ∪ {x | ∃ b ∈ L, x = f b / g}))) := by
  intro L
  induction L with
  | nil =>
    intro s y S₀ hs hcn hle hy
    refine ⟨s, y, hs, hcn, hle, ?_⟩
    simpa using hy
  | cons b L ih =>
    intro s y S₀ hs hcn hle hy
    have hs1 : A.IsStable (mulIdeal s (addIdeal (aI b) bI)) :=
      ((C.see.st A).2.2 _ _ hs ((C.see.st A).2.2 _ _ (ha b) hb).2.1).1
    obtain ⟨y1, hcn1, -⟩ := C.cn.ex hs1.1 hw
    have hyloc : IsLocalSubalgebra y := hL.valuation_point.cen_loc hcn.2
    obtain ⟨R₀', hR₀', hd', hc'⟩ := exists_dominated_hasCenter_of_mem_normalizedBlowup hcn.1 hcn.2
    have hR := hL.valuation_point.cen_uniq A.F.var hR₀' hR₀ hc' hwR₀
    subst hR
    have h2 := hCC.2 A s (aI b) bI w y y1 (f b) g hs.1 (ha b).1 hb.1 hw hcn hcn1
      (haf b y hyloc hd') (hbg y hyloc hd' hle) (hv b)
    have h3 := hLocalNormAdjoin S₀ {f b / g} y y1 hy h2
    have hle1 : y ≤ y1 := fun x hx => subset_of_mem_spec_normalization_adjoin hL.base h2 (Or.inl hx)
    obtain ⟨s', R', hs', hcn', hle', hR'⟩ := ih _ y1 _ hs1 hcn1 (hle.trans hle1) h3
    refine ⟨s', R', hs', hcn', hle', ?_⟩
    have e : S₀ ∪ {f b / g} ∪ {x | ∃ b ∈ L, x = f b / g} = S₀ ∪ {x | ∃ b' ∈ b :: L, x = f b' / g} := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨b', hb', rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, Or.inl rfl, h⟩
        · exact Or.inr ⟨b', Or.inr hb', rfl⟩
      · rintro (h | ⟨b', (rfl | hb'), rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨b', hb', rfl⟩
    rw [← e]
    exact hR'
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end NormalizationAdjoinCenter

section ExtensionFixingVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem exists_forall₂_of_forall₂_of_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {R1 : γ → δ → Prop}
    {R2 : β → δ → Prop} (H : ∀ m p m', P m p → Q m m' → ∃ p', R1 m' p' ∧ R2 p p') :
    ∀ {ms : List α} {ps : List β} {ms' : List γ}, List.Forall₂ P ms ps → List.Forall₂ Q ms ms' →
      ∃ ps' : List δ, List.Forall₂ R1 ms' ps' ∧ List.Forall₂ R2 ps ps' := by
  intro ms ps ms' h1 h2
  induction h1 generalizing ms' with
  | nil => cases h2; exact ⟨[], .nil, .nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hq h2' =>
      obtain ⟨p', h1', h2''⟩ := H _ _ _ hab hq
      obtain ⟨ps', hA, hB⟩ := ih h2'
      exact ⟨p' :: ps', .cons h1' hA, .cons h2'' hB⟩

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isExtensionFixing_of_inducesFixingVariables {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : LocalPresentation k K} {q' : LocalPresentation k K'} (h : InducesFixingVariables i v q q') :
    ∃ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i v q.τ τ' ∧ ∀ S : Set K', Preserves τ' S → Preserves q'.τ S := by
  obtain ⟨⟨hN, -, -, hco⟩, hv⟩ := h
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := q'
  simp only at hN hco hv
  subst hN
  refine ⟨τ', ⟨fun f d => ?_, hv⟩, fun S hS => hS⟩
  obtain ⟨_, hd⟩ := hco ⟨f, Algebra.mem_top⟩ d
  simpa [finCongr_refl, Finsupp.equivMapDomain_refl] using hd
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_wordAt_forall₂_inducesFixingVariables (hF : ChainProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hc : IsCube A B i v N) {R R₁ : Subalgebra k A.K} {R' R₀ : Subalgebra k B.K}
    {l : List (LocalPresentation k A.K)} (hw : A.c.IsPresentationWordAt R (A.c.tor :: l)) (hR₁ : R₁ ∈ A.space) (hRl : IsLocalSubalgebra R)
    (hRd : Dominates R R₁) (hR₀ : R₀ ∈ B.space) (hcl : IsLocalSubalgebra (R₀.comap i)) (hcd : Dominates (R₀.comap i) R₁)
    (hR'l : IsLocalSubalgebra R') (hR'd : Dominates R' R₀) :
    ∃ l', B.c.IsPresentationWordAt R' (B.c.tor :: l') ∧ List.Forall₂ (InducesFixingVariables i v) l l' := by
  obtain ⟨l0, hl0, hF2⟩ := hw
  obtain rfl : l = l0 := (List.cons.inj hl0).2
  have H : ∀ (m : PresentationFamily A.F.X) (p : LocalPresentation k A.K) (m' : PresentationFamily B.F.X), p ∈ m.presentationsAt R →
      (∀ R'' ∈ B.F.X, (∀ p' ∈ m'.presentationsAt R'', ∃ p ∈ m.presentationsAt (R''.comap i), InducesFixingVariables i v p p') ∧
        (∀ p ∈ m.presentationsAt (R''.comap i), ∃ p' ∈ m'.presentationsAt R'', InducesFixingVariables i v p p')) →
      ∃ p', p' ∈ m'.presentationsAt R' ∧ InducesFixingVariables i v p p' := by
    intro m p m' hp hm
    have e1 : m.presentationsAt R = m.presentationsAt R₁ := hF.at_dom m A.F.var hR₁ hRl hRd
    have e2 : m.presentationsAt (R₀.comap i) = m.presentationsAt R₁ := hF.at_dom m A.F.var hR₁ hcl hcd
    have e3 : m'.presentationsAt R' = m'.presentationsAt R₀ := hF.at_dom m' B.F.var hR₀ hR'l hR'd
    rw [e1, ← e2] at hp
    obtain ⟨p', hp', hind⟩ := (hm R₀ hR₀).2 p hp
    exact ⟨p', e3 ▸ hp', hind⟩
  obtain ⟨l', h1, h2⟩ := exists_forall₂_of_forall₂_of_forall₂ H hF2 hc.lifts
  exact ⟨l', ⟨l', rfl, h1⟩, h2⟩

theorem apply_of_isExtensionFixing {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι σ : Type}
    {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ K'}
    (h : IsExtensionFixing i v τ τ') (f : K) : τ' (i f) = MvPowerSeries.map (i : K →+* K') (τ f) := by
  ext d; rw [h.1, MvPowerSeries.coeff_map]; rfl

theorem prod_zpow_single_one {K' : Type u} [Field K'] {s : ℕ} (v : Fin s → K') (b : Fin s) :
    ∏ a, v a ^ ((Pi.single b (1 : ℤ) : Fin s → ℤ) a) = v b := by
  rw [Finset.prod_eq_single b]
  · rw [Pi.single_eq_same, zpow_one]
  · intro a _ hab; rw [Pi.single_eq_of_ne hab, zpow_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

theorem preserves_torusExpansion_spanIn (hT : TorusPreservesSpanOfWeightBasis k) (hVA : IndependentVarsAppend k) (hG : GaussExtensionProperties k) (hS : PowerSeriesHomExtensionLaws k)
    {A₁ AU : LocalizedFrame k} {i : A₁.K →ₐ[k] AU.K} {s : ℕ} {v' : Fin s → AU.K} {N' : Fin s → ℕ}
    (hc : IsCube A₁ AU i v' N') {j : ℕ} (K₀ : IntermediateField k A₁.K) (χ : Fin j → A₁.K)
    (hvars : IsPureTranscendentalBy K₀.val χ) (hK₀ : (K₀ : Set A₁.K) = A₁.F.G.pc 0) (hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (χ a))
    (P : List (LocalPresentation k A₁.K)) (htors : ∀ a, ∃ q ∈ P, IsTorusFamily K₀ χ a q)
    (R' : Subalgebra k AU.K) (T : Set AU.K)
    (hkP : ∀ q ∈ P, ∀ τ' : PowerSeriesHom k AU.K (Fin q.N), IsExtensionFixing i v' q.τ τ' → Preserves τ' (spanIn R' T))
    (hkV : ∀ b (τ' : PowerSeriesHom k AU.K Unit), IsTorusOfVariable i v' b τ' → Preserves τ' (spanIn R' T)) :
    Preserves AU.c.tor.τ (spanIn R' T) := by
  have hv : IsPureTranscendentalBy i v' := ⟨hc.indep, hc.gen⟩
  choose q hqP hqt using htors
  choose lq hq1 hq2 using hqt
  choose τq hτq using fun a => (hG.extM hv).1 (q a).τ (q a).id0
  have hψ : ∀ f, (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) ((C : AU.K →+* MvPowerSeries Unit AU.K).comp i.toRingHom)) f =
      (C (i f) : MvPowerSeries Unit AU.K) := fun f => by
    rfl
  have hex : ∀ b, ∃ τ : PowerSeriesHom k AU.K Unit, IsConstantCoeffSection τ ∧
      (∀ f, τ (i f) = (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) ((C : AU.K →+* MvPowerSeries Unit AU.K).comp i.toRingHom)) f) ∧
      ∀ a, τ (v' a) = if a = b then C (v' a) * (1 + X ()) else C (v' a) := fun b =>
    hS.ext i v' _ _ hc.indep hc.gen (fun f => by rw [hψ, MvPowerSeries.constantCoeff_C])
      (fun a => by split_ifs <;> simp)
  choose tv htv using hex
  have htv1 : ∀ b f, tv b (i f) = C (i f) := fun b f => by
    rw [(htv b).2.1, hψ]
  let tt : Fin (j + s) → Σ T : {T : Type // Finite T}, PowerSeriesHom k AU.K T.1 × T.1 :=
    Fin.addCases (fun a => ⟨⟨Fin (q a).N, inferInstance⟩, τq a, lq a⟩) (fun b => ⟨⟨Unit, inferInstance⟩, tv b, ()⟩)
  have ttl : ∀ a, tt (Fin.castAdd s a) = ⟨⟨Fin (q a).N, inferInstance⟩, τq a, lq a⟩ := fun a =>
    Fin.addCases_left _
  have ttr : ∀ b, tt (Fin.natAdd j b) = ⟨⟨Unit, inferInstance⟩, tv b, ()⟩ := fun b => Fin.addCases_right _
  haveI : ∀ a, Finite (tt a).1.1 := fun a => (tt a).1.2
  set χ' : Fin (j + s) → AU.K := Fin.append (fun a => i (χ a)) v' with hχ'
  obtain ⟨σw, hσw⟩ := hc.wt
  refine hT AU.F.G AU.c.tor (K₀.map i) χ' (fun a => (tt a).2.1) (fun a => (tt a).2.2) AU.c.isTor
    (hVA K₀ χ i v' hvars hv) ?_ ?_ ?_ R' T ?_
  · rintro _ ⟨g, hg, rfl⟩
    have hg0 : g ∈ A₁.F.G.pc 0 := by rw [← SetLike.mem_coe, ← hK₀]; exact hg
    have := hσw 0 0 g hg0
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    convert this using 2 <;> first | rfl | (funext b; cases σw b <;> rfl)
  · intro a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · obtain ⟨l, hl⟩ := hχ a
      refine ⟨fun b => Sum.elim l 0 (σw b), ?_⟩
      have := hσw l 0 (χ a) hl
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
      rw [hχ', Fin.append_left]; exact this
    · refine ⟨fun c => Sum.elim 0 (Pi.single b 1) (σw c), ?_⟩
      have := hσw 0 (Pi.single b 1) 1 A₁.F.G.one
      rw [map_one, one_mul, prod_zpow_single_one] at this
      rw [hχ', Fin.append_right]; exact this
  · intro a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · rw [ttl]
      refine ⟨?_, fun a' => ?_⟩
      · rintro _ ⟨g, hg, rfl⟩
        show τq a (i g) = C (i g)
        rw [apply_of_isExtensionFixing (hτq a).2, hq1 a g hg, MvPowerSeries.map_C]; rfl
      · refine Fin.addCases (fun b0 => ?_) (fun b0 => ?_) a'
        · show τq a (χ' (Fin.castAdd s b0)) = _
          rw [hχ', Fin.append_left, apply_of_isExtensionFixing (hτq a).2, hq2 a b0]
          by_cases hb : b0 = a
          · subst hb; simp
          · have : Fin.castAdd s b0 ≠ Fin.castAdd s a := fun h => hb (Fin.castAdd_inj.1 h)
            simp [hb, this]
        · show τq a (χ' (Fin.natAdd j b0)) = _
          rw [hχ', Fin.append_right, (hτq a).2.2 b0]
          have : Fin.natAdd j b0 ≠ Fin.castAdd s a := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [this]
    · rw [ttr]
      refine ⟨?_, fun a' => ?_⟩
      · rintro _ ⟨g, -, rfl⟩
        exact htv1 b g
      · refine Fin.addCases (fun b0 => ?_) (fun b0 => ?_) a'
        · show tv b (χ' (Fin.castAdd s b0)) = _
          rw [hχ', Fin.append_left, htv1]
          have : Fin.castAdd s b0 ≠ Fin.natAdd j b := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [this]
        · show tv b (χ' (Fin.natAdd j b0)) = _
          rw [hχ', Fin.append_right, (htv b).2.2 b0]
          by_cases hb : b0 = b
          · subst hb; simp
          · have : Fin.natAdd j b0 ≠ Fin.natAdd j b := fun h => hb ((Fin.natAdd_inj j).1 h)
            simp [hb, this]
  · intro a
    refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · rw [ttl]; exact hkP (q a) (hqP a) (τq a) (hτq a).2
    · rw [ttr]; exact hkV b (tv b) ⟨htv1 b, (htv b).2.2⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end ExtensionFixingVariables
