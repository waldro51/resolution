module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

section WordExpansion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d₁ : σ₁ →₀ ℕ) (d₂ : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)) (compExpansion τ₁ τ₂ f) = coeff d₁ (τ₁ (coeff d₂ (τ₂ f))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).2 (τ₂ f))) = _
  rw [Equiv.apply_symm_apply]

theorem isConstantCoeffSection_wordExpansion (l : List (LocalPresentation k K)) : IsConstantCoeffSection (wordExpansion l).τ := by
  induction l with
  | nil => intro f; show constantCoeff (C f) = f; simp
  | cons p l ih =>
    intro f
    show constantCoeff (compExpansion p.τ (wordExpansion l).τ f) = f
    have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (wordExpansion l).σ) →₀ ℕ)) = (0, 0) := by
      ext a <;> simp
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff _ (p.τ (coeff _ ((wordExpansion l).τ f))) = _
    rw [h]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih f]

theorem exists_coeff_wordExpansion_eq_of_sublist {l₁ l₂ : List (LocalPresentation k K)} (h : l₁.Sublist l₂) (f : K) :
    ∀ d, ∃ e, coeff d ((wordExpansion l₁).τ f) = coeff e ((wordExpansion l₂).τ f) := by
  induction h generalizing f with
  | slnil => intro d; exact ⟨d, rfl⟩
  | cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f d
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e), ?_⟩
    show _ = coeff _ (compExpansion a.τ _ f)
    rw [coeff_compExpansion, coeff_zero_eq_constantCoeff_apply, a.id0, he]
  | cons_cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f (Finsupp.sumFinsuppEquivProdFinsupp d).2
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp d).1, e), ?_⟩
    show coeff d (compExpansion a.τ _ f) = coeff _ (compExpansion a.τ _ f)
    rw [coeff_compExpansion, ← he]
    rfl

theorem exists_coeff_wordExpansion_eq_of_mem {l : List (LocalPresentation k K)} {p : LocalPresentation k K} (hp : p ∈ l) (f : K) :
    ∀ d, ∃ e, coeff d (p.τ f) = coeff e ((wordExpansion l).τ f) := by
  intro d
  obtain ⟨e, he⟩ := exists_coeff_wordExpansion_eq_of_sublist (List.singleton_sublist.2 hp) f (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0))
  refine ⟨e, ?_⟩
  rw [← he]
  show _ = coeff _ (compExpansion p.τ (wordExpansion []).τ f)
  rw [coeff_compExpansion]
  show _ = coeff d (p.τ (coeff 0 (C f)))
  rw [coeff_zero_C]

theorem gaussNorm_le {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) {t : ℝ} (h : ∀ d, w.v (coeff d F) ≤ t) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F ≤ t := ciSup_le h

theorem le_gaussNorm (hG : GaussNormProperties k) {σ : Type} {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (d) : w.v (coeff d F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F :=
  (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hF).1 d

theorem gaussNorm_expansion_eq_of_mem (hG : GaussNormProperties k) {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) {l : List (LocalPresentation k K)}
    {p : LocalPresentation k K} (hp : p ∈ l) (f : K) (hF : HasCoeffsIn R ((wordExpansion l).τ f)) (hpF : HasCoeffsIn R (p.τ f))
    (hfix : w.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (p.τ f) = w.v f := by
  apply le_antisymm
  · apply gaussNorm_le
    intro d
    obtain ⟨e, he⟩ := exists_coeff_wordExpansion_eq_of_mem hp f d
    rw [he, hfix]; exact le_gaussNorm hG hw hF e
  · have := le_gaussNorm hG hw hpF 0
    rwa [coeff_zero_eq_constantCoeff_apply, p.id0] at this

theorem gaussNorm_subst_le (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {σ σ' : Type} [Finite σ] {w : SeminormPoint k K} {R : Subalgebra k K}
    (hw : w.HasCenterOn R) {g : σ → MvPowerSeries σ' K} (hg : HasZeroConstantCoeffIn R g) {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (subst g F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F := by
  set t := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F
  have ht0 : 0 ≤ t := (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hF).2.2
  let S : Set K := {x | x ∈ R ∧ w.v x ≤ t}
  have hS : HasCoeffsIn (spanIn R S) F := fun d => Submodule.subset_span ⟨hF d, le_gaussNorm hG hw hF d⟩
  have h2 := hA.coefIn_subst hg hS
  apply gaussNorm_le
  intro d
  exact (hG.span_le (S := S) (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) (fun x hx => hx.1) ht0 (fun x hx => hx.2)).1 _ (h2 d)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end WordExpansion

section LiftedChainWords

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem isPoint_of_mem (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R :=
  let ⟨A, h1, h2, _⟩ := hV.pt hW hR; ⟨A, h1, h2⟩

theorem exists_mem_of_forall₂_of_mem {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

theorem forall₂_comp {α β γ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → γ → Prop}
    {l₁ : List α} {l₂ : List β} {l₃ : List γ} (h₁ : List.Forall₂ P l₁ l₂) (h₂ : List.Forall₂ Q l₂ l₃)
    (hS : ∀ a b c, P a b → Q b c → S a c) : List.Forall₂ S l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc h₂' => exact List.Forall₂.cons (hS _ _ _ hab hbc) (ih h₂')

theorem wordAt_of_liftedChain {j} {F F' : TorusVarietyWithBoundary k K j} {V V' : BirationalSpace k K} {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (hsame : SameFamiliesAt c c') (htor : c'.tor = c.tor) {R : Subalgebra k K} (hR : R ∈ V') {l : List (LocalPresentation k K)}
    (hl : c'.IsPresentationWordAt R l) : c.IsPresentationWordAt R l := by
  obtain ⟨l', rfl, hl'⟩ := hl
  refine ⟨l', by rw [htor], ?_⟩
  exact forall₂_comp hsame hl' (fun m m' p h1 h2 => by rw [← h1 R hR]; exact h2)

theorem mem_radicalIn_self {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) {f : K} (hf : f ∈ I) : f ∈ radicalIn R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem gaussNorm_C (w : SeminormPoint k K) {σ : Type} (f : K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C f : MvPowerSeries σ K) = w.v f := by
  classical
  have h0 : w.v 0 = 0 := by
    by_contra h
    have h1 := w.junk 0
    have h2 : (0 : K) ∈ w.R := w.R.zero_mem
    exact h ((w.supp 0 h2).2 (fun hu => hu.2.1 rfl))
  apply le_antisymm
  · apply RhoCriteria.gaussNorm_le
    intro d
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [h0]; exact w.nonneg f
  · have hb : BddAbove (Set.range fun d => w.v (coeff d (C f : MvPowerSeries σ K))) := by
      refine ⟨max (w.v f) 0, ?_⟩
      rintro _ ⟨d, rfl⟩
      show w.v (coeff d (C f : MvPowerSeries σ K)) ≤ _
      rw [coeff_C]; split_ifs
      · exact le_max_left _ _
      · rw [h0]; exact le_max_right _ _
    have := le_ciSup hb 0
    rw [coeff_zero_C] at this
    exact this

theorem gaussNorm_wordExpansion_eq (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) {w : SeminormPoint k K} {R : Subalgebra k K} (hw : w.HasCenterOn R) :
    ∀ (l : List (LocalPresentation k K)), (∀ p ∈ l, Preserves p.τ R) → (∀ p ∈ l, ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (p.τ f) = w.v f) →
    ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f) = w.v f := by
  intro l
  induction l with
  | nil => intro _ _ f _; exact gaussNorm_C w f
  | cons p l ih =>
    intro hk hfix f hf
    have hkl : Preserves (wordExpansion l).τ R :=
      hA.word_keeps l R.zero_mem (fun q hq => hk q (List.mem_cons_of_mem _ hq))
    have h1 := hG.gaussNorm_compExpansion (ν := w.v) p.τ (wordExpansion l).τ (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) (hk p List.mem_cons_self) hkl f hf
    show Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v (compExpansion p.τ (wordExpansion l).τ f) = _
    rw [h1]
    have h2 : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm (fun g => Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v (p.τ g)) ((wordExpansion l).τ f) = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v ((wordExpansion l).τ f) := by
      unfold Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm
      congr 1; funext d
      exact hfix p List.mem_cons_self _ (hkl f hf d)
    rw [h2]
    exact ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      (fun q hq => hfix q (List.mem_cons_of_mem _ hq)) f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end LiftedChainWords

section UnitRadiusInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_finite_generators_of_isCoherentIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    J R ⊆ R ∧ ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T ∧ ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨h1, -, T, hT, ⟨f, hfT, hf0⟩, hJT⟩ := hL.idls.at_pt (isOpenIn_self hL.var hW) hJ hR
  have hTSubJ : T ⊆ J R := fun x hx => by rw [hJT]; exact Submodule.subset_span hx
  exact ⟨h1, T, hT, ⟨f, hfT⟩, hTSubJ.trans h1, hJT, f, hTSubJ hfT, hf0⟩

theorem toFun_le_idealNorm_of_mem_pullback (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : IsCoherentIdeal A.space J)
    {w : A.Point} {R : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) (hw : w.HasCenterOn R) :
    ∀ f ∈ pullback A.space J R, w.v f ≤ A.idealNorm J w := by
  have hMX : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := hL.model.isModel_normalizedBlowup hMX hs
  obtain ⟨hVs, -, hMod, -⟩ := hL.model.var hMs
  have hJs := (hL.idls.pull_idl A.F.var (isOpenIn_self hL.var hVs) hMod.1 hJ).1
  obtain ⟨-, T, hT, hTn, hTR, hJT, -⟩ := exists_finite_generators_of_isCoherentIdeal hL hVs hJs hR
  have h1 := (hL.valuation_point.norm hVs hR hw hT hTn hTR hJT).2
  have h2 := hL.valuation_point.norm_pull A.F.var hVs hMod.1 hJ ⟨R, hR, hw⟩
  intro f hf
  show w.v f ≤ idealNorm A.F.X J w
  rw [← h2]; exact h1 f hf

theorem unitRadiusInvariantUnderUnitBall_of_familyHypotheses (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) : UnitRadiusInvariantUnderUnitBall k := by
  intro A s η R hs hη hR hu
  obtain ⟨m, hm, q, hq, hqU⟩ := hu
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hoX : IsOpenIn A.space A.space := isOpenIn_self hL.var hX
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := hL.model.isModel_normalizedBlowup hMX hs.1
  obtain ⟨hVs, hIs, -, hQπ, -, -⟩ := hL.model.var hMs
  have hos := isOpenIn_self hL.var hVs
  obtain ⟨hgood, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv s (normalizedBlowup A.space s) hs hos
  have hRs : R ∈ normalizedBlowup A.space s := hR.1
  have hGood : IsLogRegular A.boundaryIdeal R := hgood R hRs m hm q hq hqU
  obtain ⟨m', hm', hAt⟩ := exists_mem_of_forall₂_of_mem hsame hm
  have hq' : q ∈ m'.presentationsAt R := by rw [hAt R hRs]; exact hq
  have hLS : IsLogSubmersive A.boundaryIdeal R (wordExpansion [c'.tor, q]) := c'.unit m' hm' R hRs q hq' hqU
  rw [htor] at hLS
  refine ⟨⟨R, hR, hGood⟩, fun J hJ => ?_⟩
  obtain ⟨C⟩ := hGood
  have hPt : IsPoint R := isPoint_of_mem hL.var hVs hRs
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hL.taylorPt A.K A.boundaryIdeal R hPt C).1 1
  refine ⟨R, hRs, hR.2, C, τ₀, hτ₀m, hτ₀T, ?_⟩
  obtain ⟨hπR, -, -, -, -, -, hπne⟩ := exists_finite_generators_of_isCoherentIdeal hL hVs hQπ.1 hRs
  have hMem : IsMember c' R q := Or.inr ⟨m', hm', hq'⟩
  obtain ⟨l, hl, hql⟩ := hF.chainProperties.word_with c' hVs hRs hMem
  have hok := hF.chainProperties.word_ok c' hRs hl
  have hkp : ∀ p ∈ l, Preserves p.τ R := fun p hp => (hF.chainProperties.mapsCoeffsInto_of_isMember c' hVs hIs hRs (hok.1 p hp)).1
  have hkl : Preserves (wordExpansion l).τ R := hF.seriesExpansion_exists.word_keeps l R.zero_mem hkp
  have hcw : A.c.IsPresentationWordAt R l := wordAt_of_liftedChain hsame htor hRs hl
  have hInv : IsStable A.c A.space s := ⟨hs.1.1, hs.1.2.1, hs.2⟩
  have hfix := (hF.gaussPointProperties.gen A.c hMX hoX A.F.inv η hη.1 η hη.2 s hInv hs.1.2.2 R hRs R hRs hR.2 hR.2 l hcw).1
  have htl : A.c.tor ∈ l := by rw [← htor]; exact hok.2.2.1
  have hmf : ∀ p ∈ l, ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (p.τ f) = η.v f := fun p hp f hf =>
    gaussNorm_expansion_eq_of_mem hF.gauss hR.2 hp f (hkl f hf) (hkp p hp f hf) (hfix f hf)
  have h2 : ∀ p ∈ [A.c.tor, q], p ∈ l := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htl
    · exact hql
  obtain ⟨τ, hτ, hτm⟩ := hF.seriesExpansion_exists.word_hom [A.c.tor, q]
  have hk2 : Preserves (wordExpansion [A.c.tor, q]).τ R := hF.seriesExpansion_exists.word_keeps _ R.zero_mem (fun p hp => hkp p (h2 p hp))
  have hkτ : Preserves τ R := fun f hf d => by rw [hτ]; exact hk2 f hf d
  have hπc := (hF.chainProperties.pi c' hMs hos hIs).2 R hRs
  have hkrad : ∀ p ∈ [A.c.tor, q], Preserves p.τ (radicalIn R (A.boundaryIdeal R)) := by
    intro p hp
    have hMp : IsMember c' R p := hok.1 p (h2 p hp)
    exact hF.keep.krad p.τ (hkp p (h2 p hp)) hπR (hπc p hMp).1
  have h0rad : (0 : A.K) ∈ radicalIn R (A.boundaryIdeal R) := ⟨R.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
  have hrad2 := hF.seriesExpansion_exists.word_keeps [A.c.tor, q] (S := radicalIn R (A.boundaryIdeal R)) h0rad hkrad
  have hπτ : ∀ f ∈ A.boundaryIdeal R, HasCoeffsIn (radicalIn R (A.boundaryIdeal R)) (τ f) := fun f hf d => by
    rw [hτ]; exact hrad2 f (mem_radicalIn_self hπR hf) d
  obtain ⟨⟨g, hg, hτ₀g⟩, -⟩ := ((hF.taylorSubstitutionOfLogSubmersive A.boundaryIdeal R C τ₀ hPt hπR hπne hτ₀m hτ₀T (wordExpansion [A.c.tor, q]) τ hτ hτm hkτ
    hπτ).2.2 hLS)
  intro f hf
  have hfR : f ∈ R := by
    have hMod := (hL.model.var hMs).2.2.1
    have hJs := (hL.idls.pull_idl A.F.var hos hMod.1 hJ.1).1
    exact (exists_finite_generators_of_isCoherentIdeal hL hVs hJs hRs).1 hf
  have hw2 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η ((wordExpansion [A.c.tor, q]).τ f) = η.v f :=
    gaussNorm_wordExpansion_eq hF.seriesExpansion_exists hF.gauss hR.2 _ (fun p hp => hkp p (h2 p hp)) (fun p hp => hmf p (h2 p hp)) f hfR
  have := (wordExpansion [A.c.tor, q]).fin
  have h3 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (τ₀ f) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (τ f) := by
    rw [hτ₀g f]; exact gaussNorm_subst_le hF.seriesExpansion_exists hF.gauss hR.2 hg (hkτ f hfR)
  rw [hτ, hw2] at h3
  exact h3.trans (toFun_le_idealNorm_of_mem_pullback hL A hs.1 hJ.1 hRs hR.2 f hf)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end UnitRadiusInvariance

section GaussPointDomination

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def]; rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def]; rfl⟩

theorem mul_mem_spanIn_image {O : Subalgebra k K} {S : Set K} {x : K} (c : K) (hx : x ∈ spanIn O S) :
    c * x ∈ spanIn O ((fun y => c * y) '' S) := by
  unfold spanIn at *
  have e : ((fun y => c * y) '' S) = (LinearMap.mulLeft O c) '' S := rfl
  rw [e, Submodule.span_image]
  exact ⟨x, hx, rfl⟩

theorem eq_spanIn_singleton_of_integralClosureIdeal_eq (hIcl : IntegralClosureProperties k) {R : Subalgebra k K} (hN : IsNormal R) {I : Set K} (_hIR : I ⊆ R)
    (hI : spanIn R I = I) {g : K} (hg : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = spanIn R {g}) : I = spanIn R {g} := by
  have hsub : I ⊆ spanIn R {g} := by
    rw [← hg]
    intro x hx
    apply hIcl.span.2.2.1
    rw [hI]
    exact hx
  by_cases g0 : g = 0
  · subst g0
    have hz : spanIn R ({0} : Set K) = {0} := by
      unfold spanIn
      rw [Submodule.span_singleton_eq_bot.2 rfl]
      rfl
    rw [hz] at hsub ⊢
    apply Set.Subset.antisymm hsub
    rw [Set.singleton_subset_iff, ← hI]
    exact Submodule.zero_mem _
  · set I' : Set K := (fun y => g⁻¹ * y) '' I
    have hI'R : I' ⊆ R := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (hsub hx)
      show g⁻¹ * (r * g) ∈ R
      rw [mul_comm r g, ← mul_assoc, inv_mul_cancel₀ g0, one_mul]
      exact hr
    have hgI : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
      rw [hg]
      exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    have h1 : (1 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I' := by
      rw [hIcl.val]
      intro O hO hRO
      have := mul_mem_spanIn_image (O := O) g⁻¹ ((hIcl.val.1 hgI) O hO hRO)
      rwa [inv_mul_cancel₀ g0] at this
    obtain ⟨-, n, hn⟩ := hIcl.sub hN hI'R h1
    rw [one_pow] at hn
    have h3 := mul_mem_spanIn_image (O := R) g hn
    have e : (fun y => g * y) '' I' = I := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        show g * (g⁻¹ * y) ∈ I
        rw [← mul_assoc, mul_inv_cancel₀ g0, one_mul]
        exact hy
      · intro hx
        refine ⟨g⁻¹ * x, ⟨x, hx, rfl⟩, ?_⟩
        show g * (g⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ g0, one_mul]
    rw [e, mul_one, hI] at h3
    apply Set.Subset.antisymm hsub
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    rw [← hI]
    have : r * g = (⟨r, hr⟩ : R) • g := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h3)

theorem integralClosureIdeal_spanIn_singleton_of_isNormal (hIcl : IntegralClosureProperties k) {R : Subalgebra k K} (hN : IsNormal R) {I : Set K} {g : K}
    (h : I = spanIn R {g}) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = spanIn R {g} := by
  rw [h, hIcl.span.2.1, hIcl.princ hN]

theorem exists_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem isStable_of_sameFamiliesAt {j} {F : TorusVarietyWithBoundary k K j} {V V' : BirationalSpace k K} {c : PresentationChain F V} {c' : PresentationChain F V'}
    (hsame : SameFamiliesAt c c') {J : IdealSheaf k K} (h : IsStable c V' J) : IsStable c' V' J := by
  refine ⟨h.1, h.2.1, fun m' hm' => ?_⟩
  obtain ⟨m, hm, hAt⟩ := exists_mem_left_of_forall₂ hsame hm'
  intro R hR p hp f hf
  rw [hAt R hR] at hp
  exact h.2.2 m hm R hR p hp f hf

end

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem isDominatedAt_of_isGaussPoint (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) (W J : IdealSheaf k A.K) (z ζ : A.Point)
    (hW : A.IsStable W) (hJ : A.IsStable J) (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) (hGd : IsLogRegularAtCenter A.F W ζ)
    (hPr : IsPrincipalAtCenter A.F W J ζ) : A.IsDominatedAt W J z := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hoX : IsOpenIn A.space A.space := isOpenIn_self hL.var hX
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space W) := hL.model.isModel_normalizedBlowup hMX hW.1
  obtain ⟨hVs, hIs, hMod, -, htube, hone⟩ := hL.model.var hMs
  have hos := isOpenIn_self hL.var hVs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv W (normalizedBlowup A.space W) hW hos
  have hInvW : IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hEqc : IsEquivariant A.c (normalizedBlowup A.space W) := (hF.chainProperties.isEquivariant_and_blowup_of_isStable A.c hX A.F.inv hInvW).2
  have hz' : z ∈ A.F.tube (normalizedBlowup A.space W) := by
    rw [htube]
    exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  obtain ⟨z₀, ⟨hz₀, hzz₀⟩, -⟩ := hL.model.centre hMs hz
  obtain ⟨ξ, ⟨hξ, hζξ⟩, hξG⟩ := hGd
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀ ξ hξ hzz₀ hζξ
  have hgood : IsLogRegular A.boundaryIdeal z₀ := hGaussPoint.2.1 hξG
  obtain ⟨ξ', ⟨hξ', hζξ'⟩, hP⟩ := hPr
  have hξe : ξ' = ξ := hL.valuation_point.cen_uniq hVs hξ' hξ hζξ' hζξ
  rw [hξe] at hP
  have hEqc' : IsEquivariant c' (normalizedBlowup A.space W) := (hF.chainProperties.isEquivariant_and_blowup_of_isStable c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1
  have hInvP : IsStable A.c (normalizedBlowup A.space W) (pullback A.space J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hInvP' : IsStable c' (normalizedBlowup A.space W) (pullback A.space J) := isStable_of_sameFamiliesAt hsame hInvP
  have hSI : IsStrictlyStable c' (normalizedBlowup A.space W) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) := (hF.stability.icl_rad c' hVs hIs hEqc' hInvP').1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ)).2.1
  have hPξ : IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback A.space J)) ξ := ⟨g, integralClosureIdeal_spanIn_singleton_of_isNormal hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀)).2.1
  obtain ⟨hIdealSubsetRing, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀
  have hPz : IsPrincipalAt (pullback A.space J) z₀ := ⟨g', eq_spanIn_singleton_of_integralClosureIdeal_eq hL.icl hNz hIdealSubsetRing hIs' hg'⟩
  exact hC.cn.pr_see A.pp hW.1 hJ.1 hz ⟨z₀, ⟨hz₀, hzz₀⟩, hgood⟩ ⟨z₀, ⟨hz₀, hzz₀⟩, hPz⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RhoCriteria

end GaussPointDomination
