module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety

@[expose] public section

section IdealNorm

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem powIdeal_zero (π : IdealSheaf k K) : powIdeal π 0 = fun R : Subalgebra k K => (R : Set K) := by
  funext R
  ext x
  simp only [powIdeal, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem idealNorm_eq_sSup_of_unique_center {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hR : R ∈ W) (c : w.HasCenterOn R)
    (u : ∀ R' ∈ W, w.HasCenterOn R' → R' = R) : idealNorm W J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', h', c', f, hf, rfl⟩
    obtain rfl := u R' h' c'
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem sSup_image_toFun_mono {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {I J : Set K} (hSubset : I ⊆ J)
    (hJ : J ⊆ R) (hne : I.Nonempty) : sSup (w.v '' I) ≤ sSup (w.v '' J) :=
  csSup_le_csSup ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1⟩ (hne.image _)
    (Set.image_mono hSubset)

theorem sSup_image_toFun_le_one {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {J : Set K} (hJ : J ⊆ R)
    (hne : J.Nonempty) : sSup (w.v '' J) ≤ 1 :=
  csSup_le (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact (c.2 f (hJ hf)).1)

theorem le_sSup_image_toFun {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {J : Set K} (hJ : J ⊆ R) {f : K}
    (hf : f ∈ J) : w.v f ≤ sSup (w.v '' J) :=
  le_csSup ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact (c.2 g (hJ hg)).1⟩ ⟨f, hf, rfl⟩

theorem isMonomialIdeal_congr {π π' J : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) :
    IsMonomialIdeal π J R ↔ IsMonomialIdeal π' J R := by
  unfold IsMonomialIdeal monomials
  rw [e]

theorem isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : IsLogRegular π R ↔ IsLogRegular π' R := by
  unfold IsLogRegular
  rw [e]

theorem isSimpleNormalCrossingsAt_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : IsSimpleNormalCrossingsAt π R ↔ IsSimpleNormalCrossingsAt π' R := by
  unfold IsSimpleNormalCrossingsAt
  rw [e]

theorem continuous_idealNorm_of_isCosupportedIn {j : ℕ} (F : TorusVarietyWithBoundary k K j) {σ : IdealSheaf k K} (h1 : IsCoherentIdeal F.X σ) (h2 : IsCosupportedIn F.X σ F.π) :
    @Continuous _ _ F.normTopology _ (idealNorm F.X σ) :=
  continuous_iInf_dom (i := ⟨σ, h1, h2⟩) continuous_induced_dom

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

end IdealNorm

section StablePrincipalDomination

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_oneIdeal (H : LocalResolutionHypotheses k) (A : LocalizedFrame k) : A.IsStable A.oneIdeal := by
  have so := H.so A.K A.j A.F A.c
  have := (so.2 _ _ so.1 so.1).2.2 0
  rwa [powIdeal_zero] at this

theorem pullback_self (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {R} (hR : R ∈ A.space) :
    pullback A.space J R = J R := hI.pull_self A.F.var hJ hR

theorem isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) : IsCosupportedIn A.space J A.F.π := by
  intro R hR
  rw [← pullback_self hI A A.F.idl hR]
  exact hJ.2.2 R hR

theorem isCoherentIdeal_oneIdeal (A : LocalizedFrame k) : IsCoherentIdeal A.space A.oneIdeal := isAdmissibleIdeal_top.1

theorem exp_neg_one_pos_and_lt_half : 0 < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))])

theorem idealNorm_oneIdeal_le_one (hPt : ValuativePointProperties k) (A : LocalizedFrame k) {w : A.Point} (hw : ∃ R ∈ A.space, w.HasCenterOn R) : idealNorm A.space A.oneIdeal w ≤ 1 :=
  (hPt.norm_ops A.F.var (isCoherentIdeal_oneIdeal A) (isCoherentIdeal_oneIdeal A) hw).2.2.2.2.2.1

theorem one_not_mem_of_idealNorm_lt_one (hPt : ValuativePointProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {w : A.Point} {R} (hR : R ∈ A.space)
    (c : w.HasCenterOn R) (h : idealNorm A.space J w < 1) : (1 : A.K) ∉ J R := fun h1 =>
  (ne_of_lt h) ((hPt.norm_ops A.F.var hJ hJ ⟨R, hR, c⟩).2.2.2.2.2.2 R hR c |>.2 h1)

theorem exists_isStable_isDominatedAt_of_isStablePrincipal (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (J σ : IdealSheaf k A.K) (hE : A.HasRelativeResolution)
    (hJ : A.IsStable J) (hσ : IsStablePrincipal A σ) (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → IsLogRegular A.F.π R ∧ IsPrincipalAt J R) :
    ∃ I, A.IsStable I ∧ (∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I J w) ∧
      ∀ w ∈ A.F.normalizedTube, idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w := by
  have h1 := isStable_oneIdeal H A
  obtain ⟨I, hIst, hsee, heq⟩ := hE J σ A.oneIdeal A.oneIdeal (Real.exp (-1)) (1 / 2) hJ hσ.1 h1 h1 exp_neg_one_pos_and_lt_half.1
    exp_neg_one_pos_and_lt_half.2 (by
      intro w hw hle
      refine ⟨{w' | idealNorm A.space σ w' < 1},
        @Continuous.isOpen_preimage _ _ A.F.normTopology _ _ (continuous_idealNorm_of_isCosupportedIn A.F hσ.1.1.1 (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI A hσ.1.1)) _ isOpen_Iio, ?_, ?_⟩
      · show idealNorm A.space σ w < 1
        have := idealNorm_oneIdeal_le_one hPt A hw.1.2.2
        linarith
      · rintro w' ⟨hlt, hw'⟩
        obtain ⟨R, hR, c⟩ := hw'.1.2.2
        obtain ⟨gR, pJ⟩ := hg R hR (one_not_mem_of_idealNorm_lt_one hPt A hσ.1.1.1 hR c hlt)
        have S := fun I' J' (a : A.IsStable I') (b : A.IsStable J') => hS A w' hw' A.oneIdeal I' J' h1 a b
        have hn : normalizedBlowup A.space A.oneIdeal = A.space := (S A.oneIdeal A.oneIdeal h1 h1).2.2.2.2.2.2.2
        have cn : IsCenterOnBlowup A.F A.oneIdeal w' R := ⟨hn ▸ hR, c⟩
        have gd : IsLogRegular A.boundaryIdeal R := (isLogRegular_congr (pullback_self hI A A.F.idl hR)).2 gR
        have see : ∀ J', A.IsStable J' → IsPrincipalAt J' R → A.IsDominatedAt A.oneIdeal J' w' := fun J' hJ' p =>
          (S A.oneIdeal J' h1 hJ').2.2.2.1 R cn gd (by rw [IsPrincipalAt, pullback_self hI A hJ'.1.1 hR]; exact p)
        refine ⟨see J hJ pJ, see σ hσ.1 (hσ.2 R hR), see A.oneIdeal h1 ⟨1, (spanIn_one R).symm⟩⟩)
  exact ⟨I, hIst, hsee, fun w hw h => heq w hw h⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

end StablePrincipalDomination

section LogRegularCentersOfBlowup

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_normalizedBlowup_liesOver_isLogRegularAtCenter (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hLS : BlowupMonomializesOnLogRegularLocus k) (hLR : LogResolutionOfLogRegularLocus k) (A : LocalizedFrame k) (J I : IdealSheaf k A.K)
    (hJ : A.IsStable J) (hI : A.IsStable I) (hsee : ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I J w) :
    ∃ I₁ a, A.IsStable I₁ ∧ A.IsStable a ∧ BirationalSubalgebras.LiesOver (normalizedBlowup A.space a) (normalizedBlowup A.space I₁) ∧
      (∀ R' ∈ normalizedBlowup A.space a, ∀ R ∈ normalizedBlowup A.space I₁, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R') ∧
      ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I₁ A.oneIdeal w ∧ IsLogRegularAtCenter A.F I₁ w ∧ IsPrincipalAtCenter A.F I₁ J w ∧ A.IsEquivalentAt a I₁ w ∧ A.IsEquivalentAt I₁ I w := by
  have hone := isStable_oneIdeal H A
  obtain ⟨I₁, hI₁, -, hls⟩ := hLS A I J hI hJ
  obtain ⟨a, ha, hov, hsnc, -, hlr⟩ := hLR A I₁ hI₁
  refine ⟨I₁, a, hI₁, ha, hov, hsnc, fun w hw => ?_⟩
  have S := fun I' I'' J' (x : A.IsStable I') (y : A.IsStable I'') (z : A.IsStable J') => hS A w hw I' I'' J' x y z
  have see1 : A.IsDominatedAt I A.oneIdeal w := (S I I J hI hI hJ).2.1 (hsee w hw)
  have eqv : A.IsEquivalentAt I₁ I w := (hls w hw).1 see1
  have see2 : A.IsDominatedAt I₁ A.oneIdeal w := (S I₁ I A.oneIdeal hI₁ hI hone).1 eqv.1 see1
  have good : IsLogRegularAtCenter A.F I₁ w := (S I₁ I₁ A.oneIdeal hI₁ hI₁ hone).2.2.1 see2
  exact ⟨see2, good, (hls w hw).2 (hsee w hw), hlr w hw see2, eqv⟩

theorem eq_spanIn_one_of_one_mem_boundaryIdeal (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {R} (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ A.boundaryIdeal R) :
    J R = spanIn R {1} := by
  obtain ⟨n, hn⟩ := (hJ.2.2 R hR h1).2
  rw [one_pow, spanIn_eq_self A.F.inv hJ.1 hR] at hn
  rw [spanIn_one]
  apply Set.Subset.antisymm (ideal_subset A.F.inv hJ.1 hR)
  intro x hx
  rw [← spanIn_eq_self A.F.inv hJ.1 hR]
  have hmem : (⟨x, hx⟩ : R) • (1 : A.K) ∈ span R (J R) := smul_mem _ _ (subset_span hn)
  simpa [Subalgebra.smul_def, spanIn] using hmem

theorem isSimpleNormalCrossingsAt_and_isPrincipalAt_of_liesOver (H : LocalResolutionHypotheses k) (hI : IdealSheafProperties k) (hPt : ValuativePointProperties k) (hM : ModelProperties k) (hMonomialIdealProperties : MonomialIdealProperties k) (A : LocalizedFrame k) (J I₁ a : IdealSheaf k A.K)
    (hJ : A.IsStable J) (hI₁ : A.IsStable I₁) (ha : A.IsStable a) (hov : BirationalSubalgebras.LiesOver (normalizedBlowup A.space a) (normalizedBlowup A.space I₁))
    (hsnc : ∀ R' ∈ normalizedBlowup A.space a, ∀ R ∈ normalizedBlowup A.space I₁, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R')
    (hw : ∀ w ∈ A.F.normalizedTube, IsLogRegularAtCenter A.F I₁ w ∧ IsPrincipalAtCenter A.F I₁ J w) :
    ∀ R ∈ normalizedBlowup A.space a, IsSimpleNormalCrossingsAt A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space J) R := by
  intro R hR
  have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.space a) := hM.isModel_normalizedBlowup (hM.self A.F).1 ha.1
  by_cases h1 : (1 : A.K) ∈ A.boundaryIdeal R
  · obtain ⟨hRX, hπ⟩ := ((hM.var hmod).2.2.2.2.2 R).1 ⟨hR, h1⟩
    refine ⟨(isSimpleNormalCrossingsAt_congr (pullback_self hI A A.F.idl hRX)).2 ((hMonomialIdealProperties A).2.2.2.2.2 R hRX hπ), ?_⟩
    rw [IsPrincipalAt, pullback_self hI A hJ.1.1 hRX]
    exact ⟨1, eq_spanIn_one_of_one_mem_boundaryIdeal A hJ.1 hRX h1⟩
  · obtain ⟨w, hwL, -, c⟩ := ((hM.surj hmod hR).2 h1)
    obtain ⟨R₁, hR₁, dom⟩ := hov R hR
    have c₁ := hasCenter_of_dominates c dom
    have hv : IsNormalSeparatedVariety (normalizedBlowup A.space I₁) := (hM.var (hM.isModel_normalizedBlowup (hM.self A.F).1 hI₁.1)).1
    obtain ⟨⟨R₂, ⟨h₂, c₂⟩, g⟩, ⟨R₃, ⟨h₃, c₃⟩, p⟩⟩ := hw w hwL
    obtain rfl := hPt.cen_uniq hv hR₁ h₂ c₁ c₂
    obtain rfl := hPt.cen_uniq hv hR₁ h₃ c₁ c₃
    refine ⟨hsnc R hR R₁ hR₁ dom g, ?_⟩
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hwL.1
    obtain ⟨g', e⟩ := p
    have e1 : span R₁ (J R₀) = span R₁ {g'} :=
      SetLike.coe_injective (by rw [← C.pullback_eq_span c₁ (C.le_of_isCenterInBlowup ⟨hR₁, c₁⟩), e]; rfl)
    refine ⟨g', ?_⟩
    rw [C.pullback_eq_span c (C.le_of_isCenterInBlowup ⟨hR, c⟩), spanIn, ← span_span_of_le dom.1 (J R₀), e1, span_span_of_le dom.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

end LogRegularCentersOfBlowup

section TaylorCoeffIdealsOnTubes

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem zero_mem_of_isCoherentIdeal {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K}
    (hW : F.G.IsCoveredByGradedCharts W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : (0 : K) ∈ J R := by
  rw [← spanIn_eq_self hW hJ hR]
  exact zero_mem _

theorem subset_of_isTaylorCoeffIdeal {K : Type u} [Field K] [Algebra k K] {π a MI : IdealSheaf k K} {R : Subalgebra k K}
    (hMI : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal π a MI R) : a R ⊆ MI R := by
  obtain ⟨cc, τ, h0, -, e⟩ := hMI
  intro f hf
  rw [e]
  exact subset_span ⟨f, hf, 0, by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]⟩

theorem sSup_image_taylorCoeffIdeal_le_of_mem_normalizedTube (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (σ I I₁ a MI : IdealSheaf k A.K)
    (hσ : A.IsStable σ) (hI0 : A.IsStable I) (hI₁ : A.IsStable I₁) (ha : A.IsStable a)
    (heq : ∀ w ∈ A.F.normalizedTube, idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w)
    (hw : ∀ w ∈ A.F.normalizedTube, A.IsEquivalentAt a I₁ w ∧ A.IsEquivalentAt I₁ I w)
    {R} (hRX : R ∈ A.space) (hσR : σ R ⊆ A.F.π R) (hMI : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal A.boundaryIdeal a MI R)
    {w : A.Point} (hwL : w ∈ A.F.normalizedTube) (c : w.HasCenterOn R) : sSup (w.v '' MI R) ≤ sSup (w.v '' a R) := by
  have u : ∀ R' ∈ A.space, w.HasCenterOn R' → R' = R := fun R' h c' => hPt.cen_uniq A.F.var h hRX c' c
  have nσ := idealNorm_eq_sSup_of_unique_center (J := σ) hRX c u
  have nπ := idealNorm_eq_sSup_of_unique_center (J := A.F.π) hRX c u
  have na := idealNorm_eq_sSup_of_unique_center (J := a) hRX c u
  have hone : idealNorm A.space A.oneIdeal w = 1 :=
    ((hPt.norm_ops A.F.var (isCoherentIdeal_oneIdeal A) (isCoherentIdeal_oneIdeal A) ⟨R, hRX, c⟩).2.2.2.2.2.2 R hRX c).2 R.one_mem
  have hσle : idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w := by
    rw [hone, mul_one, ← hwL.2, nσ, nπ]
    exact sSup_image_toFun_mono c hσR (ideal_subset A.F.inv A.F.idl hRX) ⟨0, zero_mem_of_isCoherentIdeal A.F.inv hσ.1.1 hRX⟩
  obtain ⟨N, -, hN, hall⟩ := heq w hwL hσle
  have e0 := hall w ⟨hN, hwL⟩
  have h1 := isStable_oneIdeal H A
  have S := fun I' I'' J' (x : A.IsStable I') (y : A.IsStable I'') (z : A.IsStable J') => hS A w hwL I' I'' J' x y z
  have s1 : A.IsDominatedAt A.oneIdeal I₁ w := (S A.oneIdeal I I₁ h1 hI0 hI₁).1 e0.2 (hw w hwL).2.2
  have s2 : A.IsDominatedAt A.oneIdeal a w := (S A.oneIdeal I₁ a h1 hI₁ ha).1 s1 (hw w hwL).1.2
  have hn : normalizedBlowup A.space A.oneIdeal = A.space := (S A.oneIdeal A.oneIdeal A.oneIdeal h1 h1 h1).2.2.2.2.2.2.2
  obtain ⟨R', hR', c', ht⟩ := s2
  obtain rfl := u R' (hn ▸ hR') c'
  rw [pullback_self hI A ha.1.1 hRX] at ht
  have nn : 0 ≤ idealNorm A.space a w := (hPt.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R', hRX, c⟩).2.2.2.2.1
  have hb := H.see A.K A.j A.F A.space R' (a R') (MI R') (H.sm A.K A.j A.F) hRX (ideal_subset A.F.inv ha.1.1 hRX) hMI
    w hwL.1 c (idealNorm A.space a w) nn ht
  rw [← na]
  exact csSup_le ⟨_, 0, subset_of_isTaylorCoeffIdeal hMI (zero_mem_of_isCoherentIdeal A.F.inv ha.1.1 hRX), rfl⟩
    (by rintro _ ⟨g, hg, rfl⟩; exact hb g hg)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

end TaylorCoeffIdealsOnTubes

section MonomialIntegralClosureIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_eq_of_sSup_image_le_on_tube (H : LocalResolutionHypotheses k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (a MI : IdealSheaf k A.K) (V₀ : BirationalSpace k A.K)
    (hsub : V₀ ⊆ A.space) (hvar : IsNormalSeparatedVariety V₀) (hqa : IsCoherentIdeal V₀ a) (hqMI : IsCoherentIdeal V₀ MI) (ha : A.IsStable a)
    (hs : ∀ R ∈ V₀, a R ⊆ MI R ∧ MI R ⊆ R)
    (hL : ∀ w ∈ A.F.normalizedTube, ∀ R ∈ V₀, w.HasCenterOn R → sSup (w.v '' MI R) ≤ sSup (w.v '' a R)) :
    ∀ w ∈ A.F.tube V₀, idealNorm V₀ a w = idealNorm V₀ MI w := by
  rintro w ⟨hwR, hw1, R, hR, c⟩
  have hRX := hsub hR
  have u0 : ∀ R' ∈ V₀, w.HasCenterOn R' → R' = R := fun R' h c' => hPt.cen_uniq A.F.var (hsub h) hRX c' c
  rw [idealNorm_eq_sSup_of_unique_center hR c u0, idealNorm_eq_sSup_of_unique_center hR c u0]
  have z := zero_mem_of_isCoherentIdeal A.F.inv ha.1.1 hRX
  have haR : a R ⊆ R := (hs R hR).1.trans (hs R hR).2
  refine le_antisymm (sSup_image_toFun_mono c (hs R hR).1 (hs R hR).2 ⟨0, z⟩) ?_
  have hwX : w ∈ A.F.tube A.space := ⟨hwR, hw1, R, hRX, c⟩
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hwX
  obtain rfl := C.uniq R hRX c
  have qπ : A.F.IsAdmissibleIdeal A.space A.F.π := (H.so A.K A.j A.F A.c).1.1
  have npos := (C.exists_eq_idealNorm_and_pos_and_le H qπ).2.1
  have nops := hPt.norm_ops A.F.var A.F.idl A.F.idl ⟨R, hRX, c⟩
  rcases eq_or_lt_of_le nops.2.2.2.2.2.1 with h | h
  · have h1 : (1 : A.K) ∈ A.F.π R := (nops.2.2.2.2.2.2 R hRX c).1 h
    have h1a : (1 : A.K) ∈ a R := by
      rw [eq_spanIn_one_of_one_mem_boundaryIdeal A ha.1 hRX (by show (1 : A.K) ∈ pullback A.space A.F.π R; rw [pullback_self hI A A.F.idl hRX]; exact h1)]
      exact subset_span rfl
    calc sSup (w.v '' MI R) ≤ 1 := sSup_image_toFun_le_one c (hs R hR).2 ⟨0, (hs R hR).1 z⟩
      _ = w.v 1 := w.one.symm
      _ ≤ sSup (w.v '' a R) := le_sSup_image_toFun c haR h1a
  · have hlog : Real.log (idealNorm A.space A.F.π w) < 0 := Real.log_neg npos h
    have hl0 : Real.log (idealNorm A.space A.F.π w) ≠ 0 := ne_of_lt hlog
    have ht : 0 < -1 / Real.log (idealNorm A.space A.F.π w) := div_pos_of_neg_of_neg (by norm_num) hlog
    obtain ⟨w', hpow, hcen, hnorm⟩ := hPt.pow w _ ht
    have c' : w'.HasCenterOn R := (hcen R).2 c
    have hw'L : w' ∈ A.F.normalizedTube := by
      refine ⟨⟨by rw [hpow.1]; exact hwR, by rw [hpow.1]; exact hw1, R, hRX, c'⟩, ?_⟩
      rw [hnorm A.space A.F.π A.F.var A.F.idl, Real.rpow_def_of_pos npos]
      congr 1; field_simp
    have u0' : ∀ R' ∈ V₀, w'.HasCenterOn R' → R' = R := fun R' h c'' => u0 R' h ((hcen R').1 c'')
    have key := hL w' hw'L R hR c'
    rw [← idealNorm_eq_sSup_of_unique_center hR c' u0', ← idealNorm_eq_sSup_of_unique_center hR c' u0', hnorm V₀ MI hvar hqMI, hnorm V₀ a hvar hqa,
      idealNorm_eq_sSup_of_unique_center hR c u0, idealNorm_eq_sSup_of_unique_center hR c u0] at key
    exact (Real.rpow_le_rpow_iff (le_trans (w.nonneg 0) (le_sSup_image_toFun c (hs R hR).2 ((hs R hR).1 z)))
      (le_trans (w.nonneg 0) (le_sSup_image_toFun c haR z)) ht).1 key

theorem isMonomialIdeal_integralClosureIdeal_of_isStablePrincipal (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (hMonomialIdealProperties : MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : IntegralClosureEqOfNormEq k)
    (A : LocalizedFrame k) (J σ I I₁ a : IdealSheaf k A.K) (hσ : IsStablePrincipal A σ)
    (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → IsLogRegular A.F.π R ∧ IsPrincipalAt J R)
    (hI0 : A.IsStable I) (hI₁ : A.IsStable I₁) (ha : A.IsStable a)
    (heq : ∀ w ∈ A.F.normalizedTube, idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w)
    (hw : ∀ w ∈ A.F.normalizedTube, A.IsEquivalentAt a I₁ w ∧ A.IsEquivalentAt I₁ I w) :
    ∀ R ∈ A.space, σ R ⊆ A.F.π R → IsMonomialIdeal A.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal a) R := by
  intro R hRX hσR
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : BirationalSpace k A.K, V₀ = {R ∈ A.space | σ R ⊆ A.F.π R} := ⟨_, rfl⟩
  have hop := hI.le_open ⟨subset_rfl, fun R hR => let ⟨B, a, _, b, c⟩ := A.F.inv R hR; ⟨B, a, b, c⟩⟩ hσ.1.1.1 A.F.idl
  rw [← hV₀] at hop
  have hV₀o : IsOpenIn V₀ A.space := hop.1
  have hV₀i : A.F.G.IsCoveredByGradedCharts V₀ := hop.2 A.F.G A.F.inv hσ.1.1.2.1 A.F.πinv
  have mem : ∀ {R'}, R' ∈ V₀ ↔ R' ∈ A.space ∧ σ R' ⊆ A.F.π R' := by intro R'; rw [hV₀]; rfl
  have hR0 : R ∈ V₀ := mem.2 ⟨hRX, hσR⟩
  have hsub : V₀ ⊆ A.space := fun R' h => (mem.1 h).1
  have good : ∀ R' ∈ V₀, IsLogRegular A.F.π R' := by
    intro R' hR'
    by_cases h1 : (1 : A.K) ∈ σ R'
    · exact A.F.reg R' (mem.1 hR').1 ((mem.1 hR').2 h1)
    · exact (hg R' (mem.1 hR').1 h1).1
  have goodP : ∀ R' ∈ V₀, IsLogRegular (pullback A.space A.F.π) R' := fun R' h =>
    (isLogRegular_congr (pullback_self hI A A.F.idl (hsub h))).2 (good R' h)
  have qres : ∀ {J'}, A.F.IsAdmissibleIdeal A.space J' → A.F.IsAdmissibleIdeal V₀ J' := fun hQ =>
    ⟨fun B c s => hQ.1 B c (s.trans hsub), fun B c i s => hQ.2.1 B c i (s.trans hsub),
      fun R' h => hQ.2.2 R' (hsub h)⟩
  obtain ⟨MI, hqMI, hmm, -⟩ := H.mm A.K A.j A.F A.space V₀ a (H.sm _ _ _) hV₀o hV₀i goodP (qres ha.1)
  have hvar : IsNormalSeparatedVariety V₀ := H.ov A.K V₀ A.space A.F.var hV₀o ⟨R, hR0⟩
  have hL : ∀ w ∈ A.F.normalizedTube, ∀ R' ∈ V₀, w.HasCenterOn R' → sSup (w.v '' MI R') ≤ sSup (w.v '' a R') :=
    fun w hwL R' h c => sSup_image_taylorCoeffIdeal_le_of_mem_normalizedTube H hS hPt hI A σ I I₁ a MI hσ.1 hI0 hI₁ ha heq hw (mem.1 h).1 (mem.1 h).2
      (hmm R' h).1 hwL c
  have hte := idealNorm_eq_of_sSup_image_le_on_tube H hPt hI A a MI V₀ hsub hvar (qres ha.1).1 hqMI.1 ha
    (fun R' h => ⟨subset_of_isTaylorCoeffIdeal (hmm R' h).1, ideal_subset hV₀i hqMI.1 h⟩) hL
  have loc := (hIntegralClosureEqOfNormEq A.K A.j A.F A.space V₀ a MI (H.sm _ _ _) hV₀o (qres ha.1).1 hqMI.1 hte).1
  have mono := (hMonomialIdealProperties A).1 V₀ MI hV₀o hV₀i good hqMI
    (fun R' h => (isMonomialIdeal_congr (pullback_self hI A A.F.idl (hsub h))).1 (hmm R' h).2) R hR0
  unfold IsMonomialIdeal Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal at mono ⊢
  rw [loc R hR0]; exact mono

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable

end MonomialIntegralClosureIdeal

section SncModelOfResolvable

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
universe u

theorem sncModelOfResolvable_of_localResolutionHypotheses {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) (hS : MonomializationCalculus k)
    (hLS : BlowupMonomializesOnLogRegularLocus k) (hLR : LogResolutionOfLogRegularLocus k) (hMonomialIdealProperties : MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : GlobalPresentations.IntegralClosureEqOfNormEq k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k)
    (hM : BirationalSubalgebras.ModelProperties k) : SncModelOfResolvable k := by
  intro B J σ hE hJ hσ hg
  obtain ⟨I, hIst, hsee, heq⟩ := exists_isStable_isDominatedAt_of_isStablePrincipal H hS hPt hI B J σ hE hJ hσ hg
  obtain ⟨I₁, a, hI₁, ha, hov, hsnc, hw⟩ := exists_normalizedBlowup_liesOver_isLogRegularAtCenter H hS hLS hLR B J I hJ hIst hsee
  refine ⟨a, ha, ?_, ?_⟩
  · exact isSimpleNormalCrossingsAt_and_isPrincipalAt_of_liesOver H hI hPt hM hMonomialIdealProperties B J I₁ a hJ hI₁ ha hov hsnc
      (fun w h => ⟨(hw w h).2.1, (hw w h).2.2.1⟩)
  · exact isMonomialIdeal_integralClosureIdeal_of_isStablePrincipal H hS hPt hI hMonomialIdealProperties hIntegralClosureEqOfNormEq B J σ I I₁ a hσ hg hIst hI₁ ha heq
      (fun w h => ⟨(hw w h).2.2.2.1, (hw w h).2.2.2.2⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end SncModelOfResolvable
