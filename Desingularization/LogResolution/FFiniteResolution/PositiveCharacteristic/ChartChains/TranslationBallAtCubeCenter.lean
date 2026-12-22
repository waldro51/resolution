module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.SeparablePthPowers
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBallPreservation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionBallInvariance

@[expose] public section

section PrincipalChartOfDominates

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h₁ : Dominates a b) (h₂ : Dominates b c) : Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasCenter_of_dominates {w : SeminormPoint k K} {x R : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x R) : w.HasCenterOn R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro hx hR
    exact hx (isUnitIn_of_le hd.1 hR)
  · intro hR
    exact (hd.2 ⟨hf, hR⟩).2

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} {S S' : Set K} (h : R ≤ R') (hS : S ⊆ spanIn R' S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro f hf
  unfold spanIn at hf hS ⊢
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem mem_spanIn_singleton {R : Subalgebra k K} {f g : K} : f ∈ spanIn R {g} ↔ ∃ a ∈ R, f = a * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    show (a : K) * x ∈ R
    exact mul_mem a.2 hx

theorem subset_radicalIn_of_eq_spanIn_singleton {R : Subalgebra k K} {πR : Set K} {p m : K} (hπ : πR = spanIn R {p}) (hp : p ∈ radicalIn R {m}) :
    πR ⊆ radicalIn R {m} := by
  intro f hf
  rw [hπ, mem_spanIn_singleton] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨hpR, n, hn⟩ := hp
  refine ⟨mul_mem ha hpR, n, ?_⟩
  rw [mem_spanIn_singleton] at hn ⊢
  obtain ⟨b, hb, hb'⟩ := hn
  exact ⟨a ^ n * b, mul_mem (pow_mem ha n) hb, by rw [mul_pow, hb']; ring⟩

theorem self_mem_radicalIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) : m ∈ radicalIn R {m} :=
  ⟨hm, 1, by rw [pow_one]; exact subset_spanIn R {m} rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem isOpenIn_self (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hL.var.pt h hR⟩

theorem isPoint_of_mem (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt h hR
  exact ⟨A, hA, hRA⟩

theorem isPoint_of_mem_normalizedBlowup (hL : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (h : IsNormalSeparatedVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) : IsPoint R :=
  isPoint_of_mem hL (hL.normalizedBlowup.var h hJ).1 hR

theorem isIntegral_of_le (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem normalization_le_of_isNormal (hL : CommutativeAlgebraHypotheses k) {A R : Subalgebra k K} (hR : IsNormal R) (h : A ≤ R) : GlobalPresentations.normalization A ≤ R := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro z hz
  exact hR z (isIntegral_of_le hL h hz)

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro z hz
  unfold GlobalPresentations.normalization
  apply Algebra.subset_adjoin
  show IsIntegral A z
  exact isIntegral_algebraMap (R := A) (x := (⟨z, hz⟩ : A))

theorem normalization_mono (hL : CommutativeAlgebraHypotheses k) {A B : Subalgebra k K} (h : A ≤ B) : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B := by
  unfold GlobalPresentations.normalization
  exact Algebra.adjoin_mono fun z hz => isIntegral_of_le hL h hz

theorem isUnitIn_support_of_pos {w : SeminormPoint k K} {f : K} (hf : f ∈ w.R) (h : 0 < w.v f) : IsUnitIn w.R f := by
  by_contra hn
  have := (w.supp f hf).2 hn
  linarith

theorem toFun_le_one_of_hasCenter {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hf : f ∈ R) : w.v f ≤ 1 :=
  (hc.2 f hf).1

variable {j : ℕ}

theorem idealNorm_eq_max_of_spanIn_finite (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {w : SeminormPoint k K}
    (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : R ∈ F.X) (hc : w.HasCenterOn R) {T : Set K} (hT : T.Finite)
    (hTne : T.Nonempty) (hTR : T ⊆ R) (hJT : J R = spanIn R T) :
    0 < idealNorm F.X J w ∧ (∃ g ∈ T, idealNorm F.X J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm F.X J w :=
  ⟨hL.model.pos (hL.model.self F).1 (isOpenIn_self hL F.var) hJ.1 hJ.2.2 hw, hL.valuation_point.norm F.var hR hc hT hTne hTR hJT⟩

theorem pullback_boundaryIdeal_eq_spanIn_singleton (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ F.X) {p : K}
    (hp : F.π R₁ = spanIn R₁ {p}) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) (hd : Dominates S R₁) :
    pullback F.X F.π S = spanIn S {p} := by
  rw [hL.idls.pull_at F.var hR₁ hS hd, hp]
  refine Set.Subset.antisymm (spanIn_subset_spanIn le_rfl (spanIn_subset_spanIn hd.1 (subset_spanIn _ _))) ?_
  exact spanIn_subset_spanIn le_rfl (fun z hz => subset_spanIn S _ (subset_spanIn R₁ {p} hz))

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem exists_principal_chart_of_dominates (hL : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} (hpp : CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F) {t W : IdealSheaf k K} (hW : F.IsAdmissibleIdeal F.X W)
    {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) {x y : Subalgebra k K} (hx : IsCenterOnBlowup F W w x) (hy : IsCenterOnBlowup F t w y)
    (hxy : Dominates x y) :
    ∃ (R₁ : Subalgebra k K) (p s : K) (T : Set K), R₁ ∈ F.X ∧ Dominates y R₁ ∧ F.π R₁ = spanIn R₁ {p} ∧
      p ∈ R₁ ∧ IsUnitIn w.R p ∧ T.Finite ∧ T ⊆ R₁ ∧ s ∈ T ∧ W R₁ = spanIn R₁ T ∧ T ⊆ spanIn x {s} ∧
      x ∈ spec (normalizedBlowupChart y T s) ∧ idealNorm F.X W w = w.v s ∧ IsUnitIn w.R s := by
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hy.1
  have hdx : Dominates x R₁ := dominates_trans hxy hd
  have hcy : w.HasCenterOn R₁ := hasCenter_of_dominates hy.2 hd
  obtain ⟨p, hp⟩ := hpp R₁ hR₁
  have hpR : p ∈ R₁ :=
    (hL.idls.at_pt (isOpenIn_self hL F.var) F.idl hR₁).1 (by rw [hp]; exact subset_spanIn _ _ rfl)
  have hpU : IsUnitIn w.R p := by
    obtain ⟨hpos, ⟨g, hg, hgv⟩, -⟩ := idealNorm_eq_max_of_spanIn_finite hL (hL.model.self F).2 hw hR₁ hcy (Set.finite_singleton p)
      (Set.singleton_nonempty p) (by simpa using hpR) hp
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact isUnitIn_support_of_pos (hcy.1 hpR) (hgv ▸ hpos)
  obtain ⟨hWsub, -, T, hT, -, hSpanEq⟩ := hL.idls.at_pt (isOpenIn_self hL F.var) hW.1 hR₁
  have hTR : T ⊆ R₁ := fun z hz => hWsub (by rw [hSpanEq]; exact subset_spanIn _ _ hz)
  obtain ⟨s, hsT, hs0, hxs⟩ := (hL.normalizedBlowup.at_pt F.var hW.1 hR₁ hSpanEq).1 ⟨hx.1, hdx.1⟩
  have hbx : normalizedBlowupChart R₁ T s ≤ x := (hL.base.spec_iff.1 hxs).2.1
  have hTs : T ⊆ spanIn x {s} := by
    intro z hz
    rw [mem_spanIn_singleton]
    exact ⟨z / s, hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))),
      (div_mul_cancel₀ z hs0).symm⟩
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL F.var hW.1 hx.1
  have hxy' : x ∈ spec (normalizedBlowupChart y T s) := by
    refine hL.base.mid hxs (normalization_mono hL (Algebra.adjoin_mono
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 hd.1)))) ?_
    refine normalization_le_of_isNormal hL (hL.base.pt hxPt).2.1 ?_
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hxy.1 hz
    · exact hbx (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hcx := hx.2
  have hsx : s ∈ w.R := hcy.1 (hTR hsT)
  obtain ⟨hpos, ⟨g, hg, hgv⟩, hle⟩ := idealNorm_eq_max_of_spanIn_finite hL hW hw hR₁ hcy hT ⟨s, hsT⟩ hTR hSpanEq
  have hsle : w.v s ≤ idealNorm F.X W w := hle s (by rw [hSpanEq]; exact subset_spanIn _ _ hsT)
  have hgle : w.v g ≤ w.v s := by
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 (hTs hg)
    rw [w.mul a (hcx.1 ha) s hsx]
    have := toFun_le_one_of_hasCenter hcx ha
    have := w.nonneg s
    have := w.nonneg a
    nlinarith
  have hnorm : idealNorm F.X W w = w.v s := le_antisymm (by rw [hgv]; exact hgle) hsle
  exact ⟨R₁, p, s, T, hR₁, hd, hp, hpR, hpU, hT, hTR, hsT, hSpanEq, hTs, hxy', hnorm,
    isUnitIn_support_of_pos hsx (hnorm ▸ hpos)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end PrincipalChartOfDominates

section LogRegularAtCenter

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun e _ => mul_mem (hF _) (hG _)

theorem hasCoeffsIn_spanIn_of_isUnitMultiple {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K} (h : IsUnitMultiple (S : Set K) τ m) :
    HasCoeffsIn (spanIn S {m}) (τ m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  intro d
  rw [hτ, coeff_C_mul, mem_spanIn_singleton]
  exact ⟨coeff d u, hu d, by ring⟩

end

section
variable {k : Type u} [Field k]
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_radicalIn_of_mem_spanIn {R : Subalgebra k K} {I : Set K} (hI : spanIn R I ⊆ R) {f : K} (hf : f ∈ spanIn R I) :
    f ∈ radicalIn R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact hf⟩

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K : Type u} [Field K] [Algebra k K]

theorem one_mem_monomials {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, mem_spanIn_singleton]; exact ⟨f, hπ hf, by ring⟩⟩⟩

theorem eq_of_isCenterOnModel (hC : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} {w : SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K} (h : IsCenterOnBlowup F s w R) (h' : IsCenterOnBlowup F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem isLogRegular_of_isLogRegularAtCenter (hC : OrderCalculus k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} {w : SeminormPoint k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) {R : Subalgebra k K} (h : IsCenterOnBlowup F s w R) : IsLogRegular (pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [eq_of_isCenterOnModel hC hs hw h h']; exact hg'

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end LogRegularAtCenter

section UnitDenominatorFractions

section RenameInl

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasSubst_X_inl (σ υ : Type) [Finite σ] :
    HasSubst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
  hasSubst_of_constantCoeff_zero (fun l => by simp)

noncomputable def renameInlMap (i : K →ₐ[k] K') (σ υ : Type) [Finite σ] :
    MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ υ) K' :=
  ((substAlgHom (hasSubst_X_inl (K' := K') σ υ)).restrictScalars (⊥ : Subfield k)).comp
    (Desingularization.LogResolution.FFiniteRings.PDegree.algHomBotOfRingHom (k := k) (MvPowerSeries.map (i : K →+* K')))

variable (i : K →ₐ[k] K') {σ υ : Type} [Finite σ]

theorem mapInl_apply (F : MvPowerSeries σ K) :
    renameInlMap i σ υ F = subst (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K'))
      (MvPowerSeries.map (i : K →+* K') F) := by
  simp [renameInlMap, mapAlgHom_apply]

theorem mapInl_C (f : K) : renameInlMap i σ υ (C f) = C (i f) := by
  rw [mapInl_apply, map_C, subst_C]
  rfl

theorem mapInl_X (l : σ) : renameInlMap i σ υ (X l) = X (Sum.inl l) := by
  rw [mapInl_apply, map_X, subst_X (hasSubst_X_inl σ υ)]

theorem constantCoeff_mapInl (F : MvPowerSeries σ K) :
    constantCoeff (renameInlMap i σ υ F) = i (constantCoeff F) := by
  rw [mapInl_apply, PushedValuationIsInvariant.constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_X_inl σ υ) (fun l => by simp), constantCoeff_map]
  rfl

theorem hasCoeffsIn_mapInl (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'}
    (hS : ∀ g ∈ S, i g ∈ S')
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) :
    HasCoeffsIn (S' : Set K') (renameInlMap i σ υ F) := by
  have h1 : HasCoeffsIn (spanIn S' {1}) (MvPowerSeries.map (i : K →+* K') F) := by
    intro d
    rw [coeff_map, mem_spanIn_singleton]
    exact ⟨_, hS _ (hF d), by rw [mul_one]; rfl⟩
  have hnc : HasZeroConstantCoeffIn (S' : Set K')
      (fun l : σ => (X (Sum.inl l) : MvPowerSeries (σ ⊕ υ) K')) :=
    fun l => ⟨BallPushProperties.hasCoeffsIn_X S' _, by simp⟩
  have h2 := hSA.coefIn_subst hnc h1
  intro d
  rw [mapInl_apply]
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 (h2 d)
  rw [e, mul_one]
  exact ha

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end RenameInl

section TranslationBallOfPureTranscendental

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {σ υ : Type}

theorem isUnitMultiple_map_of_eq_renameInlMap [Finite σ] (hSA : PowerSeriesMapProperties k) {S : Subalgebra k K} {S' : Subalgebra k K'} (hS : ∀ g ∈ S, i g ∈ S')
    {τ : PowerSeriesHom k K' (σ ⊕ υ)} {q₀ : K → MvPowerSeries σ K} {f : K} (h : IsUnitMultiple (S : Set K) q₀ f)
    (hq : τ (i f) = renameInlMap i σ υ (q₀ f)) : IsUnitMultiple (S' : Set K') τ (i f) := by
  obtain ⟨u, hu, hu1, he⟩ := h
  refine ⟨renameInlMap i σ υ u, hasCoeffsIn_mapInl i hSA hS hu, by rw [constantCoeff_mapInl, hu1, map_one], ?_⟩
  rw [hq, he, map_mul, mapInl_C]

theorem exists_isTranslationBall_of_isPureTranscendentalBy [Fintype σ] [Fintype υ] (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (v : υ → K') (hV : IsPureTranscendentalBy i v) (q₀ : PowerSeriesHom k K σ) (x : σ → K)
    (ε : σ → Bool) (hb : IsTranslationBall k q₀ x ε) :
    ∃ q : PowerSeriesHom k K' (σ ⊕ υ), IsTranslationBall k q (Sum.elim (fun l => i (x l)) v) (Sum.elim ε fun _ => true) ∧
      (∀ f, q (i f) = renameInlMap i σ υ (q₀ f)) ∧ ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a)) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ υ) K' := (renameInlMap i σ υ).comp q₀
  obtain ⟨q, hqm, hqi, hqv⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun a => C (v a) * (1 + X (Sum.inr a))) hV.1 hV.2
    (fun f => by simp only [ψ, AlgHom.comp_apply]; rw [constantCoeff_mapInl, hb.1 f]) (fun a => by simp)
  refine ⟨q, ⟨hqm, BallPushProperties.generatesOverPthPowers_sumElim_of_isPureTranscendentalBy i v x hV hb.2.1, ?_, ?_, ?_⟩, fun f => hqi f, hqv⟩
  · have h2 := GaussExtensionBallInvariance.pDegree_add_card i v hV hb.2.2.1
    simpa [Fintype.card_sum] using h2
  · rintro (l | a)
    · simp only [Sum.elim_inl]
      rw [hqi]
      show renameInlMap i σ υ (q₀ (x l)) = _
      rw [hb.2.2.2.1 l]
      by_cases h : ε l = true <;> simp [h, map_mul, map_add, map_one, mapInl_C, mapInl_X]
    · simp only [Sum.elim_inr, if_true]
      rw [hqv]; simp
  · rintro (l | a) h
    · exact (map_ne_zero i).2 (hb.2.2.2.2 l h)
    · exact hV.1.ne_zero a

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end TranslationBallOfPureTranscendental

section UnitDenominatorFractions

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem hasCoeffsIn_C_of_mem {σ : Type} {S : Subalgebra k K} {c : K} (hc : c ∈ S) : HasCoeffsIn (S : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact S.zero_mem

theorem hasCoeffsIn_one {σ : Type} (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_pow {σ : Type} {S : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) (n : ℕ) :
    HasCoeffsIn (S : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one S
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

def unitDenominatorFractions (A B : Subalgebra k K) : Subalgebra k K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ A, IsUnitIn B b ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, b * d, A.mul_mem hb hd, BallPushProperties.isUnitIn_mul hbU hdU, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbU, rfl⟩ ⟨c, hc, d, hd, hdU, rfl⟩
    exact ⟨a * d + b * c, A.add_mem (A.mul_mem ha hd) (A.mul_mem hb hc), b * d, A.mul_mem hb hd,
      BallPushProperties.isUnitIn_mul hbU hdU, by rw [div_add_div _ _ hbU.2.1 hdU.2.1]⟩
  algebraMap_mem' := fun r => ⟨algebraMap k K r, A.algebraMap_mem r, 1, A.one_mem, BallPushProperties.isUnitIn_one B, by rw [div_one]⟩

variable (i : K →ₐ[k] K')

theorem isLocalizationOf_map_sup_adjoin {R A₂ : Subalgebra k K} (hloc : IsLocalizationOf A₂ R) (T : Set K') :
    IsLocalizationOf (A₂.map i ⊔ Algebra.adjoin k T) (Algebra.adjoin k (i '' (R : Set K) ∪ T)) := by
  set B' := Algebra.adjoin k (i '' (R : Set K) ∪ T)
  set A := A₂.map i ⊔ Algebra.adjoin k T
  have hmap : ∀ a ∈ A₂, i a ∈ A := fun a ha => (le_sup_left : A₂.map i ≤ A) ⟨a, ha, rfl⟩
  refine ⟨sup_le ?_ (Algebra.adjoin_mono Set.subset_union_right), ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Algebra.subset_adjoin (Or.inl ⟨a, hloc.1 ha, rfl⟩)
  · intro x hx
    have hle : B' ≤ unitDenominatorFractions A B' := by
      refine Algebra.adjoin_le ?_
      rintro _ (⟨f, hf, rfl⟩ | ht)
      · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 f hf
        refine ⟨i a, hmap a ha, i b, hmap b hb, ⟨Algebra.subset_adjoin (Or.inl ⟨b, hloc.1 hb, rfl⟩),
          (map_ne_zero i).2 hbU.2.1, ?_⟩, by rw [map_div₀]⟩
        rw [← map_inv₀]
        exact Algebra.subset_adjoin (Or.inl ⟨b⁻¹, hbU.2.2, rfl⟩)
      · exact ⟨_, (le_sup_right : Algebra.adjoin k T ≤ A) (Algebra.subset_adjoin ht), 1, A.one_mem,
          BallPushProperties.isUnitIn_one B', (div_one _).symm⟩
    exact hle hx

theorem isFractionSubalgebra_map_sup_adjoin (R : Subalgebra k K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → K')
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (T : Set K') (hT : Set.range v ⊆ T) :
    IsFractionSubalgebra (R.map i ⊔ Algebra.adjoin k T) := by
  intro z
  set D := R.map i ⊔ Algebra.adjoin k T
  let F : Subfield K' := Subfield.closure (D : Set K')
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map i, y ∈ D := fun y hy => (le_sup_left : R.map i ≤ D) hy
  have hk : ∀ c : k, algebraMap k K' c ∈ F := fun c => hDF _ (Subalgebra.algebraMap_mem D c)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ⟨a, ha, rfl⟩)) (hDF _ (hSD _ ⟨b, hb, rfl⟩))
    · exact hDF _ ((le_sup_right : Algebra.adjoin k T ≤ D) (Algebra.subset_adjoin (hT ⟨a, rfl⟩)))
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set K') ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem fg_map_sup_adjoin {A₂ : Subalgebra k K} (hA : A₂.FG) {T : Set K'} (hT : T.Finite) :
    (A₂.map i ⊔ Algebra.adjoin k T).FG :=
  (hA.map i).sup (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end UnitDenominatorFractions

end UnitDenominatorFractions

section RadicalInMap

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K')

theorem preserves_adjoin_image_union_of_preserves (hSA : PowerSeriesMapProperties k) (hK : PreservationProperties k) {σ υ : Type} [Finite σ] {R : Subalgebra k K} {q₀ : PowerSeriesHom k K σ}
    (hq0 : Preserves q₀ (R : Set K)) {p : K} (hps : IsUnitMultiple (R : Set K) q₀ p) (v : υ → K') (N : υ → ℕ)
    (hv0 : ∀ a, v a ≠ 0) (q : PowerSeriesHom k K' (σ ⊕ υ)) (hqi : ∀ f, q (i f) = renameInlMap i σ υ (q₀ f))
    (hqv : ∀ a, q (v a) = C (v a) * (1 + X (Sum.inr a))) :
    Preserves q (Algebra.adjoin k (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) : Set K') := by
  set B' := Algebra.adjoin k (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))
  have hsub : (i '' (R : Set K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) ⊆ B' :=
    Algebra.subset_adjoin
  have hiR : ∀ g ∈ R, i g ∈ B' := fun g hg => hsub (Or.inl ⟨g, hg, rfl⟩)
  have h1X : ∀ a, HasCoeffsIn (B' : Set K') (1 + X (Sum.inr a) : MvPowerSeries (σ ⊕ υ) K') :=
    fun a => BallPushProperties.hasCoeffsIn_add (hasCoeffsIn_one B') (BallPushProperties.hasCoeffsIn_X B' _)
  intro f hf
  refine hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) q (B := B') ?_ f hf
  rintro _ (⟨g, hg, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [hqi]
    exact hasCoeffsIn_mapInl i hSA hiR (hq0 g hg)
  · rw [hqv]
    exact hasCoeffsIn_mul (hasCoeffsIn_C_of_mem (hsub (Or.inr (Or.inl ⟨a, rfl⟩)))) (h1X a)
  · dsimp only
    have hcc : constantCoeff (1 + X (Sum.inr a) : MvPowerSeries (σ ⊕ υ) K') = 1 := by simp
    obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv (R := B') (h1X a) (by rw [hcc]; exact BallPushProperties.isUnitIn_one B')
    obtain ⟨u, hu, -, he⟩ := isUnitMultiple_map_of_eq_renameInlMap i hSA hiR hps (hqi p)
    have hinvq : q ((v a)⁻¹) = C ((v a)⁻¹) * (1 + X (Sum.inr a))⁻¹ := by
      have e1 : q ((v a)⁻¹) * q (v a) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (hv0 a), map_one]
      have e2 : q (v a) * (C ((v a)⁻¹) * (1 + X (Sum.inr a))⁻¹) = 1 := by
        rw [hqv]
        calc C (v a) * (1 + X (Sum.inr a)) * (C (v a)⁻¹ * (1 + X (Sum.inr a))⁻¹)
            = C (v a * (v a)⁻¹) * ((1 + X (Sum.inr a)) * (1 + X (Sum.inr a))⁻¹) := by
              rw [map_mul]; ring
          _ = 1 := by rw [mul_inv_cancel₀ (hv0 a), map_one, hmul, one_mul]
      exact left_inv_eq_right_inv e1 e2
    rw [div_eq_mul_inv, map_mul, map_pow, he, hinvq]
    have e3 : (C (i p) * u) ^ N a * (C (v a)⁻¹ * (1 + X (Sum.inr a))⁻¹) =
        C (i p ^ N a / v a) * (u ^ N a * (1 + X (Sum.inr a))⁻¹) := by
      rw [div_eq_mul_inv, map_mul, map_pow, mul_pow]; ring
    rw [e3]
    exact hasCoeffsIn_mul (hasCoeffsIn_C_of_mem (hsub (Or.inr (Or.inr ⟨a, rfl⟩))))
      (hasCoeffsIn_mul (hasCoeffsIn_pow hu _) hinv)

theorem map_mem_radicalIn_map {R : Subalgebra k K} {S : Subalgebra k K'} (hRS : ∀ g ∈ R, i g ∈ S) {f m : K}
    (h : f ∈ radicalIn R {m}) : i f ∈ radicalIn S {i m} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 hn
  exact ⟨hRS f hf, n, mem_spanIn_singleton.2 ⟨i a, hRS a ha, by rw [← map_pow, e, map_mul]⟩⟩

theorem mem_radicalIn_of_mem_spanIn_singleton {R : Subalgebra k K} {f m m' : K} (h : f ∈ radicalIn R {m}) (hm : m ∈ spanIn R {m'}) :
    f ∈ radicalIn R {m'} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨b, hb, e'⟩ := mem_spanIn_singleton.1 hm
  exact ⟨hf, n, mem_spanIn_singleton.2 ⟨a * b, R.mul_mem ha hb, by rw [e, e']; ring⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls

end RadicalInMap

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsTranslationBallAtCubeCenter_of_centersOnCubesAndBlowups (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hRS : RegularChartLogCoord k)
    (hCC : CentersOnCubesAndBlowups k) (hKN : KeepsNormalizationOfKeeps k) : ExistsTranslationBallAtCubeCenter k := by
  intro Ac B υ _ jc v N hcube Ξ₁ ζ' η₀ ζ C y hst hζ' hζ hres hCn hrad hy
  have hq : Ac.F.IsAdmissibleIdeal Ac.space Ξ₁ := hst.1
  have hfacts := hFL.cubeProperties Ac B jc υ v N hcube
  have hq' : B.F.IsAdmissibleIdeal B.space (pullbackIdeal jc Ac.space Ξ₁) := (hfacts.2.2.2.1 Ξ₁ hst).1
  have hgoodC : IsLogRegular Ac.boundaryIdeal C.R := by
    obtain ⟨L, -⟩ := hRS.toLog C (Ac.boundaryIdeal C.R) hrad
    exact ⟨L⟩
  have hgd := (hFL.cubeGood Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' hres ⟨C.R, hCn, hgoodC⟩).1
  have hgood : IsLogRegular B.boundaryIdeal y := isLogRegular_of_isLogRegularAtCenter hC hq' hζ hgd hy
  obtain ⟨R₁, p, -, -, hR₁, hd, hp, hpR, hpU, -⟩ := exists_principal_chart_of_dominates hL Ac.pp hq hζ' hCn hCn ⟨le_rfl, subset_rfl⟩
  have hCpt := hL.base.pt C.pt
  have hπC : Ac.boundaryIdeal C.R = spanIn C.R {p} := pullback_boundaryIdeal_eq_spanIn_singleton hL hR₁ hp hCpt.1 hd
  have hpC : p ∈ C.R := hd.1 hpR
  have hp0 : p ≠ 0 := hpU.2.1
  obtain ⟨hπy, hyspec⟩ := hCC.1 Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' C.R y p hres hCn hy hπC
  have hyl := hL.base.spec_iff.1 hyspec
  have hgy : ∀ g ∈ jc '' (C.R : Set Ac.K) ∪ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a), g ∈ y :=
    fun g hg => hyl.2.1 (le_normalization _ (Algebra.subset_adjoin hg))
  have hCy : ∀ g ∈ C.R, jc g ∈ y := fun g hg => hgy _ (Or.inl ⟨g, hg, rfl⟩)
  have hvy : ∀ a, v a ∈ y := fun a => hgy _ (Or.inr (Or.inl ⟨a, rfl⟩))
  have hpvy : ∀ a, jc p ^ N a / v a ∈ y := fun a => hgy _ (Or.inr (Or.inr ⟨a, rfl⟩))
  have hV : IsPureTranscendentalBy jc v := ⟨hcube.indep, hcube.gen⟩
  have hv0 : ∀ a, v a ≠ 0 := fun a => hcube.indep.ne_zero a
  obtain ⟨⟨q₀, hb0, hk0⟩, -⟩ := hRS.ball C
  obtain ⟨q, hball, hqi, hqv⟩ := exists_isTranslationBall_of_isPureTranscendentalBy jc hFC.hSeriesHomExtension v hV q₀ C.coord C.isLogCoord hb0
  have hmon := hRS.mon C
  have hxR : ∀ r, C.x r ∈ C.R := fun r => (hmon.1 r).1
  have hPR : (∏ r, C.x r) ∈ C.R := prod_mem fun r _ => hxR r
  have hpπ : p ∈ Ac.boundaryIdeal C.R := by rw [hπC]; exact subset_spanIn _ _ rfl
  have hπsubC : spanIn C.R (Ac.boundaryIdeal C.R) ⊆ C.R := by
    rw [hπC, spanIn_spanIn]; exact spanIn_subset (Set.singleton_subset_iff.2 hpC)
  have hprad : p ∈ radicalIn C.R {∏ r, C.x r} := by
    rw [← hrad]; exact mem_radicalIn_of_mem_spanIn hπsubC (subset_spanIn _ _ hpπ)
  have hPrad : (∏ r, C.x r) ∈ radicalIn C.R {p} := by
    have h1 : (∏ r, C.x r) ∈ radicalIn C.R (Ac.boundaryIdeal C.R) := by rw [hrad]; exact self_mem_radicalIn hPR
    obtain ⟨h2, n, hn⟩ := h1
    refine ⟨h2, n, ?_⟩
    rw [hπC, spanIn_spanIn] at hn
    exact hn
  have hpMon : C.IsMonomial p := (hmon.2.1 p hpC).2 ⟨hpC, hp0, subset_radicalIn_of_eq_spanIn_singleton rfl hPrad⟩
  have hps : IsUnitMultiple (C.R : Set Ac.K) q₀ p := hmon.2.2.2.2 q₀ hb0.1 hk0 p hpMon
  have hkB' := preserves_adjoin_image_union_of_preserves jc hFC.seriesExpansion_exists hFC.keep hk0.1 hps v N hv0 q hqi hqv
  obtain ⟨A₁, hA₁, hCA₁⟩ := C.pt
  have hloc₁ := (hL.base.spec_iff.1 hCA₁).2
  have hAfg := fg_map_sup_adjoin jc hA₁.1 ((Set.finite_range v).union (Set.finite_range fun a => jc p ^ N a / v a))
  have hAfrac := isFractionSubalgebra_map_sup_adjoin jc A₁ hA₁.2.1 v hcube.gen
    (Set.range v ∪ Set.range fun a => jc p ^ N a / v a) Set.subset_union_left
  have hAloc := isLocalizationOf_map_sup_adjoin jc hloc₁ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a)
  have hky : Preserves q (y : Set B.K) := hKN q _ _ y hball.1 hAfg hAfrac hAloc hkB' hyspec
  have hjp : jc p ∈ y := hCy p hpC
  have hjp0 : jc p ≠ 0 := (map_ne_zero jc).2 hp0
  have hsc_p : IsUnitMultiple (y : Set B.K) q (jc p) := isUnitMultiple_map_of_eq_renameInlMap jc hFC.seriesExpansion_exists hCy hps (hqi p)
  have hypt : IsPoint y := isPoint_of_mem_normalizedBlowup hL B.F.var hq'.1 hy.1
  have hπsub : B.boundaryIdeal y ⊆ y := by rw [hπy]; exact spanIn_subset (Set.singleton_subset_iff.2 hjp)
  have hscales : ∀ m ∈ monomials B.boundaryIdeal y, IsUnitMultiple (y : Set B.K) q m := by
    intro m hm
    refine hFC.keep.kmono q hball.1 hypt hky hπsub ⟨jc p, by rw [hπy]; exact subset_spanIn _ _ rfl, hjp0⟩ ?_
      hm.1 hm.2.1 hm.2.2
    intro g hg d
    rw [hπy] at hg ⊢
    have h1 := hFC.keep.kspan q hky (S := ({jc p} : Set B.K)) (T := ({jc p} : Set B.K))
      (by rintro _ rfl; exact hasCoeffsIn_spanIn_of_isUnitMultiple hsc_p) g hg
    exact mem_radicalIn_of_mem_spanIn (by rw [spanIn_spanIn]; exact spanIn_subset (Set.singleton_subset_iff.2 hjp))
      (subset_spanIn _ _ (h1 d))
  have hone : (1 : B.K) ∈ monomials B.boundaryIdeal y := one_mem_monomials hπsub
  have hmono : ∀ m, m ∈ y → m ≠ 0 → jc p ∈ radicalIn y {m} → m ∈ monomials B.boundaryIdeal y :=
    fun m h1 h2 h3 => ⟨h1, h2, subset_radicalIn_of_eq_spanIn_singleton hπy h3⟩
  refine ⟨hgood, q, hball, hky, hscales, ?_⟩
  rintro ((r | j | j) | a)
  · simp only [Sum.elim_inl, LogRegularLocalRing.isLogCoord, LogRegularLocalRing.coord, if_true]
    refine ⟨jc (C.x r), hmono _ (hCy _ (hxR r)) ((map_ne_zero jc).2 (C.x_ne r)) ?_, 1, hone, (div_one _).symm⟩
    refine map_mem_radicalIn_map jc hCy (mem_radicalIn_of_mem_spanIn_singleton hprad (mem_spanIn_singleton.2 ⟨∏ j ∈ Finset.univ.erase r, C.x j,
      prod_mem fun j _ => hxR j, (Finset.prod_erase_mul _ _ (Finset.mem_univ r)).symm⟩))
  · simp only [Sum.elim_inl, Sum.elim_inr, LogRegularLocalRing.isLogCoord, LogRegularLocalRing.coord, Bool.false_eq_true, if_false]
    have : C.y j ∈ nonUnitsIn C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact hCy _ this.1
  · simp only [Sum.elim_inl, Sum.elim_inr, LogRegularLocalRing.isLogCoord, LogRegularLocalRing.coord, Bool.false_eq_true, if_false]
    have := Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift C.dim.1 C.res j
    rw [MvPolynomial.aeval_X] at this
    exact hCy _ this.1
  · simp only [Sum.elim_inr, if_true]
    refine ⟨v a, hmono _ (hvy a) (hv0 a) ⟨hjp, N a, mem_spanIn_singleton.2 ⟨jc p ^ N a / v a, hpvy a, ?_⟩⟩,
      1, hone, (div_one _).symm⟩
    rw [div_mul_cancel₀ _ (hv0 a)]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
