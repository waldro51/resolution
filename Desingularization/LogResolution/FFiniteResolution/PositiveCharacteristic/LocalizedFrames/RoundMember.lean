module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChart

@[expose] public section

section EquivalenceCongr

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', v', _, _, _, _, _, _, _⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  subst h1; subst h1'
  have : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst this; rfl

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K} {w : GlobalPresentations.SeminormPoint k K}

theorem modelControlsIdealAt_congr (J : IdealSheaf k K) (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : ModelControlsIdealAt F s J w ↔ ModelControlsIdealAt F s' J w := by
  unfold ModelControlsIdealAt
  constructor
  · rintro ⟨R, hR, hc, ht⟩
    obtain ⟨hR', -⟩ := (h R).1 ⟨hR, hc⟩
    exact ⟨R, hR', hc, ht⟩
  · rintro ⟨R, hR, hc, ht⟩
    obtain ⟨hR', -⟩ := (h R).2 ⟨hR, hc⟩
    exact ⟨R, hR', hc, ht⟩

theorem isLogRegularAtCenter_congr (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : IsLogRegularAtCenter F s w ↔ IsLogRegularAtCenter F s' w := by
  unfold IsLogRegularAtCenter; simp_rw [h]

theorem maxDerivNorm_congr (J : IdealSheaf k K) (n : ℕ) (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : maxDerivNorm F s J n w = maxDerivNorm F s' J n w := by
  unfold maxDerivNorm; simp_rw [h]

theorem ballSup_congr (J : IdealSheaf k K) (r : ℝ) (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : ballSup F s J r w = ballSup F s' J r w := by
  unfold ballSup; simp_rw [h]
end

theorem gammaRadius_congr (A : LocalizedFrame k) {s s' : IdealSheaf k A.K} {w : A.Point} (I : IdealSheaf k A.K) (ν : ℕ)
    (h : ∀ R, IsCenterOnBlowup A.F s w R ↔ IsCenterOnBlowup A.F s' w R) : gammaRadius A s I ν w = gammaRadius A s' I ν w := by
  unfold gammaRadius; simp_rw [maxDerivNorm_congr I _ h, ballSup_congr I 1 h]

theorem dominates_trans {K : Type u} [Field K] [Algebra k K] {R S T : Subalgebra k K} (h1 : Dominates T S)
    (h2 : Dominates S R) : Dominates T R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_isRestriction_of_dominates {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w : GlobalPresentations.SeminormPoint k K} (hr : IsRestriction i u w) {z : Subalgebra k K'} {y : Subalgebra k K}
    (hz : u.HasCenterOn z) (hd : Dominates z (y.map i)) : w.HasCenterOn y := by
  have hy : ∀ f ∈ y, i f ∈ z := fun f hf => hd.1 ⟨f, hf, rfl⟩
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hz.1 (hy f hf)
  · rw [hr.2 f]
    refine ⟨(hz.2 _ (hy f hf)).1, ?_⟩
    rw [(hz.2 _ (hy f hf)).2]
    constructor
    · intro hn hu
      apply hn
      refine ⟨hy f hf, fun h0 => hu.2.1 ?_, ?_⟩
      · exact (map_eq_zero_iff i i.toRingHom.injective).1 h0
      · rw [← map_inv₀]; exact hy _ hu.2.2
    · intro hn
      have : i f ∈ nonUnitsIn (y.map i) := by
        refine ⟨⟨f, hf, rfl⟩, fun hu => hn ⟨hf, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩⟩
        obtain ⟨g, hg, hg'⟩ := hu.2.2
        rw [← map_inv₀] at hg'
        rw [← i.toRingHom.injective hg']; exact hg
      exact (hd.2 this).2

section
variable (Cc : OrderCalculus k) (A : LocalizedFrame k)
include Cc

theorem isLogRefinement_trans {s s₁ s₂ : IdealSheaf k A.K} (hs : A.IsStable s) (h1 : A.IsStable s₁) (h2 : A.IsStable s₂)
    (l1 : IsLogRefinement A.F s s₁) (l2 : IsLogRefinement A.F s₁ s₂) : IsLogRefinement A.F s s₂ := by
  intro w hw R S hR hS
  obtain ⟨T, hT, -⟩ := Cc.cn.ex h1.1 hw
  obtain ⟨d1, g1⟩ := l1 w hw R T hR hT
  obtain ⟨d2, g2⟩ := l2 w hw T S hT hS
  refine ⟨dominates_trans d2 d1, fun hg => ?_⟩
  have hTg := (Cc.lb.good A.pp hs.1 h1.1 hw hR hT hg (g1 hg)).1
  exact Cc.lb.trans A.pp hs.1 hR.1 hg (g1 hg) (g2 hTg)

theorem isPrincipalAtCenter_of_isLogRefinement {s₁ s₂ E : IdealSheaf k A.K} (h1 : A.IsStable s₁) (h2 : A.IsStable s₂) (l : IsLogRefinement A.F s₁ s₂) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : IsPrincipalAtCenter A.F s₁ E w) : IsPrincipalAtCenter A.F s₂ E w := by
  obtain ⟨R, hR, hP⟩ := h
  obtain ⟨S, hS, -⟩ := Cc.cn.ex h2.1 hw
  exact ⟨S, hS, Cc.cn.pr_up h1.1 h2.1 hR.1 hS.1 (l w hw R S hR hS).1 hP⟩

theorem isEquivalentAt_of_isLogRefinement {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') (l : IsLogRefinement A.F s s') {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w) : A.IsEquivalentAt s s' w ∧ IsLogRegularAtCenter A.F s' w := by
  obtain ⟨R, hR, hgR⟩ := hg
  obtain ⟨S, hS, -⟩ := Cc.cn.ex hs'.1 hw
  have := Cc.lb.good A.pp hs.1 hs'.1 hw hR hS hgR ((l w hw R S hR hS).2 hgR)
  exact ⟨this.2.1, S, hS, this.1⟩

theorem isEquivalentAt_trans {a b c : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h1 : A.IsEquivalentAt a b w) (h2 : A.IsEquivalentAt b c w) : A.IsEquivalentAt a c w :=
  ⟨Cc.see.trans A a b c ha hb hc w hw h1.1 h2.1, Cc.see.trans A c b a hc hb ha w hw h2.2 h1.2⟩

theorem isLogRegularAtCenter_of_isDominatedAt {s J : IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : A.IsDominatedAt s J w) : IsLogRegularAtCenter A.F s w :=
  ((Cc.see.ops A s J J hs.1 hJ.1 hJ.1 w hw).2.2.2.2.1 h)

theorem isDominatedAt_self {s : IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (h : IsLogRegularAtCenter A.F s w) :
    A.IsDominatedAt s s w :=
  ((Cc.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 h).1

theorem isEquivalentAt_of_isCenterOnModel_iff {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : ∀ R, IsCenterOnBlowup A.F s w R ↔ IsCenterOnBlowup A.F s' w R) (hg : IsLogRegularAtCenter A.F s w) : A.IsEquivalentAt s s' w := by
  have hg' : IsLogRegularAtCenter A.F s' w := (isLogRegularAtCenter_congr h).1 hg
  exact ⟨(modelControlsIdealAt_congr s' h).2 (isDominatedAt_self Cc A hs' hw hg'), (modelControlsIdealAt_congr s h).1 (isDominatedAt_self Cc A hs hw hg)⟩
end
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end EquivalenceCongr

section IdealNormBounds

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_span (i : K →ₐ[k] K') {R : Subalgebra k K} {R0 : Subalgebra k K'} (h : R.map i ≤ R0) (P : Set K) :
    Submodule.span R0 (i '' (Submodule.span R P : Set K)) = Submodule.span R0 (i '' P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | smul r x _ a =>
      have hr : i r ∈ R0 := h ⟨r, r.2, rfl⟩
      have := Submodule.smul_mem (Submodule.span R0 (i '' P)) (⟨i r, hr⟩ : R0) a
      simpa [Subalgebra.smul_def, map_mul] using this
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem pullbackIdeal_mulIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R0 : Subalgebra k K'}
    (hl : BirationalSubalgebras.IsLocalSubalgebra R0) (I g : IdealSheaf k K) : pullbackIdeal i X (mulIdeal I g) R0 = mulIdeal (pullbackIdeal i X I) (pullbackIdeal i X g) R0 := by
  by_cases h : ∃ R ∈ X, Dominates R0 (R.map i)
  · obtain ⟨R, hR, hd⟩ := h
    have e1 := BallFamilies.ExistsUniqueCenterOfMemMonomialCube.pullbackIdeal_eq_spanIn_image_of_dominates L.var i hX hR hl hd (mulIdeal I g)
    have e2 := BallFamilies.ExistsUniqueCenterOfMemMonomialCube.pullbackIdeal_eq_spanIn_image_of_dominates L.var i hX hR hl hd I
    have e3 := BallFamilies.ExistsUniqueCenterOfMemMonomialCube.pullbackIdeal_eq_spanIn_image_of_dominates L.var i hX hR hl hd g
    rw [e1]
    show _ = spanIn R0 {f | ∃ a ∈ pullbackIdeal i X I R0, ∃ b ∈ pullbackIdeal i X g R0, f = a * b}
    rw [e2, e3]
    show spanIn R0 (i '' spanIn R {f | ∃ a ∈ I R, ∃ b ∈ g R, f = a * b}) = _
    unfold spanIn
    rw [span_image_span i hd.1]
    have hP : i '' {f | ∃ a ∈ I R, ∃ b ∈ g R, f = a * b} = (i '' I R) * (i '' g R) := by
      ext x; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_mul]; constructor
      · rintro ⟨f, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨i a, ⟨a, ha, rfl⟩, i b, ⟨b, hb, rfl⟩, (map_mul i a b).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul i a b⟩
    have hQ : {f | ∃ a ∈ (Submodule.span R0 (i '' I R) : Set K'), ∃ b ∈ (Submodule.span R0 (i '' g R) : Set K'),
        f = a * b} = (Submodule.span R0 (i '' I R) : Set K') * (Submodule.span R0 (i '' g R) : Set K') := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_mul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [hP, hQ, ← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]
  · push_neg at h
    have e : ∀ J : IdealSheaf k K, pullbackIdeal i X J R0 = spanIn R0 ∅ := fun J => by
      unfold pullbackIdeal; congr 1; ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, hd, -⟩; exact h R hR hd
    rw [e (mulIdeal I g)]
    show _ = spanIn R0 {f | ∃ a ∈ pullbackIdeal i X I R0, ∃ b ∈ pullbackIdeal i X g R0, f = a * b}
    rw [e I, e g]
    unfold spanIn
    have : {f | ∃ a ∈ (Submodule.span R0 (∅ : Set K') : Set K'), ∃ b ∈ (Submodule.span R0 (∅ : Set K') : Set K'),
        f = a * b} = {0} := by
      ext x; simp only [Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, rfl, b, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨0, rfl, 0, rfl, by simp⟩
    rw [this]; simp
end

theorem pullback_pullbackIdeal_mulIdeal (L : CommutativeAlgebraHypotheses k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (I g : IdealSheaf k A.K) :
    pullback B.space (pullbackIdeal i A.space (mulIdeal I g)) = pullback B.space (mulIdeal (pullbackIdeal i A.space I) (pullbackIdeal i A.space g)) := by
  funext R
  unfold pullback
  have e : ∀ R0 ∈ B.space, pullbackIdeal i A.space (mulIdeal I g) R0 = mulIdeal (pullbackIdeal i A.space I) (pullbackIdeal i A.space g) R0 := fun R0 h0 => by
    obtain ⟨Ac, -, hR0, -⟩ := L.var.pt B.F.var h0
    exact pullbackIdeal_mulIdeal L i A.F.var ((L.base.spec_iff).1 hR0).1 I g
  congr 1; ext f
  constructor <;> rintro ⟨R0, h0, hd, hf⟩ <;> refine ⟨R0, h0, hd, ?_⟩
  · rwa [← e R0 h0]
  · rwa [e R0 h0]

theorem powIdeal_succ {K : Type u} [Field K] [Algebra k K] (s : IdealSheaf k K) (d : ℕ) : powIdeal s (d + 1) = mulIdeal (powIdeal s d) s := by
  funext R
  unfold powIdeal mulIdeal spanIn
  rw [pow_succ]
  conv_lhs => rw [← Submodule.span_eq ((Submodule.span R (s R)) ^ d)]
  rw [Submodule.span_mul_span]
  congr 2
  ext x; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem isPrincipalAt_pullback_powIdeal_zero {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (s s₂ : IdealSheaf k K) {y : Subalgebra k K}
    (hy : y ∈ normalizedBlowup X s₂) : IsPrincipalAt (pullback X (powIdeal s 0)) y := by
  refine ⟨1, ?_⟩
  obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := hy
  unfold pullback spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R', -, hd', hf⟩
    have hf' : f ∈ R' := by
      simp only [powIdeal, pow_zero] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hf
      exact r.2
    exact Submodule.mem_span_singleton.2 ⟨⟨f, hd'.1 hf'⟩, by simp [Subalgebra.smul_def]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨R, hR, hd, ?_⟩
    simp only [powIdeal, pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩

theorem isPrincipalAt_pullback_powIdeal (Cc : OrderCalculus k) (A : LocalizedFrame k) {s s₂ : IdealSheaf k A.K} (hs : A.IsStable s) (hs₂ : A.IsStable s₂) {y : Subalgebra k A.K}
    (hy : y ∈ normalizedBlowup A.space s₂) (h : IsPrincipalAt (pullback A.space s) y) : ∀ d, IsPrincipalAt (pullback A.space (powIdeal s d)) y
  | 0 => isPrincipalAt_pullback_powIdeal_zero s s₂ hy
  | d + 1 => by
    rw [powIdeal_succ]
    exact (Cc.cn.pr_mul hs₂.1 (((Cc.see.st A).2.2 s s hs hs).2.2 d).1 hs.1 hy).2 ⟨isPrincipalAt_pullback_powIdeal Cc A hs hs₂ hy h d, h⟩

theorem exists_finite_span_eq (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hJ : IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T := by
  obtain ⟨Ac, hA, hRA, hsub⟩ := L.var.pt hW hR
  obtain ⟨S, hS, hSA, ⟨f, hf, -⟩, hJS⟩ := hJ Ac hA hsub
  have hAR : Ac ≤ R := ((L.base.spec_iff).1 hRA).2.1
  exact ⟨S, hS, ⟨f, hf⟩, fun x hx => hAR (hSA hx), hJS R hRA⟩

theorem idealNorm_mono (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hJ' : IsCoherentIdeal W J') (hsub : ∀ R ∈ W, J R ⊆ J' R) {w : GlobalPresentations.SeminormPoint k K}
    {R : Subalgebra k K} (hR : R ∈ W) (hc : w.HasCenterOn R) : idealNorm W J w ≤ idealNorm W J' w := by
  obtain ⟨T, hT, hTn, hTR, hJT⟩ := exists_finite_span_eq L hW hJ hR
  obtain ⟨T', hT', hTn', hTR', hJT'⟩ := exists_finite_span_eq L hW hJ' hR
  obtain ⟨⟨g, hg, he⟩, -⟩ := L.valuation_point.norm hW hR hc hT hTn hTR hJT
  have := (L.valuation_point.norm hW hR hc hT' hTn' hTR' hJT').2 g (hsub R hR (by rw [hJT]; exact Submodule.subset_span hg))
  rw [he]; exact this

theorem exists_exp_neg_one_pow_le_idealNorm (L : CommutativeAlgebraHypotheses k) (Cc : OrderCalculus k) (A : LocalizedFrame k) {a : IdealSheaf k A.K} (ha : A.IsStable a) :
    ∃ M₀ : ℕ, ∀ w ∈ A.F.normalizedTube, Real.exp (-1) ^ M₀ ≤ A.idealNorm a w := by
  have hπ : A.IsStable A.F.π := (Cc.see.st A).2.1
  obtain ⟨M₀, hM₀⟩ := L.model.piPow A.K A.j A.F a ha.1
  refine ⟨M₀, fun w hw => ?_⟩
  obtain ⟨R, hR, hc⟩ := hw.1.2.2
  have hpow : A.IsStable (powIdeal A.F.π M₀) := ((Cc.see.st A).2.2 _ _ hπ hπ).2.2 M₀
  have e : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
  calc Real.exp (-1) ^ M₀ = A.idealNorm A.F.π w ^ M₀ := by rw [e]
    _ = A.idealNorm (powIdeal A.F.π M₀) w := ((L.valuation_point.norm_ops A.F.var hπ.1.1 hπ.1.1 ⟨R, hR, hc⟩).2.2.1 M₀).symm
    _ ≤ A.idealNorm a w := idealNorm_mono L A.F.var hpow.1.1 ha.1.1 (fun R' hR' => hM₀ M₀ le_rfl R' hR') hR hc

theorem idealNorm_le_one (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {a : IdealSheaf k A.K} (ha : A.IsStable a) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    A.idealNorm a w ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hw.2.2
  exact (L.valuation_point.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R, hR, hc⟩).2.2.2.2.2.1

theorem idealNorm_nonneg (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {a : IdealSheaf k A.K} (ha : A.IsStable a) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    0 ≤ A.idealNorm a w := by
  obtain ⟨R, hR, hc⟩ := hw.2.2
  exact (L.valuation_point.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R, hR, hc⟩).2.2.2.2.1

theorem le_of_pow_mul_eq_of_le {g nb na e : ℝ} {M : ℕ} (hM : 0 < M) (g0 : 0 ≤ g) (g1 : g ≤ 1) (nb0 : 0 ≤ nb) (nb1 : nb ≤ 1)
    (he : g ^ M * nb = na) (hna : e ≤ na) : e ≤ g := by
  have h1 : g ^ M ≤ g := pow_le_of_le_one g0 g1 hM.ne'
  have h2 : g ^ M * nb ≤ g ^ M := mul_le_of_le_one_right (pow_nonneg g0 _) nb1
  linarith

theorem isStableIdeal_of_appendsBallFamily {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {V : BirationalSpace k A.K} {C : TorusVarietyWithBoundary k B.K B.j}
    {c c' : PresentationChain C C.X} (h : AppendsBallFamily (A := A) i T V c c') {J : IdealSheaf k B.K} (hJ : c'.IsStableIdeal C.X J) :
    c.IsStableIdeal C.X J := by
  obtain ⟨m', e, -⟩ := h
  exact ⟨hJ.1, fun m hm => hJ.2 m (by rw [e]; exact List.mem_append_left _ hm)⟩
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end IdealNormBounds

section RoundMember

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def IsExtension (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (s a b H c : IdealSheaf k A.K) (e : ℕ) (C : TorusVarietyWithBoundary k B.K B.j)
    (c₀ : PresentationChain C C.X) (σ σ' : IdealSheaf k B.K) : Prop :=
  B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, (∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) ∧
    (IsLogRegularAtCenter C σ u ↔ IsLogRegularAtCenter B.F σ' u) ∧ (∀ σ₂, c₀.IsStableIdeal C.X σ₂ → SeeEachOther C σ σ₂ u → ∀ σ₂', B.IsStable σ₂' →
      (∀ R, IsCenterOnBlowup C σ₂ u R ↔ IsCenterOnBlowup B.F σ₂' u R) → B.IsEquivalentAt σ' σ₂' u) ∧
    (IsLogRegularAtCenter C σ u → B.IsDominatedAt σ' (pullbackIdeal i A.space s) u ∧ B.IsDominatedAt σ' (pullbackIdeal i A.space a) u ∧ B.IsDominatedAt σ' (pullbackIdeal i A.space b) u ∧
      (u.v T = 1 → B.IsDominatedAt (pullbackIdeal i A.space s) σ' u) ∧
      ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
        maxDerivNorm B.F σ' (pullbackIdeal i A.space H) (e - 1) u = ballSup B.F σ' (pullbackIdeal i A.space H) 1 u)

structure RoundMember (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (N ν : ℕ) (I a b : IdealSheaf k A.K) where
  s : IdealSheaf k A.K
  s₂ : IdealSheaf k A.K
  aG : IdealSheaf k A.K
  bG : IdealSheaf k A.K
  cG : IdealSheaf k A.K
  d : ℕ
  V : BirationalSpace k A.K
  C : TorusVarietyWithBoundary k B.K B.j
  c₀ : PresentationChain C C.X
  c₁ : PresentationChain C C.X
  σ : IdealSheaf k B.K
  σ' : IdealSheaf k B.K
  hs : A.IsStable s
  hs₂ : A.IsStable s₂
  lref : IsLogRefinement A.F s s₂
  rad : IsRadiusFunction A s₂ V (mulIdeal I (powIdeal s d)) aG bG cG (ν + 1).factorial (ν + 1)
  prV : ∀ y ∈ V, IsPrincipalAt (pullback A.space (mulIdeal a b)) y ∧ IsPrincipalAt (pullback A.space bG) y ∧ IsPrincipalAt (pullback A.space cG) y ∧
    IsPrincipalAt (pullback A.space s) y
  tubeV : ∀ w ∈ A.F.tube A.space, A.IsDominatedAt s (mulIdeal a b) w → maxDerivNorm A.F s I (ν + 1) w = ballSup A.F s I 1 w → w ∈ A.F.tube V
  gam : ∀ w ∈ A.F.tube V, 0 < gammaRadius A s₂ I (ν + 1) w ∧
    gammaRadius A s₂ I (ν + 1) w ^ (ν + 1).factorial * A.idealNorm bG w = A.idealNorm aG w ∧
    (A.IsDominatedAt s₂ I w → gammaRadius A s₂ I (ν + 1) w = 1) ∧
    ∃ n < ν + 1, maxDerivNorm A.F s₂ (mulIdeal I (powIdeal s d)) n w * gammaRadius A s₂ I (ν + 1) w ^ n =
      A.idealNorm cG w * gammaRadius A s₂ I (ν + 1) w ^ (ν + 1)
  hN : ∀ w ∈ A.F.normalizedTube, w ∈ A.F.tube V → Real.exp (-1) ^ N ≤ gammaRadius A s₂ I (ν + 1) w
  round : IsBallRound A B i T N s₂ V (mulIdeal I (powIdeal s d)) aG bG cG (ν + 1).factorial (ν + 1) C c₀ c₁
  hσ : c₁.IsStableIdeal C.X σ
  ext : IsExtension A B i T s₂ aG bG (mulIdeal I (powIdeal s d)) cG (ν + 1) C c₀ σ σ'

section
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf k A.K}
include L Fm Cc h4

theorem roundMember_isEquivalentAt_refinedIdeal (M : RoundMember A B i T N ν I a b) (hI : A.IsStable I) (ha : A.IsStable a) (hb : A.IsStable b) {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hO : A.IsDominatedAt M.s a w ∧ A.IsDominatedAt M.s b w ∧ maxDerivNorm A.F M.s I (ν + 1) w = ballSup A.F M.s I 1 w) :
    w ∈ A.F.tube M.V ∧ IsLogRegularAtCenter A.F M.s w ∧ IsLogRegularAtCenter A.F M.s₂ w ∧ A.IsEquivalentAt M.s M.s₂ w ∧ A.IsDominatedAt M.s₂ a w ∧ A.IsDominatedAt M.s₂ b w ∧
      (A.IsDominatedAt M.s I w → A.IsDominatedAt M.s₂ I w) := by
  have hwt := hw.1
  have hab : A.IsDominatedAt M.s (mulIdeal a b) w := ((Cc.see.ops A M.s a b M.hs.1 ha.1 hb.1 w hwt).1).2 ⟨hO.1, hO.2.1⟩
  have hV := M.tubeV w hwt hab hO.2.2
  have hg : IsLogRegularAtCenter A.F M.s w := isLogRegularAtCenter_of_isDominatedAt Cc A M.hs ha hwt hO.1
  obtain ⟨he, hg2⟩ := isEquivalentAt_of_isLogRefinement Cc A M.hs M.hs₂ M.lref hwt hg
  exact ⟨hV, hg, hg2, he, Cc.see.trans A _ _ _ M.hs₂ M.hs ha w hwt he.2 hO.1,
    Cc.see.trans A _ _ _ M.hs₂ M.hs hb w hwt he.2 hO.2.1,
    fun h => Cc.see.trans A _ _ _ M.hs₂ M.hs hI w hwt he.2 h⟩

theorem roundMember_exists_isRestriction (M : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hV : w ∈ A.F.tube M.V) :
    ∃ u ∈ B.F.tube B.space, IsRestriction i u w ∧ u.v T = gammaRadius A M.s₂ I (ν + 1) w := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨g0, geq, -, -⟩ := M.gam w hV
  have g1 := (M.rad.num w hV _ g0.le geq).1
  have e : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
  obtain ⟨u, hu, hr, hv⟩ := CF.2.2.2.2.2.2.2.1 w hw.1 (fun _ => gammaRadius A M.s₂ I (ν + 1) w)
    (fun _ => ⟨by rw [e]; exact M.hN w hw hV, g1⟩)
  exact ⟨u, hu, hr, hv ()⟩

theorem roundMember_isPrincipalAtCenter_extendedIdeal (M : RoundMember A B i T N ν I a b) {u : B.Point} (hu : u ∈ M.C.tube M.C.X) (hub : u ∈ B.F.tube B.space)
    {J' : IdealSheaf k B.K} (hJ : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.space J') z) : IsPrincipalAtCenter B.F M.σ' J' u := by
  obtain ⟨R, hR, -⟩ := Cc.cn.ex M.ext.1.1 hub
  have hRC := ((M.ext.2 u hu).1 R).2 hR
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hRC.1
  have hloc := M.round.set.loc
  exact ⟨R, hR, Cc.cn.pr_up hloc.st.1 M.ext.1.1 (hloc.op.1 hz) hR.1 hd (hJ z hz)⟩

theorem roundMember_mem_normalizedTube_of_isRestriction (M : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) (hI : A.IsStable I) (ha : A.IsStable a) (hb : A.IsStable b)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hO : A.IsDominatedAt M.s a w ∧ A.IsDominatedAt M.s b w ∧ maxDerivNorm A.F M.s I (ν + 1) w = ballSup A.F M.s I 1 w)
    {u : B.Point} (hub : u ∈ B.F.tube B.space) (hr : IsRestriction i u w) (hv : u.v T = gammaRadius A M.s₂ I (ν + 1) w) :
    u ∈ B.F.normalizedTube ∧ u ∈ M.C.tube M.C.X ∧ u ∈ M.C.normalizedTube ∧
    IsOverWall A B i T (ν + 1).factorial M.aG M.bG u w ∧
    (IsLogRegularAtCenter M.C M.σ u → IsLogRegularAtCenter B.F M.σ' u ∧ B.IsDominatedAt M.σ' (pullbackIdeal i A.space a) u ∧ B.IsDominatedAt M.σ' (pullbackIdeal i A.space b) u ∧
      maxDerivNorm B.F M.σ' (pullbackIdeal i A.space I) ν u = ballSup B.F M.σ' (pullbackIdeal i A.space I) 1 u ∧
      B.IsDominatedAt M.σ' (pullbackIdeal i A.space M.aG) u ∧ B.IsDominatedAt M.σ' (pullbackIdeal i A.space M.bG) u ∧ B.IsDominatedAt M.σ' (pullbackIdeal i A.space M.s₂) u ∧
      (A.IsDominatedAt M.s I w → u.v T = 1 ∧ B.IsDominatedAt (pullbackIdeal i A.space M.s₂) M.σ' u ∧ B.IsDominatedAt M.σ' (pullbackIdeal i A.space I) u)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨hV, hg, hg2, he, hs2a, hs2b, hs2I⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm Cc h4 M hI ha hb hw hO
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  obtain ⟨g0, geq, g1, ⟨n0, hn0, hn0e⟩⟩ := M.gam w hV
  obtain ⟨w', -, hr', hπ, -, -⟩ := CF.2.2.2.2.2.2.1 u hub
  obtain rfl := isRestriction_unique hr' hr
  have hBL : u ∈ B.F.normalizedTube := ⟨hub, hπ.trans hw.2⟩
  have hwall : IsOverWall A B i T (ν + 1).factorial M.aG M.bG u w' := ⟨hub, hw.1, hr, by rw [hv]; exact geq⟩
  have hCt : u ∈ M.C.tube M.C.X := (RT.2.2.1 u).2 ⟨w', hV, hwall⟩
  have hCL : u ∈ M.C.normalizedTube := by rw [RT.2.1]; exact ⟨hBL, hCt⟩
  refine ⟨hBL, hCt, hCL, hwall, fun hgd => ?_⟩
  have E := M.ext.2 u hCt
  have hgd' : IsLogRegularAtCenter B.F M.σ' u := E.2.1.1 hgd
  obtain ⟨e1, e2, e3, e4, e5⟩ := E.2.2.2 hgd
  have hσ' := M.ext.1
  have stP : ∀ J, A.IsStable J → B.IsStable (pullbackIdeal i A.space J) := CF.2.2.2.1
  have up : ∀ s J, A.IsStable s → A.IsStable J → IsLogRegularAtCenter A.F s w' → (B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u ↔ A.IsDominatedAt s J w') :=
    fun s J hs hJ hgs => Cc.see.up A B i Unit (fun _ => T) (fun _ => N) hcube s J hs.1 hJ.1 u hub w' hr hgs
  have tr : ∀ J, A.IsStable J → A.IsDominatedAt M.s₂ J w' → B.IsDominatedAt M.σ' (pullbackIdeal i A.space J) u := fun J hJ h =>
    Cc.see.trans B _ _ _ hσ' (stP _ M.hs₂) (stP _ hJ) u hub e1 ((up _ _ M.hs₂ hJ hg2).2 h)
  have hord := e5 w' hr n0 hn0 (by rw [hv]; exact hn0e)
  simp only [Nat.add_sub_cancel] at hord
  set G := powIdeal M.s M.d with hG
  have hGst : A.IsStable G := ((Cc.see.st A).2.2 _ _ M.hs M.hs).2.2 M.d
  have hpull := pullback_pullbackIdeal_mulIdeal L A B i I G
  have dn_eq : ∀ n, maxDerivNorm B.F M.σ' (pullbackIdeal i A.space (mulIdeal I G)) n u = maxDerivNorm B.F M.σ' (mulIdeal (pullbackIdeal i A.space I) (pullbackIdeal i A.space G)) n u :=
    fun n => by unfold maxDerivNorm; rw [hpull]
  have bs_eq : ∀ r, ballSup B.F M.σ' (pullbackIdeal i A.space (mulIdeal I G)) r u = ballSup B.F M.σ' (mulIdeal (pullbackIdeal i A.space I) (pullbackIdeal i A.space G)) r u :=
    fun r => by unfold ballSup; rw [hpull]
  rw [dn_eq, bs_eq] at hord
  have hprG : IsPrincipalAtCenter B.F M.σ' (pullbackIdeal i A.space G) u := by
    refine roundMember_isPrincipalAtCenter_extendedIdeal L Fm Cc h4 M hCt hub (RT.2.2.2.2.2.1 G hGst.1 fun y hy => ?_)
    exact isPrincipalAt_pullback_powIdeal Cc A M.hs M.hs₂ (M.rad.op.1 hy) (M.prV y hy).2.2.2 M.d
  have DN := Cc.num B.K B.j B.F M.σ' (pullbackIdeal i A.space I) hσ'.1 (stP _ hI).1 u hub
  have DG := Cc.num B.K B.j B.F M.σ' (pullbackIdeal i A.space G) hσ'.1 (stP _ hGst).1 u hub
  have gpos : 0 < idealNorm B.F.X (pullbackIdeal i A.space G) u := (DG.2 hgd').2.1
  have hmul := (DN.2 hgd').2.2.2.2.2.2.2.2.2 (pullbackIdeal i A.space G) B.pp (stP _ hGst).1 hprG
  rw [hmul.1, hmul.2 1 zero_le_one le_rfl] at hord
  have hordI := mul_right_cancel₀ gpos.ne' hord
  refine ⟨hgd', tr a ha hs2a, tr b hb hs2b, hordI, e2, e3, e1, fun hsI => ?_⟩
  have hI2 := hs2I hsI
  have hT1 : u.v T = 1 := by rw [hv]; exact g1 hI2
  exact ⟨hT1, e4 hT1, tr I hI hI2⟩

theorem roundMember_isWallSeen_of_isSlice (M : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) (hI : A.IsStable I) (ha : A.IsStable a) (hb : A.IsStable b)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hO : A.IsDominatedAt M.s a w ∧ A.IsDominatedAt M.s b w ∧ maxDerivNorm A.F M.s I (ν + 1) w = ballSup A.F M.s I 1 w)
    {u : B.Point} (hub : u ∈ B.F.tube B.space) (hr : IsRestriction i u w) (hv : u.v T = gammaRadius A M.s₂ I (ν + 1) w)
    (hgd : IsLogRegularAtCenter M.C M.σ u) {tp : IdealSheaf k B.K} (htp : B.IsStable tp)
    (hOut : B.IsDominatedAt tp (pullbackIdeal i A.space I) u ∧ B.IsDominatedAt tp M.σ' u ∧ (B.IsDominatedAt M.σ' (pullbackIdeal i A.space I) u → B.IsDominatedAt M.σ' tp u))
    {r : IdealSheaf k A.K} (hsl : IsSlice A B i T (ν + 1).factorial M.aG M.bG tp r) :
    IsWallSeen A B i T (ν + 1).factorial M.aG M.bG tp u w ∧
    (A.IsDominatedAt r I w ∧ A.IsDominatedAt r M.s w ∧ (A.IsDominatedAt M.s I w → A.IsDominatedAt M.s r w)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨hV, hg, hg2, he, hs2a, hs2b, hs2I⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm Cc h4 M hI ha hb hw hO
  obtain ⟨-, -, -, hwall, H⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm Cc h4 M hcube hI ha hb hw hO hub hr hv
  obtain ⟨hgd', -, -, -, e2, e3, e1, e4⟩ := H hgd
  have hσ' := M.ext.1
  have stP : ∀ J, A.IsStable J → B.IsStable (pullbackIdeal i A.space J) := CF.2.2.2.1
  have up : ∀ s J, A.IsStable s → A.IsStable J → IsLogRegularAtCenter A.F s w → (B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u ↔ A.IsDominatedAt s J w) :=
    fun s J hs hJ hgs => Cc.see.up A B i Unit (fun _ => T) (fun _ => N) hcube s J hs.1 hJ.1 u hub w hr hgs
  have trB := fun {x y z : IdealSheaf k B.K} (hx : B.IsStable x) (hy : B.IsStable y) (hz : B.IsStable z) (h1 : B.IsDominatedAt x y u)
    (h2 : B.IsDominatedAt y z u) => Cc.see.trans B x y z hx hy hz u hub h1 h2
  have hrad := M.rad.st
  have haG : A.IsStable M.aG := hrad.2.2.1
  have hbG : A.IsStable M.bG := hrad.2.2.2.1
  have WS : IsWallSeen A B i T (ν + 1).factorial M.aG M.bG tp u w :=
    ⟨hwall, trB htp hσ' (stP _ haG) hOut.2.1 e2, trB htp hσ' (stP _ hbG) hOut.2.1 e3⟩
  obtain ⟨hra, -, hrt, hrt'⟩ := hsl.2 u w WS
  have hr_st := hsl.1
  have hgr : IsLogRegularAtCenter A.F r w := isLogRegularAtCenter_of_isDominatedAt Cc A hr_st haG hw.1 hra
  refine ⟨WS, ?_, ?_, fun hsI => ?_⟩
  · exact (up r I hr_st hI hgr).1 (trB (stP _ hr_st) htp (stP _ hI) hrt hOut.1)
  · have h1 : A.IsDominatedAt r M.s₂ w :=
      (up r M.s₂ hr_st M.hs₂ hgr).1 (trB (stP _ hr_st) htp (stP _ M.hs₂) hrt (trB htp hσ' (stP _ M.hs₂) hOut.2.1 e1))
    exact Cc.see.trans A _ _ _ hr_st M.hs₂ M.hs w hw.1 h1 he.2
  · obtain ⟨hT1, hs2σ, hσI⟩ := e4 hsI
    have h1 : B.IsDominatedAt M.σ' tp u := hOut.2.2 hσI
    have h2 : B.IsDominatedAt tp (pullbackIdeal i A.space r) u := hrt' (Or.inl hT1)
    have h3 : B.IsDominatedAt (pullbackIdeal i A.space M.s₂) (pullbackIdeal i A.space r) u :=
      trB (stP _ M.hs₂) hσ' (stP _ hr_st) hs2σ (trB hσ' htp (stP _ hr_st) h1 h2)
    exact Cc.see.trans A _ _ _ M.hs M.hs₂ hr_st w hw.1 he.1 ((up _ _ M.hs₂ hr_st hg2).1 h3)
end
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundMember
