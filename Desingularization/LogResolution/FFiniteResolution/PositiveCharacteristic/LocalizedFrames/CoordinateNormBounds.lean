module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularCenterRoundedIdeal

@[expose] public section

section CoordinateIdealOnRounding

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

abbrev frameWithBallChain : LocalizedFrame k := ⟨D.B'.K, D.B'.j, D.Cf, D.c₁, D.round.pp⟩

abbrev frameWithInitialChain : LocalizedFrame k := ⟨D.B'.K, D.B'.j, D.Cf, D.c₀, D.round.pp⟩

abbrev coordinateIdealOnRounding : IdealSheaf k D.B'.K := pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam))

theorem isPrincipalAt_coordinate_of_mem_dominatingSpace (L : CommutativeAlgebraHypotheses k) : ∀ y ∈ D.dominatingSpace, IsPrincipalAt (pullback D.B.space (principalIdeal D.lam)) y := by
  intro y hy
  obtain ⟨R₀, hR₀, hyR₀⟩ := exists_dominates_of_mem_normalizedBlowup hy.1
  have hv := (L.localResolutionHypotheses.nv _ _ D.B.F D.B.space D.s' D.B.F.var D.B.F.inv D.st_s'.1.1 D.st_s'.1.2.1).1
  exact ⟨D.lam, (principalIdeal_isGeneratedByMonomials L D.B hR₀ (isLocalSubalgebra_of_mem L hv hy.1) hyR₀ (D.lam_mono R₀ hR₀)).2⟩

theorem isPrincipalAt_pullbackIdeal_coordinate (L : CommutativeAlgebraHypotheses k) (h4 : RoundTubeProperties k) : ∀ z ∈ D.Cf.X, IsPrincipalAt (pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam))) z :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.2.2.1 (principalIdeal D.lam)
    D.lam_st.1 (D.isPrincipalAt_coordinate_of_mem_dominatingSpace L)

theorem isStable_coordinateIdealOnRounding (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (h4 : RoundTubeProperties k) : D.frameWithBallChain.IsStable D.coordinateIdealOnRounding :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.1 _
    (D.isStable_pullbackIdeal Fm D.lam_st) (D.isPrincipalAt_pullbackIdeal_coordinate L h4)

theorem exists_dominates_of_mem_roundingTorusVariety : ∀ R' ∈ D.Cf.X, ∃ R ∈ D.B'.space, Dominates R' R := by
  intro R' hR'
  have h := hR'
  rw [D.round.X_eq] at h
  exact exists_dominates_of_mem_normalizedBlowup h.1

theorem isDominatedAt_oneIdeal_and_coordinateIdealOnRounding (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) {u' : D.B'.Point}
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) {zc : Subalgebra k D.B'.K} (hzRI : IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc) (gz : IsLogRegular D.B'.boundaryIdeal zc) :
    D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal u' ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hz : zc ∈ D.Cf.X ∧ u'.HasCenterOn zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).2 hzRI
  have hCone : IsCenterOnBlowup D.Cf D.frameWithBallChain.oneIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).2).1 hz
  have lf := Fm.localizationProperties D.B' D.roundedIdeal D.Cf D.c₀ D.round.set.loc
  have locz := L.valuation_point.cen_loc hz.2
  have e : pullback D.Cf.X D.Cf.π zc = D.B'.boundaryIdeal zc := (lf.2.2.2.1 zc locz ⟨zc, hz.1, dominates_refl _⟩).1
  have gd : IsLogRegularAtCenter D.Cf D.frameWithBallChain.oneIdeal u' := ⟨zc, hCone, by unfold IsLogRegular; rw [e]; exact gz⟩
  have q1 := (isStable_oneIdeal C D.frameWithBallChain).1
  have ops := C.see.ops D.frameWithBallChain D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal q1 q1 q1 u' hu'C
  refine ⟨ops.2.2.2.1.2 gd, ?_⟩
  have epp : pullback D.Cf.X D.coordinateIdealOnRounding zc = pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam)) zc :=
    L.idls.pull_pull D.B'.F.var D.Cf.var D.exists_dominates_of_mem_roundingTorusVariety locz ⟨zc, hz.1, dominates_refl _⟩
  have pr : IsPrincipalAtCenter D.Cf D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding u' := ⟨zc, hCone, by unfold IsPrincipalAt; rw [epp]; exact D.isPrincipalAt_pullbackIdeal_coordinate L h4 zc hz.1⟩
  exact C.cn.pr_see D.round.pp q1 (D.isStable_coordinateIdealOnRounding L Fm h4).1 hu'C gd pr
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CoordinateIdealOnRounding

section RoundingFrameRestriction

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem exists_point_roundingFrame_isRestriction (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube)
    (hgs : IsLogRegularAtCenter D.B.F D.s u) {ys y' : Subalgebra k D.B.K} (hys : IsCenterOnBlowup D.B.F D.s u ys) (gys : IsLogRegular D.B.boundaryIdeal ys)
    (hy' : IsCenterOnBlowup D.B.F D.s' u y') (dy'ys : Dominates y' ys) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.space ∧ u' ∈ D.Cf.tube D.Cf.X ∧ u' ∈ D.frameWithBallChain.F.normalizedTube ∧
      0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧ u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧
      D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding u' - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal u' = Real.log (u.v D.lam) := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hu1 := hu.1
  have hwV : u ∈ D.B.F.tube D.dominatingSpace := ⟨hu1.1, hu1.2.1, y', ⟨hy'.1, ys, hys.1, gys, dy'ys⟩, hy'.2⟩
  have hnb := idealNorm_pos_of_isLogRegularAtCenter C D.B hu1 D.st_s D.st_b hgs
  have hnb1 := idealNorm_le_one L D.B hu1 D.st_b
  have hna0 := idealNorm_nonneg L D.B hu1 D.st_a
  set Λ := (D.B.idealNorm D.a u / D.B.idealNorm D.b u) ^ ((D.M : ℝ)⁻¹) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
  have hΛM : Λ ^ D.M = D.B.idealNorm D.a u / D.B.idealNorm D.b u :=
    Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne'
  have hΛeq : Λ ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u := by rw [hΛM, div_mul_cancel₀ _ hnb.ne']
  have hΛ1 : Λ ≤ 1 := (D.rad.num u hwV Λ hΛ0 hΛeq).1
  have hπN : D.B.idealNorm D.B.F.π u ^ D.N' ≤ Λ :=
    calc D.B.idealNorm D.B.F.π u ^ D.N' ≤ D.B.idealNorm D.a u := D.hN' u hu1
      _ ≤ D.B.idealNorm D.a u / D.B.idealNorm D.b u := le_div_self hna0 hnb hnb1
      _ = Λ ^ D.M := hΛM.symm
      _ ≤ Λ := pow_le_of_le_one hΛ0 hΛ1 D.M_pos.ne'
  have cf' := Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  obtain ⟨u', hu'B, hr', hT⟩ := cf'.2.2.2.2.2.2.2.1 u hu1 (fun _ => Λ) (fun _ => ⟨hπN, hΛ1⟩)
  have hT' : u'.v D.T = Λ := hT ()
  have hu'C : u' ∈ D.Cf.tube D.Cf.X :=
    (rt.2.2.1 u').2 ⟨u, hwV, hu'B, hu1, hr', by rw [hT']; exact hΛeq⟩
  have hu'L : u' ∈ D.frameWithBallChain.F.normalizedTube := by
    show u' ∈ D.Cf.normalizedTube
    rw [rt.2.1]
    refine ⟨⟨hu'B, ?_⟩, hu'C⟩
    have := (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').1
    exact this.trans hu.2
  refine ⟨u', hr', hu'B, hu'C, hu'L, hT' ▸ hΛ0, hT' ▸ hΛ1, by rw [hT']; exact hΛeq, ?_⟩
  obtain ⟨zc, hzc, hczc⟩ := hu'C.2.2
  have q1 := (isStable_oneIdeal C D.frameWithBallChain).1
  have hone : D.frameWithBallChain.idealNorm D.frameWithBallChain.oneIdeal u' = 1 :=
    ((L.valuation_point.norm_ops D.Cf.var q1.1 q1.1 ⟨zc, hzc, hczc⟩).2.2.2.2.2.2 zc hzc hczc).2 (one_mem zc)
  have hψ : D.frameWithBallChain.idealNorm D.coordinateIdealOnRounding u' = u.v D.lam := by
    show idealNorm D.Cf.X (pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam))) u' = _
    rw [rt.2.2.2.2.1 _ (D.isStable_pullbackIdeal Fm D.lam_st).1 u' hu'C,
      (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2 _ D.lam_st.1.1]
    obtain ⟨R₀, hR₀, hcR₀⟩ := hu1.2.2
    exact idealNorm_principalIdeal L D.B.F.var hR₀ hcR₀ (D.lam_mono R₀ hR₀).1
  show Real.log (D.frameWithBallChain.idealNorm D.coordinateIdealOnRounding u') - Real.log (D.frameWithBallChain.idealNorm D.frameWithBallChain.oneIdeal u') = _
  rw [hone, hψ, Real.log_one, sub_zero]
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundingFrameRestriction

section CoordinateNormBounds

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem coordinate_pos (L : CommutativeAlgebraHypotheses k) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.space) : 0 < u.v D.lam := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.2.2
  exact toFun_pos_of_mem_monomials L D.B.pp hR₀ (dominates_refl _) (mem_monomials_pullback_of_mem_monomials L D.B hR₀ (D.lam_mono R₀ hR₀)) (mem_tube_singleton_of_hasCenter hu hc)

theorem idealNorm_coordinate_le_of_log_le (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube)
    (hle : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1)) :
    D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1) := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.1.2.2
  rw [show D.B.idealNorm (principalIdeal D.lam) u = u.v D.lam from idealNorm_principalIdeal L D.B.F.var hR₀ hc (D.lam_mono R₀ hR₀).1]
  have h1 : D.B.idealNorm D.B.F.π u = Real.exp (-1) := hu.2
  rw [h1, ← Real.exp_nat_mul]
  have h2 := (Real.log_le_iff_le_exp (D.coordinate_pos L hu.1)).1 hle
  refine h2.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

theorem exists_lift_of_isDominatedAt_restriction (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) (ht : A.IsStable t) (hW : A.IsStable W)
    {σ : IdealSheaf k D.frameWithBallChain.K}
    (hσspec : ∀ w ∈ D.frameWithBallChain.F.normalizedTube, (D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding w - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal w ≤ -((D.M₀ : ℝ) + 1) →
      D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal w ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding w ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal w) →
      D.frameWithBallChain.IsDominatedAt σ D.frameWithBallChain.oneIdeal w ∧ (D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding w - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal w ≤ -((D.M₀ : ℝ) + 2) → D.frameWithBallChain.IsEquivalentAt σ D.frameWithBallChain.oneIdeal w))
    {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube) {z : A.Point} (hz : IsRestriction D.i u z) (hsee : A.IsDominatedAt t A.oneIdeal z)
    (hkey : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) → A.HasBallRadius t W z) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.space ∧ u' ∈ D.Cf.tube D.Cf.X ∧ 0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧
      u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧ IsLogRegularAtCenter D.B.F D.pullbackTargetIdeal u ∧ IsLogRegularAtCenter D.B.F D.s u ∧ IsLogRegularAtCenter D.B.F D.s' u ∧
      D.B.IsEquivalentAt D.pullbackTargetIdeal D.s u ∧ D.B.IsEquivalentAt D.s D.s' u ∧ D.frameWithBallChain.IsDominatedAt σ D.frameWithBallChain.oneIdeal u' ∧
      (Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 2) → D.frameWithBallChain.IsEquivalentAt σ D.frameWithBallChain.oneIdeal u' ∧ D.B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u') := by
  have hu1 := hu.1
  have hzt : z ∈ A.F.tube A.space := mem_tube_of_isRestriction Fm D.cube hu1 hz
  have hgt := isLogRegularAtCenter_of_isDominatedAt_oneIdeal C ht hzt hsee
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu1 z hz hgt
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  obtain ⟨y, hy⟩ := exists_isCenterOnModel C qsB hu1
  have goody := isLogRegular_of_isCenterOnModel C qsB hu1 cg.1 hy
  obtain ⟨ys, hys⟩ := exists_isCenterOnModel C qs hu1
  obtain ⟨y', hy'⟩ := exists_isCenterOnModel C qs' hu1
  have r1 := D.lref₁ u hu1 y ys hy hys
  have g1 := C.lb.good D.B.pp qsB qs hu1 hy hys goody (r1.2 goody)
  have r2 := D.lref₂ u hu1 ys y' hys hy'
  have g2 := C.lb.good D.B.pp qs qs' hu1 hys hy' g1.1 (r2.2 g1.1)
  have hgs : IsLogRegularAtCenter D.B.F D.s u := ⟨ys, hys, g1.1⟩
  obtain ⟨u', hr', hu'B, hu'C, hu'L, hT0, hT1, hTeq, hlg⟩ := D.exists_point_roundingFrame_isRestriction L Fm C h4 hu hgs hys g1.1 hy' r2.1
  have keyz : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) →
      ∃ zc, IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc ∧ IsLogRegular D.B'.boundaryIdeal zc ∧ D.B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u' := by
    intro hle
    have hrho := hkey hle
    obtain ⟨ys₂, y'₂, x3, hys₂, gys₂, hy'₂, -, dy₂, hx3, gx3, d3, hEqW, -, -, hx3x⟩ :=
      D.exists_isLogRegular_center_chain L Fm C ht hW hu1 hz hrho hsee
    have hlu := D.idealNorm_coordinate_le_of_log_le L C hu hle
    obtain ⟨ga, gc, gs', hga, hgc, hgs', -, htb⟩ := D.exists_isGeneratedByMonomials_numeratorIdeal_scaledIdeal L Fm C hW hu1 hlu hys₂ gys₂ hy'₂ dy₂ hx3 d3
    obtain ⟨gb, hgb⟩ := D.exists_isGeneratedByMonomials_denominatorIdeal L Fm C ht hW hu1 hz hrho hsee hys₂ gys₂ hy'₂ dy₂ hx3 hx3x hga htb
    exact D.exists_isLogRegular_center_roundedIdeal L Fm C h4 ht hW hu1 hlu cg.1 hys₂ gys₂ hy'₂ dy₂ hx3 gx3 hEqW hga hgb hgc hgs' hu'B hu'C hr'
  have hyp : D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding u' - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal u' ≤ -((D.M₀ : ℝ) + 1) →
      D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal u' ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding u' ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal u' := by
    intro hle
    rw [hlg] at hle
    obtain ⟨zc, hzRI, gz, -⟩ := keyz hle
    have so := D.isDominatedAt_oneIdeal_and_coordinateIdealOnRounding L Fm C h4 hu'C hzRI gz
    exact ⟨so.1, so.2, so.1⟩
  have hE := hσspec u' hu'L hyp
  refine ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, cg.1, hgs, ⟨y', hy', g2.1⟩, g1.2.1, g2.2.1, hE.1,
    fun hle2 => ?_⟩
  have hle1 : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) := by linarith
  obtain ⟨zc, -, -, hEz⟩ := keyz hle1
  exact ⟨hE.2 (by rw [hlg]; exact hle2), hEz⟩
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CoordinateNormBounds
