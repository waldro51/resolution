module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularAtCenter
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularCenterRoundedIdeal

@[expose] public section

section CubeIdealOfBallRadius

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsCubeIdealOfBallRadius_of_hasCodimLE_zero (Fm : FamilyProperties k) (C : OrderCalculus k) (A : LocalizedFrame k) (hc : A.HasCodimLE 0) : A.ExistsCubeIdealOfBallRadius := by
  intro t W K₀ ht hW _ hK
  refine ⟨4, -3, -2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cubeProperties A B i ι v _ hcube
  refine ⟨pullbackIdeal i A.space t, cf.2.2.2.1 t ht, ?_⟩
  intro u hu z hr
  have hzt := mem_tube_of_isRestriction Fm hcube hu.1 hr
  have gdt : A.IsDominatedAt t A.oneIdeal z → IsLogRegularAtCenter A.F t z := isLogRegularAtCenter_of_isDominatedAt_oneIdeal C ht hzt
  have key : A.IsDominatedAt t A.oneIdeal z → B.IsDominatedAt (pullbackIdeal i A.space t) (pullbackIdeal i A.space t) u := fun h =>
    isDominatedAt_self_of_isLogRegularAtCenter C (cf.2.2.2.1 t ht) hu.1
      ((Fm.cubeGood A B i ι v _ hcube t ht.1 u hu.1 z hr (gdt h)).1)
  refine ⟨fun hz0 _ => key (hK z hz0).1, fun h _ => ⟨key h, key h⟩, fun hz0 _ _ => ⟨?_, ?_⟩⟩
  · have g := gdt (hK z hz0).1
    exact (C.see.up A B i ι v _ hcube t W ht.1 hW.1 u hu.1 z hr g).2
      (Fm.cod0 A hc t W ht hW z hzt g)
  · have g := isLogRegularAtCenter_of_hasBallRadius (hK z hz0).2
    exact (C.see.up A B i ι v _ hcube W t hW.1 ht.1 u hu.1 z hr g).2
      (Fm.cod0 A hc W t hW ht z hzt g)

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CubeIdealOfBallRadius

section CoordinateNormBounds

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

end CoordinateNormBounds

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

set_option maxHeartbeats 1600000 in
theorem existsCubeIdealOfBallRadius_of_hasCodimLE_succ (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h1 : PointwiseRelativeSeeingOfUniform k) (h2 : ExistsSliceAtWallPoint k) (h3 : ExistsRoundCodimDrop k)
    (h4 : RoundTubeProperties k) (h5 : RoundOnCube k) (h8 : ExistsLambdaRadius k) (h9 : ExistsCubeOneVariable k) (A : LocalizedFrame k) (m : ℕ)
    (hc : A.HasCodimLE (m + 1)) (hl : A.ResolvedInLowerCodim (m + 1)) : A.ExistsCubeIdealOfBallRadius := by
  intro t W K₀ ht hW _ hK
  obtain ⟨M₁, hM₁⟩ := L.model.piPow A.K A.j A.F W hW.1
  have hM0 : ∀ w ∈ A.F.tube A.space, A.idealNorm A.F.π w ^ (M₁ + 1) ≤ A.idealNorm W w := fun w hw => by
    rw [← idealNorm_powIdeal L A hw (isStable_boundaryIdeal C A)]
    exact idealNorm_le_of_subset (subset_of_isCoherentIdeal L A.F.var hW.1.1) (hM₁ (M₁ + 1) (Nat.le_succ _)) w
  have hM₁0 : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _
  refine ⟨M₁ + 1 + 4, -(((M₁ + 1 : ℕ) : ℝ) + 3), -(((M₁ + 1 : ℕ) : ℝ) + 2), by omega,
    by push_cast; linarith, by linarith, by push_cast; linarith, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cubeProperties A B i ι v _ hcube
  have lam_st := (cf.2.2.2.2.2.1 default).1
  have lam_mono := (cf.2.2.2.2.2.1 default).2
  have stsB := cf.2.2.2.1 t ht
  have stsW := cf.2.2.2.1 W hW
  have sπ := isStable_boundaryIdeal C B
  have slev : B.IsStable (addIdeal (powIdeal B.F.π (M₁ + 1 + 1)) (principalIdeal (v default))) := isStable_addIdeal C _ (isStable_powIdeal C _ sπ _) lam_st
  obtain ⟨s, hs, hLR1, hPr1⟩ := C.see.step B (pullbackIdeal i A.space t) _ stsB slev
  have sg2 : B.IsStable (addIdeal (principalIdeal (v default)) B.F.π) := isStable_addIdeal C _ lam_st sπ
  have hcond : ∀ w ∈ B.F.tube B.space, IsLogRegularAtCenter B.F s w → B.IsDominatedAt s (principalIdeal (v default)) w ∧
      B.IsDominatedAt s (addIdeal (principalIdeal (v default)) B.F.π) w ∧ B.idealNorm (principalIdeal (v default)) w ≤ B.idealNorm (addIdeal (principalIdeal (v default)) B.F.π) w := by
    intro w hw hg
    obtain ⟨R, hR, gR⟩ := hg
    obtain ⟨R0, hR0, hRR0⟩ := exists_dominates_of_mem_normalizedBlowup hR.1
    have pl : IsPrincipalAtCenter B.F s (principalIdeal (v default)) w :=
      ⟨R, hR, v default, (principalIdeal_isGeneratedByMonomials L B hR0 (L.valuation_point.cen_loc hR.2) hRR0 (lam_mono R0 hR0)).2⟩
    have sl := C.cn.pr_see B.pp hs.1 lam_st.1 hw ⟨R, hR, gR⟩ pl
    have opsπ := C.see.ops B s B.F.π B.F.π hs.1 sπ.1 sπ.1 w hw
    have sp := (opsπ.2.2.2.2.2 ⟨R, hR, gR⟩).2
    refine ⟨sl, (C.see.ops B s (principalIdeal (v default)) B.F.π hs.1 lam_st.1 sπ.1 w hw).2.1 sl sp, ?_⟩
    rw [idealNorm_addIdeal L B hw lam_st sπ]; exact le_max_left _ _
  obtain ⟨a, b, c, M, d₁, d₂, d₃, d₄, ha, hb, hc', hM, hspec, hrad⟩ :=
    h8 B s (pullbackIdeal i A.space W) (principalIdeal (v default)) (addIdeal (principalIdeal (v default)) B.F.π) hs stsW lam_st sg2 hcond
  obtain ⟨s', hs', hLR2, hPr2⟩ := C.see.step B s (mulIdeal (mulIdeal a (mulIdeal b c)) (addIdeal (principalIdeal (v default)) B.F.π)) hs
    (isStable_mulIdeal C _ (isStable_mulIdeal C _ ha (isStable_mulIdeal C _ hb hc')) sg2)
  have hRad := hrad s' hs' hLR2 hPr2
  obtain ⟨N₁, hN₁⟩ := L.model.piPow B.K B.j B.F a ha.1
  have hN' : ∀ w ∈ B.F.tube B.space, B.idealNorm B.F.π w ^ (N₁ + 1) ≤ B.idealNorm a w := fun w hw => by
    rw [← idealNorm_powIdeal L B hw sπ]; exact idealNorm_le_of_subset (subset_of_isCoherentIdeal L B.F.var ha.1.1) (hN₁ _ (Nat.le_succ _)) w
  obtain ⟨B', i', T, hcube'⟩ := h9 B (N₁ + 1) (Nat.succ_pos _)
  obtain ⟨Cf, c₀, c₁, hround, hcod1⟩ := h3 B B' i' T (N₁ + 1) s' _ _ a b c M 0 m hcube' hRad (cf.2.2.1 (m + 1) hc)
  let D : InductionStepData A t W := ⟨M₁ + 1, B, i, ι, inferInstance, v, M₁ + 1 + 4, hcube, v default, s, s', a, b, c, M, d₁, d₂,
    d₃, d₄, fun x => by rw [Subsingleton.elim x default], hM0, lam_st, lam_mono, hs, hs', ha, hb, hc', hM, hLR1, hPr1,
    hLR2, hspec, hRad, B', i', T, N₁ + 1, hcube', hN', Cf, c₀, c₁, hround⟩
  have rt := h4 B B' i' T (N₁ + 1) s' D.dominatingSpace D.twistedPullbackWeightIdeal a b c M 0 Cf c₀ c₁ hround
  have cf' := Fm.cubeProperties B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube'
  have hn2 : D.frameWithBallChain.effectiveDim = A.effectiveDim := by
    have e1 : D.frameWithBallChain.effectiveDim = B'.effectiveDim := by
      show Cf.G.effectiveDimension.toNat = B'.F.G.effectiveDimension.toNat
      rw [rt.1]
    rw [e1, cf'.1, cf.1]
  have hERp := h1 D.frameWithBallChain m (fun w hw => hcod1 w hw) (fun B3 hB3 hcod3 => hl B3 m (hB3.trans hn2) rfl hcod3)
  obtain ⟨σ, hσ, hσspec⟩ := hERp D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal (-(((M₁ + 1 : ℕ) : ℝ) + 2)) (-(((M₁ + 1 : ℕ) : ℝ) + 1))
    (isStable_oneIdeal C _) (D.isStable_coordinateIdealOnRounding L Fm h4) (isStable_oneIdeal C _) (isStable_oneIdeal C _) (by linarith)
  obtain ⟨σ', hσ', hσ'spec⟩ := h5 B B' i' T (N₁ + 1) s' D.dominatingSpace D.twistedPullbackWeightIdeal a b c M 0 Cf c₀ c₁ hround σ hσ
  obtain ⟨r, hr, hrspec⟩ := h2 B B' i' T (N₁ + 1) M a b (pullbackIdeal i A.space t) (pullbackIdeal i A.space W) σ' hcube' hM ha hb stsB stsW hσ'
  refine ⟨r, hr, ?_⟩
  intro u hu z hz
  have hu1 := hu.1
  have qs' := hs'.1
  have qsB := stsB.1
  have stp := fun {J : IdealSheaf k B.K} (h : B.IsStable J) => cf'.2.2.2.1 J h
  have q1 := (isStable_oneIdeal C D.frameWithBallChain).1
  have go : A.IsDominatedAt t A.oneIdeal z → (Real.log (u.v D.lam) ≤ -(((M₁ + 1 : ℕ) : ℝ) + 1) → A.HasBallRadius t W z) →
      ∃ u', IsRestriction i' u' u ∧ u' ∈ B'.F.tube B'.space ∧ u' ∈ Cf.tube Cf.X ∧ 0 ≤ u'.v T ∧ u'.v T ≤ 1 ∧
      u'.v T ^ M * B.idealNorm b u = B.idealNorm a u ∧ IsLogRegularAtCenter B.F (pullbackIdeal i A.space t) u ∧ IsLogRegularAtCenter B.F s u ∧ IsLogRegularAtCenter B.F s' u ∧
      B.IsEquivalentAt (pullbackIdeal i A.space t) s u ∧ B.IsEquivalentAt s s' u ∧ B'.IsDominatedAt σ' (pullbackIdeal i' B.space s') u' ∧
      (u'.v T = 1 → B'.IsDominatedAt (pullbackIdeal i' B.space s') σ' u') ∧
      (∀ J, B.IsStable J → B'.IsDominatedAt σ' (pullbackIdeal i' B.space J) u' → B.IsDominatedAt r J u) ∧
      (∀ s₀, (s₀ = pullbackIdeal i A.space t ∨ s₀ = pullbackIdeal i A.space W) → IsLogRegularAtCenter B.F s₀ u → B'.IsEquivalentAt σ' (pullbackIdeal i' B.space s₀) u' →
        B.IsEquivalentAt r s₀ u) ∧
      (Real.log (u.v D.lam) ≤ -(((M₁ + 1 : ℕ) : ℝ) + 2) → D.frameWithBallChain.IsEquivalentAt σ D.frameWithBallChain.oneIdeal u' ∧ B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u') := by
    intro hsee hkey
    obtain ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, hσ1, hsmall⟩ :=
      D.exists_lift_of_isDominatedAt_restriction L Fm C h4 ht hW hσspec hu hz hsee hkey
    have hGdσ : IsLogRegularAtCenter Cf σ u' := ((C.see.ops D.frameWithBallChain σ D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal hσ.1 q1 q1 u' hu'C).2.2.2.1).1 hσ1
    obtain ⟨sS', sA, sBb, hTimp, -⟩ := (hσ'spec u' hu'C).2.2.2 hGdσ
    have hsl := hrspec u' u ⟨⟨hu'B, hu1, hr', hTeq⟩, sA, sBb⟩
    exact ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, sS', hTimp, hsl.1, hsl.2, hsmall⟩
  have seeB := fun {u' : B'.Point} (hr' : IsRestriction i' u' u) (hu'B : u' ∈ B'.F.tube B'.space) (hgs : IsLogRegularAtCenter B.F s u)
      (hgs' : IsLogRegularAtCenter B.F s' u) (hE1 : B.IsEquivalentAt (pullbackIdeal i A.space t) s u) (hE2 : B.IsEquivalentAt s s' u)
      (sS' : B'.IsDominatedAt σ' (pullbackIdeal i' B.space s') u') =>
    C.see.trans B' σ' _ _ hσ' (stp hs') (stp stsB) u' hu'B sS'
      ((C.see.up B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube' s' (pullbackIdeal i A.space t) qs' qsB u' hu'B u hr' hgs').2
        (C.see.trans B s' s _ hs' hs stsB u hu1 hE2.2 hE1.2))
  intro l
  refine ⟨fun hz0 _ => ?_, fun hsee hl1 => ?_, fun hz0 _ hl3 => ?_⟩
  · obtain ⟨hsee, hrho⟩ := hK z hz0
    obtain ⟨u', hr', hu'B, -, -, -, -, -, hgs, hgs', hE1, hE2, sS', -, hsl1, -, -⟩ := go hsee (fun _ => hrho)
    exact hsl1 _ stsB (seeB hr' hu'B hgs hgs' hE1 hE2 sS')
  · have hl1' : -1 ≤ Real.log (u.v D.lam) := hl1
    obtain ⟨u', hr', hu'B, -, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, sS', hTimp, -, hsl2, -⟩ :=
      go hsee (fun hle => by exfalso; push_cast at hle; linarith)
    have hvl : 0 < u.v D.lam := D.coordinate_pos L hu1
    obtain ⟨R₀, hR₀, hcR₀⟩ := hu1.2.2
    have hlm : B.idealNorm (principalIdeal (v default)) u = u.v (v default) := idealNorm_principalIdeal L B.F.var hR₀ hcR₀ (lam_mono R₀ hR₀).1
    have hπu : B.idealNorm B.F.π u = Real.exp (-1) := hu.2
    have hge : Real.exp (-1) ≤ u.v (v default) := (Real.le_log_iff_exp_le hvl).1 hl1'
    have hg2 : B.idealNorm (addIdeal (principalIdeal (v default)) B.F.π) u = u.v (v default) := by
      rw [idealNorm_addIdeal L B hu1 lam_st sπ, hlm, hπu]; exact max_eq_left hge
    have ht0 : B.idealNorm (principalIdeal (v default)) u / B.idealNorm (addIdeal (principalIdeal (v default)) B.F.π) u = 1 := by
      rw [hg2, hlm]; exact div_self hvl.ne'
    have h1' := (hspec u hu1 hgs).2.2 (u'.v T) hT0 hTeq 1 zero_le_one le_rfl
    rw [ht0] at h1'
    have hT : u'.v T = 1 := le_antisymm hT1 (h1'.1 le_rfl)
    refine hsl2 _ (Or.inl rfl) hgsB ⟨seeB hr' hu'B hgs hgs' hE1 hE2 sS', ?_⟩
    exact C.see.trans B' _ (pullbackIdeal i' B.space s') σ' (stp stsB) (stp hs') hσ' u' hu'B
      ((C.see.up B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube' (pullbackIdeal i A.space t) s' qsB qs' u' hu'B u hr' hgsB).2
        (C.see.trans B _ s s' stsB hs hs' u hu1 hE1.1 hE2.1)) (hTimp hT)
  · obtain ⟨hsee, hrho⟩ := hK z hz0
    obtain ⟨u', hr', hu'B, hu'C, -, -, -, -, -, -, -, -, -, -, -, hsl2, hsmall⟩ := go hsee (fun _ => hrho)
    obtain ⟨hEσ, hEz⟩ := hsmall hl3
    have hgsW : IsLogRegularAtCenter B.F (pullbackIdeal i A.space W) u := (Fm.cubeGood A B i ι v _ hcube W hW.1 u hu1 z hz (isLogRegularAtCenter_of_hasBallRadius hrho)).1
    have hrt := rt.2.2.2.2.2.2 u' hu'C
    have hEσRI : B'.IsEquivalentAt σ' D.roundedIdeal u' := (hσ'spec u' hu'C).2.2.1 D.frameWithBallChain.oneIdeal (isStable_oneIdeal C D.frameWithInitialChain) hEσ D.roundedIdeal (D.isStable_roundedIdeal Fm C)
      (fun R => ((hrt R).2.symm.trans (hrt R).1))
    have sRI := D.isStable_roundedIdeal Fm C
    have sWW := stp stsW
    exact hsl2 _ (Or.inr rfl) hgsW ⟨C.see.trans B' σ' D.roundedIdeal _ hσ' sRI sWW u' hu'B hEσRI.1 hEz.1,
      C.see.trans B' _ D.roundedIdeal σ' sWW sRI hσ' u' hu'B hEz.2 hEσRI.2⟩

end SliceConditionOfLowerCodim

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem sliceConditionOfLowerCodim_of_existsRoundCodimDrop (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h1 : PointwiseRelativeSeeingOfUniform k) (h2 : ExistsSliceAtWallPoint k) (h3 : ExistsRoundCodimDrop k)
    (h4 : RoundTubeProperties k) (h5 : RoundOnCube k) (h8 : ExistsLambdaRadius k) (h9 : ExistsCubeOneVariable k) : SliceConditionOfLowerCodim k := by
  intro A m hc hl
  cases m with
  | zero => exact SliceConditionOfLowerCodim.existsCubeIdealOfBallRadius_of_hasCodimLE_zero Fm C A hc
  | succ m => exact SliceConditionOfLowerCodim.existsCubeIdealOfBallRadius_of_hasCodimLE_succ L Fm C h1 h2 h3 h4 h5 h8 h9 A m hc hl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
