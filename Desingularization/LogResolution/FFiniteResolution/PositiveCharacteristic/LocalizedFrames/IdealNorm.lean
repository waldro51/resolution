import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundingInductionData

section StableIdeals

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_dominates_map_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) : ∃ R ∈ A.space, Dominates R' (R.map i) := by
  have h := hR'
  change R' ∈ B.F.X at h
  rw [hc.X_eq] at h
  obtain ⟨R, hR, hd, -⟩ := h
  exact ⟨R, hR, hd⟩

theorem dominates_map_of_isCube (Fm : FamilyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z : A.Point} (hz : IsRestriction i u z) {s : IdealSheaf k A.K}
    (hs : A.F.IsAdmissibleIdeal A.space s) {y : Subalgebra k A.K} {y' : Subalgebra k B.K} (hy : IsCenterOnBlowup A.F s z y)
    (hy' : IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y') : Dominates y' (y.map i) := by
  obtain ⟨w, -, hr, -, -, h⟩ := (Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction hz hr] at hy
  exact h s hs y y' hy hy'

theorem idealNorm_eq_of_isCube (Fm : FamilyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {z : A.Point} (hz : IsRestriction i u z) :
    B.idealNorm B.F.π u = A.idealNorm A.F.π z ∧ ∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J z := by
  obtain ⟨w, -, hr, h1, h2, -⟩ := (Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 u hu
  rw [eq_of_isRestriction hz hr]
  exact ⟨h1, h2⟩

theorem ne_zero_of_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) {p : K} (hp : J R = spanIn R {p}) : p ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := L.idls.at_pt (isOpenIn_self L hX) hJ hR
  intro h0
  have : f ∈ J R := by rw [hT]; exact Submodule.subset_span hfT
  rw [hp, mem_spanIn_singleton_iff] at this
  obtain ⟨r, -, e⟩ := this
  rw [h0, mul_zero] at e
  exact hf0 e

theorem exists_boundaryIdeal_isGeneratedByMonomials (L : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) {R₀ S : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hSR₀ : Dominates S R₀) : ∃ p, B.F.π R₀ = spanIn R₀ {p} ∧ IsGeneratedByMonomials B.space B.F.π B.F.π S {p} := by
  obtain ⟨p, hp⟩ := B.pp R₀ hR₀
  have hps := pullback_eq_spanIn_singleton L B.F.var hR₀ hp hS hSR₀
  have hpR : p ∈ R₀ := subset_of_isCoherentIdeal L B.F.var B.F.idl R₀ hR₀ (by rw [hp]; exact Submodule.subset_span rfl)
  refine ⟨p, hp, Set.singleton_subset_iff.2 (mem_monomials_of_mem_radicalIn hps (hSR₀.1 hpR) (ne_zero_of_eq_spanIn_singleton L B.F.var B.F.idl hR₀ hp)
    ⟨hSR₀.1 hpR, 1, mem_spanIn_singleton_iff.2 ⟨1, one_mem _, by ring⟩⟩), hps⟩

theorem mem_monomials_pullback_of_mem_monomials (L : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) {m : B.K} (h : m ∈ monomials B.F.π R₀) :
    m ∈ monomials (pullback B.space B.F.π) R₀ := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show pullback B.space B.F.π R₀ = B.F.π R₀ from L.idls.pull_self B.F.var B.F.idl hR₀]
  exact h.2.2

theorem principalIdeal_isGeneratedByMonomials (L : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) {R₀ S : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hS : BirationalSubalgebras.IsLocalSubalgebra S)
    (hSR₀ : Dominates S R₀) {m : B.K} (hm : m ∈ monomials B.F.π R₀) : IsGeneratedByMonomials B.space B.F.π (principalIdeal m) S {m} := by
  obtain ⟨p, hp, -⟩ := exists_boundaryIdeal_isGeneratedByMonomials L B hR₀ hS hSR₀
  exact ⟨Set.singleton_subset_iff.2 (mem_monomials_of_dominates L B.F.var hR₀ hp (isLocalSubalgebra_of_mem L B.F.var hR₀) (dominates_refl _) hS hSR₀
    (mem_monomials_pullback_of_mem_monomials L B hR₀ hm)), pullback_eq_spanIn_singleton L B.F.var hR₀ rfl hS hSR₀⟩

theorem isStable_mulIdeal (C : OrderCalculus k) (B : LocalizedFrame k) {a b : IdealSheaf k B.K} (ha : B.IsStable a) (hb : B.IsStable b) : B.IsStable (mulIdeal a b) :=
  ((C.see.st B).2.2 a b ha hb).1
theorem isStable_addIdeal (C : OrderCalculus k) (B : LocalizedFrame k) {a b : IdealSheaf k B.K} (ha : B.IsStable a) (hb : B.IsStable b) : B.IsStable (addIdeal a b) :=
  ((C.see.st B).2.2 a b ha hb).2.1
theorem isStable_powIdeal (C : OrderCalculus k) (B : LocalizedFrame k) {a : IdealSheaf k B.K} (ha : B.IsStable a) (n : ℕ) : B.IsStable (powIdeal a n) :=
  ((C.see.st B).2.2 a a ha ha).2.2 n
theorem isStable_boundaryIdeal (C : OrderCalculus k) (B : LocalizedFrame k) : B.IsStable B.F.π := (C.see.st B).2.1
theorem isStable_oneIdeal (C : OrderCalculus k) (B : LocalizedFrame k) : B.IsStable B.oneIdeal := (C.see.st B).1

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)
theorem isStable_pullbackOfT (Fm : FamilyProperties k) (ht : A.IsStable t) : D.B.IsStable D.pullbackTargetIdeal := by
  exact (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.1 t ht
theorem isStable_pullbackOfW (Fm : FamilyProperties k) (hW : A.IsStable W) : D.B.IsStable D.pullbackWeightIdeal := by
  exact (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.1 W hW
theorem isStable_levelIdeal (C : OrderCalculus k) : D.B.IsStable D.levelIdeal := isStable_addIdeal C _ (isStable_powIdeal C _ (isStable_boundaryIdeal C _) _) D.lam_st
theorem isStable_commonValueAddUniformizer (C : OrderCalculus k) : D.B.IsStable D.coordinateAddBoundaryIdeal := isStable_addIdeal C _ D.lam_st (isStable_boundaryIdeal C _)
theorem isStable_wallLevelIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) : D.B.IsStable D.weightedLevelIdeal := isStable_mulIdeal C _ (D.isStable_pullbackOfW Fm hW) (D.isStable_levelIdeal C)
theorem isStable_wallLevelCenterIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) : D.B.IsStable D.weightedLevelRefinedIdeal := isStable_mulIdeal C _ (D.isStable_wallLevelIdeal Fm C hW) D.st_s'
theorem isStable_weightedIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) : D.B.IsStable D.twistedPullbackWeightIdeal :=
  isStable_mulIdeal C _ (D.isStable_pullbackOfW Fm hW) (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _))
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end StableIdeals

section LogRegularCenterChain

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem exists_isLogRegular_center_chain (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) {z : A.Point} (hz : IsRestriction D.i u z) (hrho : A.HasBallRadius t W z) (hsee : A.IsDominatedAt t A.oneIdeal z) :
    ∃ ys y' x3, IsCenterOnBlowup D.B.F D.s u ys ∧ IsLogRegular D.B.boundaryIdeal ys ∧ IsCenterOnBlowup D.B.F D.s' u y' ∧ IsLogRegular D.B.boundaryIdeal y' ∧ Dominates y' ys ∧
      IsCenterOnBlowup D.B.F D.weightedLevelRefinedIdeal u x3 ∧ IsLogRegular D.B.boundaryIdeal x3 ∧ Dominates x3 y' ∧ D.B.IsEquivalentAt D.pullbackWeightIdeal D.weightedLevelRefinedIdeal u ∧
      D.B.IsEquivalentAt D.pullbackTargetIdeal D.s u ∧ D.B.IsEquivalentAt D.s D.s' u ∧ (∀ x, IsCenterOnBlowup A.F W z x → Dominates x3 (x.map D.i)) := by
  have hzt : z ∈ A.F.tube A.space := mem_tube_of_isRestriction Fm D.cube hu hz
  obtain ⟨x, hxW, hzx, hxg, yA, hyA, hxy, -⟩ := hrho
  have hCzx : IsCenterOnBlowup A.F W z x := ⟨hxW, hzx⟩
  have hCzy : IsCenterOnBlowup A.F t z yA := ⟨hyA, hasCenter_of_dominates hzx hxy⟩
  have hgt : IsLogRegularAtCenter A.F t z := isLogRegularAtCenter_of_isDominatedAt_oneIdeal C ht hzt hsee
  have hgW : IsLogRegularAtCenter A.F W z := ⟨x, hCzx, hxg⟩
  have hpx : IsPrincipalAt (pullback A.space t) x := (C.cn.dom ht.1 hW.1 hzt hCzy hCzx).1 hxy
  obtain ⟨gt, hgt'⟩ := hpx
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStable_levelIdeal C).1
  have qQ := (D.isStable_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨y, hy⟩ := exists_isCenterOnModel C qsB hu
  obtain ⟨x', hx'⟩ := exists_isCenterOnModel C qsW hu
  have cg1 := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu z hz hgt
  have cg2 := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube W hW.1 u hu z hz hgW
  have goody : IsLogRegular D.B.boundaryIdeal y := isLogRegular_of_isCenterOnModel C qsB hu cg1.1 hy
  have goodx' : IsLogRegular D.B.boundaryIdeal x' := isLogRegular_of_isCenterOnModel C qsW hu cg2.1 hx'
  obtain ⟨ys, hys⟩ := exists_isCenterOnModel C qs hu
  obtain ⟨y', hy'⟩ := exists_isCenterOnModel C qs' hu
  have r1 := D.lref₁ u hu y ys hy hys
  have lb1 := r1.2 goody
  have g1 := C.lb.good D.B.pp qsB qs hu hy hys goody lb1
  have r2 := D.lref₂ u hu ys y' hys hy'
  have lb2 := r2.2 g1.1
  have g2 := C.lb.good D.B.pp qs qs' hu hys hy' g1.1 lb2
  have lb12 : IsLogBlowupPoint D.B.boundaryIdeal y y' := C.lb.trans D.B.pp qsB hy.1 goody lb1 lb2
  have hx'x : Dominates x' (x.map D.i) := dominates_map_of_isCube Fm D.cube hu hz hW.1 hCzx hx'
  obtain ⟨Rx, hRx, hxRx⟩ := exists_dominates_of_mem_normalizedBlowup hxW
  obtain ⟨Rx', hRx', hx'Rx'⟩ := exists_dominates_of_mem_normalizedBlowup hx'.1
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_map_of_isCube D.cube hRx'
  have locx := L.valuation_point.cen_loc hzx
  have locx' := L.valuation_point.cen_loc hx'.2
  have hpx' : pullback D.B.space D.pullbackTargetIdeal x' = spanIn x' {D.i gt} :=
    pullback_pullbackIdeal_eq_spanIn_singleton L D.i A.F.var D.B.F.var hRx locx hxRx hgt' hR₁ hRx' hd₁ locx' hx'Rx' hx'x
  obtain ⟨x'', hx''⟩ := exists_isCenterOnModel C qQ hu
  have prQ := isPrincipalAt_of_mem_normalizedBlowup L qQ hx''.1
  obtain ⟨prsW'', -⟩ := (C.cn.pr_mul qQ qsW qlev hx''.1).1 prQ
  have d1 : Dominates x'' x' := (C.cn.dom qsW qQ hu hx' hx'').2 prsW''
  have bx' : ∃ R ∈ D.B.space, Dominates x' R := ⟨Rx', hRx', hx'Rx'⟩
  obtain ⟨p, -, hpMS⟩ := exists_boundaryIdeal_isGeneratedByMonomials L D.B hRx' locx' hx'Rx'
  have hlamMS := principalIdeal_isGeneratedByMonomials L D.B hRx' locx' hx'Rx' (D.lam_mono Rx' hRx')
  obtain ⟨gW, hgW⟩ := exists_isGeneratedByMonomials_of_isPrincipalAt C qsW qsW hx'.1 (isPrincipalAt_of_mem_normalizedBlowup L qsW hx'.1)
  have hQMS := isGeneratedByMonomials_mulIdeal L D.B.F.var locx' bx' hgW
    (isGeneratedByMonomials_addIdeal L D.B.F.var locx' bx' (isGeneratedByMonomials_powIdeal L D.B.F.var locx' bx' hpMS (Nat.succ_pos D.M₀)) hlamMS)
  have lb3 : IsLogBlowupPoint D.B.boundaryIdeal x' x'' := isLogBlowupPoint_of_isGeneratedByMonomials C qsW qQ hu hx' hx'' d1 hQMS
  have prsB'' := C.cn.pr_up qsW qQ hx'.1 hx''.1 d1 ⟨_, hpx'⟩
  have d2 : Dominates x'' y := (C.cn.dom qsB qQ hu hy hx'').2 prsB''
  obtain ⟨x3, hx3⟩ := exists_isCenterOnModel C qQs hu
  have lb4 : IsLogBlowupPoint D.B.boundaryIdeal x'' x3 := C.lb.base qsB qs' qQ hu hy hy' hx'' hx3 lb12 d2
  have lb5 := C.lb.trans D.B.pp qsW hx'.1 goodx' lb3 lb4
  have g3 := C.lb.good D.B.pp qsW qQs hu hx' hx3 goodx' lb5
  have prQs := isPrincipalAt_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨-, prs'3⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  have d3 : Dominates x3 y' := (C.cn.dom qs' qQs hu hy' hx3).2 prs'3
  refine ⟨ys, y', x3, hys, g1.1, hy', g2.1, r2.1, hx3, g3.1, d3, g3.2.1, g1.2.1, g2.2.1, fun x₁ hx₁ => ?_⟩
  rw [isCenterOnModel_unique C hW.1 hzt hx₁ hCzx]
  exact dominates_trans lb5.1 hx'x
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogRegularCenterChain

section IdealNorm

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem toFun_pow {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) :
    ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simpa using w.one
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

section
variable (L : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) {w : B.Point} (hw : w ∈ B.F.tube B.space)
include L hw

theorem idealNorm_mulIdeal {I J : IdealSheaf k B.K} (hI : B.IsStable I) (hJ : B.IsStable J) :
    B.idealNorm (mulIdeal I J) w = B.idealNorm I w * B.idealNorm J w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).1

theorem idealNorm_addIdeal {I J : IdealSheaf k B.K} (hI : B.IsStable I) (hJ : B.IsStable J) :
    B.idealNorm (addIdeal I J) w = max (B.idealNorm I w) (B.idealNorm J w) :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).2.1

theorem idealNorm_powIdeal {I : IdealSheaf k B.K} (hI : B.IsStable I) (n : ℕ) : B.idealNorm (powIdeal I n) w = B.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.1 n

theorem idealNorm_nonneg {I : IdealSheaf k B.K} (hI : B.IsStable I) : 0 ≤ B.idealNorm I w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.1

theorem idealNorm_le_one {I : IdealSheaf k B.K} (hI : B.IsStable I) : B.idealNorm I w ≤ 1 :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.2.1

end

theorem idealNorm_pos_of_isLogRegularAtCenter (C : OrderCalculus k) (B : LocalizedFrame k) {w : B.Point} (hw : w ∈ B.F.tube B.space) {s J : IdealSheaf k B.K} (hs : B.IsStable s)
    (hJ : B.IsStable J) (hg : IsLogRegularAtCenter B.F s w) : 0 < B.idealNorm J w :=
  ((C.num _ _ B.F s J hs.1 hJ.1 w hw).2 hg).2.1

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem idealNorm_formulas_of_coordinate_le (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) {w : D.B.Point} (hw : w ∈ D.B.F.tube D.B.space)
    (hg : IsLogRegularAtCenter D.B.F D.s w) (hl : D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1)) :
    D.B.idealNorm D.coordinateAddBoundaryIdeal w = D.B.idealNorm D.B.F.π w ∧ 0 ≤ D.coordinateRatio w ∧ D.coordinateRatio w ≤ 1 ∧ ballSup D.B.F D.s D.pullbackWeightIdeal (D.coordinateRatio w) w = D.B.idealNorm D.pullbackWeightIdeal w ∧
    D.B.idealNorm D.c w = D.B.idealNorm D.pullbackWeightIdeal w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) ∧
    D.B.idealNorm D.a w = D.B.idealNorm D.pullbackWeightIdeal w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) ∧
    D.B.idealNorm D.twistedPullbackWeightIdeal w = D.B.idealNorm D.c w := by
  have sπ := isStable_boundaryIdeal C D.B
  have sW := D.isStable_pullbackOfW Fm hW
  have hπpos : 0 < D.B.idealNorm D.B.F.π w := idealNorm_pos_of_isLogRegularAtCenter C D.B hw D.st_s sπ hg
  have hπ1 := idealNorm_le_one L D.B hw sπ
  have hl0 := idealNorm_nonneg L D.B hw D.lam_st
  have hg2 : D.B.idealNorm D.coordinateAddBoundaryIdeal w = D.B.idealNorm D.B.F.π w := by
    rw [idealNorm_addIdeal L D.B hw D.lam_st sπ]
    exact max_eq_right (hl.trans (pow_le_of_le_one hπpos.le hπ1 (Nat.succ_ne_zero _)))
  obtain ⟨wA, hwA, -, hπeq, hJeq, -⟩ := (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw
  have hsW : D.B.idealNorm D.B.F.π w ^ D.M₀ ≤ D.B.idealNorm D.pullbackWeightIdeal w := by
    rw [hπeq, hJeq W hW.1.1]
    exact D.hM₀ wA hwA
  have ht0 : D.coordinateRatio w = D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.B.F.π w := by
    show D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.coordinateAddBoundaryIdeal w = _
    rw [hg2]
  have ht0le : D.coordinateRatio w ≤ D.B.idealNorm D.B.F.π w ^ D.M₀ := by
    rw [ht0, div_le_iff₀ hπpos, ← pow_succ]
    exact hl
  have ht00 : 0 ≤ D.coordinateRatio w := by
    rw [ht0]
    exact div_nonneg hl0 hπpos.le
  have ht01 : D.coordinateRatio w ≤ 1 := ht0le.trans (pow_le_one₀ hπpos.le hπ1)
  have hBs : ballSup D.B.F D.s D.pullbackWeightIdeal (D.coordinateRatio w) w = D.B.idealNorm D.pullbackWeightIdeal w :=
    ballSup_eq_idealNorm_of_le C D.st_s.1 sW.1 hw hg ht00 (ht0le.trans hsW) ht01
  obtain ⟨hc, ha, -⟩ := D.spec w hw hg
  have hc' : D.B.idealNorm D.c w = D.B.idealNorm D.pullbackWeightIdeal w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) := by
    rw [hc, ← hg2]
    exact congrArg (· * _) hBs
  have ha' : D.B.idealNorm D.a w = D.B.idealNorm D.pullbackWeightIdeal w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) := by
    rw [ha, ← hg2]
    exact congrArg (fun x => x ^ D.M * _) hBs
  refine ⟨hg2, ht00, ht01, hBs, hc', ha', ?_⟩
  rw [hc', idealNorm_mulIdeal L D.B hw sW (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _)),
    idealNorm_mulIdeal L D.B hw (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _), idealNorm_powIdeal L D.B hw D.st_s,
    idealNorm_powIdeal L D.B hw (D.isStable_commonValueAddUniformizer C), hg2]

end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end IdealNorm
