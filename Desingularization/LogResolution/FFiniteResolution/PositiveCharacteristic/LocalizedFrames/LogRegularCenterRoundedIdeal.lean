module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundingInductionData

@[expose] public section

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

section MonomialNumeratorIdeal

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem one_mem_monomials {K : Type u} [Field K] [Algebra k K] {π' : IdealSheaf k K} {S : Subalgebra k K} (h : π' S ⊆ S) :
    (1 : K) ∈ monomials π' S :=
  ⟨one_mem _, one_ne_zero, fun f hf => ⟨h hf, 1, mem_spanIn_singleton_iff.2 ⟨f, h hf, by ring⟩⟩⟩

theorem isGeneratedByMonomials_powIdeal_singleton_pow (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {π : IdealSheaf k K}
    {S : Subalgebra k K} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hb : ∃ R ∈ X, Dominates S R) {I : IdealSheaf k K} {m : K} (h : IsGeneratedByMonomials X π I S {m})
    (h1 : (1 : K) ∈ monomials (pullback X π) S) (n : ℕ) : IsGeneratedByMonomials X π (powIdeal I n) S {m ^ n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨by simpa using h1, isGeneratedBy_powIdeal L hX hS hb h.2 0⟩
  · exact isGeneratedByMonomials_powIdeal L hX hS hb h hn

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

set_option maxHeartbeats 1000000 in
theorem exists_isGeneratedByMonomials_numeratorIdeal_scaledIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.space)
    (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1)) {ys y' x3 : Subalgebra k D.B.K}
    (hys : IsCenterOnBlowup D.B.F D.s u ys) (gys : IsLogRegular D.B.boundaryIdeal ys) (hy' : IsCenterOnBlowup D.B.F D.s' u y') (dy'ys : Dominates y' ys)
    (hx3 : IsCenterOnBlowup D.B.F D.weightedLevelRefinedIdeal u x3) (d3 : Dominates x3 y') :
    ∃ ga gc gs' : D.B.K, IsGeneratedByMonomials D.B.space D.B.F.π D.a x3 {ga} ∧ IsGeneratedByMonomials D.B.space D.B.F.π D.c x3 {gc} ∧
      IsGeneratedByMonomials D.B.space D.B.F.π D.s' x3 {gs'} ∧ (1 : D.B.K) ∈ monomials D.B.boundaryIdeal x3 ∧
      ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenterOn x3 ∧ IsLogRegularAtCenter D.B.F D.s w ∧ w.HasCenterOn y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga := by
  have sπ := isStable_boundaryIdeal C D.B
  have sW := D.isStable_pullbackOfW Fm hW
  have qsW := sW.1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStable_levelIdeal C).1
  have qQ := (D.isStable_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨R3, hMemSpace, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.space, Dominates x3 R := ⟨R3, hMemSpace, hx3R3⟩
  have prQs := isPrincipalAt_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨prQ, prs'⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  obtain ⟨prsW, prlev⟩ := (C.cn.pr_mul qQs qsW qlev hx3.1).1 prQ
  have d3s : Dominates x3 ys := dominates_trans d3 dy'ys
  have prs : IsPrincipalAt (pullback D.B.space D.s) x3 := C.cn.pr_up qs qQs hys.1 hx3.1 d3s (isPrincipalAt_of_mem_normalizedBlowup L qs hys.1)
  obtain ⟨p₀, -, hpMS⟩ := exists_boundaryIdeal_isGeneratedByMonomials L D.B hMemSpace loc3 hx3R3
  obtain ⟨gW, hgWm, hgWs, hgWn⟩ := C.cn.pr_mono qQs qsW hx3.1 prsW
  obtain ⟨gs, hgsm, hgss, hgsn⟩ := C.cn.pr_mono qQs qs hx3.1 prs
  obtain ⟨p, hpm, hps, hpn⟩ := C.cn.pr_mono qQs sπ.1 hx3.1 ⟨p₀, hpMS.2⟩
  obtain ⟨gs', hgs'⟩ := exists_isGeneratedByMonomials_of_isPrincipalAt C qQs qs' hx3.1 prs'
  have h1 : (1 : D.B.K) ∈ monomials D.B.boundaryIdeal x3 := by
    apply one_mem_monomials
    intro f hf
    change f ∈ pullback D.B.F.X D.B.F.π x3 at hf
    rw [hps, mem_spanIn_singleton_iff] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    exact mul_mem hr hpm.1
  have msW : IsGeneratedByMonomials D.B.space D.B.F.π D.pullbackWeightIdeal x3 {gW} := ⟨Set.singleton_subset_iff.2 hgWm, hgWs⟩
  have mss : IsGeneratedByMonomials D.B.space D.B.F.π D.s x3 {gs} := ⟨Set.singleton_subset_iff.2 hgsm, hgss⟩
  have msπ : IsGeneratedByMonomials D.B.space D.B.F.π D.B.F.π x3 {p} := ⟨Set.singleton_subset_iff.2 hpm, hps⟩
  have htube : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenterOn x3 := fun w hw => mem_tube_and_hasCenter_of_mem_tube_singleton hMemSpace hx3R3 hw
  have hgs_w : ∀ w ∈ D.B.F.tube {x3}, IsLogRegularAtCenter D.B.F D.s w := fun w hw =>
    ⟨ys, ⟨hys.1, hasCenter_of_dominates (htube w hw).2 d3s⟩, gys⟩
  have hlevel := fun w hw => C.cn.level qQs (isStable_powIdeal C _ sπ (D.M₀ + 1)).1 D.lam_st.1 hx3.1 prlev (w := w) hw
  have hsub := (hlevel u (mem_tube_singleton_of_hasCenter hu hx3.2)).2 (hlu.trans_eq (idealNorm_powIdeal L D.B hu sπ _).symm)
  have hlw : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) := fun w hw => by
    exact ((hlevel w hw).1 hsub).trans_eq (idealNorm_powIdeal L D.B (htube w hw).1 sπ _)
  have hN := fun w hw => D.idealNorm_formulas_of_coordinate_le L Fm C hW (htube w hw).1 (hgs_w w hw) (hlw w hw)
  have sHc : D.B.IsStable (mulIdeal D.pullbackWeightIdeal (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.B.F.π D.d₂))) :=
    isStable_mulIdeal C _ sW (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _))
  have msHc := isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 msW (isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 mss h1 D.d₁)
    (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 msπ h1 D.d₂))
  simp only [Set.singleton_mul_singleton] at msHc
  have nmHc : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (mulIdeal D.pullbackWeightIdeal (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.B.F.π D.d₂))) w =
      D.B.idealNorm D.c w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.1, idealNorm_mulIdeal L D.B hw' sW (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _)),
      idealNorm_mulIdeal L D.B hw' (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _), idealNorm_powIdeal L D.B hw' D.st_s, idealNorm_powIdeal L D.B hw' sπ]
  have ec := C.cn.pr_of_le qQs D.st_c.1 sHc.1 hx3.1 ⟨_, msHc.2⟩ (fun w hw => (nmHc w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHc u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  have sHa : D.B.IsStable (mulIdeal (powIdeal D.pullbackWeightIdeal D.M) (mulIdeal (powIdeal D.s D.d₃) (powIdeal D.B.F.π D.d₄))) :=
    isStable_mulIdeal C _ (isStable_powIdeal C _ sW _) (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _))
  have msHa := isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 msW h1 D.M)
    (isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 mss h1 D.d₃) (isGeneratedByMonomials_powIdeal_singleton_pow L D.B.F.var loc3 b3 msπ h1 D.d₄))
  simp only [Set.singleton_mul_singleton] at msHa
  have nmHa : ∀ w ∈ D.B.F.tube {x3}, D.B.idealNorm (mulIdeal (powIdeal D.pullbackWeightIdeal D.M) (mulIdeal (powIdeal D.s D.d₃) (powIdeal D.B.F.π D.d₄))) w =
      D.B.idealNorm D.a w := fun w hw => by
    have hw' := (htube w hw).1
    rw [(hN w hw).2.2.2.2.2.1, idealNorm_mulIdeal L D.B hw' (isStable_powIdeal C _ sW _) (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _)),
      idealNorm_mulIdeal L D.B hw' (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ sπ _), idealNorm_powIdeal L D.B hw' D.st_s, idealNorm_powIdeal L D.B hw' sπ,
      idealNorm_powIdeal L D.B hw' sW]
  have ea := C.cn.pr_of_le qQs D.st_a.1 sHa.1 hx3.1 ⟨_, msHa.2⟩ (fun w hw => (nmHa w hw).ge)
    (mem_tube_singleton_of_hasCenter hu hx3.2) (nmHa u (mem_tube_singleton_of_hasCenter hu hx3.2)).symm
  refine ⟨_, _, gs', ⟨msHa.1, ea.trans msHa.2⟩, ⟨msHc.1, ec.trans msHc.2⟩, hgs', h1, fun w hw => ?_⟩
  obtain ⟨hw', hc3⟩ := htube w hw
  refine ⟨hw', hc3, hgs_w w hw, hasCenter_of_dominates hc3 d3, hlw w hw, ?_⟩
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  rw [(hN w hw).2.2.2.2.2.1, (show D.B.idealNorm D.pullbackWeightIdeal w = w.v gW from hgWn w hw),
    (show D.B.idealNorm D.s w = w.v gs from hgsn w hw), (show D.B.idealNorm D.B.F.π w = w.v p from hpn w hw), w.mul _ (pow_mem (mR _ hgWm.1) _) _
    (mul_mem (pow_mem (mR _ hgsm.1) _) (pow_mem (mR _ hpm.1) _)), w.mul _ (pow_mem (mR _ hgsm.1) _) _
    (pow_mem (mR _ hpm.1) _), toFun_pow w (mR _ hgWm.1), toFun_pow w (mR _ hgsm.1), toFun_pow w (mR _ hpm.1)]
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end MonomialNumeratorIdeal

section MonomialDenominatorIdeal

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem pow_mul_pow_eq_of_radius_iff {Λ na nb v1 v2 : ℝ} {M Nr : ℕ} (hM : 0 < M) (hNr : 0 < Nr) (hnb : 0 < nb) (hna : 0 ≤ na)
    (hv2 : 0 < v2) (hv1 : 0 ≤ v1) (h12 : v1 ≤ v2) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) (hΛ : Λ ^ M * nb = na)
    (hiff : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r ≤ Λ ↔ r ^ Nr * v2 ≤ v1)) : nb ^ Nr * v1 ^ M = na ^ Nr * v2 ^ M := by
  set q := v1 / v2 with hq
  have hq0 : 0 ≤ q := div_nonneg hv1 hv2.le
  have hq1 : q ≤ 1 := (div_le_one hv2).2 h12
  set ρ := q ^ ((Nr : ℝ)⁻¹) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hq0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hq0 hq1 (by positivity)
  have hρN : ρ ^ Nr = q := Real.rpow_inv_natCast_pow hq0 hNr.ne'
  have h1 : Λ ^ Nr * v2 ≤ v1 := (hiff Λ hΛ0 hΛ1).1 le_rfl
  have h2 : ρ ≤ Λ := (hiff ρ hρ0 hρ1).2 (by rw [hρN, hq, div_mul_cancel₀ _ hv2.ne'])
  have h3 : Λ ^ Nr = q := by
    apply le_antisymm
    · rw [hq, le_div_iff₀ hv2]; exact h1
    · rw [← hρN]; exact pow_le_pow_left₀ hρ0 h2 Nr
  have e1 : na ^ Nr = Λ ^ (M * Nr) * nb ^ Nr := by rw [← hΛ, mul_pow, pow_mul]
  have e2 : v1 ^ M = Λ ^ (M * Nr) * v2 ^ M := by
    rw [mul_comm M Nr, pow_mul, h3, hq, div_pow, div_mul_cancel₀ _ (pow_pos hv2 M).ne']
  rw [e1, e2]; ring

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

set_option maxHeartbeats 1000000 in
theorem exists_isGeneratedByMonomials_denominatorIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) {z : A.Point} (hz : IsRestriction D.i u z) (hrho : A.HasBallRadius t W z) (hsee : A.IsDominatedAt t A.oneIdeal z)
    {ys y' x3 : Subalgebra k D.B.K} (hys : IsCenterOnBlowup D.B.F D.s u ys) (gys : IsLogRegular D.B.boundaryIdeal ys) (hy' : IsCenterOnBlowup D.B.F D.s' u y')
    (dy'ys : Dominates y' ys) (hx3 : IsCenterOnBlowup D.B.F D.weightedLevelRefinedIdeal u x3) (hx3x : ∀ x, IsCenterOnBlowup A.F W z x → Dominates x3 (x.map D.i))
    {ga : D.B.K} (hga : IsGeneratedByMonomials D.B.space D.B.F.π D.a x3 {ga})
    (htb : ∀ w ∈ D.B.F.tube {x3}, w ∈ D.B.F.tube D.B.space ∧ w.HasCenterOn x3 ∧ IsLogRegularAtCenter D.B.F D.s w ∧ w.HasCenterOn y' ∧
        D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1) ∧ D.B.idealNorm D.a w = w.v ga) :
    ∃ gb, IsGeneratedByMonomials D.B.space D.B.F.π D.b x3 {gb} := by
  have hzt : z ∈ A.F.tube A.space := mem_tube_of_isRestriction Fm D.cube hu hz
  obtain ⟨x, hxW, hzx, -, yA, hyA, hxy, m₁, hm₁, m₂, hm₂, Nr, hNr, cc, τ, hconst, htaylor, hP⟩ := hrho
  have hCzx : IsCenterOnBlowup A.F W z x := ⟨hxW, hzx⟩
  have hCzy : IsCenterOnBlowup A.F t z yA := ⟨hyA, hasCenter_of_dominates hzx hxy⟩
  have goodyA : IsLogRegular A.boundaryIdeal yA := isLogRegular_of_isCenterOnModel C ht.1 hzt (isLogRegularAtCenter_of_isDominatedAt_oneIdeal C ht hzt hsee) hCzy
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qs := D.st_s.1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨Rx, hRx, hxRx⟩ := exists_dominates_of_mem_normalizedBlowup hxW
  obtain ⟨R3, hMemSpace, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have locx := L.valuation_point.cen_loc hzx
  have loc3 := L.valuation_point.cen_loc hx3.2
  have d3x := hx3x x hCzx
  have mt : ∀ m ∈ monomials A.boundaryIdeal x, D.i m ∈ monomials D.B.boundaryIdeal x3 := fun m hm =>
    map_mem_monomials_pullbackIdeal L D.i A.pp (fun R' hR' => exists_dominates_map_of_isCube D.cube hR') D.cube.π_eq hRx locx hxRx hm hMemSpace loc3 hx3R3 d3x
  have hgaM : ga ∈ monomials D.B.boundaryIdeal x3 := hga.1 rfl
  refine ⟨_, C.cn.pr_mono qQs D.st_b.1 hx3.1 (C.cn.pr_of_norm qQs D.st_b.1 hx3.1 hNr
    (m₁ := ga ^ Nr * D.i m₂ ^ D.M) (m₂ := D.i m₁ ^ D.M)
    (mul_mem_monomials (pow_mem_monomials hgaM Nr hNr) (pow_mem_monomials (mt m₂ hm₂) D.M D.M_pos)) (pow_mem_monomials (mt m₁ hm₁) D.M D.M_pos) ?_)
    |>.choose_spec |> fun h => ⟨Set.singleton_subset_iff.2 h.1, h.2.1⟩⟩
  intro w hw
  obtain ⟨hw', hc3, hgs, hcy', hl, hna⟩ := htb w hw
  obtain ⟨wA, hwA, hr, -, hJeq, -⟩ := (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw'
  have hcx : wA.HasCenterOn x := hasCenter_of_restriction_of_dominates_map hr hc3 d3x
  have hwAx : wA ∈ A.F.tube {x} := mem_tube_singleton_of_hasCenter hwA hcx
  have hCw : IsCenterOnBlowup A.F t wA yA := ⟨hyA, hasCenter_of_dominates hcx hxy⟩
  have hgtw : IsLogRegularAtCenter A.F t wA := ⟨yA, hCw, goodyA⟩
  obtain ⟨h12, hPr⟩ := hP wA hwAx
  have tay := C.taylor A.K A.j A.F t W ht.1 hW.1 wA hwA yA hCw cc τ hconst htaylor
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 w hw' wA hr hgtw
  obtain ⟨yw, hyw⟩ := exists_isCenterOnModel C qsB hw'
  have hysw : IsCenterOnBlowup D.B.F D.s w ys := ⟨hys.1, hasCenter_of_dominates hcy' dy'ys⟩
  have lbw := (D.lref₁ w hw' yw ys hyw hysw).2 (isLogRegular_of_isCenterOnModel C qsB hw' cg.1 hyw)
  have gw := C.lb.good D.B.pp qsB qs hw' hyw hysw (isLogRegular_of_isCenterOnModel C qsB hw' cg.1 hyw) lbw
  have hNw := D.idealNorm_formulas_of_coordinate_le L Fm C hW hw' hgs hl
  have hnb := idealNorm_pos_of_isLogRegularAtCenter C D.B hw' D.st_s D.st_b hgs
  have hna0 := idealNorm_nonneg L D.B hw' D.st_a
  set Λ := (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
  have hΛeq : Λ ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
    rw [hΛdef, Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
  have hwV : w ∈ D.B.F.tube D.dominatingSpace := ⟨hw'.1, hw'.2.1, y', ⟨hy'.1, ys, hys.1, gys, dy'ys⟩, hcy'⟩
  have hΛ1 : Λ ≤ 1 := (D.rad.num w hwV Λ hΛ0 hΛeq).1
  have hv2 : 0 < wA.v m₂ := toFun_pos_of_mem_monomials L A.pp hRx hxRx hm₂ hwAx
  have hiff : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r ≤ Λ ↔ r ^ Nr * wA.v m₂ ≤ wA.v m₁) := by
    intro r h0 h1
    rw [← hPr r h0 h1, ← (D.spec w hw' hgs).2.2 Λ hΛ0 hΛeq r h0 h1, hNw.2.2.2.1]
    have e1 : ballSup D.B.F D.s D.pullbackWeightIdeal r w = ballSup A.F t W r wA := by
      rw [← (cg.2 W hW.1).2 r h0 h1]; exact ((gw.2.2 D.pullbackWeightIdeal qsW).2 r h0 h1)
    have e2 : D.B.idealNorm D.pullbackWeightIdeal w = A.idealNorm W wA := hJeq W hW.1.1
    rw [e1, e2]
    obtain ⟨hle, f, hf, d, hfd⟩ := tay.2 r h0 h1
    constructor
    · intro h f hf d; exact (hle f hf d).trans h
    · intro h; rw [← hfd]; exact h f hf d
  have key := pow_mul_pow_eq_of_radius_iff D.M_pos hNr hnb hna0 hv2 (wA.nonneg _) h12 hΛ0 hΛ1 hΛeq hiff
  have mR : ∀ g ∈ x3, g ∈ w.R := fun g hg => hc3.1 hg
  have hi1 : D.i m₁ ∈ w.R := mR _ (mt m₁ hm₁).1
  have hi2 : D.i m₂ ∈ w.R := mR _ (mt m₂ hm₂).1
  have hgaR : ga ∈ w.R := mR _ hgaM.1
  show D.B.idealNorm D.b w ^ Nr * w.v (D.i m₁ ^ D.M) = w.v (ga ^ Nr * D.i m₂ ^ D.M)
  rw [w.mul _ (pow_mem hgaR _) _ (pow_mem hi2 _), toFun_pow w hi1, toFun_pow w hgaR, toFun_pow w hi2, ← hna, ← hr.2, ← hr.2]
  exact key
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end MonomialDenominatorIdeal

section RoundedIdealStability

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem principalIdeal_pow {K : Type u} [Field K] [Algebra k K] (T : K) (M : ℕ) : (principalIdeal (T ^ M) : IdealSheaf k K) = powIdeal (principalIdeal T) M := by
  funext R
  unfold principalIdeal powIdeal spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem isPrincipalAt_pullbackIdeal_mulIdeal_iff (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {B B' : LocalizedFrame k} {i' : B.K →ₐ[k] B'.K}
    (hXd : ∀ R' ∈ B'.space, ∃ R ∈ B.space, Dominates R' (R.map i')) {s : IdealSheaf k B'.K} (hs : B'.F.IsAdmissibleIdeal B'.space s)
    {S : Subalgebra k B'.K} (hS : S ∈ normalizedBlowup B'.space s) (hloc : BirationalSubalgebras.IsLocalSubalgebra S) {I J : IdealSheaf k B.K}
    (hI : B'.F.IsAdmissibleIdeal B'.space (pullbackIdeal i' B.space I)) (hJ : B'.F.IsAdmissibleIdeal B'.space (pullbackIdeal i' B.space J)) :
    IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space (mulIdeal I J))) S ↔
      IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space I)) S ∧ IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space J)) S := by
  obtain ⟨R', hR', hSR'⟩ := exists_dominates_of_mem_normalizedBlowup hS
  obtain ⟨R, hR, hd⟩ := hXd R' hR'
  have e := (pullback_pullbackIdeal_mulIdeal L i' B.F.var B'.F.var hR hR' hd hloc hSR' I J).trans
    ((L.idls.pull_ops B'.F.var hloc ⟨R', hR', hSR'⟩ (I := pullbackIdeal i' B.space I) (J := pullbackIdeal i' B.space J)).1).symm
  have key : IsPrincipalAt (pullback B'.space (pullbackIdeal i' B.space (mulIdeal I J))) S ↔
      IsPrincipalAt (pullback B'.space (mulIdeal (pullbackIdeal i' B.space I) (pullbackIdeal i' B.space J))) S := by
    unfold IsPrincipalAt; rw [e]
  exact key.trans (C.cn.pr_mul hs hI hJ hS)

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem isStable_pullbackIdeal (Fm : FamilyProperties k) {J : IdealSheaf k D.B.K} (h : D.B.IsStable J) : D.B'.IsStable (pullbackIdeal D.i' D.B.space J) :=
  (Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.1 J h

theorem isStable_roundedIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) : D.B'.IsStable D.roundedIdeal := by
  have hT : D.B'.IsStable (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]
    exact isStable_powIdeal C _ ((Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube').2.2.2.2.2.1 ()).1 _
  show D.B'.IsStable (mulIdeal (pullbackIdeal D.i' D.B.space D.s') (mulIdeal (pullbackIdeal D.i' D.B.space (mulIdeal D.a (mulIdeal D.b D.c)))
    (addIdeal (mulIdeal (principalIdeal (D.T ^ D.M)) (pullbackIdeal D.i' D.B.space D.b)) (pullbackIdeal D.i' D.B.space D.a))))
  exact isStable_mulIdeal C _ (D.isStable_pullbackIdeal Fm D.st_s') (isStable_mulIdeal C _ (D.isStable_pullbackIdeal Fm (isStable_mulIdeal C _ D.st_a (isStable_mulIdeal C _ D.st_b D.st_c)))
    (isStable_addIdeal C _ (isStable_mulIdeal C _ hT (D.isStable_pullbackIdeal Fm D.st_b)) (D.isStable_pullbackIdeal Fm D.st_a)))
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundedIdealStability

section LogRegularCenterRoundedIdeal

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

set_option maxHeartbeats 1600000 in
theorem exists_isLogRegular_center_roundedIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1))
    (hgsB : IsLogRegularAtCenter D.B.F D.pullbackTargetIdeal u) {ys y' x3 : Subalgebra k D.B.K} (hys : IsCenterOnBlowup D.B.F D.s u ys) (gys : IsLogRegular D.B.boundaryIdeal ys)
    (hy' : IsCenterOnBlowup D.B.F D.s' u y') (dy'ys : Dominates y' ys) (hx3 : IsCenterOnBlowup D.B.F D.weightedLevelRefinedIdeal u x3) (gx3 : IsLogRegular D.B.boundaryIdeal x3)
    (hEq : D.B.IsEquivalentAt D.pullbackWeightIdeal D.weightedLevelRefinedIdeal u) {ga gb gc gs' : D.B.K} (hga : IsGeneratedByMonomials D.B.space D.B.F.π D.a x3 {ga})
    (hgb : IsGeneratedByMonomials D.B.space D.B.F.π D.b x3 {gb}) (hgc : IsGeneratedByMonomials D.B.space D.B.F.π D.c x3 {gc})
    (hgs' : IsGeneratedByMonomials D.B.space D.B.F.π D.s' x3 {gs'}) {u' : D.B'.Point} (hu'B : u' ∈ D.B'.F.tube D.B'.space)
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) (hr' : IsRestriction D.i' u' u) :
    ∃ zc, IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc ∧ IsLogRegular D.B'.boundaryIdeal zc ∧ D.B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have cf' := Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  have hXd' : ∀ R' ∈ D.B'.space, ∃ R ∈ D.B.space, Dominates R' (R.map D.i') := fun R' hR' => exists_dominates_map_of_isCube D.cube' hR'
  obtain ⟨zc, hzcC, hczc⟩ := hu'C.2.2
  have hzRI : IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).1 ⟨hzcC, hczc⟩
  have hzX := hzcC
  rw [D.round.X_eq] at hzX
  obtain ⟨-, ⟨y, hyV, hzy⟩, -⟩ := hzX
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  have hyy' : y = y' := isCenterOnModel_unique C qs' hu ⟨hyV.1, hasCenter_of_restriction_of_dominates_map hr' hczc hzy⟩ hy'
  subst hyy'
  obtain ⟨R0, hR0, hzR0⟩ := exists_dominates_of_mem_normalizedBlowup hzRI.1
  have locz := L.valuation_point.cen_loc hczc
  have sRI := D.isStable_roundedIdeal Fm C
  have qRI := sRI.1
  have sT : D.B'.IsStable (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]; exact isStable_powIdeal C _ (cf'.2.2.2.2.2.1 ()).1 _
  have qp := fun {J : IdealSheaf k D.B.K} (h : D.B.IsStable J) => (D.isStable_pullbackIdeal Fm h).1
  have sabc := isStable_mulIdeal C _ D.st_a (isStable_mulIdeal C _ D.st_b D.st_c)
  have swall := isStable_addIdeal C _ (isStable_mulIdeal C _ sT (D.isStable_pullbackIdeal Fm D.st_b)) (D.isStable_pullbackIdeal Fm D.st_a)
  have prRI : IsPrincipalAt (pullback D.B'.space (mulIdeal (pullbackIdeal D.i' D.B.space D.s') (mulIdeal (pullbackIdeal D.i' D.B.space (mulIdeal D.a (mulIdeal D.b D.c)))
      (addIdeal (mulIdeal (principalIdeal (D.T ^ D.M)) (pullbackIdeal D.i' D.B.space D.b)) (pullbackIdeal D.i' D.B.space D.a))))) zc := isPrincipalAt_of_mem_normalizedBlowup L qRI hzRI.1
  obtain ⟨prps', prX2⟩ := (C.cn.pr_mul qRI (qp D.st_s') (isStable_mulIdeal C _ (D.isStable_pullbackIdeal Fm sabc) swall).1 hzRI.1).1 prRI
  obtain ⟨prpabc, -⟩ := (C.cn.pr_mul qRI (qp sabc) swall.1 hzRI.1).1 prX2
  obtain ⟨-, prpbc⟩ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp D.st_a) (qp (isStable_mulIdeal C _ D.st_b D.st_c))).1 prpabc
  obtain ⟨-, prpc⟩ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp D.st_b) (qp D.st_c)).1 prpbc
  have sH := D.isStable_weightedIdeal Fm C hW
  have hJu := (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2
  have hgsu : IsLogRegularAtCenter D.B.F D.s u := ⟨ys, hys, gys⟩
  have hle : ∀ w' ∈ D.B'.F.tube {zc}, D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.twistedPullbackWeightIdeal) w' ≤ D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.c) w' := by
    intro w' hw'
    obtain ⟨hw'X, hcw'⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton hR0 hzR0 hw'
    obtain ⟨w, hwB, hrw, -, hJ', -⟩ := cf'.2.2.2.2.2.2.1 w' hw'X
    have hcw : w.HasCenterOn y := hasCenter_of_restriction_of_dominates_map hrw hcw' hzy
    have hwV : w ∈ D.B.F.tube D.dominatingSpace := ⟨hwB.1, hwB.2.1, y, hyV, hcw⟩
    have gs'w : IsLogRegularAtCenter D.B.F D.s' w := ⟨y, ⟨hyV.1, hcw⟩, D.rad.good y hyV⟩
    rw [hJ' D.twistedPullbackWeightIdeal sH.1.1, hJ' D.c D.st_c.1.1]
    have hnb := idealNorm_pos_of_isLogRegularAtCenter C D.B hwB D.st_s' D.st_b gs'w
    have hna0 := idealNorm_nonneg L D.B hwB D.st_a
    have hΛ0 : 0 ≤ (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
    have hΛeq : ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
      rw [Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
    have hn := D.rad.num w hwV _ hΛ0 hΛeq
    calc D.B.idealNorm D.twistedPullbackWeightIdeal w ≤ ballSup D.B.F D.s' D.twistedPullbackWeightIdeal ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) w :=
          idealNorm_le_ballSup C qs' sH.1 hwB gs'w hΛ0 hn.1
      _ = D.B.idealNorm D.c w := by rw [hn.2.2.2.2.1, pow_zero, mul_one]
  have heq : D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.twistedPullbackWeightIdeal) u' = D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.c) u' := by
    rw [hJu D.twistedPullbackWeightIdeal sH.1.1, hJu D.c D.st_c.1.1]
    exact (D.idealNorm_formulas_of_coordinate_le L Fm C hW hu hgsu hlu).2.2.2.2.2.2
  have eHc := C.cn.pr_of_le qRI (qp sH) (qp D.st_c) hzRI.1 prpc hle (mem_tube_singleton_of_hasCenter hu'B hczc) heq
  have prpH : IsPrincipalAt (pullback D.B'.space (pullbackIdeal D.i' D.B.space D.twistedPullbackWeightIdeal)) zc := by
    unfold IsPrincipalAt; rw [eHc]; exact prpc
  obtain ⟨prpsW, -⟩ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_pullbackOfW Fm hW))
    (qp (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _)))).1 prpH
  have sπ := isStable_boundaryIdeal C D.B
  obtain ⟨yB, hyB⟩ := exists_isCenterOnModel C qsB hu
  obtain ⟨RyB, hRyB, hyBR⟩ := exists_dominates_of_mem_normalizedBlowup hyB.1
  have prlamy : IsPrincipalAt (pullback D.B.space (principalIdeal D.lam)) yB :=
    ⟨D.lam, (principalIdeal_isGeneratedByMonomials L D.B hRyB (L.valuation_point.cen_loc hyB.2) hyBR (D.lam_mono RyB hRyB)).2⟩
  have seeLam : D.B.IsDominatedAt D.pullbackTargetIdeal (principalIdeal D.lam) u := C.cn.pr_see D.B.pp qsB D.lam_st.1 hu hgsB ⟨yB, hyB, prlamy⟩
  have opsπ := C.see.ops D.B D.pullbackTargetIdeal D.B.F.π D.B.F.π qsB sπ.1 sπ.1 u hu
  have seePow : D.B.IsDominatedAt D.pullbackTargetIdeal (powIdeal D.B.F.π (D.M₀ + 1)) u :=
    (opsπ.2.2.1 (D.M₀ + 1) (Nat.succ_pos _)).2 (opsπ.2.2.2.2.2 hgsB).2
  have seeLev : D.B.IsDominatedAt D.pullbackTargetIdeal D.levelIdeal u :=
    (C.see.ops D.B D.pullbackTargetIdeal _ (principalIdeal D.lam) qsB (isStable_powIdeal C _ sπ _).1 D.lam_st.1 u hu).2.1 seePow seeLam
  obtain ⟨Rl, hRl, prRl⟩ := D.pr₁ u hu seeLev
  rw [isCenterOnModel_unique C qs hu hRl hys] at prRl
  obtain ⟨gl, hgl⟩ := C.cn.pr_up qs qs' hys.1 hy'.1 dy'ys prRl
  obtain ⟨Ry', hRy', hy'R⟩ := exists_dominates_of_mem_normalizedBlowup hy'.1
  obtain ⟨R1, hR1, hd1⟩ := hXd' R0 hR0
  have prplev : IsPrincipalAt (pullback D.B'.space (pullbackIdeal D.i' D.B.space D.levelIdeal)) zc :=
    ⟨_, pullback_pullbackIdeal_eq_spanIn_singleton L D.i' D.B.F.var D.B'.F.var hRy' (L.valuation_point.cen_loc hy'.2) hy'R hgl hR1 hR0 hd1 locz hzR0 hzy⟩
  have prpQ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_pullbackOfW Fm hW)) (qp (D.isStable_levelIdeal C))).2 ⟨prpsW, prplev⟩
  have prpQs := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_wallLevelIdeal Fm C hW)) (qp D.st_s')).2 ⟨prpQ, prps'⟩
  have qpQs := qp (D.isStable_wallLevelCenterIdeal Fm C hW)
  obtain ⟨y'', hy''⟩ := exists_isCenterOnModel C qpQs hu'B
  have domzy : Dominates zc y'' := (C.cn.dom qpQs qRI hu'B hy'' hzRI).2 prpQs
  have gdQs : IsLogRegularAtCenter D.B.F D.weightedLevelRefinedIdeal u := ⟨x3, hx3, gx3⟩
  have cgQs := Fm.cubeGood D.B D.B' D.i' Unit _ _ D.cube' D.weightedLevelRefinedIdeal qQs u' hu'B u hr' gdQs
  have goody'' := isLogRegular_of_isCenterOnModel C qpQs hu'B cgQs.1 hy''
  have dy''x3 := dominates_map_of_isCube Fm D.cube' hu'B hr' qQs hx3 hy''
  obtain ⟨R'', hR'', hy''R''⟩ := exists_dominates_of_mem_normalizedBlowup hy''.1
  have locy'' := L.valuation_point.cen_loc hy''.2
  obtain ⟨R3, hMemSpace, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.space, Dominates x3 R := ⟨R3, hMemSpace, hx3R3⟩
  have b'' : ∃ R ∈ D.B'.space, Dominates y'' R := ⟨R'', hR'', hy''R''⟩
  have tr := fun {J : IdealSheaf k D.B.K} {g : D.B.K} (h : IsGeneratedByMonomials D.B.space D.B.F.π J x3 {g}) =>
    isGeneratedByMonomials_pullbackIdeal L D.i' D.B.pp hXd' D.cube'.π_eq hMemSpace loc3 hx3R3 h hR'' locy'' hy''R'' dy''x3
  have habc := isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 hga (isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 hgb hgc)
  simp only [Set.singleton_mul_singleton] at habc
  have hTM := principalIdeal_isGeneratedByMonomials L D.B' hR'' locy'' hy''R''
    (pow_mem_monomials ((cf'.2.2.2.2.2.1 ()).2 R'' hR'') D.M D.M_pos)
  have hRIMS := isGeneratedByMonomials_mulIdeal L D.B'.F.var locy'' b'' (tr hgs') (isGeneratedByMonomials_mulIdeal L D.B'.F.var locy'' b'' (tr habc)
    (isGeneratedByMonomials_addIdeal L D.B'.F.var locy'' b'' (isGeneratedByMonomials_mulIdeal L D.B'.F.var locy'' b'' hTM (tr hgb)) (tr hga)))
  have lbz := isLogBlowupPoint_of_isGeneratedByMonomials C qpQs qRI hu'B hy'' hzRI domzy hRIMS
  have gz := C.lb.good D.B'.pp qpQs qRI hu'B hy'' hzRI goody'' lbz
  have gdsW : IsLogRegularAtCenter D.B.F D.pullbackWeightIdeal u := (C.see.ops D.B D.pullbackWeightIdeal D.weightedLevelRefinedIdeal D.weightedLevelRefinedIdeal qsW qQs qQs u hu).2.2.2.2.1 hEq.1
  have upW := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.pullbackWeightIdeal D.weightedLevelRefinedIdeal qsW qQs u' hu'B u hr' gdsW
  have upQ := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.weightedLevelRefinedIdeal D.pullbackWeightIdeal qQs qsW u' hu'B u hr' gdQs
  have sWW := D.isStable_pullbackIdeal Fm (D.isStable_pullbackOfW Fm hW)
  have sQs' := D.isStable_pullbackIdeal Fm (D.isStable_wallLevelCenterIdeal Fm C hW)
  refine ⟨zc, hzRI, gz.1, ?_, ?_⟩
  · exact C.see.trans D.B' D.roundedIdeal _ D.roundingPullbackWeightIdeal sRI sQs' sWW u' hu'B gz.2.1.2 (upQ.2 hEq.2)
  · exact C.see.trans D.B' D.roundingPullbackWeightIdeal _ D.roundedIdeal sWW sQs' sRI u' hu'B (upW.2 hEq.1) gz.2.1.1
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogRegularCenterRoundedIdeal
