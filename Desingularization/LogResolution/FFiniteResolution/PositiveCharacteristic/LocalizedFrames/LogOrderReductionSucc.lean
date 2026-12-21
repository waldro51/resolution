module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundMember
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules

@[expose] public section

section RoundFrame

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem mem_tube_space_of_subset_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} {V : BirationalSpace k K}
    (hV : V ⊆ normalizedBlowup F.X s) {w : GlobalPresentations.SeminormPoint k K} (hw : w ∈ F.tube V) : w ∈ F.tube F.X := by
  obtain ⟨h1, h2, R, hR, hc⟩ := hw
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hV hR
  exact ⟨h1, h2, R0, hR0, Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates hc hd⟩

theorem isCenterOnModel_iff_of_isCenterOnModel (Cc : OrderCalculus k) (A : LocalizedFrame k) {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {R : Subalgebra k A.K} (h1 : IsCenterOnBlowup A.F s w R) (h2 : IsCenterOnBlowup A.F s' w R) :
    ∀ R', IsCenterOnBlowup A.F s w R' ↔ IsCenterOnBlowup A.F s' w R' := by
  intro R'
  constructor
  · intro h
    rwa [(Cc.cn.ex hs.1 hw).unique h h1]
  · intro h
    rwa [(Cc.cn.ex hs'.1 hw).unique h h2]

abbrev RoundMember.roundFrame {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf k A.K}
    (M : RoundMember A B i T N ν I a b) : LocalizedFrame k :=
  { K := B.K, j := B.j, F := M.C, c := M.c₁, pp := M.round.pp }

section
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k) (h7 : RoundSameCenterOfSameRadius k)
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf k A.K}
include L Fm Cc h4 h7

theorem roundMember_exists_common_center (M0 Ml : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) (hI : A.IsStable I) (ha : A.IsStable a)
    (hb : A.IsStable b) {s10 s1l : IdealSheaf k A.K} (h10 : A.IsStable s10) (h1l : A.IsStable s1l) (l0 : IsLogRefinement A.F M0.s s10)
    (ll : IsLogRefinement A.F Ml.s s1l)
    (star : ∀ w ∈ A.F.tube A.space, A.IsEquivalentAt s1l s10 w → ∃ R, IsCenterOnBlowup A.F Ml.s₂ w R ∧ IsCenterOnBlowup A.F M0.s₂ w R)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hOl : A.IsDominatedAt Ml.s a w ∧ A.IsDominatedAt Ml.s b w ∧ maxDerivNorm A.F Ml.s I (ν + 1) w = ballSup A.F Ml.s I 1 w)
    (heq : A.IsEquivalentAt Ml.s M0.s w) :
    (A.IsDominatedAt M0.s a w ∧ A.IsDominatedAt M0.s b w ∧ maxDerivNorm A.F M0.s I (ν + 1) w = ballSup A.F M0.s I 1 w) ∧
    gammaRadius A M0.s₂ I (ν + 1) w = gammaRadius A Ml.s₂ I (ν + 1) w ∧
    ∀ u ∈ B.F.tube B.space, IsRestriction i u w → u.v T = gammaRadius A Ml.s₂ I (ν + 1) w →
      ∃ z ∈ M0.C.X ∩ Ml.C.X, (∃ y ∈ M0.V ∩ Ml.V, Dominates z (y.map i)) ∧ u ∈ B.F.tube {z} := by
  have hO0 : A.IsDominatedAt M0.s a w ∧ A.IsDominatedAt M0.s b w ∧ maxDerivNorm A.F M0.s I (ν + 1) w = ballSup A.F M0.s I 1 w := by
    have ev := Cc.see.eqv A Ml.s M0.s I Ml.hs M0.hs hI.1 w hw.1 heq
    refine ⟨Cc.see.trans A _ _ _ M0.hs Ml.hs ha w hw.1 heq.2 hOl.1,
      Cc.see.trans A _ _ _ M0.hs Ml.hs hb w hw.1 heq.2 hOl.2.1, ?_⟩
    rw [ev.1 (ν + 1), ev.2 1 zero_le_one le_rfl]
    exact hOl.2.2
  obtain ⟨hV0, hg0, -, -, -⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm Cc h4 M0 hI ha hb hw hO0
  obtain ⟨hVl, hgl, -, -, -⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm Cc h4 Ml hI ha hb hw hOl
  have e0 := (isEquivalentAt_of_isLogRefinement Cc A M0.hs h10 l0 hw.1 hg0).1
  have el := (isEquivalentAt_of_isLogRefinement Cc A Ml.hs h1l ll hw.1 hgl).1
  have e1 : A.IsEquivalentAt s1l s10 w :=
    isEquivalentAt_trans Cc A h1l Ml.hs h10 hw.1 ⟨el.2, el.1⟩ (isEquivalentAt_trans Cc A Ml.hs M0.hs h10 hw.1 heq e0)
  obtain ⟨Y, hYl, hY0⟩ := star w hw.1 e1
  have ciff := isCenterOnModel_iff_of_isCenterOnModel Cc A M0.hs₂ Ml.hs₂ hw.1 hY0 hYl
  have hgam := gammaRadius_congr A I (ν + 1) ciff
  refine ⟨hO0, hgam, fun u hub hr hv => ?_⟩
  obtain ⟨-, hCt0, -⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm Cc h4 M0 hcube hI ha hb hw hO0 hub hr (hv.trans hgam.symm)
  obtain ⟨-, -, z, hz, hzc⟩ := hCt0
  have hzX : z ∈ roundSpace A B i T M0.s₂ M0.V M0.aG M0.bG M0.cG (ν + 1).factorial := by
    rw [← M0.round.X_eq]
    exact hz
  obtain ⟨-, ⟨y, hy, hd⟩, -⟩ := hzX
  have hyc : w.HasCenterOn y := hasCenter_of_isRestriction_of_dominates hr hzc hd
  have hyY : y = Y := (Cc.cn.ex M0.hs₂.1 hw.1).unique ⟨M0.rad.op.1 hy, hyc⟩ hY0
  obtain ⟨-, -, y', hy', hy'c⟩ := hVl
  have hy'Y : y' = Y := (Cc.cn.ex Ml.hs₂.1 hw.1).unique ⟨Ml.rad.op.1 hy', hy'c⟩ hYl
  rw [hyY] at hy hd
  rw [hy'Y] at hy'
  have hyV : Y ∈ M0.V ∩ Ml.V := ⟨hy, hy'⟩
  have hnorm : ∀ w' ∈ A.F.tube {Y}, A.idealNorm M0.aG w' * A.idealNorm Ml.bG w' = A.idealNorm Ml.aG w' * A.idealNorm M0.bG w' := by
    intro w' hw'
    obtain ⟨h1, h2, R, hR, hc⟩ := hw'
    rw [Set.mem_singleton_iff] at hR
    subst hR
    have t0 : w' ∈ A.F.tube M0.V := ⟨h1, h2, _, hy, hc⟩
    have tl : w' ∈ A.F.tube Ml.V := ⟨h1, h2, _, hy', hc⟩
    have tX := mem_tube_space_of_subset_normalizedBlowup M0.rad.op.1 t0
    have ci := isCenterOnModel_iff_of_isCenterOnModel Cc A M0.hs₂ Ml.hs₂ tX ⟨M0.rad.op.1 hy, hc⟩ ⟨Ml.rad.op.1 hy', hc⟩
    have g := gammaRadius_congr A I (ν + 1) ci
    have q0 := (M0.gam w' t0).2.1
    have ql := (Ml.gam w' tl).2.1
    rw [g] at q0
    rw [← q0, ← ql]
    ring
  have hz' := h7 A B i T N M0.s₂ M0.V _ M0.aG M0.bG M0.cG Ml.s₂ Ml.V _ Ml.aG Ml.bG Ml.cG _ _ hcube M0.rad Ml.rad
    Y hyV (M0.prV Y hy).2.1 (M0.prV Y hy).2.2.1 (Ml.prV Y hy').2.1 (Ml.prV Y hy').2.2.1 hnorm z
    (by rw [← M0.round.X_eq]; exact hz) hd
  refine ⟨z, ⟨hz, by rw [Ml.round.X_eq]; exact hz'⟩, ⟨Y, hyV, hd⟩, hub.1, hub.2.1, z, rfl, hzc⟩
end
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundFrame

section RoundMemberPrincipal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf k A.K}
include L Fm Cc h4

theorem isPrincipalAtCenter_frame_of_isExtension (M : RoundMember A B i T N ν I a b) {σ σ' : IdealSheaf k B.K} (hσ : M.c₁.IsStableIdeal M.C.X σ)
    (ext : IsExtension A B i T M.s₂ M.aG M.bG (mulIdeal I (powIdeal M.s M.d)) M.cG (ν + 1) M.C M.c₀ σ σ')
    {u : B.Point} (hCt : u ∈ M.C.tube M.C.X) {J' : IdealSheaf k B.K} (hJ : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.space J') z) :
    IsPrincipalAtCenter M.C σ (pullback B.space J') u := by
  obtain ⟨R, hR, -⟩ := Cc.cn.ex hσ.1 hCt
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hR.1
  have hloc := M.round.set.loc
  have LF := Fm.localizationProperties B _ M.C M.c₀ hloc
  have hRB := ((ext.2 u hCt).1 R).1 hR
  have hp := (LF.2.2.2.1 R (L.valuation_point.cen_loc hR.2) ⟨z, hz, hd⟩).2 J'
  obtain ⟨g, hg⟩ := Cc.cn.pr_up hloc.st.1 ext.1.1 (hloc.op.1 hz) hRB.1 hd (hJ z hz)
  exact ⟨R, hR, g, hp.trans hg⟩

theorem roundMember_isPrincipalAt_pullback_left (M : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) (ha : A.IsStable a) (hb : A.IsStable b) :
    (∀ z ∈ M.C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a)) z) ∧ M.c₁.IsStableIdeal M.C.X (pullback B.space (pullbackIdeal i A.space a)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  have hP : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a)) z :=
    RT.2.2.2.2.2.1 a ha.1 (fun y hy => ((Cc.cn.pr_mul M.hs₂.1 ha.1 hb.1 (M.rad.op.1 hy)).1 (M.prV y hy).1).1)
  exact ⟨hP, RT.2.2.2.1 _ (CF.2.2.2.1 a ha) hP⟩

theorem roundMember_isPrincipalAt_pullback_right (M : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) (ha : A.IsStable a) (hb : A.IsStable b) :
    (∀ z ∈ M.C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space b)) z) ∧ M.c₁.IsStableIdeal M.C.X (pullback B.space (pullbackIdeal i A.space b)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  have hP : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space b)) z :=
    RT.2.2.2.2.2.1 b hb.1 (fun y hy => ((Cc.cn.pr_mul M.hs₂.1 ha.1 hb.1 (M.rad.op.1 hy)).1 (M.prV y hy).1).2)
  exact ⟨hP, RT.2.2.2.1 _ (CF.2.2.2.1 b hb) hP⟩

variable (h7 : RoundSameCenterOfSameRadius k)
include h7

theorem roundMember_isEquivalentAt_extendedIdeal_of_le (M0 Ml : RoundMember A B i T N ν I a b) (hcube : IsCubeOneVariable A B i T N) (hI : A.IsStable I) (ha : A.IsStable a)
    (hb : A.IsStable b) {s10 s1l : IdealSheaf k A.K} (h10 : A.IsStable s10) (h1l : A.IsStable s1l) (l0 : IsLogRefinement A.F M0.s s10)
    (ll : IsLogRefinement A.F Ml.s s1l)
    (star : ∀ w ∈ A.F.tube A.space, A.IsEquivalentAt s1l s10 w → ∃ R, IsCenterOnBlowup A.F Ml.s₂ w R ∧ IsCenterOnBlowup A.F M0.s₂ w R)
    (erp0 : ∀ u ∈ M0.C.normalizedTube, M0.roundFrame.IsDominatedAt M0.σ M0.roundFrame.oneIdeal u)
    {τ τ' : IdealSheaf k B.K} (hτ : Ml.c₁.IsStableIdeal Ml.C.X τ)
    (extτ : IsExtension A B i T Ml.s₂ Ml.aG Ml.bG (mulIdeal I (powIdeal Ml.s Ml.d)) Ml.cG (ν + 1) Ml.C Ml.c₀ τ τ')
    (agree : ∀ z ∈ M0.C.X ∩ Ml.C.X, (∃ y ∈ M0.V ∩ Ml.V, Dominates z (y.map i)) → ∀ u ∈ B.F.tube {z},
      ∀ R, IsCenterOnBlowup Ml.C τ u R ↔ IsCenterOnBlowup M0.C M0.σ u R)
    {x'' x : ℝ} (hxx : x'' ≤ x)
    (erpl : ∀ u ∈ Ml.C.normalizedTube, (Ml.roundFrame.logIdealNorm (pullback B.space (pullbackIdeal i A.space a)) u - Ml.roundFrame.logIdealNorm (pullback B.space (pullbackIdeal i A.space b)) u ≤ x →
      Ml.roundFrame.IsDominatedAt τ Ml.roundFrame.oneIdeal u ∧ Ml.roundFrame.IsDominatedAt τ (pullback B.space (pullbackIdeal i A.space a)) u ∧ Ml.roundFrame.IsDominatedAt τ (pullback B.space (pullbackIdeal i A.space b)) u) →
      Ml.roundFrame.IsDominatedAt Ml.σ Ml.roundFrame.oneIdeal u ∧
      (Ml.roundFrame.logIdealNorm (pullback B.space (pullbackIdeal i A.space a)) u - Ml.roundFrame.logIdealNorm (pullback B.space (pullbackIdeal i A.space b)) u ≤ x'' → Ml.roundFrame.IsEquivalentAt Ml.σ τ u))
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hOl : A.IsDominatedAt Ml.s a w ∧ A.IsDominatedAt Ml.s b w ∧ maxDerivNorm A.F Ml.s I (ν + 1) w = ballSup A.F Ml.s I 1 w)
    (hyp : A.logIdealNorm a w - A.logIdealNorm b w ≤ x → A.IsEquivalentAt Ml.s M0.s w)
    {u : B.Point} (hub : u ∈ B.F.tube B.space) (hr : IsRestriction i u w) (hv : u.v T = gammaRadius A Ml.s₂ I (ν + 1) w) :
    IsLogRegularAtCenter Ml.C Ml.σ u ∧ (A.logIdealNorm a w - A.logIdealNorm b w ≤ x'' →
      (A.IsDominatedAt M0.s a w ∧ A.IsDominatedAt M0.s b w ∧ maxDerivNorm A.F M0.s I (ν + 1) w = ballSup A.F M0.s I 1 w) ∧
      u.v T = gammaRadius A M0.s₂ I (ν + 1) w ∧ IsLogRegularAtCenter M0.C M0.σ u ∧ B.IsEquivalentAt Ml.σ' M0.σ' u) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N Ml.s₂ Ml.V _ Ml.aG Ml.bG Ml.cG _ _ Ml.C Ml.c₀ Ml.c₁ Ml.round
  have seeOne : ∀ (M : RoundMember A B i T N ν I a b) (σ : IdealSheaf k B.K), M.c₁.IsStableIdeal M.C.X σ → u ∈ M.C.tube M.C.X →
      (M.roundFrame.IsDominatedAt σ M.roundFrame.oneIdeal u ↔ IsLogRegularAtCenter M.C σ u) := fun M σ hσ hu =>
    (Cc.see.ops M.roundFrame σ M.roundFrame.oneIdeal M.roundFrame.oneIdeal hσ.1 (Cc.see.st M.roundFrame).1.1 (Cc.see.st M.roundFrame).1.1 u hu).2.2.2.1
  obtain ⟨-, hCtl, hCLl, -, -⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm Cc h4 Ml hcube hI ha hb hw hOl hub hr hv
  obtain ⟨w', -, hr', -, hJ, -⟩ := CF.2.2.2.2.2.2.1 u hub
  obtain rfl := isRestriction_unique hr' hr
  have nA : idealNorm Ml.C.X (pullback B.space (pullbackIdeal i A.space a)) u = A.idealNorm a w' :=
    (RT.2.2.2.2.1 _ (CF.2.2.2.1 a ha).1 u hCtl).trans (hJ a ha.1.1)
  have nB : idealNorm Ml.C.X (pullback B.space (pullbackIdeal i A.space b)) u = A.idealNorm b w' :=
    (RT.2.2.2.2.1 _ (CF.2.2.2.1 b hb).1 u hCtl).trans (hJ b hb.1.1)
  have psi : Ml.roundFrame.logIdealNorm (pullback B.space (pullbackIdeal i A.space a)) u - Ml.roundFrame.logIdealNorm (pullback B.space (pullbackIdeal i A.space b)) u = A.logIdealNorm a w' - A.logIdealNorm b w' := by
    show Real.log (idealNorm Ml.C.X _ u) - Real.log (idealNorm Ml.C.X _ u) = _
    rw [nA, nB]
  obtain ⟨hPa, hSa⟩ := roundMember_isPrincipalAt_pullback_left L Fm Cc h4 Ml hcube ha hb
  obtain ⟨hPb, hSb⟩ := roundMember_isPrincipalAt_pullback_right L Fm Cc h4 Ml hcube ha hb
  have key : A.logIdealNorm a w' - A.logIdealNorm b w' ≤ x →
      (A.IsDominatedAt M0.s a w' ∧ A.IsDominatedAt M0.s b w' ∧ maxDerivNorm A.F M0.s I (ν + 1) w' = ballSup A.F M0.s I 1 w') ∧
      u.v T = gammaRadius A M0.s₂ I (ν + 1) w' ∧ IsLogRegularAtCenter M0.C M0.σ u ∧ IsLogRegularAtCenter Ml.C τ u ∧ IsLogRegularAtCenter B.F τ' u ∧
      (∀ R, IsCenterOnBlowup B.F τ' u R ↔ IsCenterOnBlowup B.F M0.σ' u R) ∧
      Ml.roundFrame.IsDominatedAt τ (pullback B.space (pullbackIdeal i A.space a)) u ∧ Ml.roundFrame.IsDominatedAt τ (pullback B.space (pullbackIdeal i A.space b)) u := by
    intro hle
    obtain ⟨hO0, hgam, hz⟩ := roundMember_exists_common_center L Fm Cc h4 h7 M0 Ml hcube hI ha hb h10 h1l l0 ll star hw hOl (hyp hle)
    have hv0 := hv.trans hgam.symm
    obtain ⟨-, hCt0, hCL0, -⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm Cc h4 M0 hcube hI ha hb hw hO0 hub hr hv0
    have hg0 : IsLogRegularAtCenter M0.C M0.σ u := (seeOne M0 M0.σ M0.hσ hCt0).1 (erp0 u hCL0)
    obtain ⟨z, hzX, hzy, hzt⟩ := hz u hub hr hv
    have cτ := agree z hzX hzy u hzt
    have E0 := M0.ext.2 u hCt0
    have Eτ := extτ.2 u hCtl
    have cB : ∀ R, IsCenterOnBlowup B.F τ' u R ↔ IsCenterOnBlowup B.F M0.σ' u R := fun R => ((Eτ.1 R).symm.trans (cτ R)).trans (E0.1 R)
    have gτ' : IsLogRegularAtCenter B.F τ' u := (isLogRegularAtCenter_congr cB).2 (E0.2.1.1 hg0)
    have gτ : IsLogRegularAtCenter Ml.C τ u := Eτ.2.1.2 gτ'
    exact ⟨hO0, hv0, hg0, gτ, gτ', cB,
      Cc.cn.pr_see Ml.round.pp hτ.1 hSa.1 hCtl gτ (isPrincipalAtCenter_frame_of_isExtension L Fm Cc h4 Ml hτ extτ hCtl hPa),
      Cc.cn.pr_see Ml.round.pp hτ.1 hSb.1 hCtl gτ (isPrincipalAtCenter_frame_of_isExtension L Fm Cc h4 Ml hτ extτ hCtl hPb)⟩
  have hgl : IsLogRegularAtCenter Ml.C Ml.σ u := by
    by_cases hle : A.logIdealNorm a w' - A.logIdealNorm b w' ≤ x
    · obtain ⟨-, -, -, gτ, -, -, pa, pb⟩ := key hle
      exact (seeOne Ml Ml.σ Ml.hσ hCtl).1 (erpl u hCLl (fun _ => ⟨(seeOne Ml τ hτ hCtl).2 gτ, pa, pb⟩)).1
    · exact (seeOne Ml Ml.σ Ml.hσ hCtl).1 (erpl u hCLl (fun h => absurd (by rw [← psi]; exact h) hle)).1
  refine ⟨hgl, fun hle => ?_⟩
  obtain ⟨hO0, hv0, hg0, gτ, gτ', cB, pa, pb⟩ := key (hle.trans hxx)
  have hq := (erpl u hCLl (fun _ => ⟨(seeOne Ml τ hτ hCtl).2 gτ, pa, pb⟩)).2 (by rw [psi]; exact hle)
  have El := Ml.ext.2 u hCtl
  have Eτ := extτ.2 u hCtl
  have e1 : B.IsEquivalentAt Ml.σ' τ' u := El.2.2.1 τ (isStableIdeal_of_appendsBallFamily Ml.round.app hτ) hq τ' extτ.1 Eτ.1
  have e2 : B.IsEquivalentAt τ' M0.σ' u := isEquivalentAt_of_isCenterOnModel_iff Cc B extτ.1 M0.ext.1 hub cB gτ'
  exact ⟨hO0, hv0, hg0, isEquivalentAt_trans Cc B Ml.ext.1 extτ.1 M0.ext.1 hub e1 e2⟩
end
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundMemberPrincipal

section RoundStablePullback

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStableIdeal_pullback_of_isRound (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    {s V H aG bG cG M e C c₀ c₁} (hcube : IsCubeOneVariable A B i T N)
    (round : IsBallRound A B i T N s V H aG bG cG M e C c₀ c₁) (hs : A.IsStable s) {a b : IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) (prV : ∀ y ∈ V, IsPrincipalAt (pullback A.space (mulIdeal a b)) y) :
    c₁.IsStableIdeal C.X (pullback B.space (pullbackIdeal i A.space a)) ∧ c₁.IsStableIdeal C.X (pullback B.space (pullbackIdeal i A.space b)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N s V H aG bG cG M e C c₀ c₁ round
  have hPa : ∀ z ∈ C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a)) z :=
    RT.2.2.2.2.2.1 a ha.1 (fun y hy => ((Cc.cn.pr_mul hs.1 ha.1 hb.1 (round.rad.op.1 hy)).1 (prV y hy)).1)
  have hPb : ∀ z ∈ C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space b)) z :=
    RT.2.2.2.2.2.1 b hb.1 (fun y hy => ((Cc.cn.pr_mul hs.1 ha.1 hb.1 (round.rad.op.1 hy)).1 (prV y hy)).2)
  exact ⟨RT.2.2.2.1 _ (CF.2.2.2.1 a ha) hPa, RT.2.2.2.1 _ (CF.2.2.2.1 b hb) hPb⟩

theorem exp_neg_one_pow_le_of_isRadiusFunction (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} {V : BirationalSpace k A.K} {H aG bG cG : IdealSheaf k A.K} {M e : ℕ}
    (hbG : A.IsStable bG) (rad : IsRadiusFunction A s V H aG bG cG M e) (G : A.Point → ℝ)
    (hg : ∀ w ∈ A.F.tube V, 0 < G w ∧ G w ^ M * A.idealNorm bG w = A.idealNorm aG w) {M₀ : ℕ}
    (hM₀ : ∀ w ∈ A.F.normalizedTube, Real.exp (-1) ^ M₀ ≤ A.idealNorm aG w) {N : ℕ} (hN : M₀ ≤ N) :
    ∀ w ∈ A.F.normalizedTube, w ∈ A.F.tube V → Real.exp (-1) ^ N ≤ G w := by
  intro w hw hV
  obtain ⟨g0, geq⟩ := hg w hV
  have g1 := (rad.num w hV _ g0.le geq).1
  have hX : w ∈ A.F.tube A.space := hw.1
  have h := le_of_pow_mul_eq_of_le rad.pos g0.le g1 (idealNorm_nonneg L A hbG hX) (idealNorm_le_one L A hbG hX) geq (hM₀ w hw)
  have e1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  exact (pow_le_pow_of_le_one (Real.exp_pos _).le e1 hN).trans h
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end RoundStablePullback

section LogOrderReductionSucc

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PointwiseLogOrderReductionSucc
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem pointwiseLogOrderReductionSucc_of_rounds_and_slices (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h1 : PointwiseRelativeSeeingOfUniform k) (h2 : ExistsSimultaneousSlices k) (h3 : ExistsRoundCodimDrop k)
    (h4 : RoundTubeProperties k) (h5 : RoundOnCube k) (h6 : RoundCentersAgreeOnOverlap k) (h7 : RoundSameCenterOfSameRadius k) (h8 : ExistsGammaRadius k)
    (h9 : ExistsCubeOneVariable k) : PointwiseLogOrderReductionSucc k := by
  intro A m ν hcod hlow IH n a b I s₀ s x' x ha hb hI hs₀ hs hx
  dsimp only
  have stA := C.see.st A
  have hp : A.IsStable (mulIdeal a b) := (stA.2.2 a b ha hb).1
  obtain ⟨aG₀, bG₀, cG₀, E₀, d₀, hE₀, hG₀⟩ := h8 A s₀ I (mulIdeal a b) (ν + 1) hs₀ hI hp (by omega)
  choose aG bG cG E d hE hG using fun l => h8 A (s l) I (mulIdeal a b) (ν + 1) (hs l) hI hp (by omega)
  obtain ⟨s1₀, hs1₀, hl1₀, hpr1₀⟩ := C.see.step A s₀ E₀ hs₀ hE₀
  choose s1 hs1 hl1 hpr1 using fun l => C.see.step A (s l) (E l) (hs l) (hE l)
  obtain ⟨s2₀, s2, hs2₀, hl2₀, hst⟩ := C.see.characterDegree A n s1₀ s1 hs1₀ hs1
  choose hs2 hl2 hstar using hst
  have lr₀ := isLogRefinement_trans C A hs₀ hs1₀ hs2₀ hl1₀ hl2₀
  have lrl := fun l => isLogRefinement_trans C A (hs l) (hs1 l) (hs2 l) (hl1 l) (hl2 l)
  obtain ⟨V₀, rad₀, prV₀, tubeV₀, gam₀⟩ :=
    hG₀ s2₀ hs2₀ lr₀ (fun w hw h => isPrincipalAtCenter_of_isLogRefinement C A hs1₀ hs2₀ hl2₀ hw (hpr1₀ w hw h))
  choose V radl prVl tubeVl gaml using fun l =>
    hG l (s2 l) (hs2 l) (lrl l) (fun w hw h => isPrincipalAtCenter_of_isLogRefinement C A (hs1 l) (hs2 l) (hl2 l) hw (hpr1 l w hw h))
  obtain ⟨M0₀, hM0₀⟩ := exists_exp_neg_one_pow_le_idealNorm L C A rad₀.st.2.2.1
  choose M0 hM0 using fun l => exists_exp_neg_one_pow_le_idealNorm L C A (radl l).st.2.2.1
  set N := M0₀ + ∑ l, M0 l + 1 with hNdef
  have hN0 : M0₀ ≤ N := by omega
  have hNl : ∀ l, M0 l ≤ N := fun l => by
    have := Finset.single_le_sum (f := M0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega
  obtain ⟨B, i, T, hcube⟩ := h9 A N (by omega)
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨C₀, c0₀, c1₀, round₀, cod₀⟩ := h3 A B i T N s2₀ V₀ _ aG₀ bG₀ cG₀ _ _ m hcube rad₀ hcod
  choose Cl c0l c1l roundl codl using fun l =>
    h3 A B i T N (s2 l) (V l) _ (aG l) (bG l) (cG l) _ _ m hcube (radl l) hcod
  have nEq : ∀ {s' V' H' a' b' c' M' e'} (Cx : TorusVarietyWithBoundary k B.K B.j) (cx cx' : PresentationChain Cx Cx.X)
      (rd : IsBallRound A B i T N s' V' H' a' b' c' M' e' Cx cx' cx),
      ({ K := B.K, j := B.j, F := Cx, c := cx, pp := rd.pp } : LocalizedFrame k).effectiveDim = A.effectiveDim := by
    intro s' V' H' a' b' c' M' e' Cx cx cx' rd
    have RT := h4 A B i T N s' V' H' a' b' c' M' e' Cx cx' cx rd
    simp only [LocalizedFrame.effectiveDim]; rw [RT.1]; exact CF.1
  obtain ⟨σ0, hσ0, herp0⟩ := h1 { K := B.K, j := B.j, F := C₀, c := c1₀, pp := round₀.pp } m cod₀
    (fun B' hn hc => hlow B' m (hn.trans (nEq C₀ c1₀ c0₀ round₀)) rfl hc)
    (fun R => (R : Set B.K)) (fun R => (R : Set B.K)) (fun R => (R : Set B.K)) (fun R => (R : Set B.K)) (-2) (-1)
    (C.see.st _).1 (C.see.st _).1 (C.see.st _).1 (C.see.st _).1 (by norm_num)
  have erp0 : ∀ u ∈ C₀.normalizedTube, ModelControlsIdealAt C₀ σ0 (fun R => (R : Set B.K)) u := fun u hu =>
    (herp0 u hu (fun h => by rw [sub_self] at h; norm_num at h)).1
  obtain ⟨σ0', ext0⟩ := h5 A B i T N s2₀ V₀ _ aG₀ bG₀ cG₀ _ _ C₀ c0₀ c1₀ round₀ σ0 hσ0
  choose τ hτ agree using fun l => h6 A B i T N s2₀ V₀ C₀ c0₀ _ c1₀ (s2 l) (V l) (Cl l) (c0l l) _ (c1l l)
    round₀.set round₀.app (roundl l).set (roundl l).app rad₀.top (radl l).top σ0 hσ0
  set x'' := (x' + x) / 2 with hx''
  have hx1 : x' < x'' := by rw [hx'']; linarith
  have hx2 : x'' < x := by rw [hx'']; linarith
  choose σl hσl herpl using fun l => h1 { K := B.K, j := B.j, F := Cl l, c := c1l l, pp := (roundl l).pp } m (codl l)
    (fun B' hn hc => hlow B' m (hn.trans (nEq (Cl l) (c1l l) (c0l l) (roundl l))) rfl hc)
    (fun R => (R : Set B.K)) (pullback B.space (pullbackIdeal i A.space a)) (pullback B.space (pullbackIdeal i A.space b)) (τ l) x'' x
    (C.see.st _).1 (isStableIdeal_pullback_of_isRound Fm C h4 hcube (roundl l) (hs2 l) ha hb (fun y hy => (prVl l y hy).1)).1
    (isStableIdeal_pullback_of_isRound Fm C h4 hcube (roundl l) (hs2 l) ha hb (fun y hy => (prVl l y hy).1)).2 (hτ l) hx2
  choose σl' extl using fun l => h5 A B i T N (s2 l) (V l) _ (aG l) (bG l) (cG l) _ _ (Cl l) (c0l l) (c1l l)
    (roundl l) (σl l) (hσl l)
  choose τ' extτ using fun l => h5 A B i T N (s2 l) (V l) _ (aG l) (bG l) (cG l) _ _ (Cl l) (c0l l) (c1l l)
    (roundl l) (τ l) (hτ l)
  let M0 : RoundMember A B i T N ν I a b :=
    { s := s₀, s₂ := s2₀, aG := aG₀, bG := bG₀, cG := cG₀, d := d₀, V := V₀,
      C := C₀, c₀ := c0₀, c₁ := c1₀, σ := σ0, σ' := σ0', hs := hs₀, hs₂ := hs2₀, lref := lr₀, rad := rad₀,
      prV := prV₀, tubeV := tubeV₀, gam := gam₀,
      hN := exp_neg_one_pow_le_of_isRadiusFunction L A rad₀.st.2.2.2.1 rad₀ _ (fun w hw => ⟨(gam₀ w hw).1, (gam₀ w hw).2.1⟩) hM0₀ hN0,
      round := round₀, hσ := hσ0, ext := ext0 }
  let Ml : Fin n → RoundMember A B i T N ν I a b := fun l =>
    { s := s l, s₂ := s2 l, aG := aG l, bG := bG l, cG := cG l,
      d := d l, V := V l, C := Cl l, c₀ := c0l l, c₁ := c1l l, σ := σl l, σ' := σl' l, hs := hs l, hs₂ := hs2 l,
      lref := lrl l, rad := radl l, prV := prVl l, tubeV := tubeVl l, gam := gaml l,
      hN := exp_neg_one_pow_le_of_isRadiusFunction L A (radl l).st.2.2.2.1 (radl l) _ (fun w hw => ⟨(gaml l w hw).1, (gaml l w hw).2.1⟩) (hM0 l) (hNl l),
      round := roundl l, hσ := hσl l, ext := extl l }
  obtain ⟨tp₀, tp, htp₀, htp, hIH⟩ := IH B CF.1 (CF.2.2.1 _ hcod) n (pullbackIdeal i A.space a) (pullbackIdeal i A.space b) (pullbackIdeal i A.space I)
    σ0' σl' x' x'' (CF.2.2.2.1 a ha) (CF.2.2.2.1 b hb) (CF.2.2.2.1 I hI) ext0.1 (fun l => (extl l).1) hx1
  obtain ⟨r₀, r, hsl₀, hslr⟩ := h2 A B i T N ((ν + 1).factorial) n aG₀ bG₀ tp₀ aG bG tp hcube (Nat.factorial_pos _)
    rad₀.st.2.2.1 rad₀.st.2.2.2.1 htp₀ (fun l => ⟨(radl l).st.2.2.1, (radl l).st.2.2.2.1, htp l⟩)
  refine ⟨r₀, r, hsl₀.1, fun l => (hslr l).1.1, fun w hw => ⟨fun hO0 => ?_, fun l hOl hyp => ?_⟩⟩
  · obtain ⟨hV, -⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm C h4 M0 hI ha hb hw hO0
    obtain ⟨u, hub, hr, hv⟩ := roundMember_exists_isRestriction L Fm C h4 M0 hcube hw hV
    obtain ⟨hBL, hCt, hCL, -, H⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv
    have hg : IsLogRegularAtCenter C₀ σ0 u := (C.see.ops M0.roundFrame σ0 M0.roundFrame.oneIdeal M0.roundFrame.oneIdeal hσ0.1 (C.see.st M0.roundFrame).1.1
      (C.see.st M0.roundFrame).1.1 u hCt).2.2.2.1.1 (erp0 u hCL)
    obtain ⟨-, hsa, hsb, hord, -⟩ := H hg
    have hOut := (hIH u hBL).1 ⟨hsa, hsb, hord⟩
    exact (roundMember_isWallSeen_of_isSlice L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv hg htp₀ hOut hsl₀).2
  · obtain ⟨hV, -⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm C h4 (Ml l) hI ha hb hw hOl
    obtain ⟨u, hub, hr, hv⟩ := roundMember_exists_isRestriction L Fm C h4 (Ml l) hcube hw hV
    obtain ⟨hgl, heqv⟩ := roundMember_isEquivalentAt_extendedIdeal_of_le L Fm C h4 h7 M0 (Ml l) hcube hI ha hb hs1₀ (hs1 l) hl1₀ (hl1 l) (hstar l) erp0
      (hτ l) (extτ l) (agree l) hx2.le (herpl l) hw hOl hyp hub hr hv
    obtain ⟨hBL, -, -, -, H⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm C h4 (Ml l) hcube hI ha hb hw hOl hub hr hv
    obtain ⟨-, hsa, hsb, hord, -⟩ := H hgl
    have lgeq : B.logIdealNorm (pullbackIdeal i A.space a) u - B.logIdealNorm (pullbackIdeal i A.space b) u = A.logIdealNorm a w - A.logIdealNorm b w := by
      obtain ⟨w', -, hr', -, hJ, -⟩ := CF.2.2.2.2.2.2.1 u hub
      obtain rfl := isRestriction_unique hr' hr
      show Real.log (B.idealNorm _ u) - Real.log (B.idealNorm _ u) = _
      rw [hJ a ha.1.1, hJ b hb.1.1]
    have hIHl := (hIH u hBL).2 l ⟨hsa, hsb, hord⟩ (fun h => (heqv (by rw [← lgeq]; exact h)).2.2.2)
    obtain ⟨WSl, outl⟩ := roundMember_isWallSeen_of_isSlice L Fm C h4 (Ml l) hcube hI ha hb hw hOl hub hr hv hgl (htp l) hIHl.1 (hslr l).1
    refine ⟨outl, fun hle => ?_⟩
    obtain ⟨hO0, hv0, hg0, -⟩ := heqv (hle.trans hx1.le)
    obtain ⟨-, -, -, -, H0⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv0
    obtain ⟨-, hsa0, hsb0, hord0, -⟩ := H0 hg0
    have hOut0 := (hIH u hBL).1 ⟨hsa0, hsb0, hord0⟩
    obtain ⟨WS0, -⟩ := roundMember_isWallSeen_of_isSlice L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv0 hg0 htp₀ hOut0 hsl₀
    exact (hslr l).2 u w WS0 WSl (hIHl.2 (by rw [lgeq]; exact hle))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogOrderReductionSucc
