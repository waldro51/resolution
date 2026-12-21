module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ModelControlsUnitIdeal

@[expose] public section

section ModelControlsIdealNear

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem modelControlsIdealAt_near_of_isLocalization (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {J a b s₂ a' b' : IdealSheaf k A.K}
    (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b) (ha' : A.IsStable a') (hb' : A.IsStable b') (h₂ : A.IsStable s₂)
    (pe : ∀ R ∈ normalizedBlowup A.space s₂, IsPrincipalAt (pullback A.space (addIdeal a' b')) R) {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' s₂) (pp : BoundaryIdealPrincipal F') (hX : F'.X = localizingOpen A s₂ (mulIdeal J (mulIdeal a b)) a' b') {X₁ : ℝ}
    (lo : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ X₁ * A.idealNorm b w → A.idealNorm a' w < A.idealNorm b' w) :
    ∀ w ∈ F'.normalizedTube, idealNorm F'.X (pullback A.space a) w ≤ X₁ * idealNorm F'.X (pullback A.space b) w →
      IsEventuallyOnNormalizedTube F' (fun w' => ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space J) w' ∧
        ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space a) w' ∧ ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space b) w') w := by
  intro w hw hle
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A s₂ F' c' hl
  have st := (C.see.st A).2.2
  rw [lf3] at hw
  rw [((lf6 a ha.1).2.2 w hw.2).1, ((lf6 b hb.1).2.2 w hw.2).1] at hle
  have lt0 := lo w hw.1 hle
  letI := F'.normTopology
  have mod : F'.IsNormalizedBlowup F'.X := (L.model.self F').1
  have cont : ContinuousOn (fun u => idealNorm F'.X (pullback A.space b') u - idealNorm F'.X (pullback A.space a') u) F'.normalizedTube :=
    (L.tubeTopology.cont mod (lf6 b' hb'.1).1.1).sub (L.tubeTopology.cont mod (lf6 a' ha'.1).1.1)
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 cont (Set.Ioi 0) isOpen_Ioi
  have key : ∀ w' ∈ u ∩ F'.normalizedTube, A.idealNorm a' w' < A.idealNorm b' w' ∧ w' ∈ F'.tube F'.X := by
    intro w' h'
    rw [← hu'] at h'
    obtain ⟨h1, h2⟩ := h'
    rw [lf3] at h2
    simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos] at h1
    rw [((lf6 b' hb'.1).2.2 w' h2.2).1, ((lf6 a' ha'.1).2.2 w' h2.2).1] at h1
    exact ⟨h1, h2.2⟩
  refine ⟨u, hu, ?_, ?_⟩
  · have : w ∈ (fun u => idealNorm F'.X (pullback A.space b') u - idealNorm F'.X (pullback A.space a') u) ⁻¹' Set.Ioi 0 ∩ F'.normalizedTube := by
      refine ⟨?_, lf3 ▸ hw⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos]
      rw [((lf6 b' hb'.1).2.2 w hw.2).1, ((lf6 a' ha'.1).2.2 w hw.2).1]
      exact lt0
    rw [hu'] at this
    exact this.1
  · intro w' h'
    obtain ⟨lt', t⟩ := key w' h'
    obtain ⟨R, hR, c⟩ := t.2.2
    have hRV : R ∈ localizingOpen A s₂ (mulIdeal J (mulIdeal a b)) a' b' := hX ▸ hR
    have hRn : R ∈ normalizedBlowup A.space s₂ := by
      rcases hRV with h | h
      exacts [h.1, h.1.1]
    have tA : w' ∈ A.F.tube A.space := lf2 t
    rcases hRV with h | ⟨⟨-, g⟩, ⟨-, pE⟩⟩
    · exfalso
      have := (C.cn.level h₂.1 ha'.1 hb'.1 hRn (pe R hRn) (mem_tube_singleton tA c)).1 h.2
      linarith
    · obtain ⟨pJ, pab⟩ := (C.cn.pr_mul h₂.1 hJ.1 (st _ _ ha hb).1.1 hRn).1 pE
      obtain ⟨pa, pb⟩ := (C.cn.pr_mul h₂.1 ha.1 hb.1 hRn).1 pab
      exact ⟨modelControlsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g hJ.1 pJ, modelControlsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g ha.1 pa,
        modelControlsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g hb.1 pb⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

end ModelControlsIdealNear

section MutualSeeing

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isEquivalentAt_of_seeEachOther (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {I₀ s₁ e I I' : IdealSheaf k A.K} {d : ℕ}
    (h₀ : A.IsStable I₀) (h₁ : A.IsStable s₁) (he : A.IsStable e) (hI : A.IsStable I) {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' (mulIdeal s₁ e)) (pp : BoundaryIdealPrincipal F') (hI' : c'.IsStableIdeal F'.X I')
    (hext : ∀ w ∈ F'.tube F'.X, A.idealNorm I w = A.idealNorm (mulIdeal s₁ e) w ^ d * idealNorm F'.X I' w ∧
      ∀ R, IsCenterOnBlowup F' I' w R ↔ IsCenterOnBlowup A.F I w R)
    {w : A.Point} (hw : w ∈ F'.normalizedTube) {R : Subalgebra k A.K} (c₂ : IsCenterOnBlowup A.F (mulIdeal s₁ e) w R) (c₁ : IsCenterOnBlowup A.F s₁ w R)
    (g : IsLogRegular A.boundaryIdeal R) (hR : R ∈ F'.X) (eq₀ : A.IsEquivalentAt I₀ s₁ w) (se : A.IsDominatedAt I₀ e w)
    (peq : SeeEachOther F' I' (fun R => (R : Set A.K)) w) : A.IsEquivalentAt I I₀ w := by
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A _ F' c' hl
  have h₂ := ((C.see.st A).2.2 s₁ e h₁ he).1
  have hw' := hw
  rw [lf3] at hw
  have hwT := hw.2
  have hwA : w ∈ A.F.tube A.space := hw.1.1
  let B : LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩
  have cOne : ∀ R', IsCenterOnBlowup F' (fun R => (R : Set A.K)) w R' ↔ IsCenterOnBlowup A.F (mulIdeal s₁ e) w R' :=
    isCenterOnModel_congr_of_isCenterOnModel C (isAdmissibleIdeal_top (F := F')) hwT h₂.1 hwA (isCenterOnModel_one_of_hasCenter L hR c₂.2) c₂
  have gd2 : IsLogRegularAtCenter A.F (mulIdeal s₁ e) w := ⟨R, c₂, g⟩
  have s22 : A.IsDominatedAt (mulIdeal s₁ e) (mulIdeal s₁ e) w :=
    ((C.see.ops A _ _ _ h₂.1 h₂.1 h₂.1 w hwA).2.2.2.2.2 gd2).1
  have q2 := lf6 _ h₂.1
  have qI := lf6 _ hI.1
  have t1 : ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space (mulIdeal s₁ e)) w :=
    (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L LF hl hwT cOne h₂.1).2 s22
  have sB := C.see.st B
  have t2 : ModelControlsIdealAt F' I' (pullback A.space (mulIdeal s₁ e)) w :=
    C.see.trans B I' B.oneIdeal (pullback A.space (mulIdeal s₁ e)) hI' sB.1 (q2.2.1 h₂) w hwT peq.1 t1
  have t3 : A.IsDominatedAt I (mulIdeal s₁ e) w := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L LF hl hwT (hext w hwT).2 h₂.1).1 t2
  have gdB : IsLogRegularAtCenter F' (fun R => (R : Set A.K)) w :=
    (C.see.ops B B.oneIdeal (pullback A.space (mulIdeal s₁ e)) (pullback A.space (mulIdeal s₁ e)) (isAdmissibleIdeal_top (F := F')) q2.1 q2.1 w
      hwT).2.2.2.2.1 t1
  obtain ⟨η, hη, hg⟩ := C.see.gauss B B.oneIdeal (isAdmissibleIdeal_top (F := F')) w hw' gdB
  have ηT : η ∈ F'.tube F'.X := by
    have : η ∈ F'.normalizedTube := hη
    rw [lf3] at this
    exact this.2
  have n1 : idealNorm F'.X (pullback A.space (mulIdeal s₁ e)) η = idealNorm F'.X (pullback A.space (mulIdeal s₁ e)) w :=
    (hg _ q2.1).1 t1
  have n2 : idealNorm F'.X I' η = idealNorm F'.X I' w := (hg I' hI'.1).1 peq.2
  have t4 : ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space I) w := by
    refine (hg _ qI.1).2 ?_
    show idealNorm F'.X (pullback A.space I) η = idealNorm F'.X (pullback A.space I) w
    rw [(qI.2.2 η ηT).1, (qI.2.2 w hwT).1, (hext η ηT).1, (hext w hwT).1, n2, ← (q2.2.2 η ηT).1,
      ← (q2.2.2 w hwT).1, n1]
  have t5 : A.IsDominatedAt (mulIdeal s₁ e) I w := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L LF hl hwT cOne hI.1).1 t4
  have c12 : ∀ R', IsCenterOnBlowup A.F s₁ w R' ↔ IsCenterOnBlowup A.F (mulIdeal s₁ e) w R' := isCenterOnModel_congr_of_isCenterOnModel C h₁.1 hwA h₂.1 hwA c₁ c₂
  have t6 : A.IsDominatedAt (mulIdeal s₁ e) I₀ w := (modelControlsIdealAt_congr c12).1 eq₀.2
  have t7 : A.IsDominatedAt I₀ (mulIdeal s₁ e) w := ((C.see.ops A I₀ s₁ e h₀.1 h₁.1 he.1 w hwA).1).2 ⟨eq₀.1, se⟩
  exact ⟨C.see.trans A I _ I₀ hI h₂ h₀ w hwA t3 t6, C.see.trans A I₀ _ I h₀ h₂ hI w hwA t7 t5⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

end MutualSeeing

section PointwiseRelativeSeeing

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl in
theorem pointwiseRelativeSeeingOfUniform_of_familyProperties (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) : PointwiseRelativeSeeingOfUniform k := by
  intro A m hcod hER J a b I₀ x' x hJ ha hb h₀ hx
  have st := (C.see.st A).2.2
  have hX1 : Real.exp x' < Real.exp ((x' + x) / 2) := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨N, U, U', n₁, n₂⟩ :=
    exists_pow_mul_exp_neg_one_pow_between (Real.exp_pos ((x' + x) / 2)) (Real.exp_lt_exp.2 (show (x' + x) / 2 < x by linarith))
  have ha' := isStableIdeal_powMulBoundaryPow L.localResolutionHypotheses A.c ha N U'
  have hb' := isStableIdeal_powMulBoundaryPow L.localResolutionHypotheses A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  obtain ⟨s₁, h₁, hr, hst⟩ := C.see.step A I₀ _ h₀ (st _ _ hE he).1
  have h₂ := (st _ _ h₁ he).1
  have pe : ∀ R ∈ normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))),
      IsPrincipalAt (pullback A.space (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) R :=
    fun R hR => ((C.cn.pr_mul h₂.1 h₁.1 he.1 hR).1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 hR)).2
  have lo : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ Real.exp ((x' + x) / 2) * A.idealNorm b w →
      A.idealNorm (powMulBoundaryPow A.F a N U') w < A.idealNorm (powMulBoundaryPow A.F b N U) w := fun w hw h => by
    rw [idealNorm_powMulBoundaryPow L ha.1.1 hw, idealNorm_powMulBoundaryPow L hb.1.1 hw]
    exact pow_mul_exp_lt_of_le_mul (idealNorm_pos L hb.1 hw.1) (idealNorm_pos L ha.1 hw.1).le (Real.exp_pos _) n₁ h
  obtain ⟨o1, i1, t1⟩ := C.cn.opens h₂.1 ha'.1 hb'.1
    {R ∈ normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) |
      pullback A.space (powMulBoundaryPow A.F b N U) R ⊆ pullback A.space (powMulBoundaryPow A.F a N U') R} (by simp)
  obtain ⟨oG, iG, -⟩ := C.cn.opens h₂.1 hE.1 hE.1
    {R ∈ normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) | IsLogRegular (pullback A.space A.F.π) R} (by simp)
  obtain ⟨oP, iP, -⟩ := C.cn.opens h₂.1 hE.1 hE.1
    {R ∈ normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) |
      IsPrincipalAt (pullback A.space (mulIdeal J (mulIdeal a b))) R} (by simp)
  obtain ⟨⟨o2, i2⟩, -⟩ := C.cn.inter h₂.1 oG iG oP iP
  obtain ⟨-, oV, iV⟩ := C.cn.inter h₂.1 o1 i1 o2 i2
  obtain ⟨F', c', hX, hl, pp⟩ := Fm.locEx A _ (localizingOpen A (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U)))
    (mulIdeal J (mulIdeal a b)) (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U)) h₂ oV ⟨⊤, Or.inl t1⟩ iV
  obtain ⟨lf1, -, lf3, -, lf5, lf6, lf7⟩ := Fm.localizationProperties A _ F' c' hl
  let B : LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩
  have hn : B.effectiveDim = A.effectiveDim := by
    show F'.G.effectiveDimension.toNat = A.F.G.effectiveDimension.toNat
    rw [hl.G_eq]
  have hcB : B.HasCodimLE m := lf5 m hcod
  have eru : CubeVariables.ResolutionPredicates.ExtendsModelFromRegion F' c' := hER B hn hcB
  obtain ⟨I', hI', seeAll, near⟩ := eru (pullback A.space J) (pullback A.space a) (pullback A.space b) (fun R => (R : Set A.K))
    (Real.exp x') (Real.exp ((x' + x) / 2)) ((lf6 J hJ.1).2.1 hJ) ((lf6 a ha.1).2.1 ha) ((lf6 b hb.1).2.1 hb)
    (C.see.st B).1 (Real.exp_pos _) hX1 (modelControlsIdealAt_near_of_isLocalization L C Fm.localizationProperties hJ ha hb ha' hb' h₂ pe hl pp hX lo)
  obtain ⟨I, d, hI, hext⟩ := lf7 I' hI'
  refine ⟨I, hI, fun w hw hyp => ?_⟩
  obtain ⟨R, hRV, cR⟩ := exists_mem_localizingOpen_isCenterOnModel L C hJ ha hb h₀ h₁ hr hst n₂ hw hyp
  have hwT : w ∈ F'.tube F'.X := lf1 ▸ ⟨hw.1.1, hw.1.2.1, R, hX ▸ hRV, cR.2⟩
  have hwL : w ∈ F'.normalizedTube := lf3 ▸ ⟨hw, hwT⟩
  refine ⟨(modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl hwT (hext w hwT).2 hJ.1).1 (seeAll w hwL), fun hle => ?_⟩
  have pa := idealNorm_pos L ha.1 hw.1
  have pb := idealNorm_pos L hb.1 hw.1
  have hle' := (log_sub_log_le_iff_le_exp_mul pa pb).1 hle
  obtain ⟨Nn, -, hwN, hall⟩ := near w hwL (by
    rw [((lf6 a ha.1).2.2 w hwT).1, ((lf6 b hb.1).2.2 w hwT).1]; exact hle')
  have peq := hall w ⟨hwN, hwL⟩
  have lt0 := lo w hw (hle'.trans (mul_le_mul_of_nonneg_right hX1.le pb.le))
  rw [idealNorm_powMulBoundaryPow L ha.1.1 hw, idealNorm_powMulBoundaryPow L hb.1.1 hw] at lt0
  obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 (lt_mul_of_pow_mul_exp_lt pb (Real.exp_pos x) n₂ lt0).le)
  have o := C.see.ops A I₀
  have sE : A.IsDominatedAt I₀ (mulIdeal J (mulIdeal a b)) w :=
    ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
  have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (isDominatedAt_powMulBoundaryPow C h₀ ha hw.1 sa N U') (isDominatedAt_powMulBoundaryPow C h₀ hb hw.1 sb N U)
  obtain ⟨R₁, c₂, c₁, g, -, -, eq₀⟩ := exists_isLogRegular_isPrincipalAt_of_isDominatedAt L C h₀ hE he h₁ hr hst hw.1 sE se
  have hR₁ : R₁ ∈ F'.X := by
    rw [← (C.cn.ex h₂.1 hw.1).unique cR c₂, hX]; exact hRV
  exact isEquivalentAt_of_seeEachOther L C Fm.localizationProperties h₀ h₁ he hI hl pp hI' hext hwL c₂ c₁ g hR₁ eq₀ se peq

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end PointwiseRelativeSeeing
