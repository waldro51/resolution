module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.GluedModel
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety

@[expose] public section

section ModelControlsIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasTaylorFamily_congr {K : Type u} [Field K] [Algebra k K] {π π' : IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : HasTaylorFamily π R P ↔ HasTaylorFamily π' R P := by
  unfold HasTaylorFamily
  rw [h]

theorem powIdeal_zero {K : Type u} [Field K] [Algebra k K] (I : IdealSheaf k K) : powIdeal I 0 = fun (R : Subalgebra k K) => (R : Set K) := by
  funext R
  ext x
  simp only [powIdeal, pow_zero, Submodule.one_eq_range, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem modelControlsIdealAt_iff_isDominatedAt_of_isLocalization (L : CommutativeAlgebraHypotheses k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {s : IdealSheaf k A.K} {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' s) {w : A.Point} (hw : w ∈ F'.tube F'.X) {I I' : IdealSheaf k A.K}
    (hc : ∀ R, IsCenterOnBlowup F' I' w R ↔ IsCenterOnBlowup A.F I w R) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) :
    ModelControlsIdealAt F' I' (pullback A.space J) w ↔ A.IsDominatedAt I J w := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := LF A s F' c' hl
  have key : ∀ R, IsCenterOnBlowup F' I' w R → (HasTaylorFamily (pullback F'.X F'.π) R (fun _ τ => ∀ f ∈ pullback F'.X (pullback A.space J) R,
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f) ≤ idealNorm F'.X (pullback A.space J) w) ↔
      HasTaylorFamily A.boundaryIdeal R (fun _ τ => ∀ f ∈ pullback A.space J R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f) ≤ A.idealNorm J w)) := by
    intro R hR
    obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hR.1
    obtain ⟨e1, e2⟩ := h4 R (L.valuation_point.cen_loc hR.2) ⟨z, hz, hd⟩
    rw [e2 J, ((h6 J hJ).2.2 w hw).1]
    exact hasTaylorFamily_congr e1 _
  constructor
  · rintro ⟨R, h1, h2, h3⟩
    exact ⟨R, ((hc R).1 ⟨h1, h2⟩).1, h2, (key R ⟨h1, h2⟩).1 h3⟩
  · rintro ⟨R, h1, h2, h3⟩
    have hR := (hc R).2 ⟨h1, h2⟩
    exact ⟨R, hR.1, h2, (key R hR).2 h3⟩

theorem isCenterOnModel_congr_of_isCenterOnModel (C : OrderCalculus k) {K : Type u} [Field K] [Algebra k K] {j j' : ℕ} {F₁ : TorusVarietyWithBoundary k K j} {F₂ : TorusVarietyWithBoundary k K j'}
    {s₁ s₂ : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (h₁ : F₁.IsAdmissibleIdeal F₁.X s₁) (hw₁ : w ∈ F₁.tube F₁.X)
    (h₂ : F₂.IsAdmissibleIdeal F₂.X s₂) (hw₂ : w ∈ F₂.tube F₂.X) (c₁ : IsCenterOnBlowup F₁ s₁ w R) (c₂ : IsCenterOnBlowup F₂ s₂ w R) :
    ∀ R', IsCenterOnBlowup F₁ s₁ w R' ↔ IsCenterOnBlowup F₂ s₂ w R' := fun R' =>
  ⟨fun h => (C.cn.ex h₁ hw₁).unique c₁ h ▸ c₂, fun h => (C.cn.ex h₂ hw₂).unique c₂ h ▸ c₁⟩

theorem isPrincipalAt_pullback_of_mem_normalizedBlowup (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R} (hR : R ∈ normalizedBlowup A.space s) :
    IsPrincipalAt (pullback A.space s) R :=
  (L.normalizedBlowup.var A.F.var hs.1).2.2.1 R hR

theorem exists_isLogRegular_isPrincipalAt_of_isDominatedAt (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {A : LocalizedFrame k} {I₀ E e s₁ : IdealSheaf k A.K} (h₀ : A.IsStable I₀) (hE : A.IsStable E)
    (he : A.IsStable e) (h₁ : A.IsStable s₁) (hr : IsLogRefinement A.F I₀ s₁)
    (hst : ∀ w ∈ A.F.tube A.space, A.IsDominatedAt I₀ (mulIdeal E e) w → IsPrincipalAtCenter A.F s₁ (mulIdeal E e) w) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (sE : A.IsDominatedAt I₀ E w) (se : A.IsDominatedAt I₀ e w) :
    ∃ R, IsCenterOnBlowup A.F (mulIdeal s₁ e) w R ∧ IsCenterOnBlowup A.F s₁ w R ∧ IsLogRegular A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space E) R ∧
      IsPrincipalAt (pullback A.space e) R ∧ A.IsEquivalentAt I₀ s₁ w := by
  have st := (C.see.st A).2.2
  have h₂ := (st s₁ e h₁ he).1
  have hg : A.IsDominatedAt I₀ (mulIdeal E e) w := ((C.see.ops A I₀ E e h₀.1 hE.1 he.1 w hw).1).2 ⟨sE, se⟩
  obtain ⟨R₁, c₁, p₁⟩ := hst w hw hg
  obtain ⟨pE, pe⟩ := (C.cn.pr_mul h₁.1 hE.1 he.1 c₁.1).1 p₁
  have ps₁ := isPrincipalAt_pullback_of_mem_normalizedBlowup L h₁.1 c₁.1
  have ps₂ : IsPrincipalAt (pullback A.space (mulIdeal s₁ e)) R₁ := (C.cn.pr_mul h₁.1 h₁.1 he.1 c₁.1).2 ⟨ps₁, pe⟩
  obtain ⟨R₂, c₂, -⟩ := C.cn.ex h₂.1 hw
  have q₂ := isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 c₂.1
  have q₁ : IsPrincipalAt (pullback A.space s₁) R₂ := ((C.cn.pr_mul h₂.1 h₁.1 he.1 c₂.1).1 q₂).1
  have d₁ : Dominates R₂ R₁ := (C.cn.dom h₁.1 h₂.1 hw c₁ c₂).2 q₁
  have d₂ : Dominates R₁ R₂ := (C.cn.dom h₂.1 h₁.1 hw c₂ c₁).2 ps₂
  obtain rfl : R₁ = R₂ := le_antisymm d₁.1 d₂.1
  obtain ⟨R₀, c₀, g₀⟩ := ((C.see.ops A I₀ E E h₀.1 hE.1 hE.1 w hw).2.2.2.2.1) sE
  have lb := ((hr w hw R₀ R₁ c₀ c₁).2 g₀)
  obtain ⟨g₁, eq, -⟩ := C.lb.good A.pp h₀.1 h₁.1 hw c₀ c₁ g₀ lb
  exact ⟨R₁, c₂, c₁, g₁, pE, pe, eq⟩

theorem idealNorm_powMulBoundaryPow (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {a : IdealSheaf k A.K} (ha : IsCoherentIdeal A.space a) {w : A.Point} (hw : w ∈ A.F.normalizedTube) (N U : ℕ) :
    A.idealNorm (powMulBoundaryPow A.F a N U) w = A.idealNorm a w ^ N * Real.exp (-1) ^ U := by
  have ce := hw.1.2.2
  have o := L.idls.ops ha A.F.idl
  have o' := L.idls.ops A.F.idl A.F.idl
  rw [LocalizedFrame.idealNorm, powMulBoundaryPow, (L.valuation_point.norm_ops A.F.var (o.2.2.1 N) (o'.2.2.1 U) ce).1,
    (L.valuation_point.norm_ops A.F.var ha ha ce).2.2.1 N, (L.valuation_point.norm_ops A.F.var A.F.idl A.F.idl ce).2.2.1 U, hw.2]

theorem pow_mul_exp_lt_of_le_mul {X₁ α β : ℝ} {N U U' : ℕ} (hb : 0 < β) (ha : 0 ≤ α) (hX : 0 < X₁)
    (n₁ : X₁ ^ N * Real.exp (-1) ^ U' ≤ Real.exp (-1) ^ U * Real.exp (-1)) (h : α ≤ X₁ * β) :
    α ^ N * Real.exp (-1) ^ U' < β ^ N * Real.exp (-1) ^ U := by
  have e1 : Real.exp (-1) < 1 := by
    have h0 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    simpa using h0
  have p1 : α ^ N ≤ X₁ ^ N * β ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha h N
  have q : 0 < β ^ N := pow_pos hb N
  have r : 0 < Real.exp (-1) ^ U := pow_pos (Real.exp_pos _) U
  calc α ^ N * Real.exp (-1) ^ U' ≤ X₁ ^ N * β ^ N * Real.exp (-1) ^ U' :=
        mul_le_mul_of_nonneg_right p1 (pow_nonneg (Real.exp_pos _).le _)
    _ = β ^ N * (X₁ ^ N * Real.exp (-1) ^ U') := by ring
    _ ≤ β ^ N * (Real.exp (-1) ^ U * Real.exp (-1)) := mul_le_mul_of_nonneg_left n₁ q.le
    _ < β ^ N * Real.exp (-1) ^ U := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_right (mul_pos q r) e1

theorem lt_mul_of_pow_mul_exp_lt {y α β : ℝ} {N U U' : ℕ} (hb : 0 < β) (hy : 0 < y)
    (n₂ : Real.exp (-1) ^ U ≤ y ^ N * Real.exp (-1) ^ U' * Real.exp (-1))
    (h : α ^ N * Real.exp (-1) ^ U' < β ^ N * Real.exp (-1) ^ U) : α < y * β := by
  have e1 : Real.exp (-1) < 1 := by
    have h0 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    simpa using h0
  have q : 0 < β ^ N := pow_pos hb N
  have r : 0 < Real.exp (-1) ^ U' := pow_pos (Real.exp_pos _) U'
  have hlt : α ^ N * Real.exp (-1) ^ U' < (y * β) ^ N * Real.exp (-1) ^ U' := by
    calc α ^ N * Real.exp (-1) ^ U' < β ^ N * Real.exp (-1) ^ U := h
      _ ≤ β ^ N * (y ^ N * Real.exp (-1) ^ U' * Real.exp (-1)) := mul_le_mul_of_nonneg_left n₂ q.le
      _ ≤ β ^ N * (y ^ N * Real.exp (-1) ^ U' * 1) := by
          gcongr
      _ = (y * β) ^ N * Real.exp (-1) ^ U' := by ring
  exact lt_of_pow_lt_pow_left₀ N (mul_pos hy hb).le (lt_of_mul_lt_mul_right hlt r.le)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

end ModelControlsIdeal

section LocalizingOpen

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem log_sub_log_le_iff_le_exp_mul {α β t : ℝ} (ha : 0 < α) (hb : 0 < β) : Real.log α - Real.log β ≤ t ↔ α ≤ Real.exp t * β := by
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp ha, Real.exp_add, Real.exp_log hb]

theorem idealNorm_pos (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    0 < A.idealNorm J w := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  exact (C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses hJ).2.1

theorem isDominatedAt_powIdeal (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (ha : A.F.IsAdmissibleIdeal A.space a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) (n : ℕ) : A.IsDominatedAt s (powIdeal a n) w := by
  have o := C.see.ops A s a a hs ha ha w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [powIdeal_zero]
    exact o.2.2.2.1.2 (o.2.2.2.2.1 h)
  · exact (o.2.2.1 n hn).2 h

theorem isDominatedAt_powMulBoundaryPow (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) (N U : ℕ) : A.IsDominatedAt s (powMulBoundaryPow A.F a N U) w := by
  have st := C.see.st A
  have hπ := st.2.1
  have gd := (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h
  have sπ := ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 gd).2
  exact ((C.see.ops A s _ _ hs.1 ((st.2.2 a a ha ha).2.2 N).1 ((st.2.2 _ _ hπ hπ).2.2 U).1 w hw).1).2
    ⟨isDominatedAt_powIdeal C hs.1 ha.1 hw h N, isDominatedAt_powIdeal C hs.1 hπ.1 hw sπ U⟩

def localizingOpen (A : LocalizedFrame k) (s₂ E a' b' : IdealSheaf k A.K) : BirationalSpace k A.K :=
  {R ∈ normalizedBlowup A.space s₂ | pullback A.space b' R ⊆ pullback A.space a' R} ∪
    ({R ∈ normalizedBlowup A.space s₂ | IsLogRegular A.boundaryIdeal R} ∩ {R ∈ normalizedBlowup A.space s₂ | IsPrincipalAt (pullback A.space E) R})

theorem mem_tube_singleton {A : LocalizedFrame k} {w : A.Point} (hw : w ∈ A.F.tube A.space) {R} (c : w.HasCenterOn R) : w ∈ A.F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, c⟩

theorem exists_mem_localizingOpen_isCenterOnModel (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {A : LocalizedFrame k} {J a b I₀ s₁ : IdealSheaf k A.K} {x : ℝ} {N U U' : ℕ}
    (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b) (h₀ : A.IsStable I₀) (h₁ : A.IsStable s₁) (hr : IsLogRefinement A.F I₀ s₁)
    (hst : ∀ w ∈ A.F.tube A.space, A.IsDominatedAt I₀ (mulIdeal (mulIdeal J (mulIdeal a b)) (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) w →
      IsPrincipalAtCenter A.F s₁ (mulIdeal (mulIdeal J (mulIdeal a b)) (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) w)
    (n₂ : Real.exp (-1) ^ U ≤ Real.exp x ^ N * Real.exp (-1) ^ U' * Real.exp (-1))
    {w : A.Point} (hw : w ∈ A.F.normalizedTube) (hyp : A.logIdealNorm a w - A.logIdealNorm b w ≤ x → A.IsDominatedAt I₀ J w ∧ A.IsDominatedAt I₀ a w ∧ A.IsDominatedAt I₀ b w) :
    ∃ R ∈ localizingOpen A (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) (mulIdeal J (mulIdeal a b)) (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U),
      IsCenterOnBlowup A.F (mulIdeal s₁ (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) w R := by
  have st := (C.see.st A).2.2
  have ha' := isStableIdeal_powMulBoundaryPow L.localResolutionHypotheses A.c ha N U'
  have hb' := isStableIdeal_powMulBoundaryPow L.localResolutionHypotheses A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  have h₂ := (st _ _ h₁ he).1
  obtain ⟨R₂, c₂, -⟩ := C.cn.ex h₂.1 hw.1
  have pe : IsPrincipalAt (pullback A.space (addIdeal (powMulBoundaryPow A.F a N U') (powMulBoundaryPow A.F b N U))) R₂ :=
    ((C.cn.pr_mul h₂.1 h₁.1 he.1 c₂.1).1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 c₂.1)).2
  by_cases hc : A.idealNorm (powMulBoundaryPow A.F b N U) w ≤ A.idealNorm (powMulBoundaryPow A.F a N U') w
  · refine ⟨R₂, Or.inl ⟨c₂.1, ?_⟩, c₂⟩
    exact (C.cn.level h₂.1 ha'.1 hb'.1 c₂.1 pe (mem_tube_singleton hw.1 c₂.2)).2 hc
  · replace hc := not_le.1 hc
    rw [idealNorm_powMulBoundaryPow L ha.1.1 hw, idealNorm_powMulBoundaryPow L hb.1.1 hw] at hc
    have pa := idealNorm_pos L ha.1 hw.1
    have pb := idealNorm_pos L hb.1 hw.1
    have lt := lt_mul_of_pow_mul_exp_lt pb (Real.exp_pos x) n₂ hc
    obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 lt.le)
    have o := C.see.ops A I₀
    have sE : A.IsDominatedAt I₀ (mulIdeal J (mulIdeal a b)) w :=
      ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
    have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (isDominatedAt_powMulBoundaryPow C h₀ ha hw.1 sa N U') (isDominatedAt_powMulBoundaryPow C h₀ hb hw.1 sb N U)
    obtain ⟨R, c, -, g, pE, -, -⟩ := exists_isLogRegular_isPrincipalAt_of_isDominatedAt L C h₀ hE he h₁ hr hst hw.1 sE se
    exact ⟨R, Or.inr ⟨⟨c.1, g⟩, ⟨c.1, pE⟩⟩, c⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

end LocalizingOpen

section ModelControlsUnitIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem modelControlsIdealAt_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s' J : IdealSheaf k K} {w : SeminormPoint k K}
    (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : ModelControlsIdealAt F s J w ↔ ModelControlsIdealAt F s' J w := by
  constructor
  · rintro ⟨R, a1, a2, a3⟩
    exact ⟨R, ((h R).1 ⟨a1, a2⟩).1, a2, a3⟩
  · rintro ⟨R, a1, a2, a3⟩
    exact ⟨R, ((h R).2 ⟨a1, a2⟩).1, a2, a3⟩

theorem isCenterOnModel_one_of_hasCenter (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {w : SeminormPoint k K}
    {R : Subalgebra k K} (hR : R ∈ F.X) (c : w.HasCenterOn R) : IsCenterOnBlowup F (fun R => (R : Set K)) w R :=
  ⟨(L.normalizedBlowup.of_princ F.var (isAdmissibleIdeal_top (F := F)).1 hR).2 ⟨1, (spanIn_one R).symm⟩, c⟩

theorem modelControlsIdealAt_one_of_isPrincipalAt (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {s : IdealSheaf k A.K}
    {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X} (hl : IsLocalization A.F F' A.c c' s) (pp : BoundaryIdealPrincipal F') {w : A.Point}
    (hw : w ∈ F'.tube F'.X) {R} (hR : R ∈ F'.X) (c : w.HasCenterOn R) (g : IsLogRegular A.boundaryIdeal R) {J : IdealSheaf k A.K}
    (hJ : A.F.IsAdmissibleIdeal A.space J) (p : IsPrincipalAt (pullback A.space J) R) : ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space J) w := by
  obtain ⟨-, -, -, h4, -, h6, -⟩ := LF A s F' c' hl
  obtain ⟨e1, e2⟩ := h4 R (L.valuation_point.cen_loc c) ⟨R, hR, le_rfl, subset_rfl⟩
  have co := isCenterOnModel_one_of_hasCenter L hR c
  refine C.cn.pr_see pp (isAdmissibleIdeal_top (F := F')) (h6 J hJ).1 hw ⟨R, co, ?_⟩ ⟨R, co, ?_⟩
  · unfold IsLogRegular
    rw [e1]
    exact g
  · unfold IsPrincipalAt
    rw [e2 J]
    exact p

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl

end ModelControlsUnitIdeal
