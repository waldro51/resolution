module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CommonOpenOfLogBlowups
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.GluedModel

@[expose] public section

section LogRefinementCommonCenter

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace MonomialProductLists
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isPrincipalAt_of_mem_normalizedBlowup (H : LocalResolutionHypotheses k) {s R} (hs : F.IsAdmissibleIdeal F.X s) (h : R ∈ normalizedBlowup F.X s) : IsPrincipalAt (pullback F.X s) R :=
  (H.nv K j F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R h

theorem dominates_trans {R S T : Subalgebra k K} (h : Dominates S R) (h' : Dominates T S) : Dominates T R :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem eq_of_isCenterOnModel_of_isPrincipalAt (Cf : CenterAndPrincipalityProperties k) {s s' : IdealSheaf k K} {w R S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (h : IsCenterOnBlowup F s w R) (h' : IsCenterOnBlowup F s' w S) (p : IsPrincipalAt (pullback F.X s) S)
    (p' : IsPrincipalAt (pullback F.X s') R) : R = S :=
  le_antisymm ((Cf.dom hs hs' hw h h').2 p).1 ((Cf.dom hs' hs hw h' h).2 p').1

variable {w : SeminormPoint k K} {R₀ : Subalgebra k K}
theorem isPrincipalSubmodule_of_isPrincipalAt (C : HasUniqueCenter F w R₀) {S} (c : w.HasCenterOn S) (h : R₀ ≤ S) {J} (p : IsPrincipalAt (pullback F.X J) S) :
    IsPrincipalSubmodule S (span S (J R₀)) := by
  obtain ⟨g, e⟩ := p
  rw [C.pullback_eq_span c h] at e
  exact ⟨g, SetLike.coe_injective e⟩

theorem isPrincipalAt_of_isPrincipalSubmodule (C : HasUniqueCenter F w R₀) {S} (c : w.HasCenterOn S) (h : R₀ ≤ S) {J} (p : IsPrincipalSubmodule S (span S (J R₀))) :
    IsPrincipalAt (pullback F.X J) S := by
  obtain ⟨g, e⟩ := p
  exact ⟨g, by rw [C.pullback_eq_span c h, e]; rfl⟩

theorem isLogBlowupPoint_of_isMonomialSubmodule (Lb : LogBlowupProperties k) (C : HasUniqueCenter F w R₀) {s s' R S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (h : IsCenterOnBlowup F s w R) (h' : IsCenterOnBlowup F s' w S) (d : Dominates S R)
    (m : IsMonomialSubmodule (pullback F.X F.π) R (span R (s' R₀))) : IsLogBlowupPoint (pullback F.X F.π) R S := by
  obtain ⟨T, hT, e⟩ := m
  refine Lb.mono hs hs' C.tube h h' d hT ?_
  rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup h), e]
  show integralClosureIdeal R ((span R T : Submodule R K) : Set K) = integralClosureIdeal R T
  simp only [integralClosureIdeal, Submodule.span_eq]

theorem maxDerivNorm_eq_of_isCenterOnModel (Cf : CenterAndPrincipalityProperties k) {s s' : IdealSheaf k K} {S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (h : IsCenterOnBlowup F s w S) (h' : IsCenterOnBlowup F s' w S) (J : IdealSheaf k K) (n : ℕ) :
    maxDerivNorm F s J n w = maxDerivNorm F s' J n w := by
  unfold maxDerivNorm; congr 1; ext t
  constructor
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs hw).unique hR h; exact ⟨R, h', p⟩
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs' hw).unique hR h'; exact ⟨R, h, p⟩

theorem ballSup_eq_of_isCenterOnModel (Cf : CenterAndPrincipalityProperties k) {s s' : IdealSheaf k K} {S} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (h : IsCenterOnBlowup F s w S) (h' : IsCenterOnBlowup F s' w S) (J : IdealSheaf k K) (r : ℝ) :
    ballSup F s J r w = ballSup F s' J r w := by
  unfold ballSup; congr 1; ext t
  constructor
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs hw).unique hR h; exact ⟨R, h', p⟩
  · rintro ⟨R, hR, p⟩; obtain rfl := (Cf.ex hs' hw).unique hR h'; exact ⟨R, h, p⟩

theorem isMonomialSubmodule_span_of_isCenterOnModel (H : LocalResolutionHypotheses k) (hπ : BoundaryIdealPrincipal F) (C : HasUniqueCenter F w R₀) {s R} (hs : F.IsAdmissibleIdeal F.X s) (h : IsCenterOnBlowup F s w R) :
    IsMonomialSubmodule (pullback F.X F.π) R (span R (s R₀)) :=
  C.isMonomialSubmodule_of_isPrincipalSubmodule hπ hs h.2 (C.le_of_isCenterInBlowup h) (C.isPrincipalSubmodule_of_isCenterInBlowup H hs h)

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

def mulList (s₀ : IdealSheaf k K) : List (IdealSheaf k K) → IdealSheaf k K
  | [] => s₀
  | b :: l => mulIdeal (mulList s₀ l) b

theorem isStableIdeal_mulList (H : LocalResolutionHypotheses k) (c : PresentationChain F F.X) {s₀} (h₀ : c.IsStableIdeal F.X s₀) :
    ∀ l : List (IdealSheaf k K), (∀ b ∈ l, c.IsStableIdeal F.X b) → c.IsStableIdeal F.X (mulList s₀ l)
  | [], _ => h₀
  | b :: l, h => ((H.so _ _ F c).2 _ _ (isStableIdeal_mulList H c h₀ l fun b' hb' => h b' (by simp [hb']))
      (h b (by simp))).2.1

theorem isPrincipalAt_of_isPrincipalAt_mulList (H : LocalResolutionHypotheses k) (Cf : CenterAndPrincipalityProperties k) (c : PresentationChain F F.X) {s₀ m T} (hm : F.IsAdmissibleIdeal F.X m)
    (hT : T ∈ normalizedBlowup F.X m) (h₀ : c.IsStableIdeal F.X s₀) :
    ∀ l : List (IdealSheaf k K), (∀ b ∈ l, c.IsStableIdeal F.X b) → IsPrincipalAt (pullback F.X (mulList s₀ l)) T →
      IsPrincipalAt (pullback F.X s₀) T ∧ ∀ b ∈ l, IsPrincipalAt (pullback F.X b) T
  | [], _, p => ⟨p, fun _ h => by simp at h⟩
  | b :: l, h, p => by
    have hl : ∀ b' ∈ l, c.IsStableIdeal F.X b' := fun b' hb' => h b' (by simp [hb'])
    have q := (Cf.pr_mul hm (isStableIdeal_mulList H c h₀ l hl).1 (h b (by simp)).1 hT).1 p
    have ih := isPrincipalAt_of_isPrincipalAt_mulList H Cf c hm hT h₀ l hl q.1
    refine ⟨ih.1, fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact q.2
    · exact ih.2 b' hb'

theorem isMonomialSubmodule_span_mulList {R₀ R : Subalgebra k K} (hR : R₀ ≤ R) {s₀}
    (m₀ : IsMonomialSubmodule (pullback F.X F.π) R (span R (s₀ R₀))) :
    ∀ l : List (IdealSheaf k K), (∀ b ∈ l, IsMonomialSubmodule (pullback F.X F.π) R (span R (b R₀))) →
      IsMonomialSubmodule (pullback F.X F.π) R (span R (mulList s₀ l R₀))
  | [], _ => m₀
  | b :: l, h => by
    show IsMonomialSubmodule _ R (span R (mulIdeal (mulList s₀ l) b R₀))
    rw [span_mulIdeal hR]
    exact (isMonomialSubmodule_span_mulList hR m₀ l fun b' hb' => h b' (by simp [hb'])).mul (h b (by simp))
end
end MonomialProductLists
open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.MonomialProductLists

theorem exists_isLogRefinement_isPrincipalAtCenter (L : CommutativeAlgebraHypotheses k) (_D : LogOrderNumericalProperties k) (Cf : CenterAndPrincipalityProperties k) (Lb : LogBlowupProperties k) :
    ∀ (A : LocalizedFrame k) s J, A.IsStable s → A.IsStable J → ∃ s', A.IsStable s' ∧ IsLogRefinement A.F s s' ∧
      ∀ w ∈ A.F.tube A.space, A.IsDominatedAt s J w → IsPrincipalAtCenter A.F s' J w := by
  intro A s J hs hJ
  have H := L.localResolutionHypotheses
  obtain ⟨I', V, hI', -, -, st⟩ := CubeVariables.ResolutionPredicates.exists_logBlowup_stable H A.pp A.c hs hJ
  have hs' := ((H.so _ _ A.F A.c).2 s I' hs hI').2.1
  refine ⟨mulIdeal s I', hs', fun w hw R S h h' => ?_, fun w hw see => ?_⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
    have p := (Cf.pr_mul hs'.1 hs.1 hI'.1 h'.1).1 (isPrincipalAt_of_mem_normalizedBlowup H hs'.1 h'.1)
    have d : Dominates S R := (Cf.dom hs.1 hs'.1 hw h h').2 p.1
    refine ⟨d, fun g => isLogBlowupPoint_of_isMonomialSubmodule Lb C hs.1 hs'.1 h h' d ?_⟩
    obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw hI'.1
    rw [span_mulIdeal (C.le_of_isCenterInBlowup h)]
    exact (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C hs.1 h).mul (st.isMonomialSubmodule H A.pp C hs.1 h g c₁)
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
    obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs.1
    obtain ⟨S, c, -⟩ := existsUnique_isCenterInBlowup H hw hs'.1
    obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw hI'.1
    have p := (Cf.pr_mul hs'.1 hs.1 hI'.1 c.1).1 (isPrincipalAt_of_mem_normalizedBlowup H hs'.1 c.1)
    have le : S₁ ≤ S := ((Cf.dom hI'.1 hs'.1 hw c₁ c).2 p.2).1
    exact ⟨S, c, isPrincipalAt_of_isPrincipalSubmodule C c.2 (C.le_of_isCenterInBlowup c) ((st.isPrincipalSubmodule H C hs.1 hJ.1 r c₁ see).of_le le)⟩

theorem isDominatedAt_trans (L : CommutativeAlgebraHypotheses k) (_D : LogOrderNumericalProperties k) (_Cf : CenterAndPrincipalityProperties k) (_Lb : LogBlowupProperties k) :
    ∀ (A : LocalizedFrame k) t s J, A.IsStable t → A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, A.IsDominatedAt t s w → A.IsDominatedAt s J w →
      A.IsDominatedAt t J w := by
  intro A t s J ht hs hJ w hw h1 h2
  have H := L.localResolutionHypotheses
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
  obtain ⟨s₁, V₁, hs₁, -, -, st₁⟩ := CubeVariables.ResolutionPredicates.exists_logBlowup_stable H A.pp A.c hs hJ
  obtain ⟨t₁, V₂, ht₁, -, -, u₁⟩ := CubeVariables.ResolutionPredicates.exists_logBlowup_stable H A.pp A.c ht hs
  obtain ⟨t₂, V₃, ht₂, -, -, u₂⟩ := CubeVariables.ResolutionPredicates.exists_logBlowup_stable H A.pp A.c ht hs₁
  obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs.1
  obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw hs₁.1
  have e1 := CubeVariables.ResolutionPredicates.modelControlsIdealAt_trans H A.pp u₁ C ht.1 hs.1 ht₁.1 hs₁.1 h1 r
    (st₁.isMonomialSubmodule H A.pp C hs.1 r (C.isLogRegular_of_modelControlsIdealAt H hs.1 r h2) c₁)
  exact CubeVariables.ResolutionPredicates.modelControlsIdealAt_trans H A.pp u₂ C ht.1 hs₁.1 ht₂.1 hJ.1 e1 c₁
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 c₁.2 (C.le_of_isCenterInBlowup c₁) (st₁.isPrincipalSubmodule H C hs.1 hJ.1 r c₁ h2))

theorem maxDerivNorm_ballSup_eq_of_isEquivalentAt (L : CommutativeAlgebraHypotheses k) (_D : LogOrderNumericalProperties k) (Cf : CenterAndPrincipalityProperties k) (Lb : LogBlowupProperties k) :
    ∀ (A : LocalizedFrame k) s s' J, A.IsStable s → A.IsStable s' → A.F.IsAdmissibleIdeal A.space J → ∀ w ∈ A.F.tube A.space, A.IsEquivalentAt s s' w →
      (∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w := by
  intro A s s' J hs hs' hJ w hw e
  have H := L.localResolutionHypotheses
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
  obtain ⟨B₁, B₂, A₁, A₂, V₁, V₂, b₁, b₂, t₁, t₂, -, -, -, -, y⟩ := exists_logBlowups_centers_eq H A.pp A.c hs hs'
  obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs.1
  obtain ⟨R', r', -⟩ := existsUnique_isCenterInBlowup H hw hs'.1
  obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw b₁.1
  obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H hw b₂.1
  obtain rfl := y w hw e S₁ S₂ c₁ c₂
  have g := C.isLogRegular_of_modelControlsIdealAt H hs.1 r e.1
  have g' := C.isLogRegular_of_modelControlsIdealAt H hs'.1 r' e.2
  have l₁ := isLogBlowupPoint_of_isMonomialSubmodule Lb C hs.1 b₁.1 r c₁ (dominates_of_le r.2 c₁.2 (t₁ w R₀ C R S₁ r g c₁).2.1) (t₁.isMonomialSubmodule H A.pp C hs.1 r g c₁)
  have l₂ := isLogBlowupPoint_of_isMonomialSubmodule Lb C hs'.1 b₂.1 r' c₂ (dominates_of_le r'.2 c₂.2 (t₂ w R₀ C R' S₁ r' g' c₂).2.1)
    (t₂.isMonomialSubmodule H A.pp C hs'.1 r' g' c₂)
  have G₁ := (Lb.good A.pp hs.1 b₁.1 hw r c₁ g l₁).2.2 J hJ
  have G₂ := (Lb.good A.pp hs'.1 b₂.1 hw r' c₂ g' l₂).2.2 J hJ
  refine ⟨fun n => ?_, fun x h0 h1 => ?_⟩
  · rw [← G₂.1 n, ← G₁.1 n, maxDerivNorm_eq_of_isCenterOnModel Cf b₂.1 b₁.1 hw c₂ c₁]
  · rw [← G₂.2 x h0 h1, ← G₁.2 x h0 h1, ballSup_eq_of_isCenterOnModel Cf b₂.1 b₁.1 hw c₂ c₁]

theorem exists_isLogRefinement_common_center (L : CommutativeAlgebraHypotheses k) (_D : LogOrderNumericalProperties k) (Cf : CenterAndPrincipalityProperties k) (Lb : LogBlowupProperties k) :
    ∀ (A : LocalizedFrame k) (n : ℕ) s₀ (s : Fin n → IdealSheaf k A.K), A.IsStable s₀ → (∀ l, A.IsStable (s l)) →
    ∃ (s₀' : IdealSheaf k A.K) (s' : Fin n → IdealSheaf k A.K), A.IsStable s₀' ∧ IsLogRefinement A.F s₀ s₀' ∧ ∀ l, A.IsStable (s' l) ∧ IsLogRefinement A.F (s l) (s' l) ∧
      ∀ w ∈ A.F.tube A.space, A.IsEquivalentAt (s l) s₀ w → ∃ R, IsCenterOnBlowup A.F (s' l) w R ∧ IsCenterOnBlowup A.F s₀' w R := by
  intro A n s₀ s hs₀ hs
  have H := L.localResolutionHypotheses
  have Y := fun l => exists_logBlowups_centers_eq H A.pp A.c hs₀ (hs l)
  choose B₁ B₂ A₁ A₂ V₁ V₂ hY using Y
  obtain ⟨s₀', hs₀', P₀, M₀⟩ : ∃ s₀', A.IsStable s₀' ∧ (∀ T, T ∈ normalizedBlowup A.F.X s₀' → IsPrincipalAt (pullback A.F.X s₀) T ∧
      ∀ l, IsPrincipalAt (pullback A.F.X (B₁ l)) T) ∧ ∀ (R₀ R : Subalgebra k A.K), R₀ ≤ R →
      IsMonomialSubmodule (pullback A.F.X A.F.π) R (span R (s₀ R₀)) → (∀ l, IsMonomialSubmodule (pullback A.F.X A.F.π) R (span R (B₁ l R₀))) →
      IsMonomialSubmodule (pullback A.F.X A.F.π) R (span R (s₀' R₀)) := by
    have hl : ∀ b ∈ List.ofFn B₁, A.IsStable b := by
      intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb; exact (hY i).1
    have st := isStableIdeal_mulList H A.c hs₀ _ hl
    refine ⟨mulList s₀ (List.ofFn B₁), st, fun T hT => ?_, fun R₀ R h m₀ m => isMonomialSubmodule_span_mulList h m₀ _ ?_⟩
    · have := isPrincipalAt_of_isPrincipalAt_mulList H Cf A.c st.1 hT hs₀ _ hl (isPrincipalAt_of_mem_normalizedBlowup H st.1 hT)
      exact ⟨this.1, fun l => this.2 _ (by simp)⟩
    · intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨i, rfl⟩ := hb; exact m i
  have ha : ∀ l, A.IsStable (mulIdeal (s l) (B₂ l)) := fun l => ((H.so _ _ A.F A.c).2 _ _ (hs l) (hY l).2.1).2.1
  have Z := fun l => CubeVariables.ResolutionPredicates.exists_logBlowup_stable H A.pp A.c (ha l) hs₀'
  choose I' W hZ using Z
  have hs' : ∀ l, A.IsStable (mulIdeal (mulIdeal (s l) (B₂ l)) (I' l)) := fun l =>
    ((H.so _ _ A.F A.c).2 _ _ (ha l) (hZ l).1).2.1
  refine ⟨s₀', fun l => mulIdeal (mulIdeal (s l) (B₂ l)) (I' l), hs₀', fun w hw R T h h' => ?_, fun l => ⟨hs' l, ?_, ?_⟩⟩
  · obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
    have d : Dominates T R := (Cf.dom hs₀.1 hs₀'.1 hw h h').2 (P₀ T h'.1).1
    refine ⟨d, fun g => isLogBlowupPoint_of_isMonomialSubmodule Lb C hs₀.1 hs₀'.1 h h' d (M₀ R₀ R (C.le_of_isCenterInBlowup h) (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C hs₀.1 h) fun l => ?_)⟩
    obtain ⟨S, c, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).1.1
    exact (hY l).2.2.1.isMonomialSubmodule H A.pp C hs₀.1 h g c
  · intro w hw R S h h'
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
    obtain ⟨Q, cQ, -⟩ := existsUnique_isCenterInBlowup H hw (ha l).1
    have pS := (Cf.pr_mul (hs' l).1 (ha l).1 (hZ l).1.1 h'.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (hs' l).1 h'.1)
    have dQS : Dominates S Q := (Cf.dom (ha l).1 (hs' l).1 hw cQ h').2 pS.1
    have pQ := (Cf.pr_mul (ha l).1 (hs l).1 (hY l).2.1.1 cQ.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)
    have dRQ : Dominates Q R := (Cf.dom (hs l).1 (ha l).1 hw h cQ).2 pQ.1
    refine ⟨dominates_trans dRQ dQS, fun g => ?_⟩
    obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).2.1.1
    have lRQ := isLogBlowupPoint_of_isMonomialSubmodule Lb C (hs l).1 (ha l).1 h cQ dRQ (by
      rw [span_mulIdeal (C.le_of_isCenterInBlowup h)]
      exact (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C (hs l).1 h).mul ((hY l).2.2.2.1.isMonomialSubmodule H A.pp C (hs l).1 h g c₂))
    have gQ := (Lb.good A.pp (hs l).1 (ha l).1 hw h cQ g lRQ).1
    obtain ⟨S', cI, -⟩ := existsUnique_isCenterInBlowup H hw (hZ l).1.1
    have lQS := isLogBlowupPoint_of_isMonomialSubmodule Lb C (ha l).1 (hs' l).1 cQ h' dQS (by
      rw [span_mulIdeal (C.le_of_isCenterInBlowup cQ)]
      exact (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C (ha l).1 cQ).mul ((hZ l).2.2.2.isMonomialSubmodule H A.pp C (ha l).1 cQ gQ cI))
    exact Lb.trans A.pp (hs l).1 h.1 g lRQ lQS
  · intro w hw e
    obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw
    have t₁ := (hY l).2.2.1
    have t₂ := (hY l).2.2.2.1
    have st := (hZ l).2.2.2
    obtain ⟨R, r, -⟩ := existsUnique_isCenterInBlowup H hw hs₀.1
    obtain ⟨Rl, rl, -⟩ := existsUnique_isCenterInBlowup H hw (hs l).1
    obtain ⟨S₁, c₁, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).1.1
    obtain ⟨S₂, c₂, -⟩ := existsUnique_isCenterInBlowup H hw (hY l).2.1.1
    obtain ⟨Q, cQ, -⟩ := existsUnique_isCenterInBlowup H hw (ha l).1
    obtain ⟨T, cT, -⟩ := existsUnique_isCenterInBlowup H hw hs₀'.1
    obtain ⟨U, cU, -⟩ := existsUnique_isCenterInBlowup H hw (hs' l).1
    obtain ⟨S', cI, -⟩ := existsUnique_isCenterInBlowup H hw (hZ l).1.1
    have e12 := (hY l).2.2.2.2.2.2.2.2 w hw ⟨e.2, e.1⟩ S₁ S₂ c₁ c₂
    subst e12
    have g := C.isLogRegular_of_modelControlsIdealAt H hs₀.1 r e.2
    have gl := C.isLogRegular_of_modelControlsIdealAt H (hs l).1 rl e.1
    have dRl : Dominates S₁ Rl := dominates_of_le rl.2 c₂.2 (t₂ w R₀ C Rl S₁ rl gl c₂).2.1
    have eQ : Q = S₁ := eq_of_isCenterOnModel_of_isPrincipalAt Cf (ha l).1 (hY l).2.1.1 hw cQ c₂
      ((Cf.pr_mul (hY l).2.1.1 (hs l).1 (hY l).2.1.1 c₂.1).2
        ⟨Cf.pr_up (hs l).1 (hY l).2.1.1 rl.1 c₂.1 dRl (isPrincipalAt_of_mem_normalizedBlowup H (hs l).1 rl.1), isPrincipalAt_of_mem_normalizedBlowup H (hY l).2.1.1 c₂.1⟩)
      ((Cf.pr_mul (ha l).1 (hs l).1 (hY l).2.1.1 cQ.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)).2
    subst eQ
    have gQ : IsLogRegular (pullback A.F.X A.F.π) Q := (t₂.isLogRegular_and_modelControlsIdealAt_iff H A.pp C (hs l).1 (hY l).2.1.1 rl gl c₂).1
    have hRQ : R ≤ Q := (t₁ w R₀ C R Q r g c₁).2.1
    have dQT : Dominates T Q := (Cf.dom (hY l).1.1 hs₀'.1 hw c₁ cT).2 ((P₀ T cT.1).2 l)
    have mR := M₀ R₀ R (C.le_of_isCenterInBlowup r) (isMonomialSubmodule_span_of_isCenterOnModel H A.pp C hs₀.1 r) fun l' => by
      obtain ⟨S, c, -⟩ := existsUnique_isCenterInBlowup H hw (hY l').1.1
      exact (hY l').2.2.1.isMonomialSubmodule H A.pp C hs₀.1 r g c
    have mQ := C.isMonomialSubmodule_of_le r.2 cQ.2 (C.le_of_isCenterInBlowup r) hRQ A.pp mR
    have mT := C.isMonomialSubmodule_of_le r.2 cT.2 (C.le_of_isCenterInBlowup r) (hRQ.trans dQT.1) A.pp mR
    have see : ModelControlsIdealAt A.F (mulIdeal (s l) (B₂ l)) s₀' w := C.modelControlsIdealAt_of_isMonomialSubmodule H (ha l).1 hs₀'.1 cQ gQ mQ
    have pS' := st.isPrincipalSubmodule H C (ha l).1 hs₀'.1 cQ cI see
    have pU := (Cf.pr_mul (hs' l).1 (ha l).1 (hZ l).1.1 cU.1).1 (isPrincipalAt_of_mem_normalizedBlowup H (hs' l).1 cU.1)
    have dS'U : Dominates U S' := (Cf.dom (hZ l).1.1 (hs' l).1 hw cI cU).2 pU.2
    have P1 : IsPrincipalAt (pullback A.F.X s₀') U := isPrincipalAt_of_isPrincipalSubmodule C cU.2 (C.le_of_isCenterInBlowup cU) (pS'.of_le dS'U.1)
    have pa : IsPrincipalAt (pullback A.F.X (mulIdeal (s l) (B₂ l))) T :=
      Cf.pr_up (ha l).1 hs₀'.1 cQ.1 cT.1 dQT (isPrincipalAt_of_mem_normalizedBlowup H (ha l).1 cQ.1)
    obtain ⟨-, -, B, d, -, hB, -, eq, -⟩ := st w R₀ C Q S' cQ gQ cI
    have eqB := (C.isLogRegular_of_le_of_isMonomialSubmodule H (ha l).1 hs₀'.1 cQ cT dQT.1 gQ mQ).2.2 s₀' B hs₀'.1 hB mT
    have pI : IsPrincipalSubmodule T (span T (I' l R₀)) := by
      rw [span_pow, span_mul_span] at eq
      rw [← span_span_of_le dQT.1, eq, span_span_of_le dQT.1, ← span_mul_span, ← span_pow, eqB]
      exact ((isPrincipalSubmodule_of_isPrincipalAt C cT.2 (C.le_of_isCenterInBlowup cT) pa).pow d).mul (C.isPrincipalSubmodule_of_isCenterInBlowup H hs₀'.1 cT)
    have pST : IsPrincipalAt (pullback A.F.X (mulIdeal (mulIdeal (s l) (B₂ l)) (I' l))) T :=
      (Cf.pr_mul hs₀'.1 (ha l).1 (hZ l).1.1 cT.1).2 ⟨pa, isPrincipalAt_of_isPrincipalSubmodule C cT.2 (C.le_of_isCenterInBlowup cT) pI⟩
    have eUT : U = T := eq_of_isCenterOnModel_of_isPrincipalAt Cf (hs' l).1 hs₀'.1 hw cU cT pST P1
    subst eUT
    exact ⟨U, cU, cT⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogRefinementCommonCenter

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace IdealNormOfPowers
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem isAdmissibleIdeal_mulIdeal_addIdeal_pow (L : CommutativeAlgebraHypotheses k) {I J : IdealSheaf k K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal F.X (mulIdeal I J) ∧ F.IsAdmissibleIdeal F.X (addIdeal I J) ∧ ∀ n, F.IsAdmissibleIdeal F.X (powIdeal I n) := by
  obtain ⟨a, b, c, -, -⟩ := L.model.qops (L.model.self F).1 (isOpenIn_of_subset F.inv subset_rfl) hI hJ
  exact ⟨a, b, c⟩

theorem idealNorm_mulIdeal_addIdeal_pow (L : CommutativeAlgebraHypotheses k) {I J : IdealSheaf k K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) {w} (hw : w ∈ F.tube F.X) :
    idealNorm F.X (mulIdeal I J) w = idealNorm F.X I w * idealNorm F.X J w ∧
    idealNorm F.X (addIdeal I J) w = max (idealNorm F.X I w) (idealNorm F.X J w) ∧
    (∀ n, idealNorm F.X (powIdeal I n) w = idealNorm F.X I w ^ n) ∧ 0 ≤ idealNorm F.X I w := by
  obtain ⟨a, b, c, -, d, -⟩ := L.valuation_point.norm_ops F.var hI.1 hJ.1 hw.2.2
  exact ⟨a, b, c, d⟩

theorem idealNorm_top (L : CommutativeAlgebraHypotheses k) {w} (hw : w ∈ F.tube F.X) : idealNorm F.X (fun R => (R : Set K)) w = 1 := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  have hq : F.IsAdmissibleIdeal F.X (fun R => (R : Set K)) := isAdmissibleIdeal_top
  exact ((L.valuation_point.norm_ops F.var hq.1 hq.1 hw.2.2).2.2.2.2.2.2 R hR c).2 (show (1 : K) ∈ (R : Set K) from R.one_mem)

theorem mul_eq_mul_iff_eq_and_eq_of_le {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ x') (h2 : y ≤ y') :
    x' * y' = x * y ↔ x' = x ∧ y' = y := by
  constructor
  · intro h
    by_contra hne
    have : x * y < x' * y' := by
      rcases not_and_or.1 hne with h' | h'
      · exact mul_lt_mul (lt_of_le_of_ne h1 (Ne.symm h')) h2 hy (hx.le.trans h1)
      · exact mul_lt_mul' h1 (lt_of_le_of_ne h2 (Ne.symm h')) hy.le (hx.trans_le h1)
    linarith
  · rintro ⟨rfl, rfl⟩; rfl

theorem exists_gaussPoint_idealNorm_eq_iff (D : LogOrderNumericalProperties k) (Bp : ExistsGaussPointOfBall k) (hπ : BoundaryIdealPrincipal F) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    {w} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) : ∃ η ∈ F.tube F.X, ∀ J, F.IsAdmissibleIdeal F.X J →
    (ModelControlsIdealAt F s J w ↔ idealNorm F.X J η = idealNorm F.X J w) ∧ idealNorm F.X J w ≤ idealNorm F.X J η ∧ 0 < idealNorm F.X J w := by
  obtain ⟨R, hc, hgood⟩ := hg
  obtain ⟨η, hη, -, -, -, -, -, -, hb⟩ := Bp K j F s hπ hs w hw R hc hgood 1 zero_le_one le_rfl
  refine ⟨η, hη, fun J hJ => ?_⟩
  obtain ⟨hiff, hgd⟩ := D K j F s J hs hJ w hw
  obtain ⟨h0, hpos, -, hle, -⟩ := hgd ⟨R, hc, hgood⟩
  have e := (hb J hJ).1
  have h1 : idealNorm F.X J w ≤ idealNorm F.X J η := by rw [e, ← h0]; exact hle 0
  refine ⟨⟨fun h => le_antisymm ?_ h1, fun h => hiff.2 ⟨⟨R, hc, hgood⟩, ?_⟩⟩, h1, hpos⟩
  · rw [e]; exact (hiff.1 h).2
  · rw [← e, h]

theorem isPrincipalAtCenter_self (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w} (hg : IsLogRegularAtCenter F s w) : IsPrincipalAtCenter F s s w :=
  let ⟨R, hc, _⟩ := hg; ⟨R, hc, MonomialProductLists.isPrincipalAt_of_mem_normalizedBlowup L.localResolutionHypotheses hs hc.1⟩

theorem isPrincipalAtCenter_boundaryIdeal (L : CommutativeAlgebraHypotheses k) (hπ : BoundaryIdealPrincipal F) {s : IdealSheaf k K} {w} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) :
    IsPrincipalAtCenter F s F.π w := by
  obtain ⟨R, hc, _⟩ := hg
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  exact ⟨R, hc, MonomialProductLists.isPrincipalAt_of_isPrincipalSubmodule C hc.2 (C.le_of_isCenterInBlowup (I := s) hc) (C.isPrincipalSubmodule_boundaryIdeal hπ (C.le_of_isCenterInBlowup (I := s) hc))⟩

theorem one_eq_pow_zero (A : LocalizedFrame k) : A.oneIdeal = powIdeal A.F.π 0 := by
  funext R; ext x
  show x ∈ (R : Set A.K) ↔ x ∈ ((Submodule.span R (A.F.π R) ^ 0 : Submodule R A.K) : Set A.K)
  rw [pow_zero]
  show x ∈ R ↔ x ∈ (1 : Submodule R A.K)
  rw [Submodule.mem_one]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => by rw [← e]; exact y.2⟩

theorem restriction_unique {K' : Type u} [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {u : SeminormPoint k K'} {w w' : SeminormPoint k K}
    (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', v', _, _, _, _, _, _, _⟩
  obtain ⟨e1, e2⟩ := h
  obtain ⟨e1', e2'⟩ := h'
  have ev : v = v' := funext fun f => (e2 f).trans (e2' f).symm
  have eR : R = R' := e1.trans e1'.symm
  subst ev eR; rfl
end IdealNormOfPowers

theorem isDominatedAt_mulIdeal_addIdeal_powIdeal (L : CommutativeAlgebraHypotheses k) (D : LogOrderNumericalProperties k) (Cn : CenterAndPrincipalityProperties k) (Bp : ExistsGaussPointOfBall k) (h1 : CubeProperties k) (h2 : CubePreservesLogRegular k) :
    ∀ (A : LocalizedFrame k) s a b, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a → A.F.IsAdmissibleIdeal A.space b → ∀ w ∈ A.F.tube A.space,
    (A.IsDominatedAt s (mulIdeal a b) w ↔ A.IsDominatedAt s a w ∧ A.IsDominatedAt s b w) ∧ (A.IsDominatedAt s a w → A.IsDominatedAt s b w → A.IsDominatedAt s (addIdeal a b) w) ∧
    (∀ n, 0 < n → (A.IsDominatedAt s (powIdeal a n) w ↔ A.IsDominatedAt s a w)) ∧ (A.IsDominatedAt s A.oneIdeal w ↔ IsLogRegularAtCenter A.F s w) ∧ (A.IsDominatedAt s a w → IsLogRegularAtCenter A.F s w) ∧
    (IsLogRegularAtCenter A.F s w → A.IsDominatedAt s s w ∧ A.IsDominatedAt s A.F.π w) := by
  intro A s a b hs ha hb w hw
  have sg : ∀ J, A.F.IsAdmissibleIdeal A.space J → A.IsDominatedAt s J w → IsLogRegularAtCenter A.F s w := fun J hJ h => ((D _ _ _ s J hs hJ w hw).1.1 h).1
  have q := IdealNormOfPowers.isAdmissibleIdeal_mulIdeal_addIdeal_pow L ha hb
  have q1 : A.F.IsAdmissibleIdeal A.space A.oneIdeal := isAdmissibleIdeal_top
  have last : IsLogRegularAtCenter A.F s w → A.IsDominatedAt s s w ∧ A.IsDominatedAt s A.F.π w := fun hg =>
    ⟨Cn.pr_see A.pp hs hs hw hg (IdealNormOfPowers.isPrincipalAtCenter_self L hs hg),
     Cn.pr_see A.pp hs (L.model.self A.F).2 hw hg (IdealNormOfPowers.isPrincipalAtCenter_boundaryIdeal L A.pp hw hg)⟩
  by_cases hg : IsLogRegularAtCenter A.F s w
  · obtain ⟨η, hη, hk⟩ := IdealNormOfPowers.exists_gaussPoint_idealNorm_eq_iff D Bp A.pp hs hw hg
    have na := IdealNormOfPowers.idealNorm_mulIdeal_addIdeal_pow L ha hb hη
    have na' := IdealNormOfPowers.idealNorm_mulIdeal_addIdeal_pow L ha hb hw
    refine ⟨?_, ?_, ?_, ⟨fun _ => hg, fun _ => ?_⟩, sg a ha, last⟩
    · refine (hk _ q.1).1.trans ?_
      rw [na.1, na'.1]
      exact (IdealNormOfPowers.mul_eq_mul_iff_eq_and_eq_of_le (hk a ha).2.2 (hk b hb).2.2 (hk a ha).2.1 (hk b hb).2.1).trans
        (and_congr (hk a ha).1.symm (hk b hb).1.symm)
    · intro h h'
      refine (hk _ q.2.1).1.2 ?_
      rw [na.2.1, na'.2.1, (hk a ha).1.1 h, (hk b hb).1.1 h']
    · intro n hn
      refine (hk _ (q.2.2 n)).1.trans ?_
      rw [na.2.2.1, na'.2.2.1]
      exact (pow_left_inj₀ na.2.2.2 na'.2.2.2 hn.ne').trans (hk a ha).1.symm
    · exact (hk _ q1).1.2 (by rw [IdealNormOfPowers.idealNorm_top L hη, IdealNormOfPowers.idealNorm_top L hw])
  · exact ⟨⟨fun h => absurd (sg _ q.1 h) hg, fun h => absurd (sg _ ha h.1) hg⟩,
      fun h => absurd (sg _ ha h) hg, fun n _ => ⟨fun h => absurd (sg _ (q.2.2 n) h) hg, fun h => absurd (sg _ ha h) hg⟩,
      ⟨fun h => absurd (sg _ q1 h) hg, fun h => absurd h hg⟩, sg a ha, last⟩

theorem exists_isDominatedAt_iff_idealNorm_eq (L : CommutativeAlgebraHypotheses k) (D : LogOrderNumericalProperties k) (Cn : CenterAndPrincipalityProperties k) (Bp : ExistsGaussPointOfBall k) (h1 : CubeProperties k) (h2 : CubePreservesLogRegular k) :
    ∀ (A : LocalizedFrame k) s, A.F.IsAdmissibleIdeal A.space s → ∀ w ∈ A.F.normalizedTube, IsLogRegularAtCenter A.F s w → ∃ η ∈ A.F.normalizedTube, ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (A.IsDominatedAt s J w ↔ A.idealNorm J η = A.idealNorm J w) := by
  intro A s hs w hw hg
  obtain ⟨η, hη, hk⟩ := IdealNormOfPowers.exists_gaussPoint_idealNorm_eq_iff D Bp A.pp hs hw.1 hg
  have hπq := (L.model.self A.F).2
  have hsee := Cn.pr_see A.pp hs hπq hw.1 hg (IdealNormOfPowers.isPrincipalAtCenter_boundaryIdeal L A.pp hw.1 hg)
  refine ⟨η, ⟨hη, ?_⟩, fun J hJ => (hk J hJ).1⟩
  rw [(hk _ hπq).1.1 hsee]; exact hw.2

theorem isStable_oneIdeal_boundaryIdeal_mulIdeal_addIdeal (L : CommutativeAlgebraHypotheses k) (D : LogOrderNumericalProperties k) (Cn : CenterAndPrincipalityProperties k) (Bp : ExistsGaussPointOfBall k) (h1 : CubeProperties k) (h2 : CubePreservesLogRegular k) :
    ∀ (A : LocalizedFrame k), A.IsStable A.oneIdeal ∧ A.IsStable A.F.π ∧ ∀ a b, A.IsStable a → A.IsStable b → A.IsStable (mulIdeal a b) ∧ A.IsStable (addIdeal a b) ∧
    ∀ n, A.IsStable (powIdeal a n) := by
  intro A
  have so := L.localResolutionHypotheses.so A.K A.j A.F A.c
  refine ⟨?_, so.1, fun a b ha hb => ⟨(so.2 a b ha hb).2.1, (so.2 a b ha hb).1, (so.2 a b ha hb).2.2⟩⟩
  rw [IdealNormOfPowers.one_eq_pow_zero]; exact (so.2 _ _ so.1 so.1).2.2 0

theorem isDominatedAt_pullbackIdeal_iff_of_isCube (L : CommutativeAlgebraHypotheses k) (D : LogOrderNumericalProperties k) (Cn : CenterAndPrincipalityProperties k) (Bp : ExistsGaussPointOfBall k) (h1 : CubeProperties k) (h2 : CubePreservesLogRegular k)
    (hq : ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
      ∀ J, A.F.IsAdmissibleIdeal A.space J → B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space J)) :
    ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space J → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w →
    (B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) u ↔ A.IsDominatedAt s J w) := by
  intro A B i ι _ v N hc s J hs hJ u hu w hr hg
  obtain ⟨-, -, -, -, -, -, hfac, -, -⟩ := h1 A B i ι v N hc
  obtain ⟨w', hw', hr', -, hnm, -⟩ := hfac u hu
  obtain rfl : w' = w := IdealNormOfPowers.restriction_unique hr' hr
  obtain ⟨hgB, hDB⟩ := h2 A B i ι v N hc s hs u hu w' hr hg
  have hBs : ballSup B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) 1 u = ballSup A.F s J 1 w' := (hDB J hJ).2 1 zero_le_one le_rfl
  have hn : idealNorm B.F.X (pullbackIdeal i A.space J) u = idealNorm A.F.X J w' := hnm J hJ.1
  refine (D _ _ _ _ _ (hq A B i ι v N hc s hs) (hq A B i ι v N hc J hJ) u hu).1.trans
    (Iff.trans ?_ (D _ _ _ _ _ hs hJ w' hw').1.symm)
  rw [hBs, hn]
  exact ⟨fun h => ⟨hg, h.2⟩, fun h => ⟨hgB, h.2⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
