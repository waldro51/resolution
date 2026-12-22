module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.AdmissiblePullbacks

@[expose] public section

section CentersOnModel

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u

namespace TubeCenters
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem exists_dominated_of_mem_normalizedBlowup (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s) :
    ∃ R₀ ∈ F.X, Dominates R R₀ ∧ BirationalSubalgebras.IsLocalSubalgebra R ∧ R₀ ≤ R ∧
      ∀ J : IdealSheaf k K, GlobalPresentations.pullback F.X J R = ((span R (J R₀) : Submodule R K) : Set K) := by
  obtain ⟨R₀, h0, -, -, -, A, -, hA, d⟩ := hR
  have hl : BirationalSubalgebras.IsLocalSubalgebra R := (L.base.spec_iff.1 hA).1
  exact ⟨R₀, h0, d, hl, d.1, fun J => L.idls.pull_at F.var h0 hl d⟩

theorem isPrincipalAt_iff_isPrincipalSubmodule {R : Subalgebra k K} {J : IdealSheaf k K} {N : Submodule R K} (e : J R = (N : Set K)) :
    IsPrincipalAt J R ↔ IsPrincipalSubmodule R N := by
  constructor
  · rintro ⟨g, hg⟩
    rw [e] at hg
    exact ⟨g, SetLike.coe_injective hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [e, hg]; rfl⟩

theorem exists_ne_zero_mem_of_isAdmissibleIdeal {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {R₀ : Subalgebra k K} (h0 : R₀ ∈ F.X) : ∃ f ∈ J R₀, f ≠ 0 := by
  obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_spanIn_eq F.inv hJ.1 h0
  exact ⟨f, e ▸ subset_span hf, f0⟩

theorem hasUniqueCenter_and_hasCenter_of_mem_tube (L : CommutativeAlgebraHypotheses k) {R R₀ : Subalgebra k K} (h0 : R₀ ∈ F.X) (d : Dominates R R₀) {w : SeminormPoint k K}
    (hw : w ∈ F.tube {R}) : HasUniqueCenter F w R₀ ∧ w.HasCenterOn R := by
  obtain ⟨h1, h2, R', hR', c⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  subst hR'
  have c0 := hasCenter_of_dominates c d
  exact ⟨⟨⟨h1, h2, R₀, h0, c0⟩, h0, c0, fun R₁ hR₁ c1 => L.valuation_point.cen_uniq F.var hR₁ h0 c1 c0⟩, c⟩

theorem span_subset_radicalIn_of_pow_mem {R : Subalgebra k K} {A : Set K} {g : K} (hg : g ∈ R)
    (hA : ∀ p ∈ A, p ∈ R ∧ ∃ n : ℕ, p ^ n ∈ span R {g}) :
    ((span R A : Submodule R K) : Set K) ⊆ radicalIn R {g} := by
  let I : Ideal R := Ideal.span {⟨g, hg⟩}
  have key : ∀ x : R, x ∈ I ↔ (x : K) ∈ span R {g} := by
    intro x
    rw [Ideal.mem_span_singleton', mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, h⟩; exact ⟨a, Subtype.ext h⟩
  have P : ∀ f ∈ span R A, ∃ x : R, (x : K) = f ∧ x ∈ I.radical := by
    intro f hf
    induction hf using span_induction with
    | mem p hp =>
      obtain ⟨pR, n, hn⟩ := hA p hp
      exact ⟨⟨p, pR⟩, rfl, n, (key _).2 (by rw [SubmonoidClass.coe_pow]; exact hn)⟩
    | zero => exact ⟨0, by simp, zero_mem _⟩
    | add x y _ _ a b =>
      obtain ⟨x', rfl, hx⟩ := a
      obtain ⟨y', rfl, hy⟩ := b
      exact ⟨x' + y', by simp, add_mem hx hy⟩
    | smul r x _ a =>
      obtain ⟨x', rfl, hx⟩ := a
      exact ⟨r * x', rfl, Ideal.mul_mem_left _ _ hx⟩
  intro f hf
  obtain ⟨x, rfl, n, hn⟩ := P f hf
  refine ⟨x.2, n, ?_⟩
  have := (key _).1 hn
  rw [SubmonoidClass.coe_pow] at this
  exact this
end TubeCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeCenters
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsUnique_isCenterOnModel (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s w}, F.IsAdmissibleIdeal F.X s → w ∈ F.tube F.X →
    ∃! R, IsCenterOnBlowup F s w R := by
  intro K _ _ j F s w hs hw
  exact existsUnique_isCenterInBlowup L.localResolutionHypotheses hw hs

theorem dominates_iff_isPrincipalAt_of_isCenterOnModel (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' w R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    w ∈ F.tube F.X → IsCenterOnBlowup F s w R → IsCenterOnBlowup F s' w S → (Dominates S R ↔ IsPrincipalAt (pullback F.X s) S) := by
  intro K _ _ j F s s' w R S hs hs' hw hR hS
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  have hRS : R₀ ≤ S := C.le_of_isCenterInBlowup (I := s') hS
  rw [isPrincipalAt_iff_isPrincipalSubmodule (C.pullback_eq_span hS.2 hRS s)]
  constructor
  · intro d; exact IsPrincipalSubmodule.of_le d.1 (C.isPrincipalSubmodule_of_isCenterInBlowup L.localResolutionHypotheses hs hR)
  · intro p; exact dominates_of_le hR.2 hS.2 (C.le_of_isPrincipalSubmodule L.localResolutionHypotheses hs hR hS p)

theorem isPrincipalAt_mulIdeal_iff (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → (IsPrincipalAt (pullback F.X (mulIdeal a b)) R ↔ IsPrincipalAt (pullback F.X a) R ∧ IsPrincipalAt (pullback F.X b) R) := by
  intro K _ _ j F s a b R hs ha hb hR
  obtain ⟨R₀, h0, d, hl, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e _), isPrincipalAt_iff_isPrincipalSubmodule (e a), isPrincipalAt_iff_isPrincipalSubmodule (e b), span_mulIdeal le]
  constructor
  · rintro ⟨g, hg⟩
    have g0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨fa, hfa, fa0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal ha h0
      obtain ⟨fb, hfb, fb0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal hb h0
      have : fa * fb ∈ span R (a R₀) * span R (b R₀) := mul_mem_mul (subset_span hfa) (subset_span hfb)
      rw [hg] at this
      simp at this
      rcases this with h | h
      · exact fa0 h
      · exact fb0 h
    obtain ⟨x, -, hx⟩ := L.base.princ_factor hl g0 hg
    obtain ⟨y, -, hy⟩ := L.base.princ_factor hl g0 ((mul_comm _ _).trans hg)
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨p, q⟩; exact p.mul q

theorem isPrincipalAt_of_dominates (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' a R S}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X s' →
    R ∈ normalizedBlowup F.X s → S ∈ normalizedBlowup F.X s' → Dominates S R → IsPrincipalAt (pullback F.X a) R → IsPrincipalAt (pullback F.X a) S := by
  intro K _ _ j F s s' a R S hs hs' hR hS d hp
  obtain ⟨R₀, h0, dR, -, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  obtain ⟨-, -, -, hlS, -, -⟩ := exists_dominated_of_mem_normalizedBlowup L hS
  have dS : Dominates S R₀ := ⟨le.trans d.1, dR.2.trans d.2⟩
  have eS : pullback F.X a S = ((span S (a R₀) : Submodule S K) : Set K) := L.idls.pull_at F.var h0 hlS dS
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e a)] at hp
  rw [isPrincipalAt_iff_isPrincipalSubmodule eS]
  exact IsPrincipalSubmodule.of_le d.1 hp

theorem exists_monomial_pullback_eq_spanIn_of_isPrincipalAt (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a R}, F.IsAdmissibleIdeal F.X s → F.IsAdmissibleIdeal F.X a →
    R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X a) R → ∃ m ∈ monomials (pullback F.X F.π) R, pullback F.X a R = spanIn R {m} ∧
      ∀ w ∈ F.tube {R}, idealNorm F.X a w = w.v m := by
  intro K _ _ j F s a R hs ha hR hp
  obtain ⟨R₀, h0, d, hl, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e a)] at hp
  obtain ⟨g, hg⟩ := hp
  have sub : ∀ x ∈ a R₀, x ∈ R := fun x hx => le (ideal_subset F.inv ha.1 h0 hx)
  have gN : g ∈ span R (a R₀) := by rw [hg]; exact mem_span_singleton_self g
  have gR : g ∈ R := mem_of_mem_span_of_subset sub g gN
  obtain ⟨fa, hfa, fa0⟩ := exists_ne_zero_mem_of_isAdmissibleIdeal ha h0
  have g0 : g ≠ 0 := by
    rintro rfl
    have : fa ∈ span R (a R₀) := subset_span hfa
    rw [hg] at this
    simp at this
    exact fa0 this
  refine ⟨g, ⟨gR, g0, ?_⟩, by rw [e a, hg]; rfl, ?_⟩
  · rw [e F.π]
    refine span_subset_radicalIn_of_pow_mem gR fun p hp => ⟨le (ideal_subset F.inv F.idl h0 hp), ?_⟩
    have hp' : p ∈ pullback F.X F.π R₀ := subset_span ⟨R₀, h0, ⟨le_rfl, subset_rfl⟩, hp⟩
    obtain ⟨-, n, hn⟩ := ha.2.2 R₀ h0 hp'
    refine ⟨n, ?_⟩
    rw [← hg, ← span_span_of_le le]
    exact subset_span hn
  · intro w hw
    obtain ⟨C, c⟩ := hasUniqueCenter_and_hasCenter_of_mem_tube L h0 d hw
    obtain ⟨⟨f, hf, hfv⟩, pos, hle⟩ := C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses ha
    apply le_antisymm
    · rw [← hfv]
      have : f ∈ span R {g} := by rw [← hg]; exact subset_span hf
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 this
      show w.v ((r : K) * g) ≤ w.v g
      rw [w.mul _ (c.1 r.2) _ (c.1 gR)]
      have := (c.2 r r.2).1
      nlinarith [w.nonneg r, w.nonneg g]
    · exact (mem_and_toFun_le_of_mem_span c sub pos.le hle g gN).2

theorem modelControlsIdealAt_of_isPrincipalAtCenter (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a w}, BoundaryIdealPrincipal F → F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → w ∈ F.tube F.X → IsLogRegularAtCenter F s w → IsPrincipalAtCenter F s a w → ModelControlsIdealAt F s a w := by
  intro K _ _ j F s a w hπ hs ha hw hg hpa
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter L.localResolutionHypotheses hw
  obtain ⟨R, hR, gR⟩ := hg
  obtain ⟨R', hR', pR'⟩ := hpa
  obtain rfl := (existsUnique_isCenterInBlowup L.localResolutionHypotheses hw hs).unique hR' hR
  have le := C.le_of_isCenterInBlowup hR'
  rw [isPrincipalAt_iff_isPrincipalSubmodule (C.pullback_eq_span hR'.2 le a)] at pR'
  exact C.modelControlsIdealAt_of_isMonomialSubmodule L.localResolutionHypotheses hs ha hR' gR (C.isMonomialSubmodule_of_isPrincipalSubmodule hπ ha hR'.2 le pR')

theorem pullback_subset_iff_idealNorm_le (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b R w}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X (addIdeal a b)) R → w ∈ F.tube {R} →
    (pullback F.X b R ⊆ pullback F.X a R ↔ idealNorm F.X b w ≤ idealNorm F.X a w) := by
  intro K _ _ j F s a b R w hs ha hb hR hp hw
  obtain ⟨R₀, h0, d, hl, le, e⟩ := exists_dominated_of_mem_normalizedBlowup L hR
  obtain ⟨C, c⟩ := hasUniqueCenter_and_hasCenter_of_mem_tube L h0 d hw
  rw [isPrincipalAt_iff_isPrincipalSubmodule (e _), span_addIdeal le, ← span_union] at hp
  obtain ⟨g, hg⟩ := hp
  rw [e a, e b]
  have subA : ∀ x ∈ a R₀, x ∈ R := fun x hx => le (ideal_subset F.inv ha.1 h0 hx)
  have subB : ∀ x ∈ b R₀, x ∈ R := fun x hx => le (ideal_subset F.inv hb.1 h0 hx)
  obtain ⟨⟨fa, hfa, hfav⟩, posa, lea⟩ := C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses ha
  obtain ⟨⟨fb, hfb, hfbv⟩, posb, leb⟩ := C.exists_eq_idealNorm_and_pos_and_le L.localResolutionHypotheses hb
  constructor
  · intro hsub
    rw [← hfbv]
    exact (mem_and_toFun_le_of_mem_span c subA posa.le lea fb (hsub (subset_span hfb))).2
  · intro hle
    have gN : g ∈ span R (a R₀ ∪ b R₀) := by rw [hg]; exact mem_span_singleton_self g
    have vg := mem_and_toFun_le_of_mem_span c (Set.union_subset subA subB) posa.le
      (by rintro x (hx | hx); exacts [lea x hx, (leb x hx).trans hle]) g gN
    have fN : fa ∈ span R (a R₀ ∪ b R₀) := subset_span (Or.inl hfa)
    have eq := eq_span_singleton_of_toFun_le c hg vg.1 fN (by rw [hfav]; exact posa) (by rw [hfav]; exact vg.2)
    intro x hx
    have hx' : x ∈ span R (a R₀ ∪ b R₀) := span_mono Set.subset_union_right hx
    rw [eq] at hx'
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hx'
    exact smul_mem _ r (subset_span hfa)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CentersOnModel

section OpenLociOfGradedCharts

section PullbackOfIdealNormBound

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PrincipalLocus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isPoint_of_mem (L : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (hv : IsNormalSeparatedVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := L.var.pt hv hR
  exact ⟨A, hA, hRA⟩

theorem isPrincipalAt_of_idealNorm_pow_mul_eq (L : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {s a R} {N : ℕ} {m₁ m₂ : K} (hs : F.IsAdmissibleIdeal F.X s)
    (ha : F.IsAdmissibleIdeal F.X a) (hR : R ∈ normalizedBlowup F.X s) (hN : 0 < N) (hm₁ : m₁ ∈ monomials (pullback F.X F.π) R)
    (hm₂ : m₂ ∈ monomials (pullback F.X F.π) R)
    (hn : ∀ w ∈ F.tube {R}, idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) : IsPrincipalAt (pullback F.X a) R := by
  have hmv := L.model.var (isNormalizedBlowup_normalizedBlowup L F hs)
  have hv := hmv.1
  have hqa := isAdmissibleIdeal_pullback L F hs ha
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, hf00⟩, hT⟩ := L.idls.at_pt (isOpenIn_self L hv) hqa.1 hR
  have hTR : T ⊆ R := fun t ht => hsub (by rw [hT]; exact Submodule.subset_span ht)
  have hpt := isPoint_of_mem L hv hR
  have hP := L.base.pt hpt
  have h1 : m₁ ≠ 0 := hm₁.2.1
  have h2 : m₂ ≠ 0 := hm₂.2.1
  have key : ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn R → (∃ t ∈ T, idealNorm F.X a w = w.v t) ∧
      (∀ t ∈ T, w.v t ≤ idealNorm F.X a w) ∧ idealNorm F.X a w ^ N * w.v m₂ = w.v m₁ := by
    intro w hw c
    have e := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 ha.1 ⟨R, hR, c⟩
    obtain ⟨k1, k2⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
    rw [e] at k1 k2
    exact ⟨k1, fun t ht => k2 t (by rw [hT]; exact Submodule.subset_span ht), hn w (mem_tube_of_support_eq_top L F hw c)⟩
  have hT'R : ∀ t ∈ T, ∀ t' ∈ T, t * t' ^ (N - 1) * m₂ / m₁ ∈ R := by
    intro t ht t' ht'
    refine (L.valTest.mem hpt).2 fun w hw c => ?_
    obtain ⟨-, hle, he⟩ := key w hw c
    rw [toFun_div hw h1, toFun_mul hw, toFun_mul hw, toFun_pow hw, div_le_one (toFun_pos hw h1), ← he]
    have hM := (w.nonneg t).trans (hle t ht)
    have : w.v t * w.v t' ^ (N - 1) ≤ idealNorm F.X a w ^ N := by
      calc w.v t * w.v t' ^ (N - 1) ≤ idealNorm F.X a w * idealNorm F.X a w ^ (N - 1) :=
            mul_le_mul (hle t ht) (pow_le_pow_left₀ (w.nonneg t') (hle t' ht') _) (pow_nonneg (w.nonneg _) _) hM
        _ = idealNorm F.X a w ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
    exact mul_le_mul_of_nonneg_right this (w.nonneg _)
  let T' := (fun p : K × K => p.1 * p.2 ^ (N - 1) * m₂ / m₁) '' (T ×ˢ T)
  have hT'sub : T' ⊆ R := by
    rintro _ ⟨⟨t, t'⟩, ⟨ht, ht'⟩, rfl⟩
    exact hT'R t ht t' ht'
  have hT'f : T'.Finite := (hTf.prod hTf).image _
  have hT'0 : ∃ g ∈ T', g ≠ 0 := ⟨_, ⟨(f0, f0), ⟨hf0T, hf0T⟩, rfl⟩, by simp [hf00, h1, h2]⟩
  have hicl : (1 : K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T' := (L.valTest.test hpt hT'f hT'0).2 fun w hw c => by
    obtain ⟨⟨t, ht, hte⟩, -, he⟩ := key w hw c
    refine ⟨_, ⟨(t, t), ⟨ht, ht⟩, rfl⟩, ?_⟩
    show w.v 1 ≤ w.v (t * t ^ (N - 1) * m₂ / m₁)
    rw [toFun_div hw h1, toFun_mul hw, toFun_mul hw, toFun_pow hw, ← hte, ← pow_succ', Nat.sub_add_cancel hN, he, w.one,
      div_self (toFun_pos hw h1).ne']
  obtain ⟨-, n, hn1⟩ := L.icl.sub hP.2.1 hT'sub hicl
  rw [one_pow] at hn1
  have hu : ∃ t ∈ T, ∃ t' ∈ T, IsUnitIn R (t * t' ^ (N - 1) * m₂ / m₁) := by
    by_contra hc
    push Not at hc
    have hsub' : T' ⊆ nonUnitsIn R := by
      rintro _ ⟨⟨t, t'⟩, ⟨ht, ht'⟩, rfl⟩
      exact ⟨hT'R t ht t' ht', hc t ht t' ht'⟩
    have h1N : (1 : K) ∈ nonUnitsIn R := by
      rw [← L.base.nonU_add hP.1]
      exact Submodule.span_mono hsub' hn1
    exact h1N.2 ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩
  obtain ⟨t0, ht0, t1, ht1, hu⟩ := hu
  refine ⟨t0, Set.Subset.antisymm ?_ ?_⟩
  · rw [hT]
    refine Submodule.span_le.2 fun t ht => ?_
    have hc : t * t1 ^ (N - 1) * m₂ / m₁ * (t0 * t1 ^ (N - 1) * m₂ / m₁)⁻¹ ∈ R :=
      mul_mem (hT'R t ht t1 ht1) hu.2.2
    have h := Submodule.smul_mem (Submodule.span R {t0}) (⟨_, hc⟩ : R) (Submodule.mem_span_singleton_self t0)
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    have e : t = t * t1 ^ (N - 1) * m₂ / m₁ * (t0 * t1 ^ (N - 1) * m₂ / m₁)⁻¹ * t0 := by
      calc t = t * (t0 * t1 ^ (N - 1) * m₂ / m₁) * (t0 * t1 ^ (N - 1) * m₂ / m₁)⁻¹ := by
            rw [mul_inv_cancel_right₀ hu.2.1]
        _ = _ := by ring
    rw [e]
    exact h
  · rw [hT]
    exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ht0))

theorem pullback_eq_of_idealNorm_le_of_eq (L : CommutativeAlgebraHypotheses k) {F : TorusVarietyWithBoundary k K j} {s a b R w} (hs : F.IsAdmissibleIdeal F.X s) (ha : F.IsAdmissibleIdeal F.X a)
    (hb : F.IsAdmissibleIdeal F.X b) (hR : R ∈ normalizedBlowup F.X s) (hpb : IsPrincipalAt (pullback F.X b) R)
    (hle : ∀ w' ∈ F.tube {R}, idealNorm F.X a w' ≤ idealNorm F.X b w') (hw : w ∈ F.tube {R})
    (heq : idealNorm F.X a w = idealNorm F.X b w) : pullback F.X a R = pullback F.X b R := by
  have hW := isNormalizedBlowup_normalizedBlowup L F hs
  have hmv := L.model.var hW
  have hv := hmv.1
  have hqa := isAdmissibleIdeal_pullback L F hs ha
  have hqb := isAdmissibleIdeal_pullback L F hs hb
  obtain ⟨hsuba, hspana, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := L.idls.at_pt (isOpenIn_self L hv) hqa.1 hR
  obtain ⟨hsubb, -, Tb, -, ⟨f1, hf1T, hf10⟩, hTb⟩ := L.idls.at_pt (isOpenIn_self L hv) hqb.1 hR
  obtain ⟨g, hg⟩ := hpb
  have hgR : g ∈ pullback F.X b R := by
    rw [hg]
    exact Submodule.subset_span rfl
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h : f1 ∈ pullback F.X b R := by
      rw [hTb]
      exact Submodule.subset_span hf1T
    rw [hg] at h
    have h' : f1 ∈ Submodule.span R ({0} : Set K) := h
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h'
    exact hf10 h'
  have hTR : T ⊆ R := fun t ht => hsuba (by rw [hT]; exact Submodule.subset_span ht)
  have hpt := isPoint_of_mem L hv hR
  have hgR' : g ∈ R := hsubb hgR
  have hnorm : ∀ w' : SeminormPoint k K, w'.HasCenterOn R → (∀ f ∈ pullback F.X a R, w'.v f ≤ idealNorm F.X a w') ∧
      (∃ t ∈ T, idealNorm F.X a w' = w'.v t) ∧ idealNorm F.X b w' = w'.v g := by
    intro w' c
    have ea := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 ha.1 ⟨R, hR, c⟩
    have eb := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 hb.1 ⟨R, hR, c⟩
    obtain ⟨k1, k2⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
    obtain ⟨⟨g', hg', k3⟩, -⟩ := L.valuation_point.norm hv hR c (Set.finite_singleton g) ⟨g, rfl⟩
      (Set.singleton_subset_iff.2 hgR') hg
    rw [ea] at k1 k2
    rw [eb, Set.mem_singleton_iff.1 hg'] at k3
    exact ⟨k2, k1, k3⟩
  have hdiv : ∀ f ∈ pullback F.X a R, f / g ∈ R := by
    intro f hf
    refine (L.valTest.mem hpt).2 fun w' hw' c => ?_
    obtain ⟨k1, -, k3⟩ := hnorm w' c
    rw [toFun_div hw' hg0, div_le_one (toFun_pos hw' hg0), ← k3]
    exact (k1 f hf).trans (hle w' (mem_tube_of_support_eq_top L F hw' c))
  refine Set.Subset.antisymm ?_ ?_
  · intro f hf
    rw [hg]
    have h := Submodule.smul_mem (Submodule.span R {g}) (⟨_, hdiv f hf⟩ : R) (Submodule.mem_span_singleton_self g)
    rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ f hg0] at h
    exact h
  · obtain ⟨hw1, hw2, R', hR', c⟩ := hw
    rw [Set.mem_singleton_iff] at hR'
    rw [hR'] at c
    have hwW : w ∈ F.tube (normalizedBlowup F.X s) := ⟨hw1, hw2, R, hR, c⟩
    have eb := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 hb.1 ⟨R, hR, c⟩
    obtain ⟨-, ⟨t0, ht0, hte⟩, hb'⟩ := hnorm w c
    have hpos : 0 < w.v g := by
      rw [← hb', ← eb]
      exact L.model.pos hW (isOpenIn_self L hv) hqb.1 hqb.2.2 hwW
    have ht0a : t0 ∈ pullback F.X a R := by
      rw [hT]
      exact Submodule.subset_span ht0
    have hq := hdiv t0 ht0a
    have hv1 : w.v (t0 / g) = 1 := by
      have e1 : w.v t0 = w.v (t0 / g) * w.v g := by
        rw [← w.mul _ (c.1 hq) _ (c.1 hgR'), div_mul_cancel₀ t0 hg0]
      rw [← hte, heq, hb'] at e1
      exact mul_right_cancel₀ hpos.ne' (e1.symm.trans (one_mul _).symm)
    have hU : IsUnitIn R (t0 / g) := by
      by_contra hnu
      have := (c.2 _ hq).2.2 hnu
      linarith
    have ht00 : t0 ≠ 0 := fun h => hU.2.1 (by rw [h, zero_div])
    have hga : g ∈ Submodule.span R (pullback F.X a R) := by
      have h := Submodule.smul_mem (Submodule.span R (pullback F.X a R)) (⟨_, hU.2.2⟩ : R)
        (Submodule.subset_span ht0a)
      rw [Subalgebra.smul_def, smul_eq_mul] at h
      have e : (t0 / g)⁻¹ * t0 = g := by rw [inv_div, div_mul_cancel₀ g ht00]
      exact e ▸ h
    rw [hg]
    intro x hx
    rw [← hspana]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hga) hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PrincipalLocus

end PullbackOfIdealNormBound

section OpenLociOfGradedCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_isCoveredByGradedCharts_top_mem_loci (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → ∀ V ∈ [{R ∈ normalizedBlowup F.X s | IsLogRegular (pullback F.X F.π) R},
      {R ∈ normalizedBlowup F.X s | IsPrincipalAt (pullback F.X a) R}, {R ∈ normalizedBlowup F.X s | pullback F.X b R ⊆ pullback F.X a R}],
    IsOpenIn V (normalizedBlowup F.X s) ∧ F.G.IsCoveredByGradedCharts V ∧ ⊤ ∈ V := by
  intro K _ _ j F s a b hs ha hb V hV
  have hW := PrincipalLocus.isNormalizedBlowup_normalizedBlowup L F hs
  have hmv := L.model.var hW
  have hv := hmv.1
  have hqa := PrincipalLocus.isAdmissibleIdeal_pullback L F hs ha
  have hqb := PrincipalLocus.isAdmissibleIdeal_pullback L F hs hb
  rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl
  · obtain ⟨h1, h2, -⟩ := L.localResolutionHypotheses.go K j F _ hW
    exact ⟨h1, h2, L.var.top hv, PrincipalLocus.isLogRegular_pullback_boundaryIdeal_top L F⟩
  · exact PrincipalLocus.isOpenIn_isPrincipalAt_locus L F.G hv hmv.2.1 hqa.1 hqa.2.1
  · obtain ⟨h1, h2⟩ := L.idls.le_open (PrincipalLocus.isOpenIn_self L hv) hqb.1 hqa.1
    exact ⟨h1, h2 F.G hmv.2.1 hqb.2.1 hqa.2.1, L.var.top hv,
      fun x _ => PrincipalLocus.mem_top_of_isCoherentIdeal L hv hqa.1 (L.var.top hv) x⟩

theorem isOpenIn_inter_union_of_isCoveredByGradedCharts (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s V V'}, F.IsAdmissibleIdeal F.X s →
    IsOpenIn V (normalizedBlowup F.X s) → F.G.IsCoveredByGradedCharts V → IsOpenIn V' (normalizedBlowup F.X s) → F.G.IsCoveredByGradedCharts V' →
    (IsOpenIn (V ∩ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByGradedCharts (V ∩ V')) ∧ IsOpenIn (V ∪ V') (normalizedBlowup F.X s) ∧ F.G.IsCoveredByGradedCharts (V ∪ V') := by
  intro K _ _ j F s V V' _ hV hGV hV' hGV'
  refine ⟨⟨L.var.inter hV hV', L.localResolutionHypotheses.ii K j F.G V V' hGV hGV'⟩, ⟨Set.union_subset hV.1 hV'.1, ?_⟩, ?_⟩
  · rintro R (hR | hR)
    · obtain ⟨A, hA, hRA, h⟩ := hV.2 R hR; exact ⟨A, hA, hRA, h.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, h⟩ := hV'.2 R hR; exact ⟨A, hA, hRA, h.trans Set.subset_union_right⟩
  · rintro R (hR | hR)
    · obtain ⟨A, hA, hi, hRA, h⟩ := hGV R hR; exact ⟨A, hA, hi, hRA, h.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hi, hRA, h⟩ := hGV' R hR; exact ⟨A, hA, hi, hRA, h.trans Set.subset_union_right⟩

theorem isOpenIn_dominating_preimage (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s s' V}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X s' → IsOpenIn V (normalizedBlowup F.X s) → F.G.IsCoveredByGradedCharts V →
    IsOpenIn {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} (normalizedBlowup F.X s') ∧
      F.G.IsCoveredByGradedCharts {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} := by
  intro K _ _ j F s s' V hs hs' hV hGV
  have hmv' := L.model.var (PrincipalLocus.isNormalizedBlowup_normalizedBlowup L F hs')
  have hv' := hmv'.1
  have hv := PrincipalLocus.isNormalSeparatedVariety_normalizedBlowup L F hs
  have hq := PrincipalLocus.isAdmissibleIdeal_pullback L F hs' hs
  have hpt : ∀ R ∈ normalizedBlowup F.X s', BirationalSubalgebras.IsPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := L.var.pt hv' hR; exact ⟨A, hA, hRA⟩
  have hover : ∀ U ⊆ normalizedBlowup F.X s', BirationalSubalgebras.LiesOver U F.X := fun U hU R hR => hmv'.2.2.1.1 R (hU hR)
  obtain ⟨hUo, hUG, -⟩ := PrincipalLocus.isOpenIn_isPrincipalAt_locus L F.G hv' hmv'.2.1 hq.1 hq.2.1
  have hPU : ∀ R ∈ normalizedBlowup F.X s', (∃ y ∈ V, Dominates R y) → IsPrincipalAt (pullback F.X s) R := by
    rintro R hR ⟨y, hy, hd⟩
    have hsub : ({R} : Set (Subalgebra k K)) ⊆ normalizedBlowup F.X s' := by
      rintro R' rfl; exact hR
    have := (L.nbl2.over_iff F.var hs.1 (fun R' hR' => hpt R' (hsub hR')) (hover _ hsub)).2
      (by rintro R' rfl; exact ⟨y, hV.1 hy, hd⟩)
    exact this R rfl
  by_cases hne : ({R ∈ normalizedBlowup F.X s' | IsPrincipalAt (pullback F.X s) R} : Set (Subalgebra k K)).Nonempty
  · have hvU := L.localResolutionHypotheses.ov K _ _ hv' hUo hne
    have hOU : BirationalSubalgebras.LiesOver {R ∈ normalizedBlowup F.X s' | IsPrincipalAt (pullback F.X s) R} (normalizedBlowup F.X s) :=
      (L.nbl2.over_iff F.var hs.1 (by exact fun R hR => hpt R hR.1) (hover _ (Set.sep_subset _ _))).1 (fun R hR => hR.2)
    obtain ⟨h1, h2⟩ := L.var.preim hvU hv hOU hV
    have e : {R ∈ {R ∈ normalizedBlowup F.X s' | IsPrincipalAt (pullback F.X s) R} | ∃ y ∈ V, Dominates R y} =
        {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y} := by
      ext R; constructor
      · rintro ⟨hR, h⟩; exact ⟨hR.1, h⟩
      · rintro ⟨hR, h⟩; exact ⟨⟨hR, hPU R hR h⟩, h⟩
    rw [← e]
    exact ⟨PrincipalLocus.isOpenIn_of_isOpenIn_of_subset h1 (fun R hR => hR.1), h2 F.G hUG hGV⟩
  · have hE : ∀ R ∈ {R ∈ normalizedBlowup F.X s' | ∃ y ∈ V, Dominates R y}, False :=
      fun R hR => hne ⟨R, hR.1, hPU R hR.1 hR.2⟩
    exact ⟨⟨fun R hR => hR.1, fun R hR => (hE R hR).elim⟩, fun R hR => (hE R hR).elim⟩

theorem isPrincipalAt_of_idealNorm_pow_mul_eq (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a R} {N : ℕ}
    {m₁ m₂ : K}, F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → R ∈ normalizedBlowup F.X s → 0 < N → m₁ ∈ monomials (pullback F.X F.π) R → m₂ ∈ monomials (pullback F.X F.π) R →
    (∀ w ∈ F.tube {R}, idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) → IsPrincipalAt (pullback F.X a) R :=
  fun hs ha hR hN hm₁ hm₂ hn => Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PrincipalLocus.isPrincipalAt_of_idealNorm_pow_mul_eq L hs ha hR hN hm₁ hm₂ hn

theorem pullback_eq_of_idealNorm_le_of_eq (L : CommutativeAlgebraHypotheses k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {s a b R w},
    F.IsAdmissibleIdeal F.X s →
    F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → R ∈ normalizedBlowup F.X s → IsPrincipalAt (pullback F.X b) R →
    (∀ w' ∈ F.tube {R}, idealNorm F.X a w' ≤ idealNorm F.X b w') → w ∈ F.tube {R} → idealNorm F.X a w = idealNorm F.X b w →
    pullback F.X a R = pullback F.X b R :=
  fun hs ha hb hR hpb hle hw heq => Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PrincipalLocus.pullback_eq_of_idealNorm_le_of_eq L hs ha hb hR hpb hle hw heq

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end OpenLociOfGradedCharts

end OpenLociOfGradedCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem centerProperties (L : CommutativeAlgebraHypotheses k) : CenterAndPrincipalityProperties k :=
  ⟨existsUnique_isCenterOnModel L, dominates_iff_isPrincipalAt_of_isCenterOnModel L, isPrincipalAt_mulIdeal_iff L, isPrincipalAt_of_dominates L, exists_monomial_pullback_eq_spanIn_of_isPrincipalAt L, modelControlsIdealAt_of_isPrincipalAtCenter L,
    isPrincipalAt_of_idealNorm_pow_mul_eq L, pullback_eq_of_idealNorm_le_of_eq L, pullback_subset_iff_idealNorm_le L, isOpenIn_isCoveredByGradedCharts_top_mem_loci L, isOpenIn_inter_union_of_isCoveredByGradedCharts L, isOpenIn_dominating_preimage L⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
