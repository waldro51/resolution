module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupChart
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyProperties

@[expose] public section

section NormalizedBlowupSeparated

section NormalizedBlowupChartSpec

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart (hb : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {A : Subalgebra k K} {S : Set K} {s : K}
    {R' : Subalgebra k K} (hA : spec A ⊆ W) (hJ : ∀ R ∈ spec A, J R = spanIn R S) (hs : s ∈ S) (hs0 : s ≠ 0)
    (h : R' ∈ spec (normalizedBlowupChart A S s)) : R' ∈ normalizedBlowup W J ∧ A ≤ R' := by
  have hAR' : A ≤ R' := (le_normalizedBlowupChart A S s).trans (le_of_mem_spec h)
  have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 h).1
  have hn : IsNormal R' := isNormal_of_mem_spec (isNormal_normalization hb _) h
  obtain ⟨R, ⟨hRA, hd⟩, -⟩ := hb.centre hloc hAR'
  have hJR := hJ R hRA
  refine ⟨⟨R, hA hRA, s, ?_, hs0, _, rfl, ?_, hd⟩, hAR'⟩
  · rw [hJR]; exact subset_spanIn R S hs
  · refine hb.mid h (normalization_mono hb (adjoin_union_le ?_ ?_)) (normalization_le hb (adjoin_union_le hd.1 ?_) hn)
    · exact fun x hx => Algebra.subset_adjoin (Or.inl (le_of_mem_spec hRA hx))
    · rintro _ ⟨x, hx, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨x, by rw [hJR]; exact subset_spanIn R S hx, rfl⟩)
    · rintro _ ⟨f, hf, rfl⟩
      rw [hJR] at hf; show f / s ∈ R'; rw [div_eq_mul_inv]
      exact mul_mem_of_mem_spanIn hd.1 (fun x hx => by rw [← div_eq_mul_inv]; exact le_of_mem_spec h (div_mem_normalizedBlowupChart A s hx)) hf

theorem exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {A : Subalgebra k K} {S : Set K}
    {R' : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hA : spec A ⊆ W) (hJ : ∀ R ∈ spec A, J R = spanIn R S)
    (h : R' ∈ normalizedBlowup W J) (hAR' : A ≤ R') : ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s) := by
  obtain ⟨R₀, hR₀, j, hj, hj0, N, rfl, hN, hd₀⟩ := h
  have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 hN).1
  have hn : IsNormal R' := isNormal_of_mem_spec (isNormal_normalization hb _) hN
  obtain ⟨R, ⟨hRA, hd⟩, -⟩ := hb.centre hloc hAR'
  have e : R = R₀ := hv.dom_eq hW (hA hRA) hR₀ hloc hd hd₀
  subst e
  have hJR := hJ R hRA
  have hNR' := le_of_mem_spec hN
  have hjR' : ∀ f ∈ J R, f / j ∈ R' := fun f hf =>
    hNR' (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hspan : spanIn R' S = spanIn R' {j} := by
    unfold spanIn; congr 1
    apply le_antisymm
    · rw [Submodule.span_le]; intro x hx
      have hxJ : x ∈ J R := by rw [hJR]; exact subset_spanIn R S hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x / j, hjR' x hxJ⟩, by show x / j * j = x; exact div_mul_cancel₀ x hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact spanIn_mono hd.1 (by rw [← hJR]; exact hj)
  obtain ⟨s, hs, hs0, hss⟩ := hb.gen_of_princ hloc hj0 hspan
  have hsS : ∀ x ∈ S, x / s ∈ R' := fun x hx => div_mem_of_spanIn_eq_singleton hs0 hss hx
  have hblc : normalizedBlowupChart A S s ≤ R' := normalizedBlowupChart_le hb hAR' hn hsS
  obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hb.centre hloc hblc
  have hn'' : IsNormal R'' := isNormal_of_mem_spec (isNormal_normalization hb _) h1
  have hB'' := le_of_mem_spec h1
  have hAR'' : A ≤ R'' := (le_normalizedBlowupChart A S s).trans hB''
  have hRR'' : R ≤ R'' := le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hRA).2 hAR'' hd.1 h2
  have hdiv : ∀ f ∈ J R, f / s ∈ R'' := fun f hf => by
    rw [hJR] at hf; rw [div_eq_mul_inv]
    exact mul_mem_of_mem_spanIn hRR'' (fun x hx => by rw [← div_eq_mul_inv]; exact hB'' (div_mem_normalizedBlowupChart A s hx)) hf
  have hsJ : s ∈ J R := by rw [hJR]; exact subset_spanIn R S hs
  have hu : IsUnitIn R' (j / s) := ⟨h2.1 (hdiv j hj), div_ne_zero hj0 hs0, by rw [inv_div]; exact hjR' s hsJ⟩
  have hu'' : IsUnitIn R'' (j / s) := isUnitIn_of_dominates h2 (hdiv j hj) hu
  have hsj : s / j ∈ R'' := by have := hu''.2.2; rwa [inv_div] at this
  have hN'' : GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ≤ R'' := by
    refine normalization_le hb (adjoin_union_le hRR'' ?_) hn''
    rintro _ ⟨f, hf, rfl⟩
    have : f / j = f / s * (s / j) := by field_simp
    show f / j ∈ R''; rw [this]; exact mul_mem (hdiv f hf) hsj
  have := eq_of_mem_spec_of_dominates hb hN hN'' h2
  rw [this]; exact ⟨s, hs, hs0, h1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties

end NormalizedBlowupChartSpec

section NormalizedBlowupMembership

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem fg_adjoin_union_div {A : Subalgebra k K} {S : Set K} (s : K) (hA : A.FG) (hS : S.Finite) :
    (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S)).FG := by
  obtain ⟨t, ht⟩ := hA
  refine Subalgebra.fg_def.2 ⟨(t : Set K) ∪ (fun f => f / s) '' S, t.finite_toSet.union (hS.image _), ?_⟩
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by rw [← ht]; exact Algebra.subset_adjoin))
  · refine Algebra.adjoin_le (Set.union_subset ?_ (Set.subset_union_right.trans Algebra.subset_adjoin))
    rw [← ht]
    exact fun x hx => Algebra.adjoin_mono Set.subset_union_left hx

theorem isFractionSubalgebra_mono {A B : Subalgebra k K} (h : A ≤ B) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra B := fun x => by
  obtain ⟨a, ha, b, hb, hb0, e⟩ := hA x
  exact ⟨a, h ha, b, h hb, hb0, e⟩

theorem isHomogeneous_div {j : ℕ} {G : TorusGrading k K j} {f s : K} (hf : IsHomogeneous G f) (hs : IsHomogeneous G s) : IsHomogeneous G (f / s) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hs
  exact ⟨l + -l', by rw [div_eq_mul_inv]; exact G.mul _ _ _ _ hl (G.inv _ _ hl')⟩

theorem isAffineChart_normalizedBlowupChart (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hg : GradedSubalgebraProperties k) {A : Subalgebra k K} {S : Set K} {s : K}
    (hA : IsAffineChart A) (hS : S.Finite) : IsAffineChart (normalizedBlowupChart A S s) ∧ ∀ {j : ℕ} (G : TorusGrading k K j), G.IsGradedSubalgebra A →
      (∀ f ∈ S, IsHomogeneous G f) → IsHomogeneous G s → G.IsGradedSubalgebra (normalizedBlowupChart A S s) := by
  have hfg := fg_adjoin_union_div s hA.1 hS
  have hfr : IsFractionSubalgebra (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S)) :=
    isFractionSubalgebra_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hA.2.1
  refine ⟨(hnf hfg hfr).1, fun G hGA hGS hGs => hni (hg.adjoin hGA ?_) hfg hfr⟩
  rintro _ ⟨f, hf, rfl⟩
  exact isHomogeneous_div (hGS f hf) hGs

theorem spanIn_spanIn {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  unfold spanIn
  rw [span_span_of_le h]

theorem isOpenIn_self (hv : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hv.pt hW hR⟩

theorem mem_normalizedBlowup_and_le_iff_of_isGeneratedOn (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {A R' : Subalgebra k K} {S : Set K}
    (hW : IsNormalSeparatedVariety W) (hA : spec A ⊆ W) (hS : IsGeneratedOn A J S) :
    (R' ∈ normalizedBlowup W J ∧ A ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart A S s) :=
  ⟨fun h => exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup hb hv hW hA hS.2 h.1 h.2, fun ⟨_, hs, hs0, h⟩ => mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hA hS.2 hs hs0 h⟩

theorem mem_normalizedBlowup_and_le_iff_of_eq_spanIn (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R R' : Subalgebra k K}
    {S : Set K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) (hS : J R = spanIn R S) :
    (R' ∈ normalizedBlowup W J ∧ R ≤ R') ↔ ∃ s ∈ S, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart R S s) := by
  have hsub : spec R ⊆ W := fun R1 h1 => ((hv.gen hW hR).1 h1).1
  have hJ' : ∀ R1 ∈ spec R, J R1 = spanIn R1 S := fun R1 h1 => by
    have := (hv.gen hW hR).1 h1
    rw [hi.gen hW hJ hR this.1 this.2, hS, spanIn_spanIn this.2]
  constructor
  · rintro ⟨h, h'⟩
    exact exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup hb hv hW hsub hJ' h h'
  · rintro ⟨s, hs, hs0, h⟩
    exact mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hsub hJ' hs hs0 h

theorem mem_normalizedBlowup_iff_isPrincipalAt (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) : R ∈ normalizedBlowup W J ↔ IsPrincipalAt J R := by
  obtain ⟨-, hspan, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
  obtain ⟨A, hA, hRA, -⟩ := hv.pt hW hR
  obtain ⟨hloc, hnR, -⟩ := hb.pt ⟨A, hA, hRA⟩
  constructor
  · rintro ⟨R₀, hR₀, j, hj, hj0, N, rfl, hN, hd₀⟩
    have e : R = R₀ := hv.dom_eq hW hR hR₀ hloc (dominates_refl R) hd₀
    subst e
    refine ⟨j, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hx' : x / j ∈ R := le_of_mem_spec hN (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨x / j, hx'⟩, by show x / j * j = x; exact div_mul_cancel₀ x hj0⟩
    · rw [← hspan]
      unfold spanIn
      exact fun x hx => Submodule.span_mono (Set.singleton_subset_iff.2 hj) hx
  · rintro ⟨g, hg⟩
    have hfJ : f ∈ J R := by rw [hT]; exact subset_spanIn R T hfT
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hg] at hfJ
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfJ
      exact hf0 (by rw [← ha, smul_zero])
    refine ⟨R, hR, g, ?_, hg0, _, rfl, hb.mid (hb.self hloc)
      (fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))) (normalization_le hb (adjoin_union_le le_rfl ?_) hnR),
      dominates_refl R⟩
    · rw [hg]
      exact subset_spanIn R {g} (Set.mem_singleton g)
    · rintro _ ⟨x, hx, rfl⟩
      show x / g ∈ R
      exact div_mem_of_spanIn_eq_singleton hg0 (hspan.trans hg) hx

theorem normalizedBlowup_congr_of_eqOn {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : normalizedBlowup W I = normalizedBlowup W J := by
  ext R'
  constructor
  · rintro ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
    rw [h R hR] at hj hN
    exact ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
  · rintro ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩
    rw [← h R hR] at hj hN
    exact ⟨R, hR, j, hj, hj0, N, hN, h1, h2⟩

theorem exists_mem_normalizedBlowup_of_dominates (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R S : Subalgebra k K}
    (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) (hS : IsLocalSubalgebra S) (hnS : IsNormal S) (hd : Dominates S R)
    (hp : ∃ g, spanIn S (J R) = spanIn S {g}) : ∃ R' ∈ normalizedBlowup W J, Dominates S R' := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
  rw [hT, spanIn_spanIn hd.1] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f ∈ spanIn S {(0 : K)} := by rw [← hg]; exact subset_spanIn S T hfT
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact hf0 (by rw [← ha, smul_zero])
  obtain ⟨t, ht, ht0, htS⟩ := hb.gen_of_princ hS hg0 hg
  have hle : normalizedBlowupChart R T t ≤ S := normalizedBlowupChart_le hb hd.1 hnS fun x hx => div_mem_of_spanIn_eq_singleton ht0 htS hx
  obtain ⟨R', ⟨h1, h2⟩, -⟩ := hb.centre hS hle
  exact ⟨R', ((mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).2 ⟨t, ht, ht0, h1⟩).1, h2⟩

theorem normalizedBlowup_of_isOpenIn (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hg : GradedSubalgebraProperties k)
    {W V : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hV : IsOpenIn V W) :
    normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} ∧ IsOpenIn (normalizedBlowup V J) (normalizedBlowup W J) := by
  have e : normalizedBlowup V J = {R' ∈ normalizedBlowup W J | ∃ R ∈ V, Dominates R' R} := by
    ext R'
    constructor
    · rintro ⟨R, hRV, j, hj, hj0, N, hN, h1, h2⟩
      exact ⟨⟨R, hV.1 hRV, j, hj, hj0, N, hN, h1, h2⟩, R, hRV, h2⟩
    · rintro ⟨⟨R₀, hR₀, j, hj, hj0, N, hN, h1, h2⟩, R, hRV, hd⟩
      have e : R = R₀ := hv.dom_eq hW (hV.1 hRV) hR₀ (hb.spec_iff.1 h1).1 hd h2
      subst e
      exact ⟨R, hRV, j, hj, hj0, N, hN, h1, h2⟩
  refine ⟨e, ?_, ?_⟩
  · intro R' h
    rw [e] at h
    exact h.1
  · intro R' h
    have h0 := h
    rw [e] at h0
    obtain ⟨hW', R, hRV, hd⟩ := h0
    obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hRV
    obtain ⟨S, hSf, -, -, hS⟩ := hJ A hA (hAV.trans hV.1)
    obtain ⟨s, hs, hs0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup hb hv hW (hAV.trans hV.1) hS hW' ((le_of_mem_spec hRA).trans hd.1)
    exact ⟨normalizedBlowupChart A S s, (isAffineChart_normalizedBlowupChart hnf hni hg hA hSf).1, h1, fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hAV hS hs hs0 h'').1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties

end NormalizedBlowupMembership

section NormalizedBlowupSeparated

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spec_normalizedBlowupChart_of_dominates (hb : SubalgebraSpecProperties k) {R O R₁ R₂ : Subalgebra k K} {T : Set K} {s₁ s₂ : K}
    (hs₁ : s₁ ∈ T) (hs₂ : s₂ ∈ T) (h₁ : R₁ ∈ spec (normalizedBlowupChart R T s₁)) (h₂ : R₂ ∈ spec (normalizedBlowupChart R T s₂))
    (hO₁ : Dominates O R₁) (hO₂ : Dominates O R₂) (hs10 : s₁ ≠ 0) (hs20 : s₂ ≠ 0) :
    R₁ ∈ spec (normalizedBlowupChart R T s₂) := by
  have hB₁ := le_of_mem_spec h₁
  have hB₂ := le_of_mem_spec h₂
  have hloc : IsLocalSubalgebra R₁ := (hb.spec_iff.1 h₁).1
  have hn : IsNormal R₁ := isNormal_of_mem_spec (isNormal_normalization hb _) h₁
  have a : s₂ / s₁ ∈ R₁ := hB₁ (div_mem_normalizedBlowupChart R s₁ hs₂)
  have b : s₁ / s₂ ∈ R₂ := hB₂ (div_mem_normalizedBlowupChart R s₂ hs₁)
  have hu : IsUnitIn O (s₂ / s₁) := ⟨hO₁.1 a, div_ne_zero hs20 hs10, by rw [inv_div]; exact hO₂.1 b⟩
  have hu₁ : IsUnitIn R₁ (s₂ / s₁) := isUnitIn_of_dominates hO₁ a hu
  have c : s₁ / s₂ ∈ R₁ := by have := hu₁.2.2; rwa [inv_div] at this
  have hRR₁ : R ≤ R₁ := (le_normalizedBlowupChart R T s₁).trans hB₁
  have hle : normalizedBlowupChart R T s₂ ≤ R₁ := normalizedBlowupChart_le hb hRR₁ hn fun x hx => by
    have : x / s₂ = x / s₁ * (s₁ / s₂) := by field_simp
    rw [this]; exact mul_mem (hB₁ (div_mem_normalizedBlowupChart R s₁ hx)) c
  obtain ⟨R'', ⟨h'', hd⟩, -⟩ := hb.centre hloc hle
  have hB'' := le_of_mem_spec h''
  have hn'' : IsNormal R'' := isNormal_of_mem_spec (isNormal_normalization hb _) h''
  have d : s₁ / s₂ ∈ R'' := hB'' (div_mem_normalizedBlowupChart R s₂ hs₁)
  have hu'' : IsUnitIn R'' (s₁ / s₂) := isUnitIn_of_dominates hd d ⟨c, div_ne_zero hs10 hs20, by rw [inv_div]; exact a⟩
  have e : s₂ / s₁ ∈ R'' := by have := hu''.2.2; rwa [inv_div] at this
  have hle' : normalizedBlowupChart R T s₁ ≤ R'' := normalizedBlowupChart_le hb ((le_normalizedBlowupChart R T s₂).trans hB'') hn'' fun x hx => by
    have : x / s₁ = x / s₂ * (s₂ / s₁) := by field_simp
    rw [this]; exact mul_mem (hB'' (div_mem_normalizedBlowupChart R s₂ hx)) e
  rw [eq_of_mem_spec_of_dominates hb h₁ hle' hd]; exact h''

theorem isNormalSeparatedVariety_normalizedBlowup (hb : SubalgebraSpecProperties k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hg : GradedSubalgebraProperties k)
    {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) :
    IsNormalSeparatedVariety (normalizedBlowup W J) ∧ IsModification (normalizedBlowup W J) W ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
    ∀ {j : ℕ} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByGradedCharts (normalizedBlowup W J) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun R' ⟨R, hR, _, _, _, _, _, _, hd⟩ => ⟨R, hR, hd⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, hs, hsne, hch, hWe⟩ := hW.1
    have hsub : ∀ A ∈ s, spec A ⊆ W := fun A hA x hx => by rw [hWe]; exact Set.mem_biUnion hA hx
    choose! S hS using fun A hA => hJ A (hch A hA) (hsub A hA)
    refine ⟨{B | ∃ A ∈ s, ∃ t ∈ S A, t ≠ 0 ∧ B = normalizedBlowupChart A (S A) t}, ?_, ?_, ?_, ?_⟩
    · refine (hs.biUnion fun A hA => (hS A hA).1.image (normalizedBlowupChart A (S A))).subset ?_
      rintro _ ⟨A, hA, t, ht, -, rfl⟩
      exact Set.mem_biUnion hA ⟨t, ht, rfl⟩
    · obtain ⟨A, hA⟩ := hsne
      obtain ⟨t, ht, ht0⟩ := (hS A hA).2.2.1
      exact ⟨_, A, hA, t, ht, ht0, rfl⟩
    · rintro _ ⟨A, hA, t, -, -, rfl⟩
      exact (isAffineChart_normalizedBlowupChart hnf hni hg (hch A hA) (hS A hA).1).1
    · ext R'; constructor
      · intro h
        obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
        rw [hWe] at hR
        obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
        obtain ⟨t, ht, ht0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup hb hv hW (hsub A hA) (hS A hA).2.2.2 h ((le_of_mem_spec hRA).trans hd.1)
        exact Set.mem_iUnion₂.2 ⟨_, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩
      · intro h
        obtain ⟨B, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩ := Set.mem_iUnion₂.1 h
        exact (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb (hsub A hA) (hS A hA).2.2.2 ht ht0 h1).1
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
    obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
    have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
    subst e
    obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
    obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
    obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
    have k₁' := mem_spec_normalizedBlowupChart_of_dominates hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
    have hOl : IsLocalSubalgebra O := (hb.val hO).1
    exact (hb.centre hOl ((le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩
  · rintro O hO ⟨R, hR, hd⟩
    obtain ⟨hOl, hOn, hOp⟩ := hb.val hO
    obtain ⟨-, -, T, hTf, ⟨f, hfT, -⟩, hT⟩ := hi.at_pt (isOpenIn_self hv hW) hJ hR
    obtain ⟨g, -, hg⟩ := hOp T hTf ⟨f, hfT⟩
    exact exists_mem_normalizedBlowup_of_dominates hb hv hi hW hJ hR hOl hOn hd ⟨g, by rw [hT, spanIn_spanIn hd.1]; exact hg⟩
  · rintro R' ⟨R, hR, j, hj, hj0, N, rfl, hN, hd⟩
    have hloc : IsLocalSubalgebra R' := (hb.spec_iff.1 hN).1
    refine ⟨j, Set.Subset.antisymm ?_ ?_⟩
    · unfold pullback spanIn
      intro x hx
      refine Submodule.span_le.2 ?_ hx
      rintro y ⟨R₀, hR₀, hd₀, hy⟩
      have e : R₀ = R := hv.dom_eq hW hR₀ hR hloc hd₀ hd
      subst e
      have : y / j ∈ R' := le_of_mem_spec hN (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)))
      exact Submodule.mem_span_singleton.2 ⟨⟨y / j, this⟩, by show y / j * j = y; exact div_mul_cancel₀ y hj0⟩
    · unfold pullback spanIn
      intro x hx
      exact Submodule.span_mono (Set.singleton_subset_iff.2
        (show j ∈ {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R} from ⟨R, hR, hd, hj⟩)) hx
  · intro j G hGW hGJ R' h
    obtain ⟨s, -, hch, hWe⟩ := hv.inv_cover hW hGW
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
    have hR' := hR
    rw [hWe] at hR'
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
    have hsub : spec A ⊆ W := fun x hx => by rw [hWe]; exact Set.mem_biUnion hA hx
    obtain ⟨S, hSf, hgen, hhom, -, -⟩ := hi.inv_fin hJ hGJ (hch A hA).1 (hch A hA).2 hsub
    obtain ⟨t, ht, ht0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem_normalizedBlowup hb hv hW hsub hgen.2 h ((le_of_mem_spec hRA).trans hd.1)
    have hc := isAffineChart_normalizedBlowupChart hnf hni hg (s := t) (hch A hA).1 hSf
    exact ⟨normalizedBlowupChart A S t, hc.1, hc.2 G (hch A hA).2 hhom (hhom t ht), h1,
      fun R'' h'' => (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb hsub hgen.2 ht ht0 h'').1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties

end NormalizedBlowupSeparated

end NormalizedBlowupSeparated

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupProperties_of_normalization (hb : SubalgebraSpecProperties k) (hg : GradedSubalgebraProperties k) (hi : IdealSheafProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) : NormalizedBlowupProperties k :=
  have hv : VarietyProperties k := varietyProperties_of_subalgebraSpecProperties k hb hg
  { blc_chart := fun hA hS => isAffineChart_normalizedBlowupChart hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hS
    var := fun hW hJ => isNormalSeparatedVariety_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_mem_normalizedBlowup_of_dominates hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt hb hv hi hW hJ hR
    res := fun hW hJ hV => normalizedBlowup_of_isOpenIn hb hv hnf hni hg hW hJ hV
    congr := fun h => normalizedBlowup_congr_of_eqOn h }

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
