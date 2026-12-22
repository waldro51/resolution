module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocallyGeneratedIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HomogeneousLocalizationAway

@[expose] public section

section CoherentIdealPullback

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

theorem isCoherentIdeal_of_forall_isGeneratedOn (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K}, (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → IsCoherentIdeal W J := by
  intro K _ _ W J h chart hA0 hW
  have hgen := eq_spanIn_sectionsOnChart_of_isLocallyGeneratedAway hB (P := fun _ => True) hA0 (fun _ _ _ _ => trivial) trivial (fun R hR => by
    obtain ⟨A, S, hA, hRA, hGen, -⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hfu, hgu, heq⟩ := hB.refine hA0 hA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, trivial, S, ?_, fun _ _ => trivial, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradedSubalgebraProperties.le_localizationAway A g (hGen.1 hx)
    · rw [heq, mem_spec_localizationAway_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  obtain ⟨hN, -⟩ := hB.chart hA0
  obtain ⟨T, hTs, hTf, hTeq⟩ :=
    hB.fin_span hN (show {x | x ∈ sectionsOnChart chart J ∧ True} ⊆ chart from fun x hx => hx.1.1)
  have hJ : ∀ R ∈ spec chart, J R = spanIn R T := fun R hR => by
    rw [hgen R hR, ← spanIn_spanIn (le_of_mem_spec hB hR), ← hTeq, spanIn_spanIn (le_of_mem_spec hB hR)]
  refine ⟨T, hTf, fun x hx => (hTs hx).1.1, ?_, hJ⟩
  have htop : (⊤ : Subalgebra k K) ∈ spec chart := hB.top hA0.2.1
  obtain ⟨A, S, -, hRA, hGen, f, hfS, hf0⟩ := h ⊤ (hW htop)
  by_contra hne
  push Not at hne
  have hfJ : f ∈ J ⊤ := by rw [hGen.2 ⊤ hRA]; exact subset_spanIn _ _ hfS
  rw [hJ ⊤ htop] at hfJ
  have e : Submodule.span (⊤ : Subalgebra k K) T = ⊥ := Submodule.span_eq_bot.2 hne
  have hfJ' : f ∈ Submodule.span (⊤ : Subalgebra k K) T := hfJ
  rw [e] at hfJ'
  exact hf0 ((Submodule.mem_bot _).1 hfJ')

theorem sectionsOnChart_eq_spanIn_of_isGeneratedOn (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K]
    {A : Subalgebra k K} {J : IdealSheaf k K} {S}, IsGeneratedOn A J S → sectionsOnChart A J = spanIn A S ∧ IsGeneratedOn A J (sectionsOnChart A J) := by
  intro K _ _ A J S h
  have e : sectionsOnChart A J = spanIn A S := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      rw [hB.span_local]; intro R hR; rw [← h.2 R hR]; exact hx R hR
    · intro hx
      refine ⟨spanIn_subset_of_subset h.1 hx, fun R hR => ?_⟩
      rw [h.2 R hR]; exact spanIn_subset_spanIn_of_le (le_of_mem_spec hB hR) S hx
  refine ⟨e, ⟨?_, fun R hR => ?_⟩⟩
  · rw [e]; exact spanIn_subset_of_subset h.1
  · rw [e, spanIn_spanIn (le_of_mem_spec hB hR)]; exact h.2 R hR

theorem eq_spanIn_finite_of_isCoherentIdeal (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K} {R}, IsOpenIn W W → IsCoherentIdeal W J → R ∈ W →
    J R ⊆ R ∧ spanIn R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  intro K _ _ W J R hW hJ hR
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ A hA hAW
  have hAR := le_of_mem_spec hB hRA
  rw [hS R hRA]
  exact ⟨spanIn_subset_of_subset (fun x hx => hAR (hSA hx)), spanIn_spanIn le_rfl S, S, hSf, hS0, rfl⟩

theorem isHomogeneousIdeal_of_forall_isGeneratedOn (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : TorusGrading k K j} {W : BirationalSpace k K} {J : IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ G.IsGradedSubalgebra A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousIdeal W J := by
  intro K _ _ j G W J h chart hA0 hGA0 hW
  have hgen := eq_spanIn_sectionsOnChart_of_isLocallyGeneratedAway hB (P := IsHomogeneous G) hA0 (fun _ _ => GradedSubalgebraProperties.isHomogeneous_mul) (GradedSubalgebraProperties.isHomogeneous_one G) (fun R hR => by
    obtain ⟨A, S, hA, hGA, hRA, hGen, hH⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hHf, -, hfu, hgu, heq, -⟩ := hG.refine hA0 hA hGA0 hGA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, hHf, S, ?_, hH, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradedSubalgebraProperties.le_localizationAway A g (hGen.1 hx)
    · rw [heq, mem_spec_localizationAway_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  exact ⟨{x | x ∈ sectionsOnChart chart J ∧ IsHomogeneous G x}, fun x hx => hx.1.1, fun x hx => hx.2, hgen⟩

theorem exists_finite_homogeneous_isGeneratedOn (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : TorusGrading k K j} {W : BirationalSpace k K} {J : IdealSheaf k K} {A},
    IsCoherentIdeal W J → G.IsHomogeneousIdeal W J → IsAffineChart A → G.IsGradedSubalgebra A → spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro K _ _ j G W J A hJ hGJ hA hGA hW
  obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hW
  obtain ⟨S', -, hS'A, ⟨f, hfS', hf0⟩, hS'⟩ := hJ A hA hW
  obtain ⟨hN, -⟩ := hB.chart hA
  obtain ⟨T, hTS, hTf, hTeq⟩ := hB.fin_span hN hSA
  have hsec := (sectionsOnChart_eq_spanIn_of_isGeneratedOn hB hG hV ⟨hSA, hS⟩).1
  have hsec' := (sectionsOnChart_eq_spanIn_of_isGeneratedOn hB hG hV ⟨hS'A, hS'⟩).1
  have hfT : f ∈ spanIn A T := by rw [hTeq, ← hsec, hsec']; exact subset_spanIn _ _ hfS'
  refine ⟨T \ {0}, hTf.subset Set.sdiff_subset, ⟨fun x hx => hSA (hTS hx.1), fun R hR => ?_⟩,
    fun x hx => hSH x (hTS hx.1), fun x hx => hx.2, ?_⟩
  · rw [hS R hR, ← spanIn_spanIn (le_of_mem_spec hB hR), ← hTeq, spanIn_spanIn (le_of_mem_spec hB hR)]
    exact (congrArg (fun N : Submodule R K => (N : Set K)) Submodule.span_sdiff_singleton_zero).symm
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have e : Submodule.span A T = ⊥ := Submodule.span_eq_bot.2 fun x hx => Set.mem_singleton_iff.1 (hne hx)
    have hfT' : f ∈ Submodule.span A T := hfT
    rw [e] at hfT'
    exact hf0 ((Submodule.mem_bot _).1 hfT')

theorem eq_spanIn_of_le (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K} {R R'}, IsNormalSeparatedVariety W → IsCoherentIdeal W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = spanIn R' (J R) := by
  intro K _ _ W J R R' hW hJ hR hR' hle
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  have hR'A := hV.chart_mem hW hAW hR' ((le_of_mem_spec hB hRA).trans hle)
  rw [hS R hRA, hS R' hR'A, spanIn_spanIn hle]

theorem isOpenIn_self_of_isNormalSeparatedVariety (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem pullback_eq_spanIn_of_dominates (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K} {R S}, IsNormalSeparatedVariety W → R ∈ W → IsLocalSubalgebra S →
    Dominates S R → pullback W J S = spanIn S (J R) := by
  intro K _ _ W J R S hW hR hS hSR
  show spanIn S _ = spanIn S _
  congr 1
  ext f
  constructor
  · rintro ⟨R0, hR0, hd, hf⟩
    rw [hV.dom_eq hW hR0 hR hS hd hSR] at hf; exact hf
  · intro hf; exact ⟨R, hR, hSR, hf⟩

theorem pullback_apply_of_mem (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K} {R}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → R ∈ W → pullback W J R = J R := by
  intro K _ _ W J R hW hJ hR
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  rw [pullback_eq_spanIn_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) ⟨le_rfl, fun _ h => h⟩]
  exact (eq_spanIn_finite_of_isCoherentIdeal hB hG hV (isOpenIn_self_of_isNormalSeparatedVariety hV hW) hJ hR).2.1

theorem pullback_pullback (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K]
    {W W' : BirationalSpace k K} {J : IdealSheaf k K} {S}, IsNormalSeparatedVariety W → IsNormalSeparatedVariety W' →
    LiesOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W J) S = pullback W J S := by
  intro K _ _ W W' J S hW hW' hO hS ⟨R', hR', hSR'⟩
  obtain ⟨R, hR, hR'R⟩ := hO R' hR'
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW' hR'
  rw [pullback_eq_spanIn_of_dominates hB hG hV hW' hR' hS hSR', pullback_eq_spanIn_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) hR'R,
    pullback_eq_spanIn_of_dominates hB hG hV hW hR hS (dominates_trans hSR' hR'R), spanIn_spanIn hSR'.1]

theorem pullback_mulIdeal_addIdeal_powIdeal (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {I J : IdealSheaf k K} {S}, IsNormalSeparatedVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Dominates S R) → pullback W (mulIdeal I J) S = mulIdeal (pullback W I) (pullback W J) S ∧
    pullback W (addIdeal I J) S = addIdeal (pullback W I) (pullback W J) S ∧ ∀ n, pullback W (powIdeal I n) S = powIdeal (pullback W I) n S := by
  intro K _ _ W I J S hW hS ⟨R, hR, hSR⟩
  have e : ∀ X : IdealSheaf k K, pullback W X S = spanIn S (X R) := fun X => pullback_eq_spanIn_of_dominates hB hG hV hW hR hS hSR
  have hP : ∀ X : IdealSheaf k K, Submodule.span S (pullback W X S) = Submodule.span S (X R) := fun X => by
    rw [e]; exact Submodule.span_eq _
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [mulIdeal_eq_mul_span, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_mulIdeal hSR.1 I J)
  · rw [addIdeal_eq_sup_span, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_addIdeal hSR.1 I J)
  · show pullback W (powIdeal I n) S = ((Submodule.span S (pullback W I S) ^ n : Submodule S K) : Set K)
    rw [hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_powIdeal hSR.1 I n)

theorem pullback_eq_spanIn_of_spec_subset (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K} {A B : Subalgebra k K} {S : Set K} (hW : IsNormalSeparatedVariety W) (hAW : spec A ⊆ W)
    (hS : ∀ Q ∈ spec A, J Q = spanIn Q S) (hAB : A ≤ B) :
    ∀ P ∈ spec B, pullback W J P = spanIn P S := by
  intro P hP
  have hPl := isLocalSubalgebra_of_mem_spec hB hP
  obtain ⟨Q, ⟨hQA, hPQ⟩, -⟩ := hB.centre hPl (hAB.trans (le_of_mem_spec hB hP))
  rw [pullback_eq_spanIn_of_dominates hB hG hV hW (hAW hQA) hPl hPQ, hS Q hQA, spanIn_spanIn hPQ.1]

theorem isCoherentIdeal_pullback (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K]
    {W W' : BirationalSpace k K} {J : IdealSheaf k K}, IsNormalSeparatedVariety W → IsOpenIn W' W' →
    LiesOver W' W → IsCoherentIdeal W J → IsCoherentIdeal W' (pullback W J) ∧ (∀ π, IsCosupportedIn W J π → IsCosupportedIn W' (pullback W J) (pullback W π)) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsCoveredByGradedCharts W' → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W' (pullback W J) := by
  intro K _ _ W W' J hW hW' hO hJ
  refine ⟨?_, fun π hπ => ?_, fun {j} G hGW hGW' hGJ => ?_⟩
  · apply isCoherentIdeal_of_forall_isGeneratedOn hB hG hV
    intro R' hR'
    obtain ⟨A'', hA'', hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    obtain ⟨S, -, hSA, hS0, hS⟩ := hJ A hA hAW
    have hAR' : A ≤ R' := (le_of_mem_spec hB hRA).trans hR'R.1
    obtain ⟨t, ht⟩ := hA.1
    have htA : (t : Set K) ⊆ A := fun x hx => by rw [← ht]; exact Algebra.subset_adjoin hx
    obtain ⟨f, hf, hfu, htf⟩ := hB.spread hR'A'' t.finite_toSet (fun x hx => hAR' (htA hx))
    have hAB : A ≤ localizationAway A'' f := by rw [← ht]; exact Algebra.adjoin_le htf
    exact ⟨localizationAway A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, (mem_spec_localizationAway_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      ⟨fun x hx => hAB (hSA hx), pullback_eq_spanIn_of_spec_subset hB hG hV hW hAW hS hAB⟩, hS0⟩
  · intro R' hR'
    obtain ⟨A'', -, hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    have hl := isLocalSubalgebra_of_mem_spec hB hR'A''
    rw [pullback_eq_spanIn_of_dominates hB hG hV hW hR hl hR'R, pullback_eq_spanIn_of_dominates hB hG hV hW hR hl hR'R]
    have key : ∀ y ∈ π R, y ∈ R' ∧ ∃ n : ℕ, y ^ n ∈ Submodule.span R' (spanIn R' (J R)) := fun y hy => by
      obtain ⟨hyR, n, hn⟩ := hπ R hR hy
      exact ⟨hR'R.1 hyR, n, subset_spanIn R' _ (spanIn_subset_spanIn_of_le hR'R.1 _ hn)⟩
    intro x hx
    exact exists_pow_mem_of_mem_span R' _ key x hx
  · apply isHomogeneousIdeal_of_forall_isGeneratedOn hB hG hV
    intro R' hR'
    obtain ⟨A'', hA'', hGA'', hR'A'', -⟩ := hGW' R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hR
    obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hAW
    have hAR' : A ≤ R' := (le_of_mem_spec hB hRA).trans hR'R.1
    obtain ⟨f, hf, hHf, hfu, hAB⟩ := hG.spread hGA'' hGA hA.1 hR'A'' hAR'
    exact ⟨localizationAway A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, GradedSubalgebraProperties.isGradedSubalgebra_localizationAway G hGA'' hHf,
      (mem_spec_localizationAway_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      ⟨fun x hx => hAB (hSA hx), pullback_eq_spanIn_of_spec_subset hB hG hV hW hAW hS hAB⟩, hSH⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals

end CoherentIdealPullback

section CoherentIdealOperations

section NonUnitsLocus

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem setOf_mem_nonUnitsIn_compl_eq_radicalIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {A : Subalgebra k K} (hA : IsAffineChart A) (hAW : spec A ⊆ W) {T : Set K} (hT : ∀ h ∈ T, h ∈ A ∧ spec (localizationAway A h) ⊆ V)
    (hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ T, IsUnitIn R' h) {R : Subalgebra k K} (hR : R ∈ spec A) :
    {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonUnitsIn R'} = radicalIn R (spanIn R T) := by
  have hRW : R ∈ W := hAW hR
  have hTA : T ⊆ A := fun h hh => (hT h hh).1
  have hTR : T ⊆ R := fun h hh => le_of_mem_spec hR (hTA hh)
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    refine ⟨hfR, ?_⟩
    have hrad : (⟨f, hfR⟩ : R) ∈ (spanIdeal R T).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hP1, hP⟩
      have hR'spec : localizationAt R P ∈ spec R := ⟨P, hP, rfl⟩
      obtain ⟨hR'W, hRR'⟩ := (hV.gen hW hRW).1 hR'spec
      by_contra hfP
      have hR'V : localizationAt R P ∈ V := by
        by_contra hnV
        exact (hf _ hR'W hRR' hnV).2 (isUnitIn_localizationAt hfP)
      obtain ⟨h, hhT, hhU⟩ := hcov _ (hB.trans hR hR'spec) hR'V
      exact not_mem_of_isUnitIn_localizationAt hP (c := ⟨h, hTR hhT⟩) hhU
        (hP1 (Ideal.subset_span (show ((⟨h, hTR hhT⟩ : R) : K) ∈ T from hhT)))
    obtain ⟨n, hn⟩ := hrad
    exact ⟨n, by rw [spanIn_spanIn]; simpa using (mem_spanIn_iff hTR).2 hn⟩
  · rintro f ⟨hfR, n, hn⟩
    rw [spanIn_spanIn] at hn
    refine ⟨hfR, fun R' hR'W hRR' hR'V => ⟨hRR' hfR, fun hU => ?_⟩⟩
    have hR'spec : R' ∈ spec R := (hV.gen hW hRW).2 ⟨hR'W, hRR'⟩
    have hR'A : R' ∈ spec A := hB.trans hR hR'spec
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    have hUn : IsUnitIn R' (f ^ n) :=
      ⟨pow_mem hU.1 n, pow_ne_zero n hU.2.1, by rw [← inv_pow]; exact pow_mem hU.2.2 n⟩
    have hn' : f ^ n ∈ spanIn R' T := spanIn_subset_spanIn_of_le hRR' (subset_spanIn R' T) hn
    by_cases hex : ∃ h ∈ T, IsUnitIn R' h
    · obtain ⟨h, hhT, hhU⟩ := hex
      have hsp := (hB.away_chart hA (hTA hhT) hhU.2.1).2
      have : R' ∈ spec (localizationAway A h) := by rw [hsp]; exact ⟨hR'A, hhU⟩
      exact hR'V ((hT h hhT).2 this)
    · push Not at hex
      have hsub : spanIn R' T ⊆ nonUnitsIn R' := by
        rw [← hB.nonU_add hloc]
        exact spanIn_subset_spanIn_of_le le_rfl fun h hh => subset_spanIn _ _ ⟨hRR' (hTR hh), hex h hh⟩
      exact (hsub hn').2 hUn

theorem exists_finite_spanIn_eq (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} (hA : IsAffineChart A) {P : Set K} (hP : P ⊆ A)
    (hne : ∃ f ∈ P, f ≠ 0) : ∃ S : Set K, S.Finite ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ spec A, spanIn R P = spanIn R S := by
  obtain ⟨S₀, hS₀, hfin, hspan⟩ := hB.fin_span (hB.chart hA).1 hP
  obtain ⟨f, hf, hf0⟩ := hne
  have hsub : insert f S₀ ⊆ P := Set.insert_subset hf hS₀
  have hS : spanIn A (insert f S₀) = spanIn A P := by
    apply Set.Subset.antisymm (spanIn_subset_spanIn_of_le le_rfl (hsub.trans (subset_spanIn _ _)))
    rw [← hspan]; exact spanIn_subset_spanIn_of_le le_rfl ((Set.subset_insert _ _).trans (subset_spanIn _ _))
  refine ⟨insert f S₀, hfin.insert f, hsub.trans hP, ⟨f, Set.mem_insert _ _, hf0⟩, fun R hR => ?_⟩
  rw [← spanIn_spanIn_of_le (le_of_mem_spec hR) P, ← hS, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem exists_isUnitIn_not_isUnitIn_of_not_le (hB : SubalgebraSpecProperties k) {A R ξ : Subalgebra k K} (hAξ : A ≤ ξ) (hR : R ∈ spec A) (hnot : ¬ R ≤ ξ) :
    ∃ a ∈ A, ¬ IsUnitIn ξ a ∧ IsUnitIn R a := by
  by_contra hc
  push Not at hc
  apply hnot
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 x hx
  have hbξ : IsUnitIn ξ b := by
    by_contra hnb; exact hc b hb hnb hbU
  rw [div_eq_mul_inv]
  exact mul_mem (hAξ ha) hbξ.2.2

theorem setOf_mem_nonUnitsIn_eq_spanIn (hB : SubalgebraSpecProperties k) {A R ξ : Subalgebra k K} (hAξ : A ≤ ξ) (hξA : ξ ∈ spec A) (hR : R ∈ spec A) :
    {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonUnitsIn ξ)} = spanIn R {a | a ∈ A ∧ ¬ IsUnitIn ξ a} := by
  have hlocξ : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξA).1
  have hAR := le_of_mem_spec hR
  have hPξ : {a | a ∈ A ∧ ¬ IsUnitIn ξ a} ⊆ nonUnitsIn ξ := fun a ha => ⟨hAξ ha.1, ha.2⟩
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, hf⟩
    by_cases hRξ : R ≤ ξ
    · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 f hfR
      have hb0 : b ≠ 0 := hbU.2.1
      have e : b * (a / b) = a := by field_simp
      have haP : ¬ IsUnitIn ξ a := by
        have : b * (a / b) ∈ nonUnitsIn ξ := by
          rw [← hB.nonU_add hlocξ]
          exact Submodule.smul_mem (span ξ (nonUnitsIn ξ)) (⟨b, hRξ (hAR hb)⟩ : ξ) (subset_spanIn _ _ (hf hRξ))
        rw [e] at this; exact this.2
      exact mem_spanIn_of_mul_mem hb0 hbU.2.2 (by rw [e]; exact subset_spanIn _ _ ⟨ha, haP⟩)
    · obtain ⟨a, ha, haξ, haU⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hB hAξ hR hRξ
      have h1 : (1 : K) ∈ spanIn R {a | a ∈ A ∧ ¬ IsUnitIn ξ a} :=
        mem_spanIn_of_mul_mem haU.2.1 haU.2.2 (by rw [mul_one]; exact subset_spanIn _ _ ⟨ha, haξ⟩)
      have := Submodule.smul_mem (span R {a | a ∈ A ∧ ¬ IsUnitIn ξ a}) (⟨f, hfR⟩ : R) h1
      have e : ((⟨f, hfR⟩ : R) • (1 : K) : K) = f := by show f * 1 = f; rw [mul_one]
      rw [e] at this; exact this
  · intro x hx
    refine ⟨spanIn_subset (by exact fun a ha => hAR ha.1) hx, fun hRξ => ?_⟩
    rw [← hB.nonU_add hlocξ]
    exact spanIn_subset_spanIn_of_le hRξ (hPξ.trans (subset_spanIn _ _)) hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings

end NonUnitsLocus

section CoherentIdealOperations

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings Submodule
open scoped Pointwise
universe u
variable (k : Type u) [Field k]

theorem isCoherentIdeal_mulIdeal_addIdeal_radicalIdeal (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {I J : IdealSheaf k K}, IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsCoherentIdeal W (mulIdeal I J) ∧ IsCoherentIdeal W (addIdeal I J) ∧ (∀ n, IsCoherentIdeal W (powIdeal I n)) ∧ IsCoherentIdeal W (radicalIdeal I) ∧ IsCoherentIdeal W unitIdeal := by
  intro K _ _ W I J hI hJ
  refine ⟨fun A hA hAW => ?_, fun A hA hAW => ?_, fun n A hA hAW => ?_, fun A hA hAW => ?_, fun A hA hAW => ?_⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    obtain ⟨S₂, f2, s2, ⟨b, hb, hb0⟩, e2⟩ := hJ A hA hAW
    exact ⟨S₁ * S₂, f1.mul f2, mul_subset_of_subset s1 s2, ⟨a * b, Set.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩,
      fun R hR => mulIdeal_eq_spanIn_mul (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    obtain ⟨S₂, f2, s2, -, e2⟩ := hJ A hA hAW
    exact ⟨S₁ ∪ S₂, f1.union f2, Set.union_subset s1 s2, ⟨a, Or.inl ha, ha0⟩, fun R hR => addIdeal_eq_spanIn_union (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    exact ⟨S₁ ^ n, finite_pow f1 n, pow_subset_of_subset s1 n, ⟨a ^ n, Set.pow_mem_pow ha, pow_ne_zero n ha0⟩,
      fun R hR => powIdeal_eq_spanIn_pow (e1 R hR) n⟩
  · obtain ⟨S₁, -, s1, nz, e1⟩ := hI A hA hAW
    obtain ⟨S, fS, sS, nzS, eS⟩ := exists_finite_radicalIn_eq_spanIn hB hA s1 nz
    exact ⟨S, fS, sS, nzS, fun R hR => by show radicalIn R (I R) = _; rw [e1 R hR, eS R hR]⟩
  · exact ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A), ⟨1, rfl, one_ne_zero⟩,
      fun R _ => (spanIn_one R).symm⟩

theorem isHomogeneousIdeal_mulIdeal_addIdeal_radicalIdeal (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : TorusGrading k K j} {W : BirationalSpace k K} {I J : IdealSheaf k K},
    IsCoherentIdeal W I → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (mulIdeal I J) ∧ G.IsHomogeneousIdeal W (addIdeal I J) ∧ (∀ n, G.IsHomogeneousIdeal W (powIdeal I n)) ∧
    G.IsHomogeneousIdeal W (radicalIdeal I) ∧ G.IsHomogeneousIdeal W unitIdeal := by
  intro K _ _ j G W I J _ hI hJ
  refine ⟨fun A hA hGA hAW => ?_, fun A hA hGA hAW => ?_, fun n A hA hGA hAW => ?_, fun A hA hGA hAW => ?_,
    fun A hA hGA hAW => ?_⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
    exact ⟨S₁ * S₂, mul_subset_of_subset s1 s2, isHomogeneous_mul G h1 h2, fun R hR => mulIdeal_eq_spanIn_mul (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
    refine ⟨S₁ ∪ S₂, Set.union_subset s1 s2, fun f hf => ?_, fun R hR => addIdeal_eq_spanIn_union (e1 R hR) (e2 R hR)⟩
    rcases hf with hf | hf
    · exact h1 f hf
    · exact h2 f hf
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    exact ⟨S₁ ^ n, pow_subset_of_subset s1 n, isHomogeneous_pow G h1 n, fun R hR => powIdeal_eq_spanIn_pow (e1 R hR) n⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    refine ⟨{y | y ∈ radicalIn A S₁ ∧ IsHomogeneous G y}, fun y hy => hy.1.1, fun y hy => hy.2, fun R hR => ?_⟩
    show radicalIn R (I R) = _
    rw [e1 R hR, radicalIn_spanIn_of_mem_spec hB hR s1]
    exact (congrArg (spanIn R) (radicalIn_eq_spanIn_homogeneous hG hGA s1 h1)).trans (spanIn_spanIn_of_le (ChartGradings.le_of_mem_spec hR) _)
  · exact ⟨{1}, Set.singleton_subset_iff.2 (one_mem A), fun f hf => ⟨0, (Set.mem_singleton_iff.1 hf) ▸ G.one⟩,
      fun R _ => (spanIn_one R).symm⟩

theorem isCosupportedIn_mulIdeal_addIdeal_powIdeal (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {I J π : IdealSheaf k K}, IsOpenIn W W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsCosupportedIn W I π → (IsCosupportedIn W J π → IsCosupportedIn W (mulIdeal I J) π) ∧ IsCosupportedIn W (addIdeal I J) π ∧ IsCosupportedIn W (addIdeal J I) π ∧
    (∀ n, IsCosupportedIn W (powIdeal I n) π) ∧ IsCosupportedIn W (radicalIdeal I) π ∧ IsCosupportedIn W I I := by
  intro K _ _ W I J π hW hI _ hc
  refine ⟨fun hc' R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun n R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
  · rintro f hf
    obtain ⟨hfR, a, ha⟩ := hc R hR hf
    obtain ⟨-, b, hb⟩ := hc' R hR hf
    refine ⟨hfR, a + b, ?_⟩
    show f ^ (a + b) ∈ (span R (mulIdeal I J R) : Set K)
    rw [span_mulIdeal le_rfl, pow_add]
    exact Submodule.mul_mem_mul ha hb
  · exact (hc R hR).trans (radicalIn_subset_radicalIn fun x hx => ChartGradings.subset_spanIn _ _ (ChartGradings.subset_spanIn _ _ (Or.inl hx)))
  · exact (hc R hR).trans (radicalIn_subset_radicalIn fun x hx => ChartGradings.subset_spanIn _ _ (ChartGradings.subset_spanIn _ _ (Or.inr hx)))
  · rintro f hf
    obtain ⟨hfR, a, ha⟩ := hc R hR hf
    refine ⟨hfR, a * n, ?_⟩
    rw [pow_mul]
    exact ChartGradings.subset_spanIn _ _ (Submodule.pow_mem_pow _ ha n)
  · exact (hc R hR).trans (subset_radicalIn fun x hx => hx.1)
  · exact subset_radicalIn (idealSheaf_apply_subset hW hI hR)

theorem exists_powIdeal_subset_of_isCosupportedIn (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J π : IdealSheaf k K}, IsNormalSeparatedVariety W → IsCoherentIdeal W J → IsCoherentIdeal W π →
    IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, powIdeal π M R ⊆ J R := by
  intro K _ _ W J π hWv hJ hπ hc
  obtain ⟨⟨s, hsf, -, hsc, hW⟩, -⟩ := hWv
  have key : ∀ A ∈ s, ∃ N : ℕ, ∀ M ≥ N, ∀ R ∈ spec A, powIdeal π M R ⊆ J R := by
    intro A hA
    have hAW : spec A ⊆ W := fun R hR => hW ▸ Set.mem_biUnion hA hR
    obtain ⟨Sπ, fπ, sπ, -, eπ⟩ := hπ A (hsc A hA) hAW
    obtain ⟨SJ, -, sJ, -, eJ⟩ := hJ A (hsc A hA) hAW
    obtain ⟨N, hN⟩ := exists_pow_spanIn_subset_of_subset_radicalIn hB fπ sπ sJ fun R hR => by
      rw [← eπ R hR, ← eJ R hR]; exact hc R (hAW hR)
    exact ⟨N, fun M hM R hR => by rw [powIdeal_eq_spanIn_pow (eπ R hR), eJ R hR]; exact hN M hM R hR⟩
  choose! N hN using key
  refine ⟨hsf.toFinset.sup N, fun M hM R hR => ?_⟩
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hN A hA M ((Finset.le_sup (hsf.mem_toFinset.2 hA)).trans hM) R hRA

theorem isOpenIn_setOf_one_mem_and_isPrincipalAt (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {J : IdealSheaf k K}, IsOpenIn W W → IsCoherentIdeal W J →
    IsOpenIn {R ∈ W | (1 : K) ∈ J R} W ∧ IsOpenIn {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByGradedCharts {R ∈ W | (1 : K) ∈ J R} := by
  intro K _ _ W J hW hJ
  refine ⟨⟨fun R hR => hR.1, fun R ⟨hRW, h1⟩ => ?_⟩, ⟨fun R hR => hR.1, fun R ⟨hRW, g, hg⟩ => ?_⟩,
    fun G hGW hGJ R ⟨hRW, h1⟩ => ?_⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨S, -, -, -, e⟩ := hJ A hA hAW
    rw [e R hRA] at h1
    obtain ⟨b, hb, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hRA).2).1 h1
    obtain ⟨f1, f2, f3⟩ := prod_mem_isUnitIn_and_mem_spanIn_of_le {1} (fun _ => b) S (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨hb, hbU, hbS⟩)
    obtain ⟨c1, c2, c3⟩ := isAffineChart_localizationAway_and_spec_subset hB hA hAW hRA f1 f2 (fun R' => (1 : K) ∈ J R') fun R' hR'A hle => by
      rw [e R' hR'A]; exact f3 R' hle 1 (Finset.mem_singleton_self 1)
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨S, hSf, -, -, e⟩ := hJ A hA hAW
    have hgS : g ∈ spanIn R S := by rw [← e R hRA, hg]; exact ChartGradings.subset_spanIn _ _ rfl
    obtain ⟨b, hb, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hRA).2).1 hgS
    have hs : ∀ s ∈ hSf.toFinset, ∃ c, c ∈ A ∧ IsUnitIn R c ∧ c * s ∈ spanIn A {g} := fun s hs =>
      (hB.span_loc (hB.spec_iff.1 hRA).2).1 (by rw [← hg, e R hRA]; exact ChartGradings.subset_spanIn _ _ (hSf.mem_toFinset.1 hs))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_isUnitIn_and_mem_spanIn_of_le {g} (fun _ => b) S (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨hb, hbU, hbS⟩)
    obtain ⟨q1, q2, q3⟩ := prod_mem_isUnitIn_and_mem_spanIn_of_le hSf.toFinset c {g} hc
    have le1 := localizationAway_le_localizationAway_mul (A := A) p2.2.1 q1 q2.2.1
    have le2 := localizationAway_le_localizationAway_mul (A := A) q2.2.1 p1 p2.2.1
    rw [mul_comm] at le2
    have hU : IsUnitIn R ((∏ t ∈ {g}, (fun _ => b) t) * ∏ t ∈ hSf.toFinset, c t) :=
      ⟨mul_mem p2.1 q2.1, mul_ne_zero p2.2.1 q2.2.1, by rw [mul_inv]; exact mul_mem p2.2.2 q2.2.2⟩
    obtain ⟨c1, c2, c3⟩ := isAffineChart_localizationAway_and_spec_subset hB hA hAW hRA (mul_mem p1 q1) hU (fun R' => IsPrincipalAt J R')
      fun R' hR'A hle => ⟨g, by
        rw [e R' hR'A]
        apply Set.Subset.antisymm
        · exact ChartGradings.spanIn_subset_spanIn_of_le le_rfl fun s hs => q3 R' (le2.trans hle) s (hSf.mem_toFinset.2 hs)
        · exact ChartGradings.spanIn_subset_spanIn_of_le le_rfl (Set.singleton_subset_iff.2 (p3 R' (le1.trans hle) g (Finset.mem_singleton_self g)))⟩
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hRW
    obtain ⟨S, -, hS, e⟩ := hGJ A hA hGA hAW
    rw [e R hRA] at h1
    obtain ⟨h, hh, hhom, hhU, hhS⟩ := hG.denom hGA hRA hS ⟨0, G.one⟩ h1
    obtain ⟨c1, c2, c3⟩ := isAffineChart_localizationAway_and_spec_subset hB hA hAW hRA hh hhU (fun R' => (1 : K) ∈ J R') fun R' hR'A hle => by
      rw [e R' hR'A]
      exact mem_spanIn_of_mul_mem hhU.2.1 (hle (Algebra.subset_adjoin (Or.inr rfl)))
        (ChartGradings.spanIn_subset_spanIn_of_le ((le_localizationAway A h).trans hle) (ChartGradings.subset_spanIn _ _) hhS)
    exact ⟨_, c1, isHomogeneousSubalgebra_localizationAway hG hGA hhom, c2, c3⟩

theorem isOpenIn_setOf_subset (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    {I J : IdealSheaf k K}, IsOpenIn W W → IsCoherentIdeal W I → IsCoherentIdeal W J →
    IsOpenIn {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsCoveredByGradedCharts {R ∈ W | I R ⊆ J R} := by
  intro K _ _ W I J hW hI hJ
  refine ⟨⟨fun R hR => hR.1, fun R ⟨hRW, hle⟩ => ?_⟩, fun G hGW hGI hGJ R ⟨hRW, hle⟩ => ?_⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨SI, hSf, -, -, eI⟩ := hI A hA hAW
    obtain ⟨SJ, -, -, -, eJ⟩ := hJ A hA hAW
    have hs : ∀ s ∈ hSf.toFinset, ∃ c, c ∈ A ∧ IsUnitIn R c ∧ c * s ∈ spanIn A SJ := fun s hs =>
      (hB.span_loc (hB.spec_iff.1 hRA).2).1 (by
        rw [← eJ R hRA]; exact hle (by rw [eI R hRA]; exact ChartGradings.subset_spanIn _ _ (hSf.mem_toFinset.1 hs)))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_isUnitIn_and_mem_spanIn_of_le hSf.toFinset c SJ hc
    obtain ⟨c1, c2, c3⟩ := isAffineChart_localizationAway_and_spec_subset hB hA hAW hRA p1 p2 (fun R' => I R' ⊆ J R') fun R' hR'A hle' => by
      rw [eI R' hR'A, eJ R' hR'A]; exact ChartGradings.spanIn_subset_spanIn_of_le le_rfl fun s hs => p3 R' hle' s (hSf.mem_toFinset.2 hs)
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hRW
    obtain ⟨SI, sI, hI', eI⟩ := hGI A hA hGA hAW
    obtain ⟨SJ, -, hJ', eJ⟩ := hGJ A hA hGA hAW
    obtain ⟨T, hTS, hTf, hTspan⟩ := hB.fin_span (hB.chart hA).1 sI
    have eT : ∀ R' ∈ spec A, I R' = spanIn R' T := fun R' hR' => by
      rw [eI R' hR', ← spanIn_spanIn_of_le (ChartGradings.le_of_mem_spec hR') SI, ← hTspan, spanIn_spanIn_of_le (ChartGradings.le_of_mem_spec hR')]
    have hs : ∀ t ∈ hTf.toFinset, ∃ c, c ∈ A ∧ IsHomogeneous G c ∧ IsUnitIn R c ∧ c * t ∈ spanIn A SJ := fun t ht =>
      hG.denom hGA hRA hJ' (hI' t (hTS (hTf.mem_toFinset.1 ht))) (by
        rw [← eJ R hRA]; exact hle (by rw [eT R hRA]; exact ChartGradings.subset_spanIn _ _ (hTf.mem_toFinset.1 ht)))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_isUnitIn_and_mem_spanIn_of_le hTf.toFinset c SJ fun t ht => ⟨(hc t ht).1, (hc t ht).2.2⟩
    obtain ⟨c1, c2, c3⟩ := isAffineChart_localizationAway_and_spec_subset hB hA hAW hRA p1 p2 (fun R' => I R' ⊆ J R') fun R' hR'A hle' => by
      rw [eT R' hR'A, eJ R' hR'A]; exact ChartGradings.spanIn_subset_spanIn_of_le le_rfl fun t ht => p3 R' hle' t (hTf.mem_toFinset.2 ht)
    exact ⟨_, c1, isHomogeneousSubalgebra_localizationAway hG hGA (isHomogeneous_prod G _ c fun t ht => (hc t ht).2.1), c2, c3⟩

theorem isCoherentIdeal_of_compl_isOpenIn (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {V W : BirationalSpace k K},
    IsNormalSeparatedVariety W → IsOpenIn V W → V.Nonempty →
    let I : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonUnitsIn R'}
    IsCoherentIdeal W I ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByGradedCharts W → G.IsCoveredByGradedCharts V → G.IsHomogeneousIdeal W I := by
  intro K _ _ V W hW hVW hVne I
  have htop : (⊤ : Subalgebra k K) ∈ V := by
    obtain ⟨R₀, hR₀⟩ := hVne
    obtain ⟨A₀, hA₀, -, hA₀V⟩ := hVW.2 R₀ hR₀
    exact hA₀V (hB.top hA₀.2.1)
  refine ⟨fun A hA hAW => ?_, fun R hRW => ?_, fun G _ hGV A hA hGA hAW => ?_⟩
  · have hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ {h | h ∈ A ∧ spec (localizationAway A h) ⊆ V}, IsUnitIn R' h := fun R' hR' hV' => by
      obtain ⟨f, hf, hfU, hsub⟩ := hV.basis hVW hV' hA hR'
      exact ⟨f, ⟨hf, hsub⟩, hfU⟩
    obtain ⟨h, hhT, hhU⟩ := hcov ⊤ (hB.top hA.2.1) htop
    obtain ⟨S, fS, sS, nzS, eS⟩ := exists_finite_radicalIn_eq_spanIn hB hA (T := {h | h ∈ A ∧ spec (localizationAway A h) ⊆ V}) (fun x hx => hx.1)
      ⟨h, hhT, hhU.2.1⟩
    exact ⟨S, fS, sS, nzS, fun R hR => (setOf_mem_nonUnitsIn_compl_eq_radicalIn hB hV hW hA hAW (fun x hx => hx) hcov hR).trans (eS R hR)⟩
  · have hiff : (1 : K) ∈ I R ↔ (1 : K) ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → (1 : K) ∈ nonUnitsIn R' := Iff.rfl
    rw [hiff]
    constructor
    · rintro ⟨-, h1⟩
      by_contra hRV
      exact (h1 R hRW le_rfl hRV).2 (isUnitIn_one R)
    · intro hRV
      refine ⟨one_mem _, fun R' hR'W hRR' hR'V => absurd ?_ hR'V⟩
      obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hRV
      exact hAV (hV.chart_mem hW (hAV.trans hVW.1) hR'W ((ChartGradings.le_of_mem_spec hRA).trans hRR'))
  · have hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (localizationAway A h) ⊆ V}, IsUnitIn R' h :=
      fun R' hR' hV' => by
        obtain ⟨f, hf, hfh, hfU, hsub, -⟩ := hV.basis_inv hGV hV' hA hGA hR'
        exact ⟨f, ⟨hf, hfh, hsub⟩, hfU⟩
    have hTA : {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (localizationAway A h) ⊆ V} ⊆ A := fun x hx => hx.1
    have hTh : ∀ t ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (localizationAway A h) ⊆ V}, IsHomogeneous G t := fun x hx => hx.2.1
    refine ⟨{y | y ∈ radicalIn A {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (localizationAway A h) ⊆ V} ∧ IsHomogeneous G y}, fun y hy => hy.1.1,
      fun y hy => hy.2, fun R hR => ?_⟩
    exact (setOf_mem_nonUnitsIn_compl_eq_radicalIn hB hV hW hA hAW (by exact fun x hx => ⟨hx.1, hx.2.2⟩) hcov hR).trans ((radicalIn_spanIn_of_mem_spec hB hR hTA).trans
      ((congrArg (spanIn R) (radicalIn_eq_spanIn_homogeneous hG hGA hTA hTh)).trans (spanIn_spanIn_of_le (ChartGradings.le_of_mem_spec hR) _)))

theorem isCoherentIdeal_closure_and_isOpenIn_compl (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {ξ},
    IsNormalSeparatedVariety W → ξ ∈ W → ξ ≠ ⊤ →
    IsCoherentIdeal W (fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonUnitsIn ξ)}) ∧ IsOpenIn {R ∈ W | ¬ R ≤ ξ} W := by
  intro K _ _ W ξ hW hξW hne
  refine ⟨fun A hA hAW => ?_, fun R hR => hR.1, fun R ⟨hRW, hRξ⟩ => ?_⟩
  · by_cases hAξ : A ≤ ξ
    · have hξA : ξ ∈ spec A := hV.chart_mem hW hAW hξW hAξ
      have hP : ∃ a ∈ {a | a ∈ A ∧ ¬ IsUnitIn ξ a}, a ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hne
        rw [eq_top_iff]
        intro x _
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
        have hbU : IsUnitIn ξ b := by
          by_contra hnb; exact hb0 (hc b ⟨hb, hnb⟩)
        rw [div_eq_mul_inv]
        exact mul_mem (hAξ ha) hbU.2.2
      obtain ⟨S, fS, sS, nzS, eS⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.exists_finite_spanIn_eq hB hA (Set.sep_subset _ _) hP
      exact ⟨S, fS, sS, nzS, fun R hR => (setOf_mem_nonUnitsIn_eq_spanIn hB hAξ hξA hR).trans (eS R hR)⟩
    · refine ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A), ⟨1, rfl, one_ne_zero⟩,
        fun R hR => ?_⟩
      rw [spanIn_one]
      ext f
      exact ⟨fun h => h.1, fun h => ⟨h, fun hRξ => absurd ((ChartGradings.le_of_mem_spec hR).trans hRξ) hAξ⟩⟩
  · obtain ⟨⟨s, -, -, hsc, hWs⟩, -⟩ := hW
    have hR' := hRW
    rw [hWs] at hR'
    obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
    have hA := hsc A hAs
    have hAW : spec A ⊆ W := fun R' hR' => hWs ▸ Set.mem_biUnion hAs hR'
    by_cases hAξ : A ≤ ξ
    · obtain ⟨a, ha, haξ, haU⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hB hAξ hRA hRξ
      obtain ⟨c1, c2, c3⟩ := isAffineChart_localizationAway_and_spec_subset hB hA hAW hRA ha haU (fun R' => ¬ R' ≤ ξ) fun R' _ hle hR'ξ =>
        haξ ⟨hAξ ha, haU.2.1, hR'ξ (hle (Algebra.subset_adjoin (Or.inr rfl)))⟩
      exact ⟨_, c1, c2, c3⟩
    · exact ⟨A, hA, hRA, fun R' hR' => ⟨hAW hR', fun h => hAξ ((ChartGradings.le_of_mem_spec hR').trans h)⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals

end CoherentIdealOperations

end CoherentIdealOperations

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

universe u

variable {k : Type u} [Field k]

theorem idealSheafProperties (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hV : VarietyProperties k) : IdealSheafProperties k where
  loc := CoherentIdeals.isCoherentIdeal_of_forall_isGeneratedOn hB hG hV
  sec_gen := CoherentIdeals.sectionsOnChart_eq_spanIn_of_isGeneratedOn hB hG hV
  at_pt := CoherentIdeals.eq_spanIn_finite_of_isCoherentIdeal hB hG hV
  inv_loc := CoherentIdeals.isHomogeneousIdeal_of_forall_isGeneratedOn hB hG hV
  inv_fin := CoherentIdeals.exists_finite_homogeneous_isGeneratedOn hB hG hV
  gen := CoherentIdeals.eq_spanIn_of_le hB hG hV
  pull_at := CoherentIdeals.pullback_eq_spanIn_of_dominates hB hG hV
  pull_self := CoherentIdeals.pullback_apply_of_mem hB hG hV
  pull_pull := CoherentIdeals.pullback_pullback hB hG hV
  pull_idl := CoherentIdeals.isCoherentIdeal_pullback hB hG hV
  pull_ops := CoherentIdeals.pullback_mulIdeal_addIdeal_powIdeal hB hG hV
  ops := CoherentIdeals.isCoherentIdeal_mulIdeal_addIdeal_radicalIdeal k hB hG hV
  ops_inv := CoherentIdeals.isHomogeneousIdeal_mulIdeal_addIdeal_radicalIdeal k hB hG hV
  ops_cos := CoherentIdeals.isCosupportedIn_mulIdeal_addIdeal_powIdeal k hB hG hV
  pow_le := CoherentIdeals.exists_powIdeal_subset_of_isCosupportedIn k hB hG hV
  unit_open := CoherentIdeals.isOpenIn_setOf_one_mem_and_isPrincipalAt k hB hG hV
  le_open := CoherentIdeals.isOpenIn_setOf_subset k hB hG hV
  compl := CoherentIdeals.isCoherentIdeal_of_compl_isOpenIn k hB hG hV
  closure := CoherentIdeals.isCoherentIdeal_closure_and_isOpenIn_compl k hB hG hV

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
