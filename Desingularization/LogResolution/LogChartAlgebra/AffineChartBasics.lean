import Desingularization.LogResolution.LogChartAlgebra.LocalSubringMaximalIdeal

section ValuationSubalgebras

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubring_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsLocalSubring O := by
  intro x hx
  by_cases h1 : x = 0
  · right; subst h1; rw [sub_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  by_cases h2 : x = 1
  · left; subst h2; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have h2' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  by_contra hc
  push Not at hc
  obtain ⟨hx1, hx2⟩ := hc
  have ix : x⁻¹ ∉ O := fun h => hx1 ⟨hx, h1, h⟩
  have i1x : (1 - x)⁻¹ ∉ O := fun h => hx2 ⟨sub_mem (one_mem _) hx, h2', h⟩
  rcases hO (x / (1 - x)) with h | h
  · apply i1x
    have e : (1 - x)⁻¹ = 1 + x / (1 - x) := by
      rw [one_add_div h2', show 1 - x + x = 1 by ring, one_div]
    rw [e]; exact add_mem (one_mem _) h
  · apply ix
    rw [inv_div] at h
    have e : x⁻¹ = 1 + (1 - x) / x := by
      rw [one_add_div h1, show x + (1 - x) = 1 by ring, one_div]
    rw [e]; exact add_mem (one_mem _) h

theorem isNormal_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsNormal O := by
  intro x hx
  let V : ValuationSubring K := { O.toSubring with mem_or_inv_mem' := hO }
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hx

theorem exists_spanIn_eq_singleton_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) (T : Set K) (hT : T.Finite) (hne : T.Nonempty) :
    ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g} := by
  classical
  have key : ∀ F : Finset K, F.Nonempty → ∃ g ∈ F, ∀ t ∈ F, t ∈ span O {g} := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | insert a F ha ih =>
      intro _
      rcases F.eq_empty_or_nonempty with hF | hF
      · subst hF
        exact ⟨a, by simp, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | h
          · exact mem_span_singleton_self _
          · exact absurd h (Finset.notMem_empty _)⟩
      obtain ⟨g, hg, hgF⟩ := ih hF
      have choose_a : g ∈ span O {a} → ∃ g' ∈ insert a F, ∀ t ∈ insert a F, t ∈ span O {g'} :=
        fun hga =>
        ⟨a, Finset.mem_insert_self _ _, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact mem_span_singleton_self _
          · exact (span_singleton_le_iff_mem g _).2 hga (hgF t ht)⟩
      have choose_g : a ∈ span O {g} → ∃ g' ∈ insert a F, ∀ t ∈ insert a F, t ∈ span O {g'} :=
        fun hag =>
        ⟨g, Finset.mem_insert_of_mem hg, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact hag
          · exact hgF t ht⟩
      by_cases ha0 : a = 0
      · exact choose_g (by rw [ha0]; exact zero_mem _)
      by_cases hg0 : g = 0
      · exact choose_a (by rw [hg0]; exact zero_mem _)
      rcases hO (a / g) with h | h
      · exact choose_g (mem_span_singleton.2 ⟨⟨_, h⟩, div_mul_cancel₀ a hg0⟩)
      · rw [inv_div] at h
        exact choose_a (mem_span_singleton.2 ⟨⟨_, h⟩, div_mul_cancel₀ g ha0⟩)
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  obtain ⟨g, hg, hgF⟩ := key F (by simpa using hne)
  refine ⟨g, hg, ?_⟩
  unfold Desingularization.LogRegularModels.spanIn; congr 1
  apply le_antisymm
  · rw [span_le]; exact hgF
  · rw [span_le, Set.singleton_subset_iff]; exact subset_span hg

theorem exists_isValuationSubalgebra_dominates {R : Subalgebra k K} (hR : IsLocalSubring R) : ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R := by
  have := isLocalRing_of_isLocalSubring hR
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  exact ⟨hxR, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩

theorem isIntegral_iff_forall_isValuationSubalgebra {A : Subalgebra k K} {x : K} :
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O := by
  constructor
  · intro hx O hO hAO
    letI : Algebra A O := (Subalgebra.inclusion hAO).toRingHom.toAlgebra
    have : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact isNormal_of_isValuationSubalgebra hO x hx.tower_top
  · intro h
    by_contra hx
    have hx' : x ∉ (integralClosure (Subring.closure (A : Set K)) K).toSubring := by
      intro hm
      apply hx
      have hc : Subring.closure (A : Set K) = A.toSubring := Subring.closure_eq A.toSubring
      have h2 : IsIntegral (Subring.closure (A : Set K)) x := hm
      rw [hc] at h2
      exact h2
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hx'
    push Not at hx'
    obtain ⟨⟨V, hV⟩, hxV⟩ := hx'
    let O : Subalgebra k K :=
      { V.toSubring with algebraMap_mem' := fun r => hV (A.algebraMap_mem r) }
    exact hxV (h O (fun y => V.mem_or_inv_mem y) hV)
end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end ValuationSubalgebras

section AffineChartBasics

namespace Desingularization.LogResolution.BirationalAlgebra.LocalSubrings
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

theorem exists_finite_subset_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ Desingularization.LogRegularModels.spanIn A T = Desingularization.LogRegularModels.spanIn A S :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_finite_subset_spanIn_eq h1 h2
theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubring R → ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R :=
  fun h => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_isValuationSubalgebra_dominates h
theorem isLocalSubring_isNormal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubring O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g} :=
  fun h => ⟨AffineChartLocalization.isLocalSubring_of_isValuationSubalgebra h, AffineChartLocalization.isNormal_of_isValuationSubalgebra h, AffineChartLocalization.exists_spanIn_eq_singleton_of_isValuationSubalgebra h⟩
theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.isIntegral_iff_forall_isValuationSubalgebra
theorem exists_generator_mem_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubring R →
    g ≠ 0 → Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {t} :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_generator_mem_of_spanIn_eq_singleton h1 h2 h3
theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubring R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3
theorem mem_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.mem_away_iff h1 h2
theorem isAffineChart_away_and_spec_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, Desingularization.LogRegularModels.IsAffineChart A → f ∈ A → f ≠ 0 →
    Desingularization.LogRegularModels.IsAffineChart (away A f) ∧ Desingularization.LogRegularModels.spec (away A f) = {R ∈ Desingularization.LogRegularModels.spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.isAffineChart_away_and_spec_away h1 h2 h3
theorem mem_spanIn_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ Desingularization.LogRegularModels.spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.LogRegularModels.spanIn A S) :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.mem_spanIn_away_iff h1 h2
theorem exists_isUnitIn_subset_away : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ Desingularization.LogRegularModels.spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ T ⊆ away A f :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_isUnitIn_subset_away h1 h2 h3
theorem exists_away_eq_away : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.IsAffineChart B →
    R ∈ Desingularization.LogRegularModels.spec A → R ∈ Desingularization.LogRegularModels.spec B → ∃ f ∈ A, ∃ g ∈ B, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g :=
  fun h1 h2 h3 h4 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_away_eq_away h1 h2 h3 h4
theorem exists_finite_subcover_isUnitIn : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, Desingularization.LogRegularModels.IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, (∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f) → ∃ f ∈ T', Desingularization.LogRegularModels.IsUnitIn R f :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_finite_subcover_isUnitIn h1 h2
end Desingularization.LogResolution.BirationalAlgebra.LocalSubrings

end AffineChartBasics
