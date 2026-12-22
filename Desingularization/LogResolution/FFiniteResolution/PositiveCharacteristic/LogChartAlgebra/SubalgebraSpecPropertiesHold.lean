module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalSubalgebra
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

section AffineChartProperties

section ValuationSubalgebraDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsLocalSubalgebra O := by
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
    have : (1 - x)⁻¹ = 1 + x / (1 - x) := by rw [one_add_div h2', show 1 - x + x = 1 by ring, one_div]
    rw [this]; exact add_mem (one_mem _) h
  · apply ix
    rw [inv_div] at h
    have : x⁻¹ = 1 + (1 - x) / x := by rw [one_add_div h1, show x + (1 - x) = 1 by ring, one_div]
    rw [this]; exact add_mem (one_mem _) h

theorem isNormal_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsNormal O := by
  intro x hx
  let V : ValuationSubring K := { O.toSubring with mem_or_inv_mem' := hO }
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hx

theorem exists_spanIn_eq_singleton_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) (T : Set K) (hT : T.Finite) (hne : T.Nonempty) :
    ∃ g ∈ T, spanIn O T = spanIn O {g} := by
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
      have choose_a : g ∈ span O {a} → ∃ g' ∈ insert a F, ∀ t ∈ insert a F, t ∈ span O {g'} := fun hga =>
        ⟨a, Finset.mem_insert_self _ _, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact mem_span_singleton_self _
          · exact (span_singleton_le_iff_mem g _).2 hga (hgF t ht)⟩
      have choose_g : a ∈ span O {g} → ∃ g' ∈ insert a F, ∀ t ∈ insert a F, t ∈ span O {g'} := fun hag =>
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
  unfold spanIn; congr 1
  apply le_antisymm
  · rw [span_le]; exact hgF
  · rw [span_le, Set.singleton_subset_iff]; exact subset_span hg

theorem exists_isValuationSubalgebra_dominates {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : ∃ O, IsValuationSubalgebra O ∧ Dominates O R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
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
    let O : Subalgebra k K := { V.toSubring with algebraMap_mem' := fun r => hV (A.algebraMap_mem r) }
    exact hxV (h O (fun y => V.mem_or_inv_mem y) hV)
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization

end ValuationSubalgebraDomination

section AffineChartProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

theorem exists_finite_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_finite_spanIn_eq h1 h2

theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubalgebra R → ∃ O, IsValuationSubalgebra O ∧ Dominates O R :=
  fun h => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_isValuationSubalgebra_dominates h

theorem isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubalgebra O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, spanIn O T = spanIn O {g} :=
  fun h => ⟨AffineChartLocalization.isLocalSubalgebra_of_isValuationSubalgebra h, AffineChartLocalization.isNormal_of_isValuationSubalgebra h, AffineChartLocalization.exists_spanIn_eq_singleton_of_isValuationSubalgebra h⟩

theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isIntegral_iff_forall_isValuationSubalgebra

theorem exists_generator_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubalgebra R →
    g ≠ 0 → spanIn R T = spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t} :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_generator_of_spanIn_eq_singleton h1 h2 h3

theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubalgebra R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3

theorem mem_localizationAway_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ localizationAway A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.mem_localizationAway_iff h1 h2

theorem isAffineChart_localizationAway_and_spec_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsAffineChart A → f ∈ A → f ≠ 0 →
    IsAffineChart (localizationAway A f) ∧ spec (localizationAway A f) = {R ∈ spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.isAffineChart_localizationAway_and_spec_eq h1 h2 h3

theorem mem_spanIn_localizationAway_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ spanIn (localizationAway A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ spanIn A S) :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.mem_spanIn_localizationAway_iff h1 h2

theorem exists_subset_localizationAway_of_finite : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ localizationAway A f :=
  fun h1 h2 h3 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_subset_localizationAway_of_finite h1 h2 h3

theorem exists_localizationAway_eq_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, IsAffineChart A → IsAffineChart B →
    R ∈ spec A → R ∈ spec B → ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g :=
  fun h1 h2 h3 h4 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_localizationAway_eq_of_mem_spec h1 h2 h3 h4

theorem exists_finite_subcover_isUnitIn : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
  fun h1 h2 => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization.exists_finite_subcover_isUnitIn h1 h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras

end AffineChartProperties

end AffineChartProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem subalgebraSpec_properties (k : Type u) [Field k] : SubalgebraSpecProperties k where
  spec_iff := LocalSubalgebras.mem_spec_iff
  loc_iff := LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing
  isU_iff := LocalSubalgebras.isUnitIn_iff_isUnit
  nonU_add := LocalSubalgebras.spanIn_nonUnitsIn_eq_self
  atPrime := LocalSubalgebras.exists_isPrime_eq_localizationAt_of_mem_spec
  centre := LocalSubalgebras.existsUnique_mem_spec_dominates
  self := LocalSubalgebras.mem_spec_self
  trans := LocalSubalgebras.mem_spec_trans
  mid := LocalSubalgebras.mem_spec_of_le_of_le
  top := LocalSubalgebras.top_mem_spec
  span_local := LocalSubalgebras.mem_spanIn_iff_forall_mem_spec
  mem_local := LocalSubalgebras.mem_iff_forall_mem_spec
  span_loc := LocalSubalgebras.mem_spanIn_iff_of_isLocalizationOf
  chart := LocalSubalgebras.isNoetherianRing_and_finiteType_of_isAffineChart
  pt := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint
  fin_span := LocalSubalgebras.exists_finite_spanIn_eq k
  val_ex := LocalSubalgebras.exists_isValuationSubalgebra_dominates k
  val := LocalSubalgebras.isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra k
  normal_val := LocalSubalgebras.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := LocalSubalgebras.exists_generator_of_spanIn_eq_singleton k
  princ_factor := LocalSubalgebras.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := LocalSubalgebras.mem_localizationAway_iff k
  away_chart := LocalSubalgebras.isAffineChart_localizationAway_and_spec_eq k
  span_away := LocalSubalgebras.mem_spanIn_localizationAway_iff k
  spread := LocalSubalgebras.exists_subset_localizationAway_of_finite k
  refine := LocalSubalgebras.exists_localizationAway_eq_of_mem_spec k
  qc := LocalSubalgebras.exists_finite_subcover_isUnitIn k

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
