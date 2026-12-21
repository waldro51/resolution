module

public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
public import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
public import Desingularization.LogResolution.LogChartAlgebra.LogCharts

@[expose] public section

section SpanIn

open MvPowerSeries
namespace Desingularization.LogResolution.Torification.SpanInIdeals
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem zero_mem_spanIn (R : Subalgebra k K) (S : Set K) : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.zero_mem _

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) :
    x + y ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.add_mem _ hx hy

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    a * x ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem spanIn_subset_of_add_mem_of_mul_mem {R : Subalgebra k K} {S T : Set K} (hS : S ⊆ T) (h0 : (0 : K) ∈ T)
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) (hmul : ∀ a ∈ R, ∀ x ∈ T, a * x ∈ T) : Desingularization.LogRegularModels.spanIn R S ⊆ T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul a x _ hx => exact hmul a a.2 x hx

theorem spanIn_subset_subalgebra {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R :=
  spanIn_subset_of_add_mem_of_mul_mem hS (zero_mem R) (fun _ hx _ hy => add_mem hx hy) (fun _ ha _ hx => mul_mem ha hx)

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} {S : Set K} (h : R ≤ R') : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S :=
  spanIn_subset_of_add_mem_of_mul_mem (subset_spanIn _ _) (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ ha _ hx => mul_mem_spanIn (h ha) hx)

theorem spanIn_idem (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S :=
  Set.Subset.antisymm (spanIn_subset_of_add_mem_of_mul_mem subset_rfl (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ ha _ hx => mul_mem_spanIn ha hx)) (subset_spanIn _ _)

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S :=
  Set.Subset.antisymm (by
      calc Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) ⊆ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R' S) := spanIn_mono (spanIn_subset_spanIn_of_le h)
        _ = _ := spanIn_idem _ _) (spanIn_mono (subset_spanIn _ _))

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ a ∈ R, x = a * m := by
  change x ∈ Submodule.span R {m} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

end Desingularization.LogResolution.Torification.SpanInIdeals

end SpanIn

section LaurentMonomialUnit

open MvPowerSeries
namespace Desingularization.LogResolution.Torification.SpanInIdeals
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end Desingularization.LogResolution.Torification.SpanInIdeals

end LaurentMonomialUnit
