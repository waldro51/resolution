module

public import Desingularization.LogResolution.LogChartAlgebra.DifferenceSubgroup
public import Desingularization.LogResolution.LogChartAlgebra.IntegralTaylorFactor

@[expose] public section

open MvPowerSeries
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem prod_zpow_eq_zpow_sum {ι : Type} {G : Type u} [CommGroup G] (u : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ x ∈ s, u ^ f x = u ^ ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem laurentMonomial_prod_zpow {r r' : ℕ} (e : Fin r → Kˣ) (b : Fin r' → Fin r → ℤ) (v : Fin r' → ℤ) :
    laurentMonomial (fun j => ∏ i, e i ^ b j i) v = laurentMonomial e (∑ j, v j • b j) := by
  unfold laurentMonomial
  congr 1
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  congr 1
  funext i
  rw [prod_zpow_eq_zpow_sum, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm])

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_left_of_mul {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) : Desingularization.LogRegularModels.IsUnitIn R x := by
  refine ⟨hx, left_ne_zero_of_mul h.2.1, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h.2.1), mul_one]
  rw [this]
  exact R.mul_mem hy h.2.2

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {u s : K} (hu : u ∈ R) (hs : s ∈ S) :
    u * s ∈ Desingularization.LogRegularModels.spanIn R S := by
  have : (⟨u, hu⟩ : R) • s = u * s := rfl
  rw [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, ← this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

theorem spanIn_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : ∀ s ∈ S, ∃ u ∈ R, ∃ t ∈ T, s = u * t) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  intro x hx
  have hle : Submodule.span R S ≤ Submodule.span R T := by
    rw [Submodule.span_le]
    intro s hs
    obtain ⟨u, hu, t, ht, rfl⟩ := h s hs
    exact mul_mem_spanIn hu ht
  exact hle hx

theorem radical_unit_mul {R : Subalgebra k K} {x u : K} (hu : Desingularization.LogRegularModels.IsUnitIn R u) : Desingularization.LogRegularModels.radical R {u * x} = Desingularization.LogRegularModels.radical R {x} := by
  have h1 : Desingularization.LogRegularModels.spanIn R {u * x} = Desingularization.LogRegularModels.spanIn R {x} := by
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn (fun s hs => ⟨u, hu.1, x, rfl, by rw [Set.mem_singleton_iff.1 hs]⟩)
    · refine spanIn_subset_spanIn (fun s hs => ⟨u⁻¹, hu.2.2, u * x, rfl, ?_⟩)
      rw [Set.mem_singleton_iff.1 hs, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  ext f
  simp only [Desingularization.LogRegularModels.radical, h1]

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts
