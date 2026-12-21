module

public import Desingularization.LogResolution.LogChartAlgebra.LogCharts

@[expose] public section

section LogChartMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem mem_spanIn_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.spanIn R T ↔ (⟨x, hx⟩ : R) ∈ Ideal.span ((Subtype.val : R → K) ⁻¹' T) := by
  have key : (Submodule.span R T : Submodule R K) =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R ((Subtype.val : R → K) ⁻¹' T)) := by
    rw [Submodule.map_span]
    congr 1
    ext y; constructor
    · intro hy; exact ⟨⟨y, hT hy⟩, hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  unfold Desingularization.LogRegularModels.spanIn
  rw [key]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have : z = ⟨x, hx⟩ := Subtype.ext (by simpa using hzx)
    rwa [← this]
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_radical_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) {x : K} (hx : x ∈ R) :
    x ∈ Desingularization.LogRegularModels.radical R T ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span ((Subtype.val : R → K) ⁻¹' T)).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    have := (mem_spanIn_iff hT hxn).1 hn
    convert this using 1
    exact Subtype.ext (by simp)
  · rintro ⟨n, hn⟩
    refine ⟨hx, n, ?_⟩
    have hxn : x ^ n ∈ R := pow_mem hx n
    rw [mem_spanIn_iff hT hxn]
    convert hn using 1
    exact Subtype.ext (by simp)

theorem radical_eq_of_subset_radical {R : Subalgebra k K} {T₁ T₂ : Set K} (h₁ : T₁ ⊆ R) (h₂ : T₂ ⊆ R)
    (a : ∀ t ∈ T₁, t ∈ Desingularization.LogRegularModels.radical R T₂) (b : ∀ t ∈ T₂, t ∈ Desingularization.LogRegularModels.radical R T₁) : Desingularization.LogRegularModels.radical R T₁ = Desingularization.LogRegularModels.radical R T₂ := by
  have le : ∀ {U V : Set K}, U ⊆ R → V ⊆ R → (∀ t ∈ U, t ∈ Desingularization.LogRegularModels.radical R V) →
      (Ideal.span ((Subtype.val : R → K) ⁻¹' U)).radical ≤
        (Ideal.span ((Subtype.val : R → K) ⁻¹' V)).radical := by
    intro U V hU hV h
    rw [Ideal.radical_le_radical_iff, Ideal.span_le]
    intro z hz
    exact (mem_radical_iff hV z.2).1 (h z hz)
  ext x
  constructor
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radical_iff h₁ hxR] at hx
    rw [mem_radical_iff h₂ hxR]
    exact le h₁ h₂ a hx
  · intro hx
    have hxR : x ∈ R := hx.1
    rw [mem_radical_iff h₂ hxR] at hx
    rw [mem_radical_iff h₁ hxR]
    exact le h₂ h₁ b hx

section
variable {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR)

theorem monomials_union_range_freeParam_subset_nonUnits : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ⊆ Desingularization.LogRegularModels.nonUnits R := by
  intro x hx; rw [C.maxl]; exact Submodule.subset_span hx

theorem laurentMonomial_mem_nonUnits {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R :=
  monomials_union_range_freeParam_subset_nonUnits C (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1

end

theorem laurentMonomial_mem_of_closure_eq {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} (B : Subalgebra k K)
    {G : Set (Fin r → ℤ)} (hG : AddSubmonoid.closure G = Q) (h : ∀ g ∈ G, laurentMonomial e g ∈ B) :
    ∀ a ∈ Q, laurentMonomial e a ∈ B := by
  intro a ha
  rw [← hG] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [laurentMonomial_zero]; exact B.one_mem
  | add x y _ _ hx hy => rw [laurentMonomial_add]; exact B.mul_mem hx hy

theorem monomialSubalgebra_le {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (B : Subalgebra k K) (hQ : ∀ a ∈ Q, laurentMonomial e a ∈ B) (hy : ∀ i, y i ∈ B) (hW : ∀ i, W i ∈ B) :
    monomialSubalgebra e Q y W ≤ B := by
  unfold monomialSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hQ a ha
  · exact hy i
  · exact hW i

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec (hB : LocalizationAxioms k) {B R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec B) : B ≤ R :=
  (hB.spec_iff.1 h).2.1

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint

end LogChartMonomials

section EtaleLogCharts

open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.spanIn R X := by
  simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem radical_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.radical R X := by
  simp only [Desingularization.LogRegularModels.radical, spanIn_spanIn]

end

section
variable (k : Type u) [Field k]

end

end Desingularization.LogResolution.BirationalAlgebra.LogCharts.LogChartNearPoint

end EtaleLogCharts
