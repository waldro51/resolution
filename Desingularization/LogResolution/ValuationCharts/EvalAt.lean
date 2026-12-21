module

public import Desingularization.LogResolution.ValuationCharts.GaussTuples

@[expose] public section

section ProductChartSubalgebra

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

abbrev adjoinRange (K : IntermediateField k Ω) (a : Fin N → Ω) : IntermediateField k Ω := K ⊔ adjoin k (Set.range a)

def productChartSubalgebra (C : ValuationChart w K) (a : Fin N → Ω) : Subalgebra k Ω := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a))

noncomputable def evalAt (K : IntermediateField k Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) K) : Ω :=
  MvPolynomial.eval₂ (K.val : K →+* Ω) a p

theorem apply_mem_adjoinRange (i : Fin N) : a i ∈ adjoinRange K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinRange K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem mem_adjoinRange_of_mem_productChartSubalgebra (C : ValuationChart w K) : ∀ f ∈ productChartSubalgebra C a, f ∈ adjoinRange K a := by
  intro f hf
  refine centerSubalgebra_le_toSubalgebra (K := adjoinRange K a) (sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)) hf
  · exact (le_sup_left : K ≤ adjoinRange K a) (C.mem_of_mem_centerRing hg)
  · rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinRange i

theorem valuation_le_one_of_mem_productChartSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (ha : ∀ i, w (a i) = 1) (C : ValuationChart w K) :
    ∀ f ∈ productChartSubalgebra C a, w f ≤ 1 :=
  centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) (by rintro _ ⟨i, rfl⟩; exact (ha i).le))

theorem sup_adjoin_le_productChartSubalgebra (C : ValuationChart w K) : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ productChartSubalgebra C a := le_centerSubalgebra _

theorem centerRing_le_productChartSubalgebra (C : ValuationChart w K) : C.R ≤ productChartSubalgebra C a := le_sup_left.trans (sup_adjoin_le_productChartSubalgebra C)

theorem productChartSubalgebra_mono {C C' : ValuationChart w K} (h : C.R ≤ C'.R) : productChartSubalgebra C a ≤ productChartSubalgebra C' a := centerSubalgebra_mono (sup_le_sup_right h _)

theorem exists_finset_generators_productChartSubalgebra {κg : Subfield Ω} (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κg) : (∀ c ∈ κg, c ∈ C.R) ∧ ∃ S : Finset Ω, (↑S ⊆ (productChartSubalgebra C a : Set Ω)) ∧
    ∀ f ∈ productChartSubalgebra C a, ∃ g ∈ Algebra.adjoin k ((κg : Set Ω) ∪ S), ∃ h ∈ Algebra.adjoin k ((κg : Set Ω) ∪ S), w h = 1 ∧ f = g / h := by
  classical
  obtain ⟨B, hB, hR'⟩ := hC
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hR'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨s0, hs0⟩ := hB.exists_finset_eq_adjoin_union
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  refine ⟨fun c hc => hBR (hB.ground_subset c hc), s0 ∪ Finset.univ.image a, fun x hx => ?_, fun f hf => ?_⟩
  · rw [Finset.coe_union, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact centerRing_le_productChartSubalgebra C (hBR (hs0 ▸ Algebra.subset_adjoin (Or.inr hx)))
    · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      exact sup_adjoin_le_productChartSubalgebra C ((le_sup_right : _ ≤ C.R ⊔ _) (Algebra.subset_adjoin hx))
  · have hle : productChartSubalgebra C a ≤ centerSubalgebra w (Algebra.adjoin k ((κg : Set Ω) ∪ ((s0 ∪ Finset.univ.image a : Finset Ω) : Set Ω))) := by
      refine centerSubalgebra_le_of_le_centerSubalgebra (sup_le ?_ ?_)
      · rw [hR, hs0]
        exact centerSubalgebra_mono (Algebra.adjoin_mono (Set.union_subset_union_right _ (by simp)))
      · exact (Algebra.adjoin_mono (fun x hx => Or.inr (by simpa using Or.inr hx))).trans (le_centerSubalgebra _)
    exact mem_centerSubalgebra.1 (hle hf)

theorem exists_monomial_denominator_of_isDominatedBy {C C' : ValuationChart w K} (hle : C.IsDominatedBy C') : ∀ f ∈ productChartSubalgebra C' a, ∃ b ∈ productChartSubalgebra C a, f * b ∈ productChartSubalgebra C a ∧
    ∃ u ∈ productChartSubalgebra C' a, w u = 1 ∧ ∃ m : Fin C'.r → ℤ, b = u * laurentMonomial C'.x m := by
  let A := C.R ⊔ Algebra.adjoin k (Set.range a)
  let T : Subalgebra k Ω :=
    { carrier := {g | C'.HasMonomialDenIn A g}
      mul_mem' := fun hf hg => ValuationChart.HasMonomialDenIn.mul hf hg
      add_mem' := fun hf hg => ValuationChart.HasMonomialDenIn.add hf hg
      algebraMap_mem' := fun c => ValuationChart.HasMonomialDenIn.of_mem (A.algebraMap_mem c) }
  have hT : C'.R ⊔ Algebra.adjoin k (Set.range a) ≤ T := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨b, hb, hm, hfb⟩ := hle.1.2 f hf
      exact ⟨b, (le_sup_left : C.R ≤ A) hb, hm, (le_sup_left : C.R ≤ A) hfb⟩
    · rintro _ ⟨i, rfl⟩
      exact ValuationChart.HasMonomialDenIn.of_mem ((le_sup_right : _ ≤ A) (Algebra.subset_adjoin ⟨i, rfl⟩))
  intro f hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := mem_centerSubalgebra.1 hf
  have h0 : h ≠ 0 := by intro h'; rw [h', map_zero] at h1; exact zero_ne_one h1
  obtain ⟨bg, hbg, mg, hg'⟩ := hT hg
  obtain ⟨bh, hbh, mh, hh'⟩ := hT hh
  obtain ⟨e, he, he1, m, hm⟩ := (C'.isMonomial_iff).1 (mh.mul mg)
  refine ⟨h * bh * bg, sup_adjoin_le_productChartSubalgebra C (mul_mem hh' hbg), ?_, h * e, mul_mem (sup_adjoin_le_productChartSubalgebra C' hh) (centerRing_le_productChartSubalgebra C' he),
    by rw [map_mul, h1, he1, one_mul], m, ?_⟩
  · have : g / h * (h * bh * bg) = g * bg * bh := by field_simp
    rw [this]; exact sup_adjoin_le_productChartSubalgebra C (mul_mem hg' hbh)
  · rw [mul_assoc, hm, mul_assoc]

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart

end ProductChartSubalgebra

section EvalAt

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.ProductChart
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization.AdjoinFractions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem exists_eq_evalAt_div_evalAt_of_mem_adjoinRange {ψ : Ω} (hψ : ψ ∈ adjoinRange K a) : ∃ P Q : MvPolynomial (Fin N) K, ψ = evalAt K a P / evalAt K a Q := by
  let T : Subalgebra k Ω := ((MvPolynomial.aeval a : MvPolynomial (Fin N) K →ₐ[K] Ω).range).restrictScalars k
  have hT : ∀ x ∈ T, ∃ P : MvPolynomial (Fin N) K, x = evalAt K a P := by
    rintro x ⟨P, rfl⟩
    exact ⟨P, by show MvPolynomial.aeval a P = _; rw [MvPolynomial.aeval_def]; rfl⟩
  have hle : adjoinRange K a ≤ IntermediateField.adjoin k (T : Set Ω) := by
    refine sup_le (fun x hx => subset_adjoin k _ ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp⟩
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := mem_adjoin_iff_exists_div.1 (hle hψ)
  obtain ⟨P, rfl⟩ := hT g hg
  obtain ⟨Q, rfl⟩ := hT h hh
  exact ⟨P, Q, rfl⟩

theorem exists_coeff_valuation_max (p : MvPolynomial (Fin N) K) (hp : p ≠ 0) :
    ∃ d0, p.coeff d0 ≠ 0 ∧ ∀ d, w ((p.coeff d : K) : Ω) ≤ w ((p.coeff d0 : K) : Ω) := by
  obtain ⟨d0, hd0, hmax⟩ := p.support.exists_max_image (fun d => w ((p.coeff d : K) : Ω))
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨d0, (MvPolynomial.mem_support_iff).1 hd0, fun d => ?_⟩
  by_cases hd : d ∈ p.support
  · exact hmax d hd
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp

theorem evalAt_mem_sup_adjoin (R : Subalgebra k Ω) (p : MvPolynomial (Fin N) K) (h : ∀ d, ((p.coeff d : K) : Ω) ∈ R) :
    evalAt K a p ∈ R ⊔ Algebra.adjoin k (Set.range a) := by
  rw [evalAt, MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun d _ => mul_mem ((le_sup_left : R ≤ _) (h d)) ?_
  exact Subalgebra.prod_mem _ fun i _ =>
    pow_mem ((le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem exists_evalAt_eq_coeff_mul_unit (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hG : IsGaussTuple w K.val a 1)
    (C' : ValuationChart w K) (p : MvPolynomial (Fin N) K) (d0 : Fin N →₀ ℕ) (hd0 : p.coeff d0 ≠ 0)
    (hmax : ∀ d, w ((p.coeff d : K) : Ω) ≤ w ((p.coeff d0 : K) : Ω))
    (hsee : ∀ d ∈ p.support, C'.IsAdaptedMonomial (((p.coeff d : K) : Ω) / ((p.coeff d0 : K) : Ω))) :
    ∃ U ∈ C'.R ⊔ Algebra.adjoin k (Set.range a), w U = 1 ∧ evalAt K a p = ((p.coeff d0 : K) : Ω) * U := by
  set c := p.coeff d0 with hc
  have hc0 : (c : Ω) ≠ 0 := by simpa using hd0
  have hwc : w (c : Ω) ≠ 0 := by simpa using hc0
  have hU : evalAt K a (MvPolynomial.C c⁻¹ * p) ∈ C'.R ⊔ Algebra.adjoin k (Set.range a) := by
    refine evalAt_mem_sup_adjoin C'.R _ fun d => ?_
    rw [MvPolynomial.coeff_C_mul]
    by_cases hd : d ∈ p.support
    · have hle : w (((p.coeff d : K) : Ω) / c) ≤ 1 := by
        rw [map_div₀]; exact div_le_one_of_le₀ (hmax d) (by positivity)
      convert (hsee d hd).2.1 hle using 1
      push_cast; rw [div_eq_inv_mul]
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero]; simp
  refine ⟨evalAt K a (MvPolynomial.C c⁻¹ * p), hU, ?_, ?_⟩
  · refine le_antisymm (sup_adjoin_le_one hw (fun f hf => C'.valuation_le_one hf)
      (by rintro _ ⟨i, rfl⟩; exact (hG.1 i).le) _ hU) ?_
    have := hG.2 (MvPolynomial.C c⁻¹ * p) d0
    rw [MvPolynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ hd0] at this
    simpa [evalAt] using this
  · rw [evalAt, evalAt, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    simp only [map_inv₀]
    change _ = (c : Ω) * ((c : Ω)⁻¹ * _)
    rw [mul_inv_cancel_left₀ hc0]

end Desingularization.LogResolution.LocalUniformizationCharts.ProductChart

end EvalAt
