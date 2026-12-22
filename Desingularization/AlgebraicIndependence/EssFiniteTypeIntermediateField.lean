module

public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section

section AdjoinAlgebraicIndependent

open MvPolynomial

namespace Desingularization.LocalCoordinates.AdjoinRepresentation

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mvPolynomial_aeval_eq_of_mem_adjoin {E : IntermediateField k K} {σ : Type*} (y : σ → K) {z : K}
    (hz : z ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y)) : ∃ Q : MvPolynomial σ E, aeval y Q = z := by
  have : Algebra.adjoin k ((E : Set K) ∪ Set.range y) ≤ ((aeval (R := E) y).restrictScalars k).range := by
    rw [Algebra.adjoin_le_iff]
    rintro w (hw | ⟨i, rfl⟩)
    · exact ⟨C ⟨w, hw⟩, by simp⟩
    · exact ⟨X i, by simp⟩
  obtain ⟨Q, hQ⟩ := this hz
  exact ⟨Q, hQ⟩

theorem forall_eq_zero_of_mem_algebraAdjoin_of_algebraicIndependent {A E : IntermediateField k K} (hEA : E ≤ A) {σ : Type*} {y : σ → K}
    (hy : AlgebraicIndependent A y) {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ∈ A)
    (hli : ∀ c : ι → K, (∀ i, c i ∈ E) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (c : ι → K) (hc : ∀ i, c i ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y)) (h0 : ∑ i, c i * a i = 0) :
    ∀ i, c i = 0 := by
  choose Q hQ using fun i => exists_mvPolynomial_aeval_eq_of_mem_adjoin y (hc i)
  let ι' : E →+* A := (IntermediateField.inclusion hEA).toRingHom
  set R : MvPolynomial σ A := ∑ i, C ⟨a i, ha i⟩ * map ι' (Q i) with hRdef
  have hcomp : (algebraMap A K).comp ι' = algebraMap E K := by ext; rfl
  have hR : aeval y R = 0 := by
    rw [← h0, hRdef, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_def, eval₂_map, hcomp, ← aeval_def, hQ, mul_comm]
    rfl
  have hR0 : R = 0 := (injective_iff_map_eq_zero _).1 hy R hR
  have hcoef : ∀ m i, (((Q i).coeff m : E) : K) = 0 := by
    intro m
    apply hli (fun i => (((Q i).coeff m : E) : K)) (fun i => ((Q i).coeff m).2)
    have := congrArg (fun P => ((P.coeff m : A) : K)) hR0
    simp only [hRdef, coeff_sum, coeff_C_mul, coeff_map, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, IntermediateField.coe_sum,
      IntermediateField.coe_mul, IntermediateField.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  intro i
  have : Q i = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact_mod_cast hcoef m i
  rw [← hQ i, this, map_zero]

theorem exists_eq_div_of_mem_adjoin {S : Set K} {z : K} (hz : z ∈ IntermediateField.adjoin k S) :
    ∃ r ∈ Algebra.adjoin k S, ∃ q ∈ Algebra.adjoin k S, q ≠ 0 ∧ z = r / q := by
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  by_cases h : q = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨r, hr, q, hq, h, rfl⟩

theorem forall_eq_zero_of_mem_fieldAdjoin_of_algebraicIndependent {A E : IntermediateField k K} (hEA : E ≤ A) {σ : Type*} {y : σ → K}
    (hy : AlgebraicIndependent A y) {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ∈ A)
    (hli : ∀ c : ι → K, (∀ i, c i ∈ E) → ∑ i, c i * a i = 0 → ∀ i, c i = 0)
    (c : ι → K) (hc : ∀ i, c i ∈ IntermediateField.adjoin k ((E : Set K) ∪ Set.range y))
    (h0 : ∑ i, c i * a i = 0) : ∀ i, c i = 0 := by
  classical
  choose r hr q hq hq0 hcq using fun i => exists_eq_div_of_mem_adjoin (hc i)
  have hD : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hq0 i
  have hmem : ∀ i, c i * ∏ j, q j ∈ Algebra.adjoin k ((E : Set K) ∪ Set.range y) := by
    intro i
    have : c i * ∏ j, q j = r i * ∏ j ∈ Finset.univ.erase i, q j := by
      rw [hcq i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      field_simp [hq0 i]
    rw [this]
    exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hq j)
  have h0' : ∑ i, c i * (∏ j, q j) * a i = 0 := by
    calc ∑ i, c i * (∏ j, q j) * a i = (∏ j, q j) * ∑ i, c i * a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  have := forall_eq_zero_of_mem_algebraAdjoin_of_algebraicIndependent hEA hy ha hli (fun i => c i * ∏ j, q j) hmem h0'
  intro i
  exact (mul_eq_zero.1 (this i)).resolve_right hD

end Desingularization.LocalCoordinates.AdjoinRepresentation

end AdjoinAlgebraicIndependent

section EssFiniteTypeIntermediateField

open MvPolynomial
namespace Desingularization.LocalCoordinates.AdjoinRepresentation
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem intermediateField_fg_of_essFiniteType [Algebra.EssFiniteType k K] (K₀ : IntermediateField k K) : K₀.FG := by
  classical
  obtain ⟨sx, hx⟩ := exists_isTranscendenceBasis k K₀
  obtain ⟨sy, hy⟩ := exists_isTranscendenceBasis K₀ K
  have hu := hx.sumElim_comp hy
  have hfin : Finite (sy ⊕ sx) := finite_of_isTranscendenceBasis hu
  have hfx : Finite sx := Finite.of_injective (Sum.inr : sx → sy ⊕ sx) Sum.inr_injective
  set u := Sum.elim ((↑) : sy → K) (algebraMap K₀ K ∘ ((↑) : sx → K₀)) with hudef
  set L := IntermediateField.adjoin k (Set.range u) with hLdef
  have halg : Algebra.IsAlgebraic L K := hu.isAlgebraic_field
  have hess : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have hfinL : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  set xs : sx → K := fun i => ((i : K₀) : K) with hxs
  set E := IntermediateField.adjoin k (Set.range xs) with hEdef
  have hEK : E ≤ K₀ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact (i : K₀).2)
  have hLE : L ≤ IntermediateField.adjoin k ((E : Set K) ∪ Set.range ((↑) : sy → K)) := by
    rw [hLdef, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i | i, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  let K₀' := IntermediateField.extendScalars hEK
  have hrank : Module.rank E K₀' ≤ Module.finrank L K := by
    apply rank_le
    intro s hs
    have hli : ∀ c : s → K, (∀ i, c i ∈ E) → ∑ i, c i * ((i : K₀') : K) = 0 → ∀ i, c i = 0 := by
      intro c hc h0
      have := Fintype.linearIndependent_iff.1 hs (fun i => ⟨c i, hc i⟩) (Subtype.ext (by
        simpa [Algebra.smul_def] using h0))
      intro i; exact congrArg Subtype.val (this i)
    have hLI : LinearIndependent L (fun i : s => ((i : K₀') : K)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      apply Subtype.ext
      exact forall_eq_zero_of_mem_fieldAdjoin_of_algebraicIndependent (ι := s) (a := fun i : s => ((i : K₀') : K)) hEK hy.1 (fun i => (i : K₀').2) hli (fun i => (g i : K)) (fun i => hLE (g i).2)
        (by simpa [Algebra.smul_def] using hg) i
    simpa using hLI.fintype_card_le_finrank
  have hfd : Module.Finite E K₀' :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := E) (M := K₀')
  have hxf : (Set.range xs).Finite := Set.finite_range xs
  refine ⟨hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)), le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨w, -, rfl⟩
    · exact (i : K₀).2
    · exact w.2
  · intro z hz
    have hET : E ≤ IntermediateField.adjoin k ((hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)) : Finset K) : Set K) := by
      show IntermediateField.adjoin k (Set.range xs) ≤ _
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl hw
    have hmem : (⟨z, hz⟩ : K₀') ∈ Submodule.span E (S : Set K₀') := by rw [hS]; exact Submodule.mem_top
    suffices key : ∀ w : K₀', w ∈ Submodule.span E (S : Set K₀') →
        (w : K) ∈ IntermediateField.adjoin k ((hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)) : Finset K) : Set K) from
      key _ hmem
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      exact Or.inr ⟨w, hw, rfl⟩
    | zero => exact zero_mem _
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul e w _ h =>
      rw [IntermediateField.coe_smul, Algebra.smul_def]
      exact mul_mem (hET e.2) h

end Desingularization.LocalCoordinates.AdjoinRepresentation

end EssFiniteTypeIntermediateField
