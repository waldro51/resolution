module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.AdaptedProductCharts
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.AdaptedMonomialBasis
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialLogJacobian
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section CofinalProductCharts

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_eq_eval_div_eval_of_mem_sup_adjoin {K : IntermediateField k Ω} {a f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval a ≠ 0 ∧
      f = P.eval a / Q.eval a := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup (K := K) (S := {a})] at hf
  have hf' : f ∈ K⟮a⟯ := hf
  obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff K f).1 hf'
  by_cases h0 : (s.map (algebraMap K Ω)).eval a = 0
  · refine ⟨0, 1, fun i => by simp, fun i => ?_, by simp, ?_⟩
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map, h0]
      simp
  · refine ⟨r.map (algebraMap K Ω), s.map (algebraMap K Ω), fun i => ?_, fun i => ?_, h0, ?_⟩
    · rw [Polynomial.coeff_map]; exact (r.coeff i).2
    · rw [Polynomial.coeff_map]; exact (s.coeff i).2
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]

theorem isAdaptedMonomial_mul_of_valuation_eq_one {L : IntermediateField k Ω} {C' : ValuationChart w L} {m e : Ω} (hm : C'.IsAdaptedMonomial m) (he : e ∈ C'.R)
    (he1 : w e = 1) : C'.IsAdaptedMonomial (e * m) := by
  refine ⟨(C'.isMonomial_of_valuation_eq_one he he1).mul hm.1, fun h1 => ?_, fun h1 => ?_⟩
  · rw [map_mul, he1, one_mul] at h1
    exact mul_mem he (hm.2.1 h1)
  · rw [map_mul, he1, one_mul] at h1
    exact ValuationChart.IsMultipleOfFullMonomial.mul_left he (hm.2.2 h1)

theorem mul_pow_eq_mul_laurentMonomial_optionFrame {K : IntermediateField k Ω} (C : ValuationChart w K) (a : Ω) (c e : Ω) (α : Fin C.r → ℤ)
    (hc : c = e * laurentMonomial C.x α) (i : ℕ) :
    c * a ^ i = e * laurentMonomial (optionFrame C a) (fun o => Option.elim o (i : ℤ) α) := by
  rw [hc]
  simp only [laurentMonomial, Fintype.prod_option, optionFrame, Option.elim, zpow_natCast]
  ring

theorem exists_eval_eq_mul_laurentMonomial_of_isGaussVariable {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (hG : IsGaussVariable w K a)
    (hCR : C.R ≤ C'.R) (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ K) (hP0 : P.eval a ≠ 0)
    (un : Ω → Ω) (ex : Ω → (Fin C.r → ℤ))
    (hex : ∀ i ∈ P.support, un (P.coeff i) ∈ C.R ∧ w (un (P.coeff i)) = 1 ∧
      P.coeff i = un (P.coeff i) * laurentMonomial C.x (ex (P.coeff i)))
    (hS : ∀ i ∈ P.support, ∀ j ∈ P.support, C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a)
      ((fun o => Option.elim o (i : ℤ) (ex (P.coeff i))) - (fun o => Option.elim o (j : ℤ) (ex (P.coeff j)))))) :
    ∃ i ∈ P.support, ∃ β ∈ C'.R, w β = 1 ∧
      P.eval a = β * un (P.coeff i) * laurentMonomial (optionFrame C a) (fun o => Option.elim o (i : ℤ) (ex (P.coeff i))) := by
  classical
  have ha : a ≠ 0 := hG.1
  have hu0 := optionFrame_ne_zero C ha
  set nn : ℕ → (Option (Fin C.r) → ℤ) := fun i => fun o => Option.elim o (i : ℤ) (ex (P.coeff i)) with hnn
  set T : ℕ → Ω := fun i => P.coeff i * a ^ i with hT
  have hTe : ∀ i ∈ P.support, T i = un (P.coeff i) * laurentMonomial (optionFrame C a) (nn i) := fun i hi =>
    mul_pow_eq_mul_laurentMonomial_optionFrame C a _ _ _ (hex i hi).2.2 i
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Polynomial.support_eq_empty]
    rintro rfl; exact hP0 (by simp)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image P.support (fun i => w (T i)) hne
  have hT0 : T i0 ≠ 0 := by
    rw [hTe i0 hi0]
    refine mul_ne_zero (fun h => ?_) (laurentMonomial_ne_zero hu0 _)
    have := (hex i0 hi0).2.1; rw [h, map_zero] at this; exact zero_ne_one this
  have heval : P.eval a = ∑ i ∈ P.support, T i := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  set β := ∑ i ∈ P.support, T i / T i0 with hβ
  have hβe : P.eval a = β * T i0 := by
    rw [heval, hβ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (div_mul_cancel₀ _ hT0).symm
  have hratio : ∀ i ∈ P.support, T i / T i0 ∈ C'.R := by
    intro i hi
    have hun0 : un (P.coeff i0) ≠ 0 := fun h => by
      have := (hex i0 hi0).2.1; rw [h, map_zero] at this; exact zero_ne_one this
    have e : T i / T i0 = (un (P.coeff i) / un (P.coeff i0)) * laurentMonomial (optionFrame C a) (nn i - nn i0) := by
      rw [hTe i hi, hTe i0 hi0, sub_eq_add_neg, laurentMonomial_add hu0, laurentMonomial_neg]
      field_simp
    have hunit : un (P.coeff i) / un (P.coeff i0) ∈ C'.R := by
      rw [div_eq_mul_inv]
      exact hCR (mul_mem (hex i hi).1 (C.inv_mem (hex i0 hi0).1 (hex i0 hi0).2.1))
    have hunit1 : w (un (P.coeff i) / un (P.coeff i0)) = 1 := by
      rw [map_div₀, (hex i hi).2.1, (hex i0 hi0).2.1, div_one]
    rw [e]
    refine mul_mem hunit ((hS i hi i0 hi0).2.1 ?_)
    have h1 : w (T i / T i0) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    rw [e, map_mul, hunit1, one_mul] at h1
    exact h1
  have hβR : β ∈ C'.R := sum_mem fun i hi => hratio i hi
  have hβ1 : w β = 1 := by
    have hwT0 : w (T i0) ≠ 0 := (Valuation.ne_zero_iff w).2 hT0
    have hle : w (P.eval a) ≤ w (T i0) := by
      rw [heval]
      exact Valuation.map_sum_le w fun i hi => hmax i hi
    have hge : w (T i0) ≤ w (P.eval a) := by
      have := hG.2 P hP i0
      rwa [← map_pow, ← map_mul] at this
    have : w (P.eval a) = w β * w (T i0) := by rw [hβe, map_mul]
    have heq : w β * w (T i0) = 1 * w (T i0) := by rw [← this, one_mul]; exact le_antisymm hle hge
    exact mul_right_cancel₀ hwT0 heq
  refine ⟨i0, hi0, β, hβR, hβ1, ?_⟩
  rw [hβe, hTe i0 hi0, mul_assoc]

theorem existsProductChartCofinal_of_existsProductChart (hP : ExistsProductChart k Ω w) : ExistsProductChartCofinal k Ω w := by
  classical
  intro κ K a hG hExtLevelUnique C₀ hC₀G A' hA' Ψ hΨ
  have ha : a ≠ 0 := hG.1
  set K' := (K ⊔ k⟮a⟯ : IntermediateField k Ω) with hK'
  obtain ⟨B, hB, hC₀B'⟩ := hC₀G
  have hC₀B : C₀.R = centerSubalgebra w B := SetLike.coe_injective (hC₀B'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨gB, hgB⟩ := hB.exists_finset_eq_adjoin_union
  obtain ⟨gA, hgA⟩ := hA'.exists_finset_eq_adjoin_union
  have haK' : a ∈ K' := (le_sup_right : k⟮a⟯ ≤ K') (mem_adjoin_simple_self k a)
  have hA'K' : ∀ g ∈ A', g ∈ K' := fun g hg => hA'.le_toSubalgebra hg
  have hden : ∀ γ : Ω, ∃ q : Ω, γ ∈ K' → q ∈ A' ∧ γ * q ∈ A' ∧ (q = 0 → γ = 0) := by
    intro γ
    by_cases hγ : γ ∈ K'
    · obtain ⟨p, hp, q, hq, e⟩ := (hA'.2.2 γ).1 hγ
      refine ⟨q, fun _ => ⟨hq, ?_, fun h0 => by rw [e, h0, div_zero]⟩⟩
      by_cases h0 : q = 0
      · rw [h0, mul_zero]; exact zero_mem _
      · rw [e, div_mul_cancel₀ _ h0]; exact hp
    · exact ⟨0, fun h => absurd h hγ⟩
  choose qq hqq using hden
  set Gs : Finset Ω := insert a gB with hGs
  have hGsK' : ∀ γ ∈ Gs, γ ∈ K' := by
    intro γ hγ
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact haK'
    · exact (le_sup_left : K ≤ K') (hB.le_toSubalgebra (hgB ▸ Algebra.subset_adjoin (Or.inr hγ)))
  set F : Finset Ω := Ψ ∪ gA.filter (· ≠ 0) ∪ (Gs.image qq).filter (· ≠ 0) with hFdef
  have hF : ∀ f ∈ F, f ∈ K' ∧ f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact hΨ f hf
      · obtain ⟨hf, h0⟩ := Finset.mem_filter.1 hf
        exact ⟨hA'K' f (hgA ▸ Algebra.subset_adjoin (Or.inr hf)), h0⟩
    · obtain ⟨hf, h0⟩ := Finset.mem_filter.1 hf
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨hA'K' _ (hqq γ (hGsK' γ hγ)).1, h0⟩
  have hrep : ∀ f : Ω, ∃ P Q : Polynomial Ω, f ∈ K' → ((∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧
      Q.eval a ≠ 0 ∧ f = P.eval a / Q.eval a) := by
    intro f
    by_cases hf : f ∈ K'
    · obtain ⟨P, Q, h⟩ := exists_eq_eval_div_eval_of_mem_sup_adjoin hf
      exact ⟨P, Q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hf⟩
  choose PP QQ hPQ using hrep
  set polys : Finset (Polynomial Ω) := F.image PP ∪ F.image QQ with hpolysdef
  have hpolys : ∀ P ∈ polys, (∀ i, P.coeff i ∈ K) ∧ P.eval a ≠ 0 := by
    intro P hP'
    rcases Finset.mem_union.1 hP' with hP' | hP'
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP'
      obtain ⟨h1, -, hQ0, hfe⟩ := hPQ f (hF f hf).1
      refine ⟨h1, fun h0 => (hF f hf).2 ?_⟩
      rw [hfe, h0, zero_div]
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP'
      obtain ⟨-, h2, hQ0, -⟩ := hPQ f (hF f hf).1
      exact ⟨h2, hQ0⟩
  set ΨK : Finset Ω := Finset.univ.image C₀.x ∪ polys.biUnion (fun P => P.support.image P.coeff) with hΨKdef
  have hΨK : ∀ ψ ∈ ΨK, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨C₀.mem_of_mem_centerRing (C₀.x_mem i).1, C₀.monomialCoords_ne_zero i⟩
    · obtain ⟨P, hP', hψ⟩ := Finset.mem_biUnion.1 hψ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨(hpolys P hP').1 i, Polynomial.mem_support_iff.1 hi⟩
  obtain ⟨C, hCG, hCB, hCS⟩ := hExtLevelUnique B hB ΨK hΨK
  have hLE : C₀.IsDominatedBy C := by
    refine ⟨hCB.mono (by rw [hC₀B]; exact le_centerSubalgebra B) ?_, fun i => (hCS _ ?_).1⟩
    · rw [hC₀B, ← C.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hCB.1
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hch : ∀ h : Ω, ∃ e : Ω, ∃ α : Fin C.r → ℤ, C.IsMonomial h → (e ∈ C.R ∧ w e = 1 ∧ h = e * laurentMonomial C.x α) := by
    intro h
    by_cases hm : C.IsMonomial h
    · obtain ⟨e, he, he1, α, rfl⟩ := hm
      exact ⟨e, α, fun _ => ⟨he, he1, rfl⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hm⟩
  choose un ex hunex using hch
  set nn : Polynomial Ω → ℕ → (Option (Fin C.r) → ℤ) :=
    fun P i => fun o => Option.elim o (i : ℤ) (ex (P.coeff i)) with hnn
  set terms : Finset (Option (Fin C.r) → ℤ) := polys.biUnion (fun P => P.support.image (nn P)) with htermsdef
  set S : Finset (Option (Fin C.r) → ℤ) := (terms ×ˢ terms).image (fun p => p.1 - p.2) with hSdef
  obtain ⟨C', hprod, hC'G, hsees⟩ := hP K C a hG S
  have hu0 := optionFrame_ne_zero C ha
  have hdiff : ∀ P ∈ polys, ∀ Q ∈ polys, ∀ i ∈ P.support, ∀ j ∈ Q.support,
      C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a) (nn P i - nn Q j)) := by
    intro P hP' Q hQ' i hi j hj
    refine hsees _ (Finset.mem_image.2 ⟨(nn P i, nn Q j), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩)
    · exact Finset.mem_biUnion.2 ⟨P, hP', Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
    · exact Finset.mem_biUnion.2 ⟨Q, hQ', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
  have hcoefM : ∀ P ∈ polys, ∀ i ∈ P.support, un (P.coeff i) ∈ C.R ∧ w (un (P.coeff i)) = 1 ∧
      P.coeff i = un (P.coeff i) * laurentMonomial C.x (ex (P.coeff i)) := by
    intro P hP' i hi
    refine hunex _ (hCS _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨P, hP', ?_⟩))).1
    exact Finset.mem_image.2 ⟨i, hi, rfl⟩
  have hdom : ∀ P ∈ polys, ∃ i ∈ P.support, ∃ β ∈ C'.R, w β = 1 ∧
      P.eval a = β * un (P.coeff i) * laurentMonomial (optionFrame C a) (nn P i) := fun P hP' =>
    exists_eval_eq_mul_laurentMonomial_of_isGaussVariable C C' hG hprod.1 P (hpolys P hP').1 (hpolys P hP').2 un ex (hcoefM P hP')
      (fun i hi j hj => hdiff P hP' P hP' i hi j hj)
  have hseesF : ∀ f ∈ F, C'.IsAdaptedMonomial f := by
    intro f hf
    obtain ⟨-, -, hQ0, hfe⟩ := hPQ f (hF f hf).1
    have hPm : PP f ∈ polys := Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    have hQm : QQ f ∈ polys := Finset.mem_union_right _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    obtain ⟨i, hi, β, hβ, hβ1, hPe⟩ := hdom _ hPm
    obtain ⟨j, hj, β', hβ', hβ1', hQe⟩ := hdom _ hQm
    obtain ⟨hu, hu1, -⟩ := hcoefM _ hPm i hi
    obtain ⟨hu', hu1', -⟩ := hcoefM _ hQm j hj
    have hne : ∀ z : Ω, w z = 1 → z ≠ 0 := fun z hz h => by rw [h, map_zero] at hz; exact zero_ne_one hz
    have e : f = (β * un ((PP f).coeff i) * (β' * un ((QQ f).coeff j))⁻¹) *
        laurentMonomial (optionFrame C a) (nn (PP f) i - nn (QQ f) j) := by
      conv_lhs => rw [hfe, hPe, hQe]
      rw [sub_eq_add_neg, laurentMonomial_add hu0, laurentMonomial_neg]
      have h1 := hne _ hβ1'
      have h2 := hne _ hu1'
      have h3 := laurentMonomial_ne_zero hu0 (nn (QQ f) j)
      field_simp
    rw [e]
    refine isAdaptedMonomial_mul_of_valuation_eq_one (hdiff _ hPm _ hQm i hi j hj) ?_ ?_
    · refine mul_mem (mul_mem hβ (hprod.1 hu)) (C'.inv_mem (mul_mem hβ' (hprod.1 hu')) ?_)
      rw [map_mul, hβ1', hu1', one_mul]
    · rw [map_mul, map_inv₀, map_mul, map_mul, hβ1, hu1, hβ1', hu1']; simp
  have hA'R : A' ≤ C'.R := by
    refine hgA.le.trans (Algebra.adjoin_le ?_)
    rintro g (hg | hg)
    · exact hprod.1 (hCB.1 (hB.ground_subset g hg))
    by_cases h0 : g = 0
    · rw [h0]; exact zero_mem _
    · have hgF : g ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h0⟩))
      exact (hseesF g hgF).2.1 (hA'.2.1 g (hgA ▸ Algebra.subset_adjoin (Or.inr hg)))
  refine ⟨C, C', hCG, hC'G κ hCG, hLE, hprod, ⟨hA'R, fun f hf => ?_⟩, fun ψ hψ =>
    hseesF ψ (Finset.mem_union_left _ (Finset.mem_union_left _ hψ))⟩
  have h1 := hprod.2.2.2.1 B hCB f hf
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn A'
  have hGD : ∀ γ ∈ Gs, γ ∈ D := by
    intro γ hγ
    obtain ⟨hq, hγq, hq0⟩ := hqq γ (hGsK' γ hγ)
    by_cases h0 : qq γ = 0
    · rw [hq0 h0]; exact zero_mem _
    · have hqF : qq γ ∈ F := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨γ, hγ, rfl⟩, h0⟩)
      exact (hD γ).2 ⟨qq γ, hq, (hseesF _ hqF).1, hγq⟩
  have hle : B ⊔ Algebra.adjoin k {a} ≤ D := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · refine hgB.le.trans (Algebra.adjoin_le ?_)
      rintro γ (hγ | hγ)
      · exact hAD (hA'.ground_subset γ hγ)
      · exact hGD γ (Finset.mem_insert_of_mem hγ)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hGD a (Finset.mem_insert_self _ _)
  exact ValuationChart.HasMonomialDenIn.trans (fun g hg => (hD g).1 (hle hg)) h1

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end CofinalProductCharts

section PDegreeOverGround

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

noncomputable def fieldOverGround {κ : Subfield Ω} {K : IntermediateField k Ω} (h : IsFinGenOverGround κ w K) : IntermediateField κ Ω :=
  overGround κ K fun c hc => h.choose_spec.le_toSubalgebra (h.choose_spec.ground_subset c hc)

theorem mem_fieldOverGround {κ : Subfield Ω} {K : IntermediateField k Ω} (h : IsFinGenOverGround κ w K) {f : Ω} : f ∈ fieldOverGround h ↔ f ∈ K := Iff.rfl

noncomputable def corank (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω) : ℕ :=
  (Algebra.trdeg κ L).toNat - Desingularization.rationalRank (Desingularization.restrict w L) - Desingularization.residueTrdeg κ (Desingularization.restrict w L)

theorem isFinGenOverGround_sup_adjoin (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (h : IsFinGenOverGround κ w K) (a : Ω) : IsFinGenOverGround κ w (K ⊔ k⟮a⟯) := by
  obtain ⟨A, hA⟩ := h
  rcases le_total (w a) 1 with h1 | h1
  · have := hA.sup_adjoin hw {a} (by simpa using h1)
    rw [Finset.coe_singleton] at this
    exact ⟨_, this⟩
  · have := hA.sup_adjoin hw {a⁻¹} (by simpa using inv_le_one_of_one_le₀ h1)
    have e : k⟮a⁻¹⟯ = k⟮a⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k a)))
      (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k a⁻¹)))
    rw [Finset.coe_singleton, e] at this
    exact ⟨_, this⟩

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem exists_hasPDegree_of_isAffineModel {κ : Subfield Ω} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) :
    ∃ e, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) κ e := by
  obtain ⟨_, h⟩ := hA.1.2.1
  exact (hasUniquePDegreeOfFrobeniusFinite (ringExpChar Ω) κ h).1

theorem hasPDegree_unique {F : Type u} [Field F] [CharP F (ringExpChar Ω)] {m n : ℕ}
    (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) F m) (h' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) F n) : m = n :=
  (hasUniquePDegreeOfFrobeniusFinite (ringExpChar Ω) F (frobeniusFiniteOfHasPDegree (ringExpChar Ω) F m h)).2 m n h h'

theorem hasPDegree_add_trdeg_overGround (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) {e : ℕ} (he : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) κ e) : ∃ n : ℕ,
    Algebra.trdeg κ (overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc))) = n ∧
      Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) K (e + n) := by
  haveI := essFiniteType_overGround hk hA
  set L := overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc))
  haveI : CharP L (ringExpChar Ω) :=
    (RingHom.charP_iff_charP L.val.toRingHom (ringExpChar Ω)).2 inferInstance
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat L
  exact ⟨n, hn, Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg (ringExpChar Ω) κ L e n he hn⟩

theorem isThick_iff_of_isGaussTuple (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K K' : IntermediateField k Ω}
    (h : IsFinGenOverGround κ w K) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w K a) (hK' : K' = K ⊔ adjoin k (Set.range a)) :
    IsThick w K ↔ IsThick w K' := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨e, he⟩ := exists_hasPDegree_of_isAffineModel hA
  obtain ⟨n, -, t, ht⟩ := hasPDegree_add_trdeg_overGround hk hA he
  exact (isPBasis_append_and_isThick_iff_of_isGaussTuple (ringExpChar Ω) hG hK' (hK' ▸ le_sup_left)
    (fun i => hK' ▸ (le_sup_right : adjoin k (Set.range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)) t ht).2

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end PDegreeOverGround

section TranscendenceDegreeCount

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

theorem le_of_algebraicIndependent_of_isIntegral {κ M : Type u} [Field κ] [Field M] [Algebra κ M] (F : IntermediateField κ M) {d m : ℕ}
    (hd : Algebra.trdeg κ F = d) (x : Fin m → M) (hx : AlgebraicIndependent κ x) (hi : ∀ i, IsIntegral F (x i)) :
    m ≤ d := by
  let E := algebraicClosure F M
  have hE : ∀ i, x i ∈ E := fun i => mem_algebraicClosure_iff'.2 (hi i)
  have hI' : AlgebraicIndependent κ fun i => (⟨_, hE i⟩ : E) :=
    AlgebraicIndependent.of_comp (E.val.restrictScalars κ) hx
  have h2 := hI'.lift_cardinalMk_le_trdeg
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  have : FaithfulSMul κ F := (faithfulSMul_iff_algebraMap_injective κ F).2 (algebraMap κ F).injective
  rw [← trdeg_add_eq κ F, hd, trdeg_eq_zero (R := F) (A := E)] at h2
  simpa using h2

theorem exists_algebraicIndependent_of_trdeg_eq {κ F : Type u} [Field κ] [Field F] [Algebra κ F] {d : ℕ} (hd : Algebra.trdeg κ F = d) :
    ∃ x : Fin d → F, AlgebraicIndependent κ x := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' κ F
  have hc : Cardinal.mk ι = d := by rw [← hd]; exact hx.cardinalMk_eq_trdeg
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin d) := Cardinal.mk_eq_nat_iff.1 hc
  exact ⟨_, hx.1.comp ε.symm ε.symm.injective⟩

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem numResidueCoords_eq_add_residueTrdeg (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω) (hL : ∀ f, f ∈ L ↔ f ∈ K) {e : ℕ}
    (he : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) κ e) :
    C.s = e + Desingularization.residueTrdeg κ (Desingularization.restrict w L) := by
  classical
  obtain ⟨B, hB, hR0⟩ := hC
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hR0.trans (coe_centerSubalgebra (w := w) B).symm)
  have hBR : B ≤ C.R := hR ▸ le_centerSubalgebra B
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have hi : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have hκ : ∀ c : κ, (c : Ω) ∈ C.R := fun c => hBR (hB.ground_subset c c.2)
  let V := w.valuationSubring
  let kV := IsLocalRing.ResidueField V
  let j : κ →+* V := κ.subtype.codRestrict _ fun c => h1 _ (hκ c)
  letI : Algebra κ V := j.toAlgebra
  letI : Algebra κ kV := ((valuationResidue w).comp j).toAlgebra
  haveI : CharP kV (ringExpChar Ω) :=
    charP_of_injective_algebraMap (algebraMap κ kV).injective (ringExpChar Ω)
  let F : IntermediateField κ kV := (residueSubfield h1 hi).toIntermediateField fun c => ⟨c, hκ c, rfl⟩
  haveI : CharP F (ringExpChar Ω) := (RingHom.charP_iff_charP F.val.toRingHom (ringExpChar Ω)).2 inferInstance
  have hev : ∀ {m : ℕ} (W : Fin m → V) (P : MvPolynomial (Fin m) κ),
      MvPolynomial.aeval (fun i => valuationResidue w (W i)) P = valuationResidue w (MvPolynomial.aeval W P) ∧
      ((MvPolynomial.aeval W P : V) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P := fun W P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C]; exact ⟨rfl, rfl⟩
    | add P Q hP hQ => simp only [map_add, hP.1, hQ.1, ← hP.2, ← hQ.2]; exact ⟨trivial, rfl⟩
    | mul_X P i hP => simp only [map_mul, MvPolynomial.aeval_X, hP.1, ← hP.2]; exact ⟨trivial, rfl⟩
  have hind : ∀ {m : ℕ} (W : Fin m → V), Desingularization.AlgebraicIndependentResidues κ w (fun i => (W i : Ω)) ↔
      AlgebraicIndependent κ fun i => valuationResidue w (W i) := fun W => by
    rw [algebraicIndependent_iff]
    refine ⟨fun h P hP => by_contra fun h0 => ?_, fun h P hP => ?_⟩
    · rw [(hev W P).1, valuationResidue_eq_zero_iff, (hev W P).2, h P h0] at hP; exact lt_irrefl _ hP
    · rw [← (hev W P).2]
      refine le_antisymm (MvPolynomial.aeval W P).2 (not_lt.1 fun hlt => hP (h P ?_))
      rw [(hev W P).1, valuationResidue_eq_zero_iff]; exact hlt
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin_union
  have hSSubB : ∀ z ∈ S, z ∈ B := fun z hz => hS ▸ Algebra.subset_adjoin (Or.inr hz)
  let T : Finset kV := S.attach.image fun z => valuationResidue w ⟨z.1, h1 _ (hBR (hSSubB _ z.2))⟩
  have hFT : IntermediateField.adjoin κ (T : Set kV) = F := by
    refine le_antisymm (adjoin_le_iff.2 fun z hz => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨_, hBR (hSSubB _ z.2), rfl⟩
    set E := IntermediateField.adjoin κ (T : Set kV)
    let D : Subalgebra k Ω :=
      { carrier := {f | ∃ hf : w f ≤ 1, valuationResidue w ⟨f, hf⟩ ∈ E}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          have := E.mul_mem ha' hb'
          rw [← map_mul] at this
          exact ⟨_, this⟩
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          have := E.add_mem ha' hb'
          rw [← map_add] at this
          exact ⟨_, this⟩
        algebraMap_mem' := fun c => ⟨_, E.algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩⟩ }
    have hBD : B ≤ D := hS.le.trans (Algebra.adjoin_le (by
      rintro z (hz | hz)
      · exact ⟨_, E.algebraMap_mem ⟨z, hz⟩⟩
      · exact ⟨_, subset_adjoin κ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))⟩))
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, h, hh, hh1, e⟩ := mem_centerSubalgebra.1 (hR ▸ hf)
    obtain ⟨hg1, hg2⟩ := hBD hg
    obtain ⟨hh2, hh3⟩ := hBD hh
    have h0 : h ≠ 0 := by rintro rfl; simp at hh1
    have hr0 : valuationResidue w ⟨h, hh2⟩ ≠ 0 := fun hz => by rw [valuationResidue_eq_zero_iff] at hz; exact hz.ne hh1
    have : valuationResidue w ⟨f, h1 f hf⟩ = valuationResidue w ⟨g, hg1⟩ / valuationResidue w ⟨h, hh2⟩ := by
      rw [eq_div_iff hr0, ← map_mul]
      congr 1
      exact Subtype.ext (by show f * h = g; rw [e, div_mul_cancel₀ _ h0])
    rw [this]; exact E.div_mem hg2 hh3
  haveI : Algebra.EssFiniteType κ F := IntermediateField.essFiniteType_iff.2 ⟨T, hFT⟩
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat F
  let ρ : C.R →+* F := ((valuationResidue w).comp (C.R.val.toRingHom.codRestrict V fun f => h1 f f.2)).codRestrict _
    fun f => ⟨f, f.2, rfl⟩
  have hρs : Function.Surjective ρ := by rintro ⟨_, f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
  have hρ0 : ∀ f : C.R, ρ f = 0 ↔ w (f : Ω) < 1 := fun f => by
    rw [← valuationResidue_eq_zero_iff (w := w) ⟨(f : Ω), h1 f f.2⟩]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let W : Fin C.s → C.R := fun l => ⟨C.W l, C.W_mem l⟩
  have hsum : ∀ g : (Fin C.s → Fin (ringExpChar Ω)) → C.R,
      ρ (∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) =
        ∑ I, pMonomial (ringExpChar Ω) (ρ ∘ W) I * ρ (g I) ^ (ringExpChar Ω) :=
    fun g => by simp [pMonomial]
  have hco : ∀ g : (Fin C.s → Fin (ringExpChar Ω)) → C.R,
      ((∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω) : C.R) : Ω) =
        ∑ I, (∏ l, C.W l ^ (I l : ℕ)) * (g I : Ω) ^ (ringExpChar Ω) := fun g => by simp [pMonomial, W]
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) (ρ ∘ W) := by
    refine isPBasis_of_forall_eq_sum_of_isPIndependent (ringExpChar Ω) (fun z => ?_) fun a ha I => ?_
    · obtain ⟨f, rfl⟩ := hρs z
      obtain ⟨g, hg, h⟩ := C.res_pb f f.2
      refine ⟨fun I => ρ ⟨g I, hg I⟩, ?_⟩
      rw [← hsum fun I => ⟨g I, hg I⟩, ← sub_eq_zero, ← map_sub, hρ0, AddSubgroupClass.coe_sub, hco]
      exact h
    · choose g hg using fun I => hρs (a I)
      rw [← hg I, hρ0]
      refine C.res_pind (fun I => g I) (fun I => (g I).2) ?_ I
      rw [← hco, ← hρ0, hsum]
      simpa only [hg] using ha
  have hs : C.s = e + d :=
    hasPDegree_unique (Ω := Ω) ⟨_, hpb⟩ (Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg (ringExpChar Ω) κ F e d he hd)
  rw [hs]
  congr 1
  have hb : ∀ m ∈ {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W}, m ≤ d := by
    rintro m ⟨U, hU⟩
    have hU' := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff U).1 hU
    have hU1 : ∀ i, w (U i : Ω) ≤ 1 := fun i => by
      have := hU' (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rw [MvPolynomial.aeval_X] at this; exact this.le
    have hI := (hind fun i => ⟨U i, hU1 i⟩).1 hU'
    exact le_of_algebraicIndependent_of_isIntegral F hd _ hI fun i => (isResidueIntegral_iff_isIntegral_valuationResidue h1 hi _ (hU1 i)).1 ⟨hU1 i, C.res_int _ ((hL _).1 (U i).2) (hU1 i)⟩
  have hm : d ∈ {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W} := by
    obtain ⟨x, hx⟩ := exists_algebraicIndependent_of_trdeg_eq hd
    choose g hg using fun i => hρs (x i)
    refine ⟨fun i => ⟨g i, (hL _).2 (C.mem_of_mem_centerRing (g i).2)⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff _).2 ?_⟩
    refine (hind fun i => ⟨g i, h1 _ (g i).2⟩).2 ?_
    have := hx.map' (f := F.val) F.val.injective
    convert this using 1
    funext i
    exact congrArg Subtype.val (hg i)
  exact le_antisymm (le_csSup ⟨d, hb⟩ hm) (csSup_le ⟨d, hm⟩ hb)

theorem trdeg_eq_add_residueTrdeg_and_rationalRank_eq (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω) (hL : ∀ f, f ∈ L ↔ f ∈ K) :
    Algebra.trdeg κ L = (C.r + C.c + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) ∧ Desingularization.rationalRank (Desingularization.restrict w L) = C.r := by
  obtain ⟨B, hB, -⟩ := id hC
  obtain rfl : L = overGround κ K (fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)) := SetLike.ext hL
  obtain ⟨e, he⟩ := exists_hasPDegree_of_isAffineModel hB
  obtain ⟨n, hn, hK⟩ := hasPDegree_add_trdeg_overGround hk hB he
  haveI : CharP K (ringExpChar Ω) :=
    (RingHom.charP_iff_charP K.val.toRingHom (ringExpChar Ω)).2 inferInstance
  obtain ⟨t, ht, -⟩ := exists_isPBasis_coords C
  have h1 := hasPDegree_unique (Ω := Ω) ⟨t, ht⟩ hK
  have h2 := numResidueCoords_eq_add_residueTrdeg hk C hC _ hL he
  refine ⟨?_, C.r_eq.symm⟩
  rw [hn]
  simp only [ValuationChart.CoordinateIndex, Fintype.card_sum, Fintype.card_fin] at h1
  congr 1; omega

theorem numParamCoords_eq_corank (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω) (hL : ∀ f, f ∈ L ↔ f ∈ K) : C.c = corank w L := by
  obtain ⟨h1, h2⟩ := trdeg_eq_add_residueTrdeg_and_rationalRank_eq hk C hC L hL
  rw [corank, h1, h2, Cardinal.toNat_natCast]; omega

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

end TranscendenceDegreeCount

section ProductCharts

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
include p hk

theorem valuation_algebraMap_eq_one : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := by
  intro c hc
  have h1 : (algebraMap k Ω c) ^ p = algebraMap k Ω c :=
    (Subfield.mem_bot_iff_pow_eq_self Ω p).1 (hk c)
  have h0 : w (algebraMap k Ω c) ≠ 0 :=
    (Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hc)
  have h2 : w (algebraMap k Ω c) ^ (p - 1) = 1 := by
    have := congrArg w h1
    rw [map_pow, ← Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, pow_succ] at this
    exact mul_right_cancel₀ h0 (this.trans (one_mul _).symm)
  exact (pow_eq_one_iff_of_nonneg zero_le
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).1 h2

theorem existsChartAdjoinGaussUnits : ExistsChartAdjoinGaussUnits k Ω w := by
  have hw := valuation_algebraMap_eq_one (w := w) p hk
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact existsChartAdjoinGaussUnits_of_valuation_algebraMap_eq_one hw hk

theorem exists_productChart_numParamCoords_eq (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (S : Finset (Option (Fin C.r) → ℤ)) : ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), C'.c = C.c ∧ IsProductChart C a C' ∧
      (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧ ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n) := by
  have hw := valuation_algebraMap_eq_one (w := w) p hk
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact exists_isProductChart_isAdaptedMonomial hw hk K C a hG S

theorem existsProductChart : ExistsProductChart k Ω w := fun K C a hG S => by
  obtain ⟨C', -, h⟩ := exists_productChart_numParamCoords_eq p hk K C a hG S
  exact ⟨C', h⟩

theorem existsProductChartCofinal : ExistsProductChartCofinal k Ω w := existsProductChartCofinal_of_existsProductChart (existsProductChart p hk)

theorem gaussAdjoinPreserves : GaussAdjoinPreserves k Ω w := by
  have hw := valuation_algebraMap_eq_one (w := w) p hk
  have hC := existsProductChartCofinal (w := w) p hk
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  intro κ K a hK hG
  refine ⟨isFinGenOverGround_sup_adjoin hw hK a, fun hE A' hA' Ψ hΨ => ?_, isThick_iff_of_isGaussTuple hk hK (isGaussTuple_fin_one_of_isGaussVariable hG) (by simp)⟩
  obtain ⟨A, hA⟩ := hK
  obtain ⟨C₀, hC₀, -⟩ := hE A hA ∅ (by simp)
  obtain ⟨C, C', -, h1, -, -, h2, h3⟩ := hC κ K a hG hE C₀ hC₀ A' hA' Ψ hΨ
  exact ⟨C', h1, h2, h3⟩

theorem isThick_iff_isThick_adjoin_of_isGaussTuple {κ : Subfield Ω} {K : IntermediateField k Ω} (h : IsFinGenOverGround κ w K) {N : ℕ} {a : Fin N → Ω}
    (hG : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K a) : IsThick w K ↔ IsThick w (K ⊔ adjoin k (Set.range a)) := by
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact isThick_iff_of_isGaussTuple hk h hG rfl

theorem trdeg_eq_numCoords_add_residueTrdeg {κ : Subfield Ω} {K : IntermediateField k Ω} (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω)
    (hL : ∀ f, f ∈ L ↔ f ∈ K) :
    Algebra.trdeg κ L = (C.r + C.c + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) ∧ Desingularization.rationalRank (Desingularization.restrict w L) = C.r ∧ C.c = corank w L := by
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact ⟨(trdeg_eq_add_residueTrdeg_and_rationalRank_eq hk C hC L hL).1, (trdeg_eq_add_residueTrdeg_and_rationalRank_eq hk C hC L hL).2, numParamCoords_eq_corank hk C hC L hL⟩

theorem numParamCoords_eq_of_isCenterOfFiniteType {κ : Subfield Ω} {K : IntermediateField k Ω} (C C' : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (hC' : C'.IsCenterOfFiniteType κ) : C.c = C'.c := by
  have hK : IsFinGenOverGround κ w K := by
    obtain ⟨B, hB, -⟩ := hC
    exact ⟨B, hB⟩
  rw [(trdeg_eq_numCoords_add_residueTrdeg p hk C hC (fieldOverGround hK) fun _ => mem_fieldOverGround hK).2.2,
    (trdeg_eq_numCoords_add_residueTrdeg p hk C' hC' (fieldOverGround hK) fun _ => mem_fieldOverGround hK).2.2]

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end ProductCharts
