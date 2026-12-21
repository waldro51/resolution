module

public import Desingularization.LogResolution.ValuationCharts.LogValues

@[expose] public section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable {K : IntermediateField k Ω} {a : Ω}

theorem aeval_eq_sum_range_coeff (P : K[X]) :
    aeval a P = ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : Ω) * a ^ i := by
  rw [aeval_eq_sum_range]; rfl

theorem exists_valuation_aeval_eq_max_term (hG : IsGaussVariable w K a) {P : K[X]} (hP : P ≠ 0) :
    ∃ d, P.coeff d ≠ 0 ∧ (∀ i, w (P.coeff i : Ω) * w a ^ i ≤ w (P.coeff d : Ω) * w a ^ d) ∧
      w (aeval a P) = w (P.coeff d : Ω) * w a ^ d := by
  classical
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun i => w (P.coeff i : Ω) * w a ^ i)
    (nonempty_support_iff.2 hP)
  have hall : ∀ i, w (P.coeff i : Ω) * w a ^ i ≤ w (P.coeff d : Ω) * w a ^ d := by
    intro i
    by_cases hi : i ∈ P.support
    · exact hmax i hi
    · rw [notMem_support_iff.1 hi]; simp
  refine ⟨d, mem_support_iff.1 hd, hall, le_antisymm ?_ ?_⟩
  · rw [aeval_eq_sum_range_coeff]
    refine Valuation.map_sum_le w fun i _ => ?_
    rw [map_mul, map_pow]; exact hall i
  · have := hG.2 (P.map (algebraMap K Ω)) (fun i => by rw [coeff_map]; exact (P.coeff i).2) d
    rwa [coeff_map, eval_map_algebraMap] at this

theorem transcendental_of_isGaussVariable (hG : IsGaussVariable w K a) : Transcendental K a := by
  rintro ⟨P, hP, h0⟩
  obtain ⟨d, hd, -, he⟩ := exists_valuation_aeval_eq_max_term hG hP
  rw [h0, map_zero] at he
  have h1 : w (P.coeff d : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 (by exact_mod_cast hd)
  have h2 : w a ^ d ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hG.1)
  exact mul_ne_zero h1 h2 he.symm

theorem exists_eq_aeval_div_aeval_of_mem_sup {f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    ∃ r s : K[X], f = aeval a r / aeval a s := by
  have hle : (K ⊔ k⟮a⟯ : IntermediateField k Ω) ≤
      (IntermediateField.adjoin K ({a} : Set Ω)).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · exact (IntermediateField.adjoin K ({a} : Set Ω)).algebraMap_mem ⟨x, hx⟩
    · rw [IntermediateField.adjoin_simple_le_iff]; exact mem_adjoin_simple_self K a
  exact (IntermediateField.mem_adjoin_simple_iff K f).1 (hle hf)

theorem exists_valuation_eq_mul_zpow_of_mem_sup (hG : IsGaussVariable w K a) {f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) (hf0 : f ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ n : ℤ, w f = w h * w a ^ n := by
  obtain ⟨r, s, rfl⟩ := exists_eq_aeval_div_aeval_of_mem_sup hf
  have hs : aeval a s ≠ 0 := fun h => hf0 (by rw [h, div_zero])
  have hr : aeval a r ≠ 0 := fun h => hf0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨d, hd, -, he⟩ := exists_valuation_aeval_eq_max_term hG hr0
  obtain ⟨d', hd', -, he'⟩ := exists_valuation_aeval_eq_max_term hG hs0
  have hg : (r.coeff d : Ω) ≠ 0 := by exact_mod_cast hd
  have hg' : (s.coeff d' : Ω) ≠ 0 := by exact_mod_cast hd'
  have ha : w a ≠ 0 := (Valuation.ne_zero_iff w).2 hG.1
  refine ⟨(r.coeff d : Ω) / (s.coeff d' : Ω), div_mem (r.coeff d).2 (s.coeff d').2, div_ne_zero hg hg',
    (d : ℤ) - d', ?_⟩
  rw [map_div₀, map_div₀, he, he', zpow_sub₀ ha, zpow_natCast, zpow_natCast]
  field_simp
end

section
variable {hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1} {κ : Type u} [Field κ] [Algebra k κ]
  (ρ : valuationSubalgebra hw →ₐ[k] κ) (F : IntermediateField k κ)

variable {ρ F}

variable {K : IntermediateField k Ω} {a : Ω}

end

end Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
