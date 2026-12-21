module

public import Desingularization.WeightedSupNorm.TopologicalClosureAdjoin
public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis

@[expose] public section

section IntegralOrthonormalBasis

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

def IsIntegralOrthonormalBasis (Kc K1 : Subfield Kb) {r : ℕ} (β : Fin r → Kb) : Prop :=
  (∀ i, β i ∈ K1 ∧ ‖β i‖ ≤ 1) ∧
  (∀ c : Fin r → Kb, (∀ i, c i ∈ Kc) → ∀ j, ‖c j‖ ≤ ‖∑ i, β i * c i‖) ∧
  ∀ x ∈ K1, ∃ c : Fin r → Kb, (∀ i, c i ∈ Kc) ∧ x = ∑ i, β i * c i

theorem norm_coeff_le_norm_sum_of_mem_sup {e r : ℕ} (K'' K1 : Subfield Kb) (s : Fin e → Kb) (β : Fin r → Kb)
    (hs : ∀ i, ‖s i‖ ≤ 1) (hBD : Desingularization.LogResolution.AlgClosedValuedFields.IsOrthonormalDenseBasis K'' K1 s β) (c : Fin r → Kb)
    (hc : ∀ i, c i ∈ (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb)) (j : Fin r) :
    ‖c j‖ ≤ ‖∑ i, β i * c i‖ := by
  obtain ⟨Q, A, hQ, hA⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_common_denominator K'' s c hc
  set q := MvPolynomial.aeval s Q
  have hq : 0 < ‖q‖ := norm_pos_iff.2 hQ
  have hsum : (∑ i, β i * c i) * q = ∑ i, β i * MvPolynomial.aeval s (A i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hA i]
  have hT : ‖MvPolynomial.aeval s (A j)‖ ≤ ‖∑ i, β i * MvPolynomial.aeval s (A i)‖ :=
    Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_aeval_le K'' s hs (A j) (norm_nonneg _) fun I => hBD.2.1 A j I
  rw [← hsum, ← hA j, norm_mul, norm_mul] at hT
  exact le_of_mul_le_mul_right hT hq

theorem norm_coeff_le_norm_sum_of_mem_closure {e r : ℕ} (K'' Kc K1 : Subfield Kb) (s : Fin e → Kb) (β : Fin r → Kb)
    (hs : ∀ i, ‖s i‖ ≤ 1)
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hBD : Desingularization.LogResolution.AlgClosedValuedFields.IsOrthonormalDenseBasis K'' K1 s β) (c : Fin r → Kb) (hc : ∀ i, c i ∈ Kc) (j : Fin r) :
    ‖c j‖ ≤ ‖∑ i, β i * c i‖ := by
  have key : ∀ η : ℝ, 0 < η → ‖c j‖ ≤ max ‖∑ i, β i * c i‖ η := by
    intro η hη
    have hd : ∀ i, ∃ y ∈ (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb), ‖c i - y‖ < η := by
      intro i
      have hx := hc i
      rw [← SetLike.mem_coe, hKc, Metric.mem_closure_iff] at hx
      obtain ⟨y, hy, hxy⟩ := hx η hη
      exact ⟨y, hy, by rwa [dist_eq_norm] at hxy⟩
    choose c' hc'L hc'η using hd
    have h1 : ‖c j‖ ≤ max ‖c' j‖ η := by
      have e : c j = c' j + (c j - c' j) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl (hc'η j).le)
    have h2 : ‖c' j‖ ≤ ‖∑ i, β i * c' i‖ := norm_coeff_le_norm_sum_of_mem_sup K'' K1 s β hs hBD c' hc'L j
    have h3 : ‖∑ i, β i * (c' i - c i)‖ ≤ η := by
      refine Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.norm_sum_le_of_forall_le _ _ hη.le fun i _ => ?_
      rw [norm_mul, ← norm_neg (c' i - c i), neg_sub]
      calc ‖β i‖ * ‖c i - c' i‖ ≤ 1 * η := by
            gcongr
            · exact (hBD.1 i).2
            · exact (hc'η i).le
        _ = η := one_mul η
    have h4 : ∑ i, β i * c' i = ∑ i, β i * c i + ∑ i, β i * (c' i - c i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h5 : ‖∑ i, β i * c' i‖ ≤ max ‖∑ i, β i * c i‖ η := by
      rw [h4]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl h3)
    exact h1.trans (max_le (h2.trans h5) (le_max_right _ _))
  by_contra hlt
  push Not at hlt
  set T := ‖∑ i, β i * c i‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have := key ((‖c j‖ + T) / 2) (by linarith)
  rw [max_eq_right (by linarith)] at this
  linarith

theorem exists_coeffs_eq_sum_of_mem [CompleteSpace Kb] {e r : ℕ} (K'' Kc K1 : Subfield Kb) (s : Fin e → Kb)
    (β : Fin r → Kb) (hc : IsClosed (Kc : Set Kb)) (hnt : ∃ x ∈ Kc, 1 < ‖x‖)
    (hLKc : (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) ≤ Kc)
    (hBD : Desingularization.LogResolution.AlgClosedValuedFields.IsOrthonormalDenseBasis K'' K1 s β) (x : Kb) (hx : x ∈ K1) :
    ∃ c : Fin r → Kb, (∀ i, c i ∈ Kc) ∧ x = ∑ i, β i * c i := by
  set W := Submodule.span Kc (Set.range β)
  haveI : FiniteDimensional Kc W := FiniteDimensional.span_of_finite Kc (Set.finite_range β)
  have hW : IsClosed (W : Set Kb) := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isClosed_of_finiteDimensional Kc hc hnt W
  have hxW : x ∈ W := by
    rw [← SetLike.mem_coe, ← hW.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, h, hh, hxa⟩ := hBD.2.2 x hx ε hε
    refine ⟨∑ i, β i * MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h, ?_, ?_⟩
    · refine W.sum_mem fun i _ => ?_
      have ht : MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h ∈ Kc :=
        hLKc (Subfield.div_mem _ (Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.aeval_mem_sup_closure_range K'' s (a i)) (Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.aeval_mem_sup_closure_range K'' s h))
      have := W.smul_mem (⟨_, ht⟩ : Kc) (Submodule.subset_span ⟨i, rfl⟩)
      convert this using 1
      show _ = (MvPolynomial.aeval s (a i) / MvPolynomial.aeval s h) * β i
      ring
    · rwa [dist_eq_norm]
  obtain ⟨c, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 hxW
  refine ⟨fun i => (c i : Kb), fun i => (c i).2, ?_⟩
  rw [← hcx]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (c i : Kb) * β i = _
  ring

theorem isIntegralOrthonormalBasis_of_isOrthonormalDenseBasis [CompleteSpace Kb] {e r : ℕ} (K'' Kc K1 : Subfield Kb) (s : Fin e → Kb)
    (β : Fin r → Kb) (hs : ∀ i, ‖s i‖ ≤ 1) (hc : IsClosed (Kc : Set Kb)) (hnt : ∃ x ∈ Kc, 1 < ‖x‖)
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hBD : Desingularization.LogResolution.AlgClosedValuedFields.IsOrthonormalDenseBasis K'' K1 s β) : IsIntegralOrthonormalBasis Kc K1 β := by
  have hLKc : (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) ≤ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure hx
  exact ⟨fun i => hBD.1 i, fun c hc' j => norm_coeff_le_norm_sum_of_mem_closure K'' Kc K1 s β hs hKc hBD c hc' j,
    fun x hx => exists_coeffs_eq_sum_of_mem K'' Kc K1 s β hc hnt hLKc hBD x hx⟩

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end IntegralOrthonormalBasis

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

def valuationSubring (K1 : Subfield Kb) : Subring Kb := K1.toSubring ⊓ Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.closedUnitBall

theorem mem_valuationSubring {K1 : Subfield Kb} {x : Kb} : x ∈ valuationSubring K1 ↔ x ∈ K1 ∧ ‖x‖ ≤ 1 := Iff.rfl

def maximalIdeal (K1 : Subfield Kb) : Ideal (valuationSubring K1) where
  carrier := {x | ‖(x : Kb)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : Kb) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ‖((c * x : valuationSubring K1) : Kb)‖ < 1
    push_cast
    rw [norm_mul]
    have hc : ‖(c : Kb)‖ ≤ 1 := (mem_valuationSubring.1 c.2).2
    have hx' : ‖(x : Kb)‖ < 1 := hx
    nlinarith [norm_nonneg (c : Kb), norm_nonneg (x : Kb)]

theorem mem_maximalIdeal {K1 : Subfield Kb} {x : valuationSubring K1} : x ∈ maximalIdeal K1 ↔ ‖(x : Kb)‖ < 1 := Iff.rfl

instance instIsMaximalMaximalIdeal (K1 : Subfield Kb) : (maximalIdeal K1).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_maximalIdeal], fun J x hJ hx hxJ => ?_⟩
  rw [mem_maximalIdeal, not_lt] at hx
  have hx1 : ‖(x : Kb)‖ = 1 := le_antisymm (mem_valuationSubring.1 x.2).2 hx
  have hx0 : (x : Kb) ≠ 0 := by intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
  have hy : (x : Kb)⁻¹ ∈ valuationSubring K1 :=
    mem_valuationSubring.2 ⟨K1.inv_mem (mem_valuationSubring.1 x.2).1, by rw [norm_inv, hx1, inv_one]⟩
  have e : (⟨_, hy⟩ : valuationSubring K1) * x = 1 := Subtype.ext (by push_cast; exact inv_mul_cancel₀ hx0)
  rw [← e]; exact J.mul_mem_left _ hxJ

abbrev residueField (K1 : Subfield Kb) := valuationSubring K1 ⧸ maximalIdeal K1

noncomputable instance instFieldResidueField (K1 : Subfield Kb) : Field (residueField K1) := Ideal.Quotient.field _

noncomputable abbrev residue (K1 : Subfield Kb) : valuationSubring K1 →+* residueField K1 := Ideal.Quotient.mk _

theorem residue_eq_zero_iff {K1 : Subfield Kb} {x : valuationSubring K1} : residue K1 x = 0 ↔ ‖(x : Kb)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem residue_eq_iff {K1 : Subfield Kb} {x y : valuationSubring K1} : residue K1 x = residue K1 y ↔ ‖(x : Kb) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; rfl

theorem residue_surjective (K1 : Subfield Kb) : Function.Surjective (residue K1) := Ideal.Quotient.mk_surjective

def residueSubfield (Kc K1 : Subfield Kb) (h : Kc ≤ K1) : Subfield (residueField K1) where
  carrier := {y | ∃ x : valuationSubring K1, (x : Kb) ∈ Kc ∧ residue K1 x = y}
  zero_mem' := ⟨0, Kc.zero_mem, map_zero _⟩
  one_mem' := ⟨1, Kc.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, Kc.add_mem ha hb, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, Kc.mul_mem ha hb, map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, Kc.neg_mem ha, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h1 : ‖(a : Kb)‖ < 1
    · rw [residue_eq_zero_iff.2 h1, inv_zero]; exact ⟨0, Kc.zero_mem, map_zero _⟩
    · have ha1 : ‖(a : Kb)‖ = 1 := le_antisymm (mem_valuationSubring.1 a.2).2 (not_lt.1 h1)
      have ha0 : (a : Kb) ≠ 0 := by intro h0; rw [h0, norm_zero] at ha1; exact zero_ne_one ha1
      have hy : (a : Kb)⁻¹ ∈ valuationSubring K1 :=
        mem_valuationSubring.2 ⟨h (Kc.inv_mem ha), by rw [norm_inv, ha1, inv_one]⟩
      refine ⟨⟨_, hy⟩, Kc.inv_mem ha, ?_⟩
      have e : (⟨_, hy⟩ : valuationSubring K1) * a = 1 := Subtype.ext (by push_cast; exact inv_mul_cancel₀ ha0)
      have e2 := congrArg (residue K1) e
      rw [map_mul, map_one] at e2
      exact (eq_inv_of_mul_eq_one_left e2)

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis
