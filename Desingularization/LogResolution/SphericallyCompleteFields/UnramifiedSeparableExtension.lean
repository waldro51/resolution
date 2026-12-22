module

public import Desingularization.WeightedSupNorm.TopologicalClosureAdjoin
public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
public import Desingularization.WeightedSupNorm.SpanPowersSeparable
public import Mathlib.Algebra.BigOperators.Field
public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
public import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound

@[expose] public section

section NormedResidueField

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

end NormedResidueField

section OrthonormalPBasisReindex

section ResidueBasis

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem mem_valuationSubring_of_isIntegralOrthonormalBasis {Kc K1 : Subfield Kb} {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) (i : Fin r) :
    β i ∈ valuationSubring K1 := mem_valuationSubring.2 (hob.1 i)

noncomputable def basisResidues {Kc K1 : Subfield Kb} {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) :
    Fin r → residueField K1 := fun i => residue K1 ⟨β i, mem_valuationSubring_of_isIntegralOrthonormalBasis hob i⟩

theorem residue_mem_residueSubfield {Kc K1 : Subfield Kb} (h : Kc ≤ K1) (x : valuationSubring K1) (hx : (x : Kb) ∈ Kc) :
    residue K1 x ∈ residueSubfield Kc K1 h := ⟨x, hx, rfl⟩

theorem mem_span_basisResidues {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β)
    (y : residueField K1) : y ∈ Submodule.span (residueSubfield Kc K1 h) (Set.range (basisResidues hob)) := by
  obtain ⟨x, rfl⟩ := residue_surjective K1 y
  obtain ⟨c, hcK, hxc⟩ := hob.2.2 x (mem_valuationSubring.1 x.2).1
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := fun i => (hob.2.1 c hcK i).trans (hxc ▸ (mem_valuationSubring.1 x.2).2)
  have hcO : ∀ i, c i ∈ valuationSubring K1 := fun i => mem_valuationSubring.2 ⟨h (hcK i), hc1 i⟩
  have hx : x = ∑ i, (⟨β i, mem_valuationSubring_of_isIntegralOrthonormalBasis hob i⟩ : valuationSubring K1) * ⟨c i, hcO i⟩ := by
    apply Subtype.ext; push_cast; exact hxc
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := Submodule.smul_mem (Submodule.span (residueSubfield Kc K1 h) (Set.range (basisResidues hob)))
    (⟨_, residue_mem_residueSubfield h ⟨c i, hcO i⟩ (hcK i)⟩ : residueSubfield Kc K1 h) (Submodule.subset_span ⟨i, rfl⟩)
  convert this using 1
  rw [map_mul, mul_comm]; rfl

theorem linearIndependent_basisResidues {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) :
    LinearIndependent (residueSubfield Kc K1 h) (basisResidues hob) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  have hl : ∀ i, ∃ x : valuationSubring K1, (x : Kb) ∈ Kc ∧ residue K1 x = g i := fun i => (g i).2
  choose x hxK hxg using hl
  have hS : residue K1 (∑ i, (⟨β i, mem_valuationSubring_of_isIntegralOrthonormalBasis hob i⟩ : valuationSubring K1) * x i) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hxg i, mul_comm]; rfl
  rw [residue_eq_zero_iff] at hS
  push_cast at hS
  have h1 := hob.2.1 (fun i => (x i : Kb)) hxK j
  have hxj : ¬ ‖(x j : Kb)‖ < 1 := by
    rw [← residue_eq_zero_iff, hxg j]; exact fun h0 => hj (Subtype.ext h0)
  exact hxj (lt_of_le_of_lt h1 hS)

theorem finrank_residueField_eq {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ} {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) :
    FiniteDimensional (residueSubfield Kc K1 h) (residueField K1) ∧ Module.finrank (residueSubfield Kc K1 h) (residueField K1) = r := by
  have hsp : ⊤ ≤ Submodule.span (residueSubfield Kc K1 h) (Set.range (basisResidues hob)) := fun y _ => mem_span_basisResidues h hob y
  set B := Module.Basis.mk (linearIndependent_basisResidues h hob) hsp
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

theorem charP_residueField (p : ℕ) [Fact p.Prime] [CharP Kb p] (K1 : Subfield Kb) : CharP (residueField K1) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have : (p : valuationSubring K1) = 0 := Subtype.ext (by push_cast; exact CharP.cast_eq_zero Kb p)
  rw [← map_natCast (residue K1), this, map_zero]

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end ResidueBasis

section SeparableResidueField

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem mem_span_pow_of_isOrthonormalPBasis (p : ℕ) [Fact p.Prime] {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {σ : Type} [Fintype σ]
    [DecidableEq σ] (z : σ → K1) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hzc : ∀ m, ((z m : K1) : Kb) ∈ Kc)
    (y : residueField K1) : y ∈ Submodule.span (residueSubfield Kc K1 h) (Set.range fun w : residueField K1 => w ^ p) := by
  have hp : p.Prime := Fact.out
  obtain ⟨x, rfl⟩ := residue_surjective K1 y
  set xK : K1 := ⟨x, (mem_valuationSubring.1 x.2).1⟩
  obtain ⟨a, ha⟩ := hz.1 xK
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := (hz.2 a fun _ => ⟨0, hp.pos⟩).2
  have hxK : ‖xK‖ ≤ 1 := (mem_valuationSubring.1 x.2).2
  have ha1 : ∀ J, ‖a J‖ ≤ 1 := by
    intro J
    have h1 := (hz.2 a J).1
    rw [← ha] at h1
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (h1.trans hxK)
  have hPc : ∀ I : σ → Fin p, ((∏ m, z m ^ (I m : ℕ) : K1) : Kb) ∈ Kc := by
    intro I; push_cast; exact Kc.prod_mem fun m _ => Kc.pow_mem (hzc m) _
  have hP1 : ∀ I : σ → Fin p, ‖((∏ m, z m ^ (I m : ℕ) : K1) : Kb)‖ ≤ 1 := by
    intro I
    push_cast
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 m)
  have hPO : ∀ I : σ → Fin p, ((∏ m, z m ^ (I m : ℕ) : K1) : Kb) ∈ valuationSubring K1 :=
    fun I => mem_valuationSubring.2 ⟨(∏ m, z m ^ (I m : ℕ) : K1).2, hP1 I⟩
  have haO : ∀ I, ((a I : K1) : Kb) ∈ valuationSubring K1 := fun I => mem_valuationSubring.2 ⟨(a I).2, ha1 I⟩
  have hx : x = ∑ I, (⟨_, hPO I⟩ : valuationSubring K1) * (⟨_, haO I⟩ : valuationSubring K1) ^ p := by
    apply Subtype.ext
    have := congrArg Subtype.val ha
    push_cast at this ⊢
    exact this
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  have := Submodule.smul_mem (Submodule.span (residueSubfield Kc K1 h) (Set.range fun w : residueField K1 => w ^ p))
    (⟨_, residue_mem_residueSubfield h ⟨_, hPO I⟩ (hPc I)⟩ : residueSubfield Kc K1 h)
    (Submodule.subset_span ⟨residue K1 ⟨_, haO I⟩, rfl⟩)
  convert this using 1
  rw [map_mul, map_pow]; rfl

theorem isSeparable_residueField (p : ℕ) [Fact p.Prime] [CharP Kb p] {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {r : ℕ}
    {β : Fin r → Kb} (hob : IsIntegralOrthonormalBasis Kc K1 β) {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → K1)
    (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hzc : ∀ m, ((z m : K1) : Kb) ∈ Kc) :
    Algebra.IsSeparable (residueSubfield Kc K1 h) (residueField K1) := by
  haveI := (finrank_residueField_eq h hob).1
  haveI := charP_residueField p K1
  exact Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isSeparable_of_mem_span_range_pow p (mem_span_pow_of_isOrthonormalPBasis p h z hz hzc)

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end SeparableResidueField

section MonicLift

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem eval_map_subtype {K1 : Subfield Kb} (gO : (valuationSubring K1)[X]) (t : valuationSubring K1) :
    (gO.map (valuationSubring K1).subtype).eval (t : Kb) = (gO.eval t).1 := by
  rw [eval_map]
  exact Polynomial.eval₂_at_apply (valuationSubring K1).subtype t

theorem residue_eval {K1 : Subfield Kb} (gO : (valuationSubring K1)[X]) (t : valuationSubring K1) :
    residue K1 (gO.eval t) = (gO.map (residue K1)).eval (residue K1 t) := by
  rw [eval_map]
  exact (Polynomial.eval₂_at_apply (residue K1) t).symm

theorem exists_monic_lift {Kc K1 L : Subfield Kb} (h : Kc ≤ K1) (hLc : L ≤ Kc)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε)
    (μ : (residueSubfield Kc K1 h)[X]) (hμ : μ.Monic) :
    ∃ gO : (valuationSubring K1)[X], gO.Monic ∧ (∀ i, ((gO.coeff i : valuationSubring K1) : Kb) ∈ L) ∧
      gO.map (residue K1) = μ.map (residueSubfield Kc K1 h).subtype := by
  set d := μ.natDegree
  have hl : ∀ i : Fin d, ∃ y : valuationSubring K1, (y : Kb) ∈ L ∧ residue K1 y = (μ.coeff i : residueField K1) := by
    intro i
    obtain ⟨x, hxK, hxr⟩ := (μ.coeff i).2
    obtain ⟨y, hyL, hxy⟩ := hdense _ hxK 1 one_pos
    have hy1 : ‖y‖ ≤ 1 := by
      have e : y = (x : Kb) + -((x : Kb) - y) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_valuationSubring.1 x.2).2 ?_)
      rw [norm_neg]
      exact hxy.le
    refine ⟨⟨y, mem_valuationSubring.2 ⟨h (hLc hyL), hy1⟩⟩, hyL, ?_⟩
    rw [← hxr, residue_eq_iff]
    show ‖y - (x : Kb)‖ < 1
    rw [← norm_neg, neg_sub]
    exact hxy
  choose y hyL hyr using hl
  refine ⟨X ^ d + ∑ i : Fin d, C (y i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_, ?_⟩
  · intro k
    rw [coeff_add, finsetSum_coeff]
    push_cast
    refine L.add_mem ?_ (L.sum_mem fun i _ => ?_)
    · rw [coeff_X_pow]
      split_ifs <;> simp [L.one_mem, L.zero_mem]
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hyL i
      · simp [L.zero_mem]
  · rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    conv_rhs => rw [hμ.as_sum]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_X, hyr i]
    rfl

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end MonicLift

section SimpleRootLift

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem exists_simple_root_lift_of_isSeparable [CompleteSpace Kb] {Kc K1 L : Subfield Kb} (h : Kc ≤ K1) (hLc : L ≤ Kc)
    (hK1c : IsClosed (K1 : Set Kb)) (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε)
    (α : residueField K1) (hαs : IsSeparable (residueSubfield Kc K1 h) α) :
    ∃ (θ : Kb) (hθ : θ ∈ valuationSubring K1), residue K1 ⟨θ, hθ⟩ = α ∧ ∃ g : Kb[X], g.Monic ∧
      (∀ i, g.coeff i ∈ L ∧ ‖g.coeff i‖ ≤ 1) ∧ g.eval θ = 0 ∧ ‖g.derivative.eval θ‖ = 1 := by
  set μ := minpoly (residueSubfield Kc K1 h) α
  have hμ : μ.Monic := minpoly.monic hαs.isIntegral
  obtain ⟨gO, hgm, hgL, hgmap⟩ := exists_monic_lift h hLc hdense μ hμ
  set g := gO.map (valuationSubring K1).subtype with hg
  have hgc : ∀ i, g.coeff i = ((gO.coeff i : valuationSubring K1) : Kb) := fun i => by rw [hg, coeff_map]; rfl
  have hg1 : ∀ i, ‖g.coeff i‖ ≤ 1 := fun i => by rw [hgc]; exact (mem_valuationSubring.1 (gO.coeff i).2).2
  have hgK : ∀ i, g.coeff i ∈ K1 := fun i => by rw [hgc]; exact (mem_valuationSubring.1 (gO.coeff i).2).1
  obtain ⟨t, ht⟩ := residue_surjective K1 α
  have ev : (μ.map (residueSubfield Kc K1 h).subtype).eval α = 0 := by
    rw [eval_map]; exact minpoly.aeval _ _
  have dv : (μ.map (residueSubfield Kc K1 h).subtype).derivative.eval α ≠ 0 := by
    rw [derivative_map, eval_map]
    exact (show μ.Separable from hαs).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have h1 : ‖g.eval (t : Kb)‖ < 1 := by
    rw [hg, eval_map_subtype, ← residue_eq_zero_iff, residue_eval, hgmap, ht, ev]
  have h2 : ‖g.derivative.eval (t : Kb)‖ = 1 := by
    rw [hg, derivative_map, eval_map_subtype]
    refine le_antisymm (mem_valuationSubring.1 (gO.derivative.eval t).2).2 (not_lt.1 fun hlt => dv ?_)
    rw [← residue_eq_zero_iff, residue_eval, ← derivative_map, hgmap, ht] at hlt
    exact hlt
  have ht1 := mem_valuationSubring.1 t.2
  obtain ⟨θ, hθK, hθ0, hθt, hθd, hθ1⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_root_of_norm_eval_lt_sq K1 hK1c g hg1 hgK t ht1.2 ht1.1
    (by rw [h2]; norm_num; exact h1)
  rw [h2] at hθt hθd
  refine ⟨θ, mem_valuationSubring.2 ⟨hθK, hθ1⟩, ?_, g, hgm.map _, fun i => ⟨by rw [hgc]; exact hgL i, hg1 i⟩,
    hθ0, hθd⟩
  rw [← ht, residue_eq_iff]; exact hθt

theorem linearIndependent_of_linearIndependent_residue {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {d : ℕ} (y : Fin d → valuationSubring K1)
    (hli : LinearIndependent (residueSubfield Kc K1 h) fun i => residue K1 (y i)) :
    LinearIndependent Kc fun i => (y i : Kb) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg j
  by_contra hj
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(g i : Kb)‖) ⟨j, Finset.mem_univ _⟩
  have hm0 : (g m : Kb) ≠ 0 := by
    intro h0
    have := hm j (Finset.mem_univ _)
    rw [h0, norm_zero] at this
    exact hj (Subtype.ext (norm_le_zero_iff.1 this))
  set b : Fin d → Kb := fun i => (g i : Kb) / g m
  have hbK : ∀ i, b i ∈ Kc := fun i => Kc.div_mem (g i).2 (g m).2
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    simp only [b, norm_div]
    exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) (norm_nonneg _)
  have hbO : ∀ i, b i ∈ valuationSubring K1 := fun i => mem_valuationSubring.2 ⟨h (hbK i), hb1 i⟩
  have hsum : ∑ i, (⟨b i, hbO i⟩ : valuationSubring K1) * y i = 0 := by
    apply Subtype.ext
    push_cast
    have := congrArg (fun x => x / (g m : Kb)) hg
    simp only [zero_div, Finset.sum_div] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (g i : Kb) / g m * y i = (g i : Kb) * y i / g m
    ring
  have hres := congrArg (residue K1) hsum
  rw [map_sum, map_zero] at hres
  have := hli (fun i => ⟨residue K1 ⟨b i, hbO i⟩, residue_mem_residueSubfield h _ (hbK i)⟩) (by
    rw [← hres]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_mul]; rfl) m
  have hbm : b m = 1 := div_self hm0
  have e : residue K1 ⟨b m, hbO m⟩ = 1 := by
    rw [← map_one (residue K1)]; congr 1; exact Subtype.ext hbm
  have := congrArg Subtype.val this
  simp only [ZeroMemClass.coe_zero] at this
  rw [e] at this
  exact one_ne_zero this

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end SimpleRootLift

section MonicGeneratorUnitDerivative

open Polynomial Filter Topology

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem exists_generator_monic_norm_derivative_eq_one [CompleteSpace Kb] (p : ℕ) [Fact p.Prime] [CharP Kb p] (Kc L : Subfield Kb)
    (hLc : L ≤ Kc) (hc : IsClosed (Kc : Set Kb)) (hnt : ∃ x ∈ Kc, 1 < ‖x‖)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε) (θ₁ : Kb) (hθ₁ : IsIntegral Kc θ₁)
    (K1 : Subfield Kb) (hK1 : K1 = Kc ⊔ Subfield.closure {θ₁})
    {r : ℕ} (β : Fin r → Kb) (hob : IsIntegralOrthonormalBasis Kc K1 β) {σ : Type} [Fintype σ]
    [DecidableEq σ] (z : σ → K1) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hzc : ∀ m, ((z m : K1) : Kb) ∈ Kc) :
    ∃ (θ : Kb) (g : Kb[X]), Kc ⊔ Subfield.closure {θ} = Kc ⊔ Subfield.closure {θ₁} ∧ g.Monic ∧
      (∀ i, g.coeff i ∈ L ∧ ‖g.coeff i‖ ≤ 1) ∧ g.eval θ = 0 ∧ ‖g.derivative.eval θ‖ = 1 := by
  have h : Kc ≤ K1 := hK1 ▸ le_sup_left
  have hK1c : IsClosed (K1 : Set Kb) := hK1 ▸ Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isClosed_sup_closure_of_isIntegral Kc hc hnt hθ₁
  haveI := (finrank_residueField_eq h hob).1
  have hr := (finrank_residueField_eq h hob).2
  haveI := isSeparable_residueField p h hob z hz hzc
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (residueSubfield Kc K1 h) (residueField K1)
  have hαs : IsSeparable (residueSubfield Kc K1 h) α := Algebra.IsSeparable.isSeparable _ α
  have hd : (minpoly (residueSubfield Kc K1 h) α).natDegree = r := by
    rw [← IntermediateField.adjoin.finrank hαs.isIntegral, hα, IntermediateField.finrank_top', hr]
  obtain ⟨θ, hθO, hθα, g, hgm, hgc, hg0, hgd⟩ := exists_simple_root_lift_of_isSeparable h hLc hK1c hdense α hαs
  refine ⟨θ, g, ?_, hgm, hgc, hg0, hgd⟩
  rw [← hK1]
  set E := IntermediateField.adjoin Kc {θ}
  set E1 := IntermediateField.adjoin Kc {θ₁}
  have hmem1 : ∀ x, x ∈ K1 → x ∈ E1 := fun x hx => by rw [hK1, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin] at hx; exact hx
  have hθE1 : θ ∈ E1 := hmem1 θ (mem_valuationSubring.1 hθO).1
  have hθint : IsIntegral Kc θ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isIntegral_of_mem_sup_closure Kc hθ₁ (by rw [← hK1]; exact (mem_valuationSubring.1 hθO).1)
  haveI : FiniteDimensional Kc E1 := IntermediateField.adjoin.finiteDimensional hθ₁
  haveI : FiniteDimensional Kc E := IntermediateField.adjoin.finiteDimensional hθint
  have hle : E ≤ E1 := IntermediateField.adjoin_simple_le_iff.2 hθE1
  have h1 : Module.finrank Kc E1 ≤ r := by
    set β' : Fin r → E1 := fun i => ⟨β i, hmem1 _ (hob.1 i).1⟩
    have hsp : Submodule.span Kc (Set.range β') = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨c, hcK, hxc⟩ := hob.2.2 x.1 (by rw [hK1, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin]; exact x.2)
      have hx : x = ∑ i, (⟨c i, hcK i⟩ : Kc) • β' i := by
        apply Subtype.ext
        rw [hxc]
        simp only [IntermediateField.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show _ = (c i) * β i
        ring
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := finrank_range_le_card (R := Kc) β'
    rw [Set.finrank, hsp, finrank_top] at this
    simpa using this
  have h2 : r ≤ Module.finrank Kc E := by
    set d := (minpoly (residueSubfield Kc K1 h) α).natDegree
    set y : Fin d → valuationSubring K1 := fun i => (⟨θ, hθO⟩ : valuationSubring K1) ^ (i : ℕ)
    have hli : LinearIndependent (residueSubfield Kc K1 h) fun i => residue K1 (y i) := by
      have := linearIndependent_pow (K := residueSubfield Kc K1 h) α
      have hfun : (fun i : Fin d => residue K1 (y i)) = fun i : Fin d => α ^ (i : ℕ) := by
        funext i; simp only [y, map_pow, hθα]
      rw [hfun]; exact this
    have hli2 := linearIndependent_of_linearIndependent_residue h y hli
    have hpow : ∀ i : Fin d, θ ^ (i : ℕ) ∈ E := fun i =>
      pow_mem (IntermediateField.mem_adjoin_simple_self Kc θ) _
    set w : Fin d → E := fun i => ⟨θ ^ (i : ℕ), hpow i⟩
    have hw : LinearIndependent Kc w := by
      refine LinearIndependent.of_comp E.val.toLinearMap ?_
      have hfun2 : (E.val.toLinearMap ∘ w) = fun i => ((y i : valuationSubring K1) : Kb) := by
        ext i
        show θ ^ (i : ℕ) = ((⟨θ, hθO⟩ ^ (i : ℕ) : valuationSubring K1) : Kb)
        rw [SubmonoidClass.coe_pow]
      rw [hfun2]; exact hli2
    have := hw.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    rw [← hd]; exact this
  have heq : E = E1 := IntermediateField.eq_of_le_of_finrank_le hle (h1.trans h2)
  rw [hK1, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin]
  exact congrArg IntermediateField.toSubfield heq

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end MonicGeneratorUnitDerivative

section OrthonormalPBasisReindex

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

variable {E : Type u} [NormedField E]

theorem sum_prod_pow_mul_pow_comp_equiv_symm {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (p : ℕ)
    (eq : σ ≃ τ) (z : σ → E) (a : (σ → Fin p) → E) :
    ∑ I : τ → Fin p, (∏ m, (z ∘ eq.symm) m ^ (I m : ℕ)) * (a (I ∘ eq)) ^ p =
      ∑ I : σ → Fin p, (∏ m, z m ^ (I m : ℕ)) * a I ^ p := by
  set F : (τ → Fin p) ≃ (σ → Fin p) := Equiv.arrowCongr eq.symm (Equiv.refl _)
  have hF : ∀ I : τ → Fin p, F I = I ∘ eq := fun I => by
    funext m; simp [F, Equiv.arrowCongr_apply]
  rw [← Equiv.sum_comp F.symm]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h1 : (F.symm I) ∘ eq = I := by
    have := hF (F.symm I); rw [Equiv.apply_symm_apply] at this; exact this.symm
  rw [h1]
  congr 1
  rw [← Equiv.prod_comp eq]
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact congrArg (fun k : Fin p => z m ^ (k : ℕ)) (congrFun h1 m)

theorem isOrthonormalPBasis_comp_equiv_symm {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (p : ℕ) (eq : σ ≃ τ) (z : σ → E) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (z ∘ eq.symm) := by
  refine ⟨fun x => ?_, fun a' J' => ?_⟩
  · obtain ⟨a, ha⟩ := hz.1 x
    refine ⟨fun I => a (I ∘ eq), ?_⟩
    rw [sum_prod_pow_mul_pow_comp_equiv_symm p eq z a]; exact ha
  · set a : (σ → Fin p) → E := fun I => a' (I ∘ eq.symm)
    have ha : ∀ I : τ → Fin p, a (I ∘ eq) = a' I := fun I => by
      simp only [a]; congr 1; funext m; simp
    have hs := sum_prod_pow_mul_pow_comp_equiv_symm p eq z a
    simp only [ha] at hs
    rw [hs]
    obtain ⟨h1, h2⟩ := hz.2 a (J' ∘ eq)
    refine ⟨?_, fun m => h2 _⟩
    rw [← ha J']; exact h1

end Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis

end OrthonormalPBasisReindex

end OrthonormalPBasisReindex

open Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AdditivePolynomials.IntegralOrthonormalBasis Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem separableExtensionUnramified_of_existsDenseOrthonormalFamily {p : ℕ} [Fact p.Prime] (hS : Desingularization.LogResolution.AlgClosedValuedFields.ExistsDenseOrthonormalFamily.{u} p) (hPB : OrthonormalPBasisStability.{u} p) :
    SeparableExtensionUnramified.{u} p := by
  intro Kb _ _ _ _ K'' Kc j e u s θ₀ hsph hval hu hus hKc hsep
  set L : Subfield Kb := K'' ⊔ Subfield.closure (Set.range s) with hL
  have hLc : L ≤ Kc := fun x hx => by rw [← SetLike.mem_coe, hKc]; exact subset_closure hx
  have hK''L : K'' ≤ L := le_sup_left
  have hc : IsClosed (Kc : Set Kb) := by rw [hKc]; exact isClosed_closure
  have hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r := by
    intro r hr
    obtain ⟨x, hx, hxr, -⟩ := hval r hr.le
    refine ⟨x, hLc (hK''L hx), ?_, hxr.le⟩
    rintro rfl; rw [norm_zero] at hxr; linarith
  have hnt := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_one_lt_norm_of_small Kc hsmall
  have hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε := by
    intro x hx ε hε
    rw [← SetLike.mem_coe, hKc, Metric.mem_closure_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨y, hy, by rwa [dist_eq_norm] at hxy⟩
  obtain ⟨θ₁, hθ₁s, hK⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_isSeparable_generator_of_dense Kc L hLc hc hsmall hdense θ₀ hsep
  let zc : Fin j ⊕ Fin e → Kc := fun i => ⟨Sum.elim (fun a => (u a : Kb)) s i, by
    rcases i with a | a
    · exact hLc (hK''L (u a).2)
    · exact hLc ((le_sup_right : Subfield.closure _ ≤ L) (Subfield.subset_closure ⟨a, rfl⟩))⟩
  obtain ⟨hzcPB, hGauss⟩ := hPB.2.2.1 Kb K'' Kc j e u s zc hu hus hKc (fun i => rfl)
  have hs1 : ∀ i, ‖s i‖ ≤ 1 := fun i =>
    (hus.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 (Sum.inr i)
  have hθ₁K : θ₁ ∈ Kc ⊔ Subfield.closure {θ₀} := hK ▸ Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.mem_sup_closure_self Kc θ₁
  have hθ₁int : IsIntegral Kc θ₁ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isIntegral_of_mem_sup_closure Kc hsep.isIntegral hθ₁K
  have hK1c : IsClosed ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb) :=
    Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.isClosed_sup_closure_of_isIntegral Kc hc hnt hθ₁int
  have hK1F := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_eq_closure_sup_closure_insert K'' Kc s θ₁ hKc hK1c
  obtain ⟨r, β, -, hBD⟩ := hS Kb K'' (K'' ⊔ Subfield.closure (insert θ₁ (Set.range s)))
    (Kc ⊔ Subfield.closure {θ₁}) hsph
    (fun r hr => by obtain ⟨x, hx, hxr, -⟩ := hval r hr; exact ⟨x, hx, hxr⟩) j e u s θ₁ hu hGauss hs1
    hθ₁s rfl hK1F
  have hob := isIntegralOrthonormalBasis_of_isOrthonormalDenseBasis K'' Kc _ s β hs1 hc hnt hKc hBD
  let eqv := finSumFinEquiv (m := j) (n := e)
  let z' : Fin (j + e) → Kc := zc ∘ eqv.symm
  have hz'1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z' := isOrthonormalPBasis_comp_equiv_symm p eqv zc hzcPB
  have hz'2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (z' i : Kb)) :=
    isOrthonormalPBasis_comp_equiv_symm p eqv (Sum.elim (fun a => (u a : Kb)) s) hus
  have hKcK1 : Kc ≤ Kc ⊔ Subfield.closure {θ₁} := le_sup_left
  have hsepK1 : ∀ x ∈ Kc ⊔ Subfield.closure {θ₁}, IsSeparable Kc x := by
    intro x hx
    rw [hK, Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.sup_closure_singleton_eq_adjoin] at hx
    haveI : Algebra.IsSeparable Kc (IntermediateField.adjoin Kc {θ₀}) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable Kc Kb).2 hsep
    have h1 := Algebra.IsSeparable.isSeparable Kc (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ₀})
    have h2 : minpoly Kc x = minpoly Kc (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ₀}) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin Kc {θ₀}) Kb).injective
        (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ₀})
    show (minpoly Kc x).Separable
    rw [h2]; exact h1
  have hzK1 := hPB.2.1 Kb Kc (Kc ⊔ Subfield.closure {θ₁}) (j + e) z' hKcK1 hz'1 hz'2 hsepK1
  obtain ⟨θ, g, hθ, hgm, hgc, hg0, hgd⟩ := exists_generator_monic_norm_derivative_eq_one p Kc L hLc hc hnt hdense θ₁ hθ₁int
    (Kc ⊔ Subfield.closure {θ₁}) rfl β hob _ hzK1 (fun i => (z' i).2)
  exact ⟨θ, g, hθ.trans hK, hgm, hgc, hg0, hgd⟩

end Desingularization.LogResolution.AdditivePolynomials
