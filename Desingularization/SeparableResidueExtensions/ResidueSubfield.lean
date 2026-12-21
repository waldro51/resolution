module

public import Desingularization.SeparableResidueExtensions.NormedFieldResidue
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section

section SeparableRangeCriterion

open Polynomial

namespace Desingularization.NilpotentDerivations.PrimitiveElements

section
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

lemma isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero (h : F[X]) (θ : L) (h0 : aeval θ h = 0) (hd : aeval θ (derivative h) ≠ 0) :
    IsSeparable F θ := by
  have hh : h ≠ 0 := by rintro rfl; simp at hd
  have hint : IsIntegral F θ := ⟨h * C h.leadingCoeff⁻¹,
    Polynomial.monic_mul_leadingCoeff_inv hh,
    by simp [Polynomial.eval₂_mul, ← aeval_def, h0]⟩
  obtain ⟨k, hk⟩ := minpoly.dvd F θ h0
  have hd' : aeval θ (derivative h) = aeval θ (derivative (minpoly F θ)) * aeval θ k := by
    rw [hk, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  unfold IsSeparable
  rw [separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hz
  rw [hz, map_zero, zero_mul] at hd'
  exact hd hd'

lemma mem_range_algebraMap_of_isSeparable_of_pow_mem (p : ℕ) [ExpChar F p] (θ : L) (hsep : IsSeparable F θ) (e : ℕ)
    (hq : θ ^ p ^ e ∈ Set.range (algebraMap F L)) : θ ∈ Set.range (algebraMap F L) := by
  have h1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable F L hsep p e
  have h2 : IntermediateField.adjoin F {θ ^ p ^ e} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 hq)
  have h3 : θ ∈ IntermediateField.adjoin F {θ} := IntermediateField.mem_adjoin_simple_self F θ
  rw [h1, h2] at h3
  exact IntermediateField.mem_bot.1 h3

lemma mem_range_algebraMap_of_isAlgebraic_of_mem_adjoin (u : L) (hu : Transcendental F u) (y : L)
    (hy : y ∈ IntermediateField.adjoin F {u}) (halg : IsAlgebraic F y) :
    y ∈ Set.range (algebraMap F L) := by
  classical
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).1 hy
  by_cases hs : aeval u s = 0
  · exact ⟨0, by simp [hs]⟩
  by_contra hnot
  set y := aeval u r / aeval u s with hy
  let K := IntermediateField.adjoin F {y}
  have hKalg : Algebra.IsAlgebraic F K :=
    IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hyK : y ∈ K := IntermediateField.mem_adjoin_simple_self F y
  have hT : Transcendental K u := hu.extendScalars (R := F) (S := K)
  apply hT
  let Pol : K[X] := r.map (algebraMap F K) - C (⟨y, hyK⟩ : K) * s.map (algebraMap F K)
  refine ⟨Pol, ?_, ?_⟩
  · intro hP
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨i, hi⟩ : ∃ i, s.coeff i ≠ 0 := by
      by_contra hc; push Not at hc; exact hs0 (Polynomial.ext fun i => by simp [hc i])
    have hc := congrArg (fun q : K[X] => q.coeff i) hP
    simp only [Pol, coeff_sub, coeff_map, coeff_C_mul, coeff_zero] at hc
    have hc' := congrArg K.val hc
    rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, map_zero] at hc'
    have ey : K.val ⟨y, hyK⟩ = y := rfl
    rw [ey] at hc'
    apply hnot
    refine ⟨r.coeff i / s.coeff i, ?_⟩
    have hsi : algebraMap F L (s.coeff i) ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ (algebraMap F L).injective]
    rw [map_div₀]
    field_simp
    linear_combination hc'
  · have e : aeval u Pol = aeval u r - y * aeval u s := by
      simp only [Pol, map_sub, map_mul, aeval_C, Polynomial.aeval_map_algebraMap]
      rfl
    rw [e, hy, div_mul_cancel₀ _ hs, sub_self]

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end SeparableRangeCriterion

section ResidueSubfield

open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {A : Type*} [Field A]

def SimpleRootsNearRange (ι : A →+* Q) (B : Set Q) : Prop :=
  ∀ z ∈ B, ∀ g : A[X], (∀ i, ‖ι (g.coeff i)‖ ≤ 1) → ‖z‖ ≤ 1 → ‖(g.map ι).eval z‖ < 1 →
    ‖(derivative (g.map ι)).eval z‖ = 1 → ∃ c : A, ‖z - ι c‖ < 1

variable (ι : A →+* Q)

def integralSubring : Subring A where
  carrier := {a | ‖ι a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def toValuationRing : integralSubring ι →+* ringOfIntegers Q where
  toFun a := ⟨ι a, mem_ringOfIntegers.2 a.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

noncomputable def integralResidue : integralSubring ι →+* ResidueField Q := (IsLocalRing.residue (ringOfIntegers Q)).comp (toValuationRing ι)

lemma integralResidue_apply (a : integralSubring ι) : integralResidue ι a = residue (ι a) := by
  rw [residue_eq_isLocalRing_residue _ a.2]; rfl

noncomputable def residueSubfield : Subfield (ResidueField Q) where
  carrier := Set.range (integralResidue ι)
  mul_mem' {a b} ha hb := (integralResidue ι).range.mul_mem ha hb
  one_mem' := (integralResidue ι).range.one_mem
  add_mem' {a b} ha hb := (integralResidue ι).range.add_mem ha hb
  zero_mem' := (integralResidue ι).range.zero_mem
  neg_mem' {a} ha := (integralResidue ι).range.neg_mem ha
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    by_cases h : integralResidue ι a = 0
    · rw [h, _root_.inv_zero]; exact ⟨0, map_zero _⟩
    have h1 : ‖ι a‖ = 1 := (residue_ne_zero_iff a.2).1 (by rwa [← integralResidue_apply])
    have ha0 : (a : A) ≠ 0 := by intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨⟨(a : A)⁻¹, by show ‖ι _‖ ≤ 1; rw [map_inv₀, norm_inv, h1, inv_one]⟩, ?_⟩
    rw [integralResidue_apply, integralResidue_apply, map_inv₀, residue_inv h1]

lemma mem_residueSubfield_iff {θ : ResidueField Q} : θ ∈ residueSubfield ι ↔ ∃ a : A, ‖ι a‖ ≤ 1 ∧ residue (ι a) = θ := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, (integralResidue_apply ι a).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, integralResidue_apply ι _⟩

noncomputable def integralResidueToSubfield : integralSubring ι →+* residueSubfield ι := (integralResidue ι).codRestrict (residueSubfield ι) fun a => ⟨a, rfl⟩

lemma coe_integralResidueToSubfield (a : integralSubring ι) : ((integralResidueToSubfield ι a : residueSubfield ι) : ResidueField Q) = integralResidue ι a := rfl

noncomputable def liftIntegralPolynomial (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) : (integralSubring ι)[X] :=
  g.toSubring (integralSubring ι) (by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
    exact hg i)

lemma map_subtype_liftIntegralPolynomial (g : A[X]) (hg) : (liftIntegralPolynomial ι g hg).map (integralSubring ι).subtype = g := Polynomial.map_toSubring _ _ _

lemma comp_subtype_eq_subtype_comp_toValuationRing : ι.comp (integralSubring ι).subtype = (ringOfIntegers Q).subtype.comp (toValuationRing ι) := by ext; rfl

lemma norm_eval_le_one_and_residue_eval (g' : (integralSubring ι)[X]) {z : Q} (hz : ‖z‖ ≤ 1) :
    ‖((g'.map (integralSubring ι).subtype).map ι).eval z‖ ≤ 1 ∧
    residue (((g'.map (integralSubring ι).subtype).map ι).eval z) = (g'.map (integralResidue ι)).eval (residue z) := by
  have e1 : (g'.map (integralSubring ι).subtype).map ι = (g'.map (toValuationRing ι)).map (ringOfIntegers Q).subtype := by
    rw [Polynomial.map_map, Polynomial.map_map, comp_subtype_eq_subtype_comp_toValuationRing]
  have e2 : ((g'.map (integralSubring ι).subtype).map ι).eval z =
      (((g'.map (toValuationRing ι)).eval ⟨z, mem_ringOfIntegers.2 hz⟩ : ringOfIntegers Q) : Q) := by
    rw [e1, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (ringOfIntegers Q).subtype ⟨z, mem_ringOfIntegers.2 hz⟩
  have hn : ‖((g'.map (integralSubring ι).subtype).map ι).eval z‖ ≤ 1 := by
    rw [e2]; exact mem_ringOfIntegers.1 (Subtype.prop _)
  refine ⟨hn, ?_⟩
  rw [residue_eq_isLocalRing_residue _ hn, residue_eq_isLocalRing_residue _ hz]
  have e3 : (⟨((g'.map (integralSubring ι).subtype).map ι).eval z, mem_ringOfIntegers.2 hn⟩ : ringOfIntegers Q) =
      (g'.map (toValuationRing ι)).eval ⟨z, mem_ringOfIntegers.2 hz⟩ := Subtype.ext e2
  rw [e3, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map]; rfl

lemma isSeparable_residue_of_approx_simple_root (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) {z : Q} (hz : ‖z‖ ≤ 1)
    (h1 : ‖(g.map ι).eval z‖ < 1) (h2 : ‖(derivative (g.map ι)).eval z‖ = 1) :
    IsSeparable (residueSubfield ι) (residue z) := by
  set g' := liftIntegralPolynomial ι g hg
  have hg' : g'.map (integralSubring ι).subtype = g := map_subtype_liftIntegralPolynomial ι g hg
  refine isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero (g'.map (integralResidueToSubfield ι)) (residue z) ?_ ?_
  · rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    have : (algebraMap (residueSubfield ι) (ResidueField Q)).comp (integralResidueToSubfield ι) = integralResidue ι := by ext; rfl
    rw [this, ← (norm_eval_le_one_and_residue_eval ι g' hz).2, hg', residue_eq_zero_iff (by rw [← hg']; exact (norm_eval_le_one_and_residue_eval ι g' hz).1)]
    exact h1
  · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, Polynomial.map_map]
    have : (algebraMap (residueSubfield ι) (ResidueField Q)).comp (integralResidueToSubfield ι) = integralResidue ι := by ext; rfl
    rw [this, derivative_map, ← (norm_eval_le_one_and_residue_eval ι (derivative g') hz).2]
    have hd : ((derivative g').map (integralSubring ι).subtype).map ι = derivative (g.map ι) := by
      rw [← derivative_map, hg', derivative_map]
    rw [hd, residue_ne_zero_iff (by rw [h2])]; exact h2

end

end Desingularization.NilpotentDerivations.PrimitiveElements

end ResidueSubfield
