module

public import Desingularization.LogResolution.UniformizationStates.MonomialCountGrowth
public import Desingularization.LogResolution.UniformizationStates.OrthonormalFamily
public import Desingularization.LogResolution.UniformizationStates.UnitFractionField

@[expose] public section

section CoefficientReduction

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (K₀ : Subfield Ω) {e : ℕ}

attribute [local instance] Classical.propDecidable

def NormCoeffLeOne (a : MvPolynomial (Fin e) K₀) : Prop := ∀ I, ‖((a.coeff I : K₀) : Ω)‖ ≤ 1

noncomputable def subfieldResidue (c : K₀) : residueSubfield K₀ :=
  if h : ‖(c : Ω)‖ ≤ 1 then ⟨residue (c : Ω), residue_mem_residueSubfield c.2 h⟩ else 0

theorem coe_subfieldResidue {c : K₀} (h : ‖(c : Ω)‖ ≤ 1) : ((subfieldResidue K₀ c : residueSubfield K₀) : residueField Ω) = residue (c : Ω) := by
  simp [subfieldResidue, h]

theorem subfieldResidue_zero : subfieldResidue K₀ 0 = 0 := by
  apply Subtype.ext; rw [coe_subfieldResidue K₀ (by simp)]; simp [residue_zero]

noncomputable def coeffReduction (a : MvPolynomial (Fin e) K₀) : MvPolynomial (Fin e) (residueSubfield K₀) :=
  ∑ I ∈ a.support, monomial I (subfieldResidue K₀ (a.coeff I))

theorem coeff_coeffReduction (a : MvPolynomial (Fin e) K₀) (I : Fin e →₀ ℕ) :
    (coeffReduction K₀ a).coeff I = subfieldResidue K₀ (a.coeff I) := by
  classical
  rw [coeffReduction, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, subfieldResidue_zero]

theorem totalDegree_le_of_coeff_eq_zero {R S : Type*} [CommSemiring R] [CommSemiring S]
    (a : MvPolynomial (Fin e) R) (b : MvPolynomial (Fin e) S)
    (h : ∀ I, a.coeff I = 0 → b.coeff I = 0) : b.totalDegree ≤ a.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro I hI
  rw [mem_support_iff] at hI ⊢
  exact fun h0 => hI (h I h0)

theorem totalDegree_coeffReduction_le (a : MvPolynomial (Fin e) K₀) : (coeffReduction K₀ a).totalDegree ≤ a.totalDegree :=
  totalDegree_le_of_coeff_eq_zero a _ (fun I h => by rw [coeff_coeffReduction, h, subfieldResidue_zero])

theorem norm_prod_pow_le_one {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (I : Fin e →₀ ℕ) :
    ‖I.prod fun i k => s i ^ k‖ ≤ 1 := by
  unfold Finsupp.prod
  exact norm_prod_le_one _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i)

theorem aeval_eq_sum_support (s : Fin e → Ω) (a : MvPolynomial (Fin e) K₀) :
    aeval s a = ∑ I ∈ a.support, ((a.coeff I : K₀) : Ω) * I.prod fun i k => s i ^ k := by
  conv_lhs => rw [a.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [aeval_monomial]; rfl

theorem norm_aeval_le_one {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) {a : MvPolynomial (Fin e) K₀}
    (ha : NormCoeffLeOne K₀ a) : ‖aeval s a‖ ≤ 1 := by
  rw [aeval_eq_sum_support]
  refine norm_sum_le_one _ _ fun I _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (ha I) (norm_nonneg _) (norm_prod_pow_le_one hs I)

theorem residue_aeval {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) {a : MvPolynomial (Fin e) K₀}
    (ha : NormCoeffLeOne K₀ a) : residue (aeval s a) = aeval (fun i => residue (s i)) (coeffReduction K₀ a) := by
  classical
  have hred : coeffReduction K₀ a = ∑ I ∈ a.support, monomial I (subfieldResidue K₀ (a.coeff I)) := rfl
  rw [aeval_eq_sum_support, residue_sum _ _ fun I _ => by
      rw [norm_mul]; exact mul_le_one₀ (ha I) (norm_nonneg _) (norm_prod_pow_le_one hs I),
    hred, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [aeval_monomial, residue_mul (ha I) (norm_prod_pow_le_one hs I)]
  congr 1
  · exact (coe_subfieldResidue K₀ (ha I)).symm
  · unfold Finsupp.prod
    rw [residue_prod _ _ fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i)]
    exact Finset.prod_congr rfl fun i _ => residue_pow (hs i) _

noncomputable def liftResidue (z : residueSubfield K₀) : K₀ :=
  if h : z = 0 then 0 else ⟨(z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose,
    (z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose_spec.1⟩

theorem liftResidue_spec (z : residueSubfield K₀) : ‖((liftResidue K₀ z : K₀) : Ω)‖ ≤ 1 ∧
    subfieldResidue K₀ (liftResidue K₀ z) = z ∧ (z ≠ 0 → ‖((liftResidue K₀ z : K₀) : Ω)‖ = 1) := by
  by_cases h : z = 0
  · subst h; simp [liftResidue, subfieldResidue_zero]
  · have hs := (z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose_spec
    have e1 : ((liftResidue K₀ z : K₀) : Ω) = (z.2 : ∃ x ∈ K₀, ‖x‖ ≤ 1 ∧ residue x = z).choose := by
      simp [liftResidue, h]
    refine ⟨by rw [e1]; exact hs.2.1, Subtype.ext ?_, fun _ => ?_⟩
    · rw [coe_subfieldResidue K₀ (by rw [e1]; exact hs.2.1), e1, hs.2.2]
    · rw [e1]; refine norm_eq_one_of_residue_ne_zero hs.2.1 ?_
      rw [hs.2.2]; intro h0; exact h (Subtype.ext h0)

theorem liftResidue_zero : liftResidue K₀ 0 = 0 := by simp [liftResidue]

noncomputable def liftPolynomial (P : MvPolynomial (Fin e) (residueSubfield K₀)) : MvPolynomial (Fin e) K₀ :=
  ∑ I ∈ P.support, monomial I (liftResidue K₀ (P.coeff I))

theorem coeff_liftPolynomial (P : MvPolynomial (Fin e) (residueSubfield K₀)) (I : Fin e →₀ ℕ) :
    (liftPolynomial K₀ P).coeff I = liftResidue K₀ (P.coeff I) := by
  classical
  rw [liftPolynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, liftResidue_zero]

theorem liftPolynomial_spec (P : MvPolynomial (Fin e) (residueSubfield K₀)) :
    NormCoeffLeOne K₀ (liftPolynomial K₀ P) ∧ coeffReduction K₀ (liftPolynomial K₀ P) = P ∧
      ∀ I, P.coeff I ≠ 0 → ‖(((liftPolynomial K₀ P).coeff I : K₀) : Ω)‖ = 1 := by
  refine ⟨fun I => ?_, ?_, fun I hI => ?_⟩
  · rw [coeff_liftPolynomial]; exact (liftResidue_spec K₀ _).1
  · exact MvPolynomial.ext _ _ fun I => by rw [coeff_coeffReduction, coeff_liftPolynomial]; exact (liftResidue_spec K₀ _).2.1
  · rw [coeff_liftPolynomial]; exact (liftResidue_spec K₀ _).2.2 hI

theorem eq_zero_of_aeval_residue_eq_zero {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1)
    (hG : ∀ (a : MvPolynomial (Fin e) K₀) I, ‖((a.coeff I : K₀) : Ω)‖ ≤ ‖aeval s a‖)
    (P : MvPolynomial (Fin e) (residueSubfield K₀)) (hP : aeval (fun i => residue (s i)) P = 0) : P = 0 := by
  obtain ⟨h1, h2, h3⟩ := liftPolynomial_spec K₀ P
  have hr := residue_aeval K₀ hs h1
  rw [h2, hP] at hr
  have hlt : ‖aeval s (liftPolynomial K₀ P)‖ < 1 := (residue_eq_zero_iff (norm_aeval_le_one K₀ hs h1)).1 hr
  refine MvPolynomial.ext _ _ fun I => ?_
  rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]
  by_contra hI
  have := h3 I hI
  have := hG (liftPolynomial K₀ P) I
  linarith

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end CoefficientReduction

section ClosureAdjoinRange

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def adjoinRange (K₀ : Subfield Ω) {e : ℕ} (s : Fin e → Ω) : Subfield Ω := K₀ ⊔ Subfield.closure (Set.range s)

def closureAdjoinRange (K₀ : Subfield Ω) {e : ℕ} (s : Fin e → Ω) : Subfield Ω := (adjoinRange K₀ s).topologicalClosure

variable {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem adjoinRange_le_closureAdjoinRange : adjoinRange K₀ s ≤ closureAdjoinRange K₀ s := fun x hx => subset_closure hx

theorem le_closureAdjoinRange : K₀ ≤ closureAdjoinRange K₀ s := fun x hx => adjoinRange_le_closureAdjoinRange (le_sup_left (a := K₀) hx)

theorem apply_mem_closureAdjoinRange (i : Fin e) : s i ∈ closureAdjoinRange K₀ s :=
  adjoinRange_le_closureAdjoinRange (le_sup_right (a := K₀) (Subfield.subset_closure ⟨i, rfl⟩))

theorem isClosed_closureAdjoinRange : IsClosed (closureAdjoinRange K₀ s : Set Ω) := isClosed_closure

theorem exists_one_lt_norm_mem_closureAdjoinRange (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) : ∃ x ∈ closureAdjoinRange K₀ s, 1 < ‖x‖ := by
  obtain ⟨x, hx, h2⟩ := honto 2 (by norm_num)
  exact ⟨x, le_closureAdjoinRange hx, by rw [h2]; norm_num⟩

theorem exists_mem_adjoinRange_norm_sub_lt {x : Ω} (hx : x ∈ closureAdjoinRange K₀ s) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ adjoinRange K₀ s, ‖x - y‖ < ε := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨y, hy, by rwa [← dist_eq_norm]⟩

variable (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
  (hs1 : ∀ i, ‖s i‖ ≤ 1)

include hG in
theorem norm_coeff_le_norm_aeval (a : MvPolynomial (Fin e) K₀) (I : Fin e →₀ ℕ) :
    ‖((a.coeff I : K₀) : Ω)‖ ≤ ‖MvPolynomial.aeval s a‖ := Desingularization.LogResolution.AlgClosedValuedFields.ApproximateSpan.norm_coeff_le_norm_aeval hG a I

include hG hs1 in
theorem exists_eq_div_of_mem_adjoinRange {x : Ω} (hx : x ∈ adjoinRange K₀ s) : ∃ a h : MvPolynomial (Fin e) K₀,
    ‖MvPolynomial.aeval s h‖ = 1 ∧ x = MvPolynomial.aeval s a / MvPolynomial.aeval s h :=
  ApproximateSpan.sup_closure_range_le_unitFractionField hG hs1 hx

include hG hs1 in
theorem exists_residue_mul_eq_of_mem_closureAdjoinRange {c : Ω} (hc : c ∈ closureAdjoinRange K₀ s) (hc1 : ‖c‖ ≤ 1) : ∃ a h : MvPolynomial (Fin e) K₀,
    NormCoeffLeOne K₀ a ∧ NormCoeffLeOne K₀ h ∧ ‖MvPolynomial.aeval s h‖ = 1 ∧
      residue c * residue (MvPolynomial.aeval s h) = residue (MvPolynomial.aeval s a) := by
  obtain ⟨b, hb, hcb⟩ := exists_mem_adjoinRange_norm_sub_lt hc one_pos
  obtain ⟨a, h, hh, rfl⟩ := exists_eq_div_of_mem_adjoinRange hG hs1 hb
  have hh0 : MvPolynomial.aeval s h ≠ 0 := ApproximateSpan.ne_zero_of_norm_eq_one hh
  have hb1 : ‖MvPolynomial.aeval s a / MvPolynomial.aeval s h‖ ≤ 1 := by
    have : MvPolynomial.aeval s a / MvPolynomial.aeval s h =
        c - (c - MvPolynomial.aeval s a / MvPolynomial.aeval s h) := by ring
    rw [this]; exact (norm_sub_le_max _ _).trans (max_le hc1 hcb.le)
  have ha1 : ‖MvPolynomial.aeval s a‖ ≤ 1 := by
    rw [norm_div, hh, div_one] at hb1; exact hb1
  refine ⟨a, h, fun I => (norm_coeff_le_norm_aeval hG a I).trans ha1, fun I => (norm_coeff_le_norm_aeval hG h I).trans hh.le, hh, ?_⟩
  rw [(residue_eq_residue_iff hc1 hb1).2 hcb, ← residue_mul hb1 hh.le, div_mul_cancel₀ _ hh0]

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

end ClosureAdjoinRange

open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

theorem coeff_X_pow_add_sum_C_mul_X_pow {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R) (k : ℕ) :
    (X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) : R[X]).coeff k =
      (if k = n then 1 else 0) + (if h : k < n then c ⟨k, h⟩ else 0) := by
  classical
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  congr 1
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro hk; exact hb (Fin.ext hk.symm)
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro hk; exact h (hk ▸ i.2)

theorem monic_X_pow_add_sum_C_mul_X_pow {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (c : Fin n → R) :
    (X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) : R[X]).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem natDegree_X_pow_add_sum_C_mul_X_pow {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (c : Fin n → R) :
    (X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) : R[X]).natDegree = n := by
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt _

theorem eval_map_X_pow_add_sum_C_mul_X_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (c : Fin n → R)
    (y : S) : ((X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ) : R[X]).map φ).eval y =
      y ^ n + ∑ i : Fin n, φ (c i) * y ^ (i : ℕ) := by
  simp [Polynomial.map_add, Polynomial.map_sum, eval_finsetSum]

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields

namespace Desingularization.LogResolution.AlgClosedValuedFields
namespace ClosureOfAdjoinRange

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

noncomputable scoped instance instNormedAlgebraSubfield (Kc : Subfield Ω) : NormedAlgebra Kc Ω := normedAlgebraSubfield Kc

theorem aeval_mem_closureAdjoinRange (a : MvPolynomial (Fin e) K₀) : MvPolynomial.aeval s a ∈ closureAdjoinRange K₀ s :=
  adjoinRange_le_closureAdjoinRange (ApproximateSpan.aeval_mem_of_le (E := adjoinRange K₀ s) le_sup_left
    (fun i => le_sup_right (a := K₀) (Subfield.subset_closure ⟨i, rfl⟩)) a)

theorem exists_monic_root_mem_adjoin_of_isSeparable [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) {θ : Ω} (hsep : IsSeparable (closureAdjoinRange K₀ s) θ) :
    ∃ (G : Polynomial (MvPolynomial (Fin e) K₀)) (t : Ω), G.Monic ∧
      G.natDegree = (minpoly (closureAdjoinRange K₀ s) θ).natDegree ∧
      (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0 ∧ θ ∈ (closureAdjoinRange K₀ s)⟮t⟯ := by
  classical
  set Kc := closureAdjoinRange K₀ s with hKc
  letI := nontriviallyNormedFieldOfExistsOneLtNorm Kc (exists_one_lt_norm_mem_closureAdjoinRange honto)
  haveI : CompleteSpace Kc := isClosed_closureAdjoinRange.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  obtain ⟨δ, hδ, hK⟩ := exists_root_mem_adjoin_of_coeff_close (K := Kc) hsep
  set g := minpoly Kc θ with hg
  set n := g.natDegree with hn
  have hint : IsIntegral Kc θ := hsep.isIntegral
  have hn0 : 0 < n := minpoly.natDegree_pos hint
  have happ : ∀ i : Fin n, ∃ y ∈ adjoinRange K₀ s, ‖((g.coeff i : Kc) : Ω) - y‖ < δ :=
    fun i => exists_mem_adjoinRange_norm_sub_lt (g.coeff i).2 hδ
  choose ev hev hevd using happ
  obtain ⟨a, h, hh, hab⟩ := ApproximateSpan.exists_common_denominator_norm_eq_one ev
    (fun i => ApproximateSpan.sup_closure_range_le_unitFractionField hG hs1 (hev i))
  set hs := MvPolynomial.aeval s h with hhs
  have hh0 : hs ≠ 0 := ApproximateSpan.ne_zero_of_norm_eq_one hh
  let evK : Fin n → Kc := fun i => ⟨ev i, adjoinRange_le_closureAdjoinRange (hev i)⟩
  set g' : Kc[X] := X ^ n + ∑ i : Fin n, C (evK i) * X ^ (i : ℕ) with hg'
  have hg'm : g'.Monic := monic_X_pow_add_sum_C_mul_X_pow n evK
  have hg'n : g'.natDegree = n := natDegree_X_pow_add_sum_C_mul_X_pow n evK
  have hcl : ∀ k, ‖g'.coeff k - g.coeff k‖ ≤ δ := by
    intro k
    rw [hg', coeff_X_pow_add_sum_C_mul_X_pow]
    by_cases hk : k < n
    · rw [if_neg hk.ne, zero_add, dif_pos hk]
      have := hevd ⟨k, hk⟩
      rw [← norm_neg, neg_sub]
      exact this.le
    · rw [dif_neg hk, add_zero]
      by_cases hkn : k = n
      · have hmc : g.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
        rw [if_pos hkn, hkn, hmc, sub_self, norm_zero]
        exact hδ.le
      · rw [if_neg hkn, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, norm_zero]
        exact hδ.le
  obtain ⟨θ', hθ', hmem⟩ := hK g' hg'm hg'n hcl
  set t := hs * θ' with ht
  refine ⟨X ^ n + ∑ i : Fin n, C (a i * h ^ (n - 1 - (i : ℕ))) * X ^ (i : ℕ), t,
    monic_X_pow_add_sum_C_mul_X_pow n _, natDegree_X_pow_add_sum_C_mul_X_pow n _, ?_, ?_⟩
  · rw [eval_map_X_pow_add_sum_C_mul_X_pow]
    have h1 : aeval θ' g' = θ' ^ n + ∑ i : Fin n, ev i * θ' ^ (i : ℕ) := by
      rw [hg']; simp [aeval_def, eval₂_finsetSum]; rfl
    rw [hθ'] at h1
    have h2 : ∀ i : Fin n, (MvPolynomial.aeval s).toRingHom (a i * h ^ (n - 1 - (i : ℕ))) * t ^ (i : ℕ)
        = hs ^ n * (ev i * θ' ^ (i : ℕ)) := by
      intro i
      have hi : n - 1 - (i : ℕ) + (i : ℕ) = n - 1 := by have := i.2; omega
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, ht, mul_pow]
      rw [hab i, ← hhs]
      have hp1 : hs ^ (n - 1) = hs ^ (n - 1 - (i : ℕ)) * hs ^ (i : ℕ) := by rw [← pow_add, hi]
      have hp2 : hs ^ n = hs ^ (n - 1) * hs := by rw [← pow_succ, Nat.sub_add_cancel hn0]
      calc MvPolynomial.aeval s (a i) * hs ^ (n - 1 - (i : ℕ)) * (hs ^ (i : ℕ) * θ' ^ (i : ℕ))
          = MvPolynomial.aeval s (a i) * hs ^ (n - 1) * θ' ^ (i : ℕ) := by rw [hp1]; ring
        _ = hs ^ n * (MvPolynomial.aeval s (a i) / hs * θ' ^ (i : ℕ)) := by
          rw [hp2]; field_simp
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ht, mul_pow, ← mul_add]
    rw [← h1, mul_zero]
  · have hθ't : θ' ∈ Kc⟮t⟯ := by
      have hsK : hs ∈ Kc := aeval_mem_closureAdjoinRange h
      have : θ' = (⟨hs, hsK⟩ : Kc)⁻¹ • t := by
        rw [Algebra.smul_def, ht]
        change θ' = ((⟨hs, hsK⟩ : Kc)⁻¹ : Kc) * (hs * θ')
        rw [Subfield.coe_inv]; field_simp
      rw [this]; exact Subalgebra.smul_mem _ (mem_adjoin_simple_self Kc t) _
    exact (adjoin_simple_le_iff.2 hθ't) hmem

end ClosureOfAdjoinRange
end Desingularization.LogResolution.AlgClosedValuedFields
