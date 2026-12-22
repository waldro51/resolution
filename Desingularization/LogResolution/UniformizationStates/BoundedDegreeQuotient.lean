module

public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
public import Desingularization.LogResolution.UniformizationStates.DistanceToSubfield
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section IntegralCoeffReduction

open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

noncomputable abbrev valuationSubring : ValuationSubring K' := (NormedField.valuation (K := K')).valuationSubring

noncomputable abbrev residueField : Type u := IsLocalRing.ResidueField (valuationSubring K')

lemma mem_valuationSubring_iff (x : K') : x ∈ valuationSubring K' ↔ ‖(x : M)‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  change (‖x‖₊ : ℝ≥0) ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]; rfl

lemma isUnit_valuationSubring_iff (x : valuationSubring K') : IsUnit x ↔ ‖((x : K') : M)‖ = 1 := by
  have hx : ‖((x : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' x).1 x.2
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((w : valuationSubring K') : K') * ((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    have h2 : ‖((((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' _).1 (w⁻¹ : (valuationSubring K')ˣ).1.2
    have h3 : ‖(((w : valuationSubring K') : K') : M)‖ * ‖((((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') : K') : M)‖ = 1 := by
      rw [← norm_mul, ← Subfield.coe_mul, h1]; simp
    by_contra hne
    have hlt : ‖(((w : valuationSubring K') : K') : M)‖ < 1 := lt_of_le_of_ne hx hne
    have : ‖(((w : valuationSubring K') : K') : M)‖ * ‖((((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') : K') : M)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
    linarith
  · intro h1
    have hx0 : (x : K') ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have hinv : ((x : K')⁻¹) ∈ valuationSubring K' := by
      rw [mem_valuationSubring_iff]; rw [Subfield.coe_inv, norm_inv, h1]; simp
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : valuationSubring K')) ?_
    apply Subtype.ext; change (x : K') * (x : K')⁻¹ = 1; exact mul_inv_cancel₀ hx0

lemma residue_eq_zero_iff_norm_lt_one (x : valuationSubring K') : IsLocalRing.residue _ x = 0 ↔ ‖((x : K') : M)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_valuationSubring_iff]
  have hx : ‖((x : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' x).1 x.2
  constructor
  · intro h; exact lt_of_le_of_ne hx h
  · intro h; exact ne_of_lt h

noncomputable def reduce (x : K') : residueField K' :=
  if h : ‖(x : M)‖ ≤ 1 then IsLocalRing.residue _ ⟨x, (mem_valuationSubring_iff K' x).2 h⟩ else 0

lemma reduce_coe (x : valuationSubring K') : reduce K' (x : K') = IsLocalRing.residue _ x := by
  have h : ‖((x : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' x).1 x.2
  simp only [reduce, h, dif_pos]

lemma reduce_zero : reduce K' 0 = 0 := by
  have := reduce_coe K' 0; simpa using this

lemma reduce_eq_zero_iff (x : K') (hx : ‖(x : M)‖ ≤ 1) : reduce K' x = 0 ↔ ‖(x : M)‖ < 1 := by
  have := reduce_coe K' ⟨x, (mem_valuationSubring_iff K' x).2 hx⟩
  simp only at this; rw [this, residue_eq_zero_iff_norm_lt_one]

lemma exists_reduce_eq (z : residueField K') : ∃ x : K', ‖(x : M)‖ ≤ 1 ∧ reduce K' x = z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, (mem_valuationSubring_iff K' x).1 x.2, reduce_coe K' x⟩

section
variable {e : ℕ}

def IsIntegralCoeffs (a : MvPolynomial (Fin e) K') : Prop := ∀ I, ‖((a.coeff I : K') : M)‖ ≤ 1

noncomputable def reducePolynomial (a : MvPolynomial (Fin e) K') : MvPolynomial (Fin e) (residueField K') :=
  ∑ I ∈ a.support, monomial I (reduce K' (a.coeff I))

lemma coeff_reducePolynomial (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) :
    (reducePolynomial K' a).coeff I = reduce K' (a.coeff I) := by
  classical
  rw [reducePolynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, reduce_zero]

lemma totalDegree_le_of_coeff_eq_zero {R S : Type*} [CommSemiring R] [CommSemiring S]
    (a : MvPolynomial (Fin e) R) (b : MvPolynomial (Fin e) S)
    (h : ∀ I, a.coeff I = 0 → b.coeff I = 0) : b.totalDegree ≤ a.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro I hI
  rw [mem_support_iff] at hI ⊢
  exact fun h0 => hI (h I h0)

lemma totalDegree_reducePolynomial_le (a : MvPolynomial (Fin e) K') : (reducePolynomial K' a).totalDegree ≤ a.totalDegree :=
  totalDegree_le_of_coeff_eq_zero a _ (fun I h => by rw [coeff_reducePolynomial, h, reduce_zero])

lemma exists_map_subtype_eq_of_isIntegralCoeffs (a : MvPolynomial (Fin e) K') (ha : IsIntegralCoeffs K' a) :
    ∃ b : MvPolynomial (Fin e) (valuationSubring K'), map (valuationSubring K').subtype b = a := by
  classical
  refine ⟨∑ I ∈ a.support, monomial I ⟨a.coeff I, (mem_valuationSubring_iff K' _).2 (ha I)⟩, ?_⟩
  ext I
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h]; simp

lemma reducePolynomial_map_subtype (b : MvPolynomial (Fin e) (valuationSubring K')) :
    reducePolynomial K' (map (valuationSubring K').subtype b) = map (IsLocalRing.residue _) b := by
  ext I; rw [coeff_reducePolynomial, coeff_map, coeff_map]; exact reduce_coe K' _

lemma isIntegralCoeffs_map_subtype (b : MvPolynomial (Fin e) (valuationSubring K')) : IsIntegralCoeffs K' (map (valuationSubring K').subtype b) := by
  intro I; rw [coeff_map]; exact (mem_valuationSubring_iff K' _).1 (b.coeff I).2

lemma isIntegralCoeffs_mul {a b : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (hb : IsIntegralCoeffs K' b) :
    IsIntegralCoeffs K' (a * b) := by
  obtain ⟨a', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha; obtain ⟨b', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' b hb
  rw [← map_mul]; exact isIntegralCoeffs_map_subtype K' _

lemma isIntegralCoeffs_add {a b : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (hb : IsIntegralCoeffs K' b) :
    IsIntegralCoeffs K' (a + b) := by
  obtain ⟨a', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha; obtain ⟨b', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' b hb
  rw [← map_add]; exact isIntegralCoeffs_map_subtype K' _

lemma isIntegralCoeffs_pow {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (n : ℕ) : IsIntegralCoeffs K' (a ^ n) := by
  obtain ⟨a', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha
  rw [← map_pow]; exact isIntegralCoeffs_map_subtype K' _

lemma reducePolynomial_mul {a b : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (hb : IsIntegralCoeffs K' b) :
    reducePolynomial K' (a * b) = reducePolynomial K' a * reducePolynomial K' b := by
  obtain ⟨a', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha; obtain ⟨b', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' b hb
  rw [← map_mul, reducePolynomial_map_subtype, reducePolynomial_map_subtype, reducePolynomial_map_subtype, map_mul]

lemma reducePolynomial_add {a b : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (hb : IsIntegralCoeffs K' b) :
    reducePolynomial K' (a + b) = reducePolynomial K' a + reducePolynomial K' b := by
  obtain ⟨a', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha; obtain ⟨b', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' b hb
  rw [← map_add, reducePolynomial_map_subtype, reducePolynomial_map_subtype, reducePolynomial_map_subtype, map_add]

lemma reducePolynomial_pow {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (n : ℕ) :
    reducePolynomial K' (a ^ n) = reducePolynomial K' a ^ n := by
  obtain ⟨a', rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha
  rw [← map_pow, reducePolynomial_map_subtype, reducePolynomial_map_subtype, map_pow]

lemma exists_isIntegralCoeffs_reducePolynomial_eq (q : MvPolynomial (Fin e) (residueField K')) :
    ∃ a : MvPolynomial (Fin e) K', IsIntegralCoeffs K' a ∧ reducePolynomial K' a = q ∧ a.totalDegree ≤ q.totalDegree := by
  classical
  choose L hL1 hL2 using exists_reduce_eq K'
  set a : MvPolynomial (Fin e) K' := ∑ I ∈ q.support, monomial I (L (q.coeff I)) with ha
  have hc : ∀ I, a.coeff I = if I ∈ q.support then L (q.coeff I) else 0 := by
    intro I; rw [ha, coeff_sum]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  refine ⟨a, fun I => ?_, ?_, ?_⟩
  · rw [hc]; split_ifs
    · exact hL1 _
    · simp
  · ext I; rw [coeff_reducePolynomial, hc]; split_ifs with h
    · exact hL2 _
    · rw [reduce_zero, notMem_support_iff.1 h]
  · apply totalDegree_le_of_coeff_eq_zero
    intro I h; rw [hc]; split_ifs with h'
    · exact absurd h (mem_support_iff.1 h')
    · rfl

end

section
variable {e : ℕ} (s : Fin e → M)

lemma norm_coeff_le_norm_aeval
    (hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) : ‖((a.coeff I : K') : M)‖ ≤ ‖aeval s a‖ := by
  have h := hs (map K'.subtype a) (fun I => by rw [coeff_map]; exact (a.coeff I).2) I
  rw [coeff_map, eval_map] at h
  exact h

lemma norm_aeval_le_of_norm_coeff_le (hs1 : ∀ i, ‖s i‖ ≤ 1) (a : MvPolynomial (Fin e) K') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ ≤ C) : ‖aeval s a‖ ≤ C := by
  rw [aeval_def, eval₂_eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
  intro I _
  rw [norm_mul]
  have hp : ‖∏ i ∈ I.support, s i ^ I i‖ ≤ 1 := by
    rw [norm_prod]; apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
  calc ‖algebraMap K' M (a.coeff I)‖ * ‖∏ i ∈ I.support, s i ^ I i‖ ≤ C * 1 :=
        mul_le_mul (h I) hp (norm_nonneg _) hC
    _ = C := mul_one C

lemma norm_aeval_lt_one_of_norm_coeff_lt_one (hs1 : ∀ i, ‖s i‖ ≤ 1) (a : MvPolynomial (Fin e) K')
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ < 1) : ‖aeval s a‖ < 1 := by
  classical
  by_cases ha : a.support.Nonempty
  · set C := a.support.sup' ha (fun I => ‖((a.coeff I : K') : M)‖) with hCd
    have hC1 : C < 1 := (Finset.sup'_lt_iff ha).2 (fun I _ => h I)
    have hC0 : 0 ≤ C :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun I => ‖((a.coeff I : K') : M)‖) ha.choose_spec)
    refine lt_of_le_of_lt (norm_aeval_le_of_norm_coeff_le K' s hs1 a hC0 (fun I => ?_)) hC1
    by_cases hI : I ∈ a.support
    · exact Finset.le_sup' (fun I => ‖((a.coeff I : K') : M)‖) hI
    · rw [notMem_support_iff.1 hI]; simpa using hC0
  · rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at ha
    rw [ha, map_zero, norm_zero]; exact one_pos

end

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end IntegralCoeffReduction

section ReducedFractionField

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M) {e : ℕ} (s : Fin e → M)

abbrev ReducedFractionField (K' : Subfield M) (e : ℕ) : Type u := FractionRing (MvPolynomial (Fin e) (residueField K'))

structure IsGaussGenerators : Prop where
  hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖
  hs1 : ∀ i, ‖s i‖ ≤ 1

variable {K' s}

lemma IsGaussGenerators.isIntegralCoeffs_of_norm_aeval_le_one (H : IsGaussGenerators K' s) (a : MvPolynomial (Fin e) K') (h : ‖aeval s a‖ ≤ 1) : IsIntegralCoeffs K' a :=
  fun I => (norm_coeff_le_norm_aeval K' s H.hs a I).trans h

lemma IsGaussGenerators.norm_aeval_le_one (H : IsGaussGenerators K' s) {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) : ‖aeval s a‖ ≤ 1 :=
  norm_aeval_le_of_norm_coeff_le K' s H.hs1 a zero_le_one ha

lemma IsGaussGenerators.reducePolynomial_eq_zero_iff (H : IsGaussGenerators K' s) {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) :
    reducePolynomial K' a = 0 ↔ ‖aeval s a‖ < 1 := by
  constructor
  · intro h; apply norm_aeval_lt_one_of_norm_coeff_lt_one K' s H.hs1; intro I
    have := congrArg (fun q => q.coeff I) h; simp only [coeff_reducePolynomial, MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
    exact (reduce_eq_zero_iff K' _ (ha I)).1 this
  · intro h; ext I; rw [coeff_reducePolynomial, MvPolynomial.coeff_zero, Finsupp.zero_apply]
    exact (reduce_eq_zero_iff K' _ (ha I)).2 (lt_of_le_of_lt (norm_coeff_le_norm_aeval K' s H.hs a I) h)

lemma IsGaussGenerators.norm_aeval_eq_one_iff (H : IsGaussGenerators K' s) (a : MvPolynomial (Fin e) K') :
    ‖aeval s a‖ = 1 ↔ IsIntegralCoeffs K' a ∧ reducePolynomial K' a ≠ 0 := by
  constructor
  · intro h
    have ha := H.isIntegralCoeffs_of_norm_aeval_le_one a h.le
    refine ⟨ha, fun h0 => ?_⟩
    have := (H.reducePolynomial_eq_zero_iff ha).1 h0; linarith
  · rintro ⟨ha, h0⟩
    exact le_antisymm (H.norm_aeval_le_one ha) (not_lt.1 fun hlt => h0 ((H.reducePolynomial_eq_zero_iff ha).2 hlt))

lemma IsGaussGenerators.eq_zero_of_aeval_eq_zero (H : IsGaussGenerators K' s) (a : MvPolynomial (Fin e) K') (h : aeval s a = 0) : a = 0 := by
  ext I
  have := norm_coeff_le_norm_aeval K' s H.hs a I
  rw [h, norm_zero] at this
  have h0 : ((a.coeff I : K') : M) = 0 := norm_le_zero_iff.1 this
  rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]; exact_mod_cast h0

variable (K' e) in
noncomputable abbrev toReducedFractionField : MvPolynomial (Fin e) (residueField K') →+* ReducedFractionField K' e := algebraMap _ _

lemma toReducedFractionField_ne_zero {q : MvPolynomial (Fin e) (residueField K')} (hq : q ≠ 0) : toReducedFractionField K' e q ≠ 0 :=
  fun h => hq (IsFractionRing.injective _ (ReducedFractionField K' e) (h.trans (map_zero (toReducedFractionField K' e)).symm))

variable (K' s) in
def IsIntegralUnitFraction (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', IsIntegralCoeffs K' a ∧ ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

variable (K' s) in
def IsUnitFraction (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

lemma aeval_ne_zero_of_norm_eq_one {h : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) : aeval s h ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hh; exact zero_ne_one hh

lemma IsGaussGenerators.toReducedFractionField_div_eq_of_aeval_div_eq (H : IsGaussGenerators K' s) {a h a' h' : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (ha' : IsIntegralCoeffs K' a')
    (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1)
    (heq : aeval s a / aeval s h = aeval s a' / aeval s h') :
    toReducedFractionField K' e (reducePolynomial K' a) / toReducedFractionField K' e (reducePolynomial K' h) = toReducedFractionField K' e (reducePolynomial K' a') / toReducedFractionField K' e (reducePolynomial K' h') := by
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  rw [div_eq_div_iff (aeval_ne_zero_of_norm_eq_one hh) (aeval_ne_zero_of_norm_eq_one hh')] at heq
  have h0 : a * h' - a' * h = 0 := H.eq_zero_of_aeval_eq_zero _ (by rw [map_sub, map_mul, map_mul, heq, sub_self])
  have h1 : reducePolynomial K' a * reducePolynomial K' h' = reducePolynomial K' a' * reducePolynomial K' h := by
    rw [← reducePolynomial_mul K' ha hi'.1, ← reducePolynomial_mul K' ha' hi.1, sub_eq_zero.1 h0]
  rw [div_eq_div_iff (toReducedFractionField_ne_zero hi.2) (toReducedFractionField_ne_zero hi'.2), ← map_mul, ← map_mul, h1]

variable (K' s) in
noncomputable def reduceFraction (x : M) : ReducedFractionField K' e := by
  classical
  exact if hx : IsIntegralUnitFraction K' s x then
    toReducedFractionField K' e (reducePolynomial K' hx.choose) / toReducedFractionField K' e (reducePolynomial K' hx.choose_spec.choose) else 0

lemma IsGaussGenerators.reduceFraction_eq_div (H : IsGaussGenerators K' s) {x : M} {a h : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a)
    (hh : ‖aeval s h‖ = 1) (hx : x = aeval s a / aeval s h) :
    reduceFraction K' s x = toReducedFractionField K' e (reducePolynomial K' a) / toReducedFractionField K' e (reducePolynomial K' h) := by
  have hin : IsIntegralUnitFraction K' s x := ⟨a, h, ha, hh, hx⟩
  rw [reduceFraction, dif_pos hin]
  obtain ⟨h1, h2, h3⟩ := hin.choose_spec.choose_spec
  exact H.toReducedFractionField_div_eq_of_aeval_div_eq h1 ha h2 hh (h3.symm.trans hx)

lemma norm_aeval_mul_eq_one {h h' : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1) :
    ‖aeval s (h * h')‖ = 1 := by rw [map_mul, norm_mul, hh, hh', one_mul]

lemma IsGaussGenerators.isIntegralUnitFraction_add (H : IsGaussGenerators K' s) {x x' : M} (hx : IsIntegralUnitFraction K' s x) (hx' : IsIntegralUnitFraction K' s x') :
    IsIntegralUnitFraction K' s (x + x') ∧ reduceFraction K' s (x + x') = reduceFraction K' s x + reduceFraction K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  have hA : IsIntegralCoeffs K' (a * h' + a' * h) := isIntegralCoeffs_add K' (isIntegralCoeffs_mul K' ha hi'.1) (isIntegralCoeffs_mul K' ha' hi.1)
  have heq : aeval s a / aeval s h + aeval s a' / aeval s h' =
      aeval s (a * h' + a' * h) / aeval s (h * h') := by
    rw [div_add_div _ _ (aeval_ne_zero_of_norm_eq_one hh) (aeval_ne_zero_of_norm_eq_one hh')]; simp only [map_add, map_mul]; ring
  refine ⟨⟨_, _, hA, norm_aeval_mul_eq_one hh hh', heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div hA (norm_aeval_mul_eq_one hh hh') heq, H.reduceFraction_eq_div ha hh rfl, H.reduceFraction_eq_div ha' hh' rfl,
    reducePolynomial_add K' (isIntegralCoeffs_mul K' ha hi'.1) (isIntegralCoeffs_mul K' ha' hi.1), reducePolynomial_mul K' ha hi'.1,
    reducePolynomial_mul K' ha' hi.1, reducePolynomial_mul K' hi.1 hi'.1]
  have h1 := toReducedFractionField_ne_zero (K' := K') hi.2; have h2 := toReducedFractionField_ne_zero (K' := K') hi'.2
  simp only [map_add, map_mul]
  field_simp

lemma IsGaussGenerators.isIntegralUnitFraction_mul (H : IsGaussGenerators K' s) {x x' : M} (hx : IsIntegralUnitFraction K' s x) (hx' : IsIntegralUnitFraction K' s x') :
    IsIntegralUnitFraction K' s (x * x') ∧ reduceFraction K' s (x * x') = reduceFraction K' s x * reduceFraction K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  have heq : aeval s a / aeval s h * (aeval s a' / aeval s h') =
      aeval s (a * a') / aeval s (h * h') := by
    rw [div_mul_div_comm]; simp [map_mul]
  refine ⟨⟨_, _, isIntegralCoeffs_mul K' ha ha', norm_aeval_mul_eq_one hh hh', heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div (isIntegralCoeffs_mul K' ha ha') (norm_aeval_mul_eq_one hh hh') heq, H.reduceFraction_eq_div ha hh rfl,
    H.reduceFraction_eq_div ha' hh' rfl, reducePolynomial_mul K' ha ha', reducePolynomial_mul K' hi.1 hi'.1]
  simp only [map_mul]
  rw [div_mul_div_comm]

lemma IsGaussGenerators.isIntegralUnitFraction_aeval (H : IsGaussGenerators K' s) {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) :
    IsIntegralUnitFraction K' s (aeval s a) ∧ reduceFraction K' s (aeval s a) = toReducedFractionField K' e (reducePolynomial K' a) := by
  have h1 : ‖aeval s (1 : MvPolynomial (Fin e) K')‖ = 1 := by simp
  have heq : aeval s a = aeval s a / aeval s (1 : MvPolynomial (Fin e) K') := by simp
  refine ⟨⟨a, 1, ha, h1, heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div ha h1 heq]
  have : reducePolynomial K' (1 : MvPolynomial (Fin e) K') = 1 := by
    rw [← map_one (map (valuationSubring K').subtype), reducePolynomial_map_subtype, map_one]
  rw [this, map_one, div_one]

lemma isIntegralCoeffs_zero : IsIntegralCoeffs K' (0 : MvPolynomial (Fin e) K') := fun I => by simp

lemma isIntegralCoeffs_one : IsIntegralCoeffs K' (1 : MvPolynomial (Fin e) K') := by
  rw [← map_one (map (valuationSubring K').subtype)]; exact isIntegralCoeffs_map_subtype K' _

lemma IsGaussGenerators.isIntegralUnitFraction_zero (H : IsGaussGenerators K' s) : IsIntegralUnitFraction K' s 0 ∧ reduceFraction K' s 0 = 0 := by
  have := H.isIntegralUnitFraction_aeval (isIntegralCoeffs_zero (K' := K') (e := e))
  rw [map_zero] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reducePolynomial K' (0 : MvPolynomial (Fin e) K') = 0 by ext I; simp [coeff_reducePolynomial, reduce_zero], map_zero]

lemma IsGaussGenerators.isIntegralUnitFraction_one (H : IsGaussGenerators K' s) : IsIntegralUnitFraction K' s 1 ∧ reduceFraction K' s 1 = 1 := by
  have := H.isIntegralUnitFraction_aeval (isIntegralCoeffs_one (K' := K') (e := e))
  rw [map_one] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reducePolynomial K' (1 : MvPolynomial (Fin e) K') = 1 by
    rw [← map_one (map (valuationSubring K').subtype), reducePolynomial_map_subtype, map_one], map_one]

lemma IsGaussGenerators.isIntegralUnitFraction_neg (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) :
    IsIntegralUnitFraction K' s (-x) ∧ reduceFraction K' s (-x) = - reduceFraction K' s x := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have ha' : IsIntegralCoeffs K' (-a) := fun I => by simpa using ha I
  have heq : -(aeval s a / aeval s h) = aeval s (-a) / aeval s h := by simp [neg_div]
  refine ⟨⟨_, _, ha', hh, heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div ha' hh heq, H.reduceFraction_eq_div ha hh rfl]
  have : reducePolynomial K' (-a) = - reducePolynomial K' a := by
    obtain ⟨b, rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha
    rw [← map_neg, reducePolynomial_map_subtype, reducePolynomial_map_subtype, map_neg]
  rw [this, map_neg, neg_div]

lemma IsGaussGenerators.isIntegralUnitFraction_sub (H : IsGaussGenerators K' s) {x x' : M} (hx : IsIntegralUnitFraction K' s x) (hx' : IsIntegralUnitFraction K' s x') :
    IsIntegralUnitFraction K' s (x - x') ∧ reduceFraction K' s (x - x') = reduceFraction K' s x - reduceFraction K' s x' := by
  have h1 := H.isIntegralUnitFraction_neg hx'
  have h2 := H.isIntegralUnitFraction_add hx h1.1
  rw [← sub_eq_add_neg, h1.2, ← sub_eq_add_neg] at h2; exact h2

lemma IsGaussGenerators.isIntegralUnitFraction_pow (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) (n : ℕ) :
    IsIntegralUnitFraction K' s (x ^ n) ∧ reduceFraction K' s (x ^ n) = reduceFraction K' s x ^ n := by
  induction n with
  | zero => simpa using H.isIntegralUnitFraction_one
  | succ n ih =>
    have := H.isIntegralUnitFraction_mul ih.1 hx
    rw [← pow_succ, ih.2, ← pow_succ] at this; exact this

lemma IsGaussGenerators.norm_le_one_of_isIntegralUnitFraction (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) : ‖x‖ ≤ 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  rw [norm_div, hh, div_one]; exact H.norm_aeval_le_one ha

lemma IsGaussGenerators.reduceFraction_eq_zero_iff (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) : reduceFraction K' s x = 0 ↔ ‖x‖ < 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have hi := (H.norm_aeval_eq_one_iff h).1 hh
  rw [H.reduceFraction_eq_div ha hh rfl, div_eq_zero_iff, norm_div, hh, div_one, ← H.reducePolynomial_eq_zero_iff ha]
  constructor
  · rintro (h0 | h0)
    · exact IsFractionRing.injective _ (ReducedFractionField K' e) (h0.trans (map_zero (toReducedFractionField K' e)).symm)
    · exact absurd h0 (toReducedFractionField_ne_zero hi.2)
  · intro h0; left; rw [h0, map_zero]

lemma IsGaussGenerators.exists_reduceFraction_eq (H : IsGaussGenerators K' s) (y : ReducedFractionField K' e) : ∃ x, IsIntegralUnitFraction K' s x ∧ reduceFraction K' s x = y := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) (residueField K')) y
  obtain ⟨a, ha, hra, -⟩ := exists_isIntegralCoeffs_reducePolynomial_eq K' n
  obtain ⟨h, hh, hrh, -⟩ := exists_isIntegralCoeffs_reducePolynomial_eq K' d
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have h1 : ‖aeval s h‖ = 1 := (H.norm_aeval_eq_one_iff h).2 ⟨hh, by rw [hrh]; exact hd0⟩
  exact ⟨_, ⟨a, h, ha, h1, rfl⟩, by rw [H.reduceFraction_eq_div ha h1 rfl, hra, hrh]⟩

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end ReducedFractionField

section ReducedRepresentation

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

lemma norm_sub_le_max (a b : M) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

lemma norm_sum_lt_one {ι : Type*} (S : Finset ι) (f : ι → M) (hf : ∀ i ∈ S, ‖f i‖ < 1) :
    ‖∑ i ∈ S, f i‖ < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hf i (Finset.mem_insert_self i S)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma exists_common_denominator {r : ℕ} (σ : Fin r → M) (hσ : ∀ i, IsUnitFraction K' s (σ i)) :
    ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ∀ i, σ i = aeval s (a i) / aeval s h := by
  classical
  choose a h hh hσ using hσ
  have hP : ∀ T : Finset (Fin r), ‖aeval s (∏ j ∈ T, h j)‖ = 1 := by
    intro T; rw [map_prod, norm_prod]; exact Finset.prod_eq_one (fun j _ => hh j)
  refine ⟨fun i => a i * ∏ j ∈ Finset.univ.erase i, h j, ∏ j, h j, hP _, fun i => ?_⟩
  rw [hσ i, ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i), map_mul, map_mul,
    mul_div_mul_right _ _ (aeval_ne_zero_of_norm_eq_one (hP _))]

variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

lemma norm_aeval_le_norm_sum_mul (hβ : IsOrthonormalDenseBasis K' K1 s β) (H : IsGaussGenerators K' s) (a : Fin r → MvPolynomial (Fin e) K')
    (i : Fin r) : ‖aeval s (a i)‖ ≤ ‖∑ i', β i' * aeval s (a i')‖ :=
  norm_aeval_le_of_norm_coeff_le K' s H.hs1 (a i) (norm_nonneg _) (fun I => hβ.2.1 a i I)

lemma norm_le_norm_sum_mul_of_isUnitFraction (hβ : IsOrthonormalDenseBasis K' K1 s β) (H : IsGaussGenerators K' s) (σ : Fin r → M) (hσ : ∀ i, IsUnitFraction K' s (σ i))
    (i : Fin r) : ‖σ i‖ ≤ ‖∑ i', β i' * σ i'‖ := by
  obtain ⟨a, h, hh, ha⟩ := exists_common_denominator σ hσ
  have : ∑ i', β i' * σ i' = (∑ i', β i' * aeval s (a i')) / aeval s h := by
    rw [Finset.sum_div]; congr 1; ext i'; rw [ha i', mul_div_assoc]
  rw [this, ha i, norm_div, norm_div, hh, div_one, div_one]
  exact norm_aeval_le_norm_sum_mul hβ H a i

lemma IsIntegralUnitFraction.isUnitFraction {x : M} (hx : IsIntegralUnitFraction K' s x) : IsUnitFraction K' s x := by
  obtain ⟨a, h, -, hh, rfl⟩ := hx; exact ⟨a, h, hh, rfl⟩

lemma IsGaussGenerators.isIntegralUnitFraction_of_isUnitFraction (H : IsGaussGenerators K' s) {x : M} (hx : IsUnitFraction K' s x) (h1 : ‖x‖ ≤ 1) : IsIntegralUnitFraction K' s x := by
  obtain ⟨a, h, hh, rfl⟩ := hx
  refine ⟨a, h, H.isIntegralCoeffs_of_norm_aeval_le_one a ?_, hh, rfl⟩
  rw [norm_div, hh, div_one] at h1; exact h1

variable (K' s β) in
def IsReducedRepresentation (x : M) (y : Fin r → ReducedFractionField K' e) : Prop :=
  ∃ σ : Fin r → M, (∀ i, IsIntegralUnitFraction K' s (σ i) ∧ reduceFraction K' s (σ i) = y i) ∧ ‖x - ∑ i, β i * σ i‖ < 1

lemma isReducedRepresentation_sum_mul {σ : Fin r → M} (hσ : ∀ i, IsIntegralUnitFraction K' s (σ i)) :
    IsReducedRepresentation K' s β (∑ i, β i * σ i) (fun i => reduceFraction K' s (σ i)) :=
  ⟨σ, fun i => ⟨hσ i, rfl⟩, by simp⟩

lemma isReducedRepresentation_of_norm_sub_lt_one {x x' : M} {y : Fin r → ReducedFractionField K' e} (hx : IsReducedRepresentation K' s β x y) (h : ‖x' - x‖ < 1) :
    IsReducedRepresentation K' s β x' y := by
  obtain ⟨σ, hσ, hn⟩ := hx
  refine ⟨σ, hσ, ?_⟩
  rw [show x' - ∑ i, β i * σ i = (x' - x) + (x - ∑ i, β i * σ i) by ring]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hn)

lemma IsGaussGenerators.isReducedRepresentation_zero_of_norm_lt_one (H : IsGaussGenerators K' s) {x : M} (hx : ‖x‖ < 1) : IsReducedRepresentation K' s β x 0 :=
  ⟨0, fun _ => ⟨H.isIntegralUnitFraction_zero.1, H.isIntegralUnitFraction_zero.2⟩, by simpa using hx⟩

lemma IsGaussGenerators.isReducedRepresentation_add (H : IsGaussGenerators K' s) {x x' : M} {y y' : Fin r → ReducedFractionField K' e} (hx : IsReducedRepresentation K' s β x y)
    (hx' : IsReducedRepresentation K' s β x' y') : IsReducedRepresentation K' s β (x + x') (y + y') := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  refine ⟨σ + σ', fun i => ?_, ?_⟩
  · have := H.isIntegralUnitFraction_add (hσ i).1 (hσ' i).1
    exact ⟨this.1, by rw [Pi.add_apply, this.2, (hσ i).2, (hσ' i).2, Pi.add_apply]⟩
  · have : x + x' - ∑ i, β i * (σ + σ') i = (x - ∑ i, β i * σ i) + (x' - ∑ i, β i * σ' i) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hn hn')

lemma IsGaussGenerators.isReducedRepresentation_sum (H : IsGaussGenerators K' s) {ι : Type*} (S : Finset ι) (f : ι → M) (g : ι → Fin r → ReducedFractionField K' e)
    (hf : ∀ k ∈ S, IsReducedRepresentation K' s β (f k) (g k)) : IsReducedRepresentation K' s β (∑ k ∈ S, f k) (∑ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using H.isReducedRepresentation_zero_of_norm_lt_one (β := β) (x := 0) (by simp)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact H.isReducedRepresentation_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma IsGaussGenerators.isReducedRepresentation_mul_left (H : IsGaussGenerators K' s) {c x : M} {y : Fin r → ReducedFractionField K' e}
    (hc : IsIntegralUnitFraction K' s c) (hx : IsReducedRepresentation K' s β x y) :
    IsReducedRepresentation K' s β (c * x) (fun i => reduceFraction K' s c * y i) := by
  obtain ⟨σ, hσ, hn⟩ := hx
  refine ⟨fun i => c * σ i, fun i => ?_, ?_⟩
  · have := H.isIntegralUnitFraction_mul hc (hσ i).1
    exact ⟨this.1, by rw [this.2, (hσ i).2]⟩
  · have : c * x - ∑ i, β i * (c * σ i) = c * (x - ∑ i, β i * σ i) := by
      rw [mul_sub, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (H.norm_le_one_of_isIntegralUnitFraction hc)) hn

lemma IsGaussGenerators.isReducedRepresentation_unique (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {x : M} {y y' : Fin r → ReducedFractionField K' e}
    (hx : IsReducedRepresentation K' s β x y) (hx' : IsReducedRepresentation K' s β x y') : y = y' := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  have hd : ∀ i, IsIntegralUnitFraction K' s (σ i - σ' i) := fun i => (H.isIntegralUnitFraction_sub (hσ i).1 (hσ' i).1).1
  have hsum : ‖∑ i, β i * (σ i - σ' i)‖ < 1 := by
    have : ∑ i, β i * (σ i - σ' i) = (x - ∑ i, β i * σ' i) - (x - ∑ i, β i * σ i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [this]
    exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt hn' hn)
  funext i
  have h1 := lt_of_le_of_lt (norm_le_norm_sum_mul_of_isUnitFraction hβ H (fun i => σ i - σ' i) (fun i => (hd i).isUnitFraction) i) hsum
  have h2 := (H.reduceFraction_eq_zero_iff (hd i)).2 h1
  rw [(H.isIntegralUnitFraction_sub (hσ i).1 (hσ' i).1).2, sub_eq_zero, (hσ i).2, (hσ' i).2] at h2
  exact h2

lemma IsGaussGenerators.norm_sub_lt_one_of_isReducedRepresentation (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {x x' : M} {y : Fin r → ReducedFractionField K' e}
    (hx : IsReducedRepresentation K' s β x y) (hx' : IsReducedRepresentation K' s β x' y) : ‖x - x'‖ < 1 := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  have hd : ∀ i, IsIntegralUnitFraction K' s (σ i - σ' i) := fun i => (H.isIntegralUnitFraction_sub (hσ i).1 (hσ' i).1).1
  have hz : ∀ i, ‖σ i - σ' i‖ < 1 := fun i => by
    rw [← H.reduceFraction_eq_zero_iff (hd i), (H.isIntegralUnitFraction_sub (hσ i).1 (hσ' i).1).2, (hσ i).2, (hσ' i).2, sub_self]
  have hs : ‖∑ i, β i * (σ i - σ' i)‖ < 1 := by
    apply norm_sum_lt_one; intro i _; rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hβ.1 i).2) (hz i)
  have : x - x' = (x - ∑ i, β i * σ i) - (x' - ∑ i, β i * σ' i) + ∑ i, β i * (σ i - σ' i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hs)
  exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt hn hn')

lemma IsGaussGenerators.isReducedRepresentation_zero_iff (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {x : M} :
    IsReducedRepresentation K' s β x 0 ↔ ‖x‖ < 1 := by
  constructor
  · intro hx
    have := H.norm_sub_lt_one_of_isReducedRepresentation hβ hx (H.isReducedRepresentation_zero_of_norm_lt_one (β := β) (x := 0) (by simp))
    simpa using this
  · exact H.isReducedRepresentation_zero_of_norm_lt_one

lemma IsGaussGenerators.exists_isReducedRepresentation_of_mem (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {x : M} (hx : x ∈ K1)
    (h1 : ‖x‖ ≤ 1) : ∃ y, IsReducedRepresentation K' s β x y := by
  obtain ⟨a, h, hh, hn⟩ := hβ.2.2 x hx 1 one_pos
  set σ : Fin r → M := fun i => aeval s (a i) / aeval s h with hσd
  have hsum : ∑ i, β i * aeval s (a i) / aeval s h = ∑ i, β i * σ i := by
    apply Finset.sum_congr rfl; intro i _; rw [hσd, mul_div_assoc]
  rw [hsum] at hn
  have hK : ∀ i, IsUnitFraction K' s (σ i) := fun i => ⟨a i, h, hh, rfl⟩
  have hS : ‖∑ i, β i * σ i‖ ≤ 1 := by
    rw [show ∑ i, β i * σ i = x - (x - ∑ i, β i * σ i) by ring]
    exact (norm_sub_le_max _ _).trans (max_le h1 hn.le)
  have hI : ∀ i, IsIntegralUnitFraction K' s (σ i) := fun i => H.isIntegralUnitFraction_of_isUnitFraction (hK i) ((norm_le_norm_sum_mul_of_isUnitFraction hβ H σ hK i).trans hS)
  exact ⟨_, σ, fun i => ⟨hI i, rfl⟩, hn⟩

lemma IsGaussGenerators.exists_isReducedRepresentation (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {x : M} (h1 : ‖x‖ ≤ 1) :
    ∃ y, IsReducedRepresentation K' s β x y := by
  by_cases h0 : x = 0
  · exact ⟨0, H.isReducedRepresentation_zero_of_norm_lt_one (by rw [h0, norm_zero]; exact one_pos)⟩
  obtain ⟨c, hc, hlt⟩ := himm x h0
  have hc1 : ‖c‖ ≤ 1 := by
    rw [show c = x - (x - c) by ring]
    exact (norm_sub_le_max _ _).trans (max_le h1 (hlt.le.trans h1))
  obtain ⟨y, hy⟩ := H.exists_isReducedRepresentation_of_mem hβ hc hc1
  exact ⟨y, isReducedRepresentation_of_norm_sub_lt_one hy (lt_of_lt_of_le hlt h1)⟩

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end ReducedRepresentation

section OrthonormalPBasisReduction

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

lemma IsGaussGenerators.isReducedRepresentation_sum_mul_pow (H : IsGaussGenerators K' s) {N : ℕ} (q : ℕ) (α' : Fin N → M) (hα : ∀ l, ‖α' l‖ ≤ 1)
    (γ : Fin N → Fin r → Fin r → M) (hγ : ∀ l i' j, IsIntegralUnitFraction K' s (γ l i' j))
    (hγa : ∀ l i', ‖α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j‖ < 1)
    (x : Fin N → M) (y : Fin N → Fin r → ReducedFractionField K' e) (hx : ∀ l, IsReducedRepresentation K' s β (x l) (y l)) :
    IsReducedRepresentation K' s β (∑ l, α' l * x l ^ p ^ q)
      (fun j => ∑ l, ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
  have hD : p ^ q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have single : ∀ l, IsReducedRepresentation K' s β (α' l * x l ^ p ^ q)
      (fun j => ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
    intro l
    obtain ⟨σ, hσ, hn⟩ := hx l
    have term : ∀ i', IsReducedRepresentation K' s β (α' l * β i' ^ p ^ q * σ i' ^ p ^ q)
        (fun j => reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
      intro i'
      have hI : ∀ j, IsIntegralUnitFraction K' s (γ l i' j * σ i' ^ p ^ q) ∧
          reduceFraction K' s (γ l i' j * σ i' ^ p ^ q) = reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q := by
        intro j
        have h1 := H.isIntegralUnitFraction_pow (hσ i').1 (p ^ q)
        have h2 := H.isIntegralUnitFraction_mul (hγ l i' j) h1.1
        exact ⟨h2.1, by rw [h2.2, h1.2, (hσ i').2]⟩
      have base := isReducedRepresentation_sum_mul (β := β) (fun j => (hI j).1)
      have hfun : (fun j => reduceFraction K' s (γ l i' j * σ i' ^ p ^ q)) =
          (fun j => reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := funext fun j => (hI j).2
      rw [hfun] at base
      refine isReducedRepresentation_of_norm_sub_lt_one base ?_
      have : α' l * β i' ^ p ^ q * σ i' ^ p ^ q - ∑ j, β j * (γ l i' j * σ i' ^ p ^ q) =
          (α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j) * σ i' ^ p ^ q := by
        rw [sub_mul, Finset.sum_mul]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      rw [this, norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (H.norm_le_one_of_isIntegralUnitFraction (hσ i').1))) (hγa l i')
    have hs := H.isReducedRepresentation_sum Finset.univ _ _ (fun i' _ => term i')
    have hfun : (∑ i', fun j => reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) =
        (fun j => ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
      funext j; rw [Finset.sum_apply]
    rw [hfun] at hs
    refine isReducedRepresentation_of_norm_sub_lt_one hs ?_
    have hx' : x l ^ p ^ q = (x l - ∑ i, β i * σ i) ^ p ^ q + ∑ i, β i ^ p ^ q * σ i ^ p ^ q := by
      conv_lhs => rw [show x l = (x l - ∑ i, β i * σ i) + ∑ i, β i * σ i by ring]
      rw [add_pow_char_pow, sum_pow_char_pow]
      congr 1; apply Finset.sum_congr rfl; intro i _; rw [mul_pow]
    have : α' l * x l ^ p ^ q - ∑ i', α' l * β i' ^ p ^ q * σ i' ^ p ^ q =
        α' l * (x l - ∑ i, β i * σ i) ^ p ^ q := by
      rw [hx', mul_add, Finset.mul_sum]
      have : ∑ i, α' l * (β i ^ p ^ q * σ i ^ p ^ q) = ∑ i', α' l * β i' ^ p ^ q * σ i' ^ p ^ q := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this]; ring
    rw [this, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hα l)) (pow_lt_one₀ (norm_nonneg _) hn hD)
  have hs := H.isReducedRepresentation_sum Finset.univ _ _ (fun l _ => single l)
  have hfun : (∑ l, fun j => ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) =
      (fun j => ∑ l, ∑ i', reduceFraction K' s (γ l i' j) * y l i' ^ p ^ q) := by
    funext j; rw [Finset.sum_apply]
  rwa [hfun] at hs

omit [IsUltrametricDist M] [CharP M p] in
lemma pBasis_reduce_of_isOrthonormalPBasis [IsUltrametricDist M] {j : ℕ} (u : Fin j → K') (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    (∀ x : residueField K', ∃ c : (Fin j → Fin p) → residueField K', x = ∑ I, evalMonomial (fun m => reduce K' (u m)) I * c I ^ p) ∧
    (∀ c : (Fin j → Fin p) → residueField K', ∑ I, evalMonomial (fun m => reduce K' (u m)) I * c I ^ p = 0 → c = 0) := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpn : p ≠ 0 := hp0.ne'
  have hu1 : ∀ m, ‖((u m : K') : M)‖ ≤ 1 := fun m =>
    (hu.2 (fun _ => 0) (fun _ => ⟨0, hp0⟩)).2 m
  set uO : Fin j → valuationSubring K' := fun m => ⟨u m, (mem_valuationSubring_iff K' _).2 (hu1 m)⟩ with huO
  have hr : ∀ m, reduce K' (u m) = IsLocalRing.residue _ (uO m) := fun m => reduce_coe K' (uO m)
  have hsub : ∀ aO : (Fin j → Fin p) → valuationSubring K',
      (valuationSubring K').subtype (∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p) =
        ∑ I, (∏ m, u m ^ (I m : ℕ)) * ((aO I : valuationSubring K') : K') ^ p := by
    intro aO; rw [map_sum]; simp only [map_mul, map_prod, map_pow]; rfl
  have hres : ∀ aO : (Fin j → Fin p) → valuationSubring K',
      IsLocalRing.residue _ (∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p) =
        ∑ I, evalMonomial (fun m => reduce K' (u m)) I * (IsLocalRing.residue _ (aO I)) ^ p := by
    intro aO; rw [map_sum]; simp only [map_mul, map_prod, map_pow, evalMonomial, hr]
  constructor
  · intro x
    obtain ⟨xO, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, ha⟩ := hu.1 (xO : K')
    have hxO : ‖((xO : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' _).1 xO.2
    have haI : ∀ I, ‖((a I : K') : M)‖ ≤ 1 := by
      intro I
      have h1 : ‖a I‖ ^ p ≤ ‖(xO : K')‖ := by rw [ha]; exact (hu.2 a I).1
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hpn).1 (h1.trans hxO)
    set aO : (Fin j → Fin p) → valuationSubring K' := fun I => ⟨a I, (mem_valuationSubring_iff K' _).2 (haI I)⟩
    have key : xO = ∑ I, (∏ m, uO m ^ (I m : ℕ)) * aO I ^ p := by
      apply (valuationSubring K').subtype_injective
      rw [hsub]; exact ha
    exact ⟨fun I => IsLocalRing.residue _ (aO I), by rw [key, hres]⟩
  · intro c hc
    choose cO hcO using fun I => IsLocalRing.residue_surjective (c I)
    have h0 : IsLocalRing.residue _ (∑ I, (∏ m, uO m ^ (I m : ℕ)) * cO I ^ p) = 0 := by
      rw [hres]; simp only [hcO]; exact hc
    rw [residue_eq_zero_iff_norm_lt_one] at h0
    funext J
    have h1 := (hu.2 (fun I => ((cO I : valuationSubring K') : K')) J).1
    rw [← hsub] at h1
    have h2 : ‖((cO J : K') : M)‖ < 1 :=
      (pow_lt_one_iff_of_nonneg (norm_nonneg _) hpn).1 (lt_of_le_of_lt h1 h0)
    rw [← hcO J, Pi.zero_apply]; exact (residue_eq_zero_iff_norm_lt_one K' _).2 h2

lemma IsGaussGenerators.eq_zero_of_anisotropic_sum_pow (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {N c d : ℕ} (α : Fin N → ℕ → Fin c → M)
    (hα : ∀ l i b, α l i b ∈ K1 ∧ ‖α l i b‖ ≤ 1)
    (hani : ∀ x : Fin N → M, ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d ≤ ‖∑ l, α l d b * x l ^ p ^ d‖)
    (γ : Fin c → Fin N → Fin r → Fin r → M) (hγ : ∀ b l i' j, IsIntegralUnitFraction K' s (γ b l i' j))
    (hγa : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γ b l i' j‖ < 1)
    (y : Fin N → Fin r → ReducedFractionField K' e)
    (hy : ∀ b j, ∑ l, ∑ i', reduceFraction K' s (γ b l i' j) * y l i' ^ p ^ d = 0) : y = 0 := by
  have hD : p ^ d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  choose σ hσ using fun l i' => H.exists_reduceFraction_eq (y l i')
  set x : Fin N → M := fun l => ∑ i', β i' * σ l i'
  have hx : ∀ l, IsReducedRepresentation K' s β (x l) (y l) := by
    intro l
    have := isReducedRepresentation_sum_mul (β := β) (fun i' => (hσ l i').1)
    have hf : (fun i' => reduceFraction K' s (σ l i')) = y l := funext fun i' => (hσ l i').2
    rwa [hf] at this
  have hT : ∀ b, ‖∑ l, α l d b * x l ^ p ^ d‖ < 1 := by
    intro b
    have := H.isReducedRepresentation_sum_mul_pow d (fun l => α l d b) (fun l => (hα l d b).2) (γ b) (hγ b) (hγa b) x y hx
    have hz : (fun j => ∑ l, ∑ i', reduceFraction K' s (γ b l i' j) * y l i' ^ p ^ d) = 0 :=
      funext fun j => hy b j
    rw [hz] at this
    exact (H.isReducedRepresentation_zero_iff hβ).1 this
  funext l₀
  obtain ⟨b, hb⟩ := hani x l₀
  have h1 : ‖x l₀‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hD).1 (lt_of_le_of_lt hb (hT b))
  exact H.isReducedRepresentation_unique hβ (hx l₀) ((H.isReducedRepresentation_zero_iff hβ).2 h1)

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end OrthonormalPBasisReduction

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

variable (K' s) in
def IsBoundedDegreeQuotient (h : MvPolynomial (Fin e) K') (δ k v : ℕ) (x : M) : Prop :=
  ∃ Y : MvPolynomial (Fin e) K', Y.totalDegree ≤ k * δ + v ∧ x = aeval s Y / aeval s h ^ k

section
variable {h : MvPolynomial (Fin e) K'} {δ : ℕ}

lemma isBoundedDegreeQuotient_of_le_exponent (hh : aeval s h ≠ 0) (hδ : h.totalDegree ≤ δ) {k v : ℕ} {x : M}
    (hx : IsBoundedDegreeQuotient K' s h δ k v x) {k' : ℕ} (hk : k ≤ k') : IsBoundedDegreeQuotient K' s h δ k' v x := by
  obtain ⟨Y, hY, rfl⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + j := ⟨k' - k, by omega⟩
  refine ⟨Y * h ^ j, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add hY ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hδ))).trans ?_
    apply le_of_eq; ring
  · rw [map_mul, map_pow, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hh)]

lemma isBoundedDegreeQuotient_mono {k v v' : ℕ} {x : M} (hx : IsBoundedDegreeQuotient K' s h δ k v x) (hv : v ≤ v') : IsBoundedDegreeQuotient K' s h δ k v' x := by
  obtain ⟨Y, hY, rfl⟩ := hx
  exact ⟨Y, hY.trans (by omega), rfl⟩

lemma isBoundedDegreeQuotient_zero (k v : ℕ) : IsBoundedDegreeQuotient K' s h δ k v 0 := ⟨0, by simp, by simp⟩

lemma isBoundedDegreeQuotient_one : IsBoundedDegreeQuotient K' s h δ 0 0 1 := ⟨1, by simp, by simp⟩

lemma isBoundedDegreeQuotient_add {k v : ℕ} {x x' : M}
    (hx : IsBoundedDegreeQuotient K' s h δ k v x) (hx' : IsBoundedDegreeQuotient K' s h δ k v x') : IsBoundedDegreeQuotient K' s h δ k v (x + x') := by
  obtain ⟨Y, hY, rfl⟩ := hx
  obtain ⟨Y', hY', rfl⟩ := hx'
  exact ⟨Y + Y', (totalDegree_add _ _).trans (max_le hY hY'), by rw [map_add, add_div]⟩

lemma isBoundedDegreeQuotient_neg {k v : ℕ} {x : M} (hx : IsBoundedDegreeQuotient K' s h δ k v x) : IsBoundedDegreeQuotient K' s h δ k v (-x) := by
  obtain ⟨Y, hY, rfl⟩ := hx
  exact ⟨-Y, by rw [totalDegree_neg]; exact hY, by rw [map_neg, neg_div]⟩

lemma isBoundedDegreeQuotient_mul {k v k' v' : ℕ} {x x' : M} (hx : IsBoundedDegreeQuotient K' s h δ k v x) (hx' : IsBoundedDegreeQuotient K' s h δ k' v' x') :
    IsBoundedDegreeQuotient K' s h δ (k + k') (v + v') (x * x') := by
  obtain ⟨Y, hY, rfl⟩ := hx
  obtain ⟨Y', hY', rfl⟩ := hx'
  refine ⟨Y * Y', (totalDegree_mul _ _).trans ?_, ?_⟩
  · calc Y.totalDegree + Y'.totalDegree ≤ (k * δ + v) + (k' * δ + v') := add_le_add hY hY'
      _ = (k + k') * δ + (v + v') := by ring
  · rw [map_mul, pow_add, div_mul_div_comm]

lemma isBoundedDegreeQuotient_pow {k v : ℕ} {x : M} (hx : IsBoundedDegreeQuotient K' s h δ k v x) (n : ℕ) :
    IsBoundedDegreeQuotient K' s h δ (n * k) (n * v) (x ^ n) := by
  induction n with
  | zero => simpa using (isBoundedDegreeQuotient_one (K' := K') (s := s) (h := h) (δ := δ))
  | succ n ih =>
    have := isBoundedDegreeQuotient_mul ih hx
    rw [← pow_succ] at this
    convert this using 2 <;> ring

lemma isBoundedDegreeQuotient_const_mul (t : K') {k v : ℕ} {x : M} (hx : IsBoundedDegreeQuotient K' s h δ k v x) : IsBoundedDegreeQuotient K' s h δ k v ((t : M) * x) := by
  obtain ⟨Y, hY, rfl⟩ := hx
  refine ⟨C t * Y, (totalDegree_mul _ _).trans (by rw [totalDegree_C]; simpa using hY), ?_⟩
  rw [map_mul, aeval_C, mul_div_assoc]; rfl

lemma isBoundedDegreeQuotient_sum {k v : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → M) (hf : ∀ i ∈ S, IsBoundedDegreeQuotient K' s h δ k v (f i)) : IsBoundedDegreeQuotient K' s h δ k v (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isBoundedDegreeQuotient_zero (K' := K') (s := s) (h := h) (δ := δ) k v
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact isBoundedDegreeQuotient_add (hf i (Finset.mem_insert_self i S)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions
