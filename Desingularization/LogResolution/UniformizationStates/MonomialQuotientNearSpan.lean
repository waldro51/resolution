module

public import Desingularization.LogResolution.UniformizationStates.BoundedDegreeQuotient

@[expose] public section

section ResidueLinearIndependence

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

lemma toReducedFractionField_C (z : residueField K') : toReducedFractionField K' e (C z) = algebraMap (residueField K') (ReducedFractionField K' e) z := by
  rw [IsScalarTower.algebraMap_apply (residueField K') (MvPolynomial (Fin e) (residueField K')) (ReducedFractionField K' e),
    MvPolynomial.algebraMap_eq]

lemma reducePolynomial_C (t : K') : reducePolynomial K' (C t : MvPolynomial (Fin e) K') = C (reduce K' t) := by
  ext I; rw [coeff_reducePolynomial, coeff_C, coeff_C]; split_ifs <;> simp [reduce_zero]

lemma IsGaussGenerators.isIntegralUnitFraction_coe (H : IsGaussGenerators K' s) (t : K') (ht : ‖(t : M)‖ ≤ 1) :
    IsIntegralUnitFraction K' s (t : M) ∧ reduceFraction K' s (t : M) = algebraMap (residueField K') (ReducedFractionField K' e) (reduce K' t) := by
  have hI : IsIntegralCoeffs K' (C t : MvPolynomial (Fin e) K') := fun I => by
    rw [coeff_C]; split_ifs
    · exact ht
    · simp
  have := H.isIntegralUnitFraction_aeval hI
  rw [aeval_C, reducePolynomial_C, toReducedFractionField_C] at this
  exact this

lemma exists_linearIndependent_subfamily_span {V : Type*} [AddCommGroup V] [Module (residueField K') V] {ι : Type*} [Fintype ι]
    (W : ι → V) : ∃ (T : ℕ) (kk : Fin T → ι), LinearIndependent (residueField K') (W ∘ kk) ∧
      ∀ i, W i ∈ Submodule.span (residueField K') (Set.range (W ∘ kk)) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (residueField K') (Set.range W)
  have hfin : b.Finite := (Set.finite_range W).subset hb
  haveI := hfin.fintype
  set eq := Fintype.equivFin b
  have hch : ∀ q : Fin (Fintype.card b), ∃ i, W i = (eq.symm q).1 := fun q => hb (eq.symm q).2
  choose kk hkk using hch
  have hfun : W ∘ kk = Subtype.val ∘ eq.symm := funext fun q => hkk q
  refine ⟨Fintype.card b, kk, ?_, ?_⟩
  · rw [hfun]; exact hli.comp _ eq.symm.injective
  · intro i
    have hr : Set.range (W ∘ kk) = b := by
      rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, hspan]; exact Submodule.subset_span ⟨i, rfl⟩

lemma IsGaussGenerators.norm_coeff_le_norm_sum_smul (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β)
    (hsurj : ∀ x : ℝ, 0 ≤ x → ∃ y ∈ K', ‖y‖ = x) {N T : ℕ} (w : Fin T → Fin N → M)
    (W : Fin T → Fin N → Fin r → ReducedFractionField K' e) (hw : ∀ q l, IsReducedRepresentation K' s β (w q l) (W q l))
    (hind : LinearIndependent (residueField K') W) (a : Fin T → K') (q : Fin T) :
    ‖(a q : M)‖ ≤ ‖∑ q, (a q : M) • w q‖ := by
  by_contra hlt
  push_neg at hlt
  set S := ‖∑ q, (a q : M) • w q‖
  obtain ⟨q₁, -, hq₁⟩ := Finset.exists_max_image Finset.univ (fun q => ‖(a q : M)‖) ⟨q, Finset.mem_univ _⟩
  set A := ‖(a q₁ : M)‖
  have hAS : S < A := lt_of_lt_of_le hlt (hq₁ q (Finset.mem_univ _))
  have hA0 : 0 < A := lt_of_le_of_lt (norm_nonneg _) hAS
  obtain ⟨ϖ, hϖK, hϖ⟩ := hsurj A hA0.le
  set ϖ' : K' := ⟨ϖ, hϖK⟩
  have hϖ0 : (ϖ' : M) ≠ 0 := by
    intro h0; change ϖ = 0 at h0; rw [h0, norm_zero] at hϖ; exact hA0.ne hϖ
  set b : Fin T → K' := fun q => a q / ϖ'
  have hbM : ∀ q, ((b q : K') : M) = (a q : M) / ϖ := fun q => by
    change ((a q / ϖ' : K') : M) = _; rw [Subfield.coe_div]
  have hb1 : ∀ q, ‖((b q : K') : M)‖ ≤ 1 := fun q => by
    rw [hbM, norm_div, hϖ, div_le_one hA0]; exact hq₁ q (Finset.mem_univ _)
  have hbq₁ : ‖((b q₁ : K') : M)‖ = 1 := by rw [hbM, norm_div, hϖ, div_self hA0.ne']
  have hres : ∀ l, ∑ q, (fun i => reduceFraction K' s ((b q : K') : M) * W q l i) = 0 := by
    intro l
    have hR := H.isReducedRepresentation_sum Finset.univ (fun q => ((b q : K') : M) * w q l)
      (fun q => fun i => reduceFraction K' s ((b q : K') : M) * W q l i)
      (fun q _ => H.isReducedRepresentation_mul_left (H.isIntegralUnitFraction_coe _ (hb1 q)).1 (hw q l))
    have hsmall : ‖∑ q, ((b q : K') : M) * w q l‖ < 1 := by
      have : ∑ q, ((b q : K') : M) * w q l = (ϖ)⁻¹ * (∑ q, (a q : M) • w q) l := by
        rw [Finset.sum_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
        rw [hbM, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, norm_mul, norm_inv, hϖ]
      rw [inv_mul_lt_iff₀ hA0, mul_one]
      exact lt_of_le_of_lt (norm_le_pi_norm _ l) hAS
    exact H.isReducedRepresentation_unique hβ hR ((H.isReducedRepresentation_zero_iff hβ).2 hsmall)
  have hsum : ∑ q, reduce K' (b q) • W q = 0 := by
    funext l i
    have := congrFun (hres l) i
    simp only [Finset.sum_apply, Pi.zero_apply] at this ⊢
    rw [← this]; apply Finset.sum_congr rfl; intro q _
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, (H.isIntegralUnitFraction_coe _ (hb1 q)).2]
  have h0 := (Fintype.linearIndependent_iff.1 hind) _ hsum q₁
  rw [reduce_eq_zero_iff K' _ (hb1 q₁), hbq₁] at h0
  exact lt_irrefl _ h0

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end ResidueLinearIndependence

section NearSpan

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

variable (K' s β) in
def IsNearSpan (h : MvPolynomial (Fin e) K') (δ k v : ℕ) (x : M) : Prop :=
  ∃ Y : Fin r → M, (∀ j, IsBoundedDegreeQuotient K' s h δ k v (Y j)) ∧ ‖x - ∑ j, β j * Y j‖ < 1

section
variable {h : MvPolynomial (Fin e) K'} {δ : ℕ}

lemma isNearSpan_add {k v : ℕ} {x x' : M} (hx : IsNearSpan K' s β h δ k v x) (hx' : IsNearSpan K' s β h δ k v x') :
    IsNearSpan K' s β h δ k v (x + x') := by
  obtain ⟨Y, hY, hn⟩ := hx
  obtain ⟨Y', hY', hn'⟩ := hx'
  refine ⟨Y + Y', fun j => isBoundedDegreeQuotient_add (hY j) (hY' j), ?_⟩
  have : x + x' - ∑ j, β j * (Y + Y') j = (x - ∑ j, β j * Y j) + (x' - ∑ j, β j * Y' j) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  rw [this]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hn hn')

lemma isNearSpan_neg {k v : ℕ} {x : M} (hx : IsNearSpan K' s β h δ k v x) : IsNearSpan K' s β h δ k v (-x) := by
  obtain ⟨Y, hY, hn⟩ := hx
  refine ⟨-Y, fun j => isBoundedDegreeQuotient_neg (hY j), ?_⟩
  have : -x - ∑ j, β j * (-Y) j = -(x - ∑ j, β j * Y j) := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  rw [this, norm_neg]
  exact hn

lemma isNearSpan_sub {k v : ℕ} {x x' : M} (hx : IsNearSpan K' s β h δ k v x) (hx' : IsNearSpan K' s β h δ k v x') :
    IsNearSpan K' s β h δ k v (x - x') := by
  rw [sub_eq_add_neg]
  exact isNearSpan_add hx (isNearSpan_neg hx')

lemma isNearSpan_zero (k v : ℕ) : IsNearSpan K' s β h δ k v 0 :=
  ⟨0, fun _ => isBoundedDegreeQuotient_zero k v, by simp⟩

lemma isNearSpan_sum {k v : ℕ} {ι : Type*} (S : Finset ι) (f : ι → M)
    (hf : ∀ i ∈ S, IsNearSpan K' s β h δ k v (f i)) : IsNearSpan K' s β h δ k v (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isNearSpan_zero (K' := K') (s := s) (β := β) (h := h) (δ := δ) k v
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact isNearSpan_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isNearSpan_of_le (hh : aeval s h ≠ 0) (hδ : h.totalDegree ≤ δ) {k v k' v' : ℕ} {x : M}
    (hx : IsNearSpan K' s β h δ k v x) (hk : k ≤ k') (hv : v ≤ v') : IsNearSpan K' s β h δ k' v' x := by
  obtain ⟨Y, hY, hn⟩ := hx
  exact ⟨Y, fun j => isBoundedDegreeQuotient_mono (isBoundedDegreeQuotient_of_le_exponent hh hδ (hY j) hk) hv, hn⟩

lemma isNearSpan_of_norm_sub_lt_one {k v : ℕ} {x x' : M} (hx : IsNearSpan K' s β h δ k v x) (hc : ‖x' - x‖ < 1) :
    IsNearSpan K' s β h δ k v x' := by
  obtain ⟨Y, hY, hn⟩ := hx
  refine ⟨Y, hY, ?_⟩
  rw [show x' - ∑ j, β j * Y j = (x' - x) + (x - ∑ j, β j * Y j) by ring]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hc hn)

end

variable {p : ℕ} [Fact p.Prime] [CharP M p]

lemma isNearSpan_sum_mul_smul_sum_pow {h : MvPolynomial (Fin e) K'} {δ k v : ℕ} {N T : ℕ} (q : ℕ)
    (α' : Fin N → M) (w : Fin T → Fin N → M) (a : Fin T → K') {R θ : ℝ} (hR : 0 ≤ R) (hθ0 : 0 ≤ θ)
    (ha : ∀ t, ‖(a t : M)‖ ≤ R) (hRθ : R ^ p ^ q * θ < 1)
    (Ytop : Fin T → Fin r → M) (hY : ∀ t j, IsBoundedDegreeQuotient K' s h δ k v (Ytop t j))
    (hclose : ∀ t, ‖∑ l, α' l * w t l ^ p ^ q - ∑ j, β j * Ytop t j‖ ≤ θ) :
    IsNearSpan K' s β h δ k v (∑ l, α' l * (∑ t, (a t : M) • w t) l ^ p ^ q) := by
  refine ⟨fun j => ∑ t, ((a t ^ p ^ q : K') : M) * Ytop t j,
    fun j => isBoundedDegreeQuotient_sum _ _ (fun t _ => isBoundedDegreeQuotient_const_mul _ (hY t j)), ?_⟩
  have hexp : ∑ l, α' l * (∑ t, (a t : M) • w t) l ^ p ^ q =
      ∑ t, ((a t ^ p ^ q : K') : M) * ∑ l, α' l * w t l ^ p ^ q := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_pow_char_pow, mul_pow,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro l _
    push_cast
    ring
  rw [hexp]
  have : ∑ t, ((a t ^ p ^ q : K') : M) * ∑ l, α' l * w t l ^ p ^ q -
      ∑ j, β j * ∑ t, ((a t ^ p ^ q : K') : M) * Ytop t j =
      ∑ t, ((a t ^ p ^ q : K') : M) * (∑ l, α' l * w t l ^ p ^ q - ∑ j, β j * Ytop t j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun t _ => ?_)) hRθ
  rw [norm_mul]
  push_cast
  rw [norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ha t) _) (hclose t) (norm_nonneg _)
    (by positivity)

lemma isNearSpan_sum_mul_sum_pow {h : MvPolynomial (Fin e) K'} {δ k₁ v₁ k₂ v₂ : ℕ} {N : ℕ} (q : ℕ)
    (α' : Fin N → M) (σ : Fin N → Fin r → M) (γ : Fin N → Fin r → Fin r → M) {R θ : ℝ}
    (hR : 0 ≤ R) (hθ0 : 0 ≤ θ) (hRθ : R ^ p ^ q * θ < 1) (hσR : ∀ l i', ‖σ l i'‖ ≤ R)
    (hσ : ∀ l i', IsBoundedDegreeQuotient K' s h δ k₁ v₁ (σ l i')) (hγ : ∀ l i' j, IsBoundedDegreeQuotient K' s h δ k₂ v₂ (γ l i' j))
    (hclose : ∀ l i', ‖α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j‖ ≤ θ) :
    IsNearSpan K' s β h δ (k₂ + p ^ q * k₁) (v₂ + p ^ q * v₁)
      (∑ l, α' l * (∑ i', β i' * σ l i') ^ p ^ q) := by
  refine ⟨fun j => ∑ l, ∑ i', γ l i' j * σ l i' ^ p ^ q, fun j => isBoundedDegreeQuotient_sum _ _ (fun l _ =>
    isBoundedDegreeQuotient_sum _ _ (fun i' _ => isBoundedDegreeQuotient_mul (hγ l i' j) (isBoundedDegreeQuotient_pow (hσ l i') _))), ?_⟩
  have hexp : ∑ l, α' l * (∑ i', β i' * σ l i') ^ p ^ q -
      ∑ j, β j * ∑ l, ∑ i', γ l i' j * σ l i' ^ p ^ q =
      ∑ l, ∑ i', (α' l * β i' ^ p ^ q - ∑ j, β j * γ l i' j) * σ l i' ^ p ^ q := by
    have h1 : ∀ l, α' l * (∑ i', β i' * σ l i') ^ p ^ q =
        ∑ i', α' l * β i' ^ p ^ q * σ l i' ^ p ^ q := by
      intro l
      rw [sum_pow_char_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i' _
      rw [mul_pow]
      ring
    have h2 : ∑ j, β j * ∑ l, ∑ i', γ l i' j * σ l i' ^ p ^ q =
        ∑ l, ∑ i', (∑ j, β j * γ l i' j) * σ l i' ^ p ^ q := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i' _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl (fun l _ => h1 l), h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i' _
    ring
  rw [hexp]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun l _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) (fun i' _ => ?_))) hRθ
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hσR l i') _) (hclose l i') (norm_nonneg _)
    (by positivity)

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end NearSpan

section NearSpanQuotient

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

omit [IsUltrametricDist M] in
lemma sum_mul_sub_pow_prime_pow {N c : ℕ} (α : Fin N → ℕ → Fin c → M) (d : ℕ) (x y : Fin N → M) (b : Fin c) :
    ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (x l - y l) ^ p ^ i =
      ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * x l ^ p ^ i -
        ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * y l ^ p ^ i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_pow_char_pow, mul_sub]

omit [CharP M p] in
lemma norm_sum_mul_pow_prime_pow_le {N c : ℕ} (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1) (d : ℕ)
    (x : Fin N → M) {A : ℝ} (hA : 1 ≤ A) (hx : ∀ l, ‖x l‖ ≤ A) (b : Fin c) :
    ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * x l ^ p ^ i‖ ≤ A ^ p ^ d := by
  have h0 : 0 ≤ A ^ p ^ d := by positivity
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
  intro l _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0
  intro i hi
  rw [norm_mul, norm_pow]
  have hp : p ^ i ≤ p ^ d :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by simpa [Nat.lt_succ_iff] using hi)
  calc ‖α l i b‖ * ‖x l‖ ^ p ^ i ≤ 1 * A ^ p ^ i :=
        mul_le_mul (hα l i b) (pow_le_pow_left₀ (norm_nonneg _) (hx l) _) (by positivity) zero_le_one
    _ ≤ A ^ p ^ d := by rw [one_mul]; exact pow_le_pow_right₀ hA hp

lemma IsGaussGenerators.exists_isReducedRepresentation_div_of_isNearSpan (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {h : MvPolynomial (Fin e) K'}
    (hh : ‖aeval s h‖ = 1) {δ k v : ℕ} {x : M} {B : ℝ} (hB : 1 ≤ B) (hxB : ‖x‖ ≤ B)
    (ϖ : K') (hϖ : ‖(ϖ : M)‖ = B) (hnear : IsNearSpan K' s β h δ k v x) :
    ∃ z : Fin r → MvPolynomial (Fin e) (residueField K'), (∀ j, (z j).totalDegree ≤ k * δ + v) ∧
      IsReducedRepresentation K' s β (x / ϖ) (fun j => toReducedFractionField K' e (z j) / toReducedFractionField K' e (reducePolynomial K' h) ^ k) := by
  obtain ⟨Y, hY, hn⟩ := hnear
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hsum : ‖∑ j, β j * Y j‖ ≤ B := by
    rw [show ∑ j, β j * Y j = x - (x - ∑ j, β j * Y j) by ring]
    exact (norm_sub_le_max _ _).trans (max_le hxB (hn.le.trans hB))
  choose Z hdeg hZ using hY
  have hhk : ‖aeval s (h ^ k)‖ = 1 := by rw [map_pow, norm_pow, hh, one_pow]
  have hYj : ∀ j, ‖Y j‖ ≤ B := fun j =>
    (norm_le_norm_sum_mul_of_isUnitFraction hβ H Y (fun j => ⟨Z j, h ^ k, hhk, by rw [hZ j, map_pow]⟩) j).trans hsum
  have hϖ0 : (ϖ : M) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hϖ
    linarith
  set Z' : Fin r → MvPolynomial (Fin e) K' := fun j => C ϖ⁻¹ * Z j with hZ'd
  have hev : ∀ j, aeval s (Z' j) = (ϖ : M)⁻¹ * aeval s (Z j) := fun j => by
    rw [hZ'd, map_mul, aeval_C]; rfl
  have hYn : ∀ j, ‖aeval s (Z j)‖ = ‖Y j‖ := fun j => by
    rw [hZ j, norm_div, norm_pow, hh, one_pow, div_one]
  have hI : ∀ j, IsIntegralCoeffs K' (Z' j) := fun j => H.isIntegralCoeffs_of_norm_aeval_le_one _ (by
    rw [hev, norm_mul, norm_inv, hϖ, hYn, inv_mul_le_iff₀ hB0, mul_one]; exact hYj j)
  have hIh : IsIntegralCoeffs K' h := ((H.norm_aeval_eq_one_iff h).1 hh).1
  set σ : Fin r → M := fun j => aeval s (Z' j) / aeval s (h ^ k) with hσd
  have hσ : ∀ j, IsIntegralUnitFraction K' s (σ j) := fun j => ⟨Z' j, h ^ k, hI j, hhk, rfl⟩
  have hρ : ∀ j, reduceFraction K' s (σ j) = toReducedFractionField K' e (reducePolynomial K' (Z' j)) / toReducedFractionField K' e (reducePolynomial K' h) ^ k :=
    fun j => by rw [H.reduceFraction_eq_div (hI j) hhk rfl, reducePolynomial_pow K' hIh, map_pow]
  refine ⟨fun j => reducePolynomial K' (Z' j), fun j => ?_, ?_⟩
  · refine (totalDegree_reducePolynomial_le K' _).trans ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    exact hdeg j
  · have base := isReducedRepresentation_sum_mul (β := β) hσ
    have hf : (fun j => reduceFraction K' s (σ j)) =
        fun j => toReducedFractionField K' e (reducePolynomial K' (Z' j)) / toReducedFractionField K' e (reducePolynomial K' h) ^ k := funext hρ
    rw [hf] at base
    refine isReducedRepresentation_of_norm_sub_lt_one base ?_
    have hσY : ∀ j, σ j = Y j / ϖ := fun j => by
      rw [hσd]; simp only; rw [hev, hZ j, map_pow]; field_simp
    have : x / ϖ - ∑ j, β j * σ j = (x - ∑ j, β j * Y j) / ϖ := by
      rw [sub_div, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hσY, mul_div_assoc]
    rw [this, norm_div, hϖ, div_lt_one hB0]
    exact lt_of_lt_of_le hn hB

lemma IsGaussGenerators.isReducedRepresentation_sum_range_div_pow (H : IsGaussGenerators K' s) {N c d : ℕ} (α : Fin N → ℕ → Fin c → M)
    (hα : ∀ l i b, ‖α l i b‖ ≤ 1) (γd : Fin c → Fin N → Fin r → Fin r → M)
    (hγd : ∀ b l i' j, IsIntegralUnitFraction K' s (γd b l i' j))
    (hγda : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γd b l i' j‖ < 1)
    (X : Fin N → M) {A : ℝ} (hA : 1 < A) (hX : ∀ l, ‖X l‖ ≤ A) (ϖ : M) (hϖ : ‖ϖ‖ = A)
    (y : Fin N → Fin r → ReducedFractionField K' e) (hy : ∀ l, IsReducedRepresentation K' s β (X l / ϖ) (y l)) (b : Fin c) :
    IsReducedRepresentation K' s β ((∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * X l ^ p ^ i) / ϖ ^ p ^ d)
      (fun j => ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * y l i' ^ p ^ d) := by
  have top := H.isReducedRepresentation_sum_mul_pow d (fun l => α l d b) (fun l => hα l d b) (γd b) (hγd b) (hγda b)
    (fun l => X l / ϖ) y hy
  refine isReducedRepresentation_of_norm_sub_lt_one top ?_
  have hA0 : 0 < A := lt_trans one_pos hA
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hϖ
    linarith
  have : (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * X l ^ p ^ i) / ϖ ^ p ^ d -
      ∑ l, α l d b * (X l / ϖ) ^ p ^ d =
      ∑ l, ∑ i ∈ Finset.range d, α l i b * X l ^ p ^ i / ϖ ^ p ^ d := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_range_succ, div_pow, add_div, Finset.sum_div]
    have : α l d b * X l ^ p ^ d / ϖ ^ p ^ d = α l d b * (X l ^ p ^ d / ϖ ^ p ^ d) := by ring
    rw [this]
    ring
  rw [this]
  apply norm_sum_lt_one
  intro l _
  apply norm_sum_lt_one
  intro i hi
  rw [Finset.mem_range] at hi
  have hp : p ^ i < p ^ d := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hi
  rw [norm_div, norm_mul, norm_pow, norm_pow, hϖ, div_lt_one (by positivity)]
  calc ‖α l i b‖ * ‖X l‖ ^ p ^ i ≤ 1 * A ^ p ^ i :=
        mul_le_mul (hα l i b) (pow_le_pow_left₀ (norm_nonneg _) (hX l) _) (by positivity) zero_le_one
    _ < A ^ p ^ d := by rw [one_mul]; exact pow_lt_pow_right₀ hA hp

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end NearSpanQuotient

section NearSpanApproximation

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

theorem IsGaussGenerators.norm_sub_sum_smul_le_one_of_isNearSpan (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)
    (hsurj : ∀ x : ℝ, 0 ≤ x → ∃ y ∈ K', ‖y‖ = x)
    {N c d : ℕ} (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1)
    (γd : Fin c → Fin N → Fin r → Fin r → M) (hγd : ∀ b l i' j, IsIntegralUnitFraction K' s (γd b l i' j))
    (hγda : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γd b l i' j‖ < 1)
    {h : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) {δ m v : ℕ}
    {T : ℕ} (w : Fin T → Fin N → M) (W : Fin T → Fin N → Fin r → ReducedFractionField K' e)
    (hw : ∀ q l, IsReducedRepresentation K' s β (w q l) (W q l))
    (hlift : ∀ (y : Fin N → Fin r → ReducedFractionField K' e) (z : Fin c → Fin r → MvPolynomial (Fin e) (residueField K')),
      (∀ b j, (z b j).totalDegree ≤ p ^ d * m * δ + v) →
      (∀ b j, ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * (toReducedFractionField K' e (reducePolynomial K' h) ^ m * y l i') ^ p ^ d =
        toReducedFractionField K' e (z b j)) → y ∈ Submodule.span (residueField K') (Set.range W))
    (ξ : Fin N → M) (a : Fin T → K')
    (hmin : ∀ a' : Fin T → K', ‖ξ - ∑ q, (a q : M) • w q‖ ≤ ‖ξ - ∑ q, (a' q : M) • w q‖)
    (hnear : ∀ b, IsNearSpan K' s β h δ (p ^ d * m) v
      (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (ξ - ∑ q, (a q : M) • w q) l ^ p ^ i)) :
    ‖ξ - ∑ q, (a q : M) • w q‖ ≤ 1 := by
  set X := ξ - ∑ q, (a q : M) • w q with hXd
  by_contra hA
  rw [not_le] at hA
  set A := ‖X‖
  have hA0 : 0 < A := lt_trans one_pos hA
  obtain ⟨ϖ, hϖK, hϖ⟩ := hsurj A hA0.le
  set ϖ' : K' := ⟨ϖ, hϖK⟩ with hϖ'd
  have hϖ'M : ((ϖ' : K') : M) = ϖ := rfl
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, norm_zero] at hϖ; linarith
  have hXl : ∀ l, ‖X l‖ ≤ A := fun l => norm_le_pi_norm X l
  choose y hy using fun l => H.exists_isReducedRepresentation hβ himm (x := X l / ϖ) (by
    rw [norm_div, hϖ]; exact div_le_one_of_le₀ (hXl l) hA0.le)
  have hϖDM : (((ϖ' ^ p ^ d : K') : M)) = ϖ ^ p ^ d := by rw [SubmonoidClass.coe_pow, hϖ'M]
  have hϖD : ‖((ϖ' ^ p ^ d : K') : M)‖ = A ^ p ^ d := by rw [hϖDM, norm_pow, hϖ]
  have hB : 1 ≤ A ^ p ^ d := one_le_pow₀ hA.le
  have hfm := fun b => H.exists_isReducedRepresentation_div_of_isNearSpan hβ hh hB (norm_sum_mul_pow_prime_pow_le α hα d X hA.le hXl b) (ϖ' ^ p ^ d) hϖD (hnear b)
  choose z hz hzR using hfm
  have hPR := fun b => H.isReducedRepresentation_sum_range_div_pow α hα γd hγd hγda X hA hXl ϖ hϖ y hy b
  have heq : ∀ b j, ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * y l i' ^ p ^ d =
      toReducedFractionField K' e (z b j) / toReducedFractionField K' e (reducePolynomial K' h) ^ (p ^ d * m) := by
    intro b j
    have h2 := hzR b
    rw [hϖDM] at h2
    exact congrFun (H.isReducedRepresentation_unique hβ (hPR b) h2) j
  have hhr : toReducedFractionField K' e (reducePolynomial K' h) ≠ 0 := toReducedFractionField_ne_zero ((H.norm_aeval_eq_one_iff h).1 hh).2
  have hmem := hlift y z hz (fun b j => by
    have : ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * (toReducedFractionField K' e (reducePolynomial K' h) ^ m * y l i') ^ p ^ d =
        toReducedFractionField K' e (reducePolynomial K' h) ^ (p ^ d * m) * ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * y l i' ^ p ^ d := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i' _
      rw [mul_pow, ← pow_mul, mul_comm m]; ring
    rw [this, heq, mul_div_cancel₀ _ (pow_ne_zero _ hhr)])
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun (residueField K')).1 hmem
  choose μt hμt1 hμt2 using fun q => exists_reduce_eq K' (μ q)
  set c' : Fin N → M := ∑ q, ((μt q : K') : M) • w q with hc'd
  have hc'R : ∀ l, IsReducedRepresentation K' s β (c' l) (y l) := by
    intro l
    have hR := H.isReducedRepresentation_sum Finset.univ (fun q => ((μt q : K') : M) * w q l)
      (fun q => fun i => reduceFraction K' s ((μt q : K') : M) * W q l i)
      (fun q _ => H.isReducedRepresentation_mul_left (H.isIntegralUnitFraction_coe _ (hμt1 q)).1 (hw q l))
    have h1 : c' l = ∑ q, ((μt q : K') : M) * w q l := by
      rw [hc'd, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    have h2 : (∑ q, fun i => reduceFraction K' s ((μt q : K') : M) * W q l i) = y l := by
      rw [← hμ]; funext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl; intro q _
      rw [(H.isIntegralUnitFraction_coe _ (hμt1 q)).2, hμt2, Algebra.smul_def]
    rw [h1, ← h2]; exact hR
  have hclose : ∀ l, ‖X l - ϖ * c' l‖ < A := by
    intro l
    have := H.norm_sub_lt_one_of_isReducedRepresentation hβ (hy l) (hc'R l)
    have e1 : X l - ϖ * c' l = ϖ * (X l / ϖ - c' l) := by field_simp
    rw [e1, norm_mul, hϖ]
    calc A * ‖X l / ϖ - c' l‖ < A * 1 := mul_lt_mul_of_pos_left this hA0
      _ = A := mul_one A
  set a' : Fin T → K' := fun q => a q + ϖ' * μt q with ha'd
  have hResidualEq : ξ - ∑ q, ((a' q : K') : M) • w q = fun l => X l - ϖ * c' l := by
    funext l
    have e2 : ∀ q, ((a' q : K') : M) = (a q : M) + ϖ * (μt q : M) := fun q => by
      rw [ha'd]; simp only [Subfield.coe_add, Subfield.coe_mul, hϖ'M]
    simp only [hXd, hc'd, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e2,
      Finset.mul_sum]
    rw [sub_sub]; congr 1; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro q _; ring
  have hm := hmin a'
  rw [hResidualEq] at hm
  have hlt : ‖(fun l => X l - ϖ * c' l : Fin N → M)‖ < A := (pi_norm_lt_iff hA0).2 hclose
  linarith

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end NearSpanApproximation

section MonomialQuotientResidue

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ}

noncomputable def exponentVector {B : ℕ} (J : Fin e → Fin B) : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => (J a : ℕ))

lemma le_totalDegree_of_mem_support {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin e) R} {I : Fin e →₀ ℕ}
    (hI : I ∈ f.support) (a : Fin e) : I a ≤ f.totalDegree := by
  refine le_trans ?_ (le_totalDegree hI)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.single_le_sum (f := fun a => I a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

lemma sum_le_totalDegree_of_mem_support {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin e) R} {I : Fin e →₀ ℕ}
    (hI : I ∈ f.support) : ∑ a, I a ≤ f.totalDegree := by
  refine le_trans ?_ (le_totalDegree hI)
  rw [Finsupp.sum_fintype _ _ (by simp)]

variable (K' e) in
noncomputable def monomialQuotientResidue {N r t m'' : ℕ} (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (residueField K'))
    (lev : Fin t → ℕ) (Δ hb : MvPolynomial (Fin e) (residueField K')) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m'' + 1))) : Fin N → Fin r → ReducedFractionField K' e := fun l i' =>
  if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'' then
    toReducedFractionField K' e (monomial (exponentVector k.2) 1) * toReducedFractionField K' e (lam k.1 (finProdFinEquiv (l, i'))) /
      (toReducedFractionField K' e Δ * toReducedFractionField K' e hb ^ m)
  else 0

theorem mem_span_monomialQuotientResidue_of_sum_pow_eq {N c r t m'' d p : ℕ} (A : Fin N → Fin r → Fin c → Fin r → ReducedFractionField K' e)
    (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (residueField K')) (lev : Fin t → ℕ)
    (Δ hb : MvPolynomial (Fin e) (residueField K')) (m : ℕ)
    (hLat : ∀ (y : Fin (N * r) → ReducedFractionField K' e) (z : Fin (c * r) → MvPolynomial (Fin e) (residueField K')),
      (∀ b, ∑ a, A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
          (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 * y a ^ p ^ d = toReducedFractionField K' e (z b)) →
      (∀ b, (z b).totalDegree ≤ p ^ d * m'') →
      ∃ f : Fin t → MvPolynomial (Fin e) (residueField K'), (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m'') ∧
        ∀ a, y a = ∑ i, toReducedFractionField K' e (f i) * (toReducedFractionField K' e (lam i a) / toReducedFractionField K' e Δ))
    (y : Fin N → Fin r → ReducedFractionField K' e) (z : Fin c → Fin r → MvPolynomial (Fin e) (residueField K'))
    (hz : ∀ b j, (z b j).totalDegree ≤ p ^ d * m'')
    (heq : ∀ b j, ∑ l, ∑ i', A l i' b j * (toReducedFractionField K' e hb ^ m * y l i') ^ p ^ d = toReducedFractionField K' e (z b j))
    (hhb : toReducedFractionField K' e hb ≠ 0) :
    y ∈ Submodule.span (residueField K') (Set.range (monomialQuotientResidue K' e lam lev Δ hb m (m'' := m''))) := by
  classical
  set e1 := (finProdFinEquiv : Fin N × Fin r ≃ Fin (N * r))
  set e2 := (finProdFinEquiv : Fin c × Fin r ≃ Fin (c * r))
  set y'' : Fin (N * r) → ReducedFractionField K' e := fun a => toReducedFractionField K' e hb ^ m * y (e1.symm a).1 (e1.symm a).2
  set z'' : Fin (c * r) → MvPolynomial (Fin e) (residueField K') := fun b => z (e2.symm b).1 (e2.symm b).2
  obtain ⟨f, hf, hfy⟩ := hLat y'' z'' (fun b => by
    rw [← heq (e2.symm b).1 (e2.symm b).2, ← Fintype.sum_prod_type']
    exact (e1.symm.sum_comp (fun a : Fin N × Fin r => A a.1 a.2 (e2.symm b).1 (e2.symm b).2 *
      (toReducedFractionField K' e hb ^ m * y a.1 a.2) ^ p ^ d)))
    (fun b => hz _ _)
  have hy : ∀ l i', y l i' = ∑ i, toReducedFractionField K' e (f i) * toReducedFractionField K' e (lam i (e1 (l, i'))) /
      (toReducedFractionField K' e Δ * toReducedFractionField K' e hb ^ m) := by
    intro l i'
    have h1 := hfy (e1 (l, i'))
    simp only [y'', Equiv.symm_apply_apply] at h1
    have h2 : y l i' = (∑ i, toReducedFractionField K' e (f i) * (toReducedFractionField K' e (lam i (e1 (l, i'))) / toReducedFractionField K' e Δ)) /
        toReducedFractionField K' e hb ^ m := by
      rw [← h1]; field_simp
    rw [h2, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; rw [mul_div_assoc', div_div]
  set J : Fin t → (Fin e →₀ ℕ) → Fin e → Fin (m'' + 1) :=
    fun i I a => ⟨min (I a) m'', Nat.lt_succ_of_le (min_le_right _ _)⟩ with hJd
  have hJ : ∀ i, ∀ I ∈ (f i).support, (∑ a, (J i I a : ℕ)) + lev i ≤ m'' ∧ exponentVector (J i I) = I := by
    intro i I hI
    have hne : f i ≠ 0 := fun h0 => by simp [h0] at hI
    have hd := hf i hne
    have hIa : ∀ a, I a ≤ m'' := fun a => (le_totalDegree_of_mem_support hI a).trans (by omega)
    have hJa : ∀ a, (J i I a : ℕ) = I a := fun a => by
      simp only [hJd]; exact min_eq_left (hIa a)
    refine ⟨?_, ?_⟩
    · simp only [hJa]; have := sum_le_totalDegree_of_mem_support hI; omega
    · ext a; simp [exponentVector, hJa]
  have key : y = ∑ i, ∑ I ∈ (f i).support,
      (f i).coeff I • monomialQuotientResidue K' e lam lev Δ hb m (m'' := m'') (i, J i I) := by
    funext l i'
    rw [hy l i']
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_congr rfl (fun I hI => by
      rw [monomialQuotientResidue, if_pos (hJ i I hI).1, (hJ i I hI).2])]
    conv_lhs => rw [← support_sum_monomial_coeff (f i)]
    rw [map_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro I _
    have hm : monomial I ((f i).coeff I) = C ((f i).coeff I) * monomial I 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hm, map_mul, toReducedFractionField_C, Algebra.smul_def]; ring
  rw [key]
  apply Submodule.sum_mem; intro i _; apply Submodule.sum_mem; intro I _
  apply Submodule.smul_mem; exact Submodule.subset_span ⟨_, rfl⟩

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end MonomialQuotientResidue

section MonomialQuotientValue

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

lemma totalDegree_monomial_exponentVector {B : ℕ} (J : Fin e → Fin B) :
    (monomial (exponentVector J) (1 : K')).totalDegree = ∑ a, (J a : ℕ) := by
  rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (by simp)]
  simp [exponentVector]

variable (s) in
noncomputable def monomialQuotientValue {N r t m' : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (Δt h : MvPolynomial (Fin e) K') (m : ℕ) (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N)
    (i' : Fin r) : M :=
  if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m' then
    aeval s (monomial (exponentVector k.2) 1 * lt k.1 (finProdFinEquiv (l, i'))) / aeval s (Δt * h ^ m)
  else 0

lemma isBoundedDegreeQuotient_monomialQuotientValue {N r t m₀ C m' δ : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K')
    (lev : Fin t → ℕ) (hdeg : ∀ i a, (lt i a).totalDegree ≤ lev i + C)
    (hn h0 Δt : MvPolynomial (Fin e) K') (hδ : hn.totalDegree + h0.totalDegree ≤ δ)
    (hhn : aeval s hn ≠ 0) (hh0 : aeval s h0 ≠ 0) (hΔ : aeval s Δt ≠ 0) (m : ℕ)
    (hm' : m' = m * δ + m₀) (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N) (i' : Fin r) :
    IsBoundedDegreeQuotient K' s (hn * h0 * Δt) δ (m + 1) (m₀ + C) (monomialQuotientValue s lt lev Δt (hn * h0 * Δt) m k l i') := by
  unfold monomialQuotientValue
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · rw [if_pos hok]
    refine ⟨monomial (exponentVector k.2) 1 * lt k.1 (finProdFinEquiv (l, i')) * (hn * h0), ?_, ?_⟩
    · have h1 := totalDegree_mul (monomial (exponentVector k.2) (1 : K') * lt k.1 (finProdFinEquiv (l, i')))
        (hn * h0)
      have h2 := totalDegree_mul (monomial (exponentVector k.2) (1 : K')) (lt k.1 (finProdFinEquiv (l, i')))
      have h3 := totalDegree_mul hn h0
      have h4 := hdeg k.1 (finProdFinEquiv (l, i'))
      rw [totalDegree_monomial_exponentVector] at h2
      have h5 : (m + 1) * δ = m * δ + δ := by ring
      rw [h5]
      generalize m * δ = P at hm' ⊢
      omega
    · rw [div_eq_div_iff (by simp [map_mul, hΔ, hhn, hh0]) (by simp [map_mul, hΔ, hhn, hh0])]
      simp only [map_mul, map_pow]; ring
  · rw [if_neg hok]; exact isBoundedDegreeQuotient_zero _ _

lemma isIntegralCoeffs_monomial_exponentVector {B : ℕ} (J : Fin e → Fin B) : IsIntegralCoeffs K' (monomial (exponentVector J) (1 : K')) := by
  intro I; rw [coeff_monomial]; split_ifs <;> simp

lemma reduce_one : reduce K' 1 = 1 := by
  have := reduce_coe K' 1; rw [map_one] at this; exact this

lemma reducePolynomial_monomial_exponentVector {B : ℕ} (J : Fin e → Fin B) :
    reducePolynomial K' (monomial (exponentVector J) (1 : K')) = monomial (exponentVector J) 1 := by
  ext I; rw [coeff_reducePolynomial, coeff_monomial, coeff_monomial]; split_ifs
  · exact reduce_one
  · exact reduce_zero K'

lemma IsGaussGenerators.reduceFraction_monomialQuotientValue (H : IsGaussGenerators K' s) {N r t m' : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K')
    (lev : Fin t → ℕ) (lam : Fin t → Fin (N * r) → MvPolynomial (Fin e) (residueField K'))
    (hlt : ∀ i a, IsIntegralCoeffs K' (lt i a) ∧ reducePolynomial K' (lt i a) = lam i a)
    (Δt h : MvPolynomial (Fin e) K') (Δ : MvPolynomial (Fin e) (residueField K'))
    (hΔt : ‖aeval s Δt‖ = 1) (hΔr : reducePolynomial K' Δt = Δ) (hh : ‖aeval s h‖ = 1) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N) (i' : Fin r) :
    IsIntegralUnitFraction K' s (monomialQuotientValue s lt lev Δt h m k l i') ∧
      reduceFraction K' s (monomialQuotientValue s lt lev Δt h m k l i') = monomialQuotientResidue K' e lam lev Δ (reducePolynomial K' h) m k l i' := by
  unfold monomialQuotientValue monomialQuotientResidue
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · rw [if_pos hok, if_pos hok]
    have hI := isIntegralCoeffs_mul K' (isIntegralCoeffs_monomial_exponentVector (K' := K') k.2) (hlt k.1 (finProdFinEquiv (l, i'))).1
    have hd : ‖aeval s (Δt * h ^ m)‖ = 1 := by
      rw [map_mul, map_pow, norm_mul, norm_pow, hΔt, hh, one_pow, one_mul]
    refine ⟨⟨_, _, hI, hd, rfl⟩, ?_⟩
    have hIh := ((H.norm_aeval_eq_one_iff h).1 hh).1
    have hIΔ := ((H.norm_aeval_eq_one_iff Δt).1 hΔt).1
    rw [H.reduceFraction_eq_div hI hd rfl, reducePolynomial_mul K' (isIntegralCoeffs_monomial_exponentVector k.2) (hlt _ _).1, reducePolynomial_mul K' hIΔ (isIntegralCoeffs_pow K' hIh m),
      reducePolynomial_pow K' hIh, reducePolynomial_monomial_exponentVector, (hlt _ _).2, hΔr, map_mul, map_mul, map_pow]
  · rw [if_neg hok, if_neg hok]; exact H.isIntegralUnitFraction_zero

lemma IsGaussGenerators.norm_sum_pow_monomialQuotientValue_sub_le (H : IsGaussGenerators K' s) {N r t m' : ℕ} {β : Fin r → M} {p : ℕ} [Fact p.Prime] [CharP M p] (d : ℕ)
    (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (Δt h : MvPolynomial (Fin e) K') (hh : ‖aeval s h‖ = 1) (m : ℕ)
    (k : Fin t × (Fin e → Fin (m' + 1))) (α' : Fin N → M) (E : Fin r → M) {θ : ℝ}
    (hθ : ‖∑ l, α' l * (∑ i', β i' * (aeval s (lt k.1 (finProdFinEquiv (l, i'))) / aeval s Δt)) ^ p ^ d
      - ∑ j, β j * E j‖ ≤ θ) :
    ‖∑ l, α' l * (∑ i', β i' * monomialQuotientValue s lt lev Δt h m k l i') ^ p ^ d -
      ∑ j, β j * (if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m' then
        (aeval s (monomial (exponentVector k.2) (1 : K')) / aeval s h ^ m) ^ p ^ d * E j else 0)‖ ≤ θ := by
  have hD : p ^ d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold monomialQuotientValue
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · simp only [hok, ↓reduceIte]
    set μ := aeval s (monomial (exponentVector k.2) (1 : K')) / aeval s h ^ m with hμd
    have hμ : ‖μ‖ ≤ 1 := by
      rw [hμd, norm_div, norm_pow, hh, one_pow, div_one]; exact H.norm_aeval_le_one (isIntegralCoeffs_monomial_exponentVector k.2)
    set S : Fin N → M := fun l => ∑ i', β i' * (aeval s (lt k.1 (finProdFinEquiv (l, i'))) / aeval s Δt)
    have hw : ∀ l, ∑ i', β i' * (aeval s (monomial (exponentVector k.2) 1 * lt k.1 (finProdFinEquiv (l, i'))) /
        aeval s (Δt * h ^ m)) = μ * S l := by
      intro l; simp only [S, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i' _
      rw [map_mul, map_mul, map_pow, mul_comm (aeval s Δt), mul_div_mul_comm, hμd]; ring
    simp only [hw]
    have : ∑ l, α' l * (μ * S l) ^ p ^ d - ∑ j, β j * (μ ^ p ^ d * E j) =
        μ ^ p ^ d * (∑ l, α' l * S l ^ p ^ d - ∑ j, β j * E j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]; congr 1
      · apply Finset.sum_congr rfl; intro l _; rw [mul_pow]; ring
      · apply Finset.sum_congr rfl; intro j _; ring
    rw [this, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hμ)).trans hθ
  · simp only [hok, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_pow hD, sub_zero, norm_zero]
    exact le_trans (norm_nonneg _) hθ

lemma isBoundedDegreeQuotient_ite_monomial_pow_mul {t m' m m₀ δ : ℕ} (lev : Fin t → ℕ) (h : MvPolynomial (Fin e) K') (D : ℕ)
    (hm' : m' = m * δ + m₀) (k : Fin t × (Fin e → Fin (m' + 1))) (πt : MvPolynomial (Fin e) K')
    (hπ : πt.totalDegree ≤ D * lev k.1) :
    IsBoundedDegreeQuotient K' s h δ (D * m) (D * m₀) (if (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m' then
      (aeval s (monomial (exponentVector k.2) (1 : K')) / aeval s h ^ m) ^ D * aeval s πt else 0) := by
  by_cases hok : (∑ a, (k.2 a : ℕ)) + lev k.1 ≤ m'
  · rw [if_pos hok]
    refine ⟨monomial (exponentVector k.2) 1 ^ D * πt, ?_, ?_⟩
    · have h1 := totalDegree_mul (monomial (exponentVector k.2) (1 : K') ^ D) πt
      have h2 := totalDegree_pow (monomial (exponentVector k.2) (1 : K')) D
      rw [totalDegree_monomial_exponentVector] at h2
      have h3 : D * (∑ a, (k.2 a : ℕ)) + D * lev k.1 ≤ D * m' := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hok
      have h4 : D * m' = D * m * δ + D * m₀ := by rw [hm']; ring
      omega
    · rw [map_mul, map_pow, div_pow, ← pow_mul, mul_comm m D]; ring
  · rw [if_neg hok]; exact isBoundedDegreeQuotient_zero _ _

lemma exists_monomialQuotientValue_eq_aeval_div {N r t m' : ℕ} (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (Δt h : MvPolynomial (Fin e) K') (m : ℕ) (k : Fin t × (Fin e → Fin (m' + 1))) (l : Fin N)
    (i' : Fin r) : ∃ g : MvPolynomial (Fin e) K',
      monomialQuotientValue s lt lev Δt h m k l i' = aeval s g / aeval s (Δt * h ^ m) := by
  unfold monomialQuotientValue
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

end MonomialQuotientValue

open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

omit [CharP M p] in
lemma pow_mul_two_le_pow_of_lt {i d : ℕ} (hi : i < d) : p ^ i * 2 ≤ p ^ d := by
  have hp := (Fact.out : p.Prime).two_le
  have : p ^ d = p ^ i * p ^ (d - i) := by rw [← pow_add]; congr 1; omega
  rw [this]; apply Nat.mul_le_mul_left
  calc 2 ≤ p := hp
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (d - i) := Nat.pow_le_pow_right (by omega) (by omega)

theorem IsGaussGenerators.isNearSpan_sub_sum_smul_monomialQuotientValue (H : IsGaussGenerators K' s) (hβ : IsOrthonormalDenseBasis K' K1 s β) {N c d t T Q C Gd m m₀ m' δ : ℕ}
    (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1)
    (hn h0 Δt : MvPolynomial (Fin e) K') (hhn : ‖aeval s hn‖ = 1) (hh0 : ‖aeval s h0‖ = 1)
    (hΔ : ‖aeval s Δt‖ = 1) (hδ : δ = hn.totalDegree + h0.totalDegree + Δt.totalDegree)
    (hm : 2 ≤ m) (hm₀ : Q + C + Gd ≤ m₀) (hm' : m' = m * δ + m₀)
    (lt : Fin t → Fin (N * r) → MvPolynomial (Fin e) K') (lev : Fin t → ℕ)
    (hdeg : ∀ i a, (lt i a).totalDegree ≤ lev i + C)
    (πt : Fin t → Fin (c * r) → MvPolynomial (Fin e) K')
    (hπ : ∀ i b, (πt i b).totalDegree ≤ p ^ d * lev i)
    {θ R : ℝ} (hθ0 : 0 ≤ θ) (hR1 : 1 ≤ R) (hRθ : R ^ p ^ d * θ < 1) (hR2 : R ^ p ^ d * (1 / 2) < 1)
    (hθ : ∀ i b, ‖∑ l, α l d b * (∑ i', β i' * (aeval s (lt i (finProdFinEquiv (l, i'))) /
      aeval s Δt)) ^ p ^ d - ∑ j, β j * aeval s (πt i (finProdFinEquiv (b, j)))‖ ≤ θ)
    (γq : ℕ → Fin c → Fin N → Fin r → Fin r → MvPolynomial (Fin e) K')
    (hγq : ∀ i b l i' j, (γq i b l i' j).totalDegree ≤ Q)
    (hγc : ∀ i < d, ∀ b l i', ‖α l i b * β i' ^ p ^ i -
      ∑ j, β j * (aeval s (γq i b l i' j) / aeval s h0)‖ ≤ 1 / 2)
    (G : Fin c → Fin r → MvPolynomial (Fin e) K') (hG : ∀ b j, (G b j).totalDegree ≤ Gd)
    (ξ : Fin N → M) (hξG : ∀ b, ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * ξ l ^ p ^ i -
      ∑ j, β j * (aeval s (G b j) / aeval s hn)‖ < 1)
    (kk : Fin T → Fin t × (Fin e → Fin (m' + 1))) (a : Fin T → K') (ha : ∀ q, ‖(a q : M)‖ ≤ R)
    (hc : ∀ l, ‖(∑ q, (a q : M) • (fun l => ∑ i', β i' *
      monomialQuotientValue s lt lev Δt (hn * h0 * Δt) m (kk q) l i')) l‖ ≤ R) (b : Fin c) :
    IsNearSpan K' s β (hn * h0 * Δt) δ (p ^ d * m) (p ^ d * m₀)
      (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (ξ - ∑ q, (a q : M) •
        (fun l => ∑ i', β i' * monomialQuotientValue s lt lev Δt (hn * h0 * Δt) m (kk q) l i')) l ^ p ^ i) := by
  set h := hn * h0 * Δt with hhd
  set w : Fin T → Fin N → M := fun q l => ∑ i', β i' * monomialQuotientValue s lt lev Δt h m (kk q) l i' with hwd
  set cc : Fin N → M := ∑ q, (a q : M) • w q with hccd
  have hne : ∀ {g : MvPolynomial (Fin e) K'}, ‖aeval s g‖ = 1 → aeval s g ≠ 0 := fun hg => aeval_ne_zero_of_norm_eq_one hg
  have hh1 : ‖aeval s h‖ = 1 := by rw [hhd, map_mul, map_mul, norm_mul, norm_mul, hhn, hh0, hΔ]; simp
  have hhe : aeval s h ≠ 0 := hne hh1
  have hδ' : h.totalDegree ≤ δ := by
    rw [hδ, hhd]
    have := totalDegree_mul hn h0; have := totalDegree_mul (hn * h0) Δt; omega
  have hD1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  simp only [Pi.sub_apply]
  rw [sum_mul_sub_pow_prime_pow α d ξ cc b]
  apply isNearSpan_sub
  · have base : IsNearSpan K' s β h δ 1 Gd (∑ j, β j * (aeval s (G b j) / aeval s hn)) := by
      refine ⟨fun j => aeval s (G b j) / aeval s hn, fun j => ⟨G b j * h0 * Δt, ?_, ?_⟩, by simp⟩
      · have h1 := totalDegree_mul (G b j * h0) Δt
        have h2 := totalDegree_mul (G b j) h0
        have := hG b j
        rw [hδ]; omega
      · rw [pow_one, div_eq_div_iff (hne hhn) hhe, hhd]; simp only [map_mul]; ring
    refine isNearSpan_of_le hhe hδ' (isNearSpan_of_norm_sub_lt_one base (hξG b)) ?_ ?_
    · nlinarith
    · nlinarith
  · have hsplit : ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * cc l ^ p ^ i =
        ∑ i ∈ Finset.range d, ∑ l, α l i b * cc l ^ p ^ i + ∑ l, α l d b * cc l ^ p ^ d := by
      rw [Finset.sum_comm, Finset.sum_range_succ]
    rw [hsplit]
    apply isNearSpan_add
    · apply isNearSpan_sum; intro i hi
      rw [Finset.mem_range] at hi
      set σ : Fin N → Fin r → M := fun l i' => ∑ q, (a q : M) * monomialQuotientValue s lt lev Δt h m (kk q) l i'
        with hσd
      have hcσ : ∀ l, cc l = ∑ i', β i' * σ l i' := by
        intro l; rw [hccd, Finset.sum_apply]
        simp only [hwd, hσd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i' _
        apply Finset.sum_congr rfl; intro q _; ring
      have hKs : ∀ l i', IsUnitFraction K' s (σ l i') := by
        intro l i'
        choose g hg using fun q => exists_monomialQuotientValue_eq_aeval_div (s := s) lt lev Δt h m (kk q) l i'
        refine ⟨∑ q, MvPolynomial.C (a q) * g q, Δt * h ^ m, by
          rw [map_mul, map_pow, norm_mul, norm_pow, hΔ, hh1]; simp, ?_⟩
        rw [hσd]; simp only [hg, map_sum, map_mul, aeval_C, Finset.sum_div]
        apply Finset.sum_congr rfl; intro q _; rw [mul_div_assoc]; rfl
      have hσR : ∀ l i', ‖σ l i'‖ ≤ R := fun l i' =>
        (norm_le_norm_sum_mul_of_isUnitFraction hβ H (σ l) (hKs l) i').trans (by rw [← hcσ]; exact hc l)
      have hσS : ∀ l i', IsBoundedDegreeQuotient K' s h δ (m + 1) (m₀ + C) (σ l i') := fun l i' =>
        isBoundedDegreeQuotient_sum _ _ (fun q _ => isBoundedDegreeQuotient_const_mul _ (isBoundedDegreeQuotient_monomialQuotientValue lt lev hdeg hn h0 Δt (by rw [hδ]; omega)
          (hne hhn) (hne hh0) (hne hΔ) m hm' (kk q) l i'))
      have hγS : ∀ l i' j, IsBoundedDegreeQuotient K' s h δ 1 Q (aeval s (γq i b l i' j) / aeval s h0) := by
        intro l i' j
        refine ⟨γq i b l i' j * hn * Δt, ?_, ?_⟩
        · have h1 := totalDegree_mul (γq i b l i' j * hn) Δt
          have h2 := totalDegree_mul (γq i b l i' j) hn
          have := hγq i b l i' j
          rw [hδ]; omega
        · rw [pow_one, div_eq_div_iff (hne hh0) hhe, hhd]; simp only [map_mul]; ring
      have hRi : R ^ p ^ i * (1 / 2) < 1 := lt_of_le_of_lt (by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact pow_le_pow_right₀ hR1 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi.le)) hR2
      have hl := isNearSpan_sum_mul_sum_pow (β := β) (h := h) (δ := δ) i (fun l => α l i b) σ
        (fun l i' j => aeval s (γq i b l i' j) / aeval s h0) (by linarith) (by norm_num) hRi hσR
        hσS hγS (fun l i' => hγc i hi b l i')
      have hsum_eq : ∑ l, α l i b * cc l ^ p ^ i =
          ∑ l, α l i b * (∑ i', β i' * σ l i') ^ p ^ i := by
        apply Finset.sum_congr rfl; intro l _; rw [hcσ]
      rw [hsum_eq]
      have h1 := pow_mul_two_le_pow_of_lt (p := p) hi
      have h2 : 1 ≤ p ^ i := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      refine isNearSpan_of_le hhe hδ' hl ?_ ?_
      · have h3 : p ^ i * 2 * m ≤ p ^ d * m := Nat.mul_le_mul_right m h1
        have h4 : p ^ i * 2 ≤ p ^ i * m := Nat.mul_le_mul_left _ hm
        nlinarith
      · have h3 : p ^ i * 2 * m₀ ≤ p ^ d * m₀ := Nat.mul_le_mul_right m₀ h1
        have h4 : p ^ i * (Q + C + Gd) ≤ p ^ i * m₀ := Nat.mul_le_mul_left _ hm₀
        have h5 : Q ≤ p ^ i * Q := Nat.le_mul_of_pos_left Q h2
        nlinarith
    · exact isNearSpan_sum_mul_smul_sum_pow d (fun l => α l d b) w a (by linarith) hθ0 ha hRθ
        (fun q j => if (∑ a, ((kk q).2 a : ℕ)) + lev (kk q).1 ≤ m' then
          (aeval s (monomial (exponentVector (kk q).2) (1 : K')) / aeval s h ^ m) ^ p ^ d *
            aeval s (πt (kk q).1 (finProdFinEquiv (b, j))) else 0)
        (fun q j => isBoundedDegreeQuotient_ite_monomial_pow_mul lev h (p ^ d) hm' (kk q) _ (hπ _ _))
        (fun q => H.norm_sum_pow_monomialQuotientValue_sub_le d lt lev Δt h hh1 m (kk q) _ _ (hθ (kk q).1 b))

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions
