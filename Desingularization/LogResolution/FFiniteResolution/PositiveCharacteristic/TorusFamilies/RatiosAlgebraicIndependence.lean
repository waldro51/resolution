module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords

@[expose] public section

section SubalgebraResidueSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_C {c : K} (hc : c ∈ z) : HasCoeffsIn (z : Set K) (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact z.zero_mem

theorem hasCoeffsIn_one : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) := by
  rw [← map_one (C (σ := σ) (R := K))]
  exact hasCoeffsIn_C z z.one_mem

theorem hasCoeffsIn_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : HasCoeffsIn (z : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one z
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul z ih hF

theorem hasCoeffsIn_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∏ i ∈ s, F i) :=
  Finset.prod_induction _ (fun G => HasCoeffsIn (z : Set K) G) (fun _ _ ha hb => hasCoeffsIn_mul z ha hb) (hasCoeffsIn_one z) hF

theorem hasCoeffsIn_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    HasCoeffsIn (z : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => hF i hi d

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K)

theorem isUnitIn_iff_isUnit (x : z) : IsUnitIn z (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hi⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ h0
  · intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    have hy' : (x : K) * (y : K) = 1 := by simpa using congrArg Subtype.val hy
    have h0 : (x : K) ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at hy'
      exact zero_ne_one hy'
    refine ⟨x.2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hy']
    exact y.2

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (z : Subalgebra k K) {σ : Type}

noncomputable def liftCoeffsOrZero (F : MvPowerSeries σ K) : MvPowerSeries σ z :=
  fun d => by classical exact if h : coeff d F ∈ z then ⟨_, h⟩ else 0

theorem coeff_liftCoeffsOrZero (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (liftCoeffsOrZero z F) = ⟨coeff d F, h⟩ := by
  classical
  show (liftCoeffsOrZero z F) d = _
  unfold liftCoeffsOrZero
  rw [dif_pos h]

theorem coe_coeff_eq_coeff_map_val (P : MvPowerSeries σ z) (d : σ →₀ ℕ) :
    ((coeff d P : z) : K) = coeff d (map z.val.toRingHom P) := by
  rw [coeff_map]
  rfl

theorem map_liftCoeffsOrZero {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : map z.val.toRingHom (liftCoeffsOrZero z F) = F := by
  ext d
  rw [← coe_coeff_eq_coeff_map_val, coeff_liftCoeffsOrZero z F d (hF d)]

theorem map_subtype_injective {P Q : MvPowerSeries σ z} (h : map z.val.toRingHom P = map z.val.toRingHom Q) : P = Q := by
  ext d
  rw [coe_coeff_eq_coeff_map_val, coe_coeff_eq_coeff_map_val, h]

theorem liftCoeffsOrZero_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    liftCoeffsOrZero z (F * G) = liftCoeffsOrZero z F * liftCoeffsOrZero z G := by
  apply map_subtype_injective
  rw [map_mul, map_liftCoeffsOrZero z hF, map_liftCoeffsOrZero z hG, map_liftCoeffsOrZero z (hasCoeffsIn_mul z hF hG)]

theorem liftCoeffsOrZero_C {c : K} (hc : c ∈ z) : liftCoeffsOrZero z (C c : MvPowerSeries σ K) = C (⟨c, hc⟩ : z) := by
  apply map_subtype_injective
  rw [map_liftCoeffsOrZero z (hasCoeffsIn_C z hc), map_C]
  rfl

theorem liftCoeffsOrZero_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : liftCoeffsOrZero z (F ^ n) = liftCoeffsOrZero z F ^ n := by
  apply map_subtype_injective
  rw [map_pow, map_liftCoeffsOrZero z hF, map_liftCoeffsOrZero z (hasCoeffsIn_pow z hF n)]

theorem liftCoeffsOrZero_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftCoeffsOrZero z (∏ i ∈ s, F i) = ∏ i ∈ s, liftCoeffsOrZero z (F i) := by
  apply map_subtype_injective
  rw [map_prod, map_liftCoeffsOrZero z (hasCoeffsIn_prod z s F hF)]
  exact Finset.prod_congr rfl fun i hi => (map_liftCoeffsOrZero z (hF i hi)).symm

theorem liftCoeffsOrZero_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    liftCoeffsOrZero z (∑ i ∈ s, F i) = ∑ i ∈ s, liftCoeffsOrZero z (F i) := by
  apply map_subtype_injective
  rw [map_sum, map_liftCoeffsOrZero z (hasCoeffsIn_sum z s F hF)]
  exact Finset.sum_congr rfl fun i hi => (map_liftCoeffsOrZero z (hF i hi)).symm

variable [IsLocalRing z]

noncomputable def residueSeries (F : MvPowerSeries σ K) : MvPowerSeries σ (IsLocalRing.ResidueField z) :=
  map (IsLocalRing.residue z) (liftCoeffsOrZero z F)

theorem coeff_residueSeries (F : MvPowerSeries σ K) (d : σ →₀ ℕ) (h : coeff d F ∈ z) :
    coeff d (residueSeries z F) = IsLocalRing.residue z ⟨coeff d F, h⟩ := by
  unfold residueSeries
  rw [coeff_map, coeff_liftCoeffsOrZero z F d h]

theorem residueSeries_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    residueSeries z (F * G) = residueSeries z F * residueSeries z G := by
  unfold residueSeries
  rw [liftCoeffsOrZero_mul z hF hG, map_mul]

theorem residueSeries_C {c : K} (hc : c ∈ z) : residueSeries z (C c : MvPowerSeries σ K) = C (IsLocalRing.residue z ⟨c, hc⟩) := by
  unfold residueSeries
  rw [liftCoeffsOrZero_C z hc, map_C]

theorem residueSeries_pow {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (n : ℕ) : residueSeries z (F ^ n) = residueSeries z F ^ n := by
  unfold residueSeries
  rw [liftCoeffsOrZero_pow z hF, map_pow]

theorem residueSeries_prod {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    residueSeries z (∏ i ∈ s, F i) = ∏ i ∈ s, residueSeries z (F i) := by
  unfold residueSeries
  rw [liftCoeffsOrZero_prod z s F hF, map_prod]

theorem residueSeries_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (hF : ∀ i ∈ s, HasCoeffsIn (z : Set K) (F i)) :
    residueSeries z (∑ i ∈ s, F i) = ∑ i ∈ s, residueSeries z (F i) := by
  unfold residueSeries
  rw [liftCoeffsOrZero_sum z s F hF, map_sum]

theorem isUnitIn_iff_residue_ne_zero (x : z) : IsUnitIn z (x : K) ↔ IsLocalRing.residue z x ≠ 0 := by
  rw [isUnitIn_iff_isUnit, ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]

theorem hasUnitCoeff_iff_residueSeries_ne_zero {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : HasUnitCoeff z F ↔ residueSeries z F ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h0
    have := congrArg (coeff d) h0
    rw [coeff_residueSeries z F d (hF d), map_zero] at this
    exact ((isUnitIn_iff_residue_ne_zero z ⟨_, hF d⟩).mp hd) this
  · intro h
    by_contra hn
    apply h
    ext d
    rw [coeff_residueSeries z F d (hF d), map_zero]
    by_contra h'
    exact hn ⟨d, (isUnitIn_iff_residue_ne_zero z ⟨_, hF d⟩).mpr h'⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence

end SubalgebraResidueSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {κ : Type u} [Field κ]

def IsAlgebraicallyIndependentEval {L : Type*} [CommRing L] (φ : κ →+* L) {t : ℕ} (x : Fin t → L) : Prop :=
  ∀ q : MvPolynomial (Fin t) κ, q ≠ 0 → MvPolynomial.eval₂ φ x q ≠ 0

theorem zpow_finset_sum_of_ne_zero {L : Type*} [Field L] {a : L} (ha : a ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ j ∈ s, f j) = ∏ j ∈ s, a ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ ha, ih]

theorem isAlgebraicallyIndependentEval_laurentMonomials {L : Type*} [Field L] (φ : κ →+* L) {N t : ℕ} (x : Fin N → L) (hx : IsAlgebraicallyIndependentEval φ x)
    (k : Fin t → Fin N → ℤ) (hk : Function.Injective (fun β : Fin t →₀ ℕ => fun i => ∑ j, (β j : ℤ) * k j i)) :
    IsAlgebraicallyIndependentEval φ (fun j => ∏ i, x i ^ k j i) := by
  classical
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hx (MvPolynomial.X i) (MvPolynomial.X_ne_zero i) (by simp [h])
  intro q hq h0
  set s : (Fin t →₀ ℕ) → Fin N → ℤ := fun β i => ∑ j, (β j : ℤ) * k j i with hs
  set M : ℤ := ∑ β ∈ q.support, ∑ i, |s β i| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hM : ∀ β ∈ q.support, ∀ i, 0 ≤ M + s β i := by
    intro β hβ i
    have h1 : |s β i| ≤ ∑ i, |s β i| :=
      Finset.single_le_sum (f := fun i => |s β i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |s β i| ≤ M :=
      Finset.single_le_sum (f := fun β => ∑ i, |s β i|)
        (fun β _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hβ
    have h3 := neg_abs_le (s β i)
    linarith
  set E : (Fin t →₀ ℕ) → (Fin N →₀ ℕ) :=
    fun β => Finsupp.equivFunOnFinite.symm (fun i => (M + s β i).toNat) with hE
  have hEi : ∀ β ∈ q.support, ∀ i, ((E β i : ℕ) : ℤ) = M + s β i := by
    intro β hβ i
    simp only [hE, Finsupp.coe_equivFunOnFinite_symm]
    exact Int.toNat_of_nonneg (hM β hβ i)
  have hEinj : ∀ β ∈ q.support, ∀ β' ∈ q.support, E β = E β' → β = β' := by
    intro β hβ β' hβ' h
    apply hk
    funext i
    have : ((E β i : ℕ) : ℤ) = ((E β' i : ℕ) : ℤ) := by rw [h]
    rw [hEi β hβ i, hEi β' hβ' i] at this
    show s β i = s β' i
    linarith
  set Q : MvPolynomial (Fin N) κ := ∑ β ∈ q.support, MvPolynomial.monomial (E β) (q.coeff β) with hQdef
  have hQ : Q ≠ 0 := by
    obtain ⟨β₀, hβ₀⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.mp hq)
    intro hQ0
    have := congrArg (AddMonoidAlgebra.coeff · (E β₀)) hQ0
    rw [hQdef, MvPolynomial.coeff_sum, Finset.sum_eq_single β₀] at this
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at this
      exact (MvPolynomial.mem_support_iff.mp hβ₀) this
    · intro b hb hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h; exact hne (hEinj b hb β₀ hβ₀ h)
    · intro h; exact absurd hβ₀ h
  apply hx Q hQ
  have heval : MvPolynomial.eval₂ φ x Q =
      (∏ i, x i) ^ M.toNat * MvPolynomial.eval₂ φ (fun j => ∏ i, x i ^ k j i) q := by
    rw [hQdef, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq' φ _ q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rw [mul_left_comm]
    congr 1
    have l1 : ∀ i, x i ^ (E β i) = x i ^ (M + s β i) := by
      intro i; rw [← hEi β hβ i, zpow_natCast]
    have l2 : (∏ i, x i) ^ M.toNat = ∏ i, x i ^ M := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg hM0]
    have l3 : ∏ j, (∏ i, x i ^ k j i) ^ β j = ∏ i, x i ^ s β i := by
      simp_rw [← Finset.prod_pow]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hs]; simp only
      rw [zpow_finset_sum_of_ne_zero (hx0 i)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [l2, l3, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [l1, zpow_add₀ (hx0 i)]
  rw [heval, h0, mul_zero]

end

section
variable {κ : Type u} [Field κ] {σ : Type}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ κ) := NoZeroDivisors.to_isDomain _

def RatiosAlgebraicallyIndependent {t : ℕ} (A B : Fin t → MvPowerSeries σ κ) : Prop :=
  (∀ i, B i ≠ 0) ∧ ∀ (D : ℕ) (q : MvPolynomial (Fin t) κ), q ≠ 0 → (∀ i, q.degreeOf i ≤ D) → homogenizedSum q D A B ≠ 0

variable (σ κ) in
noncomputable abbrev toFractionRing : MvPowerSeries σ κ →+* FractionRing (MvPowerSeries σ κ) := algebraMap _ _

theorem toFractionRing_ne_zero {P : MvPowerSeries σ κ} (h : P ≠ 0) : toFractionRing κ σ P ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ)))).mpr h

theorem toFractionRing_homogenizedSum {t : ℕ} (q : MvPolynomial (Fin t) κ) (D : ℕ) (hq : ∀ i, q.degreeOf i ≤ D)
    (A B : Fin t → MvPowerSeries σ κ) (hB : ∀ i, B i ≠ 0) :
    toFractionRing κ σ (homogenizedSum q D A B) = (∏ i, toFractionRing κ σ (B i)) ^ D *
      MvPolynomial.eval₂ ((toFractionRing κ σ).comp (C (σ := σ) (R := κ))) (fun i => toFractionRing κ σ (A i) / toFractionRing κ σ (B i)) q := by
  classical
  unfold homogenizedSum
  rw [MvPolynomial.eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hαi : ∀ i, α i ≤ D := fun i => (MvPolynomial.degreeOf_le_iff.mp (hq i)) α hα
  rw [map_mul, map_prod, RingHom.comp_apply, mul_left_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_pow, div_pow]
  have hb := toFractionRing_ne_zero (hB i)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (hαi i)
  rw [hc, Nat.add_sub_cancel_left, pow_add]
  field_simp

theorem ratiosAlgebraicallyIndependent_iff {t : ℕ} (A B : Fin t → MvPowerSeries σ κ) :
    RatiosAlgebraicallyIndependent A B ↔ (∀ i, B i ≠ 0) ∧
      IsAlgebraicallyIndependentEval ((toFractionRing κ σ).comp (C (σ := σ) (R := κ))) (fun i => toFractionRing κ σ (A i) / toFractionRing κ σ (B i)) := by
  constructor
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun q hq he => ?_⟩
    have hd : ∀ i, q.degreeOf i ≤ q.totalDegree := fun i => MvPolynomial.degreeOf_le_totalDegree q i
    apply h q.totalDegree q hq hd
    apply IsFractionRing.injective (MvPowerSeries σ κ) (FractionRing (MvPowerSeries σ κ))
    rw [toFractionRing_homogenizedSum q _ hd A B hB, he, mul_zero, map_zero]
  · rintro ⟨hB, h⟩
    refine ⟨hB, fun D q hq hd h0 => ?_⟩
    have := toFractionRing_homogenizedSum q D hd A B hB
    rw [h0, map_zero] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => toFractionRing_ne_zero (hB i)) h1
    · exact h q hq h1

theorem ratiosAlgebraicallyIndependent_of_mul_eq_mul {t : ℕ} {A B F G : Fin t → MvPowerSeries σ κ} (h : RatiosAlgebraicallyIndependent A B) (hG : ∀ i, G i ≠ 0)
    (hFG : ∀ i, F i * B i = G i * A i) : RatiosAlgebraicallyIndependent F G := by
  rw [ratiosAlgebraicallyIndependent_iff] at h ⊢
  refine ⟨hG, ?_⟩
  have e : (fun i => toFractionRing κ σ (F i) / toFractionRing κ σ (G i)) = (fun i => toFractionRing κ σ (A i) / toFractionRing κ σ (B i)) := by
    funext i
    rw [div_eq_div_iff (toFractionRing_ne_zero (hG i)) (toFractionRing_ne_zero (h.1 i)), ← map_mul, ← map_mul, hFG i, mul_comm]
  rw [e]; exact h.2

noncomputable def laurentMonomialNum {N t : ℕ} (A B : Fin N → MvPowerSeries σ κ) (k : Fin t → Fin N → ℤ) (j : Fin t) :
    MvPowerSeries σ κ := ∏ i, A i ^ (k j i).toNat * B i ^ (-k j i).toNat
noncomputable def laurentMonomialDen {N t : ℕ} (A B : Fin N → MvPowerSeries σ κ) (k : Fin t → Fin N → ℤ) (j : Fin t) :
    MvPowerSeries σ κ := ∏ i, B i ^ (k j i).toNat * A i ^ (-k j i).toNat

theorem laurentMonomialNum_div_laurentMonomialDen {N t : ℕ} {A B : Fin N → MvPowerSeries σ κ} (hA : ∀ i, A i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (k : Fin t → Fin N → ℤ) (j : Fin t) :
    toFractionRing κ σ (laurentMonomialNum A B k j) / toFractionRing κ σ (laurentMonomialDen A B k j) = ∏ i, (toFractionRing κ σ (A i) / toFractionRing κ σ (B i)) ^ k j i := by
  unfold laurentMonomialNum laurentMonomialDen
  rw [map_prod, map_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have ha := toFractionRing_ne_zero (hA i)
  have hb := toFractionRing_ne_zero (hB i)
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (k j i)]
  rw [zpow_sub₀ (div_ne_zero ha hb), zpow_natCast, zpow_natCast, map_mul, map_mul, map_pow, map_pow,
    map_pow, map_pow, div_pow, div_pow]
  field_simp

theorem ratiosAlgebraicallyIndependent_laurentMonomial {N t : ℕ} {A B : Fin N → MvPowerSeries σ κ} (h : RatiosAlgebraicallyIndependent A B) (k : Fin t → Fin N → ℤ)
    (hk : Function.Injective (fun β : Fin t →₀ ℕ => fun i => ∑ j, (β j : ℤ) * k j i)) :
    RatiosAlgebraicallyIndependent (laurentMonomialNum A B k) (laurentMonomialDen A B k) := by
  rw [ratiosAlgebraicallyIndependent_iff] at h ⊢
  obtain ⟨hB, hAI⟩ := h
  have hA : ∀ i, A i ≠ 0 := by
    intro i h0
    apply hAI (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simp [h0]
  refine ⟨fun j => ?_, ?_⟩
  · unfold laurentMonomialDen
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ (hB i)) (pow_ne_zero _ (hA i))
  · have e : (fun j => toFractionRing κ σ (laurentMonomialNum A B k j) / toFractionRing κ σ (laurentMonomialDen A B k j)) =
        fun j => ∏ i, (toFractionRing κ σ (A i) / toFractionRing κ σ (B i)) ^ k j i :=
      funext fun j => laurentMonomialNum_div_laurentMonomialDen hA hB k j
    rw [e]
    exact isAlgebraicallyIndependentEval_laurentMonomials _ _ hAI k hk

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResiduePolynomialIndependence
