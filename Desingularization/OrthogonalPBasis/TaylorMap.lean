module

public import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

section PthPowerExpansion

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n : ℕ} {R : Type u} [CommRing R]

def CoeffEqBelowPow (p N : ℕ) (f g : MvPowerSeries (Fin n) R) : Prop :=
  ∀ I : Fin n →₀ ℕ, (∀ s, I s < p ^ N) → coeff I f = coeff I g

variable {p : ℕ}

lemma CoeffEqBelowPow.refl (N : ℕ) (f : MvPowerSeries (Fin n) R) : CoeffEqBelowPow p N f f := fun _ _ => rfl
lemma CoeffEqBelowPow.symm {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) : CoeffEqBelowPow p N g f :=
  fun I hI => (h I hI).symm
lemma CoeffEqBelowPow.trans {N : ℕ} {f g k : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (h' : CoeffEqBelowPow p N g k) :
    CoeffEqBelowPow p N f k := fun I hI => (h I hI).trans (h' I hI)
lemma CoeffEqBelowPow.mono {N M : ℕ} (hp : 0 < p) (hMN : M ≤ N) {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) :
    CoeffEqBelowPow p M f g := fun I hI => h I fun s => lt_of_lt_of_le (hI s) (Nat.pow_le_pow_right hp hMN)
lemma CoeffEqBelowPow.add {N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (h' : CoeffEqBelowPow p N f' g') :
    CoeffEqBelowPow p N (f + f') (g + g') := fun I hI => by simp only [map_add, h I hI, h' I hI]
lemma CoeffEqBelowPow.sum {N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, CoeffEqBelowPow p N (f i) (g i)) : CoeffEqBelowPow p N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun I hI => by
  simp only [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi I hI
lemma CoeffEqBelowPow.mul {N : ℕ} {f g f' g' : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (h' : CoeffEqBelowPow p N f' g') :
    CoeffEqBelowPow p N (f * f') (g * g') := fun I hI => by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : ∀ s, x.1 s < p ^ N := fun s => lt_of_le_of_lt (by rw [← hx]; simp) (hI s)
  have h2 : ∀ s, x.2 s < p ^ N := fun s => lt_of_le_of_lt (by rw [← hx]; simp) (hI s)
  rw [h x.1 h1, h' x.2 h2]
lemma CoeffEqBelowPow.prod {N : ℕ} {ι : Type*} (s : Finset ι) {f g : ι → MvPowerSeries (Fin n) R}
    (h : ∀ i ∈ s, CoeffEqBelowPow p N (f i) (g i)) : CoeffEqBelowPow p N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffEqBelowPow.refl N 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma CoeffEqBelowPow.pow {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) (k : ℕ) :
    CoeffEqBelowPow p N (f ^ k) (g ^ k) := by
  simpa using CoeffEqBelowPow.prod (Finset.range k) (f := fun _ => f) (g := fun _ => g) (fun _ _ => h)

lemma coeffEqBelowPow_zero_iff {f g : MvPowerSeries (Fin n) R} :
    CoeffEqBelowPow p 0 f g ↔ constantCoeff f = constantCoeff g := by
  constructor
  · intro h
    have := h 0 (fun s => by simp)
    simpa using this
  · intro h I hI
    have : I = 0 := by ext s; have := hI s; simp at this; simp [this]
    subst this; simpa using h

lemma eq_of_coeffEqBelowPow (hp : 1 < p) {f g : MvPowerSeries (Fin n) R} (h : ∀ N, CoeffEqBelowPow p N f g) : f = g := by
  ext I
  refine h (∑ s, I s) I fun s => lt_of_le_of_lt ?_ (Nat.lt_pow_self hp)
  exact Finset.single_le_sum (f := fun s => I s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

end

section
variable {n : ℕ} {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

instance instCharPMvPowerSeries : CharP (MvPowerSeries (Fin n) R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries (Fin n) R))
    (fun a b h => by simpa using congrArg (coeff 0) h) p

lemma coeff_mul_eq_zero_of_le {r s : MvPowerSeries (Fin n) R} {I : Fin n →₀ ℕ}
    (hr : ∀ J ≤ I, coeff J r = 0) : coeff I (r * s) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hr x.1 (by rw [← hx]; exact le_self_add), zero_mul]

lemma coeffEqBelowPow_succ_pow_zero {N : ℕ} {h : MvPowerSeries (Fin n) R} (hh : CoeffEqBelowPow p N h 0) :
    CoeffEqBelowPow p (N + 1) (h ^ p) 0 := by
  classical
  intro I hI
  have hp := (Fact.out : p.Prime)
  set P : MvPowerSeries (Fin n) R := ∑ J ∈ Finset.Iic I, monomial J (coeff J h) with hP
  have hr : ∀ J ≤ I, coeff J (h - P) = 0 := by
    intro J hJ
    rw [map_sub, hP, map_sum, Finset.sum_eq_single J]
    · simp
    · intro K _ hK; rw [coeff_monomial, if_neg (Ne.symm hK)]
    · intro hJ'; exact absurd (Finset.mem_Iic.mpr hJ) hJ'
  have hsplit : h ^ p = P ^ p + (h - P) ^ p := by
    rw [← add_pow_char]; ring
  rw [hsplit, map_add]
  have h2 : coeff I ((h - P) ^ p) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [hk, pow_succ, mul_comm]; exact coeff_mul_eq_zero_of_le hr
  rw [h2, hP, sum_pow_char, map_sum]
  simp only [monomial_pow, coeff_monomial, map_zero, add_zero]
  refine Finset.sum_eq_zero fun J _ => ?_
  split_ifs with hJ
  · have hJ0 : coeff J h = 0 := by
      refine (hh J fun s => ?_).trans (by simp)
      have := hI s
      rw [hJ] at this
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      rw [pow_succ, mul_comm] at this
      exact Nat.lt_of_mul_lt_mul_right this
    rw [hJ0, zero_pow hp.ne_zero]
  · rfl

lemma CoeffEqBelowPow.frobenius {N : ℕ} {f g : MvPowerSeries (Fin n) R} (h : CoeffEqBelowPow p N f g) :
    CoeffEqBelowPow p (N + 1) (f ^ p) (g ^ p) := by
  have h0 : CoeffEqBelowPow p N (f - g) 0 := fun I hI => by rw [map_sub, h I hI]; simp
  have := coeffEqBelowPow_succ_pow_zero h0
  intro I hI
  have := this I hI
  rw [sub_pow_char, map_sub, map_zero, sub_eq_zero] at this
  exact this

end

section
variable {n p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {R : Type*} [CommRing R] [CharP R p]

theorem ringHom_mvPowerSeries_ext (z : Fin n → K)
    (hz : ∀ x : K, ∃ a : (Fin n → Fin p) → K, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p)
    (T T' : K →+* MvPowerSeries (Fin n) R) (h0 : ∀ x, constantCoeff (T x) = constantCoeff (T' x))
    (h1 : ∀ s, T (z s) = T' (z s)) : T = T' := by
  have key : ∀ N x, CoeffEqBelowPow p N (T x) (T' x) := by
    intro N
    induction N with
    | zero => intro x; exact coeffEqBelowPow_zero_iff.mpr (h0 x)
    | succ N ih =>
      intro x
      obtain ⟨a, rfl⟩ := hz x
      simp only [map_sum, map_mul, map_prod, map_pow, h1]
      exact CoeffEqBelowPow.sum _ fun I _ => (CoeffEqBelowPow.refl _ _).mul (ih (a I)).frobenius
  ext x : 1
  exact eq_of_coeffEqBelowPow (Fact.out : p.Prime).one_lt fun N => key N x

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

noncomputable def basisMonomial (z : Fin n → E) (I : Fin n → Fin p) : E := ∏ m, z m ^ (I m : ℕ)

noncomputable def shiftedMonomialSeries (z : Fin n → E) (I : Fin n → Fin p) : MvPowerSeries (Fin n) E :=
  ∏ m, (C (z m) + X m) ^ (I m : ℕ)

lemma prod_pow_mul_prod_pow {M : Type*} [CommMonoid M] (w : Fin n → M) (I J : Fin n → Fin p) :
    (∏ m, w m ^ (I m : ℕ)) * (∏ m, w m ^ (J m : ℕ)) =
      (∏ m, w m ^ (((I m : ℕ) + J m) % p)) * (∏ m, w m ^ (((I m : ℕ) + J m) / p)) ^ p := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.mod_add_div ((I m : ℕ) + J m) p
  linarith [mul_comm p (((I m : ℕ) + J m) / p)]

def addMod (I J : Fin n → Fin p) : Fin n → Fin p :=
  fun m => ⟨((I m : ℕ) + J m) % p, Nat.mod_lt _ hp.out.pos⟩

lemma eq_zero_of_sum_basisMonomial_mul_pow_eq_zero (hu : IsOrthonormalPBasis p z) (a : (Fin n → Fin p) → E) (h0 : ∑ I, basisMonomial z I * a I ^ p = 0) :
    a = 0 := by
  funext J
  have h := (hu.2 a J).1
  simp only [basisMonomial] at h0
  rw [h0, norm_zero] at h
  have : ‖a J‖ ^ p = 0 := le_antisymm h (by positivity)
  exact norm_eq_zero.mp (pow_eq_zero_iff hp.out.ne_zero |>.mp this)

noncomputable def pthPowerExpansion (hu : IsOrthonormalPBasis p z) (x : E) : (Fin n → Fin p) → E := Classical.choose (hu.1 x)

lemma eq_sum_pthPowerExpansion (hu : IsOrthonormalPBasis p z) (x : E) : x = ∑ I, basisMonomial z I * pthPowerExpansion hu x I ^ p :=
  Classical.choose_spec (hu.1 x)

lemma pthPowerExpansion_eq_of_eq_sum (hu : IsOrthonormalPBasis p z) {x : E} (a : (Fin n → Fin p) → E)
    (h : x = ∑ I, basisMonomial z I * a I ^ p) : pthPowerExpansion hu x = a := by
  have := eq_zero_of_sum_basisMonomial_mul_pow_eq_zero hu (pthPowerExpansion hu x - a) (by
    simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← eq_sum_pthPowerExpansion hu x, ← h,
      sub_self])
  exact sub_eq_zero.mp this

lemma norm_pthPowerExpansion_pow_le (hu : IsOrthonormalPBasis p z) (x : E) (I : Fin n → Fin p) : ‖pthPowerExpansion hu x I‖ ^ p ≤ ‖x‖ := by
  have := (hu.2 (pthPowerExpansion hu x) I).1
  have h := eq_sum_pthPowerExpansion hu x
  simp only [basisMonomial] at h
  rwa [← h] at this

lemma pthPowerExpansion_add (hu : IsOrthonormalPBasis p z) (x y : E) : pthPowerExpansion hu (x + y) = pthPowerExpansion hu x + pthPowerExpansion hu y := by
  refine pthPowerExpansion_eq_of_eq_sum hu _ ?_
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib, ← eq_sum_pthPowerExpansion hu]

lemma sum_single_basisMonomial (K : Fin n → Fin p) (c : E) :
    ∑ I, basisMonomial z I * (Pi.single K c : (Fin n → Fin p) → E) I ^ p = basisMonomial z K * c ^ p := by
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI; simp [hI, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

lemma pthPowerExpansion_basisMonomial_mul_pow (hu : IsOrthonormalPBasis p z) (K : Fin n → Fin p) (c : E) :
    pthPowerExpansion hu (basisMonomial z K * c ^ p) = Pi.single K c :=
  pthPowerExpansion_eq_of_eq_sum hu _ (sum_single_basisMonomial K c).symm

noncomputable def truncatedTaylorMap (hu : IsOrthonormalPBasis p z) : ℕ → E → MvPowerSeries (Fin n) E
  | 0, x => C x
  | N + 1, x => ∑ I, shiftedMonomialSeries z I * truncatedTaylorMap hu N (pthPowerExpansion hu x I) ^ p

lemma truncatedTaylorMap_zero_eq_C (hu : IsOrthonormalPBasis p z) (x : E) : truncatedTaylorMap hu 0 x = C x := rfl
lemma truncatedTaylorMap_succ (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) :
    truncatedTaylorMap hu (N + 1) x = ∑ I, shiftedMonomialSeries z I * truncatedTaylorMap hu N (pthPowerExpansion hu x I) ^ p := rfl

lemma truncatedTaylorMap_add (hu : IsOrthonormalPBasis p z) (N : ℕ) (x y : E) :
    truncatedTaylorMap hu N (x + y) = truncatedTaylorMap hu N x + truncatedTaylorMap hu N y := by
  induction N generalizing x y with
  | zero => simp [truncatedTaylorMap_zero_eq_C]
  | succ N ih =>
    simp only [truncatedTaylorMap_succ, pthPowerExpansion_add, Pi.add_apply, ih, add_pow_char, mul_add, Finset.sum_add_distrib]

lemma truncatedTaylorMap_apply_zero (hu : IsOrthonormalPBasis p z) (N : ℕ) : truncatedTaylorMap hu N 0 = 0 := by
  have := truncatedTaylorMap_add hu N 0 0
  simp only [add_zero] at this
  exact left_eq_add.mp this

lemma truncatedTaylorMap_sum (hu : IsOrthonormalPBasis p z) (N : ℕ) {ι : Type*} (s : Finset ι) (x : ι → E) :
    truncatedTaylorMap hu N (∑ i ∈ s, x i) = ∑ i ∈ s, truncatedTaylorMap hu N (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncatedTaylorMap_apply_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, truncatedTaylorMap_add, ih]

lemma truncatedTaylorMap_succ_basisMonomial_mul_pow (hu : IsOrthonormalPBasis p z) (N : ℕ) (K : Fin n → Fin p) (c : E) :
    truncatedTaylorMap hu (N + 1) (basisMonomial z K * c ^ p) = shiftedMonomialSeries z K * truncatedTaylorMap hu N c ^ p := by
  rw [truncatedTaylorMap_succ, pthPowerExpansion_basisMonomial_mul_pow, Finset.sum_eq_single K]
  · simp
  · intro I _ hI; simp [hI, truncatedTaylorMap_apply_zero, zero_pow hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

lemma constantCoeff_truncatedTaylorMap (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : constantCoeff (truncatedTaylorMap hu N x) = x := by
  induction N generalizing x with
  | zero => simp [truncatedTaylorMap_zero_eq_C]
  | succ N ih =>
    rw [truncatedTaylorMap_succ]
    simp only [map_sum, map_mul, map_pow, ih, shiftedMonomialSeries, map_prod, map_add, constantCoeff_C,
      constantCoeff_X, add_zero]
    exact (eq_sum_pthPowerExpansion hu x).symm

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

end PthPowerExpansion

section TruncatedTaylorMap

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

def zeroIndex : Fin n → Fin p := fun _ => ⟨0, hp.out.pos⟩

def singleIndex (m : Fin n) : Fin n → Fin p := fun m' => if m' = m then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

lemma basisMonomial_zeroIndex : basisMonomial z (zeroIndex (p := p)) = 1 := by simp [basisMonomial, zeroIndex]

lemma shiftedMonomialSeries_zeroIndex : shiftedMonomialSeries z (zeroIndex (p := p)) = 1 := by simp [shiftedMonomialSeries, zeroIndex]

lemma basisMonomial_singleIndex (m : Fin n) : basisMonomial z (singleIndex (p := p) m) = z m := by
  unfold basisMonomial singleIndex
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma shiftedMonomialSeries_singleIndex (m : Fin n) : shiftedMonomialSeries z (singleIndex (p := p) m) = C (z m) + X m := by
  unfold shiftedMonomialSeries singleIndex
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma truncatedTaylorMap_one (hu : IsOrthonormalPBasis p z) (N : ℕ) : truncatedTaylorMap hu N 1 = 1 := by
  induction N with
  | zero => simp [truncatedTaylorMap_zero_eq_C]
  | succ N ih =>
    have h1 : (1 : E) = basisMonomial z (zeroIndex (p := p)) * 1 ^ p := by rw [basisMonomial_zeroIndex]; simp
    conv_lhs => rw [h1]
    rw [truncatedTaylorMap_succ_basisMonomial_mul_pow, ih, shiftedMonomialSeries_zeroIndex]; simp

lemma coeffEqBelowPow_truncatedTaylorMap_basis (hu : IsOrthonormalPBasis p z) (N : ℕ) (m : Fin n) : CoeffEqBelowPow p N (truncatedTaylorMap hu N (z m)) (C (z m) + X m) := by
  cases N with
  | zero =>
    rw [coeffEqBelowPow_zero_iff, constantCoeff_truncatedTaylorMap]; simp
  | succ N =>
    have h1 : z m = basisMonomial z (singleIndex (p := p) m) * 1 ^ p := by rw [basisMonomial_singleIndex]; simp
    conv_lhs => rw [h1]
    rw [truncatedTaylorMap_succ_basisMonomial_mul_pow, truncatedTaylorMap_one, shiftedMonomialSeries_singleIndex]; simp only [one_pow, mul_one]
    exact CoeffEqBelowPow.refl _ _

lemma coeffEqBelowPow_truncatedTaylorMap_succ (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : CoeffEqBelowPow p N (truncatedTaylorMap hu (N + 1) x) (truncatedTaylorMap hu N x) := by
  induction N generalizing x with
  | zero => rw [coeffEqBelowPow_zero_iff, constantCoeff_truncatedTaylorMap, constantCoeff_truncatedTaylorMap]
  | succ N ih =>
    rw [truncatedTaylorMap_succ hu (N + 1), truncatedTaylorMap_succ hu N]
    exact CoeffEqBelowPow.sum _ fun I _ => (CoeffEqBelowPow.refl _ _).mul (ih _).frobenius

lemma coeffEqBelowPow_truncatedTaylorMap_of_le (hu : IsOrthonormalPBasis p z) {M N : ℕ} (h : M ≤ N) (x : E) :
    CoeffEqBelowPow p M (truncatedTaylorMap hu N x) (truncatedTaylorMap hu M x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact CoeffEqBelowPow.refl _ _
  | succ k ih =>
    exact ((coeffEqBelowPow_truncatedTaylorMap_succ hu (M + k) x).mono hp.out.pos (by omega)).trans (ih (by omega))

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

lemma coeffEqBelowPow_truncatedTaylorMap_mul (hu : IsOrthonormalPBasis p z) (N : ℕ) :
    ∀ x y : E, CoeffEqBelowPow p N (truncatedTaylorMap hu N (x * y)) (truncatedTaylorMap hu N x * truncatedTaylorMap hu N y) := by
  induction N with
  | zero =>
    intro x y
    rw [coeffEqBelowPow_zero_iff, map_mul, constantCoeff_truncatedTaylorMap, constantCoeff_truncatedTaylorMap, constantCoeff_truncatedTaylorMap]
  | succ N ih =>
    have hprod : ∀ {ι : Type} (s : Finset ι) (w : ι → E),
        CoeffEqBelowPow p N (truncatedTaylorMap hu N (∏ m ∈ s, w m)) (∏ m ∈ s, truncatedTaylorMap hu N (w m)) := by
      intro ι s w
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.prod_empty, truncatedTaylorMap_one]; exact CoeffEqBelowPow.refl _ _
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (ih _ _).trans ((CoeffEqBelowPow.refl _ _).mul ihs)
    have hpow : ∀ (w : E) (k : ℕ), CoeffEqBelowPow p N (truncatedTaylorMap hu N (w ^ k)) (truncatedTaylorMap hu N w ^ k) := by
      intro w k
      simpa using hprod (Finset.range k) (fun _ => w)
    have hW : ∀ Q : Fin n → ℕ, CoeffEqBelowPow p N (truncatedTaylorMap hu N (∏ m, z m ^ Q m))
        (∏ m, (C (z m) + X m) ^ Q m) := fun Q =>
      (hprod Finset.univ _).trans (CoeffEqBelowPow.prod _ fun m _ => (hpow _ _).trans ((coeffEqBelowPow_truncatedTaylorMap_basis hu N m).pow _))
    intro x y
    have ex_xy : x * y = ∑ I, ∑ J, basisMonomial z (addMod I J) *
        ((∏ m, z m ^ (((I m : ℕ) + J m) / p)) * (pthPowerExpansion hu x I * pthPowerExpansion hu y J)) ^ p := by
      conv_lhs => rw [eq_sum_pthPowerExpansion hu x, eq_sum_pthPowerExpansion hu y]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      have h := prod_pow_mul_prod_pow z I J
      rw [show basisMonomial z I * pthPowerExpansion hu x I ^ p * (basisMonomial z J * pthPowerExpansion hu y J ^ p) =
        (basisMonomial z I * basisMonomial z J) * (pthPowerExpansion hu x I * pthPowerExpansion hu y J) ^ p by ring]
      unfold basisMonomial
      rw [h, mul_pow, mul_pow]
      simp only [addMod]
      ring
    rw [ex_xy]
    simp only [truncatedTaylorMap_sum, truncatedTaylorMap_succ_basisMonomial_mul_pow]
    rw [truncatedTaylorMap_succ hu N x, truncatedTaylorMap_succ hu N y, Finset.sum_mul_sum]
    refine CoeffEqBelowPow.sum _ fun I _ => CoeffEqBelowPow.sum _ fun J _ => ?_
    have hS : shiftedMonomialSeries z I * shiftedMonomialSeries z J = shiftedMonomialSeries z (addMod I J) *
        (∏ m, (C (z m) + X m) ^ (((I m : ℕ) + J m) / p)) ^ p := by
      unfold shiftedMonomialSeries; rw [prod_pow_mul_prod_pow]; rfl
    rw [show shiftedMonomialSeries z I * truncatedTaylorMap hu N (pthPowerExpansion hu x I) ^ p * (shiftedMonomialSeries z J * truncatedTaylorMap hu N (pthPowerExpansion hu y J) ^ p) =
      (shiftedMonomialSeries z I * shiftedMonomialSeries z J) * (truncatedTaylorMap hu N (pthPowerExpansion hu x I) * truncatedTaylorMap hu N (pthPowerExpansion hu y J)) ^ p by ring,
      hS, mul_assoc, ← mul_pow]
    exact (CoeffEqBelowPow.refl _ _).mul (CoeffEqBelowPow.frobenius ((ih _ _).trans ((hW _).mul (ih _ _))))

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}
  [IsUltrametricDist E]

def IsCoeffBounded (c : ℝ) (f : MvPowerSeries (Fin n) E) : Prop := ∀ I, ‖coeff I f‖ ≤ c

lemma IsCoeffBounded.mul {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {f g : MvPowerSeries (Fin n) E} (hf : IsCoeffBounded c f)
    (hg : IsCoeffBounded d g) : IsCoeffBounded (c * d) (f * g) := fun I => by
  classical
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun x _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hc

lemma IsCoeffBounded.sum {c : ℝ} (hc : 0 ≤ c) {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (h : ∀ i ∈ s, IsCoeffBounded c (f i)) : IsCoeffBounded c (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i hi => h i hi I

lemma isCoeffBounded_one : IsCoeffBounded 1 (1 : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma IsCoeffBounded.pow {c : ℝ} (hc : 0 ≤ c) {f : MvPowerSeries (Fin n) E} (hf : IsCoeffBounded c f) (k : ℕ) :
    IsCoeffBounded (c ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using isCoeffBounded_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul (pow_nonneg hc k) hc hf

lemma isCoeffBounded_C_add_X {m : Fin n} (hz : ‖z m‖ ≤ 1) : IsCoeffBounded 1 (C (z m) + X m : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hz]

lemma isCoeffBounded_shiftedMonomialSeries (hz : ∀ m, ‖z m‖ ≤ 1) (I : Fin n → Fin p) : IsCoeffBounded 1 (shiftedMonomialSeries z I) := by
  unfold shiftedMonomialSeries
  classical
  have : ∀ s : Finset (Fin n), IsCoeffBounded 1 (∏ m ∈ s, (C (z m) + X m) ^ (I m : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isCoeffBounded_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      simpa using ((isCoeffBounded_C_add_X (hz a)).pow zero_le_one (I a : ℕ)).mul (by simp) zero_le_one ih
  exact this _

lemma norm_basis_le_one (hu : IsOrthonormalPBasis p z) (m : Fin n) : ‖z m‖ ≤ 1 := (hu.2 (fun _ => 0) zeroIndex).2 m

lemma isCoeffBounded_truncatedTaylorMap (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : IsCoeffBounded ‖x‖ (truncatedTaylorMap hu N x) := by
  induction N generalizing x with
  | zero =>
    intro I; classical
    rw [truncatedTaylorMap_zero_eq_C, coeff_C]; split_ifs <;> simp
  | succ N ih =>
    rw [truncatedTaylorMap_succ]
    refine IsCoeffBounded.sum (norm_nonneg _) _ fun I _ => ?_
    have h := (isCoeffBounded_shiftedMonomialSeries (norm_basis_le_one hu) I).mul zero_le_one (by positivity)
      ((ih (pthPowerExpansion hu x I)).pow (norm_nonneg _) p)
    exact fun J => (h J).trans (by rw [one_mul]; exact norm_pthPowerExpansion_pow_le hu x I)

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

end TruncatedTaylorMap

section TaylorMap

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

noncomputable def taylorMapToFun (hu : IsOrthonormalPBasis p z) (x : E) : MvPowerSeries (Fin n) E :=
  fun I => coeff I (truncatedTaylorMap hu (∑ s, I s) x)

lemma coeffEqBelowPow_taylorMapToFun (hu : IsOrthonormalPBasis p z) (N : ℕ) (x : E) : CoeffEqBelowPow p N (taylorMapToFun hu x) (truncatedTaylorMap hu N x) := by
  intro I hI
  rw [coeff_apply]
  show coeff I (truncatedTaylorMap hu (∑ s, I s) x) = _
  have hI2 : ∀ s, I s < p ^ (∑ s, I s) := fun s => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun s => I s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    (Nat.lt_pow_self hp.out.one_lt)
  have hIM : ∀ s, I s < p ^ (min N (∑ s, I s)) := fun s => by
    rcases le_total N (∑ s, I s) with h | h
    · rw [min_eq_left h]; exact hI s
    · rw [min_eq_right h]; exact hI2 s
  rw [coeffEqBelowPow_truncatedTaylorMap_of_le hu (min_le_right _ _) x I hIM, coeffEqBelowPow_truncatedTaylorMap_of_le hu (min_le_left _ _) x I hIM]

noncomputable def taylorMap (hu : IsOrthonormalPBasis p z) : E →+* MvPowerSeries (Fin n) E where
  toFun := taylorMapToFun hu
  map_one' := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N 1).trans (by rw [truncatedTaylorMap_one]; exact CoeffEqBelowPow.refl _ _)
  map_mul' x y := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N (x * y)).trans ((coeffEqBelowPow_truncatedTaylorMap_mul hu N x y).trans
      ((coeffEqBelowPow_taylorMapToFun hu N x).mul (coeffEqBelowPow_taylorMapToFun hu N y)).symm)
  map_zero' := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N 0).trans (by rw [truncatedTaylorMap_apply_zero]; exact CoeffEqBelowPow.refl _ _)
  map_add' x y := eq_of_coeffEqBelowPow hp.out.one_lt fun N =>
    (coeffEqBelowPow_taylorMapToFun hu N (x + y)).trans (by
      rw [truncatedTaylorMap_add]; exact ((coeffEqBelowPow_taylorMapToFun hu N x).add (coeffEqBelowPow_taylorMapToFun hu N y)).symm)

lemma taylorMap_apply (hu : IsOrthonormalPBasis p z) (x : E) : taylorMap hu x = taylorMapToFun hu x := rfl

lemma constantCoeff_taylorMap (hu : IsOrthonormalPBasis p z) (x : E) : constantCoeff (taylorMap hu x) = x := by
  have := coeffEqBelowPow_zero_iff.mp (coeffEqBelowPow_taylorMapToFun hu 0 x)
  rw [taylorMap_apply, this, constantCoeff_truncatedTaylorMap]

lemma taylorMap_basis (hu : IsOrthonormalPBasis p z) (m : Fin n) : taylorMap hu (z m) = C (z m) + X m :=
  eq_of_coeffEqBelowPow hp.out.one_lt fun N => (coeffEqBelowPow_taylorMapToFun hu N (z m)).trans (coeffEqBelowPow_truncatedTaylorMap_basis hu N m)

lemma norm_coeff_taylorMap_le [IsUltrametricDist E] (hu : IsOrthonormalPBasis p z) (x : E) (I : Fin n →₀ ℕ) :
    ‖coeff I (taylorMap hu x)‖ ≤ ‖x‖ := by
  rw [taylorMap_apply, coeff_apply]
  exact isCoeffBounded_truncatedTaylorMap hu _ x I

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

namespace Desingularization.PowerSeriesHomomorphisms

theorem ringHom_mvPowerSeries_ext {n p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {R : Type*} [CommRing R]
    [CharP R p] (z : Fin n → K)
    (hz : ∀ x : K, ∃ a : (Fin n → Fin p) → K, x = ∑ I, (∏ m, z m ^ (I m : ℕ)) * a I ^ p)
    (T T' : K →+* MvPowerSeries (Fin n) R) (h0 : ∀ x, constantCoeff (T x) = constantCoeff (T' x))
    (h1 : ∀ s, T (z s) = T' (z s)) : T = T' :=
  Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.ringHom_mvPowerSeries_ext z hz T T' h0 h1

end Desingularization.PowerSeriesHomomorphisms

end TaylorMap
