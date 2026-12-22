module

public import Desingularization.OrthogonalPBasis.TaylorMap
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Desingularization.CompleteValuedFields.SupNormMul
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion

@[expose] public section

section PthPowerCombination

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p]

def IsPthPowerCombination (u : Fin n → E) (x : E) : Prop := ∃ a : (Fin n → Fin p) → E, x = ∑ I, basisMonomial u I * a I ^ p

lemma isPthPowerCombination_add {u : Fin n → E} {x y : E} (hx : IsPthPowerCombination (p := p) u x) (hy : IsPthPowerCombination (p := p) u y) :
    IsPthPowerCombination (p := p) u (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]⟩

lemma isPthPowerCombination_neg {u : Fin n → E} {x : E} (hx : IsPthPowerCombination (p := p) u x) : IsPthPowerCombination (p := p) u (-x) := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨-a, ?_⟩
  have : ∀ c : E, (-c) ^ p = -c ^ p := fun c => by
    rw [show -c = 0 - c by ring, sub_pow_char, zero_pow hp.out.ne_zero]; ring
  simp only [Pi.neg_apply, this, mul_neg, Finset.sum_neg_distrib]

lemma isPthPowerCombination_basisMonomial_mul_pow (u : Fin n → E) (K : Fin n → Fin p) (c : E) : IsPthPowerCombination (p := p) u (basisMonomial u K * c ^ p) :=
  ⟨Pi.single K c, (sum_single_basisMonomial K c).symm⟩

lemma isPthPowerCombination_zero (u : Fin n → E) : IsPthPowerCombination (p := p) u 0 := ⟨0, by simp [zero_pow hp.out.ne_zero]⟩

lemma isPthPowerCombination_sum (u : Fin n → E) {ι : Type*} (s : Finset ι) (x : ι → E)
    (h : ∀ i ∈ s, IsPthPowerCombination (p := p) u (x i)) : IsPthPowerCombination (p := p) u (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPthPowerCombination_zero u
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPthPowerCombination_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isPthPowerCombination_mul {u : Fin n → E} {x y : E} (hx : IsPthPowerCombination (p := p) u x) (hy : IsPthPowerCombination (p := p) u y) :
    IsPthPowerCombination (p := p) u (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine isPthPowerCombination_sum u _ _ fun I _ => isPthPowerCombination_sum u _ _ fun J _ => ?_
  have h := prod_pow_mul_prod_pow u I J
  rw [show basisMonomial u I * a I ^ p * (basisMonomial u J * b J ^ p) = (basisMonomial u I * basisMonomial u J) * (a I * b J) ^ p by ring]
  unfold basisMonomial
  rw [h, mul_assoc, ← mul_pow]
  exact isPthPowerCombination_basisMonomial_mul_pow u (addMod I J) _

def pthPowerCombinationSubring (u : Fin n → E) : Subring E where
  carrier := {x | IsPthPowerCombination (p := p) u x}
  mul_mem' := isPthPowerCombination_mul
  one_mem' := ⟨Pi.single zeroIndex 1, by rw [sum_single_basisMonomial, basisMonomial_zeroIndex]; simp⟩
  add_mem' := isPthPowerCombination_add
  zero_mem' := isPthPowerCombination_zero u
  neg_mem' := isPthPowerCombination_neg

lemma pow_mem_pthPowerCombinationSubring (u : Fin n → E) (c : E) : c ^ p ∈ pthPowerCombinationSubring (p := p) u := by
  have := isPthPowerCombination_basisMonomial_mul_pow (p := p) u zeroIndex c
  rwa [basisMonomial_zeroIndex, one_mul] at this

lemma apply_mem_pthPowerCombinationSubring (u : Fin n → E) (m : Fin n) : u m ∈ pthPowerCombinationSubring (p := p) u := by
  have := isPthPowerCombination_basisMonomial_mul_pow (p := p) u (singleIndex m) 1
  rwa [basisMonomial_singleIndex, one_pow, mul_one] at this

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]

lemma norm_add_pow_le {r : ℝ} {w w' : E} (h : ‖w‖ ^ p ≤ r) (h' : ‖w'‖ ^ p ≤ r) : ‖w + w'‖ ^ p ≤ r := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max w w') p).trans ?_
  rcases le_total ‖w‖ ‖w'‖ with h1 | h1
  · rw [max_eq_right h1]; exact h'
  · rw [max_eq_left h1]; exact h

lemma norm_sum_pow_le {r : ℝ} (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) (w : ι → E)
    (h : ∀ i ∈ s, ‖w i‖ ^ p ≤ r) : ‖∑ i ∈ s, w i‖ ^ p ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zero_pow hp.out.ne_zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_pow_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_mul_pow_le {r : ℝ} {c w : E} (hc : ‖c‖ ≤ 1) (h : ‖w‖ ^ p ≤ r) : ‖c * w‖ ^ p ≤ r := by
  rw [norm_mul, mul_pow]
  exact le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hc)) h

lemma natCast_pow_char_eq_self (k : ℕ) : (k : E) ^ p = k := by
  have := map_natCast (frobenius E p) k
  rwa [frobenius_def] at this

noncomputable def binomialChangeOfBasisCoeff (y : Fin n → E) (I T : Fin n → Fin p) : E :=
  ∏ m, ((Nat.choose (I m) (T m) : E) * y m ^ ((I m : ℕ) - T m))

lemma add_pow_char_pow_eq_sum (a b : E) (k : ℕ) (hk : k < p) :
    (a + b ^ p) ^ k = ∑ t : Fin p, a ^ (t : ℕ) * ((Nat.choose k t : E) * b ^ (k - t)) ^ p := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun t => a ^ t * ((Nat.choose k t : E) * b ^ (k - t)) ^ p) p]
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : k + 1 ≤ p))]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow, natCast_pow_char_eq_self, ← pow_mul, ← pow_mul, mul_comm (k - t) p]; ring
  · intro t _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp [zero_pow hp.out.ne_zero]

lemma basisMonomial_add_pow_eq_sum (e y : Fin n → E) (I : Fin n → Fin p) :
    basisMonomial (fun m => e m + y m ^ p) I = ∑ T, basisMonomial e T * (binomialChangeOfBasisCoeff y I T) ^ p := by
  unfold basisMonomial binomialChangeOfBasisCoeff
  simp only [fun m => add_pow_char_pow_eq_sum (e m) (y m) (I m) (I m).2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow]

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p]

lemma binomialChangeOfBasisCoeff_self (y : Fin n → E) (J : Fin n → Fin p) : binomialChangeOfBasisCoeff y J J = 1 := by simp [binomialChangeOfBasisCoeff]

lemma norm_binomialChangeOfBasisCoeff_le_one (y : Fin n → E) (hy : ∀ m, ‖y m‖ ≤ 1) (I J : Fin n → Fin p) : ‖binomialChangeOfBasisCoeff y I J‖ ≤ 1 := by
  unfold binomialChangeOfBasisCoeff
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun m _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one E _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hy m))

lemma le_of_binomialChangeOfBasisCoeff_ne_zero {y : Fin n → E} {I J : Fin n → Fin p} (h : binomialChangeOfBasisCoeff y I J ≠ 0) (m : Fin n) :
    (J m : ℕ) ≤ I m := by
  by_contra hlt
  apply h
  unfold binomialChangeOfBasisCoeff
  refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem isOrthonormalPBasis_add_pow (e y : Fin n → E) (he : IsOrthonormalPBasis p e) (hy : ∀ m, ‖y m‖ ≤ 1) :
    IsOrthonormalPBasis p (fun m => e m + y m ^ p) := by
  set u : Fin n → E := fun m => e m + y m ^ p with hu
  have he1 : ∀ m, ‖e m‖ ≤ 1 := norm_basis_le_one he
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · have hmem : ∀ m, e m ∈ pthPowerCombinationSubring (p := p) u := fun m => by
      have : e m = u m - y m ^ p := by simp [hu]
      rw [this]; exact sub_mem (apply_mem_pthPowerCombinationSubring u m) (pow_mem_pthPowerCombinationSubring u _)
    obtain ⟨a, ha⟩ := he.1 x
    have : x ∈ pthPowerCombinationSubring (p := p) u := by
      rw [ha]
      refine Subring.sum_mem _ fun I _ => Subring.mul_mem _ ?_ (pow_mem_pthPowerCombinationSubring u _)
      exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hmem m) _
    exact this
  · set x := ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p with hx
    set b : (Fin n → Fin p) → E := fun T => ∑ I, binomialChangeOfBasisCoeff y I T * a I with hb
    have hxb : x = ∑ T, (∏ m, e m ^ (T m : ℕ)) * b T ^ p := by
      rw [hx]
      have := fun I => basisMonomial_add_pow_eq_sum (p := p) e y I
      simp only [basisMonomial] at this
      simp only [hu, this, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [hb, sum_pow_char, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [mul_pow]; ring
    have hbT : ∀ T, ‖b T‖ ^ p ≤ ‖x‖ := fun T => by
      have := (he.2 b T).1; rwa [← hxb] at this
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
    have key : ∀ k, ∀ J : Fin n → Fin p, n * p - ∑ m, (J m : ℕ) = k → ‖a J‖ ^ p ≤ ‖x‖ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro J hJ
        have hsplit : a J = b J - ∑ I ∈ Finset.univ.erase J, binomialChangeOfBasisCoeff y I J * a I := by
          rw [hb]; simp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J), binomialChangeOfBasisCoeff_self, one_mul]; ring
        rw [hsplit, sub_eq_add_neg]
        refine norm_add_pow_le (hbT J) ?_
        rw [norm_neg]
        refine norm_sum_pow_le hx0 _ _ fun I hI => ?_
        by_cases hc : binomialChangeOfBasisCoeff y I J = 0
        · rw [hc, zero_mul, norm_zero, zero_pow hp.out.ne_zero]; exact hx0
        refine norm_mul_pow_le (norm_binomialChangeOfBasisCoeff_le_one y hy I J) ?_
        have hle := le_of_binomialChangeOfBasisCoeff_ne_zero hc
        have hne : I ≠ J := Finset.ne_of_mem_erase hI
        have hlt : ∑ m, (J m : ℕ) < ∑ m, (I m : ℕ) := by
          obtain ⟨m0, hm0⟩ : ∃ m, I m ≠ J m := by
            by_contra h; push Not at h; exact hne (funext h)
          refine Finset.sum_lt_sum (fun m _ => hle m) ⟨m0, Finset.mem_univ _, ?_⟩
          exact lt_of_le_of_ne (hle m0) (fun h => hm0 (Fin.ext h.symm))
        have hbound : ∑ m, (I m : ℕ) ≤ n * p := by
          calc ∑ m, (I m : ℕ) ≤ ∑ _m : Fin n, p := Finset.sum_le_sum fun m _ => (I m).2.le
            _ = n * p := by simp
        exact ih _ (by omega) I rfl
    exact key _ J rfl
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (he1 m) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy m)))

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

end PthPowerCombination

section ResidueClassPthRoot

open MvPowerSeries

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {n p : ℕ} [hp : Fact p.Prime]

noncomputable def finsuppOfResidues (R : Fin n → Fin p) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (R m : ℕ)

def multiIndexMod (K : Fin n →₀ ℕ) : Fin n → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def multiIndexDiv (p : ℕ) (K : Fin n →₀ ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p

@[simp] lemma finsuppOfResidues_apply (R : Fin n → Fin p) (m : Fin n) : finsuppOfResidues R m = R m := by simp [finsuppOfResidues]
@[simp] lemma multiIndexDiv_apply (K : Fin n →₀ ℕ) (m : Fin n) : multiIndexDiv p K m = K m / p := by simp [multiIndexDiv]

lemma mod_eq_iff_le_and_dvd_sub {k r : ℕ} (hr : r < p) :
    k % p = r ↔ r ≤ k ∧ p ∣ k - r := by
  constructor
  · intro h
    have := Nat.div_add_mod k p
    refine ⟨h ▸ Nat.mod_le k p, ⟨k / p, by omega⟩⟩
  · rintro ⟨h1, t, ht⟩
    have : k = p * t + r := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma smul_multiIndexDiv_add_multiIndexMod (K : Fin n →₀ ℕ) : p • multiIndexDiv p K + finsuppOfResidues (multiIndexMod (p := p) K) = K := by
  ext m; simp [multiIndexMod, Nat.div_add_mod]

lemma multiIndexMod_smul_add (I : Fin n →₀ ℕ) (R : Fin n → Fin p) : multiIndexMod (p := p) (p • I + finsuppOfResidues R) = R := by
  funext m; ext; simp [multiIndexMod, Nat.mod_eq_of_lt (R m).2]

lemma multiIndexDiv_smul_add (I : Fin n →₀ ℕ) (R : Fin n → Fin p) : multiIndexDiv p (p • I + finsuppOfResidues R) = I := by
  ext m
  simp only [multiIndexDiv_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsuppOfResidues_apply]
  rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (R m).2, add_zero]

lemma prod_X_pow_eq_monomial {Ω : Type u} [CommRing Ω] (R : Fin n → Fin p) :
    (∏ m, (X m : MvPowerSeries (Fin n) Ω) ^ (R m : ℕ)) = monomial (finsuppOfResidues R) 1 := by
  classical
  simp_rw [X_pow_eq]
  have : ∀ s : Finset (Fin n), ∏ m ∈ s, (monomial (Finsupp.single m (R m : ℕ)) (1 : Ω)) =
      monomial (∑ m ∈ s, Finsupp.single m (R m : ℕ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
  rw [this]
  congr 1
  rw [finsuppOfResidues, Finsupp.equivFunOnFinite_symm_eq_sum]

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [CommRing Ω] [CharP Ω p]

lemma coeff_pow_char (g : MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (g ^ p) = if ∀ m, p ∣ K m then (coeff (multiIndexDiv p K) g) ^ p else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← map_frobenius_expand p hp0, coeff_map]
  split_ifs with h
  · have hK : K = p • multiIndexDiv p K := by
      ext m; simp only [Finsupp.smul_apply, multiIndexDiv_apply, smul_eq_mul]; exact (Nat.mul_div_cancel' (h m)).symm
    rw [hK, coeff_expand_smul, ← hK, frobenius_def]
  · push Not at h
    obtain ⟨m, hm⟩ := h
    rw [coeff_expand_of_not_dvd p hp0 g hm, map_zero]

lemma coeff_monomial_mul_pow (R : Fin n → Fin p) (g : MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (monomial (finsuppOfResidues R) 1 * g ^ p) =
      if multiIndexMod (p := p) K = R then (coeff (multiIndexDiv p K) g) ^ p else 0 := by
  rw [coeff_monomial_mul]
  by_cases hK : multiIndexMod (p := p) K = R
  · have hle : finsuppOfResidues R ≤ K := fun m => by
      have := congrFun hK m; simp only [multiIndexMod, Fin.ext_iff] at this
      simp only [finsuppOfResidues_apply]; rw [← this]; exact Nat.mod_le _ _
    rw [if_pos hle, if_pos hK, one_mul, coeff_pow_char, if_pos]
    · rw [show multiIndexDiv p (K - finsuppOfResidues R) = multiIndexDiv p K from ?_]
      ext m
      have := congrFun hK m; simp only [multiIndexMod, Fin.ext_iff] at this
      simp only [multiIndexDiv_apply, Finsupp.tsub_apply, finsuppOfResidues_apply]
      rw [← this]
      have h2 := Nat.div_add_mod (K m) p
      rw [show K m - K m % p = p * (K m / p) by omega, Nat.mul_div_cancel_left _ hp.out.pos]
    · intro m
      have := congrFun hK m; simp only [multiIndexMod, Fin.ext_iff] at this
      simp only [Finsupp.tsub_apply, finsuppOfResidues_apply]
      exact ((mod_eq_iff_le_and_dvd_sub (R m).2).mp this).2
  · rw [if_neg hK]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char, if_neg]
      intro hdiv
      apply hK
      funext m; ext
      simp only [multiIndexMod]
      exact (mod_eq_iff_le_and_dvd_sub (R m).2).mpr ⟨by simpa using hle m, by simpa using hdiv m⟩
    · rfl

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CharP Ω p]

noncomputable def pthRoot [IsAlgClosed Ω] (w : Ω) : Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)

lemma pthRoot_pow [IsAlgClosed Ω] (w : Ω) : pthRoot (p := p) w ^ p = w :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq w hp.out.pos)

lemma norm_pthRoot_le [IsAlgClosed Ω] (w : Ω) : ‖pthRoot (p := p) w‖ ≤ max 1 ‖w‖ := by
  by_contra h
  push Not at h
  have h1 : 1 < ‖pthRoot (p := p) w‖ := lt_of_le_of_lt (le_max_left _ _) h
  have : ‖pthRoot (p := p) w‖ ≤ ‖w‖ := by
    conv_rhs => rw [← pthRoot_pow (p := p) w]
    rw [norm_pow]
    exact le_self_pow₀ h1.le hp.out.ne_zero
  exact absurd (lt_of_le_of_lt (le_max_right _ _) h) (not_lt.mpr this)

noncomputable def residueClassPthRoot [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) (R : Fin n → Fin p) :
    MvPowerSeries (Fin n) Ω :=
  fun I => pthRoot (p := p) (coeff (p • I + finsuppOfResidues R) f)

lemma coeff_residueClassPthRoot [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) (R : Fin n → Fin p) (I : Fin n →₀ ℕ) :
    coeff I (residueClassPthRoot f R) = pthRoot (p := p) (coeff (p • I + finsuppOfResidues R) f) := by
  rw [coeff_apply]; rfl

lemma coeff_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (K : Fin n →₀ ℕ) :
    coeff K (∑ R, monomial (finsuppOfResidues R) 1 * g R ^ p) = (coeff (multiIndexDiv p K) (g (multiIndexMod (p := p) K))) ^ p := by
  rw [map_sum]
  simp_rw [coeff_monomial_mul_pow]
  rw [Finset.sum_ite_eq]; simp

lemma eq_sum_monomial_mul_residueClassPthRoot_pow [IsAlgClosed Ω] (f : MvPowerSeries (Fin n) Ω) :
    f = ∑ R : Fin n → Fin p, monomial (finsuppOfResidues R) 1 * residueClassPthRoot f R ^ p := by
  ext K
  rw [coeff_sum_monomial_mul_pow, coeff_residueClassPthRoot, pthRoot_pow (p := p), smul_multiIndexDiv_add_multiIndexMod]

lemma hasBoundedCoeffs_residueClassPthRoot [IsAlgClosed Ω] {f : MvPowerSeries (Fin n) Ω} (hf : HasBoundedCoeffs f) (R : Fin n → Fin p) :
    HasBoundedCoeffs (residueClassPthRoot f R) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨max 1 C, fun I => by
    rw [coeff_residueClassPthRoot]
    exact (norm_pthRoot_le _).trans (max_le_max le_rfl (hC _))⟩

lemma hasBoundedCoeffs_monomial (K : Fin n →₀ ℕ) : HasBoundedCoeffs (monomial K (1 : Ω)) := by
  classical
  exact ⟨1, fun I => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ R, HasBoundedCoeffs (g R)) :
    HasBoundedCoeffs (∑ R, monomial (finsuppOfResidues R) 1 * g R ^ p) :=
  hasBoundedCoeffs_sum _ _ fun R _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (hasBoundedCoeffs_pow (hg R) p)

lemma supNorm_pow_le_supNorm_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ R, HasBoundedCoeffs (g R))
    (J : Fin n → Fin p) : supNorm (g J) ^ p ≤ supNorm (∑ R, monomial (finsuppOfResidues R) 1 * g R ^ p) := by
  rw [← supNorm_pow (hg J)]
  refine supNorm_le (supNorm_nonneg _) fun L => ?_
  rw [coeff_pow_char]
  split_ifs
  · have := norm_coeff_le_supNorm (hasBoundedCoeffs_sum_monomial_mul_pow g hg) (p • multiIndexDiv p L + finsuppOfResidues J)
    rw [coeff_sum_monomial_mul_pow, multiIndexMod_smul_add, multiIndexDiv_smul_add] at this
    exact this
  · simpa using supNorm_nonneg _

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

end ResidueClassPthRoot

section BoundedSeriesFractionField

open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (n : ℕ) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]

def boundedSeriesSubring : Subring (MvPowerSeries (Fin n) Ω) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := hasBoundedCoeffs_mul
  one_mem' := hasBoundedCoeffs_one
  add_mem' := hasBoundedCoeffs_add
  zero_mem' := hasBoundedCoeffs_zero
  neg_mem' := hasBoundedCoeffs_neg

noncomputable def supNormValuation : Valuation (boundedSeriesSubring n Ω) ℝ≥0 where
  toFun f := (⟨supNorm (f : MvPowerSeries (Fin n) Ω), supNorm_nonneg _⟩ : ℝ≥0)
  map_zero' := NNReal.eq (by
    show supNorm ((0 : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) = 0; simp [supNorm_zero])
  map_one' := NNReal.eq (by
    show supNorm ((1 : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) = 1; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    show supNorm ((f * g : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) =
      supNorm (f : MvPowerSeries (Fin n) Ω) * supNorm (g : MvPowerSeries (Fin n) Ω)
    simp only [Subring.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_max, NNReal.coe_mk, Subring.coe_add]
    exact supNorm_add_le f.2 g.2

lemma coe_supNormValuation (f : boundedSeriesSubring n Ω) : (supNormValuation n Ω f : ℝ) = supNorm (f : MvPowerSeries (Fin n) Ω) := rfl

lemma nonZeroDivisors_le_primeCompl_supp_supNormValuation : nonZeroDivisors (boundedSeriesSubring n Ω) ≤ (supNormValuation n Ω).supp.primeCompl := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  show s ∉ (supNormValuation n Ω).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hs0
  have h2 : supNorm (s : MvPowerSeries (Fin n) Ω) = 0 := by
    rw [← coe_supNormValuation, h]; rfl
  exact Subtype.ext (eq_zero_of_supNorm_eq_zero s.2 h2)

abbrev BoundedSeriesFractionRing := FractionRing (boundedSeriesSubring n Ω)

noncomputable def fractionSupNormValuation : Valuation (BoundedSeriesFractionRing n Ω) ℝ≥0 := (supNormValuation n Ω).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_supNormValuation n Ω) (BoundedSeriesFractionRing n Ω)

noncomputable def supNormAbsoluteValue : AbsoluteValue (BoundedSeriesFractionRing n Ω) ℝ where
  toFun x := (fractionSupNormValuation n Ω x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr ((fractionSupNormValuation n Ω).map_add x y)).trans (by
    rw [NNReal.coe_max]; exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

abbrev BoundedSeriesNormedFractionField := WithAbs (supNormAbsoluteValue n Ω)

lemma norm_eq_fractionSupNormValuation (x : BoundedSeriesNormedFractionField n Ω) : ‖x‖ = (fractionSupNormValuation n Ω (WithAbs.ofAbs x) : ℝ) := rfl

instance instIsUltrametricDistBoundedSeriesNormedFractionField : IsUltrametricDist (BoundedSeriesNormedFractionField n Ω) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_eq_fractionSupNormValuation, norm_eq_fractionSupNormValuation, norm_eq_fractionSupNormValuation, WithAbs.ofAbs_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionSupNormValuation n Ω).map_add _ _

noncomputable def boundedSeriesToNormedFractionField : boundedSeriesSubring n Ω →+* BoundedSeriesNormedFractionField n Ω :=
  (WithAbs.equiv (supNormAbsoluteValue n Ω)).symm.toRingHom.comp (algebraMap (boundedSeriesSubring n Ω) (BoundedSeriesFractionRing n Ω))

lemma norm_boundedSeriesToNormedFractionField (f : boundedSeriesSubring n Ω) : ‖boundedSeriesToNormedFractionField n Ω f‖ = supNorm (f : MvPowerSeries (Fin n) Ω) := by
  rw [norm_eq_fractionSupNormValuation]
  show (fractionSupNormValuation n Ω (algebraMap _ _ f) : ℝ) = _
  rw [fractionSupNormValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CharP Ω p]

noncomputable def boundedSeriesC : Ω →+* boundedSeriesSubring n Ω :=
  (C : Ω →+* MvPowerSeries (Fin n) Ω).codRestrict (boundedSeriesSubring n Ω) (fun a => hasBoundedCoeffs_C a)

instance instCharPBoundedSeriesNormedFractionField : CharP (BoundedSeriesNormedFractionField n Ω) p :=
  charP_of_injective_ringHom ((boundedSeriesToNormedFractionField n Ω).comp (boundedSeriesC (n := n))).injective p

noncomputable def boundedSeriesX (m : Fin n) : boundedSeriesSubring n Ω := ⟨X m, hasBoundedCoeffs_X m⟩

noncomputable def boundedSeriesMonomial (R : Fin n → Fin p) : boundedSeriesSubring n Ω := ⟨monomial (finsuppOfResidues R) 1, hasBoundedCoeffs_monomial _⟩

lemma prod_boundedSeriesX_pow (R : Fin n → Fin p) : ∏ m, boundedSeriesX (Ω := Ω) m ^ (R m : ℕ) = boundedSeriesMonomial R := by
  apply Subtype.ext
  show _ = (monomial (finsuppOfResidues R) 1 : MvPowerSeries (Fin n) Ω)
  rw [← prod_X_pow_eq_monomial R]
  simp only [SubmonoidClass.coe_finset_prod, SubmonoidClass.coe_pow, boundedSeriesX]

lemma prod_boundedSeriesToNormedFractionField_X_pow (R : Fin n → Fin p) :
    (∏ m, boundedSeriesToNormedFractionField n Ω (boundedSeriesX m) ^ (R m : ℕ)) = boundedSeriesToNormedFractionField n Ω (boundedSeriesMonomial R) := by
  rw [← prod_boundedSeriesX_pow, map_prod]; simp [map_pow]

lemma boundedSeriesToNormedFractionField_ne_zero {b : boundedSeriesSubring n Ω} (hb : b ≠ 0) : boundedSeriesToNormedFractionField n Ω b ≠ 0 := by
  intro h
  have := norm_boundedSeriesToNormedFractionField n Ω b
  rw [h, norm_zero] at this
  exact hb (Subtype.ext (eq_zero_of_supNorm_eq_zero b.2 this.symm))

lemma coe_sum_boundedSeriesMonomial_mul_pow (c : (Fin n → Fin p) → boundedSeriesSubring n Ω) :
    ((∑ R, boundedSeriesMonomial R * c R ^ p : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) =
      ∑ R, monomial (finsuppOfResidues R) 1 * (c R : MvPowerSeries (Fin n) Ω) ^ p := by
  simp [boundedSeriesMonomial]

theorem isOrthonormalPBasis_boundedSeriesX [IsAlgClosed Ω] : IsOrthonormalPBasis p (fun m => boundedSeriesToNormedFractionField n Ω (boundedSeriesX m)) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := boundedSeriesSubring n Ω) (WithAbs.ofAbs x)
    have hb0 : boundedSeriesToNormedFractionField n Ω b ≠ 0 := boundedSeriesToNormedFractionField_ne_zero (nonZeroDivisors.ne_zero hb)
    have hx : x = boundedSeriesToNormedFractionField n Ω a / boundedSeriesToNormedFractionField n Ω b := by
      rw [← WithAbs.toAbs_ofAbs (supNormAbsoluteValue n Ω) x, ← hab]; rfl
    set c : boundedSeriesSubring n Ω := a * b ^ (p - 1) with hc
    set G : (Fin n → Fin p) → boundedSeriesSubring n Ω := fun R => ⟨residueClassPthRoot (c : MvPowerSeries (Fin n) Ω) R,
      hasBoundedCoeffs_residueClassPthRoot c.2 R⟩ with hG
    have hdec : c = ∑ R, boundedSeriesMonomial R * G R ^ p := by
      apply Subtype.ext
      rw [coe_sum_boundedSeriesMonomial_mul_pow]
      exact eq_sum_monomial_mul_residueClassPthRoot_pow (c : MvPowerSeries (Fin n) Ω)
    refine ⟨fun R => boundedSeriesToNormedFractionField n Ω (G R) / boundedSeriesToNormedFractionField n Ω b, ?_⟩
    have hp1 : p = (p - 1) + 1 := by have := hp.out.pos; omega
    have e1 : boundedSeriesToNormedFractionField n Ω a / boundedSeriesToNormedFractionField n Ω b = boundedSeriesToNormedFractionField n Ω c / boundedSeriesToNormedFractionField n Ω b ^ p := by
      rw [hc, map_mul, map_pow]
      have hbp : boundedSeriesToNormedFractionField n Ω b ^ p = boundedSeriesToNormedFractionField n Ω b ^ (p - 1) * boundedSeriesToNormedFractionField n Ω b := by rw [← pow_succ, ← hp1]
      rw [hbp]
      field_simp
    rw [hx, e1, hdec, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [prod_boundedSeriesToNormedFractionField_X_pow, map_mul, map_pow, div_pow, mul_div_assoc]
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (boundedSeriesSubring n Ω)) (fun R => WithAbs.ofAbs (a R))
    choose c hc using hb
    have hb0 : boundedSeriesToNormedFractionField n Ω (b : boundedSeriesSubring n Ω) ≠ 0 := boundedSeriesToNormedFractionField_ne_zero (nonZeroDivisors.ne_zero b.2)
    have hca : ∀ R, boundedSeriesToNormedFractionField n Ω (c R) = boundedSeriesToNormedFractionField n Ω b * a R := fun R => by
      show WithAbs.toAbs _ (algebraMap _ _ (c R)) = _
      rw [hc R, Algebra.smul_def]; rfl
    have hnb : 0 < ‖boundedSeriesToNormedFractionField n Ω (b : boundedSeriesSubring n Ω)‖ := norm_pos_iff.mpr hb0
    have key : ‖boundedSeriesToNormedFractionField n Ω b‖ ^ p * ‖∑ R, (∏ m, boundedSeriesToNormedFractionField n Ω (boundedSeriesX m) ^ (R m : ℕ)) * a R ^ p‖ =
        supNorm (∑ R, monomial (finsuppOfResidues R) 1 * (c R : MvPowerSeries (Fin n) Ω) ^ p) := by
      rw [← coe_sum_boundedSeriesMonomial_mul_pow, ← norm_boundedSeriesToNormedFractionField, ← norm_pow, ← norm_mul, Finset.mul_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [prod_boundedSeriesToNormedFractionField_X_pow, map_mul, map_pow, hca, mul_pow]; ring
    have h2 := supNorm_pow_le_supNorm_sum_monomial_mul_pow (fun R => (c R : MvPowerSeries (Fin n) Ω)) (fun R => (c R).2) J
    rw [← key, ← norm_boundedSeriesToNormedFractionField, hca, norm_mul, mul_pow] at h2
    exact le_of_mul_le_mul_left h2 (pow_pos hnb p)
  · rw [norm_boundedSeriesToNormedFractionField]; simp [boundedSeriesX, supNorm_X]

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

end BoundedSeriesFractionField

open scoped Topology
open Filter

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis)
open UniformSpace

section
variable {n p : ℕ} [hp : Fact p.Prime] {F : Type u} [NormedField F] [IsUltrametricDist F]

instance instIsUltrametricDistCompletion : IsUltrametricDist (Completion F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    Completion.induction_on₂ x y
      (isClosed_le (by fun_prop) (by fun_prop))
      fun a b => by
        rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
        exact IsUltrametricDist.norm_add_le_max a b

abbrev toCompletion (F : Type u) [NormedField F] : F →+* Completion F := Completion.coeRingHom

lemma norm_toCompletion (x : F) : ‖toCompletion F x‖ = ‖x‖ := Completion.norm_coe x

instance instCharPCompletion [CharP F p] : CharP (Completion F) p :=
  charP_of_injective_ringHom (toCompletion F).injective p

theorem isOrthonormalPBasis_toCompletion [CharP F p] {u : Fin n → F} (hu : IsOrthonormalPBasis p u) :
    IsOrthonormalPBasis p (fun m => toCompletion F (u m)) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · have hx : x ∈ closure (Set.range (toCompletion F)) := Completion.denseRange_coe (α := F) x
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hx
    choose y hy using hs
    have hcs : CauchySeq s := hlim.cauchySeq
    have hcR : ∀ R, CauchySeq fun k => toCompletion F (pthPowerExpansion hu (y k) R) := by
      intro R
      rw [Metric.cauchySeq_iff] at hcs ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcs (ε ^ p) (pow_pos hε p)
      refine ⟨N, fun k hk l hl => ?_⟩
      have h1 := hN k hk l hl
      rw [← hy k, ← hy l, dist_eq_norm, ← map_sub, norm_toCompletion] at h1
      rw [dist_eq_norm, ← map_sub, norm_toCompletion]
      have h2 : ‖pthPowerExpansion hu (y k) R - pthPowerExpansion hu (y l) R‖ ^ p ≤ ‖y k - y l‖ := by
        have := norm_pthPowerExpansion_pow_le hu (y k - y l) R
        have e : pthPowerExpansion hu (y k - y l) = pthPowerExpansion hu (y k) - pthPowerExpansion hu (y l) := by
          refine pthPowerExpansion_eq_of_eq_sum hu _ ?_
          simp only [Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← eq_sum_pthPowerExpansion hu]
        rwa [e] at this
      by_contra h3
      push Not at h3
      have := pow_le_pow_left₀ hε.le h3 p
      linarith
    choose A hA using fun R => cauchySeq_tendsto_of_complete (hcR R)
    refine ⟨A, ?_⟩
    have hlim2 : Tendsto (fun k => ∑ R, (∏ m, toCompletion F (u m) ^ (R m : ℕ)) * toCompletion F (pthPowerExpansion hu (y k) R) ^ p)
        atTop (𝓝 (∑ R, (∏ m, toCompletion F (u m) ^ (R m : ℕ)) * A R ^ p)) :=
      tendsto_finset_sum _ fun R _ => tendsto_const_nhds.mul ((hA R).pow p)
    have heq : (fun k => ∑ R, (∏ m, toCompletion F (u m) ^ (R m : ℕ)) * toCompletion F (pthPowerExpansion hu (y k) R) ^ p) = s := by
      funext k
      rw [← hy k]
      conv_rhs => rw [eq_sum_pthPowerExpansion hu (y k)]
      simp [basisMonomial, map_sum, map_mul, map_prod, map_pow]
    rw [heq] at hlim2
    exact tendsto_nhds_unique hlim hlim2
  · have hd : DenseRange (Pi.map fun (_ : Fin n → Fin p) => (toCompletion F : F → Completion F)) :=
      DenseRange.piMap fun _ => Completion.denseRange_coe
    refine isClosed_property hd (p := fun a : (Fin n → Fin p) → Completion F =>
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, toCompletion F (u m) ^ (I m : ℕ)) * a I ^ p‖) ?_ ?_ a
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · intro b
      simp only [Pi.map_apply]
      have e : (∑ I, (∏ m, toCompletion F (u m) ^ (I m : ℕ)) * toCompletion F (b I) ^ p) =
          toCompletion F (∑ I, (∏ m, u m ^ (I m : ℕ)) * b I ^ p) := by
        simp only [map_sum, map_mul, map_prod, map_pow]
      rw [e, norm_toCompletion, norm_toCompletion]
      exact (hu.2 b J).1
  · rw [norm_toCompletion]
    exact norm_basis_le_one hu m

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
