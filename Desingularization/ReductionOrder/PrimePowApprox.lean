module

public import Desingularization.ReductionOrder.QuotientBasisCoordinates
public import Desingularization.ReductionOrder.PowApproxByPullback
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

section CoordinatesMulMatrix

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}
variable {w : Fin j → PolydiscSeries j P} {bas : Fin d → PolydiscSeries j P} (hQ : IsQuotientBasis w bas)
include hQ

lemma hasSubst : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hQ.hw m).2

omit hQ in
lemma subst_one : subst w (1 : PolydiscSeries j P) = 1 := by
  rw [show (1 : PolydiscSeries j P) = C 1 from (map_one C).symm, MvPowerSeries.subst_C, map_one]

omit hQ in
lemma subst_zero : subst w (0 : PolydiscSeries j P) = 0 := by
  rw [show (0 : PolydiscSeries j P) = C 0 from (map_zero C).symm, MvPowerSeries.subst_C, map_zero]

lemma isCoordinates_unique {f : PolydiscSeries j P} {c c' : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) (hc' : IsCoordinates w bas f c') :
    c = c' := by
  have hs := hasSubst hQ
  funext i
  have hb : ∀ i, HasBoundedCoeffs (c i - c' i) := fun i => hasBoundedCoeffs_sub (hc.1 i) (hc'.1 i)
  have h0 : ∑ i', subst w (c i' - c' i') * bas i' = 0 := by
    simp only [subst_sub hs, sub_mul, Finset.sum_sub_distrib]
    rw [← hc.2, ← hc'.2, sub_self]
  have := hQ.hiso _ hb i
  rw [h0, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hb i) (le_antisymm this (supNorm_nonneg _)))

lemma coordinates_eq_of_isCoordinates {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) {c : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) : coordinates w bas f = c :=
  isCoordinates_unique hQ (isCoordinates_coordinates hQ hf) hc

lemma hasBoundedCoeffs_coordinates {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (i : Fin d) : HasBoundedCoeffs (coordinates w bas f i) := (isCoordinates_coordinates hQ hf).1 i

lemma supNorm_coordinates_le {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (i : Fin d) : supNorm (coordinates w bas f i) ≤ supNorm f := by
  have h := isCoordinates_coordinates hQ hf
  have := hQ.hiso _ h.1 i
  rwa [← h.2] at this

omit hQ in
lemma hasBoundedCoeffs_basis_of_isQuotientBasis (hQ : IsQuotientBasis w bas) (t : Fin d) : HasBoundedCoeffs (bas t) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.hbas t)

lemma isCoordinates_basis_single (t : Fin d) : IsCoordinates w bas (bas t) (Pi.single t 1) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = t
    · subst h; rw [Pi.single_eq_same]; exact hasBoundedCoeffs_one
    · rw [Pi.single_eq_of_ne h]; exact hasBoundedCoeffs_zero
  · rw [Finset.sum_eq_single t]
    · rw [Pi.single_eq_same, subst_one, one_mul]
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, subst_zero, zero_mul]
    · simp

lemma isCoordinates_add {f g : PolydiscSeries j P} {c c' : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) (hc' : IsCoordinates w bas g c') :
    IsCoordinates w bas (f + g) (c + c') := by
  have hs := hasSubst hQ
  refine ⟨fun i => hasBoundedCoeffs_add (hc.1 i) (hc'.1 i), ?_⟩
  rw [hc.2, hc'.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, subst_add hs, add_mul]

lemma isCoordinates_subst_mul {f : PolydiscSeries j P} {c : Fin d → PolydiscSeries j P} (hc : IsCoordinates w bas f c) {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) :
    IsCoordinates w bas (subst w g * f) (fun i => g * c i) := by
  have hs := hasSubst hQ
  refine ⟨fun i => hasBoundedCoeffs_mul hg (hc.1 i), ?_⟩
  rw [hc.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPowerSeries.subst_mul hs]; ring

lemma isCoordinates_sum {ι : Type*} (s : Finset ι) {f : ι → PolydiscSeries j P} {c : ι → Fin d → PolydiscSeries j P}
    (h : ∀ a ∈ s, IsCoordinates w bas (f a) (c a)) : IsCoordinates w bas (∑ a ∈ s, f a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ?_, ?_⟩
    · simpa using hasBoundedCoeffs_zero
    · simp [subst_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isCoordinates_add hQ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma isCoordinates_mul_basis_mulMatrix {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (t : Fin d) :
    IsCoordinates w bas (f * bas t) (fun s => mulMatrix w bas f s t) :=
  isCoordinates_coordinates hQ (hasBoundedCoeffs_mul hf (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t))

lemma mulMatrix_mul {f h : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hh : HasBoundedCoeffs h) : mulMatrix w bas (f * h) = mulMatrix w bas f * mulMatrix w bas h := by
  refine Matrix.ext fun s t => ?_
  have hs := hasSubst hQ
  have key : IsCoordinates w bas (f * h * bas t) (fun s => (mulMatrix w bas f * mulMatrix w bas h) s t) := by
    have e : f * h * bas t = ∑ u, subst w (mulMatrix w bas h u t) * (f * bas u) := by
      rw [mul_assoc, (isCoordinates_mul_basis_mulMatrix hQ hh t).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [e]
    have := isCoordinates_sum hQ Finset.univ (fun u _ => isCoordinates_subst_mul hQ (isCoordinates_mul_basis_mulMatrix hQ hf u) (hasBoundedCoeffs_coordinates hQ (hasBoundedCoeffs_mul hh (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) u))
    have e2 : (fun s => (mulMatrix w bas f * mulMatrix w bas h) s t) =
        ∑ u, (fun i => coordinates w bas (h * bas t) u * mulMatrix w bas f i u) := by
      funext s
      rw [Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      show mulMatrix w bas f s u * mulMatrix w bas h u t = mulMatrix w bas h u t * mulMatrix w bas f s u
      ring
    rw [e2]; exact this
  show coordinates w bas (f * h * bas t) s = _
  rw [coordinates_eq_of_isCoordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_mul hf hh) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) key]

lemma mulMatrix_subst {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) : mulMatrix w bas (subst w g) = g • (1 : Matrix (Fin d) (Fin d) (PolydiscSeries j P)) := by
  classical
  refine Matrix.ext fun s t => ?_
  have key := isCoordinates_subst_mul hQ (isCoordinates_basis_single hQ t) hg
  show coordinates w bas (subst w g * bas t) s = _
  rw [coordinates_eq_of_isCoordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_subst hQ.hw hg) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) key]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : s = t
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, if_neg h]

lemma mulMatrix_sub {f h : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hh : HasBoundedCoeffs h) : mulMatrix w bas (f - h) = mulMatrix w bas f - mulMatrix w bas h := by
  refine Matrix.ext fun s t => ?_
  have hs := hasSubst hQ
  have key : IsCoordinates w bas ((f - h) * bas t) (fun s => mulMatrix w bas f s t - mulMatrix w bas h s t) := by
    have e : (f - h) * bas t = f * bas t + (-1 : P) • (h * bas t) := by
      rw [neg_one_smul, sub_mul, sub_eq_add_neg]
    have h2 := isCoordinates_subst_mul hQ (isCoordinates_mul_basis_mulMatrix hQ hh t) (hasBoundedCoeffs_C (-1 : P))
    rw [MvPowerSeries.subst_C] at h2
    have := isCoordinates_add hQ (isCoordinates_mul_basis_mulMatrix hQ hf t) h2
    rw [show (f - h) * bas t = f * bas t + C (-1) * (h * bas t) by
      rw [map_neg, map_one]; ring]
    convert this using 1
    funext s; simp only [Pi.add_apply, map_neg, map_one]; ring
  show coordinates w bas ((f - h) * bas t) s = _
  rw [coordinates_eq_of_isCoordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub hf hh) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) key]
  rfl

lemma relNorm_mul {f h : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hh : HasBoundedCoeffs h) : relNorm w bas (f * h) = relNorm w bas f * relNorm w bas h := by
  unfold relNorm; rw [mulMatrix_mul hQ hf hh, Matrix.det_mul]

lemma relNorm_pow {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (n : ℕ) : relNorm w bas (f ^ n) = relNorm w bas f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← subst_one (w := w)]
    unfold relNorm; rw [mulMatrix_subst hQ hasBoundedCoeffs_one, one_smul, Matrix.det_one, subst_one]
  | succ n ih => rw [pow_succ, relNorm_mul hQ (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma relNorm_subst {g : PolydiscSeries j P} (hg : HasBoundedCoeffs g) : relNorm w bas (subst w g) = g ^ d := by
  unfold relNorm; rw [mulMatrix_subst hQ hg, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

end

end Desingularization.NilpotentDerivations.OrderIdeals

end CoordinatesMulMatrix

section ReductionLineOrder

section LowCoeffsNormLtOne

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma LowCoeffsNormLtOne.of_isCloseCoeffwise {M : ℕ} {x y : PowerSeries P} (hy : LowCoeffsNormLtOne M y) (h : IsCloseCoeffwise x y) : LowCoeffsNormLtOne M x :=
  fun n hn => by
    have e : PowerSeries.coeff n x = PowerSeries.coeff n (x - y) + PowerSeries.coeff n y := by
      rw [map_sub]; ring
    rw [e]
    exact norm_add_lt_one (h n) (hy n hn)

lemma LowCoeffsNormLtOne.add {M : ℕ} {x y : PowerSeries P} (hx : LowCoeffsNormLtOne M x) (hy : LowCoeffsNormLtOne M y) :
    LowCoeffsNormLtOne M (x + y) := fun n hn => by
  rw [map_add]
  exact norm_add_lt_one (hx n hn) (hy n hn)

lemma lowCoeffsNormLtOne_zero (M : ℕ) : LowCoeffsNormLtOne M (0 : PowerSeries P) := fun n _ => by simp

lemma LowCoeffsNormLtOne.sum {M : ℕ} {ι : Type*} (s : Finset ι) {x : ι → PowerSeries P}
    (h : ∀ i ∈ s, LowCoeffsNormLtOne M (x i)) : LowCoeffsNormLtOne M (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowCoeffsNormLtOne_zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma lowCoeffsNormLtOne_mul {M : ℕ} {u s : PowerSeries P} (hu : HasIntegralCoeffs u) (hu0 : ‖PowerSeries.constantCoeff u‖ < 1)
    (hs : HasIntegralCoeffs s) (hsM : LowCoeffsNormLtOne M s) : LowCoeffsNormLtOne (M + 1) (u * s) := fun n hn => by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos x.1 with h0 | h0
  · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    calc ‖PowerSeries.constantCoeff u‖ * ‖PowerSeries.coeff x.2 s‖
        ≤ ‖PowerSeries.constantCoeff u‖ * 1 :=
          mul_le_mul_of_nonneg_left (hs _) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hu0
  · calc ‖PowerSeries.coeff x.1 u‖ * ‖PowerSeries.coeff x.2 s‖
        ≤ 1 * ‖PowerSeries.coeff x.2 s‖ :=
          mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hsM _ (by omega)

lemma reductionOrder_eq_top_of_forall_lowCoeffsNormLtOne {x : PowerSeries P} (h : ∀ M, LowCoeffsNormLtOne M x) : reductionOrder x = ⊤ :=
  reductionOrder_eq_top_iff.2 fun n => h (n + 1) n (by omega)

section
variable {w : Fin j → PolydiscSeries j P} {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ}
variable {p : ℕ} (hq : IsQuotientPolydisc p w) (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1)
include hq hU0 hU hr hc

lemma lineRestriction_subst (hq1 : 1 ≤ q) {g : PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) :
    IsCloseCoeffwise (lineRestriction w U q c (subst w g)) ((subst U g) ^ q) := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr (hasIntegralCoeffs_subst hw hg)
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  have hsw : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2
  have e : subst w (g ^ q) = (subst w g) ^ q := subst_pow hsw g q
  have key : supNorm (subst w (chosenPowApprox w q c (subst w g)) - subst w (g ^ q)) ≤ c := by
    rw [e, ← neg_sub, supNorm_neg]; exact b1
  have := isCloseCoeffwise_subst_of_supNorm_subst_sub_le hq hU0 hU i1 (hasIntegralCoeffs_pow hg q) key hc
  unfold lineRestriction
  rwa [subst_pow hs] at this

lemma lineRestriction_C (hq1 : 1 ≤ q) {a : P} (ha : ‖a‖ ≤ 1) : IsCloseCoeffwise (lineRestriction w U q c (C a)) (C (a ^ q)) := by
  have := lineRestriction_subst hq hU0 hU hr hc hq1 (hasIntegralCoeffs_C (j := j) ha)
  rwa [subst_C (hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq), MvPowerSeries.subst_C, ← map_pow] at this

lemma lineRestriction_zero (hq1 : 1 ≤ q) : IsCloseCoeffwise (lineRestriction w U q c 0) 0 := by
  have := lineRestriction_C hq hU0 hU hr hc hq1 (a := 0) (by simp)
  rwa [map_zero, zero_pow (by omega), map_zero] at this

lemma one_le_norm_constantCoeff_lineRestriction_iff (hq1 : 1 ≤ q) {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    1 ≤ ‖PowerSeries.constantCoeff (lineRestriction w U q c f)‖ ↔ ‖constantCoeff f‖ = 1 := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  have e1 : PowerSeries.constantCoeff (lineRestriction w U q c f) = constantCoeff (chosenPowApprox w q c f) :=
    constantCoeff_subst_of_constantCoeff_eq_zero hU0 _
  rw [e1]
  set x := constantCoeff f ^ q
  set y := constantCoeff (chosenPowApprox w q c f)
  have hxy : ‖x - y‖ < 1 := by
    have hb : HasBoundedCoeffs (f ^ q - subst w (chosenPowApprox w q c f)) :=
      hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hf q)) (hasBoundedCoeffs_subst hw (hasBoundedCoeffs_of_hasIntegralCoeffs i1))
    have := (norm_coeff_le_supNorm hb 0).trans b1
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow,
      constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hw m).2)] at this
    exact lt_of_le_of_lt this hc
  have hy1 : ‖y‖ ≤ 1 := by
    show ‖constantCoeff (chosenPowApprox w q c f)‖ ≤ 1
    rw [← coeff_zero_eq_constantCoeff_apply]; exact i1 0
  have hf1 : ‖constantCoeff f‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0
  constructor
  · intro hy
    by_contra hne
    have hlt : ‖constantCoeff f‖ < 1 := lt_of_le_of_ne hf1 hne
    have hx : ‖x‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
    have hyx : y = x - (x - y) := by ring
    have := norm_add_lt_one hx (show ‖-(x - y)‖ < 1 by rw [norm_neg]; exact hxy)
    rw [← sub_eq_add_neg, ← hyx] at this
    linarith
  · intro h1
    have hx : ‖x‖ = 1 := by rw [norm_pow, h1, one_pow]
    have hyx : y = x - (x - y) := by ring
    rw [hyx, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, hx]; exact hxy.ne'), hx]
    exact le_max_left _ _

lemma lineRestriction_add {k : ℕ} [Fact p.Prime] [CharP P p] (hqk : q = p ^ k) {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f)
    (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) : IsCloseCoeffwise (lineRestriction w U q c (f + h)) (lineRestriction w U q c f + lineRestriction w U q c h) := by
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  have : CharP (PolydiscSeries j P) p := charP_of_injective_algebraMap (algebraMap P (PolydiscSeries j P)).injective p
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr (hasIntegralCoeffs_add hf hh)
  obtain ⟨i2, b2⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  obtain ⟨i3, b3⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hh
  set Z := subst w (chosenPowApprox w q c (f + h))
  set a := subst w (chosenPowApprox w q c f)
  set b := subst w (chosenPowApprox w q c h)
  have iZ := hasIntegralCoeffs_subst hw i1
  have ia := hasIntegralCoeffs_subst hw i2
  have ib := hasIntegralCoeffs_subst hw i3
  have B : ∀ {g : PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → HasBoundedCoeffs g := fun h => hasBoundedCoeffs_of_hasIntegralCoeffs h
  have e : Z - (a + b) = -((f + h) ^ q - Z) + (f ^ q - a) + (h ^ q - b) := by
    rw [hqk, add_pow_char_pow]; ring
  have key : supNorm (Z - (a + b)) ≤ c := by
    rw [e]
    refine (supNorm_add_le ?_ ?_).trans (max_le ((supNorm_add_le ?_ ?_).trans (max_le ?_ b2)) b3)
    · exact hasBoundedCoeffs_add (hasBoundedCoeffs_neg (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_add hf hh) q) iZ)))
        (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow hf q) ia))
    · exact B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow hh q) ib)
    · exact hasBoundedCoeffs_neg (B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow (hasIntegralCoeffs_add hf hh) q) iZ))
    · exact B (hasIntegralCoeffs_sub (hasIntegralCoeffs_pow hf q) ia)
    · rw [supNorm_neg]; exact b1
  have hsw : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2
  have := isCloseCoeffwise_subst_of_supNorm_subst_sub_le hq hU0 hU i1 (hasIntegralCoeffs_add i2 i3) (by rw [subst_add hsw]; exact key) hc
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  unfold lineRestriction
  rwa [subst_add hs] at this

end

end Desingularization.NilpotentDerivations.OrderIdeals

end LowCoeffsNormLtOne

section ReductionLineOrder

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma IsCloseCoeffwise.sum {ι : Type*} (s : Finset ι) {x y : ι → PowerSeries P} (h : ∀ i ∈ s, IsCloseCoeffwise (x i) (y i)) :
    IsCloseCoeffwise (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCloseCoeffwise_refl (0 : PowerSeries P)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) {F : ι → PolydiscSeries j P} (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasIntegralCoeffs_C (j := j) (a := (0 : P)) (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasIntegralCoeffs_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasIntegralCoeffs_divXOfFirstVar {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (divXOfFirstVar m f) := norm_coeff_divXOfFirstVar_le zero_le_one hf

noncomputable def reductionLineOrder (w : Fin j → PolydiscSeries j P) (U : Fin j → PowerSeries P) (q : ℕ) (c : ℝ) (f : PolydiscSeries j P) :
    ℕ∞ := reductionOrder (lineRestriction w U q c f)

section
variable {w : Fin j → PolydiscSeries j P} {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ}
variable {p : ℕ} [Fact p.Prime] [CharP P p] {k : ℕ} (hq : IsQuotientPolydisc p w)
  (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
  (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1) (hqk : q = p ^ k)
include hq hU0 hU hr hc hqk

lemma one_le_q : 1 ≤ q := by
  rw [hqk]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos

lemma lineRestriction_sum {ι : Type*} (s : Finset ι) {F : ι → PolydiscSeries j P} (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F i)) :
    IsCloseCoeffwise (lineRestriction w U q c (∑ i ∈ s, F i)) (∑ i ∈ s, lineRestriction w U q c (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lineRestriction_zero hq hU0 hU hr hc (one_le_q hq hU0 hU hr hc hqk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (F i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (lineRestriction_add hq hU0 hU hr hc hqk h1 (hasIntegralCoeffs_sum s h2)).trans ((isCloseCoeffwise_refl _).add (ih h2))

lemma lineRestriction_decomp {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    IsCloseCoeffwise (lineRestriction w U q c f) (lineRestriction w U q c (C (constantCoeff f)) + ∑ m, lineRestriction w U q c (X m) * lineRestriction w U q c (divXOfFirstVar m f)) := by
  have hf0 : ‖constantCoeff f‖ ≤ 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0
  have hterm : ∀ m ∈ Finset.univ, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m * divXOfFirstVar m f) := fun m _ => hasIntegralCoeffs_mul (hasIntegralCoeffs_X m) (hasIntegralCoeffs_divXOfFirstVar hf m)
  have e := eq_C_add_sum_X_mul_divXOfFirstVar f
  conv_lhs => rw [e]
  refine (lineRestriction_add hq hU0 hU hr hc hqk (hasIntegralCoeffs_C hf0) (hasIntegralCoeffs_sum _ hterm)).trans ((isCloseCoeffwise_refl _).add ?_)
  refine (lineRestriction_sum hq hU0 hU hr hc hqk _ hterm).trans (IsCloseCoeffwise.sum _ fun m _ => ?_)
  exact isCloseCoeffwise_lineRestriction_mul hq hU0 hU hr (hasIntegralCoeffs_X m) (hasIntegralCoeffs_divXOfFirstVar hf m) hc

theorem reductionLineOrder_mul {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) :
    reductionLineOrder w U q c (f * h) = reductionLineOrder w U q c f + reductionLineOrder w U q c h := by
  unfold reductionLineOrder
  rw [reductionOrder_eq_of_isCloseCoeffwise (isCloseCoeffwise_lineRestriction_mul hq hU0 hU hr hf hh hc), reductionOrder_mul (hasIntegralCoeffs_lineRestriction hq hU0 hU hr hf) (hasIntegralCoeffs_lineRestriction hq hU0 hU hr hh)]

theorem min_reductionLineOrder_le_add {f h : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) :
    min (reductionLineOrder w U q c f) (reductionLineOrder w U q c h) ≤ reductionLineOrder w U q c (f + h) := by
  unfold reductionLineOrder
  rw [reductionOrder_eq_of_isCloseCoeffwise (lineRestriction_add hq hU0 hU hr hc hqk hf hh)]
  exact reductionOrder_add _ _

theorem reductionLineOrder_eq_zero_iff {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : reductionLineOrder w U q c f = 0 ↔ ‖constantCoeff f‖ = 1 := by
  unfold reductionLineOrder
  rw [reductionOrder_eq_zero_iff, one_le_norm_constantCoeff_lineRestriction_iff hq hU0 hU hr hc (one_le_q hq hU0 hU hr hc hqk) hf]

theorem reductionLineOrder_eq_top_of_forall_norm_coeff_lt_one {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hs : ∀ I, ‖coeff I f‖ < 1) : reductionLineOrder w U q c f = ⊤ := by
  have hq1 := one_le_q hq hU0 hU hr hc hqk
  have key : ∀ M, ∀ f : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ I, ‖coeff I f‖ < 1) → LowCoeffsNormLtOne M (lineRestriction w U q c f) := by
    intro M
    induction M with
    | zero => intro f _ _ n hn; omega
    | succ M ih =>
      intro f hf hs
      refine LowCoeffsNormLtOne.of_isCloseCoeffwise ?_ (lineRestriction_decomp hq hU0 hU hr hc hqk hf)
      have hf0 : ‖constantCoeff f‖ < 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hs 0
      refine LowCoeffsNormLtOne.add ?_ (LowCoeffsNormLtOne.sum _ fun m _ => ?_)
      · refine LowCoeffsNormLtOne.of_isCloseCoeffwise (fun n _ => ?_) (lineRestriction_C hq hU0 hU hr hc hq1 hf0.le)
        change ‖PowerSeries.coeff n (PowerSeries.C (constantCoeff f ^ q))‖ < 1
        rw [PowerSeries.coeff_C]; split_ifs
        · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hf0 (by omega)
        · simp
      · have hX := hasIntegralCoeffs_X (P := P) m
        have hc0 : ‖PowerSeries.constantCoeff (lineRestriction w U q c (X m))‖ < 1 := by
          by_contra hge; push Not at hge
          have := (one_le_norm_constantCoeff_lineRestriction_iff hq hU0 hU hr hc hq1 hX).1 hge
          rw [constantCoeff_X, norm_zero] at this; exact zero_ne_one this
        exact lowCoeffsNormLtOne_mul (hasIntegralCoeffs_lineRestriction hq hU0 hU hr hX) hc0 (hasIntegralCoeffs_lineRestriction hq hU0 hU hr (hasIntegralCoeffs_divXOfFirstVar hf m))
          (ih _ (hasIntegralCoeffs_divXOfFirstVar hf m) (norm_coeff_divXOfFirstVar_lt_one hs))
  exact reductionOrder_eq_top_of_forall_lowCoeffsNormLtOne fun M => key M f hf hs

theorem exists_reductionLineOrder_X_ne_top (hUn : ∃ m n, ‖PowerSeries.coeff n (U m)‖ = 1) : ∃ m, reductionLineOrder w U q c (X m) ≠ ⊤ := by
  have hq1 := one_le_q hq hU0 hU hr hc hqk
  by_contra hall; push Not at hall
  have hX0 : ∀ m, IsCloseCoeffwise (lineRestriction w U q c (X m)) 0 := fun m => isCloseCoeffwise_zero_iff.2 (hall m)
  obtain ⟨l, n, hn⟩ := hUn
  have hw := hasIntegralCoeffs_and_constantCoeff_eq_zero_of_isQuotientPolydisc hq
  have hwl := (hw l).1
  have h1 : IsCloseCoeffwise (lineRestriction w U q c (w l)) 0 := by
    refine (lineRestriction_decomp hq hU0 hU hr hc hqk hwl).trans ?_
    have e0 : constantCoeff (w l) = 0 := (hw l).2
    rw [e0]
    have a1 := lineRestriction_C hq hU0 hU hr hc hq1 (j := j) (a := (0 : P)) (by simp)
    rw [zero_pow (by omega), map_zero] at a1
    have a2 : IsCloseCoeffwise (∑ m, lineRestriction w U q c (X m) * lineRestriction w U q c (divXOfFirstVar m (w l))) 0 := by
      have := IsCloseCoeffwise.sum Finset.univ (fun m _ => isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs (hX0 m) (hasIntegralCoeffs_lineRestriction hq hU0 hU hr (hasIntegralCoeffs_divXOfFirstVar hwl m)))
      simpa using this
    simpa using a1.add a2
  have hsw : subst w (X l : PolydiscSeries j P) = w l := subst_X (hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2) l
  have h2 := lineRestriction_subst hq hU0 hU hr hc hq1 (hasIntegralCoeffs_X (P := P) l)
  rw [hsw, subst_X (hasSubst_of_constantCoeff_eq_zero hU0)] at h2
  have h3 : IsCloseCoeffwise ((U l) ^ q) 0 := h2.symm.trans h1
  have h4 := isCloseCoeffwise_zero_iff.1 h3
  rw [reductionOrder_pow (hU l)] at h4
  have h5 : reductionOrder (U l) = ⊤ := by
    by_contra hne
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← ha] at h4
    exact ENat.coe_ne_top _ (by rw [← h4]; push_cast; rfl)
  exact absurd hn (ne_of_lt (reductionOrder_eq_top_iff.1 h5 n))

end

end Desingularization.NilpotentDerivations.OrderIdeals

end ReductionLineOrder

end ReductionLineOrder

section RelativeNormDeterminant

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}

lemma supNorm_units_smul (u : ℤˣ) {x : PolydiscSeries j P} : supNorm (u • x) = supNorm x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, supNorm_neg]

lemma hasBoundedCoeffs_units_smul (u : ℤˣ) {x : PolydiscSeries j P} (hx : HasBoundedCoeffs x) : HasBoundedCoeffs (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · rw [Units.neg_smul, one_smul]
    exact hasBoundedCoeffs_neg hx

lemma hasIntegralCoeffs_prod {ι : Type*} (s : Finset ι) {a : ι → PolydiscSeries j P} (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hasIntegralCoeffs_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact hasIntegralCoeffs_mul (h x (Finset.mem_insert_self x s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma supNorm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → PolydiscSeries j P} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a i)) (hb : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (b i)) (hab : ∀ i ∈ s, supNorm (a i - b i) ≤ c) :
    supNorm (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supNorm_zero, hc]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have ha' : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (b i) := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hax := ha x (Finset.mem_insert_self x s)
    have hbx := hb x (Finset.mem_insert_self x s)
    have e : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [e]
    have B : ∀ {g : PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → HasBoundedCoeffs g := fun h => hasBoundedCoeffs_of_hasIntegralCoeffs h
    refine (supNorm_add_le (hasBoundedCoeffs_mul (B hax) (hasBoundedCoeffs_sub (B (hasIntegralCoeffs_prod s ha')) (B (hasIntegralCoeffs_prod s hb'))))
      (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub (B hax) (B hbx)) (B (hasIntegralCoeffs_prod s hb')))).trans (max_le ?_ ?_)
    · refine (supNorm_mul_le (B hax) (hasBoundedCoeffs_sub (B (hasIntegralCoeffs_prod s ha')) (B (hasIntegralCoeffs_prod s hb')))).trans ?_
      have := ih ha' hb' fun i hi => hab i (Finset.mem_insert_of_mem hi)
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hax, supNorm_nonneg (a x),
        supNorm_nonneg (∏ i ∈ s, a i - ∏ i ∈ s, b i)]
    · refine (supNorm_mul_le (hasBoundedCoeffs_sub (B hax) (B hbx)) (B (hasIntegralCoeffs_prod s hb'))).trans ?_
      have := hab x (Finset.mem_insert_self x s)
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hasIntegralCoeffs_prod s hb'), supNorm_nonneg (a x - b x),
        supNorm_nonneg (∏ i ∈ s, b i)]

lemma hasIntegralCoeffs_det {A : Matrix (Fin d) (Fin d) (PolydiscSeries j P)} (hA : ∀ s t, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A s t)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs A.det := by
  rw [Matrix.det_apply]
  refine hasIntegralCoeffs_sum _ fun σ _ => ?_
  have := hasIntegralCoeffs_prod Finset.univ (a := fun i => A (σ i) i) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact this
  · rw [h, Units.neg_smul, one_smul]
    exact hasIntegralCoeffs_neg this

lemma supNorm_det_sub_det_le {A B : Matrix (Fin d) (Fin d) (PolydiscSeries j P)} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ s t, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A s t))
    (hB : ∀ s t, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B s t)) (hAB : ∀ s t, supNorm (A s t - B s t) ≤ c) : supNorm (A.det - B.det) ≤ c := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have key : ∀ (S : Finset (Equiv.Perm (Fin d))),
      HasBoundedCoeffs (∑ σ ∈ S, (Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)) ∧
      supNorm (∑ σ ∈ S, (Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)) ≤ c := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [supNorm_zero, hc, hasBoundedCoeffs_zero]
    | insert σ S hσ ih =>
      rw [Finset.sum_insert hσ]
      have hb1 : HasBoundedCoeffs (∏ i, A (σ i) i - ∏ i, B (σ i) i) :=
        hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_prod _ fun i _ => hA _ _))
          (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_prod _ fun i _ => hB _ _))
      rw [← smul_sub]
      have h1 : supNorm (Equiv.Perm.sign σ • (∏ i, A (σ i) i - ∏ i, B (σ i) i)) ≤ c := by
        rw [supNorm_units_smul]
        exact supNorm_prod_sub_prod_le _ hc (fun i _ => hA _ _) (fun i _ => hB _ _) fun i _ => hAB _ _
      exact ⟨hasBoundedCoeffs_add (hasBoundedCoeffs_units_smul _ hb1) ih.1,
        (supNorm_add_le (hasBoundedCoeffs_units_smul _ hb1) ih.1).trans (max_le h1 ih.2)⟩
  exact (key Finset.univ).2

section
variable {w : Fin j → PolydiscSeries j P} {bas : Fin d → PolydiscSeries j P} (hQ : IsQuotientBasis w bas)
include hQ

lemma supNorm_mulMatrix_le {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (s t : Fin d) : supNorm (mulMatrix w bas f s t) ≤ supNorm f :=
  (supNorm_coordinates_le hQ (hasBoundedCoeffs_mul hf (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) s).trans
    ((supNorm_mul_le hf (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hQ.hbas t), supNorm_nonneg f, supNorm_nonneg (bas t)]))

lemma hasIntegralCoeffs_mulMatrix {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (s t : Fin d) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (mulMatrix w bas f s t) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_coordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) s)
    ((supNorm_mulMatrix_le hQ (hasBoundedCoeffs_of_hasIntegralCoeffs hf) s t).trans (supNorm_le_one_of_hasIntegralCoeffs hf))

lemma hasIntegralCoeffs_relNorm {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (relNorm w bas f) := hasIntegralCoeffs_det (hasIntegralCoeffs_mulMatrix hQ hf)

lemma supNorm_relNorm_sub_relNorm_le {f g : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) {c : ℝ} (hc : 0 ≤ c)
    (h : supNorm (f - g) ≤ c) : supNorm (relNorm w bas f - relNorm w bas g) ≤ c := by
  refine supNorm_det_sub_det_le hc (hasIntegralCoeffs_mulMatrix hQ hf) (hasIntegralCoeffs_mulMatrix hQ hg) fun s t => ?_
  have e := mulMatrix_sub hQ (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)
  have : mulMatrix w bas f s t - mulMatrix w bas g s t = mulMatrix w bas (f - g) s t := by rw [e]; rfl
  rw [this]
  exact (supNorm_mulMatrix_le hQ (hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)) s t).trans h

theorem isCloseCoeffwise_subst_relNorm_pow {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ} (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1) {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    IsCloseCoeffwise ((subst U (relNorm w bas f)) ^ q) ((lineRestriction w U q c f) ^ d) := by
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  have hw := hQ.hw
  have hc0 : 0 ≤ c := (supNorm_nonneg _).trans b1
  have h1 := supNorm_relNorm_sub_relNorm_le hQ (hasIntegralCoeffs_pow hf q) (hasIntegralCoeffs_subst hw i1) hc0 b1
  rw [relNorm_pow hQ (hasBoundedCoeffs_of_hasIntegralCoeffs hf), relNorm_subst hQ (hasBoundedCoeffs_of_hasIntegralCoeffs i1)] at h1
  have hb : HasBoundedCoeffs (relNorm w bas f ^ q - chosenPowApprox w q c f ^ d) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow (hasIntegralCoeffs_relNorm hQ hf) q)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow i1 d))
  have hsm : ∀ I, ‖coeff I (relNorm w bas f ^ q - chosenPowApprox w q c f ^ d)‖ < 1 := fun I =>
    lt_of_le_of_lt ((norm_coeff_le_supNorm hb I).trans h1) hc
  have := isCloseCoeffwise_subst_zero_of_norm_coeff_lt_one hU0 hU hsm
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  rw [isCloseCoeffwise_iff_sub]
  unfold lineRestriction
  rwa [← subst_pow hs, ← subst_pow hs, ← subst_sub hs]

end

end Desingularization.NilpotentDerivations.OrderIdeals

end RelativeNormDeterminant

section PrimePowApprox

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma powApproxByPullback_prime_pow_add {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    {j : ℕ} {w : Fin j → PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) {e : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hr : ∀ f : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c) (a : ℕ) :
    PowApproxByPullback w (p ^ (e + a)) c := by
  have : CharP (PolydiscSeries j P) p := charP_of_injective_algebraMap (algebraMap P (PolydiscSeries j P)).injective p
  intro f hf
  obtain ⟨g, hg, hb⟩ := hr f hf
  have hs : HasSubst w := hasSubst_of_constantCoeff_eq_zero fun m => (hw m).2
  refine ⟨g ^ p ^ a, hasIntegralCoeffs_pow hg _, ?_⟩
  have e1 : f ^ p ^ (e + a) - subst w (g ^ p ^ a) = (f ^ p ^ e - subst w g) ^ p ^ a := by
    rw [sub_pow_char_pow, subst_pow hs, ← pow_mul, ← pow_add]
  have hB : HasBoundedCoeffs (f ^ p ^ e - subst w g) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hf _)) (hasBoundedCoeffs_subst hw (hasBoundedCoeffs_of_hasIntegralCoeffs hg))
  rw [e1, supNorm_pow hB]
  exact (pow_le_pow_left₀ (supNorm_nonneg _) hb _).trans
    (pow_le_of_le_one hc0 hc1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

lemma pow_dvd_of_mul_eq_pow_mul {p : ℕ} (hp : p.Prime) {d o m N k : ℕ} (hd : d ≠ 0) (hdk : d ≤ k)
    (h : d * o = p ^ k * m) (hm : p ^ N ∣ m) : p ^ N ∣ o := by
  obtain ⟨v, d', hd', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have hd'0 : d' ≠ 0 := by rintro rfl; simp at hd
  have hv : v < p ^ v * d' := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd'0))
  have hvk : v ≤ k := by omega
  have h2 : d' * o = p ^ (k - v) * m := by
    have hpv : 0 < p ^ v := pow_pos hp.pos v
    have : p ^ v * (d' * o) = p ^ v * (p ^ (k - v) * m) := by
      rw [← mul_assoc, h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hvk]
    exact Nat.eq_of_mul_eq_mul_left hpv this
  have h3 : p ^ N ∣ d' * o := by rw [h2]; exact Dvd.dvd.mul_left hm _
  have hcop : Nat.Coprime (p ^ N) d' :=
    Nat.Coprime.pow_left N ((Nat.Prime.coprime_iff_not_dvd hp).2 hd')
  exact hcop.dvd_of_dvd_mul_left h3

lemma dvd_reductionOrder_of_coeff_eq_zero {P : Type u} [NormedField P] [IsUltrametricDist P] {x : PowerSeries P} {q : ℕ}
    (h : ∀ n, ¬ q ∣ n → PowerSeries.coeff n x = 0) {m : ℕ} (hm : reductionOrder x = m) : q ∣ m := by
  by_contra hc
  have := (reductionOrder_eq_coe_iff.1 hm).1
  rw [h m hc, norm_zero] at this
  exact absurd this (by norm_num)

end Desingularization.NilpotentDerivations.OrderIdeals

end PrimePowApprox
