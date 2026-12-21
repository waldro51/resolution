module

public import Desingularization.ReductionOrder.CoordinatesMulMatrix
public import Desingularization.ReductionOrder.ReductionLineOrder

@[expose] public section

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
