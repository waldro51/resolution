module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorCenterData
public import Desingularization.CompleteValuedFields.PolydiscAutomorphism
public import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder

@[expose] public section

section IteratedArtinSchreier

section TaylorShift

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P : Type u} [NormedField P]

abbrev IteratedSeries (j : ℕ) (P : Type u) [NormedField P] := MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

noncomputable def taylor (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IteratedSeries j P := fun I => hasseDeriv I f

lemma coeff_taylor (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (taylor f) = hasseDeriv I f := rfl

lemma coeff_hasseDeriv (I J : Fin j →₀ ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff J (hasseDeriv I f) = (∏ s, ((J s + I s).choose (I s) : P)) * coeff (J + I) f := rfl

lemma hasseDeriv_add (I : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv I (f + g) = hasseDeriv I f + hasseDeriv I g := by
  ext J; simp only [coeff_hasseDeriv, map_add, mul_add]

lemma hasseDeriv_C_mul (I : Fin j →₀ ℕ) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv I (C c * f) = C c * hasseDeriv I f := by
  ext J; simp only [coeff_hasseDeriv, coeff_C_mul]; ring

lemma hasseDeriv_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv 0 f = f := by
  ext J; simp [coeff_hasseDeriv]

lemma finsupp_eq_zero_of_add_eq_zero {I J : Fin j →₀ ℕ} (h : J + I = 0) : I = 0 := by
  ext s; have := DFunLike.congr_fun h s; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega

lemma hasseDeriv_C (I : Fin j →₀ ℕ) (c : P) : hasseDeriv I (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if I = 0 then C c else 0 := by
  split_ifs with h
  · subst h; exact hasseDeriv_zero _
  · ext J
    rw [coeff_hasseDeriv, coeff_C, if_neg (fun h' => h (finsupp_eq_zero_of_add_eq_zero h')), mul_zero, map_zero]

lemma prod_eq_add_prod_of_eq_add (F G H : Fin j → P) (b : Fin j) (hs : ∀ s, s ≠ b → G s = F s ∧ H s = F s)
    (hb : F b = G b + H b) : ∏ s, F s = ∏ s, G s + ∏ s, H s := by
  rw [← Finset.mul_prod_erase _ F (Finset.mem_univ b), ← Finset.mul_prod_erase _ G (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ H (Finset.mem_univ b)]
  have h1 : ∏ s ∈ Finset.univ.erase b, G s = ∏ s ∈ Finset.univ.erase b, F s :=
    Finset.prod_congr rfl fun s hs' => (hs s (Finset.ne_of_mem_erase hs')).1
  have h2 : ∏ s ∈ Finset.univ.erase b, H s = ∏ s ∈ Finset.univ.erase b, F s :=
    Finset.prod_congr rfl fun s hs' => (hs s (Finset.ne_of_mem_erase hs')).2
  rw [h1, h2, hb]; ring

lemma coeff_X_mul_polydiscSeries (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (X b * f) = if Finsupp.single b 1 ≤ K then coeff (K - Finsupp.single b 1) f else 0 := by
  rw [X_def, coeff_monomial_mul]; split_ifs <;> simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma choose_succ_add_succ_eq_add (a c : ℕ) :
    (1 + a + (1 + c)).choose (1 + c) = (a + (1 + c)).choose (1 + c) + (1 + a + c).choose c := by
  rw [show 1 + a + (1 + c) = (a + c + 1) + 1 by omega, show 1 + c = c + 1 by omega, Nat.choose_succ_succ,
    show a + (c + 1) = a + c + 1 by omega, show 1 + a + c = a + c + 1 by omega]; ring

lemma hasseDeriv_X_mul (K : Fin j →₀ ℕ) (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv K (X b * f) = X b * hasseDeriv K f +
      (if Finsupp.single b 1 ≤ K then hasseDeriv (K - Finsupp.single b 1) f else 0) := by
  ext J
  rw [map_add, coeff_hasseDeriv, coeff_X_mul_polydiscSeries]
  by_cases hK : Finsupp.single b 1 ≤ K <;> by_cases hJ : Finsupp.single b 1 ≤ J
  · obtain ⟨K', rfl⟩ := le_iff_exists_add.1 hK
    obtain ⟨J', rfl⟩ := le_iff_exists_add.1 hJ
    have h1 : Finsupp.single b 1 ≤ Finsupp.single b 1 + J' + (Finsupp.single b 1 + K') :=
      Finsupp.single_le_iff.2 (by simp; omega)
    rw [if_pos h1, if_pos hK, coeff_X_mul_polydiscSeries, if_pos hJ, coeff_hasseDeriv, coeff_hasseDeriv, add_tsub_cancel_left,
      add_tsub_cancel_left, show Finsupp.single b 1 + J' + (Finsupp.single b 1 + K') - Finsupp.single b 1 =
        J' + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) by rw [add_assoc, add_tsub_cancel_left],
      show Finsupp.single b 1 + J' + K' = J' + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) by abel]
    have hb : ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) b + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) b).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) b) : ℕ) : P) = (((J' b + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) b).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) b) : ℕ) : P) + ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) b + K' b).choose (K' b) : ℕ) : P) := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      rw [choose_succ_add_succ_eq_add]; push_cast; ring
    have hs : ∀ s, s ≠ b → ((((J' s + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) s).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) s) : ℕ) : P) = ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) s + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) s).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) s) : ℕ) : P) ∧ ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) s + K' s).choose (K' s) : ℕ) : P) =
        ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) s + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) s).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) s) : ℕ) : P)) := fun s hs =>
      ⟨by simp [Finsupp.single_apply, Ne.symm hs], by simp [Finsupp.single_apply, Ne.symm hs]⟩
    rw [prod_eq_add_prod_of_eq_add _ _ _ b hs hb]
    ring
  · obtain ⟨K', rfl⟩ := le_iff_exists_add.1 hK
    have hJb : J b = 0 := by
      by_contra h; exact hJ (Finsupp.single_le_iff.2 (by omega))
    have h1 : Finsupp.single b 1 ≤ J + (Finsupp.single b 1 + K') := Finsupp.single_le_iff.2 (by simp; omega)
    rw [if_pos h1, if_pos hK, coeff_X_mul_polydiscSeries, if_neg hJ, coeff_hasseDeriv, add_tsub_cancel_left,
      show J + (Finsupp.single b 1 + K') - Finsupp.single b 1 = J + K' by
        rw [add_left_comm, add_tsub_cancel_left]]
    rw [zero_add]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = b
    · subst hs; simp [hJb]
    · simp [Finsupp.single_apply, Ne.symm hs]
  · have hKb : K b = 0 := by
      by_contra h; exact hK (Finsupp.single_le_iff.2 (by omega))
    obtain ⟨J', rfl⟩ := le_iff_exists_add.1 hJ
    have h1 : Finsupp.single b 1 ≤ Finsupp.single b 1 + J' + K := Finsupp.single_le_iff.2 (by simp; omega)
    rw [if_pos h1, if_neg hK, coeff_X_mul_polydiscSeries, if_pos hJ, coeff_hasseDeriv, add_tsub_cancel_left, map_zero,
      add_zero, show Finsupp.single b 1 + J' + K - Finsupp.single b 1 = J' + K by
        rw [add_assoc, add_tsub_cancel_left]]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = b
    · subst hs; simp [hKb]
    · simp [Finsupp.single_apply, Ne.symm hs]
  · have hKb : K b = 0 := by
      by_contra h; exact hK (Finsupp.single_le_iff.2 (by omega))
    have hJb : J b = 0 := by
      by_contra h; exact hJ (Finsupp.single_le_iff.2 (by omega))
    have h1 : ¬ Finsupp.single b 1 ≤ J + K := fun h => by
      have := Finsupp.single_le_iff.1 h; simp [hJb, hKb] at this
    rw [if_neg h1, if_neg hK, coeff_X_mul_polydiscSeries, if_neg hJ]; simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeff_X_mul {R : Type*} [CommSemiring R] (b : Fin j) (F : MvPowerSeries (Fin j) R)
    (K : Fin j →₀ ℕ) :
    coeff K (X b * F) = if Finsupp.single b 1 ≤ K then coeff (K - Finsupp.single b 1) F else 0 := by
  rw [X_def, coeff_monomial_mul]; split_ifs <;> simp

lemma taylor_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (f + g) = taylor f + taylor g := by
  ext I; simp only [coeff_taylor, map_add, hasseDeriv_add]

lemma taylor_C (c : P) : taylor (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (C c) := by
  ext I; rw [coeff_taylor, hasseDeriv_C, coeff_C]

lemma taylor_zero : taylor (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by simpa using taylor_C (j := j) (0 : P)

lemma taylor_one : taylor (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by simpa using taylor_C (j := j) (1 : P)

lemma taylor_C_mul (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (C c * f) = C (C c) * taylor f := by
  refine MvPowerSeries.ext fun I => ?_; rw [coeff_taylor, hasseDeriv_C_mul, coeff_C_mul, coeff_taylor]

lemma taylor_X_mul (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (X b * f) = (C (X b) + X b) * taylor f := by
  refine MvPowerSeries.ext fun K => ?_
  rw [coeff_taylor, hasseDeriv_X_mul, add_mul, map_add, coeff_C_mul, coeff_taylor, coeff_X_mul]
  split_ifs <;> simp [coeff_taylor]

lemma taylor_X (b : Fin j) : taylor (X b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (X b) + X b := by
  simpa [taylor_one] using taylor_X_mul (P := P) b 1

lemma taylor_coe_mvPolynomial_mul (p : MvPolynomial (Fin j) P) :
    ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, taylor ((p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * g) = taylor (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * taylor g := by
  induction p using MvPolynomial.induction_on with
  | C a => intro g; rw [MvPolynomial.coe_C, taylor_C_mul, taylor_C]
  | add p q hp hq => intro g; rw [MvPolynomial.coe_add, add_mul, taylor_add, hp, hq, taylor_add, add_mul]
  | mul_X p b hp =>
    intro g
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_assoc, hp, taylor_X_mul, hp, taylor_X]; ring

def LowDegreeCoeffsVanish (n : ℕ) (F : IteratedSeries j P) : Prop :=
  ∀ I J : Fin j →₀ ℕ, I.degree + J.degree ≤ n → coeff J (coeff I F) = 0

lemma LowDegreeCoeffsVanish.sub {n : ℕ} {F G : IteratedSeries j P} (hF : LowDegreeCoeffsVanish n F) (hG : LowDegreeCoeffsVanish n G) : LowDegreeCoeffsVanish n (F - G) := fun I J h => by
  rw [map_sub, map_sub, hF I J h, hG I J h, sub_zero]

lemma LowDegreeCoeffsVanish.mul_left {n : ℕ} {G : IteratedSeries j P} (hG : LowDegreeCoeffsVanish n G) (F : IteratedSeries j P) : LowDegreeCoeffsVanish n (F * G) := by
  intro I J hNe
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
  have h1 := congrArg Finsupp.degree hx'
  have h2 := congrArg Finsupp.degree hy'
  rw [map_add] at h1 h2
  rw [hG x.2 y.2 (by omega), mul_zero]

lemma LowDegreeCoeffsVanish.mul_right {n : ℕ} {F : IteratedSeries j P} (hF : LowDegreeCoeffsVanish n F) (G : IteratedSeries j P) : LowDegreeCoeffsVanish n (F * G) := by
  rw [mul_comm]; exact hF.mul_left G

lemma lowDegreeCoeffsVanish_taylor_of_hasOrderAtLeast {n : ℕ} {r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hr : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (n + 1) r) : LowDegreeCoeffsVanish n (taylor r) := by
  intro I J h
  rw [coeff_taylor, coeff_hasseDeriv, hr _ (by rw [map_add]; omega), mul_zero]

lemma eq_of_forall_lowDegreeCoeffsVanish_sub {F G : IteratedSeries j P} (h : ∀ n, LowDegreeCoeffsVanish n (F - G)) : F = G := by
  refine MvPowerSeries.ext fun I => MvPowerSeries.ext fun J => ?_
  have := h (I.degree + J.degree) I J le_rfl
  rwa [map_sub, map_sub, sub_eq_zero] at this

lemma taylor_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (f * g) = taylor f * taylor g := by
  refine eq_of_forall_lowDegreeCoeffsVanish_sub fun n => ?_
  have hr := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox n f
  have key : taylor (f * g) - taylor f * taylor g =
      taylor ((f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * g) - taylor (f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * taylor g := by
    have hf : f = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by ring
    conv_lhs => rw [hf]
    rw [add_mul, taylor_add, taylor_coe_mvPolynomial_mul, taylor_add]; ring
  rw [key]
  refine (lowDegreeCoeffsVanish_taylor_of_hasOrderAtLeast ?_).sub ((lowDegreeCoeffsVanish_taylor_of_hasOrderAtLeast hr).mul_right _)
  rw [mul_comm]; exact hr.mul_left g

noncomputable def taylorHom : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedSeries j P where
  toFun := taylor
  map_one' := taylor_one
  map_mul' := taylor_mul
  map_zero' := taylor_zero
  map_add' := taylor_add

lemma taylorHom_apply (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylorHom f = taylor f := rfl

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end TaylorShift

section TaylorSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {R : Type*} [CommRing R]

def VanishesBelowDegree (n : ℕ) (F : MvPowerSeries (Fin j) R) : Prop :=
  ∀ I : Fin j →₀ ℕ, I.degree < n → coeff I F = 0

lemma VanishesBelowDegree.mul {n m : ℕ} {F G : MvPowerSeries (Fin j) R} (hF : VanishesBelowDegree n F) (hG : VanishesBelowDegree m G) :
    VanishesBelowDegree (n + m) (F * G) := fun I hI => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)
  rw [map_add] at hx'
  by_cases h : x.1.degree < n
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

lemma vanishesBelowDegree_one : VanishesBelowDegree 0 (1 : MvPowerSeries (Fin j) R) := fun _ h => absurd h (Nat.not_lt_zero _)

lemma VanishesBelowDegree.pow {n : ℕ} {F : MvPowerSeries (Fin j) R} (hF : VanishesBelowDegree n F) (k : ℕ) :
    VanishesBelowDegree (n * k) (F ^ k) := by
  induction k with
  | zero => simpa using vanishesBelowDegree_one
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hF

lemma vanishesBelowDegree_prod_pow {D : Fin j → MvPowerSeries (Fin j) R} (h0 : ∀ a, constantCoeff (D a) = 0)
    (d : Fin j →₀ ℕ) : VanishesBelowDegree d.degree (d.prod fun s e => D s ^ e) := by
  have h1 : ∀ a, VanishesBelowDegree 1 (D a) := fun a I hI => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hI
    rw [hI, coeff_zero_eq_constantCoeff_apply, h0]
  have key : ∀ s : Finset (Fin j), VanishesBelowDegree (∑ x ∈ s, d x) (∏ x ∈ s, D x ^ d x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using vanishesBelowDegree_one
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have := ((h1 a).pow (d a)).mul ih
      simpa using this
  have := key d.support
  rwa [← Finsupp.degree_apply] at this

lemma coeff_prod_pow_eq_zero_of_degree_lt {D : Fin j → MvPowerSeries (Fin j) R} (h0 : ∀ a, constantCoeff (D a) = 0)
    {d I : Fin j →₀ ℕ} (h : I.degree < d.degree) : coeff I (d.prod fun s e => D s ^ e) = 0 :=
  vanishesBelowDegree_prod_pow h0 d I h

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasOrderAtLeast_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) {n : ℕ} {r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hr : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n r) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (subst B r) := by
  intro J hJ
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hB0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have : ∀ I, coeff I r * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B I) = 0 := fun I => by
    by_cases hI : I.degree < n
    · rw [hr I hI, zero_mul]
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst hB0 I J (by omega), mul_zero]
  simp [this]

lemma hasOrderAtLeast_coeff_of_lowDegreeCoeffsVanish {n : ℕ} {F : IteratedSeries j P} (hF : LowDegreeCoeffsVanish n F) {I J : Fin j →₀ ℕ} (h : I.degree + J.degree ≤ n) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (J.degree + 1) (coeff I F) := fun J' hJ' => hF I J' (by omega)

noncomputable def substHom {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (MvPowerSeries.substAlgHom (R := P) (hasSubst_of_constantCoeff_zero hB0)).toRingHom

lemma substHom_apply {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    substHom hB0 f = subst B f := by
  simp [substHom]

lemma LowDegreeCoeffsVanish.map_substHom {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) {n : ℕ} {F : IteratedSeries j P}
    (hF : LowDegreeCoeffsVanish n F) : LowDegreeCoeffsVanish n (map (substHom hB0) F) := by
  intro I J h
  rw [coeff_map, substHom_apply]
  exact hasOrderAtLeast_subst hB0 (hasOrderAtLeast_coeff_of_lowDegreeCoeffsVanish hF h) J (by omega)

lemma LowDegreeCoeffsVanish.subst {D : Fin j → IteratedSeries j P} (hD0 : ∀ a, constantCoeff (D a) = 0) {n : ℕ} {G : IteratedSeries j P}
    (hG : LowDegreeCoeffsVanish n G) : LowDegreeCoeffsVanish n (MvPowerSeries.subst D G) := by
  intro I J h
  have hD := hasSubst_of_constantCoeff_zero hD0
  rw [coeff_subst hD, finsum_eq_sum _ (coeff_subst_finite hD G I), map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [smul_eq_mul]
  by_cases hd : I.degree < d.degree
  · rw [coeff_prod_pow_eq_zero_of_degree_lt hD0 hd, mul_zero, map_zero]
  · rw [mul_comm]
    exact (hasOrderAtLeast_coeff_of_lowDegreeCoeffsVanish hG (I := d) (J := J) (by omega)).mul_left _ J (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def taylorSubConst (B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → IteratedSeries j P := fun a => taylor (B a) - C (B a)

lemma constantCoeff_taylorSubConst (B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) : constantCoeff (taylorSubConst B a) = 0 := by
  rw [taylorSubConst, map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_taylor, hasseDeriv_zero, sub_self]

noncomputable def substIteratedHom {D : Fin j → IteratedSeries j P} (hD : HasSubst D) : IteratedSeries j P →+* IteratedSeries j P where
  toFun := subst D
  map_one' := by
    have := subst_C (a := D) (S := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    simpa using this
  map_mul' := subst_mul hD
  map_zero' := by
    have := subst_C (a := D) (S := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    simpa using this
  map_add' := subst_add hD

lemma substIteratedHom_apply {D : Fin j → IteratedSeries j P} (hD : HasSubst D) (F : IteratedSeries j P) : substIteratedHom hD F = subst D F := rfl

theorem taylor_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    taylor (subst B g) = subst (taylorSubConst B) (map (substHom hB0) (taylor g)) := by
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst B)
  let φ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedSeries j P := taylorHom.comp (substHom hB0)
  let φ₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedSeries j P := (substIteratedHom hD).comp ((map (substHom hB0)).comp taylorHom)
  have h1 : ∀ f, φ₁ f = taylor (subst B f) := fun f => by
    simp only [φ₁, RingHom.comp_apply, taylorHom_apply, substHom_apply]
  have h2 : ∀ f, φ₂ f = subst (taylorSubConst B) (map (substHom hB0) (taylor f)) := fun f => by
    simp only [φ₂, RingHom.comp_apply, taylorHom_apply, substIteratedHom_apply]
  have hpoly : φ₁.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      φ₂.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
        h1, h2, taylor_C, map_C, substHom_apply, subst_C]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, h1, h2]
      rw [subst_X (hasSubst_of_constantCoeff_zero hB0), taylor_X, map_add, map_C, map_X, substHom_apply,
        subst_X (hasSubst_of_constantCoeff_zero hB0), subst_add hD, subst_C, subst_X hD, taylorSubConst]
      ring
  refine eq_of_forall_lowDegreeCoeffsVanish_sub fun n => ?_
  have hr := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox n g
  have hp := DFunLike.congr_fun hpoly (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n g)
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hp
  have e : φ₁ g - φ₂ g = φ₁ (g - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) - φ₂ (g - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    rw [map_sub, map_sub, hp]; ring
  rw [← h1, ← h2, e, h1, h2]
  exact (lowDegreeCoeffsVanish_taylor_of_hasOrderAtLeast (hasOrderAtLeast_subst hB0 hr)).sub (LowDegreeCoeffsVanish.subst (constantCoeff_taylorSubConst B) (LowDegreeCoeffsVanish.map_substHom hB0 (lowDegreeCoeffsVanish_taylor_of_hasOrderAtLeast hr)))

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end TaylorSubstitution

section IteratedArtinSchreier

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P : Type u} [NormedField P] (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

def CoeffsMem (F : IteratedSeries j P) : Prop := ∀ I, coeff I F ∈ O

noncomputable def inclusionHom : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (O.val : O →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P).toRingHom

lemma inclusionHom_apply (f : O) : inclusionHom O f = (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

open scoped Classical in
noncomputable def liftCoeffs (F : IteratedSeries j P) : MvPowerSeries (Fin j) O :=
  fun I => if h : coeff I F ∈ O then ⟨coeff I F, h⟩ else 0

lemma coeff_liftCoeffs {F : IteratedSeries j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (liftCoeffs O F) = ⟨coeff I F, h⟩ := by
  classical
  show (if h : coeff I F ∈ O then (⟨coeff I F, h⟩ : O) else 0) = _
  rw [dif_pos h]

lemma map_inclusionHom_liftCoeffs {F : IteratedSeries j P} (h : CoeffsMem O F) : map (inclusionHom O) (liftCoeffs O F) = F := by
  ext I : 1
  rw [coeff_map, coeff_liftCoeffs O (h I), inclusionHom_apply]

lemma liftCoeffs_map_inclusionHom (G : MvPowerSeries (Fin j) O) : liftCoeffs O (map (inclusionHom O) G) = G := by
  ext I : 1
  have h : coeff I (map (inclusionHom O) G) ∈ O := by rw [coeff_map]; exact (coeff I G).2
  rw [coeff_liftCoeffs O h]
  apply Subtype.ext
  show coeff I (map (inclusionHom O) G) = _
  rw [coeff_map, inclusionHom_apply]

variable {Q : Type u} [NormedField Q] (ξ : O →+* Q)

noncomputable def pushCoeffs (F : IteratedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := map ξ (liftCoeffs O F)

lemma coeff_pushCoeffs {F : IteratedSeries j P} {I : Fin j →₀ ℕ} (h : coeff I F ∈ O) :
    coeff I (pushCoeffs O ξ F) = ξ ⟨coeff I F, h⟩ := by
  rw [pushCoeffs, coeff_map, coeff_liftCoeffs O h]

theorem coeffsMem_subst_and_pushCoeffs_subst {D : Fin j → IteratedSeries j P} (hD0 : ∀ a, constantCoeff (D a) = 0) (hD : ∀ a, CoeffsMem O (D a))
    {G : IteratedSeries j P} (hG : CoeffsMem O G) :
    CoeffsMem O (subst D G) ∧ pushCoeffs O ξ (subst D G) = subst (fun a => pushCoeffs O ξ (D a)) (pushCoeffs O ξ G) := by
  have hDO0 : ∀ a, constantCoeff (liftCoeffs O (D a)) = 0 := fun a => by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs O (hD a 0)]
    simpa using hD0 a
  have hs := hasSubst_of_constantCoeff_zero hDO0
  have e1 : map (inclusionHom O) (subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G)) = subst D G := by
    rw [map_subst hs, map_inclusionHom_liftCoeffs O hG]
    congr 1
    funext a
    exact map_inclusionHom_liftCoeffs O (hD a)
  have hin : CoeffsMem O (subst D G) := fun I => by
    rw [← e1, coeff_map, inclusionHom_apply]; exact (coeff I (subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G))).2
  refine ⟨hin, ?_⟩
  have e2 : liftCoeffs O (subst D G) = subst (fun a => liftCoeffs O (D a)) (liftCoeffs O G) := by
    rw [← e1, liftCoeffs_map_inclusionHom]
  rw [pushCoeffs, e2, map_subst hs]
  rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma charP_iteratedSeries : CharP (IteratedSeries j P) p :=
  charP_of_injective_ringHom (f := (C : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedSeries j P).comp (C : P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (fun a b h => by simpa using congrArg (fun F => constantCoeff (constantCoeff F)) h) p

variable (p) in
noncomputable def artinSchreierIterated (a : Fin j) (π : P) : Fin j → IteratedSeries j P :=
  fun b => if b = a then X b ^ p - C (C (π ^ (p - 1))) * X b else X b

lemma constantCoeff_artinSchreierIterated (a : Fin j) (π : P) (b : Fin j) : constantCoeff (artinSchreierIterated p a π b) = 0 := by
  unfold artinSchreierIterated; split_ifs <;> simp [hp.out.ne_zero]

lemma constantCoeff_artinSchreierSubst (a : Fin j) (π : P) (b : Fin j) : constantCoeff (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  unfold FiberSystems.artinSchreierSubst; split_ifs <;> simp [hp.out.ne_zero]

lemma taylor_artinSchreierSubst (a : Fin j) (π : P) (b : Fin j) :
    taylor (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + artinSchreierIterated p a π b := by
  have := charP_iteratedSeries (j := j) (P := P) (p := p)
  unfold FiberSystems.artinSchreierSubst artinSchreierIterated
  split_ifs
  · rw [← taylorHom_apply, map_sub, map_pow, map_mul, taylorHom_apply, taylorHom_apply, taylor_X, taylor_C, add_pow_char,
      map_sub, map_pow, map_mul]
    simp only [map_pow]
    ring
  · rw [taylor_X]

lemma map_substHom_artinSchreierIterated {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (a : Fin j) (π : P) (b : Fin j) :
    map (substHom hB0) (artinSchreierIterated p a π b) = artinSchreierIterated p a π b := by
  unfold artinSchreierIterated; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, substHom_apply]

lemma taylorSubConst_subst_artinSchreierSubst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    taylorSubConst (fun b => subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) b = subst (taylorSubConst w) (artinSchreierIterated p a π b) := by
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst w)
  show taylor (subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) - C (subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = _
  rw [taylor_subst hw0, taylor_artinSchreierSubst, map_add, map_C, substHom_apply, map_substHom_artinSchreierIterated, subst_add hD, subst_C]
  ring

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end IteratedArtinSchreier

end IteratedArtinSchreier

section TaylorRemainder

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_subst {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst B f) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hB0]
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 B := fun a => ⟨hBi a, by rw [hB0, norm_zero]⟩
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hadm le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_iff_isCoeffBoundedPow.1 hf))

lemma hasIntegralCoeffs_hasseDeriv (I : Fin j →₀ ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (hasseDeriv I f) := fun J => by
  rw [coeff_hasseDeriv, norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hf _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one P _

lemma hasIntegralCoeffs_X (b : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun J => by
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun J => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma hasIntegralCoeffs_artinSchreierSubst {p : ℕ} (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (b : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold FiberSystems.artinSchreierSubst
  split_ifs
  · refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).pow_mem (hasIntegralCoeffs_X b) p) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).mul_mem (hasIntegralCoeffs_C ?_) (hasIntegralCoeffs_X b))
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ.le
  · exact hasIntegralCoeffs_X b

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma hasseDeriv_single_one (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv (Finsupp.single b 1) f = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  ext J
  rw [coeff_hasseDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Finset.prod_eq_single b]
  · simp
  · intro s _ hs; simp [Finsupp.single_apply, Ne.symm hs]
  · simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def artinSchreierComp (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun b => subst w (FiberSystems.artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

lemma constantCoeff_artinSchreierComp {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    constantCoeff (artinSchreierComp p w a π b) = 0 := by
  rw [artinSchreierComp, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hw0]; exact constantCoeff_artinSchreierSubst a π b

noncomputable def taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IteratedSeries j P :=
  map (substHom hB0) (taylor f) - C (subst B f)

lemma coeff_taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (taylorRemainderAt hB0 f) = subst B (hasseDeriv I f) - if I = 0 then subst B f else 0 := by
  rw [taylorRemainderAt, map_sub, coeff_map, coeff_taylor, substHom_apply, coeff_C]

lemma constantCoeff_taylorRemainderAt {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (taylorRemainderAt hB0 f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorRemainderAt, hasseDeriv_zero, if_pos rfl, sub_self]

theorem taylorSubConst_subst_subst_artinSchreierSubst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P)
    (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) :
    taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m =
      subst (taylorSubConst w) (subst (artinSchreierIterated p a π) (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m))) := by
  have hAS := hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst (p := p) (j := j) a π)
  have hw := hasSubst_of_constantCoeff_zero hw0
  have hN := hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierIterated (p := p) (j := j) (P := P) a π)
  have hD := hasSubst_of_constantCoeff_zero (constantCoeff_taylorSubConst w)
  have e0 : subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m)) = subst (artinSchreierComp p w a π) (v m) :=
    subst_comp_subst_apply hAS hw (v m)
  have e1 : taylorSubConst (artinSchreierComp p w a π) = fun b => subst (taylorSubConst w) (artinSchreierIterated p a π b) := funext (taylorSubConst_subst_artinSchreierSubst hw0 a π)
  show taylor (subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) -
    C (subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) = _
  rw [e0, taylor_subst (constantCoeff_artinSchreierComp hw0 a π), e1, ← subst_comp_subst_apply hN hD, taylorRemainderAt, subst_sub hN, subst_C,
    subst_sub hD, subst_C]

lemma coeff_taylorSubConst (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (taylorSubConst w m) = hasseDeriv I (w m) - if I = 0 then w m else 0 := by
  rw [taylorSubConst, map_sub, coeff_taylor, coeff_C]

lemma taylorSubConst_eq_taylorRemainderAt (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) :
    taylorSubConst v m = taylorRemainderAt (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) (v m) := by
  ext I : 1
  rw [coeff_taylorSubConst, coeff_taylorRemainderAt, subst_self]; rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def artinSchreierOverSubring (a : Fin j) (π : P) : Fin j → MvPowerSeries (Fin j) O :=
  fun b => if b = a then X b ^ p - C (algebraMap P O (π ^ (p - 1))) * X b else X b

lemma map_inclusionHom_artinSchreierOverSubring (a : Fin j) (π : P) (b : Fin j) : map (inclusionHom O) (artinSchreierOverSubring O p a π b) = artinSchreierIterated p a π b := by
  unfold artinSchreierOverSubring artinSchreierIterated; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, inclusionHom_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma coeffsMem_artinSchreierIterated (a : Fin j) (π : P) (b : Fin j) : CoeffsMem O (artinSchreierIterated p a π b) := fun I => by
  rw [← map_inclusionHom_artinSchreierOverSubring O, coeff_map, inclusionHom_apply]; exact (coeff I (artinSchreierOverSubring O p a π b)).2

lemma pushCoeffs_artinSchreierIterated {Q : Type u} [NormedField Q] (ξ : O →+* Q) (a : Fin j) (π : P) (b : Fin j) :
    pushCoeffs O ξ (artinSchreierIterated p a π b) = FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) b := by
  rw [← map_inclusionHom_artinSchreierOverSubring O, pushCoeffs, liftCoeffs_map_inclusionHom]
  unfold artinSchreierOverSubring FiberSystems.artinSchreierSubst; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C]

lemma coeffsMem_of_hasIntegralCoeffs (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {F : IteratedSeries j P} (h : ∀ I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I F)) : CoeffsMem O F :=
  fun I => (hO _).2 (hasBoundedCoeffs_of_hasIntegralCoeffs (h I))

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end TaylorRemainder

section ArtinSchreierTowerOfTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q)

theorem isAutFixingOrigin_pushCoeffs_taylorRemainderAt (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B a))
    {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : FiberSystems.IsAutFixingOrigin v) :
    (∀ m, CoeffsMem O (taylorRemainderAt hB0 (v m))) ∧ FiberSystems.IsAutFixingOrigin (fun m => pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) := by
  have hvi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (v m) := fun m => (hv.1.1 m).1
  have hVi : ∀ m I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (coeff I (taylorRemainderAt hB0 (v m))) := fun m I => by
    rw [coeff_taylorRemainderAt]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem (hasIntegralCoeffs_subst hB0 hBi (hasIntegralCoeffs_hasseDeriv I (hvi m))) ?_
    split_ifs
    · exact hasIntegralCoeffs_subst hB0 hBi (hvi m)
    · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).zero_mem
  have hmem : ∀ m, CoeffsMem O (taylorRemainderAt hB0 (v m)) := fun m => coeffsMem_of_hasIntegralCoeffs O hO (hVi m)
  have hc : ∀ m I, coeff I (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) = ξ ⟨_, hmem m I⟩ := fun m I =>
    coeff_pushCoeffs O ξ (hmem m I)
  have h0 : ∀ m, constantCoeff (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    have : (⟨coeff 0 (taylorRemainderAt hB0 (v m)), hmem m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (taylorRemainderAt hB0 (v m)) = 0
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorRemainderAt])
    rw [this, map_zero]
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) := fun m I => by
    rw [hc, hξ]; exact supNorm_le_one_of_hasIntegralCoeffs (hVi m I)
  have hM : ∀ a b, subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)) ∈ O := fun a b =>
    (hO _).2 (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (hvi a) b)))
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => pushCoeffs O ξ (taylorRemainderAt hB0 (v m))) =
      ξ (Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O))) := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, hc]
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
    congr 1
    apply Subtype.ext
    show coeff _ (taylorRemainderAt hB0 (v a)) = _
    rw [coeff_taylorRemainderAt, if_neg (by simp), sub_zero, hasseDeriv_single_one]
  have hdet : ((Matrix.det (Matrix.of fun a b => (⟨subst B (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (v a)), hM a b⟩ : O)) : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) := by
    rw [← inclusionHom_apply, RingHom.map_det, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, ← substHom_apply hB0, RingHom.map_det]
    congr 1
    ext a b
    simp [inclusionHom_apply, substHom_apply, RingHom.mapMatrix_apply]
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (subst B (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v)) = 1 := by
    have hi := hasIntegralCoeffs_subst hB0 hBi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian hvi)
    refine le_antisymm (supNorm_le_one_of_hasIntegralCoeffs hi) ?_
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_hasIntegralCoeffs hi) 0
    rwa [coeff_zero_eq_constantCoeff_apply, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hB0, hv.1.2] at this
  refine ⟨hmem, ⟨fun m => ⟨hint m, by rw [h0, norm_zero]; exact zero_lt_one⟩, ?_⟩, h0⟩
  rw [hjac, hξ, hdet, hsup]

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  (O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (ξ : O →+* Q) {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma norm_apply_algebraMap (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (π : P) : ‖ξ (algebraMap P O π)‖ = ‖π‖ := by
  rw [hξ, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

theorem isArtinSchreierTower_pushCoeffs_taylorSubConst (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (r : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hw : FiberSystems.IsArtinSchreierTower p r w) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) ∧ (∀ m, CoeffsMem O (taylorSubConst w m)) ∧
      FiberSystems.IsArtinSchreierTower p r (fun m => pushCoeffs O ξ (taylorSubConst w m)) := by
  induction hw with
  | base v hv =>
    have hX := isAutFixingOrigin_pushCoeffs_taylorRemainderAt O ξ hO hξ (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun a => by simp) hasIntegralCoeffs_X hv
    refine ⟨fun m => ⟨(hv.1.1 m).1, hv.2 m⟩, fun m => ?_, ?_⟩
    · rw [taylorSubConst_eq_taylorRemainderAt]; exact hX.1 m
    · have e : (fun m => pushCoeffs O ξ (taylorSubConst v m)) = fun m => pushCoeffs O ξ (taylorRemainderAt (B := fun a => (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
          (fun a => by simp) (v m)) := funext fun m => by rw [taylorSubConst_eq_taylorRemainderAt]
      rw [e]; exact FiberSystems.IsArtinSchreierTower.base _ hX.2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨hwi, hwm, ht⟩ := ih
    have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwi m).2
    have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) := fun m => (hwi m).1
    have hAi : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (artinSchreierComp p w a π b) := fun b => hasIntegralCoeffs_subst hw0 hwI (hasIntegralCoeffs_artinSchreierSubst a hπ1 b)
    have hV := isAutFixingOrigin_pushCoeffs_taylorRemainderAt O ξ hO hξ (constantCoeff_artinSchreierComp hw0 a π) hAi hv
    have key : ∀ m, CoeffsMem O (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) ∧
        pushCoeffs O ξ (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m) =
          subst (fun b => pushCoeffs O ξ (taylorSubConst w b))
            (subst (FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (pushCoeffs O ξ (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := by
      intro m
      rw [taylorSubConst_subst_subst_artinSchreierSubst hw0 a π v m]
      obtain ⟨h1, e1⟩ := coeffsMem_subst_and_pushCoeffs_subst O ξ (constantCoeff_artinSchreierIterated (p := p) a π) (coeffsMem_artinSchreierIterated O a π) (hV.1 m)
      obtain ⟨h2, e2⟩ := coeffsMem_subst_and_pushCoeffs_subst O ξ (constantCoeff_taylorSubConst w) hwm h1
      refine ⟨h2, ?_⟩
      rw [e2, e1]
      congr 2
      funext b
      exact pushCoeffs_artinSchreierIterated O ξ a π b
    refine ⟨fun m => ⟨hasIntegralCoeffs_subst hw0 hwI (hasIntegralCoeffs_subst (constantCoeff_artinSchreierSubst a π) (hasIntegralCoeffs_artinSchreierSubst a hπ1) (hv.1.1 m).1), ?_⟩,
      fun m => (key m).1, ?_⟩
    · rw [FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hw0, FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_artinSchreierSubst a π)]
      exact hv.2 m
    · have e : (fun m => pushCoeffs O ξ (taylorSubConst (fun m => subst w (subst (FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) m)) =
          fun m => subst (fun b => pushCoeffs O ξ (taylorSubConst w b))
            (subst (FiberSystems.artinSchreierSubst p a (ξ (algebraMap P O π)) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
              (pushCoeffs O ξ (taylorRemainderAt (constantCoeff_artinSchreierComp hw0 a π) (v m)))) := funext fun m => (key m).2
      rw [e]
      have hn := norm_apply_algebraMap O ξ hξ π
      exact FiberSystems.IsArtinSchreierTower.step r _ a _ _ ht (fun h => hπ0 (norm_eq_zero.1 (by rw [← hn, h, norm_zero])))
        (by rw [hn]; exact hπ1) hV.2

end

end Desingularization.LogResolution.DeckTransformations.ArtinSchreierIteration

end ArtinSchreierTowerOfTaylor

section TaylorExpansionTower

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem taylorExpansionIsTower {p : ℕ} [Fact p.Prime] : TaylorExpansionIsTower.{u} p := by
  intro j P Q _ _ _ _ _ O ξ hO hξ r w w' hw hw'0 hw'
  obtain ⟨-, hwm, ht⟩ := ArtinSchreierIteration.isArtinSchreierTower_pushCoeffs_taylorSubConst O ξ hO hξ r w hw
  convert ht using 1
  funext m
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, hw'0, ArtinSchreierIteration.coeff_pushCoeffs O ξ (hwm m 0)]
    have : (⟨coeff 0 (ArtinSchreierIteration.taylorSubConst w m), hwm m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (ArtinSchreierIteration.taylorSubConst w m) = 0
        rw [coeff_zero_eq_constantCoeff_apply, ArtinSchreierIteration.constantCoeff_taylorSubConst])
    rw [this, map_zero]
  · have hm := hwm m I
    rw [ArtinSchreierIteration.coeff_taylorSubConst, if_neg hI, sub_zero] at hm
    rw [hw' m I ⟨hasseDeriv I (w m), hm⟩ hI rfl, ArtinSchreierIteration.coeff_pushCoeffs O ξ (hwm m I)]
    congr 1
    apply Subtype.ext
    show hasseDeriv I (w m) = coeff I (ArtinSchreierIteration.taylorSubConst w m)
    rw [ArtinSchreierIteration.coeff_taylorSubConst, if_neg hI, sub_zero]

end Desingularization.LogResolution.DeckTransformations

end TaylorExpansionTower
