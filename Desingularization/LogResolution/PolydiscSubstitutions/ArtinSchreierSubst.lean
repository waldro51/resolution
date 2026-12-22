module

public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Desingularization.CompleteValuedFields.TranslateSubst
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section ArtinSchreierCoeffBounds

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem coeffNormLeOne_powerSeries_iff (f : PowerSeries Q) : CoeffNormLeOne f ↔ ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1 := by
  constructor
  · intro h n; exact h (Finsupp.single () n)
  · intro h I
    have : I = Finsupp.single () (I ()) := by ext; simp
    rw [this]; exact h (I ())

theorem norm_coeff_mul_le_of_coeffNormLeOne {a b : MvPowerSeries σ Q} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ I, ‖MvPowerSeries.coeff I a‖ ≤ A)
    (hb : CoeffNormLeOne b) : ∀ I, ‖MvPowerSeries.coeff I (a * b)‖ ≤ A := by
  classical
  intro I
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hA fun x _ => ?_
  rw [norm_mul]
  calc ‖MvPowerSeries.coeff x.1 a‖ * ‖MvPowerSeries.coeff x.2 b‖ ≤ A * 1 :=
        mul_le_mul (ha _) (hb _) (norm_nonneg _) hA
    _ = A := mul_one A

theorem coeffNormLeOne_mul {a b : MvPowerSeries σ Q} (ha : CoeffNormLeOne a) (hb : CoeffNormLeOne b) : CoeffNormLeOne (a * b) :=
  norm_coeff_mul_le_of_coeffNormLeOne zero_le_one ha hb

theorem coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ Q) := by
  classical
  intro I
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem coeffNormLeOne_pow {a : MvPowerSeries σ Q} (ha : CoeffNormLeOne a) (n : ℕ) : CoeffNormLeOne (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffNormLeOne_mul ih ha

theorem norm_coeff_sub_le {a b : MvPowerSeries σ Q} {A : ℝ} (ha : ∀ I, ‖MvPowerSeries.coeff I a‖ ≤ A)
    (hb : ∀ I, ‖MvPowerSeries.coeff I b‖ ≤ A) : ∀ I, ‖MvPowerSeries.coeff I (a - b)‖ ≤ A := by
  intro I; rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (by rw [norm_neg]; exact hb I))

theorem norm_coeff_C_mul_le {a : MvPowerSeries σ Q} {A : ℝ} (c : Q) (ha : ∀ I, ‖MvPowerSeries.coeff I a‖ ≤ A) :
    ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.C c * a)‖ ≤ ‖c‖ * A := by
  intro I; rw [MvPowerSeries.coeff_C_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (ha I) (norm_nonneg _)

theorem norm_coeff_C_le {A : ℝ} (c : Q) (hc : ‖c‖ ≤ A) (hA : 0 ≤ A) :
    ∀ I, ‖MvPowerSeries.coeff I (MvPowerSeries.C c : MvPowerSeries σ Q)‖ ≤ A := by
  classical
  intro I; rw [MvPowerSeries.coeff_C]; split_ifs
  · exact hc
  · simpa using hA

theorem norm_coeff_subst_le {a : MvPowerSeries σ Q} (ha : CoeffNormLeOne a) (ha0 : MvPowerSeries.constantCoeff a = 0)
    {f : PowerSeries Q} {A : ℝ} (hA : 0 ≤ A) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ A) :
    ∀ I, ‖MvPowerSeries.coeff I (PowerSeries.subst a f)‖ ≤ A := by
  classical
  intro I
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha0
  rw [PowerSeries.coeff_subst hs]
  have hfin := PowerSeries.coeff_subst_finite hs f I
  rw [finsum_eq_sum _ hfin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hA fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖PowerSeries.coeff d f‖ * ‖MvPowerSeries.coeff I (a ^ d)‖ ≤ A * 1 :=
        mul_le_mul (hf d) (coeffNormLeOne_pow ha d I) (norm_nonneg _) hA
    _ = A := mul_one A

end

section
variable {σ : Type} {Q : Type u} [Field Q] (p : ℕ) [hp : Fact p.Prime] [CharP Q p]

theorem charP_mvPowerSeries : CharP (MvPowerSeries σ Q) p :=
  charP_of_injective_algebraMap (algebraMap Q (MvPowerSeries σ Q)).injective p

theorem coeff_smul_pow_char (x : MvPowerSeries σ Q) (J : σ →₀ ℕ) :
    MvPowerSeries.coeff (p • J) (x ^ p) = MvPowerSeries.coeff J x ^ p := by
  rw [← MvPowerSeries.map_frobenius_expand p hp.out.ne_zero, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_smul, frobenius_def]

theorem coeff_pow_char_eq_zero_of_not_dvd (x : MvPowerSeries σ Q) {I : σ →₀ ℕ} {i : σ} (h : ¬ p ∣ I i) :
    MvPowerSeries.coeff I (x ^ p) = 0 := by
  rw [← MvPowerSeries.map_frobenius_expand p hp.out.ne_zero, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_of_not_dvd _ _ _ h, map_zero]

theorem eq_of_artinSchreier_eq_of_constantCoeff_eq {x x' : MvPowerSeries σ Q} {c : Q} (hc : c ≠ 0)
    (h : x ^ p - MvPowerSeries.C c * x = x' ^ p - MvPowerSeries.C c * x')
    (h0 : MvPowerSeries.constantCoeff x = MvPowerSeries.constantCoeff x') : x = x' := by
  have := charP_mvPowerSeries (σ := σ) (Q := Q) p
  set D := x - x' with hD
  have hDp : D ^ p = MvPowerSeries.C c * D := by
    rw [hD, sub_pow_char]; linear_combination h
  rw [← sub_eq_zero]
  ext I
  rw [map_zero]
  induction hn : I.degree using Nat.strong_induction_on generalizing I with
  | _ n ih =>
  by_cases hI : I = 0
  · subst hI
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
  have key : c * MvPowerSeries.coeff I D = 0 := by
    rw [← MvPowerSeries.coeff_C_mul, ← hDp]
    by_cases hall : ∀ i, p ∣ I i
    · set J : σ →₀ ℕ := Finsupp.mapRange (fun a => a / p) (by simp) I with hJ
      have hEqCharSmul : I = p • J := by
        ext i; simp only [hJ, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
        exact (Nat.mul_div_cancel' (hall i)).symm
      rw [hEqCharSmul, coeff_smul_pow_char, ih J.degree ?_ J rfl, zero_pow hp.out.ne_zero]
      have hJ0 : J ≠ 0 := by rintro h0; apply hI; rw [hEqCharSmul, h0, smul_zero]
      have hdeg : I.degree = p * J.degree := by rw [hEqCharSmul, map_nsmul, smul_eq_mul]
      have hpos : 0 < J.degree := by
        rcases Nat.eq_zero_or_pos J.degree with h1 | h1
        · exact absurd ((Finsupp.degree_eq_zero_iff J).1 h1) hJ0
        · exact h1
      rw [← hn, hdeg]
      have := hp.out.two_le
      nlinarith
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact coeff_pow_char_eq_zero_of_not_dvd p D hi
  rcases mul_eq_zero.1 key with h1 | h1
  · exact absurd h1 hc
  · exact h1

end

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (p : ℕ) [hp : Fact p.Prime]
  [CharP Q p]

theorem coeffNormLeOne_of_artinSchreier {x : MvPowerSeries σ Q} (hx : ∃ C : ℝ, ∀ I, ‖MvPowerSeries.coeff I x‖ ≤ C) {c : Q}
    (hc : ‖c‖ < 1) (hR : CoeffNormLeOne (x ^ p - MvPowerSeries.C c * x)) : CoeffNormLeOne x := by
  classical
  by_contra hne
  simp only [CoeffNormLeOne, not_forall, not_le] at hne
  obtain ⟨C, hC⟩ := hx
  obtain ⟨I0, hI0⟩ := hne
  have hbdd : BddAbove (Set.range fun I => ‖MvPowerSeries.coeff I x‖) :=
    ⟨C, by rintro _ ⟨I, rfl⟩; exact hC I⟩
  set s := ⨆ I, ‖MvPowerSeries.coeff I x‖ with hs
  have hle : ∀ I, ‖MvPowerSeries.coeff I x‖ ≤ s := fun I => le_ciSup hbdd I
  have hs1 : 1 < s := hI0.trans_le (hle I0)
  have hcs : ‖c‖ * s < s := by nlinarith [norm_nonneg c]
  have hm : max 1 (‖c‖ * s) < s := max_lt hs1 hcs
  obtain ⟨J, hJ⟩ := exists_lt_of_lt_ciSup hm
  have hJ1 : 1 < ‖MvPowerSeries.coeff J x‖ := (le_max_left _ _).trans_lt hJ
  have hpow : ‖MvPowerSeries.coeff J x‖ ≤ ‖MvPowerSeries.coeff J x‖ ^ p :=
    le_self_pow₀ hJ1.le hp.out.ne_zero
  have hb : ‖c * MvPowerSeries.coeff (p • J) x‖ < ‖MvPowerSeries.coeff J x ^ p‖ := by
    rw [norm_mul, norm_pow]
    calc ‖c‖ * ‖MvPowerSeries.coeff (p • J) x‖ ≤ ‖c‖ * s :=
          mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)
      _ ≤ max 1 (‖c‖ * s) := le_max_right _ _
      _ < _ := hJ
      _ ≤ _ := hpow
  have hR' := hR (p • J)
  rw [map_sub, coeff_smul_pow_char, MvPowerSeries.coeff_C_mul] at hR'
  have h3 := IsUltrametricDist.norm_add_le_max (MvPowerSeries.coeff J x ^ p - c * MvPowerSeries.coeff (p • J) x)
    (c * MvPowerSeries.coeff (p • J) x)
  rw [sub_add_cancel] at h3
  have h4 : ‖MvPowerSeries.coeff J x ^ p‖ ≤ 1 := by
    rcases le_max_iff.1 h3 with h5 | h5
    · exact h5.trans hR'
    · exact absurd h5 (not_le.2 hb)
  rw [norm_pow] at h4
  linarith

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierCoeffBounds

section PowerSeriesMvFinOneEquiv

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P]

def unitEquivFinOne : Unit ≃ Fin 1 := finOneEquiv.symm

noncomputable def powerSeriesAlgEquivMvFinOne : PowerSeries P ≃ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P := MvPowerSeries.renameEquiv P unitEquivFinOne

theorem finsupp_fin_one_eq_single (J : Fin 1 →₀ ℕ) : J = Finsupp.single 0 (J 0) :=
  Finsupp.ext fun i => by fin_cases i; simp

theorem finsupp_unit_eq_single (J : Unit →₀ ℕ) : J = Finsupp.single () (J ()) := by
  ext; simp

theorem coeff_powerSeriesAlgEquivMvFinOne (f : PowerSeries P) (J : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff J (powerSeriesAlgEquivMvFinOne f) = PowerSeries.coeff (J 0) f := by
  obtain ⟨n, rfl⟩ : ∃ n, J = Finsupp.single 0 n := ⟨J 0, finsupp_fin_one_eq_single J⟩
  have h1 : (Finsupp.single 0 n : Fin 1 →₀ ℕ) =
      Finsupp.embDomain unitEquivFinOne.toEmbedding (Finsupp.single () n) := by
    rw [Finsupp.embDomain_single]; rfl
  rw [Finsupp.single_eq_same, h1]
  exact MvPowerSeries.coeff_embDomain_rename unitEquivFinOne.toEmbedding f _

theorem powerSeriesAlgEquivMvFinOne_C (a : P) : powerSeriesAlgEquivMvFinOne (PowerSeries.C a) = MvPowerSeries.C a := by
  ext J; rw [coeff_powerSeriesAlgEquivMvFinOne, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  rw [finsupp_fin_one_eq_single J]; simp

theorem powerSeriesAlgEquivMvFinOne_X : powerSeriesAlgEquivMvFinOne (PowerSeries.X : PowerSeries P) = MvPowerSeries.X 0 := by
  ext J; rw [coeff_powerSeriesAlgEquivMvFinOne, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  rw [finsupp_fin_one_eq_single J]; simp

theorem hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff (f : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesAlgEquivMvFinOne f) ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  constructor
  · rintro ⟨C, hC⟩; refine ⟨C, fun I => ?_⟩
    have := hC (Finsupp.single 0 (I ()))
    rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same] at this
    rwa [finsupp_unit_eq_single I]
  · rintro ⟨C, hC⟩; refine ⟨C, fun I => ?_⟩
    rw [coeff_powerSeriesAlgEquivMvFinOne]; exact hC _

theorem hasIntegralCoeffs_powerSeriesAlgEquivMvFinOne_iff (f : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (powerSeriesAlgEquivMvFinOne f) ↔ CoeffNormLeOne f := by
  constructor
  · intro h I
    have := h (Finsupp.single 0 (I ()))
    rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same] at this
    rwa [finsupp_unit_eq_single I]
  · intro h I; rw [coeff_powerSeriesAlgEquivMvFinOne]; exact h _

noncomputable def natEquivFinsuppFinOne : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun n := Finsupp.single 0 n
  invFun d := d 0
  left_inv n := by simp
  right_inv d := (finsupp_fin_one_eq_single d).symm

theorem powerSeriesAlgEquivMvFinOne_subst {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries P) :
    powerSeriesAlgEquivMvFinOne (PowerSeries.subst a f) = MvPowerSeries.subst (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne a) (powerSeriesAlgEquivMvFinOne f) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have ha' : MvPowerSeries.constantCoeff (powerSeriesAlgEquivMvFinOne a) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesAlgEquivMvFinOne]; simpa using ha
  have hs' : MvPowerSeries.HasSubst (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne a) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => ha'
  ext J
  rw [coeff_powerSeriesAlgEquivMvFinOne, PowerSeries.coeff_subst' hs, MvPowerSeries.coeff_subst hs',
    ← finsum_comp_equiv natEquivFinsuppFinOne]
  refine finsum_congr fun n => ?_
  simp only [natEquivFinsuppFinOne, Equiv.coe_fn_mk, smul_eq_mul]
  rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same, Finsupp.prod_single_index (by simp), ← map_pow, coeff_powerSeriesAlgEquivMvFinOne]

end

section
variable {P : Type u} [NormedField P]

theorem coeff_X_add_C_pow (c : P) (n m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.X + PowerSeries.C c) ^ n) = c ^ (n - m) * (n.choose m : P) := by
  have : ((PowerSeries.X + PowerSeries.C c) ^ n : PowerSeries P) =
      (((Polynomial.X + Polynomial.C c) ^ n : Polynomial P) : PowerSeries P) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

theorem powerSeriesAlgEquivMvFinOne_taylorShift (c : P) (f : PowerSeries P) :
    powerSeriesAlgEquivMvFinOne (taylorShift c f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (powerSeriesAlgEquivMvFinOne f) := by
  ext J
  rw [coeff_powerSeriesAlgEquivMvFinOne, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, taylorShift, PowerSeries.coeff_mk, ← natEquivFinsuppFinOne.tsum_eq]
  set m := J 0
  have hJ : J = Finsupp.single 0 m := finsupp_fin_one_eq_single J
  have hterm : ∀ n, MvPowerSeries.coeff (natEquivFinsuppFinOne n) (powerSeriesAlgEquivMvFinOne f) *
      MvPowerSeries.coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (natEquivFinsuppFinOne n))
      = PowerSeries.coeff n f * (c ^ (n - m) * (n.choose m : P)) := by
    intro n
    simp only [natEquivFinsuppFinOne, Equiv.coe_fn_mk, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same, Finsupp.prod_single_index (by simp)]
    have h2 : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun _ : Fin 1 => c) 0) ^ n = powerSeriesAlgEquivMvFinOne ((PowerSeries.X + PowerSeries.C c) ^ n) := by
      rw [map_pow, map_add, powerSeriesAlgEquivMvFinOne_X, powerSeriesAlgEquivMvFinOne_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, add_comm]
    rw [h2, coeff_powerSeriesAlgEquivMvFinOne, coeff_X_add_C_pow]
  simp_rw [hterm]
  have hinj : Function.Injective fun l : ℕ => l + m := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun n => PowerSeries.coeff n f * (c ^ (n - m) * (n.choose m : P)))]
  · refine tsum_congr fun l => ?_
    rw [Nat.add_sub_cancel]
    ring
  · intro n hn
    by_contra hr
    apply hn
    have hlt : n < m := by
      by_contra hge; exact hr ⟨n - m, by simp only; omega⟩
    simp [Nat.choose_eq_zero_of_lt hlt]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end PowerSeriesMvFinOneEquiv

section TaylorShift

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem constantCoeff_powerSeriesAlgEquivMvFinOne (f : PowerSeries P) :
    MvPowerSeries.constantCoeff (powerSeriesAlgEquivMvFinOne f) = PowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesAlgEquivMvFinOne]; simp

theorem isAdmissibleSubst_translateSubst {c : P} (hc : ‖c‖ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖c‖ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => c) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hc.le fun _ => le_rfl

theorem taylorShift_add {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorShift c (f + g) = taylorShift c f + taylorShift c g := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [map_add, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, map_add,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 hf) ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff g).2 hg)]

theorem taylorShift_mul {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorShift c (f * g) = taylorShift c f * taylorShift c g := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [map_mul, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_taylorShift, map_mul,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 hf) ((hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff g).2 hg)]

theorem taylorShift_C (c a : P) : taylorShift c (PowerSeries.C a) = PowerSeries.C a := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

theorem taylorShift_X (c : P) : taylorShift c (PowerSeries.X : PowerSeries P) = PowerSeries.C c + PowerSeries.X := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, map_add, powerSeriesAlgEquivMvFinOne_C, powerSeriesAlgEquivMvFinOne_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

theorem taylorShift_sub {c : P} (hc : ‖c‖ < 1) {f g : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    taylorShift c (f - g) = taylorShift c f - taylorShift c g := by
  rw [eq_sub_iff_add_eq, ← taylorShift_add hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg, sub_add_cancel]

theorem taylorShift_pow {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    taylorShift c (f ^ n) = taylorShift c f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact taylorShift_C c 1
  | succ n ih => rw [pow_succ, taylorShift_mul hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

theorem taylorShift_C_mul {c : P} (hc : ‖c‖ < 1) (a : P) {f : PowerSeries P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    taylorShift c (PowerSeries.C a * f) = PowerSeries.C a * taylorShift c f := by
  rw [taylorShift_mul hc (f := PowerSeries.C a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a) hf, taylorShift_C]

theorem norm_coeff_taylorShift_le {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ∀ n, ‖PowerSeries.coeff n (taylorShift c f)‖ ≤ B := by
  intro n
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesAlgEquivMvFinOne f) := (hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 ⟨B, fun I => by rw [finsupp_unit_eq_single I]; exact hf _⟩
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc.le hF) (Finsupp.single 0 n)
  have e1 : PowerSeries.coeff n (taylorShift c f) =
      MvPowerSeries.coeff (Finsupp.single 0 n) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (powerSeriesAlgEquivMvFinOne f)) := by
    rw [← powerSeriesAlgEquivMvFinOne_taylorShift, coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same]
  rw [e1]
  refine h1.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_translateSubst hc) (norm_nonneg c) hc.le hF).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB fun I => ?_))
  rw [coeff_powerSeriesAlgEquivMvFinOne]; exact hf _

theorem coeffNormLeOne_taylorShift {c : P} (hc : ‖c‖ < 1) {f : PowerSeries P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (taylorShift c f) :=
  (coeffNormLeOne_powerSeries_iff _).2 (norm_coeff_taylorShift_le hc zero_le_one ((coeffNormLeOne_powerSeries_iff f).1 hf))

theorem hasBoundedCoeffs_of_coeffNormLeOne {σ : Type} {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

theorem norm_constantCoeff_taylorShift_le {e : PowerSeries P} (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (S₀ : P) (hS : ‖S₀‖ ≤ 1) : ‖PowerSeries.constantCoeff (taylorShift S₀ e)‖ ≤ ‖S₀‖ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorShift, PowerSeries.coeff_mk]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun l => ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, he0]
  · rw [norm_mul, norm_mul, norm_pow, add_zero, Nat.choose_zero_right, Nat.cast_one, norm_one, one_mul]
    calc ‖PowerSeries.coeff l e‖ * ‖S₀‖ ^ l ≤ 1 * ‖S₀‖ ^ 1 :=
          mul_le_mul ((coeffNormLeOne_powerSeries_iff e).1 he l) (pow_le_pow_of_le_one (norm_nonneg _) hS hl)
            (by positivity) zero_le_one
      _ = ‖S₀‖ := by ring

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem coeffNormLeOne_taylorShift_sub_constantCoeff {e : PowerSeries P} (he : CoeffNormLeOne e) {S₀ : P} (hS : ‖S₀‖ < 1) :
    CoeffNormLeOne (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) := by
  have h1 := coeffNormLeOne_taylorShift hS he
  refine norm_coeff_sub_le h1 (norm_coeff_C_le _ ?_ zero_le_one)
  have := h1 0
  rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at this

theorem constantCoeff_taylorShift_sub_C_constantCoeff (S₀ : P) (e : PowerSeries P) :
    PowerSeries.constantCoeff (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) = 0 := by
  simp

theorem taylorShift_subst {e f : PowerSeries P} (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {S₀ : P} (hS : ‖S₀‖ < 1) :
    taylorShift S₀ (PowerSeries.subst e f) =
      PowerSeries.subst (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e)))
        (taylorShift (PowerSeries.constantCoeff (taylorShift S₀ e)) f) := by
  set a := PowerSeries.constantCoeff (taylorShift S₀ e) with ha_def
  have ha : ‖a‖ ≤ ‖S₀‖ := norm_constantCoeff_taylorShift_le he he0 S₀ hS.le
  have ha1 : ‖a‖ < 1 := ha.trans_lt hS
  set e' := taylorShift S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_taylorShift_sub_C_constantCoeff S₀ e
  have he'i : CoeffNormLeOne e' := coeffNormLeOne_taylorShift_sub_constantCoeff he hS
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesAlgEquivMvFinOne f) := (hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff f).2 hf
  set ρ := ‖S₀‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hAdmissibleSubst : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne e) := fun _ => ⟨(hasIntegralCoeffs_powerSeriesAlgEquivMvFinOne_iff e).2 he, by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he0, norm_zero]; exact hρ0⟩
  have hAE' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne e') := fun _ => ⟨(hasIntegralCoeffs_powerSeriesAlgEquivMvFinOne_iff e').2 he'i, by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he'0, norm_zero]; exact hρ0⟩
  have hAR : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => S₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hS.le fun _ => le_rfl
  have hAa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hS.le fun _ => ha
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift, powerSeriesAlgEquivMvFinOne_subst he0, powerSeriesAlgEquivMvFinOne_subst he'0, powerSeriesAlgEquivMvFinOne_taylorShift,
    ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun _ => by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he0]), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun _ => by rw [constantCoeff_powerSeriesAlgEquivMvFinOne, he'0]),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAR hAdmissibleSubst hρ0 hS hF, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAE' hAa hρ0 hS hF]
  congr 1; funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hAE' hρ0 hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, ← powerSeriesAlgEquivMvFinOne_taylorShift, he'_def, map_sub,
    powerSeriesAlgEquivMvFinOne_C]
  ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end TaylorShift

section UnivariateSubst

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {R : Type u} [CommRing R]

theorem constantCoeff_subst {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hf : f = PowerSeries.C (PowerSeries.constantCoeff f) + (f - PowerSeries.C (PowerSeries.constantCoeff f)) := by ring
  conv_lhs => rw [hf]
  rw [PowerSeries.subst_add hs, PowerSeries.subst_C, map_add, MvPowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_subst_eq_zero ha _ (by simp), add_zero]

theorem subst_C {a : MvPowerSeries σ R} (r : R) :
    PowerSeries.subst a (PowerSeries.C r) = MvPowerSeries.C r := PowerSeries.subst_C r

theorem subst_C_mul {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0) (r : R)
    (f : PowerSeries R) :
    PowerSeries.subst a (PowerSeries.C r * f) = MvPowerSeries.C r * PowerSeries.subst a f := by
  rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero ha), subst_C]

theorem map_subst {S : Type u} [CommRing S] {a : PowerSeries R} (ha : PowerSeries.HasSubst a) (h : R →+* S)
    (f : PowerSeries R) :
    PowerSeries.map h (PowerSeries.subst a f) = PowerSeries.subst (PowerSeries.map h a) (PowerSeries.map h f) :=
  PowerSeries.map_subst ha f

end

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P] [IsUltrametricDist Q]

theorem norm_coeff_map_le_of_isIsometric {i : P →+* Q} (hi : Desingularization.LogResolution.FiberSystems.IsIsometric i) {f : PowerSeries P} {B : ℝ}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : ∀ n, ‖PowerSeries.coeff n (PowerSeries.map i f)‖ ≤ B := by
  intro n
  rw [PowerSeries.coeff_map, hi]
  exact hf n

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem coeffNormLeOne_sum_C_mul_X_pow (a : ℕ → P) (ha : ∀ i, ‖a i‖ ≤ 1) (N : ℕ) :
    CoeffNormLeOne (∑ i : Fin N, PowerSeries.C (a i.1) * PowerSeries.X ^ i.1 : PowerSeries P) := by
  classical
  rw [coeffNormLeOne_powerSeries_iff]
  intro k
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [PowerSeries.coeff_C_mul_X_pow]
  split_ifs
  · exact ha _
  · simp

theorem coeffNormLeOne_substInvOfIsUnit {q : PowerSeries P} (hq : CoeffNormLeOne q)
    (hu : IsUnit (PowerSeries.coeff 1 q)) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) :
    CoeffNormLeOne (PowerSeries.substInvOfIsUnit q hu) := by
  let _ := hu.invertible
  rw [PowerSeries.substInvOfIsUnit_eq_substInv, coeffNormLeOne_powerSeries_iff]
  have hinv : ‖⅟(PowerSeries.coeff 1 q)‖ = 1 := by rw [invOf_eq_inv, norm_inv, hq1, inv_one]
  have key : ∀ n, ‖PowerSeries.substInvFun q n‖ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    match n, ih with
    | 0, _ => simp [PowerSeries.substInvFun]
    | 1, _ => simp [PowerSeries.substInvFun, hq1]
    | n + 2, ih =>
      rw [PowerSeries.substInvFun]
      swap
      · omega
      rw [norm_mul, norm_neg, hinv, one_mul]
      have hB := coeffNormLeOne_sum_C_mul_X_pow (fun i => if i < n + 2 then PowerSeries.substInvFun q i else 0)
        (fun i => by split_ifs with h; exacts [ih i h, by simp]) (n + 1 + 1)
      have heq : (∑ i : Fin (n + 1 + 1), PowerSeries.C (PowerSeries.substInvFun q i.1) * PowerSeries.X ^ i.1 : PowerSeries P) =
          ∑ i : Fin (n + 1 + 1), PowerSeries.C ((fun i => if i < n + 2 then PowerSeries.substInvFun q i else 0) i.1) *
            PowerSeries.X ^ i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [if_pos i.2]
      have hB0 : MvPowerSeries.constantCoeff
          (∑ i : Fin (n + 1 + 1), PowerSeries.C (PowerSeries.substInvFun q i.1) * PowerSeries.X ^ i.1 : PowerSeries P) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases Nat.eq_zero_or_pos i.1 with h | h
        · rw [h]; simp [PowerSeries.substInvFun]
        · rw [map_mul, map_pow, show MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries P) = 0 from
            PowerSeries.constantCoeff_X, zero_pow h.ne', mul_zero]
      rw [← heq] at hB
      have := norm_coeff_subst_le hB hB0 zero_le_one ((coeffNormLeOne_powerSeries_iff q).1 hq) (Finsupp.single () (n + 1 + 1))
      exact this
  intro n
  rw [PowerSeries.substInv, PowerSeries.coeff_mk]
  exact key n

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end UnivariateSubst

section ArtinSchreierSubst

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime]

theorem exists_norm_coeff_eq_one_and_coeff_one_ne_zero {q e : PowerSeries P} {γ : P} (hq : CoeffNormLeOne q) (hq0 : PowerSeries.constantCoeff q = 0)
    (he : CoeffNormLeOne e) (he0 : PowerSeries.constantCoeff e = 0)
    (hγ0 : γ ≠ 0) (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) :
    (∃ n, ‖PowerSeries.coeff n e‖ = 1) ∧ PowerSeries.coeff 1 e ≠ 0 := by
  classical
  have hp1 : p ≠ 1 := hp.out.one_lt.ne'
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.2 hq0
  have hrc : ∀ n, PowerSeries.coeff n r = PowerSeries.coeff (n + 1) q := fun n => by
    rw [hr, PowerSeries.coeff_succ_X_mul]
  have hri : ∀ n, ‖PowerSeries.coeff n r‖ ≤ 1 := fun n => by rw [hrc]; exact (coeffNormLeOne_powerSeries_iff q).1 hq _
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hs : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0'
  set R := PowerSeries.subst e r with hRdef
  have hR : ∀ n, ‖PowerSeries.coeff n R‖ ≤ 1 := fun n => norm_coeff_subst_le he he0' zero_le_one hri _
  have hR0 : PowerSeries.coeff 0 R = PowerSeries.coeff 1 q := by
    rw [← hrc 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_subst he0' r
  have hu : e * R = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X := by
    rw [← K2, hr, PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
  obtain ⟨e₁, he₁⟩ := PowerSeries.X_dvd_iff.2 he0
  have h1 : PowerSeries.coeff 1 e * PowerSeries.coeff 1 q = -γ := by
    have := congrArg (PowerSeries.coeff 1) hu
    have he1 : PowerSeries.coeff 1 e = PowerSeries.constantCoeff e₁ := by
      rw [he₁, ← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← hR0, he1, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_succ_X_mul, zero_add, ← mul_assoc, ← he₁, this, map_sub, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (Ne.symm hp1)]
    simp
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra hne
    push Not at hne
    have hlt : ∀ n, ‖PowerSeries.coeff n e‖ < 1 := fun n =>
      lt_of_le_of_ne ((coeffNormLeOne_powerSeries_iff e).1 he n) (hne n)
    have hcp := congrArg (PowerSeries.coeff p) hu
    rw [map_sub, PowerSeries.coeff_X_pow_self, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg hp1, mul_zero, sub_zero,
      PowerSeries.coeff_mul] at hcp
    obtain ⟨x, -, hx⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (⟨(0, p), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal p : Finset (ℕ × ℕ)).Nonempty)
      (fun x : ℕ × ℕ => PowerSeries.coeff x.1 e * PowerSeries.coeff x.2 R)
    rw [hcp, norm_one, norm_mul] at hx
    have := mul_le_mul_of_nonneg_left (hR x.2) (norm_nonneg (PowerSeries.coeff x.1 e))
    linarith [hlt x.1]
  · rw [h0, zero_mul] at h1
    exact hγ0 (neg_eq_zero.1 h1.symm)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem exists_subst_eq_of_artinSchreier_eq {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : CoeffNormLeOne q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X))
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q) (hi : Desingularization.LogResolution.FiberSystems.IsIsometric i) (σ : Type) [Fintype σ]
    (x f : MvPowerSeries σ Q) (hx : CoeffNormLeOne x) (hx0 : MvPowerSeries.constantCoeff x = i (PowerSeries.constantCoeff y))
    (hf : CoeffNormLeOne f) (hf0 : MvPowerSeries.constantCoeff f = 0)
    (hxeq : x ^ p - MvPowerSeries.C (i π ^ (p - 1)) * x = PowerSeries.subst f (PowerSeries.map i H)) :
    ∃ θ : MvPowerSeries σ Q, CoeffNormLeOne θ ∧ MvPowerSeries.constantCoeff θ = 0 ∧
      PowerSeries.subst θ (PowerSeries.map i e) = f ∧ PowerSeries.subst θ (PowerSeries.map i y) = x := by
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  haveI : CharP (MvPowerSeries σ Q) p := charP_mvPowerSeries p
  have hβ0 : β ≠ 0 := by rintro rfl; rw [mul_zero] at hγ; exact hρ0 hγ.symm
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  have hu : IsUnit (PowerSeries.coeff 1 q) := by
    refine Ne.isUnit fun h0 => ?_; rw [h0, norm_zero] at hq1; exact zero_ne_one hq1
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLq : PowerSeries.subst q L = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left q hq0 hu
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hse : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0'
  have hsq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  have heL : e = PowerSeries.subst (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) L := by
    rw [← K2, ← PowerSeries.subst_comp_subst_apply hsq hse, hLq, PowerSeries.subst_X hse]
  set Tg := PowerSeries.subst f (PowerSeries.map i g) with hTg
  set Tq := PowerSeries.subst f (PowerSeries.map i q) with hTq
  set TH := PowerSeries.subst f (PowerSeries.map i H) with hTH
  have hK1 : MvPowerSeries.C (i c) * TH = MvPowerSeries.C (i κ) ^ p - MvPowerSeries.C (i κ) + (Tg ^ p - Tg) +
      MvPowerSeries.C (i β) * Tq := by
    have h := congrArg (fun F => PowerSeries.subst f (PowerSeries.map i F)) K1
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.map_C, PowerSeries.subst_add hsf,
      PowerSeries.subst_sub hsf, PowerSeries.subst_mul hsf, PowerSeries.subst_pow hsf, subst_C] at h
    rw [← hTg, ← hTq, ← hTH] at h
    exact h
  have hxe : x ^ p - MvPowerSeries.C (i π) ^ (p - 1) * x = TH := by rw [← map_pow]; exact hxeq
  set A := MvPowerSeries.C (σ := σ) (i π)⁻¹ with hA
  set w := A * x - Tg - MvPowerSeries.C (i κ) with hw
  set θ := MvPowerSeries.C (σ := σ) (i ρ)⁻¹ * w with hθ
  have hiπ : i π ≠ 0 := (map_ne_zero i).2 hπ
  have hiρ : i ρ ≠ 0 := (map_ne_zero i).2 hρ0
  have hiβ : i β ≠ 0 := (map_ne_zero i).2 hβ0
  have s1 : MvPowerSeries.C (σ := σ) (i c) * MvPowerSeries.C (i π) ^ (p - 1) = A := by
    rw [← map_pow, ← map_mul, hA]; congr 1
    have : i c * i π ^ p = 1 := by rw [← map_pow, ← map_mul, hc, map_one]
    have hp1 : p = p - 1 + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
    rw [hp1, pow_succ] at this
    field_simp
    linear_combination this
  have s2 : A ^ p = MvPowerSeries.C (σ := σ) (i c) := by
    rw [hA, ← map_pow]; congr 1
    have : i c * i π ^ p = 1 := by rw [← map_pow, ← map_mul, hc, map_one]
    rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left this).symm
  have hwp : w ^ p - w = MvPowerSeries.C (i β) * Tq := by
    have hfr : w ^ p = A ^ p * x ^ p - Tg ^ p - MvPowerSeries.C (i κ) ^ p := by
      rw [hw, sub_pow_char, sub_pow_char, mul_pow]
    rw [hfr, s2]
    linear_combination MvPowerSeries.C (σ := σ) (i c) * hxe + hK1 + x * s1
  have s3 : MvPowerSeries.C (σ := σ) (i ρ)⁻¹ ^ p = MvPowerSeries.C (i β)⁻¹ := by
    rw [← map_pow, inv_pow, ← map_pow, hρ]
  have s4 : MvPowerSeries.C (σ := σ) (i γ) * MvPowerSeries.C (i ρ)⁻¹ = MvPowerSeries.C (i β)⁻¹ := by
    rw [← map_mul]; congr 1
    have : i γ * i β = i ρ := by rw [← map_mul, hγ]
    field_simp; linear_combination this
  have s5 : MvPowerSeries.C (σ := σ) (i β)⁻¹ * MvPowerSeries.C (i β) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hiβ, map_one]
  have hθeq : θ ^ p - MvPowerSeries.C (i γ) * θ = Tq := by
    rw [hθ, mul_pow]
    linear_combination w ^ p * s3 - w * s4 + MvPowerSeries.C (σ := σ) (i β)⁻¹ * hwp + Tq * s5
  have hTgB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Tg := ⟨B, norm_coeff_subst_le hf hf0 hB (norm_coeff_map_le_of_isIsometric hi hg)⟩
  have hTqI : CoeffNormLeOne Tq := norm_coeff_subst_le hf hf0 zero_le_one (norm_coeff_map_le_of_isIsometric hi ((coeffNormLeOne_powerSeries_iff q).1 hq))
  have hθB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs θ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) ⟨1, hx⟩) hTgB) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
  have hθI : CoeffNormLeOne θ := coeffNormLeOne_of_artinSchreier p hθB (c := i γ) (by rw [hi]; exact hγ1) (by rw [hθeq]; exact hTqI)
  have hg0 : PowerSeries.constantCoeff (PowerSeries.subst e g) = PowerSeries.constantCoeff g := constantCoeff_subst he0' g
  have hy0 : PowerSeries.constantCoeff y = π * (PowerSeries.constantCoeff g + κ) := by
    rw [K3, map_mul, map_add, map_add, map_mul, hg0, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero]
  have hTg0 : MvPowerSeries.constantCoeff Tg = i (PowerSeries.constantCoeff g) := by
    rw [hTg, constantCoeff_subst hf0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hθ0 : MvPowerSeries.constantCoeff θ = 0 := by
    rw [hθ, hw, hA]
    simp only [map_mul, map_sub, MvPowerSeries.constantCoeff_C, hx0, hTg0, hy0, map_add]
    field_simp
    ring
  have hsθ : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero hθ0
  have hsU : PowerSeries.HasSubst (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X : PowerSeries P) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hp.out.ne_zero])
  have hsU' : PowerSeries.HasSubst
      (PowerSeries.map i (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X : PowerSeries P)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hp.out.ne_zero])
  have hsq' : PowerSeries.HasSubst (PowerSeries.map i q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, map_zero])
  have hU : PowerSeries.subst θ (PowerSeries.map i (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)) =
      θ ^ p - MvPowerSeries.C (i γ) * θ := by
    rw [map_sub, map_pow, map_mul, PowerSeries.map_X, PowerSeries.map_C, PowerSeries.subst_sub hsθ,
      PowerSeries.subst_pow hsθ, subst_C_mul hθ0, PowerSeries.subst_X hsθ]
  have hmapL : PowerSeries.subst (PowerSeries.map i q) (PowerSeries.map i L) = PowerSeries.X := by
    rw [← map_subst hsq, hLq, PowerSeries.map_X]
  have hE : PowerSeries.subst θ (PowerSeries.map i e) = f := by
    rw [heL, map_subst hsU, PowerSeries.subst_comp_subst_apply hsU' hsθ, hU, hθeq, hTq,
      ← PowerSeries.subst_comp_subst_apply hsq' hsf, hmapL, PowerSeries.subst_X hsf]
  refine ⟨θ, hθI, hθ0, hE, ?_⟩
  have hse' : PowerSeries.HasSubst (PowerSeries.map i e) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, he0, map_zero])
  have hmy : PowerSeries.map i y = PowerSeries.C (i π) * (PowerSeries.subst (PowerSeries.map i e)
      (PowerSeries.map i g) + PowerSeries.C (i κ) + PowerSeries.C (i ρ) * PowerSeries.X) := by
    rw [K3, map_mul, map_add, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C,
      PowerSeries.map_X, map_subst hse]
  have s6 : MvPowerSeries.C (σ := σ) (i ρ) * MvPowerSeries.C (i ρ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hiρ, map_one]
  have s7 : MvPowerSeries.C (σ := σ) (i π) * A = 1 := by
    rw [hA, ← map_mul, mul_inv_cancel₀ hiπ, map_one]
  rw [hmy, subst_C_mul hθ0, PowerSeries.subst_add hsθ, PowerSeries.subst_add hsθ, subst_C, subst_C_mul hθ0,
    PowerSeries.subst_X hsθ, PowerSeries.subst_comp_subst_apply hse' hsθ, hE, ← hTg, hθ]
  linear_combination MvPowerSeries.C (σ := σ) (i π) * w * s6 + x * s7

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierSubst
