module

public import Desingularization.CompleteValuedFields.IntegralPerturbation
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
public import Mathlib.Analysis.Normed.Field.Ultra

@[expose] public section

section PowerSeriesTranslation

section ArtinSchreierSubstitution

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j)

lemma coeff_expandExponent_comp_expandVar (hp : 1 ≤ p) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G) = coeff I G := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  rw [tsum_eq_single I]
  · rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial, if_pos rfl, mul_one]
  · intro I' hI'
    rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial, if_neg (fun h => hI' (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent_injective p a hp h).symm), mul_zero]

lemma expandExponent_apply_self (I : Fin j →₀ ℕ) (hp : 1 ≤ p) : Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I a = p * I a := by
  simp [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.add_sub_one_mul_self_eq_mul hp]

lemma coeff_comp_expandVar_eq_zero_of_not_dvd (hp : 1 ≤ p) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {J : Fin j →₀ ℕ} (hJ : ¬ p ∣ J a) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G) = 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have : ∀ I, coeff I G * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) I) = 0 := fun I => by
    rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial, if_neg, mul_zero]
    intro h; apply hJ; rw [h, expandExponent_apply_self a I hp]; exact dvd_mul_right _ _
  simp [this]

noncomputable def sectionModExponent (m : ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => coeff (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I + Finsupp.single a m) F

lemma coeff_sectionModExponent (m : ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (sectionModExponent (p := p) a m F) = coeff (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a I + Finsupp.single a m) F := rfl

lemma coeff_X_pow_mul_eq_ite (m : ℕ) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (J : Fin j →₀ ℕ) :
    coeff J ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m * H) =
      if Finsupp.single a m ≤ J then coeff (J - Finsupp.single a m) H else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]

lemma eq_sum_X_pow_mul_comp_expandVar (hp : 1 ≤ p) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    F = ∑ m ∈ Finset.range p, (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (sectionModExponent (p := p) a m F) := by
  classical
  ext J
  rw [map_sum]
  simp only [coeff_X_pow_mul_eq_ite]
  set r := J a % p
  set q := J a / p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have hJ : J a = p * q + r := (Nat.div_add_mod (J a) p).symm
  rw [Finset.sum_eq_single r]
  · have hle : Finsupp.single a r ≤ J := by
      intro b; simp only [Finsupp.single_apply]; split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    rw [if_pos hle]
    have hI0 : J - Finsupp.single a r = Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent p a (J.update a q) := by
      refine Finsupp.ext fun (b : Fin j) => ?_
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandExponent, Finsupp.add_apply,
        Finsupp.update_apply]
      by_cases hb : a = b
      · subst hb; simp; rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.add_sub_one_mul_self_eq_mul hp]; omega
      · simp [hb, Ne.symm hb]
    rw [hI0, coeff_expandExponent_comp_expandVar a hp, coeff_sectionModExponent, ← hI0, tsub_add_cancel_of_le hle]
  · intro m hm hmr
    split_ifs with hle
    · apply coeff_comp_expandVar_eq_zero_of_not_dvd a hp
      have hma : m ≤ J a := by have := hle a; simpa using this
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      intro hd
      have hm' : m < p := Finset.mem_range.1 hm
      obtain ⟨k, hk⟩ := hd
      have e1 : J a = m + p * k := by omega
      have e2 : (m + p * k) % p = m := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hm'
      apply hmr
      show m = J a % p
      rw [e1, e2]
    · rfl
  · intro h; exact absurd (Finset.mem_range.2 hr) h

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j)

lemma norm_coeff_sectionModExponent_le {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (sectionModExponent (p := p) a m F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF _

lemma hasBoundedCoeffs_sectionModExponent {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sectionModExponent (p := p) a m F) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (norm_coeff_sectionModExponent_le a hF m)

lemma supNorm_sectionModExponent_le {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (sectionModExponent (p := p) a m F) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (norm_coeff_sectionModExponent_le a hF m)

lemma norm_coeff_comp_expandVar_le (hp : 1 ≤ p) {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G) (fun I => ?_)
  rw [Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.monomialSubst_expandVar p a hp, coeff_monomial]
  split_ifs
  · rw [mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I
  · rw [mul_zero, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G

lemma hasIntegralCoeffs_X_pow (m : Fin j) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ n) := by
  induction n with
  | zero => simpa using Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_one
  | succ n ih => rw [pow_succ]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul ih (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m)

lemma isIntegralPerturbation_artinSchreierSubst {π : P} (hπ : ‖π‖ ≤ 1) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation (π ^ (p - 1)) (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a m) := by
  have hc : ‖π ^ (p - 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
  have hXp : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p) := hasIntegralCoeffs_X_pow m p
  unfold Desingularization.LogResolution.FiberSystems.artinSchreierSubst Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar
  split_ifs with h
  · refine ⟨?_, hXp, -X m, fun I => by rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m I, by ring⟩
    rw [sub_eq_add_neg]
    exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hXp (fun I => by rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C hc) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) I)
  · exact ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, 0, fun I => by simp, by simp⟩

lemma isAdmissibleSubst_zero_artinSchreierSubst (hp : 1 ≤ p) {π : P} (hπ : ‖π‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m =>
  ⟨(isIntegralPerturbation_artinSchreierSubst a hπ m).1, by
    unfold Desingularization.LogResolution.FiberSystems.artinSchreierSubst; split_ifs <;> simp [zero_pow (show p ≠ 0 by omega)]⟩

lemma isAdmissibleSubst_zero_expandVar (hp : 1 ≤ p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar (P := P) p a) := fun m => by
  refine ⟨?_, ?_⟩
  · unfold Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar; split_ifs
    · exact hasIntegralCoeffs_X_pow m p
    · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m
  · unfold Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar; split_ifs
    · simp [zero_pow (show p ≠ 0 by omega)]
    · simp

variable [CompleteSpace P]

lemma norm_coeff_comp_artinSchreierSubst_sub_comp_expandVar_le (hp : 1 ≤ p) {π : P} (hπ : ‖π‖ ≤ 1) {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) G) - coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) G)‖ ≤ ‖π ^ (p - 1)‖ * Desingularization.NonarchimedeanAnalysis.supNorm G := by
  have hs1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst (isAdmissibleSubst_zero_artinSchreierSubst (p := p) a hp hπ) le_rfl zero_lt_one hG J
  have hs2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst (isAdmissibleSubst_zero_expandVar (P := P) (p := p) a hp) le_rfl zero_lt_one hG J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← hs1.tsum_sub hs2]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G)) (fun I => ?_)
  obtain ⟨-, -, R, hR, hRe⟩ := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation.monomialSubst (le_of_eq_of_le (norm_pow _ _) (pow_le_one₀ (norm_nonneg _) hπ))
    (isIntegralPerturbation_artinSchreierSubst a hπ) I
  rw [← mul_sub, hRe, map_add, add_sub_cancel_left, coeff_C_mul, norm_mul, norm_mul, mul_comm]
  have h1 : ‖π ^ (p - 1)‖ * ‖coeff J R‖ ≤ ‖π ^ (p - 1)‖ :=
    le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])
  exact mul_le_mul h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I) (norm_nonneg _) (norm_nonneg _)

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end ArtinSchreierSubstitution

section TranslatedProductApproximation

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} (a : Fin j) (π : P)

lemma norm_natCast_le_one (n : ℕ) : ‖(n : P)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) n

noncomputable def translatedProductX (m : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := ∏ i ∈ Finset.range m, (X a - C ((i : P) * π))

lemma isIntegralPerturbation_translatedProductX (hπ : ‖π‖ ≤ 1) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation π (translatedProductX a π m) ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m) := by
  unfold translatedProductX
  rw [show (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m = ∏ _i ∈ Finset.range m, (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) by simp]
  refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.IsIntegralPerturbation.prod hπ _ _ _ (fun i _ => ⟨?_, Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X a, -C (i : P), ?_, ?_⟩)
  · rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X a) (fun I => ?_)
    rw [map_neg, norm_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ?_ I
    rw [norm_mul]
    nlinarith [norm_natCast_le_one (P := P) i, norm_nonneg (i : P), norm_nonneg π]
  · exact fun I => by rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (norm_natCast_le_one i) I
  · rw [map_mul]; ring

lemma norm_coeff_sum_le {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ∀ I, ‖coeff I (f i)‖ ≤ C) (I : Fin j →₀ ℕ) : ‖coeff I (∑ i ∈ s, f i)‖ ≤ C := by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i hi => h i hi I)

variable [CompleteSpace P] [hp : Fact p.Prime]

noncomputable def approxError (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  F - ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (sectionModExponent (p := p) a m F) * translatedProductX a π m

lemma hasBoundedCoeffs_approxError (hπ : ‖π‖ ≤ 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (approxError (p := p) a π F) := by
  unfold approxError
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hF (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ?_ ?_)
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_zero_artinSchreierSubst (p := p) a hp.out.one_lt.le hπ) le_rfl zero_le_one (hasBoundedCoeffs_sectionModExponent a hF m)
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (isIntegralPerturbation_translatedProductX a π hπ m).1

lemma norm_coeff_approxError_le (hπ : ‖π‖ ≤ 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (J : Fin j →₀ ℕ) :
    ‖coeff J (approxError (p := p) a π F)‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hC : 0 ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm F := mul_nonneg (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
  have hsort := eq_sum_X_pow_mul_comp_expandVar (P := P) a hp1 F
  have e : approxError (p := p) a π F = ∑ m ∈ Finset.range p,
      (((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m - translatedProductX a π m) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (sectionModExponent (p := p) a m F) +
        translatedProductX a π m * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (sectionModExponent (p := p) a m F) -
          Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (sectionModExponent (p := p) a m F))) := by
    unfold approxError
    calc F - ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (sectionModExponent (p := p) a m F) * translatedProductX a π m
        = (∑ m ∈ Finset.range p, (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (sectionModExponent (p := p) a m F)) -
          ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (sectionModExponent (p := p) a m F) * translatedProductX a π m := by
          rw [← hsort]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun m _ => by ring)
  rw [e]
  refine norm_coeff_sum_le _ _ hC (fun m _ I => ?_) J
  obtain ⟨hc, -, R, hR, hRe⟩ := isIntegralPerturbation_translatedProductX a π hπ m
  have hS := hasBoundedCoeffs_sectionModExponent (p := p) a hF m
  rw [map_add]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
  · have h1 : ∀ K, ‖coeff K ((X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m - translatedProductX a π m)‖ ≤ ‖π‖ := fun K => by
      rw [hRe, sub_add_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hR K) (norm_nonneg _)) (by rw [mul_one])
    have h2 : ∀ K, ‖coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (sectionModExponent (p := p) a m F))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun K =>
      le_trans (norm_coeff_comp_expandVar_le a hp1 hS K) (supNorm_sectionModExponent_le a hF m)
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) h1 h2 I
  · have h2 : ∀ K, ‖coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.expandVar p a) (sectionModExponent (p := p) a m F) -
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (sectionModExponent (p := p) a m F))‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm F := fun K => by
      rw [map_sub, norm_sub_rev]
      refine le_trans (norm_coeff_comp_artinSchreierSubst_sub_comp_expandVar_le a hp1 hπ hS K) ?_
      refine mul_le_mul ?_ (supNorm_sectionModExponent_le a hF m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_nonneg _)
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hπ (by have := hp.out.two_le; omega)
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hC hc h2 I
    rwa [one_mul] at this

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end TranslatedProductApproximation

section ArtinSchreierExpansion

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (a : Fin j) (π : P)

lemma comp_sub_of_hasBoundedCoeffs {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at h
  rw [h]
  ring

noncomputable def iterateError (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (approxError (p := p) a π)^[n] F

lemma iterateError_succ (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    iterateError (p := p) a π F (n + 1) = approxError (p := p) a π (iterateError (p := p) a π F n) := by
  unfold iterateError
  rw [Function.iterate_succ_apply']

lemma iterateError_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : iterateError (p := p) a π F 0 = F := rfl

lemma hasBoundedCoeffs_iterateError_and_supNorm_le (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (iterateError (p := p) a π F n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (iterateError (p := p) a π F n) ≤ ‖π‖ ^ n * Desingularization.NonarchimedeanAnalysis.supNorm F := by
  induction n with
  | zero => exact ⟨hF, by simp [iterateError_zero]⟩
  | succ n ih =>
    rw [iterateError_succ]
    refine ⟨hasBoundedCoeffs_approxError a π hπ.le ih.1,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)) (fun J => ?_)⟩
    refine le_trans (norm_coeff_approxError_le a π hπ.le ih.1 J) ?_
    rw [pow_succ, mul_comm (‖π‖ ^ n) ‖π‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _)

noncomputable def limitCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => ∑' n, coeff I (sectionModExponent (p := p) a m (iterateError (p := p) a π F n))

lemma norm_coeff_sectionModExponent_iterateError_le (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m n : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (sectionModExponent (p := p) a m (iterateError (p := p) a π F n))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ n := by
  refine le_trans (norm_coeff_sectionModExponent_le a (hasBoundedCoeffs_iterateError_and_supNorm_le a π hπ hF n).1 m I) ?_
  rw [mul_comm]
  exact (hasBoundedCoeffs_iterateError_and_supNorm_le a π hπ hF n).2

lemma summable_coeff_sectionModExponent_iterateError (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) (I : Fin j →₀ ℕ) :
    Summable fun n => coeff I (sectionModExponent (p := p) a m (iterateError (p := p) a π F n)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hπ).mul_left (Desingularization.NonarchimedeanAnalysis.supNorm F))
    (fun n => norm_coeff_sectionModExponent_iterateError_le a π hπ hF m n I)

lemma coeff_limitCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (I : Fin j →₀ ℕ) :
    coeff I (limitCoeff (p := p) a π F m) = ∑' n, coeff I (sectionModExponent (p := p) a m (iterateError (p := p) a π F n)) := rfl

lemma hasBoundedCoeffs_limitCoeff (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (limitCoeff (p := p) a π F m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := Desingularization.NonarchimedeanAnalysis.supNorm F) fun I => by
    rw [coeff_limitCoeff]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (fun n => le_trans (norm_coeff_sectionModExponent_iterateError_le a π hπ hF m n I) ?_)
    exact mul_le_of_le_one_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (pow_le_one₀ (norm_nonneg _) hπ.le)

noncomputable def partialSum (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (N m : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ n ∈ Finset.range N, sectionModExponent (p := p) a m (iterateError (p := p) a π F n)

lemma hasBoundedCoeffs_partialSum (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (N m : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (partialSum (p := p) a π F N m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun n _ => hasBoundedCoeffs_sectionModExponent a (hasBoundedCoeffs_iterateError_and_supNorm_le a π hπ hF n).1 m

lemma sum_partialSum_mul_translatedProductX_eq_sub (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (N : ℕ) :
    ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (partialSum (p := p) a π F N m) * translatedProductX a π m =
      F - iterateError (p := p) a π F N := by
  have hA := isAdmissibleSubst_zero_artinSchreierSubst (p := p) a hp.out.one_lt.le (π := π) hπ.le
  induction N with
  | zero => simp [partialSum, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, iterateError_zero]
  | succ N ih =>
    have e : ∀ m, partialSum (p := p) a π F (N + 1) m =
        partialSum (p := p) a π F N m + sectionModExponent (p := p) a m (iterateError (p := p) a π F N) := fun m => by
      simp [partialSum, Finset.sum_range_succ]
    simp only [e]
    rw [iterateError_succ]
    have h2 : ∀ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (partialSum (p := p) a π F N m +
        sectionModExponent (p := p) a m (iterateError (p := p) a π F N)) * translatedProductX a π m =
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (partialSum (p := p) a π F N m) * translatedProductX a π m +
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (sectionModExponent (p := p) a m (iterateError (p := p) a π F N)) * translatedProductX a π m :=
      fun m _ => by
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA le_rfl zero_lt_one (hasBoundedCoeffs_partialSum a π hπ hF N m)
          (hasBoundedCoeffs_sectionModExponent a (hasBoundedCoeffs_iterateError_and_supNorm_le a π hπ hF N).1 m), add_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih, approxError]
    ring

end

lemma norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (x y : P) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (a : Fin j) (π : P)

lemma norm_coeff_limitCoeff_sub_partialSum_le (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (m N : ℕ) (I : Fin j →₀ ℕ) :
    ‖coeff I (limitCoeff (p := p) a π F m - partialSum (p := p) a π F N m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ N := by
  have hs := summable_coeff_sectionModExponent_iterateError (p := p) a π hπ hF m I
  have e := hs.sum_add_tsum_nat_add N
  rw [map_sub, coeff_limitCoeff, partialSum, map_sum, ← e, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (pow_nonneg (norm_nonneg _) _)) (fun n => ?_)
  refine le_trans (norm_coeff_sectionModExponent_iterateError_le (p := p) a π hπ hF m (n + N) I) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hπ.le (by omega))
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)

theorem eq_sum_comp_artinSchreierSubst_mul_translatedProductX (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    F = ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m) * translatedProductX a π m := by
  have hA := isAdmissibleSubst_zero_artinSchreierSubst (p := p) a hp.out.one_lt.le (π := π) hπ.le
  set Ψ := ∑ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m) * translatedProductX a π m
  have hC : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F
  have key : ∀ N, F - Ψ = iterateError (p := p) a π F N - ∑ m ∈ Finset.range p,
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m - partialSum (p := p) a π F N m) * translatedProductX a π m := by
    intro N
    have h1 : ∀ m ∈ Finset.range p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m) * translatedProductX a π m =
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π F m - partialSum (p := p) a π F N m) * translatedProductX a π m +
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (partialSum (p := p) a π F N m) * translatedProductX a π m := fun m _ => by
      rw [comp_sub_of_hasBoundedCoeffs hA le_rfl zero_lt_one (hasBoundedCoeffs_limitCoeff (p := p) a π hπ hF m)
        (hasBoundedCoeffs_partialSum (p := p) a π hπ hF N m)]
      ring
    simp only [Ψ]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_partialSum_mul_translatedProductX_eq_sub a π hπ hF N]
    ring
  ext J
  have hz : coeff J (F - Ψ) = 0 := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := Desingularization.NonarchimedeanAnalysis.supNorm F) (norm_nonneg π) hπ (fun N => ?_)
    rw [key N]
    have hb : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ N := mul_nonneg hC (pow_nonneg (norm_nonneg _) _)
    rw [map_sub]
    refine le_trans (norm_sub_le_max _ _) (max_le ?_ ?_)
    · refine le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_iterateError_and_supNorm_le a π hπ hF N).1 J) ?_
      rw [mul_comm]
      exact (hasBoundedCoeffs_iterateError_and_supNorm_le a π hπ hF N).2
    · refine norm_coeff_sum_le _ _ hb (fun m _ I => ?_) J
      have hD : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (limitCoeff (p := p) a π F m - partialSum (p := p) a π F N m) :=
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_limitCoeff (p := p) a π hπ hF m) (hasBoundedCoeffs_partialSum (p := p) a π hπ hF N m)
      have h1 : ∀ K, ‖coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π)
          (limitCoeff (p := p) a π F m - partialSum (p := p) a π F N m))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ‖π‖ ^ N := fun K =>
        le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hD) K)
          (le_trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one hD) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hb (norm_coeff_limitCoeff_sub_partialSum_le a π hπ hF m N)))
      have h3 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hb zero_le_one h1 (isIntegralPerturbation_translatedProductX a π hπ.le m).1 I
      rwa [mul_one] at h3
  rw [map_sub, sub_eq_zero] at hz
  exact hz

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end ArtinSchreierExpansion

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

noncomputable def translation : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + if m = a then C π else 0

lemma isAdmissibleSubst_translation (hπ : ‖π‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (translation a π) := fun m => by
  refine ⟨fun I => ?_, ?_⟩
  · unfold translation
    split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C hπ) I
    · simpa using Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m I
  · unfold translation
    split_ifs <;> simp

instance instCharPPolydiscSeries : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p

lemma comp_translation_iterate (hπ : ‖π‖ < 1) (n : ℕ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π))^[n] f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a ((n : P) * π)) f := by
  have hn : ∀ n : ℕ, ‖(n : P) * π‖ ≤ ‖π‖ := fun n => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one n)
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul]
    have h0 : translation a (0 : P) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m
      simp [translation]
    rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hA1 := isAdmissibleSubst_translation a π hπ.le
    have hA2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (translation a ((n : P) * π)) := fun m =>
      ⟨(isAdmissibleSubst_translation a ((n : P) * π) ((hn n).trans hπ.le) m).1,
        ((isAdmissibleSubst_translation a ((n : P) * π) ((hn n).trans hπ.le) m).2).trans (hn n)⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA1 hA2 (norm_nonneg _) hπ hf]
    congr 1
    funext m
    by_cases h : m = a
    · rw [show translation a ((n : P) * π) m = X m + C ((n : P) * π) by simp [translation, h],
        show translation a (((n + 1 : ℕ) : P) * π) m = X m + C (((n + 1 : ℕ) : P) * π) by
          simp [translation, h],
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA1 (norm_nonneg _) hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
        show translation a π m = X m + C π by simp [translation, h], add_assoc, ← map_add]
      push_cast
      ring_nf
    · rw [show translation a ((n : P) * π) m = X m by simp [translation, h],
        show translation a (((n + 1 : ℕ) : P) * π) m = X m by simp [translation, h], Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      simp [translation, h]

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end PowerSeriesTranslation

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

abbrev BoundedSeries (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] := ↥(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)

instance instCharPBoundedSeries : CharP (BoundedSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (BoundedSeries j P)).injective p

lemma comp_pow_of_hasBoundedCoeffs {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f ^ n) = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ^ n := by
  induction n with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | succ n ih => rw [pow_succ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

noncomputable def translationRingHom (hπ : ‖π‖ < 1) : BoundedSeries j P →+* BoundedSeries j P :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (isAdmissibleSubst_translation a π hπ.le) (norm_nonneg _) hπ).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)
    (fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_translation a π hπ.le) (norm_nonneg _) hπ.le f.2)).toRingHom

lemma coe_translationRingHom (hπ : ‖π‖ < 1) (f : BoundedSeries j P) : ((translationRingHom a π hπ f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) f := rfl

lemma coe_translationRingHom_iterate (hπ : ‖π‖ < 1) (n : ℕ) (f : BoundedSeries j P) :
    (((translationRingHom a π hπ)^[n] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π))^[n] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_translationRingHom, ih]

noncomputable def ordPTranslation (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p where
  T := translationRingHom a π hπ
  π := algebraMap P (BoundedSeries j P) π
  D := fun f => algebraMap P (BoundedSeries j P) π⁻¹ * (translationRingHom a π hπ f - f)
  hT := fun f => by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]; ring
  hπ := fun x hx => by
    have : algebraMap P (BoundedSeries j P) π⁻¹ * (algebraMap P (BoundedSeries j P) π * x) = x := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
    rw [← this, hx, mul_zero]
  Dπ := by
    have : translationRingHom a π hπ (algebraMap P (BoundedSeries j P) π) = algebraMap P (BoundedSeries j P) π := by
      apply Subtype.ext; rw [coe_translationRingHom]
      show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    rw [this, sub_self, mul_zero]
  hp := fun f => by
    apply Subtype.ext
    rw [coe_translationRingHom_iterate, comp_translation_iterate a π hπ p f.2, CharP.cast_eq_zero, zero_mul]
    have : translation a (0 : P) = fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by funext m; simp [translation]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

lemma ordPTranslation_divDiff (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (f : BoundedSeries j P) :
    (ordPTranslation (p := p) a π hπ0 hπ).D f = algebraMap P (BoundedSeries j P) π⁻¹ * (translationRingHom a π hπ f - f) := rfl

noncomputable def boundedXDistinguished : BoundedSeries j P := ⟨X a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a⟩

lemma ordPTranslation_divDiff_boundedXDistinguished (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) : (ordPTranslation (p := p) a π hπ0 hπ).D (boundedXDistinguished a) = 1 := by
  rw [ordPTranslation_divDiff]
  apply Subtype.ext
  show C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) (X a) - X a) = 1
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; simp [translation, ← map_mul, inv_mul_cancel₀ hπ0]

def boundedSubstRange (p : ℕ) (a : Fin j) (π : P) : Set (BoundedSeries j P) :=
  {x | ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G ∧ (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) G}

lemma constantCoeff_artinSchreierSubst (m : Fin j) : constantCoeff (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  unfold Desingularization.LogResolution.FiberSystems.artinSchreierSubst; split_ifs <;> simp [zero_pow hp.out.ne_zero]

lemma comp_translation_artinSchreierSubst (hπ : ‖π‖ < 1) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π m) = Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π m := by
  have hA := isAdmissibleSubst_translation a π hπ.le
  have h0 := norm_nonneg π
  unfold Desingularization.LogResolution.FiberSystems.artinSchreierSubst
  by_cases h : m = a
  · subst h
    simp only [↓reduceIte]
    rw [comp_sub_of_hasBoundedCoeffs hA h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) p)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)), comp_pow_of_hasBoundedCoeffs hA h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    simp only [translation, if_true]
    rw [add_pow_char, ← map_pow]
    have : π ^ p = π ^ (p - 1) * π := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [this, map_mul]; ring
  · simp only [h, ↓reduceIte]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; simp [translation, h]

lemma ordPTranslation_divDiff_eq_zero_of_mem_boundedSubstRange (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) :
    ∀ r ∈ boundedSubstRange p a π, (ordPTranslation (p := p) a π hπ0 hπ).D r = 0 := by
  rintro r ⟨G, hG, hr⟩
  rw [ordPTranslation_divDiff]
  have : translationRingHom a π hπ r = r := by
    apply Subtype.ext
    rw [coe_translationRingHom, hr, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_artinSchreierSubst a π),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_translation a π hπ.le) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le (isAdmissibleSubst_zero_artinSchreierSubst a hp.out.one_lt.le hπ.le) (norm_nonneg π))
        (norm_nonneg π) hπ hG]
    congr 1; funext m; exact comp_translation_artinSchreierSubst a π hπ m
  rw [this, sub_self, mul_zero]

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] (a : Fin j) (π : P)

lemma natCast_factorial_ne_zero {m : ℕ} (hm : m < p) : ((m.factorial : ℕ) : P) ≠ 0 :=
  (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hm).ne_zero

lemma coe_ordPTranslation_fallingBinomial (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {m : ℕ} (hm : m < p) :
    (((ordPTranslation (p := p) a π hπ0 hπ).fallingBinomial (boundedXDistinguished a) m : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      translatedProductX a π m * C (((m.factorial : ℕ) : P)⁻¹) := by
  have hne := natCast_factorial_ne_zero (P := P) hm
  let u : (BoundedSeries j P)ˣ := ⟨((m.factorial : ℕ) : BoundedSeries j P), algebraMap P (BoundedSeries j P) (((m.factorial : ℕ) : P)⁻¹),
    by rw [← map_natCast (algebraMap P (BoundedSeries j P)), ← map_mul, mul_inv_cancel₀ hne, map_one],
    by rw [← map_natCast (algebraMap P (BoundedSeries j P)), ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
  have hinv : Ring.inverse ((m.factorial : ℕ) : BoundedSeries j P) = algebraMap P (BoundedSeries j P) (((m.factorial : ℕ) : P)⁻¹) := by
    have : ((m.factorial : ℕ) : BoundedSeries j P) = (u : BoundedSeries j P) := rfl
    rw [this, Ring.inverse_unit]; rfl
  unfold Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.fallingBinomial Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.fallingProduct
  rw [hinv]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  congr 1
  unfold translatedProductX
  rw [show (((∏ i ∈ Finset.range m, (boundedXDistinguished a - (i : BoundedSeries j P) * (ordPTranslation (p := p) a π hπ0 hπ).π)) : BoundedSeries j P) :
      Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∏ i ∈ Finset.range m, (((boundedXDistinguished a - (i : BoundedSeries j P) * (ordPTranslation (p := p) a π hπ0 hπ).π) :
        BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from map_prod (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  show (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) π) = _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, show ((i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (i : P) from by
    rw [map_natCast]; rfl, ← map_mul]

lemma exists_eq_sum_mul_fallingBinomial (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) (x : BoundedSeries j P) :
    ∃ r : ℕ → BoundedSeries j P, (∀ i, r i ∈ boundedSubstRange p a π) ∧
      x = ∑ i ∈ Finset.range p, r i * (ordPTranslation (p := p) a π hπ0 hπ).fallingBinomial (boundedXDistinguished a) i := by
  have hA := isAdmissibleSubst_zero_artinSchreierSubst (P := P) (p := p) a hp.out.one_lt.le hπ.le
  have hG := fun m => hasBoundedCoeffs_limitCoeff (p := p) a π hπ x.2 m
  have hGk : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (((m.factorial : ℕ) : P)) * limitCoeff (p := p) a π (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m) :=
    fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hG m)
  refine ⟨fun m => ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (C (((m.factorial : ℕ) : P)) * limitCoeff (p := p) a π x m),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hGk m)⟩, fun m => ⟨_, hGk m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_artinSchreierSubst a π) _⟩, ?_⟩
  apply Subtype.ext
  rw [show ((∑ i ∈ Finset.range p, _ : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _ from map_sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
  conv_lhs => rw [eq_sum_comp_artinSchreierSubst_mul_translatedProductX (p := p) a π hπ x.2]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' := Finset.mem_range.1 hm
  show _ = ((_ : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ((_ : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  rw [coe_ordPTranslation_fallingBinomial a π hπ0 hπ hm']
  show _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (C (((m.factorial : ℕ) : P)) * limitCoeff (p := p) a π x m) * _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul]
  have : C (((m.factorial : ℕ) : P)) * C (((m.factorial : ℕ) : P)⁻¹) = (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [← map_mul, mul_inv_cancel₀ (natCast_factorial_ne_zero hm'), map_one]
  calc Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π x m) * translatedProductX a π m
      = C (((m.factorial : ℕ) : P)) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) (limitCoeff (p := p) a π x m) *
          (translatedProductX a π m * C (((m.factorial : ℕ) : P)⁻¹)) := by
        rw [mul_comm (translatedProductX a π m), ← mul_assoc, mul_assoc _ _ (C _), mul_comm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ _) (C _⁻¹)]
        rw [← mul_assoc, this, one_mul]
    _ = _ := rfl

theorem comp_translation_eq_self_iff (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a π) F = F ↔ ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G ∧ F = subst (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a π) G := by
  set S := ordPTranslation (p := p) a π hπ0 hπ
  constructor
  · intro hinv
    have hD : S.D ⟨F, hF⟩ = 0 := by
      rw [ordPTranslation_divDiff]
      have : translationRingHom a π hπ ⟨F, hF⟩ = ⟨F, hF⟩ := Subtype.ext (by rw [coe_translationRingHom]; exact hinv)
      rw [this, sub_self, mul_zero]
    exact S.mem_of_divDiff_eq_zero (ordPTranslation_divDiff_eq_zero_of_mem_boundedSubstRange a π hπ0 hπ) (ordPTranslation_divDiff_boundedXDistinguished a π hπ0 hπ) (exists_eq_sum_mul_fallingBinomial a π hπ0 hπ) _ hD
  · rintro ⟨G, hG, rfl⟩
    have h := ordPTranslation_divDiff_eq_zero_of_mem_boundedSubstRange a π hπ0 hπ ⟨_, ?_⟩ ⟨G, hG, rfl⟩
    · have hT := S.endo_eq_self_of_divDiff_eq_zero h
      have := congrArg Subtype.val hT
      exact this
    · exact hF

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients
