module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorRestrictionEssFiniteType
public import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralSeries
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section PowCharExpansion

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [Field Q] {p : ℕ} [Fact p.Prime] [CharP Q p]

lemma pow_char_eq_map_frobenius_expand (f : MvPowerSeries σ Q) :
    f ^ p = (f.expand p (Fact.out : p.Prime).ne_zero).map (frobenius Q p) := by
  have : ExpChar Q p := ExpChar.prime (Fact.out)
  exact (map_frobenius_expand p _).symm

lemma coeff_pow_char_smul (f : MvPowerSeries σ Q) (M : σ →₀ ℕ) :
    coeff (p • M) (f ^ p) = coeff M f ^ p := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_char_of_not_dvd (f : MvPowerSeries σ Q) {N : σ →₀ ℕ} {i : σ} (h : ¬ p ∣ N i) :
    coeff N (f ^ p) = 0 := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_of_not_dvd p _ f h, map_zero]

end

section
variable {σ : Type} {Q : Type u} [Field Q]

def SupportLE (T : σ →₀ ℕ) (g : MvPowerSeries σ Q) : Prop := ∀ A, coeff A g ≠ 0 → A ≤ T

lemma supportLE_mul {T T' : σ →₀ ℕ} {g h : MvPowerSeries σ Q} (hg : SupportLE T g) (hh : SupportLE T' h) :
    SupportLE (T + T') (g * h) ∧ coeff (T + T') (g * h) = coeff T g * coeff T' h := by
  classical
  refine ⟨fun A hA => ?_, ?_⟩
  · rw [coeff_mul] at hA
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [← hab]
    exact add_le_add (hg a (left_ne_zero_of_mul hne)) (hh b (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (T, T')]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_contra hz
      have ha := hg a (left_ne_zero_of_mul hz)
      have hb := hh b (right_ne_zero_of_mul hz)
      apply hne
      have e1 : a = T := by
        ext i
        have h1 := ha i; have h2 := hb i
        have h3 := congrArg (fun F : σ →₀ ℕ => F i) hab
        simp only [Finsupp.add_apply] at h3
        omega
      have e2 : b = T' := by
        ext i
        have h1 := ha i; have h2 := hb i
        have h3 := congrArg (fun F : σ →₀ ℕ => F i) hab
        simp only [Finsupp.add_apply] at h3
        omega
      rw [e1, e2]
    · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]

lemma supportLE_pow {T : σ →₀ ℕ} {g : MvPowerSeries σ Q} (hg : SupportLE T g) (n : ℕ) :
    SupportLE (n • T) (g ^ n) ∧ coeff (n • T) (g ^ n) = coeff T g ^ n := by
  classical
  induction n with
  | zero =>
    refine ⟨fun A hA => ?_, ?_⟩
    · simp only [pow_zero, zero_smul] at hA ⊢
      rw [coeff_one] at hA
      by_contra h; exact hA (if_neg (fun e => h (le_of_eq e)))
    · simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := supportLE_mul ih.1 hg
    rw [pow_succ, succ_nsmul, pow_succ]
    exact ⟨h1, by rw [h2, ih.2]⟩

lemma supportLE_prod {ι : Type*} (s : Finset ι) (T : ι → σ →₀ ℕ) (g : ι → MvPowerSeries σ Q)
    (hg : ∀ i, SupportLE (T i) (g i)) :
    SupportLE (∑ i ∈ s, T i) (∏ i ∈ s, g i) ∧
      coeff (∑ i ∈ s, T i) (∏ i ∈ s, g i) = ∏ i ∈ s, coeff (T i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun A hA => ?_, ?_⟩
    · simp only [Finset.prod_empty, Finset.sum_empty] at hA ⊢
      rw [coeff_one] at hA
      by_contra h; exact hA (if_neg (fun e => h (le_of_eq e)))
    · simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := supportLE_mul (hg a) ih.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨h1, by rw [h2, ih.2]⟩

lemma supportLE_C_add_X [DecidableEq σ] (c : Q) (i : σ) :
    SupportLE (Finsupp.single i 1) (C c + X i : MvPowerSeries σ Q) ∧
      coeff (Finsupp.single i 1) (C c + X i : MvPowerSeries σ Q) = 1 := by
  refine ⟨fun A hA => ?_, ?_⟩
  · rw [map_add, coeff_C, coeff_X] at hA
    by_cases h0 : A = 0
    · rw [h0]; exact zero_le
    by_cases h1 : A = Finsupp.single i 1
    · rw [h1]
    · simp [h0, h1] at hA
  · rw [map_add, coeff_C, coeff_X, if_neg, if_pos rfl, zero_add]
    exact (Finsupp.single_ne_zero.2 one_ne_zero)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p j : ℕ}

noncomputable def finExponentToFinsupp (K : Fin j → Fin p) : Fin j →₀ ℕ := ∑ i, (K i : ℕ) • Finsupp.single i 1

lemma finExponentToFinsupp_apply (K : Fin j → Fin p) (i : Fin j) : finExponentToFinsupp K i = K i := by
  classical
  simp [finExponentToFinsupp, Finsupp.finsetSum_apply, Finsupp.single_apply]

noncomputable def shiftedMonomial (u : Fin j → Q) (I : Fin j → Fin p) : MvPowerSeries (Fin j) Q :=
  ∏ i, (C (u i) + X i) ^ (I i : ℕ)

lemma supportLE_shiftedMonomial (u : Fin j → Q) (I : Fin j → Fin p) :
    SupportLE (finExponentToFinsupp I) (shiftedMonomial u I) ∧ coeff (finExponentToFinsupp I) (shiftedMonomial u I) = 1 := by
  classical
  have h := supportLE_prod Finset.univ (fun i => (I i : ℕ) • Finsupp.single i 1)
    (fun i => (C (u i) + X i : MvPowerSeries (Fin j) Q) ^ (I i : ℕ))
    (fun i => (supportLE_pow (supportLE_C_add_X (u i) i).1 _).1)
  refine ⟨h.1, ?_⟩
  rw [shiftedMonomial, finExponentToFinsupp, h.2]
  exact Finset.prod_eq_one fun i _ => by
    rw [(supportLE_pow (supportLE_C_add_X (u i) i).1 _).2, (supportLE_C_add_X (u i) i).2, one_pow]

lemma isIntegralSeries_C_add_X (c : Q) (hc : ‖c‖ ≤ 1) (i : Fin j) : IsIntegralSeries (C c + X i : MvPowerSeries (Fin j) Q) :=
  fun A => by
  classical
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp [hc]
  · split_ifs <;> simp

lemma coeff_shiftedMonomial_mul_of_coeff_eq_zero_of_not_dvd (u : Fin j → Q) (I K : Fin j → Fin p) (g : MvPowerSeries (Fin j) Q)
    (hg : ∀ N i, ¬ p ∣ N i → coeff N g = 0) (M : Fin j →₀ ℕ) :
    coeff (finExponentToFinsupp K + p • M) (shiftedMonomial u I * g) = coeff (finExponentToFinsupp K) (shiftedMonomial u I) * coeff (p • M) g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (finExponentToFinsupp K, p • M)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra hz
    have ha := (supportLE_shiftedMonomial u I).1 a (left_ne_zero_of_mul hz)
    have hb : ∀ i, p ∣ b i := fun i => by
      by_contra hd; exact right_ne_zero_of_mul hz (hg b i hd)
    have e1 : a = finExponentToFinsupp K := by
      ext i
      have h1 := ha i
      rw [finExponentToFinsupp_apply] at h1 ⊢
      have hI := (I i).isLt
      have hK := (K i).isLt
      have h3 := congrArg (fun F : Fin j →₀ ℕ => F i) hab
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finExponentToFinsupp_apply] at h3
      obtain ⟨t, ht⟩ := hb i
      rw [ht] at h3
      have h4 : (a i + p * t) % p = ((K i : ℕ) + p * M i) % p := by rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hK] at h4
      exact h4
    apply hne
    have e2 : b = p • M := by
      rw [e1] at hab; exact add_left_cancel hab
    rw [e1, e2]
  · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]

lemma norm_le_of_unitriangular (c : (Fin j → Fin p) → (Fin j → Fin p) → Q) (hc1 : ∀ I K, ‖c I K‖ ≤ 1)
    (hcd : ∀ I, c I I = 1) (hc0 : ∀ I K, ¬ (∀ i, K i ≤ I i) → c I K = 0)
    (a : (Fin j → Fin p) → Q) {B : ℝ} (hB : ∀ K, ‖∑ I, c I K * a I‖ ≤ B) (K : Fin j → Fin p) :
    ‖a K‖ ≤ B := by
  classical
  suffices h : ∀ n K, (∑ i, (p - 1 - (K i : ℕ))) = n → ‖a K‖ ≤ B from h _ K rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hμ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB K)
  have hsplit := Finset.add_sum_erase Finset.univ (fun I => c I K * a I) (Finset.mem_univ K)
  simp only [hcd, one_mul] at hsplit
  have hrest : ‖∑ I ∈ Finset.univ.erase K, c I K * a I‖ ≤ B := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0
    intro I hI
    have hIK : I ≠ K := Finset.ne_of_mem_erase hI
    by_cases hle : ∀ i, K i ≤ I i
    · rw [norm_mul]
      have hlt : (∑ i, (p - 1 - (I i : ℕ))) < n := by
        rw [← hμ]
        apply Finset.sum_lt_sum
        · intro i _; have h1 := Fin.le_iff_val_le_val.1 (hle i); omega
        · obtain ⟨i, hi⟩ : ∃ i, I i ≠ K i := by
            by_contra h; push Not at h; exact hIK (funext h)
          refine ⟨i, Finset.mem_univ _, ?_⟩
          have h1 := Fin.le_iff_val_le_val.1 (hle i)
          have h2 : (I i : ℕ) ≠ K i := fun e => hi (Fin.ext e)
          have h3 := (I i).isLt
          omega
      have hI' := ih _ hlt I rfl
      calc ‖c I K‖ * ‖a I‖ ≤ 1 * B := mul_le_mul (hc1 I K) hI' (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · rw [hc0 I K hle, zero_mul, norm_zero]; exact hB0
  rw [eq_sub_of_add_eq hsplit]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB K) ?_)
  rw [norm_neg]; exact hrest

end

theorem supNorm_pow_char_le_supNorm_sum_prod_C_add_X_pow {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [Fact p.Prime] [CharP Q p]
    {j : ℕ} (u : Fin j → Q) (hu : ∀ i, ‖u i‖ ≤ 1) (f : (Fin j → Fin p) → MvPowerSeries (Fin j) Q)
    (hf : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I)) (I₀ : Fin j → Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f I₀) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ I, (∏ i, (C (u i) + X i) ^ (I i : ℕ)) * f I ^ p) := by
  classical
  have hPint : ∀ I : Fin j → Fin p, IsIntegralSeries (shiftedMonomial u I) := fun I =>
    isIntegralSeries_prod Finset.univ _ (fun i => isIntegralSeries_pow (isIntegralSeries_C_add_X (u i) (hu i) i) _)
  have hSb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ I, shiftedMonomial u I * f I ^ p) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ (fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ⟨1, hPint I⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hf I) p))
  have hcoef : ∀ (M : Fin j →₀ ℕ) (K : Fin j → Fin p),
      coeff (finExponentToFinsupp K + p • M) (∑ I, shiftedMonomial u I * f I ^ p) =
      ∑ I, coeff (finExponentToFinsupp K) (shiftedMonomial u I) * coeff M (f I) ^ p := by
    intro M K
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← coeff_pow_char_smul]
    exact coeff_shiftedMonomial_mul_of_coeff_eq_zero_of_not_dvd u I K _ (fun N i h => coeff_pow_char_of_not_dvd _ h) M
  show Desingularization.NonarchimedeanAnalysis.supNorm (f I₀) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ I, shiftedMonomial u I * f I ^ p)
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hf I₀) p]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun N => ?_
  by_cases hd : ∀ i, p ∣ N i
  · set M : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => N i / p with hM
    have hN : N = p • M := by
      ext i; simp [M, Nat.mul_div_cancel' (hd i)]
    rw [hN, coeff_pow_char_smul]
    refine norm_le_of_unitriangular (fun I K => coeff (finExponentToFinsupp K) (shiftedMonomial u I)) (fun I K => hPint I _)
      (fun I => (supportLE_shiftedMonomial u I).2) ?_ (fun I => coeff M (f I) ^ p) (fun K => ?_) I₀
    · intro I K hn
      by_contra hz
      exact hn fun i => Fin.le_iff_val_le_val.2 (by
        have h1 := (supportLE_shiftedMonomial u I).1 _ hz i
        rwa [finExponentToFinsupp_apply, finExponentToFinsupp_apply] at h1)
    · rw [← hcoef]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hSb _
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    rw [coeff_pow_char_of_not_dvd _ hi, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

end PowCharExpansion

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P) [LinearOrder (Fin n ⊕ Fin n')]

lemma residue_sum {ι : Type*} (s : Finset ι) (x : ι → T.KK) (hx : ∀ i ∈ s, ‖(x i : P)‖ ≤ 1) :
    ‖((∑ i ∈ s, x i : T.KK) : P)‖ ≤ 1 ∧ residue T E (∑ i ∈ s, x i) = ∑ i ∈ s, residue T E (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residue_zero T E
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by rw [Subfield.coe_add]; exact norm_add_le_one hxa h1, by rw [residue_add T E hxa h1, h2]⟩

lemma residue_prod {ι : Type*} (s : Finset ι) (x : ι → T.KK) (hx : ∀ i ∈ s, ‖(x i : P)‖ ≤ 1) :
    ‖((∏ i ∈ s, x i : T.KK) : P)‖ ≤ 1 ∧ residue T E (∏ i ∈ s, x i) = ∏ i ∈ s, residue T E (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using residue_one T E
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one hxa h1, by rw [residue_mul T E hxa h1, h2]⟩

lemma residue_pow (x : T.KK) (hx : ‖(x : P)‖ ≤ 1) (e : ℕ) :
    ‖((x ^ e : T.KK) : P)‖ ≤ 1 ∧ residue T E (x ^ e) = residue T E x ^ e := by
  have := residue_prod T E (Finset.range e) (fun _ => x) (fun _ _ => hx)
  simpa using this

def pBasisElem (i : Fin j) : T.KK := ⟨T.u i, T.le₂ (T.u i).2⟩

lemma norm_pBasisElem_le_one (hp : 0 < p) (i : Fin j) : ‖((pBasisElem T i : T.KK) : P)‖ ≤ 1 :=
  (T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 i

lemma exists_residue_eq_sum_pBasisElem_mul_pow (hp : 0 < p) {x : T.KK} (hxK : (x : P) ∈ T.K') (hx : ‖(x : P)‖ ≤ 1) :
    ∃ a : (Fin j → Fin p) → T.KK, (∀ I, (a I : P) ∈ T.K' ∧ ‖(a I : P)‖ ≤ 1) ∧
      residue T E x = ∑ I, (∏ i, residue T E (pBasisElem T i) ^ (I i : ℕ)) * residue T E (a I) ^ p := by
  classical
  obtain ⟨a, ha⟩ := T.opb.1 ⟨x, hxK⟩
  have hxP : (x : P) = ∑ I, (∏ m, ((T.u m : T.K') : P) ^ (I m : ℕ)) * ((a I : T.K') : P) ^ p := by
    have := congrArg (fun z : T.K' => (z : P)) ha
    simpa using this
  set aK : (Fin j → Fin p) → T.KK := fun I => ⟨a I, T.le₂ (a I).2⟩
  have haK : ∀ I, ‖(aK I : P)‖ ≤ 1 := fun I => by
    have h1 := (T.opb.2 a I).1
    have h2 : ‖(a I : T.K')‖ ^ p ≤ 1 := by
      rw [← ha] at h1; exact h1.trans hx
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').1 h2
  refine ⟨aK, fun I => ⟨(a I).2, haK I⟩, ?_⟩
  have hxe : x = ∑ I, (∏ m, pBasisElem T m ^ (I m : ℕ)) * aK I ^ p := by
    apply Subtype.ext
    rw [hxP]
    simp [pBasisElem, aK]
  have hmon : ∀ I : Fin j → Fin p, ‖((∏ m, pBasisElem T m ^ (I m : ℕ) : T.KK) : P)‖ ≤ 1 ∧
      residue T E (∏ m, pBasisElem T m ^ (I m : ℕ)) = ∏ m, residue T E (pBasisElem T m) ^ (I m : ℕ) := fun I => by
    obtain ⟨h1, h2⟩ := residue_prod T E Finset.univ (fun m => pBasisElem T m ^ (I m : ℕ))
      (fun m _ => (residue_pow T E _ (norm_pBasisElem_le_one T hp m) _).1)
    exact ⟨h1, by rw [h2]; exact Finset.prod_congr rfl fun m _ => (residue_pow T E _ (norm_pBasisElem_le_one T hp m) _).2⟩
  have hterm : ∀ I : Fin j → Fin p, ‖(((∏ m, pBasisElem T m ^ (I m : ℕ)) * aK I ^ p : T.KK) : P)‖ ≤ 1 ∧
      residue T E ((∏ m, pBasisElem T m ^ (I m : ℕ)) * aK I ^ p) =
        (∏ m, residue T E (pBasisElem T m) ^ (I m : ℕ)) * residue T E (aK I) ^ p := fun I => by
    have hp1 := residue_pow T E _ (haK I) p
    refine ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hmon I).1 hp1.1, ?_⟩
    rw [residue_mul T E (hmon I).1 hp1.1, (hmon I).2, hp1.2]
  rw [hxe, (residue_sum T E Finset.univ _ fun I _ => (hterm I).1).2]
  exact Finset.sum_congr rfl fun I _ => (hterm I).2

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : UltrametricSetting p η n n' j) (E : BigIsometricExtension k P)

lemma taylorOverExtension_pBasisElem (i : Fin j) :
    taylorOverExtension T E (pBasisElem T i) = subst (extendedSubstSeries T E) (C (E.i ((T.u i : T.K') : P)) + X i) := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)
  rw [← coe_substAlgHom hs, map_add, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, AlgHom.commutes, coe_substAlgHom hs,
    subst_X hs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, extendedSubstSeries_eq]
  simp [pBasisElem]

variable [LinearOrder (Fin n ⊕ Fin n')]

lemma eq_zero_of_sum_pBasisElem_mul_pow_eq_zero [Fact p.Prime] [CharP E.Q p] (hp : 0 < p)
    (hiso : ∀ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c → Desingularization.NonarchimedeanAnalysis.supNorm c ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T E) c))
    (w : (Fin j → Fin p) → ResidueFractionField (Fin n ⊕ Fin n') E.Q) (hw : ∀ I, w I ∈ substResidueClosure T E hp)
    (h : ∑ I, (∏ i, residue T E (pBasisElem T i) ^ (I i : ℕ)) * w I ^ p = 0) : ∀ I, w I = 0 := by
  classical
  obtain ⟨d, hdS, hd0, hd⟩ := exists_mul_mem_of_mem_subfieldClosure (substResidueSubring T E hp) Finset.univ w (fun I _ => hw I)
  choose f hf hfe using fun I => hd I (Finset.mem_univ I)
  set cu : Fin j → E.Q := fun i => E.i ((T.u i : T.K') : P) with hcu_def
  have hcu : ∀ i, ‖cu i‖ ≤ 1 := fun i => by
    rw [hcu_def, show ‖E.i ((T.u i : T.K') : P)‖ = ‖((T.u i : T.K') : P)‖ from E.iso _]
    exact norm_pBasisElem_le_one T hp i
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_extendedSubstSeries T E)
  have hXi : ∀ i, IsIntegralSeries (subst (extendedSubstSeries T E) (C (cu i) + X i)) := fun i =>
    isIntegralSeries_subst_extendedSubstSeries T E hp (isIntegralSeries_C_add_X (cu i) (hcu i) i)
  set G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := ∑ I, (∏ i, (C (cu i) + X i) ^ (I i : ℕ)) * f I ^ p with hG
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, isIntegralSeries_C_add_X (cu i) (hcu i) i⟩ _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, hf I⟩ _)
  set Gi : integralSeriesSubring (Fin n ⊕ Fin n') E.Q := ∑ I, (∏ i, (⟨_, hXi i⟩ : integralSeriesSubring _ _) ^ (I i : ℕ)) *
    (⟨_, isIntegralSeries_subst_extendedSubstSeries T E hp (hf I)⟩ : integralSeriesSubring _ _) ^ p with hGi
  have hGG : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = subst (extendedSubstSeries T E) G := by
    have e1 : (Gi : MvPowerSeries (Fin n ⊕ Fin n') E.Q) = ∑ I, (∏ i, subst (extendedSubstSeries T E)
        (C (cu i) + X i) ^ (I i : ℕ)) * subst (extendedSubstSeries T E) (f I) ^ p := by
      rw [hGi, ← (integralSeriesSubring (Fin n ⊕ Fin n') E.Q).subtype_apply, map_sum]
      simp only [map_mul, map_prod, map_pow, Subring.subtype_apply]
    have e2 : subst (extendedSubstSeries T E) G = ∑ I, (∏ i, subst (extendedSubstSeries T E)
        (C (cu i) + X i) ^ (I i : ℕ)) * subst (extendedSubstSeries T E) (f I) ^ p := by
      rw [hG, ← coe_substAlgHom hs]; simp only [map_sum, map_mul, map_prod, map_pow]
    rw [e1, e2]
  have hred : reduction _ _ Gi = d ^ p * ∑ I, (∏ i, residue T E (pBasisElem T i) ^ (I i : ℕ)) * w I ^ p := by
    rw [hGi, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have e : ∀ i, reduction _ _ ((⟨_, hXi i⟩ : integralSeriesSubring _ _) ^ (I i : ℕ)) = residue T E (pBasisElem T i) ^ (I i : ℕ) :=
      fun i => by
        rw [map_pow, residue_eq_reduction T E (norm_pBasisElem_le_one T hp i)]
        congr 2
        exact Subtype.ext (taylorOverExtension_pBasisElem T E i).symm
    rw [map_mul, map_prod, map_pow, hfe I, Finset.prod_congr rfl fun i _ => e i]
    ring
  rw [h, mul_zero, reduction_eq_zero_iff, hGG] at hred
  have hG1 : Desingularization.NonarchimedeanAnalysis.supNorm G < 1 := lt_of_le_of_lt (hiso G hGb) hred
  intro I
  have hfI : Desingularization.NonarchimedeanAnalysis.supNorm (f I) < 1 := by
    have := (supNorm_pow_char_le_supNorm_sum_prod_C_add_X_pow cu hcu f (fun I => ⟨1, hf I⟩) I).trans_lt hG1
    by_contra hc; push Not at hc
    exact absurd this (not_lt.2 (one_le_pow₀ hc))
  have hz : reduction _ _ ⟨subst (extendedSubstSeries T E) (f I), isIntegralSeries_subst_extendedSubstSeries T E hp (hf I)⟩ = 0 := by
    rw [reduction_eq_zero_iff]
    exact lt_of_le_of_lt (supNorm_subst_le _ (constantCoeff_extendedSubstSeries T E) (isIntegralSeries_extendedSubstSeries T E hp) ⟨1, hf I⟩) hfI
  rw [hfe I] at hz
  exact (mul_eq_zero.1 hz).resolve_left hd0

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
