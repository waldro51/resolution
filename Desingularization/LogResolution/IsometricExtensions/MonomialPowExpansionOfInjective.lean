module

public import Desingularization.LogResolution.IsometricExtensions.WeightedCoeffBound
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section SupportLeWithCoeffOne

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {σ : Type} {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

lemma coeff_pow_char_pow_eq_zero (a : ℕ) (g : MvPowerSeries σ R) (K : σ →₀ ℕ) (i : σ)
    (hi0 : 0 < K i) (hiq : K i < p ^ a) : coeff K (g ^ p ^ a) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : ExpChar R p := ExpChar.prime Fact.out
  rw [← map_iterateFrobenius_expand p hp g a, coeff_map,
    coeff_expand_of_not_dvd (p ^ a) (pow_ne_zero a hp) g (i := i), map_zero]
  intro h
  exact absurd (Nat.le_of_dvd hi0 h) (not_le.2 hiq)

lemma coeff_mul_pow_char_pow (a : ℕ) (A g : MvPowerSeries σ R) (K : σ →₀ ℕ)
    (hK : ∀ m, K m < p ^ a) : coeff K (A * g ^ p ^ a) = coeff K A * constantCoeff g ^ p ^ a := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (K, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨K1, K2⟩ hx hne
    have hx' : K1 + K2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h2 : K2 = 0
    · subst h2
      rw [add_zero] at hx'
      exact absurd (by rw [hx']) hne
    · obtain ⟨i, hi⟩ : ∃ i, K2 i ≠ 0 := by
        by_contra h
        push Not at h
        exact h2 (Finsupp.ext h)
      have hle : K2 i ≤ K i := by rw [← hx', Finsupp.add_apply]; omega
      rw [coeff_pow_char_pow_eq_zero p a g K2 i (Nat.pos_of_ne_zero hi) (lt_of_le_of_lt hle (hK i)),
        mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero K)) h

end

section
variable {σ : Type} {R : Type u} [CommRing R]

def SupportLeWithCoeffOne (g : MvPowerSeries σ R) (I : σ →₀ ℕ) : Prop :=
  (∀ K, coeff K g ≠ 0 → K ≤ I) ∧ coeff I g = 1

lemma supportLeWithCoeffOne_one : SupportLeWithCoeffOne (1 : MvPowerSeries σ R) 0 := by
  classical
  refine ⟨fun K hK => ?_, by simp⟩
  rw [coeff_one] at hK
  split_ifs at hK with h
  · rw [h]
  · exact absurd rfl hK

lemma SupportLeWithCoeffOne.mul {g h : MvPowerSeries σ R} {I I' : σ →₀ ℕ} (hg : SupportLeWithCoeffOne g I) (hh : SupportLeWithCoeffOne h I') :
    SupportLeWithCoeffOne (g * h) (I + I') := by
  classical
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [coeff_mul] at hK
    obtain ⟨⟨K1, K2⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
    have hx' : K1 + K2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← hx']
    exact add_le_add (hg.1 K1 (left_ne_zero_of_mul hne)) (hh.1 K2 (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (I, I')]
    · rw [hg.2, hh.2, one_mul]
    · rintro ⟨K1, K2⟩ hx hne
      have hx' : K1 + K2 = I + I' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_contra h0
      have h1 := hg.1 K1 (left_ne_zero_of_mul h0)
      have h2 := hh.1 K2 (right_ne_zero_of_mul h0)
      apply hne
      have e1 : K1 = I := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 : K1 i + K2 i = I i + I' i := by
          rw [← Finsupp.add_apply, hx', Finsupp.add_apply]
        omega
      have e2 : K2 = I' := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 : K1 i + K2 i = I i + I' i := by
          rw [← Finsupp.add_apply, hx', Finsupp.add_apply]
        omega
      rw [e1, e2]
    · intro h
      simp at h

lemma SupportLeWithCoeffOne.pow {g : MvPowerSeries σ R} {I : σ →₀ ℕ} (hg : SupportLeWithCoeffOne g I) (n : ℕ) : SupportLeWithCoeffOne (g ^ n) (n • I) := by
  induction n with
  | zero => simpa using supportLeWithCoeffOne_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hg

lemma supportLeWithCoeffOne_C_add_X [Nontrivial R] (c : R) (m : σ) : SupportLeWithCoeffOne (C c + X m : MvPowerSeries σ R) (Finsupp.single m 1) := by
  classical
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [map_add, coeff_C, coeff_X] at hK
    by_cases h0 : K = 0
    · rw [h0]; exact zero_le
    · rw [if_neg h0, zero_add] at hK
      split_ifs at hK with h1
      · rw [h1]
      · exact absurd rfl hK
  · rw [map_add, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), if_pos rfl,
      zero_add]

lemma supportLeWithCoeffOne_prod_C_add_X_pow [Nontrivial R] (c : σ → R) (e : σ → ℕ) (s : Finset σ) :
    SupportLeWithCoeffOne (∏ m ∈ s, (C (c m) + X m : MvPowerSeries σ R) ^ e m)
      (∑ m ∈ s, e m • Finsupp.single m 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportLeWithCoeffOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((supportLeWithCoeffOne_C_add_X (c a) a).pow (e a)).mul ih

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end SupportLeWithCoeffOne

section UnitriangularSystem

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j q : ℕ}

noncomputable def boxIndexToFinsupp (I : Fin j → Fin q) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma boxIndexToFinsupp_apply (I : Fin j → Fin q) (m : Fin j) : boxIndexToFinsupp I m = I m := by simp [boxIndexToFinsupp]

lemma sum_smul_single_eq_boxIndexToFinsupp (I : Fin j → Fin q) : ∑ m, (I m : ℕ) • Finsupp.single m 1 = boxIndexToFinsupp I := by
  ext i; simp [boxIndexToFinsupp_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]

def boxIndexMeasure (I : Fin j → Fin q) : ℕ := ∑ m, (q - (I m : ℕ))

lemma boxIndexMeasure_lt_of_le_of_ne {I I' : Fin j → Fin q} (hle : ∀ m, (I m : ℕ) ≤ I' m) (hne : I' ≠ I) : boxIndexMeasure I' < boxIndexMeasure I := by
  obtain ⟨m, hm⟩ : ∃ m, I' m ≠ I m := by
    by_contra h; push Not at h; exact hne (funext h)
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
  · have := hle i; omega
  · have h1 := hle m; have h2 : (I' m : ℕ) ≠ I m := fun h => hm (Fin.ext h)
    have h3 := (I' m).isLt; omega

end

section
variable {j q : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_le_of_unitriangular_system (c : (Fin j → Fin q) → (Fin j → Fin q) → H)
    (hc0 : ∀ I J, c I J ≠ 0 → ∀ m, (J m : ℕ) ≤ I m) (hc1 : ∀ I, c I I = 1)
    (hcn : ∀ I J, ‖c I J‖ ≤ 1) (w : (Fin j → Fin q) → H) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ J, ‖∑ I, c I J * w I‖ ≤ B) : ∀ I, ‖w I‖ ≤ B := by
  classical
  suffices ∀ n, ∀ I, boxIndexMeasure I = n → ‖w I‖ ≤ B from fun I => this _ I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hI
    have hsplit : ∑ I', c I' I * w I' = w I + ∑ I' ∈ Finset.univ.erase I, c I' I * w I' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I), hc1, one_mul]
    have hw : w I = ∑ I', c I' I * w I' - ∑ I' ∈ Finset.univ.erase I, c I' I * w I' := by
      rw [hsplit]; ring
    rw [hw, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h I) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun I' hI' => ?_
    by_cases h0 : c I' I = 0
    · rw [h0, zero_mul, norm_zero]; exact hB
    · rw [norm_mul]
      have hlt : boxIndexMeasure I' < n := hI ▸ boxIndexMeasure_lt_of_le_of_ne (hc0 I' I h0) (Finset.ne_of_mem_erase hI')
      calc ‖c I' I‖ * ‖w I'‖ ≤ 1 * B := mul_le_mul (hcn I' I) (ih _ hlt I' rfl) (norm_nonneg _)
            zero_le_one
        _ = B := one_mul B

end

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H]
  (f : Fin j → H) (φ : H →+* MvPowerSeries (Fin j) H)

lemma weightedCoeffBound_C {c : H} (hc : ‖c‖ ≤ 1) : WeightedCoeffBound 1 1 (C c : MvPowerSeries (Fin j) H) := fun K => by
  classical
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma weightedCoeffBound_prod {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries (Fin j) H)
    (hg : ∀ i ∈ s, WeightedCoeffBound 1 1 (g i)) : WeightedCoeffBound 1 1 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weightedCoeffBound_one : WeightedCoeffBound (1 : ℝ) 1 (1 : MvPowerSeries (Fin j) H))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).mul zero_le_one
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)) zero_le_one zero_le_one

variable (hφf : ∀ m, φ (f m) = C (f m) + X m)
include hφf

lemma map_monomial_eq_prod_C_add_X_pow {q : ℕ} (I : Fin j → Fin q) :
    φ (∏ m, f m ^ (I m : ℕ)) = ∏ m, (C (f m) + X m : MvPowerSeries (Fin j) H) ^ (I m : ℕ) := by
  rw [map_prod]; simp only [map_pow, hφf]

lemma supportLeWithCoeffOne_map_monomial {q : ℕ} (I : Fin j → Fin q) : SupportLeWithCoeffOne (φ (∏ m, f m ^ (I m : ℕ))) (boxIndexToFinsupp I) := by
  rw [map_monomial_eq_prod_C_add_X_pow f φ hφf, ← sum_smul_single_eq_boxIndexToFinsupp]
  exact supportLeWithCoeffOne_prod_C_add_X_pow (fun m => f m) (fun m => (I m : ℕ)) Finset.univ

lemma norm_coeff_map_monomial_le_one (hf : ∀ m, ‖f m‖ ≤ 1) {q : ℕ} (I : Fin j → Fin q) (J : Fin j →₀ ℕ) :
    ‖coeff J (φ (∏ m, f m ^ (I m : ℕ)))‖ ≤ 1 := by
  rw [map_monomial_eq_prod_C_add_X_pow f φ hφf]
  have hl : ∀ m, WeightedCoeffBound 1 1 (C (f m) + X m : MvPowerSeries (Fin j) H) := fun m =>
    (weightedCoeffBound_C (hf m)).add zero_le_one ((weightedCoeffBound_X zero_le_one m).mono (by norm_num))
  have hp : ∀ m (n : ℕ), WeightedCoeffBound 1 1 ((C (f m) + X m : MvPowerSeries (Fin j) H) ^ n) := by
    intro m n
    simpa using weightedCoeffBound_prod (Finset.range n) (fun _ => (C (f m) + X m : MvPowerSeries (Fin j) H))
      (fun _ _ => hl m)
  have := weightedCoeffBound_prod Finset.univ _ (fun m _ => hp m (I m : ℕ)) J
  simpa using this

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end UnitriangularSystem

section MonomialPowExpansion

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H] (p : ℕ) [Fact p.Prime] [CharP H p]
  (f : Fin j → H) (φ : H →+* MvPowerSeries (Fin j) H)
  (hφ0 : ∀ x, constantCoeff (φ x) = x) (hφf : ∀ m, φ (f m) = C (f m) + X m)
include hφ0

lemma coeff_map_sum_monomial_mul_pow (a : ℕ) (z : (Fin j → Fin (p ^ a)) → H) (J : Fin j → Fin (p ^ a)) :
    coeff (boxIndexToFinsupp J) (φ (∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a)) =
      ∑ I, coeff (boxIndexToFinsupp J) (φ (∏ m, f m ^ (I m : ℕ))) * z I ^ p ^ a := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, map_pow, coeff_mul_pow_char_pow p a _ _ _ (fun m => by rw [boxIndexToFinsupp_apply]; exact (J m).isLt),
    hφ0]

include hφf

lemma norm_pow_coeff_le_of_eq_sum_monomial_mul_pow {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hf : ∀ m, ‖f m‖ ≤ 1)
    (hφν : ∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) (a : ℕ) (x : H)
    (z : (Fin j → Fin (p ^ a)) → H) (hx : x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a) :
    ∀ I, ‖z I‖ ^ p ^ a ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ := by
  have hB : 0 ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ := by positivity
  intro I
  rw [← norm_pow]
  refine norm_le_of_unitriangular_system (fun I J => coeff (boxIndexToFinsupp J) (φ (∏ m, f m ^ (I m : ℕ))))
    (fun I J h m => ?_) (fun I => (supportLeWithCoeffOne_map_monomial f φ hφf I).2)
    (fun I J => norm_coeff_map_monomial_le_one f φ hφf hf I _) (fun I => z I ^ p ^ a) hB (fun J => ?_) I
  · have := (supportLeWithCoeffOne_map_monomial f φ hφf I).1 _ h m
    rwa [boxIndexToFinsupp_apply, boxIndexToFinsupp_apply] at this
  · rw [← coeff_map_sum_monomial_mul_pow p f φ hφ0, ← hx]
    have h1 := hφν x (boxIndexToFinsupp J)
    have hd : (boxIndexToFinsupp J).degree ≤ j * p ^ a := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ m, boxIndexToFinsupp J m ≤ ∑ _m : Fin j, p ^ a :=
            Finset.sum_le_sum fun m _ => by rw [boxIndexToFinsupp_apply]; exact (J m).isLt.le
        _ = j * p ^ a := by simp
    have hνd : 0 < ν ^ (boxIndexToFinsupp J).degree := pow_pos hν0 _
    calc ‖coeff (boxIndexToFinsupp J) (φ x)‖ ≤ ‖x‖ / ν ^ (boxIndexToFinsupp J).degree := by rw [le_div_iff₀ hνd]; exact h1
      _ = ν⁻¹ ^ (boxIndexToFinsupp J).degree * ‖x‖ := by rw [inv_pow, div_eq_inv_mul]
      _ ≤ ν⁻¹ ^ (j * p ^ a) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_inv₀ hν0 |>.2 hν1) hd)
            (norm_nonneg _)

lemma eq_of_sum_monomial_mul_pow_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hf : ∀ m, ‖f m‖ ≤ 1)
    (hφν : ∀ x I, ‖coeff I (φ x)‖ * ν ^ I.degree ≤ ‖x‖) (a : ℕ)
    (z z' : (Fin j → Fin (p ^ a)) → H)
    (h : ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z' I ^ p ^ a) :
    z = z' := by
  have h0 : (0 : H) = ∑ I, (∏ m, f m ^ (I m : ℕ)) * (z I - z' I) ^ p ^ a := by
    simp only [sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  funext I
  have := norm_pow_coeff_le_of_eq_sum_monomial_mul_pow p f φ hφ0 hφf hν0 hν1 hf hφν a 0 (fun I => z I - z' I) h0 I
  rw [norm_zero, mul_zero] at this
  have h2 : ‖z I - z' I‖ ^ p ^ a = 0 := le_antisymm this (by positivity)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero a
    (Fact.out : p.Prime).ne_zero) |>.1 h2))

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end MonomialPowExpansion

section BoxPowSuccEquiv

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [Field H] (p : ℕ)

def digitPowSuccEquiv (a : ℕ) : Fin (p ^ a) × Fin p ≃ Fin (p ^ (a + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ p a).symm)

lemma digitPowSuccEquiv_val (a : ℕ) (x : Fin (p ^ a) × Fin p) : (digitPowSuccEquiv p a x : ℕ) = x.2 + p * x.1 := by
  simp [digitPowSuccEquiv, finProdFinEquiv]

def boxPowSuccEquiv (a : ℕ) : (Fin j → Fin (p ^ a)) × (Fin j → Fin p) ≃ (Fin j → Fin (p ^ (a + 1))) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => digitPowSuccEquiv p a)

lemma boxPowSuccEquiv_apply (a : ℕ) (e : Fin j → Fin (p ^ a)) (i : Fin j → Fin p) (m : Fin j) :
    (boxPowSuccEquiv p a (e, i) m : ℕ) = i m + p * e m := by
  simp [boxPowSuccEquiv, digitPowSuccEquiv_val]

variable [Fact p.Prime] [CharP H p] (y : Fin j → H)

theorem exists_sum_monomial_mul_pow_pow_of_exists_sum_pow (hy : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p)
    (a : ℕ) : ∀ x : H, ∃ c : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p ^ a := by
  induction a with
  | zero =>
    intro x
    refine ⟨fun _ => x, ?_⟩
    have h0 : 0 < p ^ 0 := by rw [pow_zero]; exact Nat.one_pos
    have hu : ∀ I : Fin j → Fin (p ^ 0), I = fun _ => ⟨0, h0⟩ := fun I => funext fun m =>
      Fin.ext (by
        have h1 : (I m : ℕ) < 1 := by simpa using (I m).isLt
        show (I m : ℕ) = 0; omega)
    rw [Finset.sum_eq_single (fun _ => ⟨0, h0⟩)]
    · simp
    · intro b _ hb; exact absurd (hu b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ a ih =>
    intro x
    obtain ⟨c, hc⟩ := hy x
    choose d hd using fun I => ih (c I)
    refine ⟨fun E => d ((boxPowSuccEquiv p a).symm E).2 ((boxPowSuccEquiv p a).symm E).1, ?_⟩
    rw [← Equiv.sum_comp (boxPowSuccEquiv p a), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [hc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hd I, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_succ, ← mul_assoc]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [boxPowSuccEquiv_apply, ← pow_mul, ← pow_add, mul_comm p]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end BoxPowSuccEquiv

section MonomialPowExpansionOfInjective

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {j : ℕ} {H : Type u} [Field H] (p : ℕ) [Fact p.Prime] [CharP H p] (f y : Fin j → H)

theorem exists_eq_sum_monomial_mul_pow_of_injective (hy : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p)
    (a : ℕ) (hind : ∀ z : (Fin j → Fin (p ^ a)) → H,
      ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 → z = 0) (x : H) :
    ∃ z : (Fin j → Fin (p ^ a)) → H, x = ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a := by
  classical
  let K : Subfield H := (iterateFrobenius H p a).fieldRange
  have hK : ∀ k : K, ∃ z : H, z ^ p ^ a = k := fun k => by
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 k.2
    exact ⟨z, by rw [← hz, iterateFrobenius_def]⟩
  have hKmem : ∀ z : H, z ^ p ^ a ∈ K := fun z =>
    RingHom.mem_fieldRange.2 ⟨z, by rw [iterateFrobenius_def]⟩
  let v : (Fin j → Fin (p ^ a)) → H := fun I => ∏ m, f m ^ (I m : ℕ)
  let w : (Fin j → Fin (p ^ a)) → H := fun I => ∏ m, y m ^ (I m : ℕ)
  have hsmul : ∀ (k : K) (h : H), k • h = (k : H) * h := fun k h => rfl
  have hw : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨c, hc⟩ := exists_sum_monomial_mul_pow_pow_of_exists_sum_pow p y hy a x
    rw [hc]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : w I * c I ^ p ^ a = (⟨c I ^ p ^ a, hKmem _⟩ : K) • w I := by rw [hsmul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    choose z hz using fun I => hK (g I)
    have h0 : ∑ I, (∏ m, f m ^ (I m : ℕ)) * z I ^ p ^ a = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hsmul, hz, mul_comm]
    have hzI := congrFun (hind z h0) I
    apply Subtype.ext
    rw [← hz I, hzI, Pi.zero_apply, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero)]
    rfl
  have hfin : Module.Finite K H := ⟨Submodule.fg_def.2 ⟨_, Set.finite_range w, hw⟩⟩
  have hle : Module.finrank K H ≤ Fintype.card (Fin j → Fin (p ^ a)) := by
    have := finrank_range_le_card (R := K) w
    rwa [Set.finrank, hw, finrank_top] at this
  have hge := hv.fintype_card_le_finrank
  have hspan := hv.span_eq_top_of_card_eq_finrank' (le_antisymm hge hle)
  have hx : x ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  choose z hz using fun I => hK (g I)
  refine ⟨z, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hsmul, ← hz I, mul_comm]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end MonomialPowExpansionOfInjective
