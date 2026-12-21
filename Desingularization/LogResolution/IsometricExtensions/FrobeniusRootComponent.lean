module

public import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
public import Desingularization.Ultralimits.CoeffVanishingIdeal
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusRootComponent

section
variable {A M : Type u} [CommRing A] [CommRing M] (φ : A →+* M) (δ : A → M)

structure IsDerivationOver : Prop where
  add : ∀ x y, δ (x + y) = δ x + δ y
  mul : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x

variable {φ δ}

lemma IsDerivationOver.map_zero (h : IsDerivationOver φ δ) : δ 0 = 0 := by
  have := h.add 0 0; simp at this; exact this

lemma IsDerivationOver.map_one (h : IsDerivationOver φ δ) : δ 1 = 0 := by
  have := h.mul 1 1; simp at this; exact this

lemma IsDerivationOver.map_pow (h : IsDerivationOver φ δ) (y : A) (n : ℕ) : δ (y ^ n) = (n : M) * φ y ^ (n - 1) * δ y := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h.mul, ih]
    rcases n with _ | n
    · simp
    · simp only [_root_.map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

lemma IsDerivationOver.map_sum (h : IsDerivationOver φ δ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

end

section
variable {P : Type u} [Field P] {j p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

noncomputable def exponentOfFin (K : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (K m : ℕ)

noncomputable def frobeniusRootComponent (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) : MvPowerSeries (Fin j) P :=
  fun J => (frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f)

lemma coeff_frobeniusRootComponent (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) (J : Fin j →₀ ℕ) :
    coeff J (frobeniusRootComponent f K) = (frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f) := rfl

lemma coeff_pow_char_eq_frobenius_coeff_expand (g : MvPowerSeries (Fin j) P) (L : Fin j →₀ ℕ) :
    coeff L (g ^ p) = frobenius P p (coeff L (expand p (Fact.out : p.Prime).ne_zero g)) := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map]

lemma eq_sum_monomial_mul_frobeniusRootComponent_pow (f : MvPowerSeries (Fin j) P) :
    f = ∑ K : Fin j → Fin p, monomial (exponentOfFin K) (1 : P) * frobeniusRootComponent f K ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  ext I
  rw [map_sum]
  let K0 : Fin j → Fin p := fun m => ⟨I m % p, Nat.mod_lt _ hp.pos⟩
  let Jq : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / p
  have hK0 : exponentOfFin K0 ≤ I := fun m => by simp [exponentOfFin, K0, Nat.mod_le]
  have hIq : I - exponentOfFin K0 = p • Jq := by
    ext m
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, exponentOfFin, K0, Jq,
      Finsupp.coe_equivFunOnFinite_symm]
    have := Nat.div_add_mod (I m) p
    omega
  have hI : exponentOfFin K0 + p • Jq = I := by rw [← hIq]; exact add_tsub_cancel_of_le hK0
  rw [Finset.sum_eq_single K0]
  · rw [coeff_monomial_mul, if_pos hK0, one_mul, coeff_pow_char_eq_frobenius_coeff_expand, hIq, coeff_expand_smul, coeff_frobeniusRootComponent, hI]
    simp
  · intro K _ hK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char_eq_frobenius_coeff_expand]
      obtain ⟨m, hm⟩ : ∃ m, K m ≠ K0 m := by
        by_contra h; push Not at h; exact hK (funext h)
      have hnd : ¬ p ∣ (I - exponentOfFin K) m := by
        intro hd
        apply hm; ext
        have hle' := hle m
        simp only [exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hle'
        simp only [Finsupp.coe_tsub, Pi.sub_apply, exponentOfFin, Finsupp.coe_equivFunOnFinite_symm] at hd
        simp only [K0]
        have h1 := (K m).2
        obtain ⟨c, hc⟩ := hd
        have : I m = K m + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [coeff_expand_of_not_dvd p hp.ne_zero _ hnd, map_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ K0) h

lemma prod_X_pow_eq_monomial (e : Fin j → ℕ) :
    ∏ m, (X m : MvPowerSeries (Fin j) P) ^ e m = monomial (∑ m, Finsupp.single m (e m)) 1 := by
  classical
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

lemma exponentOfFin_eq_sum_single (K : Fin j → Fin p) : exponentOfFin K = ∑ m, Finsupp.single m (K m : ℕ) := by
  classical
  ext m'; simp [exponentOfFin, Finsupp.finsetSum_apply, Finsupp.single_apply]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n m' : ℕ}
  {O : Subalgebra P (MvPowerSeries (Fin n) P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
  (hX : ∀ l, X l ∈ O) {E : Type u} [NormedField E] (ψ : O →+* E)

lemma hasBoundedCoeffs_pderiv {f : MvPowerSeries (Fin n) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin n) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pderiv P m f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun n => ?_⟩
  rw [coeff_pderiv, norm_mul]
  have h1 : ‖((n m : P) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one P (n m + 1); push_cast at this; exact this
  calc _ ≤ C0 * 1 := mul_le_mul (hC _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = C0 := mul_one _

lemma hasBoundedCoeffs_frobeniusRootComponent {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] {f : MvPowerSeries (Fin n) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin n → Fin p) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frobeniusRootComponent f K) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_frobeniusRootComponent]
  set t := ‖(frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f)‖
  have ht : t ^ p ≤ C0 := by
    rw [← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (exponentOfFin K + p • J) f)) ^ p = coeff (exponentOfFin K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (exponentOfFin K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]; exact hC _
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact ((le_self_pow₀ h1.le (Fact.out : p.Prime).ne_zero).trans ht).trans (le_max_right _ _)

include hO in
noncomputable def pderivBounded (m : Fin n) (f : O) : O :=
  ⟨pderiv P m (f : MvPowerSeries (Fin n) P), (hO _).mpr (hasBoundedCoeffs_pderiv ((hO _).mp f.2) m)⟩

include hO hX in
lemma eq_sum_prod_X_pow_mul_frobeniusRootComponent_pow {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] (f : O) : f = ∑ K : Fin n → Fin p, (∏ m, (⟨X m, hX m⟩ : O) ^ (K m : ℕ)) *
    (⟨frobeniusRootComponent (f : MvPowerSeries (Fin n) P) K, (hO _).mpr (hasBoundedCoeffs_frobeniusRootComponent ((hO _).mp f.2) K)⟩ : O) ^ p := by
  apply Subtype.ext
  conv_lhs => rw [eq_sum_monomial_mul_frobeniusRootComponent_pow (f : MvPowerSeries (Fin n) P)]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finsetProd]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [prod_X_pow_eq_monomial, exponentOfFin_eq_sum_single]

variable {ψ} {z' : Fin m' → E} {T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E}

end

end Desingularization.LogResolution.FiberSystems.FrobeniusRootComponent
