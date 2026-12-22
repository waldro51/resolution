module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.PowerSeries.Basic
public import Desingularization.ReductionOrder.DivXOfFirstVar
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section ReductionOrder

section CoeffwiseCloseness

open PowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_add_lt_one {a b : P} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_one (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_sum_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → P) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (h1 : ‖f i₀‖ = 1) (h : ∀ i ∈ s, i ≠ i₀ → ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ = 1 := by
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : ‖∑ i ∈ s.erase i₀, f i‖ < 1 :=
    norm_sum_lt_one _ _ fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hlt.ne'), h1]
  exact max_eq_left hlt.le

def HasIntegralCoeffs (x : PowerSeries P) : Prop := ∀ n, ‖coeff n x‖ ≤ 1

def IsCloseCoeffwise (x y : PowerSeries P) : Prop := ∀ n, ‖coeff n (x - y)‖ < 1

def LowCoeffsNormLtOne (M : ℕ) (x : PowerSeries P) : Prop := ∀ n, n < M → ‖coeff n x‖ < 1

lemma HasIntegralCoeffs.mul {x y : PowerSeries P} (hx : HasIntegralCoeffs x) (hy : HasIntegralCoeffs y) : HasIntegralCoeffs (x * y) := fun n => by
  rw [coeff_mul]
  refine norm_sum_le_one _ _ fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hx _) (norm_nonneg _) (hy _)

lemma hasIntegralCoeffs_powerSeries_one : HasIntegralCoeffs (1 : PowerSeries P) := fun n => by
  rw [coeff_one]
  split_ifs <;> simp

lemma hasIntegralCoeffs_C_of_norm_le_one {a : P} (ha : ‖a‖ ≤ 1) : HasIntegralCoeffs (C a : PowerSeries P) := fun n => by
  rw [coeff_C]
  split_ifs <;> simp [ha]

lemma HasIntegralCoeffs.pow {x : PowerSeries P} (hx : HasIntegralCoeffs x) (n : ℕ) : HasIntegralCoeffs (x ^ n) := by
  induction n with
  | zero => simpa using hasIntegralCoeffs_powerSeries_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

lemma isCloseCoeffwise_refl (x : PowerSeries P) : IsCloseCoeffwise x x := fun n => by simp

lemma IsCloseCoeffwise.symm {x y : PowerSeries P} (h : IsCloseCoeffwise x y) : IsCloseCoeffwise y x := fun n => by
  rw [← neg_sub, map_neg, norm_neg]
  exact h n

lemma IsCloseCoeffwise.trans {x y z : PowerSeries P} (h1 : IsCloseCoeffwise x y) (h2 : IsCloseCoeffwise y z) : IsCloseCoeffwise x z := fun n => by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e, map_add]
  exact norm_add_lt_one (h1 n) (h2 n)

lemma IsCloseCoeffwise.add {x y x' y' : PowerSeries P} (h1 : IsCloseCoeffwise x x') (h2 : IsCloseCoeffwise y y') : IsCloseCoeffwise (x + y) (x' + y') :=
  fun n => by
  have e : x + y - (x' + y') = (x - x') + (y - y') := by ring
  rw [e, map_add]
  exact norm_add_lt_one (h1 n) (h2 n)

lemma isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs {x y : PowerSeries P} (hx : IsCloseCoeffwise x 0) (hy : HasIntegralCoeffs y) : IsCloseCoeffwise (x * y) 0 := fun n => by
  rw [sub_zero, coeff_mul]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [norm_mul]
  have h0 := hx i.1
  rw [sub_zero] at h0
  calc ‖coeff i.1 x‖ * ‖coeff i.2 y‖ ≤ ‖coeff i.1 x‖ * 1 :=
        mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h0

end Desingularization.NilpotentDerivations.OrderIdeals

end CoeffwiseCloseness

section ReductionOrder

open PowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

open Classical in
noncomputable def reductionOrder (x : PowerSeries P) : ℕ∞ :=
  if h : ∃ n, 1 ≤ ‖coeff n x‖ then (Nat.find h : ℕ∞) else ⊤

lemma reductionOrder_eq_top_iff {x : PowerSeries P} : reductionOrder x = ⊤ ↔ ∀ n, ‖coeff n x‖ < 1 := by
  classical
  unfold reductionOrder
  split_ifs with h
  · simp only [ENat.coe_ne_top, false_iff, not_forall, not_lt]; exact h
  · simp only [true_iff]; intro n; by_contra hc; exact h ⟨n, not_lt.1 hc⟩

lemma reductionOrder_eq_coe_iff {x : PowerSeries P} {m : ℕ} :
    reductionOrder x = m ↔ 1 ≤ ‖coeff m x‖ ∧ ∀ n, n < m → ‖coeff n x‖ < 1 := by
  classical
  unfold reductionOrder
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    simp only [not_le]
  · simp only [ENat.top_ne_coe, false_iff, not_and]
    intro h1; exact absurd ⟨m, h1⟩ h

lemma reductionOrder_eq_of_isCloseCoeffwise {x y : PowerSeries P} (h : IsCloseCoeffwise x y) : reductionOrder x = reductionOrder y := by
  have key : ∀ {x y : PowerSeries P}, IsCloseCoeffwise x y → ∀ n, 1 ≤ ‖coeff n x‖ → 1 ≤ ‖coeff n y‖ := by
    intro x y h n hn
    by_contra hc; push Not at hc
    have e1 : coeff n x = coeff n (x - y) + coeff n y := by rw [map_sub]; ring
    have h2 := norm_add_lt_one (h n) hc
    rw [← e1] at h2; linarith
  have e : ∀ n, 1 ≤ ‖coeff n x‖ ↔ 1 ≤ ‖coeff n y‖ := fun n => ⟨key h n, key h.symm n⟩
  classical
  unfold reductionOrder
  have hex : (∃ n, 1 ≤ ‖coeff n x‖) ↔ (∃ n, 1 ≤ ‖coeff n y‖) := exists_congr e
  by_cases hx : ∃ n, 1 ≤ ‖coeff n x‖
  · have hy := hex.1 hx
    rw [dif_pos hx, dif_pos hy, Nat.cast_inj]
    exact (Nat.find_congr' (fun {n} => e n))
  · have hy : ¬ ∃ n, 1 ≤ ‖coeff n y‖ := fun h' => hx (hex.2 h')
    rw [dif_neg hx, dif_neg hy]

lemma reductionOrder_add (x y : PowerSeries P) : min (reductionOrder x) (reductionOrder y) ≤ reductionOrder (x + y) := by
  by_cases htop : reductionOrder (x + y) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨m, hm0⟩ := ENat.ne_top_iff_exists.1 htop
    have h := hm0.symm
    have hm := (reductionOrder_eq_coe_iff.1 h).1
    rw [map_add] at hm
    have : 1 ≤ ‖coeff m x‖ ∨ 1 ≤ ‖coeff m y‖ := by
      by_contra hc; push Not at hc; linarith [norm_add_lt_one hc.1 hc.2]
    have low : ∀ z : PowerSeries P, 1 ≤ ‖coeff m z‖ → reductionOrder z ≤ m := by
      intro z hz
      by_cases hzt : reductionOrder z = ⊤
      · exact absurd hz (not_le.2 (reductionOrder_eq_top_iff.1 hzt m))
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hzt
        have hz' := hk.symm
        rw [hz', Nat.cast_le]; by_contra hc; push Not at hc
        exact absurd hz (not_le.2 ((reductionOrder_eq_coe_iff.1 hz').2 m hc))
    rcases this with hx | hy
    · rw [h]; exact (min_le_left _ _).trans (low x hx)
    · rw [h]; exact (min_le_right _ _).trans (low y hy)

lemma reductionOrder_eq_zero_iff {x : PowerSeries P} : reductionOrder x = 0 ↔ 1 ≤ ‖constantCoeff x‖ := by
  have := reductionOrder_eq_coe_iff (x := x) (m := 0)
  simp only [Nat.cast_zero, not_lt_zero', false_implies, implies_true, and_true, coeff_zero_eq_constantCoeff_apply] at this
  exact this

lemma isCloseCoeffwise_zero_iff {x : PowerSeries P} : IsCloseCoeffwise x 0 ↔ reductionOrder x = ⊤ := by
  rw [reductionOrder_eq_top_iff]; simp [IsCloseCoeffwise]

lemma reductionOrder_mul {x y : PowerSeries P} (hx : HasIntegralCoeffs x) (hy : HasIntegralCoeffs y) : reductionOrder (x * y) = reductionOrder x + reductionOrder y := by
  classical
  by_cases hat : reductionOrder x = ⊤
  · rw [hat, top_add, ← isCloseCoeffwise_zero_iff]; exact isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs (isCloseCoeffwise_zero_iff.2 hat) hy
  by_cases hbt : reductionOrder y = ⊤
  · rw [hbt, add_top, ← isCloseCoeffwise_zero_iff, mul_comm]; exact isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs (isCloseCoeffwise_zero_iff.2 hbt) hx
  obtain ⟨a, ha0⟩ := ENat.ne_top_iff_exists.1 hat
  obtain ⟨b, hb0⟩ := ENat.ne_top_iff_exists.1 hbt
  have ha := ha0.symm; have hb := hb0.symm
  rw [ha, hb]
  have ha' := reductionOrder_eq_coe_iff.1 ha; have hb' := reductionOrder_eq_coe_iff.1 hb
  have hxa : ‖coeff a x‖ = 1 := le_antisymm (hx a) ha'.1
  have hyb : ‖coeff b y‖ = 1 := le_antisymm (hy b) hb'.1
  have small : ∀ i j : ℕ, i + j ≤ a + b → (i, j) ≠ (a, b) → ‖coeff i x * coeff j y‖ < 1 := by
    intro i j hij hne
    rw [norm_mul]
    rcases lt_or_ge i a with hi | hi
    · calc ‖coeff i x‖ * ‖coeff j y‖ ≤ ‖coeff i x‖ * 1 := mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact ha'.2 i hi
    · have hj : j < b := by
        rcases lt_or_ge j b with hj | hj
        · exact hj
        · exfalso; apply hne; ext <;> simp <;> omega
      calc ‖coeff i x‖ * ‖coeff j y‖ ≤ 1 * ‖coeff j y‖ := mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hb'.2 j hj
  rw [← Nat.cast_add, reductionOrder_eq_coe_iff]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_mul, norm_sum_eq_one _ _ (a, b) (by simp) (by rw [norm_mul, hxa, hyb, one_mul])]
    intro i hi hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    exact small i.1 i.2 hi.le hne
  · rw [coeff_mul]
    refine norm_sum_lt_one _ _ fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    refine small i.1 i.2 (by omega) ?_
    intro h; rw [Prod.ext_iff] at h; simp at h; omega

lemma reductionOrder_pow {x : PowerSeries P} (hx : HasIntegralCoeffs x) (n : ℕ) : reductionOrder (x ^ n) = n * reductionOrder x := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [reductionOrder_eq_zero_iff, constantCoeff_one, norm_one]
  | succ n ih => rw [pow_succ, reductionOrder_mul (hx.pow n) hx, ih]; push_cast; ring

end Desingularization.NilpotentDerivations.OrderIdeals

end ReductionOrder

end ReductionOrder

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {S : Type*} [CommRing S] {j : ℕ} {τ : Type*}

lemma hasSubst_of_constantCoeff_eq_zero {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma subst_eq_C_add_sum_mul_subst_divXOfFirstVar {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0)
    (g : MvPowerSeries (Fin j) S) :
    subst a g = C (constantCoeff g) + ∑ m, a m * subst a (divXOfFirstVar m g) := by
  have hs := hasSubst_of_constantCoeff_eq_zero ha
  conv_lhs => rw [eq_C_add_sum_X_mul_divXOfFirstVar g]
  rw [← MvPowerSeries.substAlgHom_apply hs, map_add, map_sum]
  simp only [map_mul, substAlgHom_X]
  congr 1
  · have : (C (constantCoeff g) : MvPowerSeries (Fin j) S) = algebraMap S _ (constantCoeff g) := rfl
    rw [this, (MvPowerSeries.substAlgHom hs).commutes]
    rfl
  · simp only [MvPowerSeries.substAlgHom_apply hs]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {a : Fin j → MvPowerSeries τ S} (ha : ∀ m, constantCoeff (a m) = 0)
    (g : MvPowerSeries (Fin j) S) : constantCoeff (subst a g) = constantCoeff g := by
  rw [subst_eq_C_add_sum_mul_subst_divXOfFirstVar ha, map_add, map_sum, constantCoeff_C]
  simp [ha]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma norm_coeff_divXOfFirstVar_le {m : Fin j} {g : MvPowerSeries (Fin j) P} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ I, ‖coeff I g‖ ≤ c) (J : Fin j →₀ ℕ) : ‖coeff J (divXOfFirstVar m g)‖ ≤ c := by
  rw [coeff_divXOfFirstVar]; split_ifs
  · exact hg _
  · simpa using hc

lemma norm_coeff_divXOfFirstVar_lt_one {m : Fin j} {g : MvPowerSeries (Fin j) P}
    (hg : ∀ I, ‖coeff I g‖ < 1) (J : Fin j →₀ ℕ) : ‖coeff J (divXOfFirstVar m g)‖ < 1 := by
  rw [coeff_divXOfFirstVar]; split_ifs
  · exact hg _
  · simp

lemma norm_coeff_mul_le_one_of_constantCoeff_eq_zero {u s : PowerSeries P} (hu0 : PowerSeries.constantCoeff u = 0) (hu : HasIntegralCoeffs u)
    {n : ℕ} (hs : ∀ b, b < n → ‖PowerSeries.coeff b s‖ ≤ 1) : ‖PowerSeries.coeff n (u * s)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le_one _ _ fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]; simp
  · rw [norm_mul]; exact mul_le_one₀ (hu _) (norm_nonneg _) (hs _ (by omega))

lemma norm_coeff_mul_lt_one_of_constantCoeff_eq_zero {u s : PowerSeries P} (hu0 : PowerSeries.constantCoeff u = 0) (hu : HasIntegralCoeffs u)
    {n : ℕ} (hs : ∀ b, b < n → ‖PowerSeries.coeff b s‖ < 1) : ‖PowerSeries.coeff n (u * s)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rcases Nat.eq_zero_or_pos i.1 with h | h
  · rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]; simp
  · rw [norm_mul]
    calc ‖PowerSeries.coeff i.1 u‖ * ‖PowerSeries.coeff i.2 s‖ ≤ 1 * ‖PowerSeries.coeff i.2 s‖ :=
          mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hs _ (by omega)

variable {U : Fin j → PowerSeries P}

lemma hasIntegralCoeffs_subst_of_norm_coeff_le_one (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0) (hU : ∀ m, HasIntegralCoeffs (U m))
    {g : MvPowerSeries (Fin j) P} (hg : ∀ I, ‖coeff I g‖ ≤ 1) : HasIntegralCoeffs (subst U g) := by
  have key : ∀ M, ∀ g : MvPowerSeries (Fin j) P, (∀ I, ‖coeff I g‖ ≤ 1) →
      ∀ n, n < M → ‖PowerSeries.coeff n (subst U g)‖ ≤ 1 := by
    intro M
    induction M with
    | zero => intro g _ n hn; omega
    | succ M ih =>
      intro g hg n hn
      rw [subst_eq_C_add_sum_mul_subst_divXOfFirstVar hU0, map_add, map_sum]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hasIntegralCoeffs_C_of_norm_le_one (hg 0) n
      · refine norm_sum_le_one _ _ fun m _ => norm_coeff_mul_le_one_of_constantCoeff_eq_zero (hU0 m) (hU m) fun b hb =>
          ih _ (norm_coeff_divXOfFirstVar_le zero_le_one hg) b (by omega)
  exact fun n => key (n + 1) g hg n (by omega)

lemma isCloseCoeffwise_subst_zero_of_norm_coeff_lt_one (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0) (hU : ∀ m, HasIntegralCoeffs (U m))
    {g : MvPowerSeries (Fin j) P} (hg : ∀ I, ‖coeff I g‖ < 1) : IsCloseCoeffwise (subst U g) 0 := by
  have key : ∀ M, ∀ g : MvPowerSeries (Fin j) P, (∀ I, ‖coeff I g‖ < 1) →
      ∀ n, n < M → ‖PowerSeries.coeff n (subst U g)‖ < 1 := by
    intro M
    induction M with
    | zero => intro g _ n hn; omega
    | succ M ih =>
      intro g hg n hn
      rw [subst_eq_C_add_sum_mul_subst_divXOfFirstVar hU0, map_add, map_sum]
      refine norm_add_lt_one ?_ ?_
      · have : (C (constantCoeff g) : PowerSeries P) = PowerSeries.C (constantCoeff g) := rfl
        rw [this, PowerSeries.coeff_C]; split_ifs
        · rw [← coeff_zero_eq_constantCoeff_apply]; exact hg 0
        · simp
      · refine norm_sum_lt_one _ _ fun m _ => norm_coeff_mul_lt_one_of_constantCoeff_eq_zero (hU0 m) (hU m) fun b hb =>
          ih _ (norm_coeff_divXOfFirstVar_lt_one hg) b (by omega)
  exact fun n => by rw [sub_zero]; exact key (n + 1) g hg n (by omega)

end

end Desingularization.NilpotentDerivations.OrderIdeals
