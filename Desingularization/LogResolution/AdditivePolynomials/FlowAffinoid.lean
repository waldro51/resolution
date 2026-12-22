module

public import Desingularization.LogResolution.AdditivePolynomials.DerivationKernel
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section

section PowerSeriesRestriction

namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open PowerSeries

section
variable {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]

lemma eq_of_map_eq_of_injective (ι : S →+* T) (hι : Function.Injective ι) {f g : PowerSeries S}
    (h : PowerSeries.map ι f = PowerSeries.map ι g) : f = g := by
  ext n
  apply hι
  have := congrArg (PowerSeries.coeff n) h
  simpa using this

lemma map_mk_of_coeff_eq (ι : S →+* T) (φ : A →+* PowerSeries T)
    (g : A → ℕ → S) (hg : ∀ a n, ι (g a n) = coeff n (φ a)) (a : A) :
    PowerSeries.map ι (PowerSeries.mk (g a)) = φ a := by
  ext n
  simp [hg]

noncomputable def powerSeriesCodRestrict (ι : S →+* T) (hι : Function.Injective ι) (φ : A →+* PowerSeries T)
    (g : A → ℕ → S) (hg : ∀ a n, ι (g a n) = coeff n (φ a)) : A →+* PowerSeries S where
  toFun a := PowerSeries.mk (g a)
  map_one' := eq_of_map_eq_of_injective ι hι (by rw [map_mk_of_coeff_eq ι φ g hg, map_one, map_one])
  map_mul' a b := eq_of_map_eq_of_injective ι hι (by rw [map_mul, map_mk_of_coeff_eq ι φ g hg, map_mk_of_coeff_eq ι φ g hg,
    map_mk_of_coeff_eq ι φ g hg, map_mul])
  map_zero' := eq_of_map_eq_of_injective ι hι (by rw [map_mk_of_coeff_eq ι φ g hg, map_zero, map_zero])
  map_add' a b := eq_of_map_eq_of_injective ι hι (by rw [map_add, map_mk_of_coeff_eq ι φ g hg, map_mk_of_coeff_eq ι φ g hg,
    map_mk_of_coeff_eq ι φ g hg, map_add])

lemma map_powerSeriesCodRestrict (ι : S →+* T) (hι : Function.Injective ι) (φ : A →+* PowerSeries T)
    (g : A → ℕ → S) (hg : ∀ a n, ι (g a n) = coeff n (φ a)) (a : A) :
    PowerSeries.map ι (powerSeriesCodRestrict ι hι φ g hg a) = φ a := map_mk_of_coeff_eq ι φ g hg a

end

section
variable {K R : Type*} [CommRing K] [CommRing R] (p : ℕ) [hp : Fact p.Prime]

lemma X_pow_dvd_sub_apply_pow_of_constantCoeff_eq [CharP (PowerSeries R) p] (φ₁ φ₂ : K →+* PowerSeries R)
    (h0 : ∀ y, constantCoeff (φ₁ y) = constantCoeff (φ₂ y)) (N : ℕ) (μ : K) :
    (X : PowerSeries R) ^ (p ^ N) ∣ φ₁ (μ ^ p ^ N) - φ₂ (μ ^ p ^ N) := by
  rw [map_pow, map_pow, ← sub_pow_char_pow]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.2 (by rw [map_sub, h0, sub_self])) _

lemma eq_zero_of_forall_X_pow_dvd {f : PowerSeries R} (h : ∀ N, (X : PowerSeries R) ^ (p ^ N) ∣ f) : f = 0 := by
  ext n
  have := X_pow_dvd_iff.1 (h n) n (Nat.lt_pow_self hp.out.one_lt)
  simpa using this

lemma apply_eq_apply_of_forall_exists_pow_eq [CharP (PowerSeries R) p] (φ₁ φ₂ : K →+* PowerSeries R)
    (h0 : ∀ y, constantCoeff (φ₁ y) = constantCoeff (φ₂ y)) (z : K)
    (hz : ∀ N, ∃ μ, μ ^ p ^ N = z) : φ₁ z = φ₂ z := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_X_pow_dvd p
  intro N
  obtain ⟨μ, rfl⟩ := hz N
  exact X_pow_dvd_sub_apply_pow_of_constantCoeff_eq p φ₁ φ₂ h0 N μ

theorem ringHom_ext_of_pBasis [CharP (PowerSeries R) p] {j : ℕ} (b : Fin j → K)
    (hb : ∀ y : K, ∃ c : (Fin j → Fin p) → K, y = ∑ I, (∏ i, b i ^ (I i : ℕ)) * c I ^ p)
    (φ₁ φ₂ : K →+* PowerSeries R) (h0 : ∀ y, constantCoeff (φ₁ y) = constantCoeff (φ₂ y))
    (hb' : ∀ i, φ₁ (b i) = φ₂ (b i)) : φ₁ = φ₂ := by
  have key : ∀ N y, (X : PowerSeries R) ^ (p ^ N) ∣ φ₁ y - φ₂ y := by
    intro N
    induction N with
    | zero => intro y; simpa [X_dvd_iff, sub_eq_zero] using h0 y
    | succ N ih =>
      intro y
      obtain ⟨c, rfl⟩ := hb y
      have : φ₁ (∑ I, (∏ i, b i ^ (I i : ℕ)) * c I ^ p) - φ₂ (∑ I, (∏ i, b i ^ (I i : ℕ)) * c I ^ p)
          = ∑ I, (∏ i, φ₂ (b i) ^ (I i : ℕ)) * (φ₁ (c I) - φ₂ (c I)) ^ p := by
        simp only [map_sum, map_mul, map_prod, map_pow, hb', ← Finset.sum_sub_distrib, sub_pow_char,
          mul_sub]
      rw [this]
      apply Finset.dvd_sum
      intro I _
      apply Dvd.dvd.mul_left
      rw [pow_succ, pow_mul]
      exact pow_dvd_pow_of_dvd (ih _) p
  ext y : 1
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_X_pow_dvd p (fun N => key N y)

end

section
variable (p : ℕ) [hp : Fact p.Prime]

lemma choose_add_zmod_eq_zero {N l n : ℕ} (hl : l < p ^ N) (hn : n < p ^ N) (hq : p ^ N ≤ l + n) :
    ((l + n).choose l : ZMod p) = 0 := by
  have h1 : ((Polynomial.X + 1 : Polynomial (ZMod p)) ^ (l + n)) =
      (Polynomial.X + 1) ^ (l + n - p ^ N) * (Polynomial.X ^ p ^ N + 1) := by
    have e : (Polynomial.X ^ p ^ N + 1 : Polynomial (ZMod p)) = (Polynomial.X + 1) ^ p ^ N := by
      rw [add_pow_char_pow, one_pow]
    rw [e, ← pow_add]
    congr 1
    omega
  have h2 := congrArg (fun f => AddMonoidAlgebra.coeff f l) h1
  simp only [Polynomial.coeff_X_add_one_pow, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_mul_X_pow'] at h2
  rw [h2, if_neg (by omega), zero_add, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

lemma choose_add_eq_zero_of_charP {R : Type*} [CommRing R] [CharP R p] {N l n : ℕ} (hl : l < p ^ N)
    (hn : n < p ^ N) (hq : p ^ N ≤ l + n) : ((l + n).choose l : R) = 0 := by
  have := choose_add_zmod_eq_zero p hl hn hq
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at this
  exact (CharP.cast_eq_zero_iff R p _).2 this

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end PowerSeriesRestriction

section TruncatedTaylorProjection

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open PowerSeries

section
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (ψ : R →+* PowerSeries R) (b : R)

noncomputable def truncatedTaylorProjection (q : ℕ) (y : R) : R := ∑ n ∈ Finset.range q, coeff n (ψ y) * (-b) ^ n

lemma coeff_pow_apply_neg (hb : ψ b = C b + X) (n i : ℕ) :
    coeff i (ψ (-b) ^ n) = (-1) ^ n * (b ^ (n - i) * (n.choose i : R)) := by
  have e : ψ (-b) ^ n = C ((-1 : R) ^ n) *
      (((Polynomial.X + Polynomial.C b) ^ n : Polynomial R) : PowerSeries R) := by
    rw [map_neg, hb, neg_pow, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_C, map_pow, map_neg, map_one, add_comm]
  rw [e, coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

lemma sum_choose_mul_neg_one_pow_eq_zero {m k : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    ∑ l ∈ Finset.range (m + 1), (m.choose l : R) * (-1) ^ (k - l) = 0 := by
  have h : ∀ l ∈ Finset.range (m + 1), (m.choose l : R) * (-1) ^ (k - l) =
      (-1) ^ (k - m) * ((1 : R) ^ l * (-1) ^ (m - l) * (m.choose l : R)) := by
    intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [one_pow, one_mul, mul_comm ((-1 : R) ^ (m - l)), mul_left_comm, ← pow_add]
    congr 2; omega
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ← add_pow, add_neg_cancel, zero_pow hm.ne',
    mul_zero]

theorem coeff_apply_truncatedTaylorProjection_eq_zero (hb : ψ b = C b + X)
    (hit : ∀ y l m, coeff l (ψ (coeff m (ψ y))) = ((l + m).choose l : R) * coeff (l + m) (ψ y))
    (N m : ℕ) (hm0 : 0 < m) (hm : m < p ^ N) (y : R) : coeff m (ψ (truncatedTaylorProjection ψ b (p ^ N) y)) = 0 := by
  set q := p ^ N with hq
  set D : ℕ → R := fun k => coeff k (ψ y) with hD
  let g : ℕ → ℕ → R := fun k l =>
    (k.choose m : R) * D k * b ^ (k - m) * ((m.choose l : R) * (-1) ^ (k - l))
  have hterm : ∀ n ∈ Finset.range q, ∀ l ∈ Finset.range (m + 1),
      coeff l (ψ (D n)) * coeff (m - l) (ψ (-b) ^ n) = if l + n < q then g (l + n) l else 0 := by
    intro n hn l hl
    have hn' : n < q := Finset.mem_range.1 hn
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [coeff_pow_apply_neg ψ b hb, hD, hit]
    split_ifs with h
    · by_cases hmk : m ≤ l + n
      · have hc : ((l + n).choose m : R) * (m.choose l : R) =
            ((l + n).choose l : R) * (n.choose (m - l) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hl', Nat.add_sub_cancel_left]
        have e1 : n - (m - l) = l + n - m := by omega
        have e2 : (-1 : R) ^ n = (-1) ^ (l + n - l) := by rw [Nat.add_sub_cancel_left]
        simp only [g]
        rw [e1, e2]
        linear_combination (-(D (l + n) * b ^ (l + n - m) * (-1) ^ (l + n - l))) * hc
      · have h1 : n.choose (m - l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : (l + n).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [g, h1, h2]
    · have := choose_add_eq_zero_of_charP p (R := R) (N := N) (l := l) (n := n) (by omega) hn' (by omega)
      rw [this]; ring
  have hsum : ∀ l ∈ Finset.range (m + 1),
      ∑ n ∈ Finset.range q, (if l + n < q then g (l + n) l else 0) =
        ∑ k ∈ Finset.range q, g k l := by
    intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hlq : l ≤ q := by omega
    rw [← Finset.sum_filter]
    have hf : (Finset.range q).filter (fun n => l + n < q) = Finset.range (q - l) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf]
    have hsplit := Finset.sum_range_add (fun k => g k l) l (q - l)
    rw [Nat.add_sub_cancel' hlq] at hsplit
    rw [hsplit, Finset.sum_eq_zero (s := Finset.range l), zero_add]
    intro k hk
    have : k.choose m = 0 := Nat.choose_eq_zero_of_lt (by simp at hk; omega)
    simp [g, this]
  have hk : ∀ k ∈ Finset.range q, ∑ l ∈ Finset.range (m + 1), g k l = 0 := by
    intro k _
    simp only [g]
    rw [← Finset.mul_sum]
    by_cases hmk : m ≤ k
    · rw [sum_choose_mul_neg_one_pow_eq_zero hm0 hmk, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  calc coeff m (ψ (truncatedTaylorProjection ψ b q y))
      = ∑ n ∈ Finset.range q, ∑ l ∈ Finset.range (m + 1),
          coeff l (ψ (D n)) * coeff (m - l) (ψ (-b) ^ n) := by
        simp only [truncatedTaylorProjection, map_sum, map_mul, map_pow, coeff_mul]
        exact Finset.sum_congr rfl fun n _ => Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (ψ (coeff n (ψ y))) * coeff j (ψ (-b) ^ n)) m
    _ = ∑ n ∈ Finset.range q, ∑ l ∈ Finset.range (m + 1), (if l + n < q then g (l + n) l else 0) :=
        Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun l hl => hterm n hn l hl
    _ = ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range q, g k l := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl hsum
    _ = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero hk

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end TruncatedTaylorProjection

section HasseTaylor

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type*} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_finsum_le {ι : Type*} {g : ι → P} {C : ℝ} (hC : 0 ≤ C) (h : ∀ d, ‖g d‖ ≤ C) :
    ‖∑ᶠ d, g d‖ ≤ C := by
  classical
  by_cases hs : (Function.support g).Finite
  · rw [finsum_eq_sum g hs]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i
  · rw [finsum_of_infinite_support hs, norm_zero]
    exact hC

def HasBoundedCoeffs (ρ : ℝ) (N : ℕ) (F : MvPowerSeries (Option σ) P) : Prop :=
  ∀ e : Option σ →₀ ℕ, ‖MvPowerSeries.coeff e F‖ ≤ 1 ∧
    (0 < e none → e none ≤ N → ‖MvPowerSeries.coeff e F‖ ≤ ρ)

lemma hasBoundedCoeffs_one {ρ : ℝ} {N : ℕ} (hρ : 0 ≤ ρ) : HasBoundedCoeffs ρ N (1 : MvPowerSeries (Option σ) P) := by
  classical
  intro e
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h
    simp
  · simp [hρ]

lemma HasBoundedCoeffs.mul {ρ : ℝ} {N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {F G : MvPowerSeries (Option σ) P}
    (hF : HasBoundedCoeffs ρ N F) (hG : HasBoundedCoeffs ρ N G) : HasBoundedCoeffs ρ N (F * G) := by
  classical
  intro e
  rw [MvPowerSeries.coeff_mul]
  constructor
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hF _).1 (norm_nonneg _) (hG _).1
  · intro h0 hN
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hs : x.1 none + x.2 none = e none := by rw [← hx]; rfl
    rw [norm_mul]
    by_cases h1 : 0 < x.1 none
    · calc ‖MvPowerSeries.coeff x.1 F‖ * ‖MvPowerSeries.coeff x.2 G‖ ≤ ρ * 1 :=
            mul_le_mul ((hF _).2 h1 (by omega)) (hG _).1 (norm_nonneg _) hρ0
        _ = ρ := mul_one ρ
    · calc ‖MvPowerSeries.coeff x.1 F‖ * ‖MvPowerSeries.coeff x.2 G‖ ≤ 1 * ρ :=
            mul_le_mul (hF _).1 ((hG _).2 (by omega) (by omega)) (norm_nonneg _) zero_le_one
        _ = ρ := one_mul ρ

lemma HasBoundedCoeffs.pow {ρ : ℝ} {N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {F : MvPowerSeries (Option σ) P}
    (hF : HasBoundedCoeffs ρ N F) (k : ℕ) : HasBoundedCoeffs ρ N (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact hasBoundedCoeffs_one hρ0
  | succ k ih => rw [pow_succ]; exact ih.mul hρ0 hρ1 hF

lemma hasBoundedCoeffs_prod {ρ : ℝ} {N : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Option σ) P) (h : ∀ i ∈ s, HasBoundedCoeffs ρ N (F i)) : HasBoundedCoeffs ρ N (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasBoundedCoeffs_one hρ0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hρ0 hρ1
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma coeff_powerSeriesOptionEquiv_symm (F : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (e : Option (Fin j) →₀ ℕ) :
    MvPowerSeries.coeff e ((MvPowerSeries.optionEquivLeft (Fin j) P).symm F) =
      MvPowerSeries.coeff e.some (PowerSeries.coeff (e none) F) := by
  have := MvPowerSeries.coeff_coeff_optionEquivLeft
    ((MvPowerSeries.optionEquivLeft (Fin j) P).symm F) (e none) e.some
  rw [AlgEquiv.apply_symm_apply] at this
  rw [this, Finsupp.optionElim_some]

noncomputable def shiftedVariable (w : Fin j → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c : Fin j → P) (i : Fin j) :
    MvPowerSeries (Option (Fin j)) P :=
  (MvPowerSeries.optionEquivLeft (Fin j) P).symm (w i - PowerSeries.C (MvPowerSeries.C (c i)))

variable (w : Fin j → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c : Fin j → P)
  (hw0 : ∀ i, PowerSeries.coeff 0 (w i) = MvPowerSeries.C (c i) + MvPowerSeries.X i)

include hw0 in
lemma constantCoeff_shiftedVariable (i : Fin j) : MvPowerSeries.constantCoeff (shiftedVariable w c i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, shiftedVariable, coeff_powerSeriesOptionEquiv_symm]
  simp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
  simp

include hw0 in
lemma hasSubst_shiftedVariable : MvPowerSeries.HasSubst (shiftedVariable w c) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_shiftedVariable w c hw0)

noncomputable def hasseTaylor : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (MvPowerSeries.optionEquivLeft (Fin j) P).toRingHom.comp
    (MvPowerSeries.substAlgHom (hasSubst_shiftedVariable w c hw0)).toRingHom

lemma hasseTaylor_apply (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseTaylor w c hw0 f = MvPowerSeries.optionEquivLeft (Fin j) P (MvPowerSeries.subst (shiftedVariable w c) f) := by
  simp [hasseTaylor, MvPowerSeries.coe_substAlgHom]

lemma hasseTaylor_C (a : P) : hasseTaylor w c hw0 (MvPowerSeries.C a) = PowerSeries.C (MvPowerSeries.C a) := by
  rw [hasseTaylor_apply, MvPowerSeries.subst_C]
  simp

lemma hasseTaylor_X (i : Fin j) :
    hasseTaylor w c hw0 (MvPowerSeries.X i) = w i - PowerSeries.C (MvPowerSeries.C (c i)) := by
  rw [hasseTaylor_apply, MvPowerSeries.subst_X (hasSubst_shiftedVariable w c hw0)]
  simp [shiftedVariable]

lemma hasseTaylor_C_add_X (i : Fin j) :
    hasseTaylor w c hw0 (MvPowerSeries.C (c i) + MvPowerSeries.X i) = w i := by
  rw [map_add, hasseTaylor_C, hasseTaylor_X]
  ring

lemma coeff_coeff_hasseTaylor (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) (I : Fin j →₀ ℕ) :
    MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylor w c hw0 f)) =
      ∑ᶠ d, MvPowerSeries.coeff d f •
        MvPowerSeries.coeff (I.optionElim n) (d.prod fun s e => (shiftedVariable w c s) ^ e) := by
  rw [hasseTaylor_apply, MvPowerSeries.coeff_coeff_optionEquivLeft,
    MvPowerSeries.coeff_subst (hasSubst_shiftedVariable w c hw0)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable (w : Fin j → PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c : Fin j → P)
  (hw0 : ∀ i, PowerSeries.coeff 0 (w i) = MvPowerSeries.C (c i) + MvPowerSeries.X i)

lemma coeff_shiftedVariable (i : Fin j) (e : Option (Fin j) →₀ ℕ) :
    MvPowerSeries.coeff e (shiftedVariable w c i) = if e none = 0 then
      MvPowerSeries.coeff e.some (PowerSeries.coeff 0 (w i)) - MvPowerSeries.coeff e.some
        (MvPowerSeries.C (c i)) else MvPowerSeries.coeff e.some (PowerSeries.coeff (e none) (w i)) := by
  rw [shiftedVariable, coeff_powerSeriesOptionEquiv_symm, map_sub, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

include hw0 in
lemma hasBoundedCoeffs_shiftedVariable (hw1 : ∀ i n I, 0 < n → ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ 1)
    {ρ : ℝ} {N : ℕ} (hρ : ∀ i n I, 0 < n → n ≤ N →
      ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ ρ) (i : Fin j) :
    HasBoundedCoeffs ρ N (shiftedVariable w c i) := by
  classical
  intro e
  rw [coeff_shiftedVariable]
  split_ifs with h
  · rw [hw0, map_add, add_sub_cancel_left, MvPowerSeries.coeff_X]
    refine ⟨?_, fun h' => absurd h (by omega)⟩
    split_ifs <;> simp
  · exact ⟨hw1 i _ _ (by omega), fun h1 h2 => hρ i _ _ h1 h2⟩

include hw0 in
lemma norm_coeff_hasseTaylor_le (hw1 : ∀ i n I, 0 < n → ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {N : ℕ} (hρ : ∀ i n I, 0 < n → n ≤ N →
      ‖MvPowerSeries.coeff I (PowerSeries.coeff n (w i))‖ ≤ ρ)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ C)
    (n : ℕ) (I : Fin j →₀ ℕ) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylor w c hw0 f))‖ ≤ C ∧
      (0 < n → n ≤ N → ‖MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylor w c hw0 f))‖ ≤ C * ρ) := by
  have hg : ∀ d : Fin j →₀ ℕ, HasBoundedCoeffs ρ N (d.prod fun s e => (shiftedVariable w c s) ^ e) := fun d =>
    hasBoundedCoeffs_prod hρ0 hρ1 _ _ fun s _ => (hasBoundedCoeffs_shiftedVariable w c hw0 hw1 hρ s).pow hρ0 hρ1 _
  rw [coeff_coeff_hasseTaylor]
  constructor
  · refine norm_finsum_le hC fun d => ?_
    rw [smul_eq_mul, norm_mul]
    calc _ ≤ C * 1 := mul_le_mul (hf d) (hg d _).1 (norm_nonneg _) hC
      _ = C := mul_one C
  · intro h0 hN
    refine norm_finsum_le (mul_nonneg hC hρ0) fun d => ?_
    rw [smul_eq_mul, norm_mul]
    refine mul_le_mul (hf d) ((hg d _).2 ?_ ?_) (norm_nonneg _) hC <;>
      rw [Finsupp.optionElim_apply_none] <;> assumption

lemma coeff_zero_hasseTaylor (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : PowerSeries.coeff 0 (hasseTaylor w c hw0 f) = f := by
  classical
  ext I
  rw [coeff_coeff_hasseTaylor]
  let κ : MvPowerSeries (Option (Fin j)) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
    (PowerSeries.constantCoeff).comp (MvPowerSeries.optionEquivLeft (Fin j) P).toRingHom
  have hκ : ∀ F, MvPowerSeries.coeff (I.optionElim 0) F = MvPowerSeries.coeff I (κ F) := by
    intro F
    rw [← MvPowerSeries.coeff_coeff_optionEquivLeft]
    simp [κ]
  have hκA : ∀ s, κ (shiftedVariable w c s) = MvPowerSeries.X s := by
    intro s
    show PowerSeries.constantCoeff (MvPowerSeries.optionEquivLeft (Fin j) P
      ((MvPowerSeries.optionEquivLeft (Fin j) P).symm _)) = _
    rw [AlgEquiv.apply_symm_apply, map_sub, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0]
    ring
  have hm : ∀ d : Fin j →₀ ℕ, MvPowerSeries.coeff (I.optionElim 0)
      (d.prod fun s e => (shiftedVariable w c s) ^ e) = if d = I then 1 else 0 := by
    intro d
    rw [hκ, Finsupp.prod, map_prod]
    simp only [map_pow, hκA]
    have : (∏ s ∈ d.support, (MvPowerSeries.X s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ d s) =
        ((MvPolynomial.monomial d (1 : P) : MvPolynomial (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_pow]
      simp
    rw [this, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]
  simp only [hm, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl]

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end HasseTaylor

section FlowAffinoid

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma hasBoundedCoeffs_coe_boundedSeries (c : U.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq c).1 c.2

lemma norm_ofBoundedSeries (c : U.O) : ‖U.jO c‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp)
    (fun c' _ i => by rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => c)
  simp only [map_one, mul_one, Fin.sum_univ_one, forall_const] at h
  exact le_antisymm ((h _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

lemma eq_of_ofBoundedSeries_eq {c c' : U.O} (h : U.jO c = U.jO c') : c = c' := by
  rw [← sub_eq_zero] at h ⊢
  rw [← map_sub] at h
  have h2 := norm_ofBoundedSeries U (c - c')
  rw [h, norm_zero] at h2
  exact Subtype.ext (by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe_boundedSeries U (c - c')) h2.symm
    simpa using this)

def subfieldToAffinoid : U.K' →+* U.AA where
  toFun a := ⟨a, U.aff.2.2.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coe_subfieldToAffinoid (a : U.K') : ((subfieldToAffinoid U a : U.AA) : P) = a := rfl

lemma ofAdjoinRange_subfieldToAffinoid (a : U.K') : U.jA (subfieldToAffinoid U a) = U.jO (U.taylor a) := U.compat a

lemma supNorm_taylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le a)
  · have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_coe_boundedSeries U (U.taylor a)) 0
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor] at this

lemma norm_ofAdjoinRange (y : U.AA) : ‖U.jA y‖ = ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [this, map_zero, norm_zero]; simp
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖ (norm_nonneg _)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hln; exact hy (norm_eq_zero.1 hln.symm)
  let li : U.K' := ⟨l⁻¹, U.le₁ (U.P₀.inv_mem hl)⟩
  let lk : U.K' := ⟨l, U.le₁ hl⟩
  let m : U.AA := y * subfieldToAffinoid U li
  have hm : ‖(m : P)‖ = 1 := by
    have e : ((m : U.AA) : P) = (y : P) * l⁻¹ := rfl
    rw [e, norm_mul, norm_inv, hln]; exact mul_inv_cancel₀ (norm_ne_zero_iff.2 hy)
  have h := U.orthO 1 (fun _ => m) (fun _ => hm.le)
    (fun c' _ i => by rw [Fin.sum_univ_one, Subsingleton.elim i 0, norm_mul, hm, mul_one])
    (fun _ => U.taylor lk)
  simp only [Fin.sum_univ_one, forall_const] at h
  have hy' : y = subfieldToAffinoid U lk * m := by
    apply Subtype.ext
    simp only [m, Subring.coe_mul, coe_subfieldToAffinoid, lk, li]
    field_simp
  have e : U.jO (U.taylor lk) * U.jA m = U.jA y := by rw [← ofAdjoinRange_subfieldToAffinoid, ← map_mul, ← hy']
  rw [e, supNorm_taylor] at h
  have : ‖((lk : U.K') : P)‖ = ‖(y : P)‖ := hln
  rw [this] at h
  exact le_antisymm ((h _ (norm_nonneg _)).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

lemma charP_boundedSeries : CharP U.O p := charP_of_injective_algebraMap (algebraMap P U.O).injective p

lemma charP_powerSeries_boundedSeries : CharP (PowerSeries U.O) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries U.O)).injective p

lemma charP_powerSeries : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (algebraMap P (PowerSeries P)).injective p

noncomputable def flowAffinoid : U.AA →+* PowerSeries U.AA :=
  powerSeriesCodRestrict U.AA.subtype (fun _ _ h => Subtype.ext h) B.ψ
    (fun y n => ⟨PowerSeries.coeff n (B.ψ y), (B.mem y n).1⟩) (fun _ _ => rfl)

lemma coe_coeff_flowAffinoid (y : U.AA) (n : ℕ) :
    ((PowerSeries.coeff n (flowAffinoid U B y) : U.AA) : P) = PowerSeries.coeff n (B.ψ y) := by
  unfold flowAffinoid powerSeriesCodRestrict
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma map_flowAffinoid (y : U.AA) : PowerSeries.map U.AA.subtype (flowAffinoid U B y) = B.ψ y :=
  map_powerSeriesCodRestrict _ _ _ _ _ y

noncomputable def subfieldFlowCoeff (a : U.K') (n : ℕ) : U.K' :=
  if h : n = 0 then a else
    ⟨PowerSeries.coeff n (B.ψ (subfieldToAffinoid U a)), (B.base (subfieldToAffinoid U a) a.2 n (Nat.pos_of_ne_zero h)).1⟩

lemma subtype_subfieldFlowCoeff (a : U.K') (n : ℕ) :
    U.K'.subtype (subfieldFlowCoeff U B a n) = PowerSeries.coeff n ((B.ψ.comp (subfieldToAffinoid U)) a) := by
  unfold subfieldFlowCoeff
  split_ifs with h
  · subst h; simp [B.zero, coe_subfieldToAffinoid]
  · rfl

noncomputable def flowSubfield : U.K' →+* PowerSeries U.K' :=
  powerSeriesCodRestrict U.K'.subtype (fun _ _ h => Subtype.ext h) (B.ψ.comp (subfieldToAffinoid U)) (subfieldFlowCoeff U B) (subtype_subfieldFlowCoeff U B)

lemma coe_coeff_flowSubfield (a : U.K') (n : ℕ) :
    ((PowerSeries.coeff n (flowSubfield U B a) : U.K') : P) = PowerSeries.coeff n (B.ψ (subfieldToAffinoid U a)) := by
  unfold flowSubfield powerSeriesCodRestrict
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  exact subtype_subfieldFlowCoeff U B a n

lemma coeff_zero_flowSubfield (a : U.K') : PowerSeries.coeff 0 (flowSubfield U B a) = a :=
  Subtype.ext (by rw [coe_coeff_flowSubfield, B.zero, coe_subfieldToAffinoid])

lemma flowAffinoid_subfieldToAffinoid (a : U.K') : flowAffinoid U B (subfieldToAffinoid U a) = PowerSeries.map (subfieldToAffinoid U) (flowSubfield U B a) := by
  ext n
  rw [coe_coeff_flowAffinoid, PowerSeries.coeff_map, coe_subfieldToAffinoid, coe_coeff_flowSubfield]

lemma coe_algebraMap_boundedSeries (x : P) : ((algebraMap P U.O x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C x := by
  simp [MvPowerSeries.algebraMap_apply]

lemma taylor_eq_algebraMap_of_exists_pow_eq (a : U.K') (ha : ∀ N, ∃ μ : U.K', μ ^ p ^ N = a) :
    U.taylor a = algebraMap P U.O a := by
  have := charP_boundedSeries U
  apply Subtype.ext
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor]
    simp [MvPowerSeries.algebraMap_apply]
  · obtain ⟨μ, rfl⟩ := ha I.degree
    have e : U.taylor (μ ^ p ^ I.degree) - algebraMap P U.O ((μ ^ p ^ I.degree : U.K') : P) =
        (U.taylor μ - algebraMap P U.O (μ : P)) ^ p ^ I.degree := by
      rw [sub_pow_char_pow, map_pow, SubmonoidClass.coe_pow, map_pow]
    have hs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 ((U.taylor μ - algebraMap P U.O (μ : P) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      intro J hJ
      have : J = 0 := by
        exact (Finsupp.degree_eq_zero_iff J).1 (by omega)
      subst this
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [U.constantCoeff_taylor, MvPowerSeries.algebraMap_apply]
    have h2 := (hs.pow (p ^ I.degree)) I (by
      rw [one_mul]; exact Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    rw [← SubmonoidClass.coe_pow, ← e] at h2
    have h3 : MvPowerSeries.coeff I ((algebraMap P U.O ((μ ^ p ^ I.degree : U.K') : P) : U.O) :
        Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
      rw [coe_algebraMap_boundedSeries, MvPowerSeries.coeff_C, if_neg hI]
    rw [Subalgebra.coe_sub, map_sub, h3, sub_zero] at h2
    rw [h2, h3]

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end FlowAffinoid
