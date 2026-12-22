module

public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

section NormConstCoeffLeOneOtherLtOne

open scoped BigOperators

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

section
variable {R : Type u} [CommRing R] {α : Type}

noncomputable def setInlZero (f : MvPowerSeries (α ⊕ Fin 1) R) : PowerSeries R :=
  PowerSeries.mk fun m => MvPowerSeries.coeff (Finsupp.single (Sum.inr 0) m) f

lemma coeff_prjField_eq_coeff_single_inr (f : MvPowerSeries (α ⊕ Fin 1) R) (m : ℕ) :
    PowerSeries.coeff m (setInlZero f) = MvPowerSeries.coeff (Finsupp.single (Sum.inr 0) m) f := by
  simp [setInlZero]

lemma setInlZero_mul (f g : MvPowerSeries (α ⊕ Fin 1) R) : setInlZero (f * g) = setInlZero f * setInlZero g := by
  classical
  ext m
  rw [coeff_prjField_eq_coeff_single_inr, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, Finsupp.antidiagonal_single,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [coeff_prjField_eq_coeff_single_inr]

noncomputable def setInlZeroHom : MvPowerSeries (α ⊕ Fin 1) R →+* PowerSeries R where
  toFun := setInlZero
  map_one' := by
    classical
    ext m
    rw [coeff_prjField_eq_coeff_single_inr, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    simp [Finsupp.single_eq_zero]
  map_mul' := setInlZero_mul
  map_zero' := by ext m; simp [coeff_prjField_eq_coeff_single_inr]
  map_add' := by intro f g; ext m; simp [coeff_prjField_eq_coeff_single_inr]

lemma coeff_prj_eq_coeff_single_inr (f : MvPowerSeries (α ⊕ Fin 1) R) (m : ℕ) :
    PowerSeries.coeff m (setInlZeroHom f) = MvPowerSeries.coeff (Finsupp.single (Sum.inr 0) m) f :=
  coeff_prjField_eq_coeff_single_inr f m

end

section
variable {p : ℕ} [hp : Fact p.Prime] {F R : Type u} [CommRing F] [CommRing R] [CharP R p]

instance instCharPPowerSeries : CharP (PowerSeries R) p :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R := R)) p

theorem ringHom_eq_of_constantCoeff_eq_of_pBasis {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F)
    (hdec : ∀ x : F, ∃ a : (ι → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (φ φ' : F →+* PowerSeries R)
    (h0 : ∀ x, PowerSeries.constantCoeff (φ x) = PowerSeries.constantCoeff (φ' x))
    (hu : ∀ m, φ (u m) = φ' (u m)) : φ = φ' := by
  have key : ∀ N : ℕ, ∀ x : F, (PowerSeries.X : PowerSeries R) ^ (p ^ N) ∣ φ x - φ' x := by
    intro N
    induction N with
    | zero => intro x; simp [PowerSeries.X_dvd_iff, h0]
    | succ N ih =>
      intro x
      obtain ⟨a, ha⟩ := hdec x
      rw [ha]
      have hmon : ∀ I : ι → Fin p, φ (∏ m, u m ^ (I m : ℕ)) = φ' (∏ m, u m ^ (I m : ℕ)) := by
        intro I; simp [map_prod, map_pow, hu]
      simp only [map_sum, map_mul, map_pow, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun I _ => ?_
      rw [hmon I, ← mul_sub, ← sub_pow_char]
      refine Dvd.dvd.mul_left ?_ _
      rw [pow_succ, pow_mul]
      exact pow_dvd_pow_of_dvd (ih (a I)) p
  ext x m
  have hm : m < p ^ m := Nat.lt_pow_self hp.out.one_lt
  have := (PowerSeries.X_pow_dvd_iff.1 (key m x)) m hm
  rw [map_sub, sub_eq_zero] at this
  exact this

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_coeff_mul_le {f g : PowerSeries F} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ A) (hg : ∀ k, ‖PowerSeries.coeff k g‖ ≤ B) (k : ℕ) :
    ‖PowerSeries.coeff k (f * g)‖ ≤ A * B := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hB) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA

lemma norm_coeff_pow_le {f : PowerSeries F} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ k, ‖PowerSeries.coeff k f‖ ≤ A) (q k : ℕ) : ‖PowerSeries.coeff k (f ^ q)‖ ≤ A ^ q := by
  induction q generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le (pow_nonneg hA _) hA ih hf k

def NormConstCoeffLeOneOtherLtOne (f : PowerSeries F) : Prop :=
  ‖PowerSeries.coeff 0 f‖ ≤ 1 ∧ ∀ k, 0 < k → ‖PowerSeries.coeff k f‖ < 1

lemma NormConstCoeffLeOneOtherLtOne.norm_coeff_le_one {f : PowerSeries F} (h : NormConstCoeffLeOneOtherLtOne f) (k : ℕ) : ‖PowerSeries.coeff k f‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h.1
  · exact (h.2 k hk).le

lemma normConstCoeffLeOneOtherLtOne_one : NormConstCoeffLeOneOtherLtOne (1 : PowerSeries F) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [PowerSeries.coeff_one, if_neg hk.ne']
  simp

lemma NormConstCoeffLeOneOtherLtOne.mul {f g : PowerSeries F} (hf : NormConstCoeffLeOneOtherLtOne f) (hg : NormConstCoeffLeOneOtherLtOne g) : NormConstCoeffLeOneOtherLtOne (f * g) := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := norm_coeff_mul_le zero_le_one zero_le_one hf.norm_coeff_le_one hg.norm_coeff_le_one 0
    simpa using this
  · rw [PowerSeries.coeff_mul]
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.HasAntidiagonal.antidiagonal k) ⟨(0, k), by simp⟩
      (fun x => PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g)
    refine lt_of_le_of_lt hle ?_
    rw [norm_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · have h2 : 0 < i.2 := by omega
      calc ‖PowerSeries.coeff i.1 f‖ * ‖PowerSeries.coeff i.2 g‖ ≤ 1 * ‖PowerSeries.coeff i.2 g‖ :=
            mul_le_mul_of_nonneg_right (hf.norm_coeff_le_one _) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hg.2 _ h2
    · calc ‖PowerSeries.coeff i.1 f‖ * ‖PowerSeries.coeff i.2 g‖ ≤ ‖PowerSeries.coeff i.1 f‖ * 1 :=
            mul_le_mul_of_nonneg_left (hg.norm_coeff_le_one _) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hf.2 _ h1

lemma NormConstCoeffLeOneOtherLtOne.pow {f : PowerSeries F} (hf : NormConstCoeffLeOneOtherLtOne f) (q : ℕ) : NormConstCoeffLeOneOtherLtOne (f ^ q) := by
  induction q with
  | zero => rw [pow_zero]; exact normConstCoeffLeOneOtherLtOne_one
  | succ q ih => rw [pow_succ]; exact ih.mul hf

lemma normConstCoeffLeOneOtherLtOne_prod {ι : Type} (s : Finset ι) (f : ι → PowerSeries F) (h : ∀ i ∈ s, NormConstCoeffLeOneOtherLtOne (f i)) :
    NormConstCoeffLeOneOtherLtOne (∏ i ∈ s, f i) :=
  Finset.prod_induction _ NormConstCoeffLeOneOtherLtOne (fun _ _ ha hb => ha.mul hb) normConstCoeffLeOneOtherLtOne_one h

lemma norm_coeff_pow_le_pow_of_constantCoeff_eq_zero {D : PowerSeries F} (hD : PowerSeries.constantCoeff D = 0) {n : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ∀ l, l < n → ‖PowerSeries.coeff l D‖ ≤ ρ) :
    ∀ q, 1 ≤ q → ∀ m, m + 1 < n + q → ‖PowerSeries.coeff m (D ^ q)‖ ≤ ρ ^ q := by
  have hord : ∀ q b, b < q → PowerSeries.coeff b (D ^ q) = 0 := by
    intro q b hb
    have h1 : (PowerSeries.X : PowerSeries F) ∣ D := PowerSeries.X_dvd_iff.2 hD
    exact PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd h1 q) b hb
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro m hm; rw [pow_one, pow_one]; exact hl m (by omega)
  | succ q hq ih =>
    intro m hm
    rw [pow_succ', PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ _) fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw [norm_mul, pow_succ']
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hD, norm_zero, zero_mul]
      exact mul_nonneg hρ (pow_nonneg hρ _)
    rcases lt_or_ge i.2 q with h2 | h2
    · rw [hord q i.2 h2, norm_zero, mul_zero]
      exact mul_nonneg hρ (pow_nonneg hρ _)
    exact mul_le_mul (hl _ (by omega)) (ih _ (by omega)) (norm_nonneg _) hρ

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [NormedField F] [IsUltrametricDist F] [CharP F p]

theorem norm_coeff_lt_of_norm_coeff_basis_lt_one {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → F) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (ψ : F →+* PowerSeries F) (h0 : ∀ x, PowerSeries.coeff 0 (ψ x) = x)
    (hle : ∀ x m, ‖PowerSeries.coeff m (ψ x)‖ ≤ ‖x‖)
    (hinv : ∀ i m, 0 < m → ‖PowerSeries.coeff m (ψ (u i))‖ < 1) :
    ∀ n, 0 < n → ∀ x : F, x ≠ 0 → ‖PowerSeries.coeff n (ψ x)‖ < ‖x‖ := by
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := fun m => (hu.2 0 (fun _ => ⟨0, hp.out.pos⟩)).2 m
  have hgd : ∀ I : ι → Fin p, NormConstCoeffLeOneOtherLtOne (ψ (∏ m, u m ^ (I m : ℕ))) := by
    intro I
    rw [map_prod]
    refine normConstCoeffLeOneOtherLtOne_prod _ _ fun m _ => ?_
    rw [map_pow]
    refine NormConstCoeffLeOneOtherLtOne.pow ⟨?_, hinv m⟩ _
    rw [h0]; exact hu1 m
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn x hx
  obtain ⟨a, ha⟩ := hu.1 x
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have haI : ∀ I, ‖a I‖ ^ p ≤ ‖x‖ := fun I => by
    have := (hu.2 a I).1; rwa [← ha] at this
  have hterm : ∀ I, ‖PowerSeries.coeff n (ψ (∏ m, u m ^ (I m : ℕ)) * ψ (a I) ^ p)‖ < ‖x‖ := by
    intro I
    set M := ψ (∏ m, u m ^ (I m : ℕ))
    set A := ψ (a I)
    by_cases ha0 : a I = 0
    · have hA : A = 0 := by simp [A, ha0]
      rw [hA, zero_pow hp.out.ne_zero, mul_zero, map_zero, norm_zero]; exact hxpos
    have hapos : 0 < ‖a I‖ := norm_pos_iff.2 ha0
    set D := A - PowerSeries.C (a I) with hDdef
    have hD0 : PowerSeries.constantCoeff D = 0 := by
      rw [hDdef, map_sub, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        h0, sub_self]
    have hAD : A ^ p = PowerSeries.C (a I ^ p) + D ^ p := by
      have hA : A = PowerSeries.C (a I) + D := by rw [hDdef]; ring
      rw [hA, add_pow_char, ← map_pow]
    have hDl : ∀ l, 0 < l → PowerSeries.coeff l D = PowerSeries.coeff l A := by
      intro l hl; rw [hDdef, map_sub, PowerSeries.coeff_C, if_neg hl.ne', sub_zero]
    have hApn : ‖PowerSeries.coeff n (A ^ p)‖ < ‖a I‖ ^ p := by
      have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 hn⟩
      set ρ := (Finset.range n).sup' hne fun l => ‖PowerSeries.coeff l D‖ with hρdef
      have hρlt : ρ < ‖a I‖ := by
        rw [hρdef, Finset.sup'_lt_iff]
        intro l hl
        rw [Finset.mem_range] at hl
        rcases Nat.eq_zero_or_pos l with rfl | hl0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hD0, norm_zero]; exact hapos
        · rw [hDl l hl0]; exact ih l hl hl0 _ ha0
      have hl : ∀ l, l < n → ‖PowerSeries.coeff l D‖ ≤ ρ := fun l hl =>
        Finset.le_sup' (fun l => ‖PowerSeries.coeff l D‖) (Finset.mem_range.2 hl)
      have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) (hl 0 hn)
      have h2 := hp.out.two_le
      have := norm_coeff_pow_le_pow_of_constantCoeff_eq_zero hD0 hρ0 hl p hp.out.one_lt.le n (by omega)
      rw [hAD, map_add, PowerSeries.coeff_C, if_neg hn.ne', zero_add]
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ hρlt hρ0 hp.out.ne_zero)
    have hAp : ∀ l, ‖PowerSeries.coeff l (A ^ p)‖ ≤ ‖x‖ := fun l =>
      (norm_coeff_pow_le (norm_nonneg _) (hle (a I)) p l).trans (haI I)
    rw [PowerSeries.coeff_mul]
    obtain ⟨i, hi, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
      (fun y => PowerSeries.coeff y.1 M * PowerSeries.coeff y.2 (A ^ p))
    refine lt_of_le_of_lt hle' ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · have h2 : i.2 = n := by omega
      rw [h2]
      calc ‖PowerSeries.coeff i.1 M‖ * ‖PowerSeries.coeff n (A ^ p)‖
          ≤ 1 * ‖PowerSeries.coeff n (A ^ p)‖ :=
            mul_le_mul_of_nonneg_right ((hgd I).norm_coeff_le_one _) (norm_nonneg _)
        _ < ‖x‖ := by rw [one_mul]; exact lt_of_lt_of_le hApn (haI I)
    · calc ‖PowerSeries.coeff i.1 M‖ * ‖PowerSeries.coeff i.2 (A ^ p)‖
          ≤ ‖PowerSeries.coeff i.1 M‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left (hAp _) (norm_nonneg _)
        _ < ‖x‖ := mul_lt_of_lt_one_left hxpos ((hgd I).2 _ h1)
  have hx' : ψ x = ∑ I, ψ (∏ m, u m ^ (I m : ℕ)) * ψ (a I) ^ p := by
    conv_lhs => rw [ha]
    simp only [map_sum, map_mul, map_pow]
  rw [hx', map_sum]
  obtain ⟨I, -, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := (Finset.univ : Finset (ι → Fin p))) ⟨fun _ => ⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
    (fun I => PowerSeries.coeff n (ψ (∏ m, u m ^ (I m : ℕ)) * ψ (a I) ^ p))
  exact lt_of_le_of_lt hle' (hterm I)

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

end NormConstCoeffLeOneOtherLtOne

open scoped BigOperators

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

section
variable {R : Type u} [CommRing R]

lemma sum_antidiagonal_add_eq_sum_shift (c d m : ℕ) (F : ℕ → ℕ → R) (hF : ∀ e f, (e < c ∨ f < d) → F e f = 0) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (c + d + m), F x.1 x.2 =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F (x.1 + c) (x.2 + d) := by
  let g : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun x => (x.1 + c, x.2 + d), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)⟩
  have : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, F (x.1 + c) (x.2 + d) =
      ∑ y ∈ (Finset.HasAntidiagonal.antidiagonal m).map g, F y.1 y.2 := by
    rw [Finset.sum_map]; rfl
  rw [this]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    show x.1 + c + (x.2 + d) = c + d + m
    omega
  · intro y hy hny
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    refine hF _ _ ?_
    by_contra hc
    push Not at hc
    apply hny
    rw [Finset.mem_map]
    refine ⟨(y.1 - c, y.2 - d), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · show (y.1 - c + c, y.2 - d + d) = y
      exact Prod.ext (by show y.1 - c + c = y.1; omega) (by show y.2 - d + d = y.2; omega)

variable (ψ : R →+* PowerSeries R)

def IsIterativeAt (y : R) : Prop := ∀ l m, PowerSeries.coeff l (ψ (PowerSeries.coeff m (ψ y))) =
  ((l + m).choose l : R) * PowerSeries.coeff (l + m) (ψ y)

variable {ψ}

lemma isIterativeAt_mul {y z : R} (hy : IsIterativeAt ψ y) (hz : IsIterativeAt ψ z) : IsIterativeAt ψ (y * z) := by
  unfold IsIterativeAt at hy hz
  intro l m
  rw [map_mul, PowerSeries.coeff_mul, map_sum, map_sum]
  simp_rw [map_mul, PowerSeries.coeff_mul]
  simp_rw [hy, hz]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  have hv : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (l + m),
      ((l + m).choose l : R) * (PowerSeries.coeff x.1 (ψ y) * PowerSeries.coeff x.2 (ψ z)) =
      ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal l,
        ((x.1.choose cd.1 : R) * PowerSeries.coeff x.1 (ψ y)) *
          ((x.2.choose cd.2 : R) * PowerSeries.coeff x.2 (ψ z)) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun cd _ => ?_
    push_cast; ring
  rw [Finset.sum_congr rfl hv]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cd hcd => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hcd
  rw [← hcd, sum_antidiagonal_add_eq_sum_shift cd.1 cd.2 m (fun e f => ((e.choose cd.1 : R) * PowerSeries.coeff e (ψ y)) *
      ((f.choose cd.2 : R) * PowerSeries.coeff f (ψ z)))]
  · refine Finset.sum_congr rfl fun ab _ => ?_
    rw [add_comm ab.1 cd.1, add_comm ab.2 cd.2]
  · intro e f h
    rcases h with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · rw [Nat.choose_eq_zero_of_lt h]; simp

lemma isIterativeAt_add {y z : R} (hy : IsIterativeAt ψ y) (hz : IsIterativeAt ψ z) : IsIterativeAt ψ (y + z) := by
  intro l m
  simp only [map_add, hy l m, hz l m, mul_add]

lemma isIterativeAt_neg {y : R} (hy : IsIterativeAt ψ y) : IsIterativeAt ψ (-y) := by
  intro l m
  simp only [map_neg, hy l m, mul_neg]

lemma isIterativeAt_zero : IsIterativeAt ψ 0 := by intro l m; simp

lemma isIterativeAt_one : IsIterativeAt ψ 1 := by
  intro l m
  rw [map_one, PowerSeries.coeff_one, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true, map_one, PowerSeries.coeff_one, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
  · rw [if_neg hm.ne', if_neg (by omega), map_zero, mul_zero, map_zero]

lemma isIterativeAt_of_eq_C {a : R} (ha : ψ a = PowerSeries.C a) : IsIterativeAt ψ a := by
  intro l m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ha, PowerSeries.coeff_C, if_pos rfl, ha, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
  · rw [ha, PowerSeries.coeff_C, if_neg hm.ne', map_zero, map_zero, PowerSeries.coeff_C,
      if_neg (by omega), mul_zero]

def iterativeSubring (ψ : R →+* PowerSeries R) : Subring R where
  carrier := {y | IsIterativeAt ψ y}
  mul_mem' := isIterativeAt_mul
  one_mem' := isIterativeAt_one
  add_mem' := isIterativeAt_add
  zero_mem' := isIterativeAt_zero
  neg_mem' := isIterativeAt_neg

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

namespace Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isClosed_setOf_forall_eq_of_lipschitz (KK : Subfield P) (hK : IsClosed (KK : Set P)) {ι : Type*}
    (f g : ι → KK → P) (hf : ∀ i a b, ‖f i a - f i b‖ ≤ ‖(a : P) - b‖)
    (hg : ∀ i a b, ‖g i a - g i b‖ ≤ ‖(a : P) - b‖) :
    IsClosed {y : P | ∃ h : y ∈ KK, ∀ i, f i ⟨y, h⟩ = g i ⟨y, h⟩} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hyK : y ∈ KK := by
    have : y ∈ closure (KK : Set P) := by
      refine closure_mono ?_ hy
      exact fun z hz => hz.1
    rwa [hK.closure_eq] at this
  refine ⟨hyK, fun i => ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → ‖f i ⟨y, hyK⟩ - g i ⟨y, hyK⟩‖ < ε := by
    intro ε hε
    obtain ⟨b, ⟨hbK, hb⟩, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
    rw [dist_eq_norm] at hd
    have e : f i ⟨y, hyK⟩ - g i ⟨y, hyK⟩ =
        (f i ⟨y, hyK⟩ - f i ⟨b, hbK⟩) + (g i ⟨b, hbK⟩ - g i ⟨y, hyK⟩) := by rw [hb i]; ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (hf i _ _) hd
    · refine lt_of_le_of_lt (hg i _ _) ?_
      rw [norm_sub_rev]; exact hd
  by_contra hne
  have hpos : 0 < ‖f i ⟨y, hyK⟩ - g i ⟨y, hyK⟩‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  exact lt_irrefl _ (key _ hpos)

lemma isClosed_setOf_forall_mem_of_lipschitz (KK : Subfield P) (hK : IsClosed (KK : Set P)) {ι : Type*} (C : Set P)
    (hC : IsClosed C) (f : ι → KK → P) (hf : ∀ i a b, ‖f i a - f i b‖ ≤ ‖(a : P) - b‖) :
    IsClosed {y : P | ∃ h : y ∈ KK, ∀ i, f i ⟨y, h⟩ ∈ C} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hyK : y ∈ KK := by
    have : y ∈ closure (KK : Set P) := by
      refine closure_mono ?_ hy
      exact fun z hz => hz.1
    rwa [hK.closure_eq] at this
  refine ⟨hyK, fun i => ?_⟩
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b, ⟨hbK, hb⟩, hd⟩ := Metric.mem_closure_iff.1 hy ε hε
  refine ⟨_, hb i, ?_⟩
  rw [dist_eq_norm] at hd ⊢
  exact lt_of_le_of_lt (hf i _ _) hd

end

section
variable {R : Type u} [CommRing R] {α β : Type} [Finite α]

lemma setInlZeroHom_subst_inl (g : α → β) (hg : Function.Injective g) (f : MvPowerSeries α R) :
    setInlZeroHom (MvPowerSeries.subst (fun m => (MvPowerSeries.X (Sum.inl (g m)) : MvPowerSeries (β ⊕ Fin 1) R)) f) =
      PowerSeries.C (MvPowerSeries.constantCoeff f) := by
  classical
  have hs : MvPowerSeries.HasSubst
      (fun m => (MvPowerSeries.X (Sum.inl (g m)) : MvPowerSeries (β ⊕ Fin 1) R)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _
  ext k
  rw [coeff_prj_eq_coeff_single_inr, MvPowerSeries.coeff_subst hs, PowerSeries.coeff_C]
  have hmon : ∀ d : α →₀ ℕ, (d.prod fun s e => (MvPowerSeries.X (Sum.inl (g s)) :
      MvPowerSeries (β ⊕ Fin 1) R) ^ e) =
      MvPowerSeries.monomial (Finsupp.mapDomain (Sum.inl ∘ g) d) 1 := by
    intro d
    rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    rfl
  simp_rw [hmon, MvPowerSeries.coeff_monomial]
  rw [finsum_eq_single _ 0]
  · simp only [Finsupp.mapDomain_zero, Finsupp.single_eq_zero, smul_eq_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    split_ifs <;> simp
  · intro d hd
    rw [if_neg, smul_zero]
    intro he
    apply hd
    ext s
    have := congrArg (fun F : β ⊕ Fin 1 →₀ ℕ => F (Sum.inl (g s))) he
    rw [show (Sum.inl (g s) : β ⊕ Fin 1) = (Sum.inl ∘ g) s from rfl,
      Finsupp.mapDomain_apply_of_injective (Sum.inl_injective.comp hg), Finsupp.single_apply] at this
    simpa using this.symm

end

end Desingularization.LogResolution.ArtinSchreierFlows.IterativeFlow
