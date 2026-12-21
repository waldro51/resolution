module

public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
public import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

section ValuationSumEstimates

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem charP_of_charP_baseField (p : ℕ) [CharP k p] : CharP Ω p :=
  charP_of_injective_algebraMap (algebraMap k Ω).injective p

theorem mem_of_pow_char_eq_self (p : ℕ) [Fact p.Prime] [CharP Ω p] (F : IntermediateField k Ω) {r : Ω}
    (hr : r ^ p = r) : r ∈ F := by
  have hbot : r ∈ (⊥ : Subfield Ω) := (Subfield.mem_bot_iff_pow_eq_self Ω p).2 hr
  have hle : (⊥ : Subfield Ω) ≤ F.toSubfield := bot_le
  exact hle hbot

theorem eval_map_mem_of_le {C L : IntermediateField k Ω} (hCL : C ≤ L) {T : Ω} (hT : T ∈ L)
    (q : Polynomial C) : (q.map (algebraMap C Ω)).eval T ∈ L := by
  rw [eval_map, eval₂_eq_sum_range]
  exact L.sum_mem fun i _ => L.mul_mem (hCL (q.coeff i).2) (pow_mem hT i)

theorem exists_map_eq_of_coeff_mem {C : IntermediateField k Ω} (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ C) :
    ∃ P : Polynomial C, P.map (algebraMap C Ω) = G := by
  have hl : G ∈ lifts (algebraMap C Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hG n⟩, rfl⟩
  exact (mem_lifts G).1 hl

variable (w : Valuation Ω ℝ≥0)

theorem valuation_sum_eq_of_forall_ne_lt {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Ω) {m : ι} (hm : m ∈ S)
    (h : ∀ i ∈ S, i ≠ m → w (f i) < w (f m)) : w (∑ i ∈ S, f i) = w (f m) := by
  rw [← Finset.add_sum_erase S f hm]
  by_cases h0 : w (f m) = 0
  · have hz : ∑ i ∈ S.erase m, f i = 0 := Finset.sum_eq_zero fun i hi => by
      have hlt := h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [h0] at hlt
      exact absurd hlt not_lt_zero
    rw [hz, add_zero]
  · refine w.map_add_eq_of_lt_left ?_
    exact w.map_sum_lt' (pos_iff_ne_zero.2 h0) fun i hi =>
      h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

theorem valuation_sum_le_of_forall_le {ι : Type*} (S : Finset ι) (f : ι → Ω) {g : ℝ≥0} (h : ∀ i ∈ S, w (f i) ≤ g) :
    w (∑ i ∈ S, f i) ≤ g :=
  w.map_sum_le h

theorem exists_gt_forall_mul_pow_lt (ρ K : ℝ≥0) (S : Finset ℕ) (a : ℕ → ℝ≥0) (h : ∀ i ∈ S, a i * ρ ^ i < K) :
    ∃ s₁, ρ < s₁ ∧ ∀ s, ρ ≤ s → s < s₁ → ∀ i ∈ S, a i * s ^ i < K := by
  have hev : ∀ᶠ s in nhds ρ, ∀ i ∈ S, a i * s ^ i < K := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hc : Continuous fun s : ℝ≥0 => a i * s ^ i := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (h i hi))
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨ρ + 1, by simp⟩
  exact ⟨u, hu, fun s h1 h2 => hsub ⟨h1, h2⟩⟩

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation

end ValuationSumEstimates

section HasseDerivativeExpansion

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem hasseDeriv_sum_mul_X_sub_C_pow_eval {K : Type*} [Field K] (N n : ℕ) (b : ℕ → K) (c c' : K) :
    (hasseDeriv n (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i) * (X - Polynomial.C c) ^ i)).eval c' =
      ∑ i ∈ Finset.range (N + 1), b i * ((c' - c) ^ (i - n) * (i.choose n : K)) := by
  rw [← taylor_coeff, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_mul, taylor_C, taylor_pow, map_sub, taylor_X, taylor_C, coeff_C_mul]
  have hXC : (X + Polynomial.C c' - Polynomial.C c : K[X]) = X + Polynomial.C (c' - c) := by
    rw [Polynomial.C_sub]; ring
  rw [hXC, coeff_X_add_C_pow]

variable (w : Valuation Ω ℝ≥0)

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_natCast_eq_one_of_not_dvd (p : ℕ) [CharP k p] (hw : IsTrivialOn k Ω w) {n : ℕ} (hn : ¬ p ∣ n) :
    w (n : Ω) = 1 := by
  have h1 : (n : k) ≠ 0 := by rwa [ne_eq, CharP.cast_eq_zero_iff k p]
  have h2 := hw _ h1
  rwa [map_natCast] at h2

theorem exists_pow_sub_self_eq_of_valuation_lt_one (p : ℕ) [Fact p.Prime] [CharP Ω p] (hHenselizationIdempotent : HenselizationBasicProperties k Ω w) (hH : HenselNewtonOneVariable k Ω w)
    (F' : IntermediateField k Ω) {a : Ω} (ha : a ∈ Desingularization.henselization w F') (hwa : w a < 1) :
    ∃ e ∈ Desingularization.henselization w F', e ^ p - e = a := by
  obtain ⟨⟨E, hE⟩, hsub, -⟩ := hHenselizationIdempotent F'
  have hp := (Fact.out : p.Prime)
  have hp0 : p ≠ 0 := hp.ne_zero
  let P : Ω → Prop := fun x => x ∈ Desingularization.henselization w F' ∧ w x ≤ 1
  have hPsub : ∀ x y, P x → P y → P (x - y) := by
    intro x y hx hy
    refine ⟨?_, (w.map_sub x y).trans (max_le hx.2 hy.2)⟩
    have h1 : x ∈ (E : Set Ω) := hE ▸ hx.1
    have h2 : y ∈ (E : Set Ω) := hE ▸ hy.1
    rw [← hE]; exact E.sub_mem h1 h2
  have hP0 : P 0 := ⟨hsub F'.zero_mem, by simp⟩
  have hP1 : P 1 := ⟨hsub F'.one_mem, by simp⟩
  have hPa : P a := ⟨ha, hwa.le⟩
  have hite : ∀ (c : Prop) [Decidable c] x, P x → P (if c then x else 0) := by
    intro c _ x hx; split_ifs; exacts [hx, hP0]
  obtain ⟨θ, hθ, hθ0, -⟩ := hH.1 F' (X ^ p - X - Polynomial.C a) 0 (fun i => by
      simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_C]
      exact hPsub _ _ (hPsub _ _ (hite _ _ hP1) (hite _ _ hP1)) (hite _ _ hPa)) hP0.1 (by simp) (by
      simp [derivative_X_pow, zero_pow hp0, CharP.cast_eq_zero]
      exact hwa)
  refine ⟨θ, hθ, ?_⟩
  simp at hθ0
  exact sub_eq_zero.1 hθ0

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation

end HasseDerivativeExpansion

section HasseDerivativeValuation

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem mul_pow_lt_mul_pow_of_lt_of_le {ρ s a b : ℝ≥0} {i m : ℕ} (hρ : 0 < ρ) (hs : ρ < s) (him : i < m)
    (hle : a * ρ ^ i ≤ b * ρ ^ m) (hb : 0 < b) : a * s ^ i < b * s ^ m := by
  set t := s / ρ with ht_def
  have ht : 1 < t := (one_lt_div hρ).2 hs
  have hs' : s = ρ * t := by rw [ht_def, mul_div_cancel₀ s hρ.ne']
  calc a * s ^ i = (a * ρ ^ i) * t ^ i := by rw [hs', mul_pow]; ring
    _ ≤ (b * ρ ^ m) * t ^ i := mul_le_mul_left (hle) _
    _ < (b * ρ ^ m) * t ^ m := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ ht him) (by positivity)
    _ = b * s ^ m := by rw [hs', mul_pow]; ring

theorem mul_lt_of_pow_le {x s A : ℝ≥0} {n : ℕ} (hA : 1 < A) (hn : 2 ≤ n) (h : (x * s) ^ n ≤ A) :
    x * s < A := by
  by_contra hc
  push Not at hc
  have h1 : A ^ n ≤ (x * s) ^ n := pow_le_pow_left₀ zero_le hc n
  have h2 : A < A ^ n := lt_self_pow₀ hA (by omega)
  exact absurd (h2.trans_le (h1.trans h)) (lt_irrefl _)

theorem exists_argmax_forall_gt_lt (S : Finset ℕ) (f : ℕ → ℝ≥0) (hS : S.Nonempty) :
    ∃ m ∈ S, (∀ i ∈ S, f i ≤ f m) ∧ ∀ i ∈ S, m < i → f i < f m := by
  classical
  obtain ⟨i₀, hi₀, hM⟩ := Finset.exists_mem_eq_sup' hS f
  set M := S.sup' hS f
  have hne : (S.filter fun i => f i = M).Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hM.symm⟩⟩
  set m := (S.filter fun i => f i = M).max' hne
  have hm := Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, fun i hi => ?_, fun i hi hmi => ?_⟩
  · rw [hm.2]; exact Finset.le_sup' f hi
  · rw [hm.2]
    refine lt_of_le_of_ne (Finset.le_sup' f hi) fun h => ?_
    have : i ≤ m := Finset.le_max' _ i (Finset.mem_filter.2 ⟨hi, h⟩)
    omega

variable (w : Valuation Ω ℝ≥0)

theorem valuation_hasseDeriv_one_sum_eq (p : ℕ) [CharP k p] (hw : IsTrivialOn k Ω w) (S : Finset ℕ) (bb : ℕ → Ω) (d : Ω)
    (β : ℕ → ℝ≥0) (s : ℝ≥0) (m : ℕ) (hmS : m ∈ S) (hpm : ¬ p ∣ m) (hm0 : m ≠ 0)
    (hbb : ∀ i ∈ S, w (bb i) = β i) (hd : w d = s) (hs : 0 < s) (hβm : 0 < β m)
    (hdom : ∀ i ∈ S, i ≠ m → β i * s ^ i < β m * s ^ m) (hb0 : bb 0 = 0) :
    w (∑ i ∈ S, bb i * (d ^ (i - 1) * (i.choose 1 : Ω))) = β m * s ^ (m - 1) := by
  classical
  have hterm_m : w (bb m * (d ^ (m - 1) * (m.choose 1 : Ω))) = β m * s ^ (m - 1) := by
    rw [Nat.choose_one_right, map_mul, map_mul, map_pow, valuation_natCast_eq_one_of_not_dvd w p hw hpm, hbb m hmS, hd,
      mul_one]
  rw [valuation_sum_eq_of_forall_ne_lt w S _ hmS, hterm_m]
  intro i hi him
  rw [hterm_m]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hb0, zero_mul, map_zero]; positivity
  · rw [map_mul, map_mul, map_pow, hbb i hi, hd]
    have h1 := hdom i hi him
    have e1 : s ^ i = s ^ (i - 1) * s := by rw [← pow_succ]; congr 1; omega
    have e2 : s ^ m = s ^ (m - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [e1, e2, ← mul_assoc, ← mul_assoc] at h1
    have h2 : β i * s ^ (i - 1) < β m * s ^ (m - 1) := lt_of_mul_lt_mul_right h1 zero_le
    calc β i * (s ^ (i - 1) * w (i.choose 1 : Ω)) ≤ β i * s ^ (i - 1) := by
          rw [← mul_assoc]; exact mul_le_of_le_one_right zero_le (valuation_natCast_le_one w _)
      _ < _ := h2

theorem valuation_hasseDeriv_sum_mul_pow_le (S : Finset ℕ) (bb : ℕ → Ω) (d : Ω) (β : ℕ → ℝ≥0) (s A : ℝ≥0) (n : ℕ)
    (hbb : ∀ i ∈ S, w (bb i) = β i) (hd : w d = s) (hs : 0 < s)
    (hA : ∀ i ∈ S, β i * s ^ i ≤ A) :
    w (∑ i ∈ S, bb i * (d ^ (i - n) * (i.choose n : Ω))) * s ^ n ≤ A := by
  have hsn : 0 < s ^ n := pow_pos hs n
  rw [← le_div_iff₀ hsn]
  refine valuation_sum_le_of_forall_le w S _ fun i hi => ?_
  rw [le_div_iff₀ hsn]
  rcases lt_or_ge i n with hin | hin
  · rw [Nat.choose_eq_zero_of_lt hin]; simp
  · rw [map_mul, map_mul, map_pow, hbb i hi, hd]
    calc β i * (s ^ (i - n) * w (i.choose n : Ω)) * s ^ n ≤ β i * s ^ (i - n) * s ^ n := by
          gcongr
          exact mul_le_of_le_one_right zero_le (valuation_natCast_le_one w _)
      _ = β i * s ^ i := by rw [mul_assoc, pow_sub_mul_pow s hin]
      _ ≤ A := hA i hi

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation

end HasseDerivativeValuation

section ReducedPolynomialAt

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (w : Valuation Ω ℝ≥0)

noncomputable def reducedPolynomialAt {C : IntermediateField k Ω} (N : ℕ) (b : ℕ → C → C) (c : C) : Polynomial C :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (b i c) * (X - Polynomial.C c) ^ i

theorem reducedPolynomialAt_hasseDeriv_eval {C : IntermediateField k Ω} (N n : ℕ) (b : ℕ → C → C) (c c' : C) :
    (((hasseDeriv n (reducedPolynomialAt N b c)).eval c' : C) : Ω) =
      ∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (((c' : Ω) - c) ^ (i - n) * (i.choose n : Ω)) := by
  rw [reducedPolynomialAt, hasseDeriv_sum_mul_X_sub_C_pow_eval]
  push_cast
  rfl

theorem exists_dominant_linear_coeff_reducedPolynomialAt (p : ℕ) [Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w) (C : IntermediateField k Ω) (T : Ω)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hT1 : ∀ s, ρ < s → ∃ c ∈ C, w (T - c) < s)
    (hfar : ∀ c ∈ C, ρ < w (T - c)) (N J : ℕ) (b : ℕ → C → C)
    (hvan : ∀ i c, (p ∣ i ∨ N < i) → b i c = 0) (s₀ : ℝ≥0) (hs₀ : ρ < s₀)
    (hconst : ∀ i (c c' : C), w (T - c) < s₀ → w (T - c') < s₀ → w (b i c : Ω) = w (b i c'))
    (hsum : ∀ c c' : C, ∃ r : ℕ → C, b 1 c' = ∑ j ∈ Finset.range (J + 1), r j ∧
      ∀ j, r j ^ p ^ j = (hasseDeriv (p ^ j) (reducedPolynomialAt N b c)).eval c')
    (hnot : ∀ c : C, w (T - c) < s₀ → 1 ≤ w (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i)) :
    ∃ c : C, w (T - c) < s₀ ∧ 1 ≤ w (b 1 c : Ω) * ρ ∧
      w (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i - (b 1 c : Ω) * (T - c)) <
        w (b 1 c : Ω) * ρ := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨c₀, hc₀C, hc₀⟩ := hT1 s₀ hs₀
  set β : ℕ → ℝ≥0 := fun i => w (b i ⟨c₀, hc₀C⟩ : Ω) with hβdef
  have hβ : ∀ i (c : C), w (T - c) < s₀ → w (b i c : Ω) = β i :=
    fun i c hc => hconst i c ⟨c₀, hc₀C⟩ hc hc₀
  set S := Finset.range (N + 1) with hSdef
  have hb0 : ∀ c, b 0 c = 0 := fun c => hvan 0 c (Or.inl (dvd_zero p))
  have hfar' : ∀ c : C, ρ < w (T - c) := fun c => hfar c c.2
  have hpick : ∀ s, ρ < s → ∃ c : C, w (T - c) < s := fun s hs => by
    obtain ⟨c, hc, h⟩ := hT1 s hs; exact ⟨⟨c, hc⟩, h⟩
  by_cases hA : ∀ i ∈ S, β i * ρ ^ i < 1
  · exfalso
    obtain ⟨s₁, hs₁, hper⟩ := exists_gt_forall_mul_pow_lt ρ 1 S β hA
    obtain ⟨c, hc⟩ := hpick (min s₀ s₁) (lt_min hs₀ hs₁)
    have hcs₀ : w (T - c) < s₀ := hc.trans_le (min_le_left _ _)
    refine absurd (hnot c hcs₀) (not_le.2 (w.map_sum_lt' one_pos fun i hi => ?_))
    rw [map_mul, map_pow, hβ i c hcs₀]
    exact hper _ (hfar' c).le (hc.trans_le (min_le_right _ _)) i hi
  push Not at hA
  obtain ⟨i₁, hi₁S, hi₁⟩ := hA
  obtain ⟨m, hmS, hle, hgt⟩ := exists_argmax_forall_gt_lt S (fun i => β i * ρ ^ i) ⟨i₁, hi₁S⟩
  have h1m : 1 ≤ β m * ρ ^ m := hi₁.trans (hle i₁ hi₁S)
  have hβm : 0 < β m := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ β m) with h | h
    · rw [← h, zero_mul] at h1m; exact absurd h1m (by norm_num)
    · exact h
  have hpm : ¬ p ∣ m := fun h => by
    have : β m = 0 := by
      show w (b m ⟨c₀, hc₀C⟩ : Ω) = 0
      rw [hvan m _ (Or.inl h)]; simp
    exact absurd this hβm.ne'
  have hm0 : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hmS)
  have hm1 : m = 1 := by
    by_contra hm1
    have hm2 : 2 ≤ m := by omega
    obtain ⟨s₁, hs₁, hper⟩ := exists_gt_forall_mul_pow_lt ρ (β m * ρ ^ m) (S.filter (m < ·)) β
      (fun i hi => by rw [Finset.mem_filter] at hi; exact hgt i hi.1 hi.2)
    have hdom : ∀ s, ρ < s → s < s₁ → ∀ i ∈ S, i ≠ m → β i * s ^ i < β m * s ^ m := by
      intro s hs hs1 i hi him
      rcases lt_or_gt_of_ne him with h | h
      · exact mul_pow_lt_mul_pow_of_lt_of_le hρ hs h (hle i hi) hβm
      · refine (hper s hs.le hs1 i (Finset.mem_filter.2 ⟨hi, h⟩)).trans_le ?_
        gcongr
    obtain ⟨c, hc⟩ := hpick (min s₀ s₁) (lt_min hs₀ hs₁)
    have hs : ρ < w (T - c) := hfar' c
    have hs0 : 0 < w (T - c) := hρ.trans hs
    have hcs₀ : w (T - c) < s₀ := hc.trans_le (min_le_left _ _)
    have hcs₁ : w (T - c) < s₁ := hc.trans_le (min_le_right _ _)
    obtain ⟨c', hc'⟩ := hpick (w (T - c)) hs
    have hd : w ((c' : Ω) - c) = w (T - c) := by
      have : (c' : Ω) - c = (T - c) - (T - c') := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ hc']
    obtain ⟨r, hr1, hrj⟩ := hsum c c'
    have hbb : ∀ i ∈ S, w (b i c : Ω) = β i := fun i _ => hβ i c hcs₀
    have hdomc := hdom _ hs hcs₁
    have hA1 : 1 < β m * w (T - c) ^ m :=
      h1m.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs zero_le hm0) hβm)
    have e2 : β m * w (T - c) ^ m = β m * w (T - c) ^ (m - 1) * w (T - c) := by
      rw [mul_assoc, ← pow_succ]; congr 2; omega
    have hr0 : w (r 0 : Ω) = β m * w (T - c) ^ (m - 1) := by
      have e := congrArg (fun x : C => (x : Ω)) (hrj 0)
      simp only [pow_zero, pow_one] at e
      rw [e, reducedPolynomialAt_hasseDeriv_eval]
      exact valuation_hasseDeriv_one_sum_eq w p hw S (fun i => (b i c : Ω)) _ β _ m hmS hpm hm0 hbb hd hs0 hβm hdomc
        (by simp [hb0])
    have hrj' : ∀ j ∈ Finset.range (J + 1), j ≠ 0 → w (r j : Ω) < β m * w (T - c) ^ (m - 1) := by
      intro j _ hj
      have hn : 2 ≤ p ^ j := (hp.two_le).trans (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.2 hj))
      have e := congrArg (fun x : C => (x : Ω)) (hrj j)
      have hb : w ((((hasseDeriv (p ^ j) (reducedPolynomialAt N b c)).eval c' : C) : Ω)) * w (T - c) ^ (p ^ j) ≤
          β m * w (T - c) ^ m := by
        rw [reducedPolynomialAt_hasseDeriv_eval]
        exact valuation_hasseDeriv_sum_mul_pow_le w S (fun i => (b i c : Ω)) _ β _ _ (p ^ j) hbb hd hs0
          (fun i hi => by
            rcases eq_or_ne i m with rfl | h
            · exact le_rfl
            · exact (hdomc i hi h).le)
      rw [← e] at hb
      push_cast at hb
      rw [map_pow, ← mul_pow] at hb
      have := mul_lt_of_pow_le hA1 hn hb
      rw [e2] at this
      exact lt_of_mul_lt_mul_right this zero_le
    have hb1 : w (b 1 c' : Ω) = β m * w (T - c) ^ (m - 1) := by
      rw [hr1]; push_cast
      rw [valuation_sum_eq_of_forall_ne_lt w _ _ (Finset.mem_range.2 (Nat.succ_pos J)), hr0]
      intro j hj hj0
      rw [hr0]; exact hrj' j hj hj0
    rw [hβ 1 c' (hc'.trans hcs₀)] at hb1
    have h1S : 1 ∈ S := Finset.mem_range.2 (by omega)
    have := hdomc 1 h1S (Ne.symm hm1)
    rw [pow_one, e2, hb1] at this
    exact lt_irrefl _ this
  subst hm1
  obtain ⟨s₁, hs₁, hper⟩ := exists_gt_forall_mul_pow_lt ρ (β 1 * ρ ^ 1) (S.filter (1 < ·)) β
    (fun i hi => by rw [Finset.mem_filter] at hi; exact hgt i hi.1 hi.2)
  obtain ⟨c, hc⟩ := hpick (min s₀ s₁) (lt_min hs₀ hs₁)
  have hcs₀ : w (T - c) < s₀ := hc.trans_le (min_le_left _ _)
  have hcs₁ : w (T - c) < s₁ := hc.trans_le (min_le_right _ _)
  have hb1 : w (b 1 c : Ω) = β 1 := hβ 1 c hcs₀
  refine ⟨c, hcs₀, by rw [hb1, ← pow_one ρ]; exact h1m, ?_⟩
  have hpos : 0 < w (b 1 c : Ω) * ρ := by
    rw [hb1, ← pow_one ρ]; exact lt_of_lt_of_le one_pos h1m
  have e : ∑ i ∈ S, (b i c : Ω) * (T - c) ^ i - (b 1 c : Ω) * (T - c) =
      ∑ i ∈ S.erase 1, (b i c : Ω) * (T - c) ^ i := by
    rw [Finset.sum_erase_eq_sub hmS, pow_one]
  rw [e]
  refine w.map_sum_lt' hpos fun i hi => ?_
  have hi1 := Finset.ne_of_mem_erase hi
  have hiS := Finset.mem_of_mem_erase hi
  rcases Nat.lt_or_ge i 2 with h | h
  · have : i = 0 := by omega
    subst this; rw [hb0, ZeroMemClass.coe_zero, zero_mul, map_zero]; exact hpos
  · rw [map_mul, map_pow, hβ i c hcs₀, hb1, ← pow_one ρ]
    exact hper _ (hfar' c).le hcs₁ i (Finset.mem_filter.2 ⟨hiS, by omega⟩)

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation

end ReducedPolynomialAt

section ArtinSchreierRoots

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (w : Valuation Ω ℝ≥0)

theorem exists_pow_sub_self_eq_of_isAlgClosed (p : ℕ) [Fact p.Prime] (C : IntermediateField k Ω) (hC : IsAlgClosed C) {δ : Ω}
    (hδ : δ ∈ C) : ∃ d ∈ C, d ^ p - d = δ := by
  have hp := (Fact.out : p.Prime)
  have hdeg : (X ^ p - X - Polynomial.C (⟨δ, hδ⟩ : C) : C[X]).natDegree = p := by
    rw [natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]
  have hd : (X ^ p - X - Polynomial.C (⟨δ, hδ⟩ : C) : C[X]).degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.1 (by rw [hdeg]; exact hp.pos)).ne'
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨d, d.2, ?_⟩
  have e := congrArg (fun x : C => (x : Ω)) hd
  simp at e
  rw [sub_eq_zero] at e
  exact e

theorem one_lt_and_pow_eq_of_one_lt_valuation_pow_sub_self (p : ℕ) [Fact p.Prime] {x : Ω} (h : 1 < w (x ^ p - x)) :
    1 < w x ∧ w x ^ p = w (x ^ p - x) := by
  have hp := (Fact.out : p.Prime)
  have hx : 1 < w x := by
    by_contra hx
    push Not at hx
    have : w (x ^ p - x) ≤ 1 :=
      (w.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx) hx)
    exact absurd h (not_lt.2 this)
  refine ⟨hx, ?_⟩
  have hlt : w x < w (x ^ p) := by
    rw [map_pow]
    exact lt_self_pow₀ hx hp.one_lt
  rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]

theorem valDist_pos_and_ne_of_artinSchreier (p : ℕ) [Fact p.Prime] [CharP Ω p] (C : IntermediateField k Ω) (hC : IsAlgClosed C)
    (y' Sv : Ω) (hS : y' ^ p - y' = Sv) (hgt1 : ∀ d ∈ C, 1 < w (Sv - d))
    (hdesc : ∀ d ∈ C, ∃ δ ∈ C, w (Sv - δ) < w (Sv - d)) :
    0 < LocalMonomialization.valDist w y' C ∧ ∀ d ∈ C, w (y' - d) ≠ LocalMonomialization.valDist w y' C := by
  have hp := (Fact.out : p.Prime)
  have key : ∀ d ∈ C, 1 < w (y' - d) ∧ w (y' - d) ^ p = w (Sv - (d ^ p - d)) := by
    intro d hd
    have e : (y' - d) ^ p - (y' - d) = Sv - (d ^ p - d) := by
      rw [sub_pow_char, ← hS]
      ring
    rw [← e]
    refine one_lt_and_pow_eq_of_one_lt_valuation_pow_sub_self w p ?_
    rw [e]
    exact hgt1 _ (C.sub_mem (pow_mem hd p) hd)
  refine ⟨lt_of_lt_of_le one_pos (HenselizationField.le_valDist w y' C fun d hd => (key d hd).1.le),
    fun d hd => ?_⟩
  obtain ⟨δ, hδC, hδ⟩ := hdesc _ (C.sub_mem (pow_mem hd p) hd)
  obtain ⟨d', hd'C, hd'⟩ := exists_pow_sub_self_eq_of_isAlgClosed p C hC hδC
  have h1 : w (y' - d') ^ p < w (y' - d) ^ p := by
    rw [(key d' hd'C).2, (key d hd).2, hd']
    exact hδ
  have h2 : w (y' - d') < w (y' - d) := lt_of_pow_lt_pow_left₀ p zero_le h1
  exact (lt_of_le_of_lt (HenselizationField.valDist_le_valuation_sub w y' C hd'C) h2).ne'

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation

end ArtinSchreierRoots

section NearConstantCoefficient

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
variable (w : Valuation Ω ℝ≥0)

theorem exists_valuation_coeff_const_near (p : ℕ) [Fact p.Prime] (C : IntermediateField k Ω) (T : Ω) (ρ : ℝ≥0)
    (h42 : ∀ G : Polynomial Ω, G ≠ 0 → (∀ i, G.coeff i ∈ C) → ∃ s : ℝ≥0, ρ < s ∧
      ∀ c ∈ C, w (T - c) < s → w (G.eval c - G.eval T) < w (G.eval T))
    (N J : ℕ) (b : ℕ → C → C) (B : ℕ → Polynomial C) (hbB : ∀ i c, b i c ^ p ^ J = (B i).eval c)
    (hvan : ∀ i c, (p ∣ i ∨ N < i) → b i c = 0) :
    ∃ s₀, ρ < s₀ ∧ ∀ i (c c' : C), w (T - c) < s₀ → w (T - c') < s₀ → w (b i c : Ω) = w (b i c') := by
  have hp := (Fact.out : p.Prime)
  have hpJ : p ^ J ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hone : ∀ i, ∃ s, ρ < s ∧ ∀ c c' : C, w (T - c) < s → w (T - c') < s →
      w (b i c : Ω) = w (b i c') := by
    intro i
    by_cases hB : B i = 0
    · have h0 : ∀ c, b i c = 0 := fun c => by
        have := hbB i c
        rw [hB, eval_zero] at this
        exact (pow_eq_zero_iff hpJ).1 this
      exact ⟨ρ + 1, lt_add_one ρ, fun c c' _ _ => by rw [h0, h0]⟩
    · obtain ⟨s, hs, h⟩ := h42 ((B i).map (algebraMap C Ω))
        ((Polynomial.map_ne_zero_iff (algebraMap C Ω).injective).2 hB)
        (fun j => by rw [coeff_map]; exact ((B i).coeff j).2)
      refine ⟨s, hs, fun c c' hc hc' => ?_⟩
      have hv : ∀ c : C, w (T - c) < s →
          w (b i c : Ω) ^ (p ^ J) = w (((B i).map (algebraMap C Ω)).eval T) := by
        intro c hc
        have e1 : ((B i).map (algebraMap C Ω)).eval (c : Ω) = (b i c : Ω) ^ (p ^ J) := by
          rw [eval_map, show (c : Ω) = algebraMap C Ω c from rfl, eval₂_at_apply, ← hbB]
          rfl
        have h1 := h c c.2 hc
        have e2 : ((B i).map (algebraMap C Ω)).eval (c : Ω) = ((B i).map (algebraMap C Ω)).eval T +
            (((B i).map (algebraMap C Ω)).eval (c : Ω) - ((B i).map (algebraMap C Ω)).eval T) := by ring
        rw [← map_pow, ← e1, e2, Valuation.map_add_eq_of_lt_left _ h1]
      exact (pow_left_inj₀ zero_le zero_le hpJ).1 ((hv c hc).trans (hv c' hc').symm)
  choose sf hsf using hone
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨(Finset.range (N + 1)).inf' hne sf, (Finset.lt_inf'_iff hne).2 fun i _ => (hsf i).1,
    fun i c c' hc hc' => ?_⟩
  by_cases hi : i ≤ N
  · have hle : (Finset.range (N + 1)).inf' hne sf ≤ sf i :=
      Finset.inf'_le sf (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact (hsf i).2 c c' (hc.trans_le hle) (hc'.trans_le hle)
  · rw [hvan i c (Or.inr (by omega)), hvan i c' (Or.inr (by omega))]

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation

end NearConstantCoefficient

section ArtinSchreierTypeFourPoint

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization

theorem artinSchreierTypeFourPoint_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w)
    (hHBasic : HenselizationBasicProperties k Ω w) (hHensel1 : HenselNewtonOneVariable k Ω w) (hT4Facts : TypeFourPointProperties k Ω w)
    (hArtinSchreierReductionAtCenter : ArtinSchreierReduction.{u} p) (hCL : LocalMonomialization.HenselizationEqOfCloseApprox k Ω w) : LocalMonomialization.ArtinSchreierTypeFourPoint k Ω w p := by
  intro C F T y hC hF hρ hun hyF hyf
  have : CharP Ω p := ArtinSchreierApproximation.charP_of_charP_baseField (k := k) p
  have : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
  have : IsAlgClosed C := hC
  set L : IntermediateField k Ω := C ⊔ k⟮T⟯ with hLdef
  have hFh : ∀ x, x ∈ F ↔ x ∈ Desingularization.henselization w L := fun x => Set.ext_iff.1 hF x
  have hLF : ∀ x ∈ L, x ∈ F := fun x hx => (hFh x).2 ((hHBasic L).2.1 hx)
  have hCL' : C ≤ L := le_sup_left
  have hTL : T ∈ L := (le_sup_right : k⟮T⟯ ≤ L) (mem_adjoin_simple_self k T)
  have hfar : ∀ c ∈ C, LocalMonomialization.valDist w T C < w (T - c) := fun c hc =>
    lt_of_le_of_ne (HenselizationField.valDist_le_valuation_sub w T C hc) (Ne.symm (hun c hc))
  obtain ⟨h41, h42, h43, -⟩ := hT4Facts C T hC ⟨hρ, hun⟩
  obtain ⟨G, hGC, hG⟩ := h43 (y ^ p - y) ((hFh _).1 hyf) 1 one_pos
  obtain ⟨P, hP⟩ := ArtinSchreierApproximation.exists_map_eq_of_coeff_mem G hGC
  have hGT : G.eval T ∈ F := hLF _ (by rw [← hP]; exact ArtinSchreierApproximation.eval_map_mem_of_le hCL' hTL P)
  obtain ⟨e, he, hep⟩ := ArtinSchreierApproximation.exists_pow_sub_self_eq_of_valuation_lt_one w p hHBasic hHensel1 L
    ((hFh _).1 (F.sub_mem hyf hGT)) hG
  have heF : e ∈ F := (hFh e).2 he
  obtain ⟨N, J, b, B, hbB, hvan, hdec, hsum⟩ := hArtinSchreierReductionAtCenter C P
  choose R hR using hdec
  have hRF : ∀ c, ((R c).map (algebraMap C Ω)).eval T ∈ F := fun c =>
    hLF _ (ArtinSchreierApproximation.eval_map_mem_of_le hCL' hTL _)
  have hQL : ∀ c : C, (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i) ∈ L := fun c =>
    L.sum_mem fun i _ => L.mul_mem (hCL' (b i c).2) (pow_mem (L.sub_mem hTL (hCL' c.2)) i)
  have hdecT : ∀ c : C, G.eval T = (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i) +
      ((R c).map (algebraMap C Ω)).eval T ^ p - ((R c).map (algebraMap C Ω)).eval T := by
    intro c
    rw [← hP, hR c]
    simp [Polynomial.map_sum, eval_finsetSum]
  set yc : C → Ω := fun c => y - e - ((R c).map (algebraMap C Ω)).eval T with hyc
  have hyc_wp : ∀ c, (yc c) ^ p - yc c = ∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i := by
    intro c
    have h1 := hdecT c
    simp only [hyc]
    rw [sub_pow_char, sub_pow_char]
    linear_combination (-1 : Ω) * hep + h1
  have hycF : ∀ c, yc c ∉ F := fun c h => hyF (by
    have : y = yc c + e + ((R c).map (algebraMap C Ω)).eval T := by simp only [hyc]; ring
    rw [this]; exact F.add_mem (F.add_mem h heF) (hRF c))
  have hnot : ∀ c : C, 1 ≤ w (∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i) := by
    intro c
    by_contra hlt
    push Not at hlt
    obtain ⟨e', he', he'p⟩ := ArtinSchreierApproximation.exists_pow_sub_self_eq_of_valuation_lt_one w p hHBasic hHensel1 L
      ((hHBasic L).2.1 (hQL c)) hlt
    have h2 : (yc c - e') ^ p = yc c - e' := by
      rw [sub_pow_char]; linear_combination hyc_wp c - he'p
    have hm := ArtinSchreierApproximation.mem_of_pow_char_eq_self p F h2
    exact hycF c (by simpa using F.add_mem hm ((hFh e').2 he'))
  obtain ⟨s₀, hs₀, hconst⟩ := ArtinSchreierApproximation.exists_valuation_coeff_const_near w p C T _ h42 N J b B hbB hvan
  obtain ⟨c, -, hu1, hη⟩ := ArtinSchreierApproximation.exists_dominant_linear_coeff_reducedPolynomialAt w p hw C T _ hρ h41 hfar N J b hvan s₀ hs₀ hconst hsum
    (fun c _ => hnot c)
  set u : Ω := (b 1 c : Ω) with hudef
  set Sv := ∑ i ∈ Finset.range (N + 1), (b i c : Ω) * (T - c) ^ i with hSvdef
  have hwu : 0 < w u := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ w u) with h | h
    · rw [← h, zero_mul] at hu1; exact absurd hu1 (by norm_num)
    · exact h
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hwu; exact lt_irrefl _ hwu
  have huC : u ∈ C := (b 1 c).2
  set T' : Ω := Sv / u + c with hT'def
  have hT'T : w (T' - T) < LocalMonomialization.valDist w T C := by
    have : T' - T = (Sv - u * (T - c)) / u := by rw [hT'def]; field_simp; ring
    rw [this, map_div₀, div_lt_iff₀ hwu]; exact hη.trans_eq (mul_comm _ _)
  have hT'L : T' ∈ L := L.add_mem (L.div_mem (hQL c) (hCL' huC)) (hCL' c.2)
  have hcl := hCL C T T' hC ((hHBasic L).2.1 hT'L) hT'T
  have hfarT' : ∀ e' ∈ C, w (T' - e') = w (T - e') := fun e' he' => by
    have : T' - e' = (T - e') + (T' - T) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (hT'T.trans (hfar e' he'))]
  have hSv : ∀ d : Ω, Sv - d = u * (T' - (c + d / u)) := fun d => by
    rw [hT'def]; field_simp; ring
  refine ⟨yc c, ?_, ArtinSchreierApproximation.valDist_pos_and_ne_of_artinSchreier w p C hC (yc c) Sv (hyc_wp c) ?_ ?_⟩
  · have hF' : F ≤ F ⊔ k⟮y⟯ := le_sup_left
    have hyF' : yc c ∈ F ⊔ k⟮y⟯ := by
      have hy : y ∈ F ⊔ k⟮y⟯ := (le_sup_right : k⟮y⟯ ≤ _) (mem_adjoin_simple_self k y)
      exact (F ⊔ k⟮y⟯).sub_mem ((F ⊔ k⟮y⟯).sub_mem hy (hF' heF)) (hF' (hRF c))
    have hCF : C ≤ F := fun x hx => hLF x (hCL' hx)
    have h1 : C ⊔ k⟮yc c⟯ ≤ F ⊔ k⟮y⟯ := sup_le (hCF.trans hF') (adjoin_simple_le_iff.2 hyF')
    obtain ⟨⟨E', hE'⟩, hsub', -⟩ := hHBasic (C ⊔ k⟮yc c⟯)
    have hyc' : yc c ∈ C ⊔ k⟮yc c⟯ := (le_sup_right : k⟮yc c⟯ ≤ _) (mem_adjoin_simple_self k (yc c))
    have hT'y : C ⊔ k⟮T'⟯ ≤ C ⊔ k⟮yc c⟯ := sup_le le_sup_left (adjoin_simple_le_iff.2 (by
      rw [hT'def, hSvdef, ← hyc_wp c]
      exact add_mem (div_mem (sub_mem (pow_mem hyc' p) hyc') (le_sup_left (a := C) huC))
        (le_sup_left (a := C) c.2)))
    have hE'm : ∀ x, x ∈ E' ↔ x ∈ Desingularization.henselization w (C ⊔ k⟮yc c⟯) := fun x => Set.ext_iff.1 hE' x
    have hFE' : ∀ x ∈ F, x ∈ E' := fun x hx => by
      have h3 : x ∈ Desingularization.henselization w L := (hFh x).1 hx
      rw [← hcl] at h3
      exact (hE'm x).2 ((hHBasic (C ⊔ k⟮yc c⟯)).2.2.1 (C ⊔ k⟮T'⟯) (fun z hz => hsub' (hT'y hz)) h3)
    have h2 : F ⊔ k⟮y⟯ ≤ E' := sup_le (fun x hx => hFE' x hx) (adjoin_simple_le_iff.2 (by
      have : y = yc c + e + ((R c).map (algebraMap C Ω)).eval T := by simp only [hyc]; ring
      rw [this]
      exact E'.add_mem (E'.add_mem ((hE'm _).2 (hsub' hyc')) (hFE' e heF)) (hFE' _ (hRF c))))
    apply Set.Subset.antisymm
    · exact (hHBasic (F ⊔ k⟮y⟯)).2.2.1 _ (fun z hz => (hHBasic (F ⊔ k⟮y⟯)).2.1 (h1 hz))
    · exact (hHBasic (C ⊔ k⟮yc c⟯)).2.2.1 _ (fun z hz => (hE'm z).1 (h2 hz))
  · intro d hd
    have hmem : (c : Ω) + d / u ∈ C := C.add_mem c.2 (C.div_mem hd huC)
    rw [hSv, map_mul, hfarT' _ hmem]
    exact hu1.trans_lt (mul_lt_mul_of_pos_left (hfar _ hmem) hwu)
  · intro d hd
    have hmem : (c : Ω) + d / u ∈ C := C.add_mem c.2 (C.div_mem hd huC)
    obtain ⟨e'', he''C, he''⟩ := h41 _ (hfar _ hmem)
    refine ⟨u * (e'' - c), C.mul_mem huC (C.sub_mem he''C c.2), ?_⟩
    have : Sv - u * (e'' - c) = u * (T' - e'') := by rw [hT'def]; field_simp; ring
    rw [this, hSv, map_mul, map_mul, hfarT' _ he''C, hfarT' _ hmem]
    exact mul_lt_mul_of_pos_left he'' hwu

end Desingularization.LogResolution.Henselization

end ArtinSchreierTypeFourPoint
