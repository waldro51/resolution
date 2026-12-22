module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IsometricAutomorphisms
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

section ExpansionCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E)

theorem expansionCoeff_add (e : ℕ) (f g : E) : expansionCoeff τ e (f + g) = expansionCoeff τ e f + expansionCoeff τ e g := by
  simp [expansionCoeff, map_add]

theorem expansionCoeff_mul (e : ℕ) (f g : E) :
    expansionCoeff τ e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, expansionCoeff τ p.1 f * expansionCoeff τ p.2 g := by
  simp [expansionCoeff, map_mul, PowerSeries.coeff_mul]

theorem expansionCoeff_mul_eq_sum_range (e : ℕ) (f g : E) :
    expansionCoeff τ e (f * g) = ∑ i ∈ Finset.range (e + 1), expansionCoeff τ i f * expansionCoeff τ (e - i) g := by
  rw [expansionCoeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem expansionCoeff_one (e : ℕ) : expansionCoeff τ e 1 = if e = 0 then 1 else 0 := by
  simp only [expansionCoeff, map_one, PowerSeries.coeff_one]
  split_ifs <;> simp

theorem expansionCoeff_zero (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f : E) : expansionCoeff τ 0 f = f := by
  simp [expansionCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]

theorem mul_expansionCoeff_inv_succ (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) {f : E} (hf : f ≠ 0) (n : ℕ) :
    (f : Ω) * expansionCoeff τ (n + 1) f⁻¹ = - ∑ i ∈ Finset.range (n + 1), expansionCoeff τ (i + 1) f * expansionCoeff τ (n - i) f⁻¹ := by
  have h := expansionCoeff_mul_eq_sum_range τ (n + 1) f f⁻¹
  rw [mul_inv_cancel₀ hf, expansionCoeff_one, if_neg (Nat.succ_ne_zero n), Finset.sum_range_succ'] at h
  simp only [Nat.succ_sub_succ, Nat.sub_zero, expansionCoeff_zero τ hτ0] at h
  linear_combination -h

theorem norm_sum_mul_le_of_forall_le {ι : Type*} (s : Finset ι) (a : ι → Ω) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖a i‖ * c ≤ C) : ‖∑ i ∈ s, a i‖ * c ≤ C := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using hC
  rw [← le_div_iff₀ hc]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hC hc.le) fun i hi => ?_
  rw [le_div_iff₀ hc]; exact h i hi

theorem norm_sum_mul_lt_of_forall_lt {ι : Type*} (s : Finset ι) (a : ι → Ω) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 < C)
    (h : ∀ i ∈ s, ‖a i‖ * c < C) : ‖∑ i ∈ s, a i‖ * c < C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s (fun i => ‖a i‖) hs
  have : ‖∑ i ∈ s, a i‖ ≤ ‖a i0‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right this hc) (h i0 hi0)

theorem norm_expansionCoeff_mul_mul_pow_le {t : ℝ} (ht : 0 ≤ t) {f g : E} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ∀ e, ‖expansionCoeff τ e f‖ * t ^ e ≤ M) (hg : ∀ e, ‖expansionCoeff τ e g‖ * t ^ e ≤ N) (e : ℕ) :
    ‖expansionCoeff τ e (f * g)‖ * t ^ e ≤ M * N := by
  rw [expansionCoeff_mul]
  refine norm_sum_mul_le_of_forall_le _ _ (pow_nonneg ht _) (mul_nonneg hM hN) fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul, ← hp, pow_add]
  calc ‖expansionCoeff τ p.1 f‖ * ‖expansionCoeff τ p.2 g‖ * (t ^ p.1 * t ^ p.2)
      = (‖expansionCoeff τ p.1 f‖ * t ^ p.1) * (‖expansionCoeff τ p.2 g‖ * t ^ p.2) := by ring
    _ ≤ M * N := mul_le_mul (hf _) (hg _) (by positivity) hM

theorem norm_expansionCoeff_mul_mul_pow_lt {t : ℝ} (ht : 0 ≤ t) {f g : E} {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ e, ‖expansionCoeff τ e f‖ * t ^ e ≤ M) (hg : ∀ e, ‖expansionCoeff τ e g‖ * t ^ e ≤ N)
    (hf' : ∀ e, 0 < e → ‖expansionCoeff τ e f‖ * t ^ e < M) (hg' : ∀ e, 0 < e → ‖expansionCoeff τ e g‖ * t ^ e < N)
    (e : ℕ) (he : 0 < e) : ‖expansionCoeff τ e (f * g)‖ * t ^ e < M * N := by
  rw [expansionCoeff_mul]
  refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg ht _) (mul_pos hM hN) fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul, ← hp, pow_add]
  have e1 : ‖expansionCoeff τ p.1 f‖ * ‖expansionCoeff τ p.2 g‖ * (t ^ p.1 * t ^ p.2)
      = (‖expansionCoeff τ p.1 f‖ * t ^ p.1) * (‖expansionCoeff τ p.2 g‖ * t ^ p.2) := by ring
  rw [e1]
  have a0 : 0 ≤ ‖expansionCoeff τ p.1 f‖ * t ^ p.1 := by positivity
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · have h2 : 0 < p.2 := by omega
    calc _ ≤ M * (‖expansionCoeff τ p.2 g‖ * t ^ p.2) := mul_le_mul_of_nonneg_right (hf _) (by positivity)
      _ < M * N := mul_lt_mul_of_pos_left (hg' _ h2) hM
  · calc _ ≤ (‖expansionCoeff τ p.1 f‖ * t ^ p.1) * N := mul_le_mul_of_nonneg_left (hg _) a0
      _ < M * N := mul_lt_mul_of_pos_right (hf' _ h1) hN

theorem norm_expansionCoeff_inv_mul_pow_le (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) {t : ℝ} (ht : 0 ≤ t) {f : E} (hf0 : f ≠ 0)
    (hf : ∀ e, ‖expansionCoeff τ e f‖ * t ^ e ≤ ‖(f : Ω)‖) (e : ℕ) :
    ‖expansionCoeff τ e f⁻¹‖ * t ^ e ≤ ‖(f : Ω)‖⁻¹ := by
  have hfΩ : (f : Ω) ≠ 0 := by exact_mod_cast hf0
  have hpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hfΩ
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases e with _ | n
    · simp [expansionCoeff_zero τ hτ0]
    have hrec := mul_expansionCoeff_inv_succ τ hτ0 hf0 n
    have key : ‖(f : Ω)‖ * (‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1)) ≤ 1 := by
      rw [← mul_assoc, ← norm_mul, hrec, norm_neg]
      refine norm_sum_mul_le_of_forall_le _ _ (pow_nonneg ht _) zero_le_one fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, show n + 1 = (i + 1) + (n - i) by omega, pow_add]
      calc ‖expansionCoeff τ (i + 1) f‖ * ‖expansionCoeff τ (n - i) f⁻¹‖ * (t ^ (i + 1) * t ^ (n - i))
          = (‖expansionCoeff τ (i + 1) f‖ * t ^ (i + 1)) * (‖expansionCoeff τ (n - i) f⁻¹‖ * t ^ (n - i)) := by ring
        _ ≤ ‖(f : Ω)‖ * ‖(f : Ω)‖⁻¹ :=
            mul_le_mul (hf _) (ih _ (by omega)) (by positivity) hpos.le
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    calc ‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1) = ‖(f : Ω)‖⁻¹ * (‖(f : Ω)‖ * (‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1))) := by
          field_simp
      _ ≤ ‖(f : Ω)‖⁻¹ * 1 := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hpos.le)
      _ = _ := mul_one _

theorem summable_norm_mul_pow_of_norm_le_one {c : ℕ → Ω} {Y : Ω} (hY : ‖Y‖ < 1) (hc : ∀ e, ‖c e‖ ≤ 1) :
    Summable fun e => ‖c e * Y ^ e‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hY)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc e)

theorem hasSum_expansionCoeff_mul [CompleteSpace Ω] {Y : Ω} (hY : ‖Y‖ < 1) {f g : E} {X Z : Ω}
    (hf1 : ∀ e, ‖expansionCoeff τ e f‖ ≤ 1) (hg1 : ∀ e, ‖expansionCoeff τ e g‖ ≤ 1)
    (hf : HasSum (fun e => expansionCoeff τ e f * Y ^ e) X) (hg : HasSum (fun e => expansionCoeff τ e g * Y ^ e) Z) :
    HasSum (fun e => expansionCoeff τ e (f * g) * Y ^ e) (X * Z) := by
  have h := hasSum_sum_range_mul_of_summable_norm (f := fun e => expansionCoeff τ e f * Y ^ e) (g := fun e => expansionCoeff τ e g * Y ^ e)
    (summable_norm_mul_pow_of_norm_le_one hY hf1) (summable_norm_mul_pow_of_norm_le_one hY hg1)
  rw [hf.tsum_eq, hg.tsum_eq] at h
  convert h using 1
  funext n
  rw [expansionCoeff_mul_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_lhs => rw [show n = i + (n - i) by omega]
  rw [pow_add, Nat.add_sub_cancel_left]; ring

theorem hasSum_expansionCoeff_inv [CompleteSpace Ω] {Y : Ω} (hY : ‖Y‖ < 1) {f : E} (hf0 : f ≠ 0) {X : Ω}
    (hf1 : ∀ e, ‖expansionCoeff τ e f‖ ≤ 1) (hi1 : ∀ e, ‖expansionCoeff τ e f⁻¹‖ ≤ 1)
    (hf : HasSum (fun e => expansionCoeff τ e f * Y ^ e) X) :
    HasSum (fun e => expansionCoeff τ e f⁻¹ * Y ^ e) X⁻¹ := by
  have hs : Summable fun e => expansionCoeff τ e f⁻¹ * Y ^ e := (summable_norm_mul_pow_of_norm_le_one hY hi1).of_norm
  have hm := hasSum_expansionCoeff_mul τ hY hf1 hi1 hf hs.hasSum
  rw [mul_inv_cancel₀ hf0] at hm
  have h1 : HasSum (fun e => expansionCoeff τ e 1 * Y ^ e) 1 := by
    have : (fun e => expansionCoeff τ e (1 : E) * Y ^ e) = fun e => if e = 0 then 1 else 0 := by
      funext e; rw [expansionCoeff_one]; split_ifs with h <;> simp [h]
    rw [this]; exact hasSum_ite_eq 0 1
  have := hm.unique h1
  rw [← eq_inv_of_mul_eq_one_right this]; exact hs.hasSum

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ExpansionCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω)

theorem le_adjoinFamily : L ≤ adjoinFamily L b := le_sup_left

theorem apply_mem_adjoinFamily (i : Fin m) : b i ∈ adjoinFamily L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ L ⊔ adjoin k (Set.range b)) (subset_adjoin k _ ⟨i, rfl⟩)

def familyElem (i : Fin m) : adjoinFamily L b := ⟨b i, apply_mem_adjoinFamily b i⟩

noncomputable def inclusion : L →+* adjoinFamily L b := (IntermediateField.inclusion (le_adjoinFamily (L := L) b)).toRingHom

@[simp] theorem coe_inclusion (f : L) : ((inclusion b f : adjoinFamily L b) : Ω) = f := rfl
@[simp] theorem coe_familyElem (i : Fin m) : ((familyElem (L := L) b i : adjoinFamily L b) : Ω) = b i := rfl

noncomputable def evalFamily : MvPolynomial (Fin m) L →+* adjoinFamily L b := MvPolynomial.eval₂Hom (inclusion b) (familyElem b)

theorem coe_evalFamily (p : MvPolynomial (Fin m) L) :
    ((evalFamily b p : adjoinFamily L b) : Ω) = MvPolynomial.eval₂ (L.val : L →+* Ω) b p := by
  change (adjoinFamily L b).val.toRingHom (MvPolynomial.eval₂ (inclusion b) (familyElem b) p) = _
  rw [MvPolynomial.hom_eval₂]; rfl

variable {b} {r : Fin m → ℝ≥0}

theorem evalFamily_injective (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    Function.Injective (evalFamily (L := L) b) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h0 : MvPolynomial.eval₂ (L.val : L →+* Ω) b p = 0 := by rw [← coe_evalFamily, hp]; rfl
  ext d
  have h := hG.2 p d
  rw [h0, map_zero] at h
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have : normValuation Ω (L.val (p.coeff d)) = 0 := by
    by_contra hne
    exact absurd h (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hpos))
  simpa using this

theorem exists_eq_evalFamily_div (x : adjoinFamily L b) : ∃ p q : MvPolynomial (Fin m) L, evalFamily b q ≠ 0 ∧ x = evalFamily b p / evalFamily b q := by
  let F : IntermediateField k Ω :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin m) L, (evalFamily b q : Ω) ≠ 0 ∧ x = (evalFamily b p : Ω) / evalFamily b q}
      mul_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', by simp [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', by
          simp only [map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
          rw [div_add_div _ _ hq hq']⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k L c), 1, by simp, by
          simp [evalFamily]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : (evalFamily b p : Ω) = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hL : L ≤ F := fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [evalFamily]⟩
  have hb : Set.range b ⊆ (F : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [evalFamily]⟩
  have hE : adjoinFamily L b ≤ F := sup_le hL (adjoin_le_iff.2 hb)
  obtain ⟨p, q, hq, hx⟩ := hE x.2
  refine ⟨p, q, fun h => hq (by rw [h]; rfl), Subtype.ext ?_⟩
  rw [hx]; rfl

section
variable (b) (τ : L →ₐ[k] PowerSeries L)

noncomputable def taylorOnPolynomials : MvPolynomial (Fin m) L →+* PowerSeries (adjoinFamily L b) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (inclusion b)).comp τ.toRingHom) (fun i => PowerSeries.C (familyElem b i))

theorem taylorOnPolynomials_C (f : L) : taylorOnPolynomials b τ (MvPolynomial.C f) = PowerSeries.map (inclusion b) (τ f) := by
  simp [taylorOnPolynomials]

theorem taylorOnPolynomials_X (i : Fin m) : taylorOnPolynomials b τ (MvPolynomial.X i) = PowerSeries.C (familyElem b i) := by
  simp [taylorOnPolynomials]

theorem constantCoeff_taylorOnPolynomials (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) :
    PowerSeries.constantCoeff (taylorOnPolynomials b τ p) = evalFamily b p := by
  have : (PowerSeries.constantCoeff).comp (taylorOnPolynomials b τ) = evalFamily b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, taylorOnPolynomials_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]
      simp [evalFamily]
    · intro i; rw [RingHom.comp_apply, taylorOnPolynomials_X]; simp [evalFamily]
  exact RingHom.congr_fun this p

noncomputable abbrev mvPolynomialAlgebra : Algebra (MvPolynomial (Fin m) L) (adjoinFamily L b) := (evalFamily b).toAlgebra

variable {b}

theorem isFractionRing_adjoinFamily (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    @IsFractionRing (MvPolynomial (Fin m) L) _ (adjoinFamily L b) _ (mvPolynomialAlgebra b) := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI : FaithfulSMul (MvPolynomial (Fin m) L) (adjoinFamily L b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (evalFamily_injective hr hG)
  exact IsFractionRing.of_field (R := MvPolynomial (Fin m) L) (K := adjoinFamily L b) fun z => let ⟨p, q, _, h⟩ := exists_eq_evalFamily_div z; ⟨p, q, h⟩

theorem ringHom_ext_adjoinFamily {P : Type*} [CommRing P] {j j' : adjoinFamily L b →+* P}
    (hf : ∀ f : L, j (inclusion b f) = j' (inclusion b f)) (hb : ∀ i, j (familyElem b i) = j' (familyElem b i)) : j = j' := by
  have hev : ∀ p, j (evalFamily b p) = j' (evalFamily b p) := by
    have : j.comp (evalFamily b) = j'.comp (evalFamily b) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simpa [evalFamily] using hf a
      · intro i; simpa [evalFamily] using hb i
    exact fun p => RingHom.congr_fun this p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalFamily_div x
  have hu' : IsUnit (j' (evalFamily b q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalFamily b q) * j (evalFamily b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalFamily b q) * j' (evalFamily b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact (hu'.mul_left_cancel (h1.trans h2.symm))

theorem isUnit_taylorOnPolynomials (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (y : nonZeroDivisors (MvPolynomial (Fin m) L)) : IsUnit (taylorOnPolynomials b τ y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorOnPolynomials b τ hτ0]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y ?_
  exact evalFamily_injective hr hG (by rw [h, map_zero])

noncomputable def extendedTaylorRingHom (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinFamily L b →+* PowerSeries (adjoinFamily L b) :=
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinFamily hr hG
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (g := taylorOnPolynomials b τ) (isUnit_taylorOnPolynomials τ hr hG hτ0)

theorem extendedTaylorRingHom_evalFamily (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) : extendedTaylorRingHom τ hr hG hτ0 (evalFamily b p) = taylorOnPolynomials b τ p := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinFamily hr hG
  exact IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (isUnit_taylorOnPolynomials τ hr hG hτ0) p

theorem extendedTaylorRingHom_inclusion (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f : L) : extendedTaylorRingHom τ hr hG hτ0 (inclusion b f) = PowerSeries.map (inclusion b) (τ f) := by
  have : inclusion b f = evalFamily b (MvPolynomial.C f) := by simp [evalFamily]
  rw [this, extendedTaylorRingHom_evalFamily, taylorOnPolynomials_C]

theorem extendedTaylorRingHom_familyElem (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (i : Fin m) : extendedTaylorRingHom τ hr hG hτ0 (familyElem b i) = PowerSeries.C (familyElem b i) := by
  have : familyElem (L := L) b i = evalFamily b (MvPolynomial.X i) := by simp [evalFamily]
  rw [this, extendedTaylorRingHom_evalFamily, taylorOnPolynomials_X, ← this]

noncomputable def extendedTaylorAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinFamily L b →ₐ[k] PowerSeries (adjoinFamily L b) :=
  { extendedTaylorRingHom τ hr hG hτ0 with
    commutes' := fun c => by
      have : algebraMap k (adjoinFamily L b) c = inclusion b (algebraMap k L c) := by ext; simp
      change extendedTaylorRingHom τ hr hG hτ0 (algebraMap k (adjoinFamily L b) c) = _
      rw [this, extendedTaylorRingHom_inclusion, AlgHom.commutes]
      ext n; simp only [PowerSeries.coeff_map, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs <;> simp }

theorem constantCoeff_extendedTaylorAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinFamily L b) : PowerSeries.constantCoeff (extendedTaylorAlgHom τ hr hG hτ0 x) = x := by
  have : (PowerSeries.constantCoeff).comp (extendedTaylorRingHom τ hr hG hτ0) = RingHom.id _ := by
    apply ringHom_ext_adjoinFamily
    · intro f
      rw [RingHom.comp_apply, extendedTaylorRingHom_inclusion, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl
    · intro i; simp [extendedTaylorRingHom_familyElem]
  exact RingHom.congr_fun this x

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
