module

public import Desingularization.LogResolution.AdditivePolynomials.PerfectSubfieldLift

@[expose] public section

section ApproxTaylorHom

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LocalizationExtension
open Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

structure IsApproxTaylorHom (N K' : Subfield P) (C : Subring P) (φ₁ : P → PowerSeries P) (ε : ℝ) : Prop where
  lt : ε < 1
  nn : 0 ≤ ε
  one : ∀ y ∈ C, ‖y‖ ≤ 1 → IsRestrictedSeriesLE N 1 (φ₁ y) ∧ PowerSeries.coeff 0 (φ₁ y) = y
  add : ∀ y ∈ C, ∀ y' ∈ C, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 → IsRestrictedSeriesLE N ε (φ₁ (y + y') - φ₁ y - φ₁ y')
  mul : ∀ y ∈ C, ∀ y' ∈ C, ‖y‖ ≤ 1 → ‖y'‖ ≤ 1 → IsRestrictedSeriesLE N ε (φ₁ (y * y') - φ₁ y * φ₁ y')
  cst : ∀ c ∈ K', ‖c‖ ≤ 1 → IsRestrictedSeriesLE N ε (φ₁ c - PowerSeries.C c)
  KC : K'.toSubring ≤ C
  CN : C ≤ N.toSubring
  nrm : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ

variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ}

lemma isRestrictedSeriesLE_apply_max_norm (h : IsApproxTaylorHom N K' C φ₁ ε) {w : P} (hw : w ∈ C) (hw1 : ‖w‖ ≤ 1) :
    IsRestrictedSeriesLE N (max ε ‖w‖) (φ₁ w) := by
  by_cases h0 : w = 0
  · subst h0
    have := h.cst 0 K'.zero_mem (by simp)
    simp only [map_zero, sub_zero] at this
    exact isRestrictedSeriesLE_of_le this (le_max_left _ _)
  obtain ⟨c, hcK, hcn⟩ := h.nrm ‖w‖ (norm_nonneg _)
  have hcC : c ∈ C := h.KC hcK
  have hcN : c ∈ N := h.CN hcC
  set w' := w * c⁻¹ with hw'
  have hw'C : w' ∈ C := C.mul_mem hw (h.KC (K'.inv_mem hcK))
  have hw'1 : ‖w'‖ = 1 := by
    rw [hw', norm_mul, norm_inv, hcn, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hc0 : c ≠ 0 := by
    intro hc; rw [hc, norm_zero] at hcn; exact h0 (norm_eq_zero.1 hcn.symm)
  have hww : w = c * w' := by rw [hw']; field_simp
  have hc1 : ‖c‖ ≤ 1 := hcn ▸ hw1
  have e1 := h.mul c hcC w' hw'C hc1 hw'1.le
  have e2 := isRestrictedSeriesLE_mul (h.cst c hcK hc1) (h.one w' hw'C hw'1.le).1 h.nn zero_le_one
  have e3 := isRestrictedSeriesLE_mul (isRestrictedSeriesLE_C (N := N) hcN le_rfl (norm_nonneg c)) (h.one w' hw'C hw'1.le).1
    (norm_nonneg _) zero_le_one
  have hsum : φ₁ w = (φ₁ (c * w') - φ₁ c * φ₁ w') + (φ₁ c - PowerSeries.C c) * φ₁ w'
      + PowerSeries.C c * φ₁ w' := by rw [← hww]; ring
  rw [hsum]
  refine isRestrictedSeriesLE_add (isRestrictedSeriesLE_add (isRestrictedSeriesLE_of_le e1 (le_max_left _ _)) (isRestrictedSeriesLE_of_le e2 (by simp))) (isRestrictedSeriesLE_of_le e3 ?_)
  rw [mul_one, hcn]; exact le_max_right _ _

lemma isRestrictedSeriesLE_map_mul_pow_sub (h : IsApproxTaylorHom N K' C φ₁ ε) {x f : P} (hx : x ∈ C) (hx1 : ‖x‖ ≤ 1) (hf : f ∈ C)
    (hf1 : ‖f‖ ≤ 1) (n : ℕ) : IsRestrictedSeriesLE N ε (φ₁ (x * f ^ n) - φ₁ x * φ₁ f ^ n) := by
  induction n with
  | zero => simpa using isRestrictedSeriesLE_zero (N := N) h.nn
  | succ n ih =>
    have hxf : x * f ^ n ∈ C := C.mul_mem hx (C.pow_mem hf n)
    have hxf1 : ‖x * f ^ n‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ hx1 (by positivity) (pow_le_one₀ (norm_nonneg _) hf1)
    have e1 := h.mul _ hxf f hf hxf1 hf1
    have e2 := isRestrictedSeriesLE_mul ih (h.one f hf hf1).1 h.nn zero_le_one
    rw [mul_one] at e2
    have hsplit : φ₁ (x * f ^ (n + 1)) - φ₁ x * φ₁ f ^ (n + 1) =
        (φ₁ (x * f ^ n * f) - φ₁ (x * f ^ n) * φ₁ f)
          + (φ₁ (x * f ^ n) - φ₁ x * φ₁ f ^ n) * φ₁ f := by
      rw [pow_succ, ← mul_assoc]; ring
    rw [hsplit]
    exact isRestrictedSeriesLE_add e1 e2

end Desingularization.LogResolution.AnalyticFrames.LocalizationExtension

end ApproxTaylorHom

section FractionApproximation

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LocalizationExtension
open Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ}

def IsFracApprox (C : Subring P) (f : P) (E : ℝ) (y x : P) (e : ℕ) : Prop := x ∈ C ∧ ‖y - x / f ^ e‖ ≤ E

noncomputable def extendToLocalization (C : Subring P) (φ₁ : P → PowerSeries P) (f : P) (E : ℝ) (y : P) :
    PowerSeries P := by
  classical
  exact if h : ∃ x e, IsFracApprox C f E y x e then φ₁ h.choose * (φ₁ f)⁻¹ ^ h.choose_spec.choose else 0

lemma norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_div_pow_eq_norm_of_norm_eq_one {f : P} (hf1 : ‖f‖ = 1) (x : P) (e : ℕ) : ‖x / f ^ e‖ = ‖x‖ := by
  rw [norm_div, norm_pow, hf1, one_pow, div_one]

lemma norm_le_one_of_isFracApprox {f : P} (hf1 : ‖f‖ = 1) {E : ℝ} (hE : E ≤ 1) {y x : P} {e : ℕ}
    (ha : IsFracApprox C f E y x e) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [← norm_div_pow_eq_norm_of_norm_eq_one hf1 x e]
  have : x / f ^ e = y - (y - x / f ^ e) := by ring
  rw [this]
  exact (norm_sub_le_max _ _).trans (max_le hy (ha.2.trans hE))

lemma apply_mul_inv_eq_one (h : IsApproxTaylorHom N K' C φ₁ ε) {f : P} (hfC : f ∈ C) (hf1 : ‖f‖ = 1) :
    φ₁ f * (φ₁ f)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, (h.one f hfC hf1.le).2]
  intro h0; rw [h0, norm_zero] at hf1; exact zero_ne_one hf1

lemma apply_pow_mul_inv_pow_eq_one (h : IsApproxTaylorHom N K' C φ₁ ε) {f : P} (hfC : f ∈ C) (hf1 : ‖f‖ = 1) (n : ℕ) :
    φ₁ f ^ n * (φ₁ f)⁻¹ ^ n = 1 := by
  rw [← mul_pow, apply_mul_inv_eq_one h hfC hf1, one_pow]

lemma isRestrictedSeriesLE_sub_of_isFracApprox (h : IsApproxTaylorHom N K' C φ₁ ε) {f : P} (hfC : f ∈ C) (hf1 : ‖f‖ = 1)
    (hG : IsRestrictedSeriesLE N 1 (φ₁ f)⁻¹) {E : ℝ} (hE : ε ≤ E) (hE1 : E ≤ 1) {y x x' : P} {e e' : ℕ}
    (ha : IsFracApprox C f E y x e) (ha' : IsFracApprox C f E y x' e') (hy : ‖y‖ ≤ 1) :
    IsRestrictedSeriesLE N E (φ₁ x * (φ₁ f)⁻¹ ^ e - φ₁ x' * (φ₁ f)⁻¹ ^ e') := by
  have hx1 := norm_le_one_of_isFracApprox hf1 hE1 ha hy
  have hx1' := norm_le_one_of_isFracApprox hf1 hE1 ha' hy
  have hf0 : f ≠ 0 := by intro h0; rw [h0, norm_zero] at hf1; exact zero_ne_one hf1
  set w₁ := x * f ^ e' with hw₁
  set w₂ := x' * f ^ e with hw₂
  have hw₁C : w₁ ∈ C := C.mul_mem ha.1 (C.pow_mem hfC _)
  have hw₂C : w₂ ∈ C := C.mul_mem ha'.1 (C.pow_mem hfC _)
  have hw₂1 : ‖w₂‖ ≤ 1 := by rw [hw₂, norm_mul, norm_pow, hf1, one_pow, mul_one]; exact hx1'
  have hdiff : w₁ - w₂ = ((y - x' / f ^ e') - (y - x / f ^ e)) * (f ^ e * f ^ e') := by
    rw [hw₁, hw₂]; field_simp; ring
  have hdn : ‖w₁ - w₂‖ ≤ E := by
    rw [hdiff, norm_mul, norm_mul, norm_pow, norm_pow, hf1, one_pow, one_pow, mul_one, mul_one]
    exact (norm_sub_le_max _ _).trans (max_le ha'.2 ha.2)
  have hdC : w₁ - w₂ ∈ C := C.sub_mem hw₁C hw₂C
  have e1 := isRestrictedSeriesLE_map_mul_pow_sub h ha.1 hx1 hfC hf1.le e'
  have e2 := isRestrictedSeriesLE_map_mul_pow_sub h ha'.1 hx1' hfC hf1.le e
  have e3 := h.add w₂ hw₂C (w₁ - w₂) hdC hw₂1 (hdn.trans hE1)
  have e4 := isRestrictedSeriesLE_apply_max_norm h hdC (hdn.trans hE1)
  rw [add_sub_cancel] at e3
  have hsum : IsRestrictedSeriesLE N E ((-(φ₁ w₁ - φ₁ x * φ₁ f ^ e') + (φ₁ w₂ - φ₁ x' * φ₁ f ^ e)
      + ((φ₁ w₁ - φ₁ w₂ - φ₁ (w₁ - w₂)) + φ₁ (w₁ - w₂)))) :=
    isRestrictedSeriesLE_add (isRestrictedSeriesLE_add (isRestrictedSeriesLE_neg (isRestrictedSeriesLE_of_le e1 hE)) (isRestrictedSeriesLE_of_le e2 hE))
      (isRestrictedSeriesLE_add (isRestrictedSeriesLE_of_le e3 hE) (isRestrictedSeriesLE_of_le e4 (max_le hE hdn)))
  have key := isRestrictedSeriesLE_mul hsum (isRestrictedSeriesLE_pow hG (e + e')) (le_trans h.nn hE) zero_le_one
  rw [mul_one] at key
  have h1 := apply_pow_mul_inv_pow_eq_one h hfC hf1 e'
  have h2 := apply_pow_mul_inv_pow_eq_one h hfC hf1 e
  convert key using 1
  linear_combination (-(φ₁ x * (φ₁ f)⁻¹ ^ e)) * h1 + (φ₁ x' * (φ₁ f)⁻¹ ^ e') * h2

end Desingularization.LogResolution.AnalyticFrames.LocalizationExtension

end FractionApproximation

section ApproxLocalizationDatum

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LocalizationExtension
open Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ} {f : P} {E : ℝ}

structure IsApproxLocalizationDatum (N K' : Subfield P) (C : Subring P) (φ₁ : P → PowerSeries P) (ε : ℝ) (f : P) (E : ℝ) :
    Prop where
  ph : IsApproxTaylorHom N K' C φ₁ ε
  fC : f ∈ C
  f1 : ‖f‖ = 1
  G : IsRestrictedSeriesLE N 1 (φ₁ f)⁻¹
  hE : ε ≤ E
  hE1 : E < 1
  hE0 : 0 < E

lemma isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox (h : IsApproxLocalizationDatum N K' C φ₁ ε f E) {y x : P} {e : ℕ} (ha : IsFracApprox C f E y x e) (hy : ‖y‖ ≤ 1) :
    IsRestrictedSeriesLE N E (extendToLocalization C φ₁ f E y - φ₁ x * (φ₁ f)⁻¹ ^ e) := by
  have hex : ∃ x e, IsFracApprox C f E y x e := ⟨x, e, ha⟩
  rw [extendToLocalization, dif_pos hex]
  exact isRestrictedSeriesLE_sub_of_isFracApprox h.ph h.fC h.f1 h.G h.hE h.hE1.le hex.choose_spec.choose_spec ha hy

lemma exists_isFracApprox (h : IsApproxLocalizationDatum N K' C φ₁ ε f E) {y : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) : ∃ x e, IsFracApprox C f E y x e := by
  obtain ⟨b, ⟨x, e, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hA E h.hE0
  exact ⟨x, e, x.2, by rw [dist_eq_norm] at hd; exact hd.le⟩

lemma isRestrictedSeriesLE_one_and_coeff_zero_extendToLocalization (h : IsApproxLocalizationDatum N K' C φ₁ ε f E) {y : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) :
    IsRestrictedSeriesLE N 1 (extendToLocalization C φ₁ f E y) ∧ ‖PowerSeries.coeff 0 (extendToLocalization C φ₁ f E y) - y‖ ≤ E := by
  obtain ⟨x, e, ha⟩ := exists_isFracApprox h hA
  have k := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha hy
  have hx1 := norm_le_one_of_isFracApprox h.f1 h.hE1.le ha hy
  have ht := isRestrictedSeriesLE_mul (h.ph.one x ha.1 hx1).1 (isRestrictedSeriesLE_pow h.G e) zero_le_one zero_le_one
  rw [mul_one] at ht
  have hs : extendToLocalization C φ₁ f E y = (extendToLocalization C φ₁ f E y - φ₁ x * (φ₁ f)⁻¹ ^ e) + φ₁ x * (φ₁ f)⁻¹ ^ e := by ring
  refine ⟨hs ▸ isRestrictedSeriesLE_add (isRestrictedSeriesLE_of_le k h.hE1.le) ht, ?_⟩
  have hc0 : PowerSeries.coeff 0 (φ₁ x * (φ₁ f)⁻¹ ^ e) = x / f ^ e := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (h.ph.one x ha.1 hx1).2, (h.ph.one f h.fC h.f1.le).2, inv_pow, div_eq_mul_inv]
  have : PowerSeries.coeff 0 (extendToLocalization C φ₁ f E y) - y =
      PowerSeries.coeff 0 (extendToLocalization C φ₁ f E y - φ₁ x * (φ₁ f)⁻¹ ^ e) - (y - x / f ^ e) := by
    rw [map_sub, hc0]; ring
  rw [this]
  exact (norm_sub_le_max _ _).trans (max_le ((k.1 0).2) ha.2)

lemma isRestrictedSeriesLE_extendToLocalization_sub_of_mem (h : IsApproxLocalizationDatum N K' C φ₁ ε f E) {y : P} (hy : y ∈ C) (hy1 : ‖y‖ ≤ 1) :
    IsRestrictedSeriesLE N E (extendToLocalization C φ₁ f E y - φ₁ y) := by
  have ha : IsFracApprox C f E y y 0 := ⟨hy, by simpa using h.hE0.le⟩
  simpa using isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha hy1

end Desingularization.LogResolution.AnalyticFrames.LocalizationExtension

end ApproxLocalizationDatum

section ExtendToLocalization

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LocalizationExtension
open Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ} {f : P} {E : ℝ}

lemma isRestrictedSeriesLE_extendToLocalization_add (h : IsApproxLocalizationDatum N K' C φ₁ ε f E) {y y' : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e})
    (hA' : y' ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    IsRestrictedSeriesLE N E (extendToLocalization C φ₁ f E (y + y') - extendToLocalization C φ₁ f E y - extendToLocalization C φ₁ f E y') := by
  obtain ⟨x, e, ha⟩ := exists_isFracApprox h hA
  obtain ⟨x', e', ha'⟩ := exists_isFracApprox h hA'
  have hf0 : f ≠ 0 := by
    intro h0
    have := h.f1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hx1 := norm_le_one_of_isFracApprox h.f1 h.hE1.le ha hy
  have hx1' := norm_le_one_of_isFracApprox h.f1 h.hE1.le ha' hy'
  have hw₁C : x * f ^ e' ∈ C := C.mul_mem ha.1 (C.pow_mem h.fC _)
  have hw₂C : x' * f ^ e ∈ C := C.mul_mem ha'.1 (C.pow_mem h.fC _)
  have hw₁ : ‖x * f ^ e'‖ ≤ 1 := by
    rw [norm_mul, norm_pow, h.f1, one_pow, mul_one]
    exact hx1
  have hw₂ : ‖x' * f ^ e‖ ≤ 1 := by
    rw [norm_mul, norm_pow, h.f1, one_pow, mul_one]
    exact hx1'
  have hX : (x * f ^ e' + x' * f ^ e) / f ^ (e + e') = x / f ^ e + x' / f ^ e' := by
    field_simp
    ring
  have ha3 : IsFracApprox C f E (y + y') (x * f ^ e' + x' * f ^ e) (e + e') := by
    refine ⟨C.add_mem hw₁C hw₂C, ?_⟩
    rw [hX, show y + y' - (x / f ^ e + x' / f ^ e') = (y - x / f ^ e) + (y' - x' / f ^ e') by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 ha'.2)
  have hyy : ‖y + y'‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hy')
  have k1 := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha3 hyy
  have k2 := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha hy
  have k3 := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha' hy'
  have B0 := h.ph.add _ hw₁C _ hw₂C hw₁ hw₂
  have B1 := isRestrictedSeriesLE_map_mul_pow_sub h.ph ha.1 hx1 h.fC h.f1.le e'
  have B2 := isRestrictedSeriesLE_map_mul_pow_sub h.ph ha'.1 hx1' h.fC h.f1.le e
  have m1 := isRestrictedSeriesLE_mul (isRestrictedSeriesLE_add (isRestrictedSeriesLE_add (isRestrictedSeriesLE_of_le B0 h.hE) (isRestrictedSeriesLE_of_le B1 h.hE)) (isRestrictedSeriesLE_of_le B2 h.hE))
      (isRestrictedSeriesLE_pow h.G (e + e')) (h.ph.nn.trans h.hE) zero_le_one
  rw [mul_one] at m1
  have hS := isRestrictedSeriesLE_add (isRestrictedSeriesLE_sub (isRestrictedSeriesLE_sub k1 k2) k3) m1
  have h1 := apply_pow_mul_inv_pow_eq_one h.ph h.fC h.f1 e'
  have h2 := apply_pow_mul_inv_pow_eq_one h.ph h.fC h.f1 e
  convert hS using 1
  linear_combination (φ₁ x * (φ₁ f)⁻¹ ^ e) * h1 + (φ₁ x' * (φ₁ f)⁻¹ ^ e') * h2

lemma isRestrictedSeriesLE_extendToLocalization_mul (h : IsApproxLocalizationDatum N K' C φ₁ ε f E) {y y' : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e})
    (hA' : y' ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    IsRestrictedSeriesLE N E (extendToLocalization C φ₁ f E (y * y') - extendToLocalization C φ₁ f E y * extendToLocalization C φ₁ f E y') := by
  obtain ⟨x, e, ha⟩ := exists_isFracApprox h hA
  obtain ⟨x', e', ha'⟩ := exists_isFracApprox h hA'
  have hx1 := norm_le_one_of_isFracApprox h.f1 h.hE1.le ha hy
  have hx1' := norm_le_one_of_isFracApprox h.f1 h.hE1.le ha' hy'
  have hX : x * x' / f ^ (e + e') = x / f ^ e * (x' / f ^ e') := by
    rw [pow_add, mul_div_mul_comm]
  have hu' : ‖x' / f ^ e'‖ ≤ 1 := by
    rw [norm_div_pow_eq_norm_of_norm_eq_one h.f1]
    exact hx1'
  have ha3 : IsFracApprox C f E (y * y') (x * x') (e + e') := by
    refine ⟨C.mul_mem ha.1 ha'.1, ?_⟩
    rw [hX, show y * y' - x / f ^ e * (x' / f ^ e') =
      y * (y' - x' / f ^ e') + (y - x / f ^ e) * (x' / f ^ e') by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_mul hy ha'.2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    · exact (mul_le_mul ha.2 hu' (norm_nonneg _) (h.hE0.le)).trans (by rw [mul_one])
  have hyy : ‖y * y'‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hy (norm_nonneg _) hy'
  have k1 := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha3 hyy
  have k2 := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha hy
  have k3 := isRestrictedSeriesLE_extendToLocalization_sub_of_isFracApprox h ha' hy'
  have M := h.ph.mul x ha.1 x' ha'.1 hx1 hx1'
  have ht := isRestrictedSeriesLE_mul (h.ph.one x ha.1 hx1).1 (isRestrictedSeriesLE_pow h.G e) zero_le_one zero_le_one
  rw [mul_one] at ht
  have m1 := isRestrictedSeriesLE_mul (isRestrictedSeriesLE_of_le M h.hE) (isRestrictedSeriesLE_pow h.G (e + e')) (h.ph.nn.trans h.hE) zero_le_one
  have m2 := isRestrictedSeriesLE_mul k2 (isRestrictedSeriesLE_one_and_coeff_zero_extendToLocalization h hA' hy').1 h.hE0.le zero_le_one
  have m3 := isRestrictedSeriesLE_mul ht k3 zero_le_one h.hE0.le
  rw [mul_one] at m1 m2
  rw [one_mul] at m3
  have hS := isRestrictedSeriesLE_sub (isRestrictedSeriesLE_sub (isRestrictedSeriesLE_add k1 m1) m2) m3
  convert hS using 1
  ring

end Desingularization.LogResolution.AnalyticFrames.LocalizationExtension

end ExtendToLocalization

section PowerSeriesLift

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AnalyticFrames.LocalizationExtension

theorem existsPowerSeriesLift_of_existsTeichmullerLift {p : ℕ} [Fact p.Prime] (hT : ExistsTeichmullerLift.{u} p) (hP : ExistsApproximateLift.{u}) (hL : HasOrthonormalPBasisOfLocalization.{u} p) :
    ExistsPowerSeriesLift.{u} p := by
  intro P _ _ _ _ P₀ K' N C r a j u D hScal hP₀K hK hN hCN hopb haff hga
  have hKnrm : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ := fun ρ hρ => by
    obtain ⟨x, hx, hn⟩ := hScal.2 ρ hρ
    exact ⟨x, hP₀K hx, hn⟩
  obtain ⟨φ₁, ε, hε1, hε0, h1, h2, h3⟩ := hP P K' N C r a D hK hN hKnrm hCN haff hga
  obtain ⟨f, A, s, z, hf1, hfD, hA, hzC, hpb⟩ := hL P P₀ K' C r a j u D hScal hP₀K hK hopb haff hga
  have hKC : K'.toSubring ≤ C := haff.2.2.1
  have ph : IsApproxTaylorHom N K' C φ₁ ε :=
    { lt := hε1, nn := hε0
      one := fun y hy hy1 => ⟨(h1 ⟨y, hy⟩ hy1).1, (h1 ⟨y, hy⟩ hy1).2.1⟩
      add := fun y hy y' hy' hy1 hy1' => (h2 y hy y' hy' hy1 hy1').1
      mul := fun y hy y' hy' hy1 hy1' => (h2 y hy y' hy' hy1 hy1').2
      cst := h3, KC := hKC, CN := hCN, nrm := hKnrm }
  set E : ℝ := max ε (1 / 2) with hEdef
  have hE1 : E < 1 := max_lt hε1 (by norm_num)
  have hE0 : 0 < E := lt_max_of_lt_right (by norm_num)
  have hlt : ∀ m, 0 < m → ‖PowerSeries.coeff m (φ₁ f)‖ < 1 := fun m hm => by
    have := (h1 f hf1.le).2.2 m
    rw [show PowerSeries.coeff m (φ₁ f) = (PowerSeries.coeff m (φ₁ f) - D m f) + D m f by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt this (hfD m hm))
  have hG : IsRestrictedSeriesLE N 1 (φ₁ f)⁻¹ :=
    isRestrictedSeriesLE_inv (h1 f hf1.le).1 (by rw [(h1 f hf1.le).2.1, hf1]) hlt
  have hx : IsApproxLocalizationDatum N K' C φ₁ ε (f : P) E :=
    { ph := ph, fC := f.2, f1 := hf1, G := hG, hE := le_max_left _ _, hE1 := hE1, hE0 := hE0 }
  have hmem : ∀ y, y ∈ A ↔ y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e} :=
    fun y => by rw [← SetLike.mem_coe, hA]
  have hCA : C ≤ A := fun y hy => (hmem y).2 (subset_closure ⟨⟨y, hy⟩, 0, by simp⟩)
  have hP₀A : P₀.toSubring ≤ A := fun y hy => hCA (hKC (hP₀K hy))
  have hAN : A ≤ N.toSubring := fun y hy => by
    have hsub : {y | ∃ (x : C) (e : ℕ), y = x / (f : P) ^ e} ⊆ (N : Set P) := by
      rintro _ ⟨x, e, rfl⟩
      exact N.div_mem (hCN x.2) (N.pow_mem (hCN f.2) e)
    exact closure_minimal hsub hN ((hmem y).1 hy)
  obtain ⟨φ, hφ1, hφ2⟩ := hT P P₀ N A s z (fun i => φ₁ (z i)) (extendToLocalization C φ₁ f E) E hScal hP₀A hAN hN hpb
    hE1 hE0.le (fun y hy hy1 => isRestrictedSeriesLE_one_and_coeff_zero_extendToLocalization hx ((hmem y).1 hy) hy1)
    (fun y hy y' hy' hy1 hy1' =>
      ⟨isRestrictedSeriesLE_extendToLocalization_add hx ((hmem y).1 hy) ((hmem y').1 hy') hy1 hy1',
        isRestrictedSeriesLE_extendToLocalization_mul hx ((hmem y).1 hy) ((hmem y').1 hy') hy1 hy1'⟩)
    (fun c hc hc1 => by
      have e1 := isRestrictedSeriesLE_extendToLocalization_sub_of_mem hx (hKC (hP₀K hc)) hc1
      have e2 := isRestrictedSeriesLE_of_le (h3 c (hP₀K hc) hc1) (le_max_left ε (1 / 2))
      rw [show extendToLocalization C φ₁ f E c - PowerSeries.C c = (extendToLocalization C φ₁ f E c - φ₁ c) + (φ₁ c - PowerSeries.C c)
        by ring]
      exact isRestrictedSeriesLE_add e1 e2)
    (fun i => by
      have hz1 := (hpb.1 i).2
      exact ⟨(h1 ⟨z i, hzC i⟩ hz1).1, (h1 ⟨z i, hzC i⟩ hz1).2.1, by
        simpa using isRestrictedSeriesLE_extendToLocalization_sub_of_mem hx (hzC i) hz1⟩)
  have hφ0 : ∀ y : A, PowerSeries.coeff 0 (φ y) = y := fun y => (hφ1 y).2
  refine ⟨φ.comp (Subring.inclusion hCA), fun y => hφ1 _, fun y hy m => ?_, E, hE1, ?_⟩
  · have e1 := hφ2 (Subring.inclusion hCA y) hy
    have e2 := isRestrictedSeriesLE_extendToLocalization_sub_of_mem hx y.2 hy
    have e3 := (h1 y hy).2.2 m
    change ‖PowerSeries.coeff m (φ (Subring.inclusion hCA y)) - D m y‖ < 1
    rw [show PowerSeries.coeff m (φ (Subring.inclusion hCA y)) - D m y =
      PowerSeries.coeff m (φ (Subring.inclusion hCA y) - extendToLocalization C φ₁ f E y)
        + PowerSeries.coeff m (extendToLocalization C φ₁ f E y - φ₁ y) + (PowerSeries.coeff m (φ₁ y) - D m y) by
      simp only [map_sub]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ e3)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((e1.1 m).2.trans_lt hE1)
      ((e2.1 m).2.trans_lt hE1))
  · have unit : ∀ y : C, (y : P) ∈ K' → ‖(y : P)‖ ≤ 1 → ∀ m, 0 < m →
        ‖PowerSeries.coeff m (φ (Subring.inclusion hCA y))‖ ≤ E := by
      intro y hyK hy m hm
      have e1 := hφ2 (Subring.inclusion hCA y) hy
      have e2 := isRestrictedSeriesLE_extendToLocalization_sub_of_mem hx y.2 hy
      have e3 := isRestrictedSeriesLE_of_le (h3 y hyK hy) (le_max_left ε (1 / 2))
      have hs : PowerSeries.coeff m (φ (Subring.inclusion hCA y)) =
          PowerSeries.coeff m (φ (Subring.inclusion hCA y) - extendToLocalization C φ₁ f E y)
          + PowerSeries.coeff m (extendToLocalization C φ₁ f E y - φ₁ y)
          + PowerSeries.coeff m (φ₁ y - PowerSeries.C (y : P)) := by
        simp only [map_sub, PowerSeries.coeff_C, if_neg hm.ne']
        change _ = _ - _ + (_ - _) + (_ - 0); ring
      rw [hs]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e1.1 m).2 (e2.1 m).2)) (e3.1 m).2)
    intro y hyK m hm
    change ‖PowerSeries.coeff m (φ (Subring.inclusion hCA y))‖ ≤ E * ‖(y : P)‖
    by_cases hy0 : (y : P) = 0
    · have : y = 0 := Subtype.ext hy0
      subst this
      simp
    obtain ⟨c, hc, hcn⟩ := hScal.2 ‖(y : P)‖ (norm_nonneg _)
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hcn
      exact hy0 (norm_eq_zero.1 hcn.symm)
    have hcK : c ∈ K' := hP₀K hc
    have hy'K : (y : P) * c⁻¹ ∈ K' := K'.mul_mem hyK (K'.inv_mem hcK)
    have hy'1 : ‖(y : P) * c⁻¹‖ = 1 := by
      rw [norm_mul, norm_inv, hcn, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0)]
    have hsplit : Subring.inclusion hCA y =
        (⟨c, hP₀A hc⟩ : A) * Subring.inclusion hCA ⟨(y : P) * c⁻¹, hKC hy'K⟩ := by
      apply Subtype.ext
      change (y : P) = c * ((y : P) * c⁻¹)
      field_simp
    rw [hsplit, map_mul, map_eq_C_of_mem_perfectSubfield hScal.1 hP₀A φ hφ0 c hc, PowerSeries.coeff_C_mul, norm_mul, hcn,
      mul_comm E]
    exact mul_le_mul_of_nonneg_left (unit ⟨_, hKC hy'K⟩ hy'K hy'1.le m hm) (norm_nonneg _)

end Desingularization.LogResolution.AnalyticFrames

end PowerSeriesLift
