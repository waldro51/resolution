import Desingularization.LogResolution.AdditivePolynomials.ApproxLocalizationDatum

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
