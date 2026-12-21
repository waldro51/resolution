import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.UnitBall

section ScaledCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

def toFieldElem (f : C.R) : L := ⟨f, mem_of_mem_centerRing C f.2⟩

theorem toFieldElem_add (f g : C.R) : toFieldElem C (f + g) = toFieldElem C f + toFieldElem C g := rfl
theorem toFieldElem_mul (f g : C.R) : toFieldElem C (f * g) = toFieldElem C f * toFieldElem C g := rfl
theorem toFieldElem_zero : toFieldElem C 0 = 0 := rfl
theorem toFieldElem_algebraMap (r : k) : toFieldElem C (algebraMap k C.R r) = algebraMap k L r := rfl

noncomputable def scaledCoeff (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) (e : ℕ) (f : C.R) : C.R :=
  ⟨(z : Ω) ^ e * A.coeff e (toFieldElem C f), hα.1 (toFieldElem C f) f.2 e⟩

variable (hα : ScaledCoeffsMemCenterRing A C (z : Ω))

theorem coe_scaledCoeff (e : ℕ) (f : C.R) : (scaledCoeff A C z hα e f : Ω) = (z : Ω) ^ e * A.coeff e (toFieldElem C f) := rfl

theorem scaledCoeff_zero_eq_self (f : C.R) : scaledCoeff A C z hα 0 f = f := by
  apply Subtype.ext
  rw [coe_scaledCoeff, coeff_zero_eq_self, pow_zero, one_mul]
  rfl

theorem scaledCoeff_add (e : ℕ) (f g : C.R) :
    scaledCoeff A C z hα e (f + g) = scaledCoeff A C z hα e f + scaledCoeff A C z hα e g := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_scaledCoeff, coe_scaledCoeff, coe_scaledCoeff, toFieldElem_add, coeff_add, mul_add]

theorem scaledCoeff_algebraMap (e : ℕ) (r : k) :
    scaledCoeff A C z hα e (algebraMap k C.R r) = if e = 0 then algebraMap k C.R r else 0 := by
  apply Subtype.ext
  rw [coe_scaledCoeff, toFieldElem_algebraMap, coeff_algebraMap]
  split_ifs with h
  · subst h
    simp
  · simp

theorem scaledCoeff_mul (e : ℕ) (f g : C.R) : scaledCoeff A C z hα e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, scaledCoeff A C z hα p.1 f * scaledCoeff A C z hα p.2 g := by
  apply Subtype.ext
  rw [coe_scaledCoeff, toFieldElem_mul, coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coe_scaledCoeff, coe_scaledCoeff, ← hp, pow_add]
  ring

theorem scaledCoeff_apply_zero (e : ℕ) : scaledCoeff A C z hα e 0 = 0 := by
  have h := scaledCoeff_add A C z hα e 0 0
  rw [add_zero] at h
  simpa using h

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ScaledCoefficients

section TranslationEvaluation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) {π : C.R →ₐ[k] Ω} {c : Ω}

noncomputable def translateEval (f : C.R) : Ω := ∑' e, π (scaledCoeff A C z hα e f) * c ^ e

theorem summable_scaledCoeff_mul_pow (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : Summable (fun e => π (scaledCoeff A C z hα e f) * c ^ e) :=
  summable_mul_pow_of_norm_le_one _ (fun _ => norm_apply_le_one_of_isInUnitBall C hπ _) hc

theorem translateEval_eq_of_scaledCoeff_eq_zero (f : C.R) (h : ∀ e, e ≠ 0 → scaledCoeff A C z hα e f = 0) :
    translateEval A C z hα (π := π) (c := c) f = π f := by
  unfold translateEval
  rw [tsum_eq_single 0 (fun e he => by rw [h e he, map_zero, zero_mul]), scaledCoeff_zero_eq_self, pow_zero, mul_one]

noncomputable def translateAlgHom (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) : C.R →ₐ[k] Ω where
  toFun := translateEval A C z hα (π := π) (c := c)
  map_one' := by
    have h1 := translateEval_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) 1 (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e 1
      rw [map_one, if_neg he] at this; exact this)
    rw [h1, map_one]
  map_mul' := fun f g => by
    simp only [translateEval]
    rw [tsum_mul_tsum_eq_tsum_antidiagonal _ _ (fun e => norm_apply_le_one_of_isInUnitBall C hπ _) (fun e => norm_apply_le_one_of_isInUnitBall C hπ _) hc]
    congr 1; ext e; rw [scaledCoeff_mul, map_sum]; simp only [map_mul]
  map_zero' := by
    have h1 := translateEval_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) 0 (fun e _ => scaledCoeff_apply_zero A C z hα e)
    rw [h1, map_zero]
  map_add' := fun f g => by
    simp only [translateEval]
    rw [← (summable_scaledCoeff_mul_pow A C z hα hπ hc f).tsum_add (summable_scaledCoeff_mul_pow A C z hα hπ hc g)]
    congr 1; ext e; rw [scaledCoeff_add, map_add, add_mul]
  commutes' := fun r => by
    have h1 := translateEval_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) (algebraMap k C.R r) (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e r
      rw [if_neg he] at this; exact this)
    show translateEval A C z hα (π := π) (c := c) (algebraMap k C.R r) = _
    rw [h1, AlgHom.commutes]

theorem translateAlgHom_apply (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : translateAlgHom A C z hα hπ hc f = translateEval A C z hα (π := π) (c := c) f := rfl

theorem translateEval_sub_eq_tsum (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : translateEval A C z hα (π := π) (c := c) f - π f =
    ∑' e, π (scaledCoeff A C z hα (e + 1) f) * c ^ (e + 1) := by
  unfold translateEval
  rw [(summable_scaledCoeff_mul_pow A C z hα hπ hc f).tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one]
  ring

theorem norm_translateEval_sub_le (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : ‖translateEval A C z hα (π := π) (c := c) f - π f‖ ≤ ‖c‖ := by
  rw [translateEval_sub_eq_tsum A C z hα hπ hc]
  exact norm_tsum_tail_le (fun e => π (scaledCoeff A C z hα e f)) (fun e => norm_apply_le_one_of_isInUnitBall C hπ _) hc

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end TranslationEvaluation

section FlowTranslate

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) {π : C.R →ₐ[k] Ω} {c : Ω}

theorem isInUnitBall_translateAlgHom (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) :
    IsInUnitBall C.R C.x (translateAlgHom A C z hα hπ hc) := by
  obtain ⟨θ, hθ1, hθ⟩ := hπ.1
  refine ⟨⟨max ‖c‖ θ, max_lt hc hθ1, fun f => ?_⟩, fun i f hf => ?_⟩
  · rw [translateAlgHom_apply]
    have h1 := norm_translateEval_sub_le A C z hα hπ hc f
    have h2 : ‖π f - f‖ ≤ θ := hθ f
    have hsplit : translateEval A C z hα (π := π) (c := c) f - f
        = (translateEval A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [hsplit]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max h1 h2)
  · obtain ⟨hx1, hx2⟩ := norm_sub_lt_and_norm_eq_of_monomialCoords C hπ i f hf
    have hpos : 0 < ‖(f : Ω)‖ := lt_of_le_of_lt (norm_nonneg _) hx1
    have hf0 : (f : Ω) ≠ 0 := norm_pos_iff.1 hpos
    rw [translateAlgHom_apply, ← hf]
    let t : ℕ → C.R := fun e => ⟨(z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i, hα.2 i (toFieldElem C f) hf e⟩
    have ht : ∀ e, scaledCoeff A C z hα e f = f * t e := by
      intro e
      apply Subtype.ext
      rw [coe_scaledCoeff, Subalgebra.coe_mul]
      show _ = (f : Ω) * ((z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i)
      rw [← hf, mul_div_cancel₀ _ hf0]
    have hsum : translateEval A C z hα (π := π) (c := c) f - π f
        = π f * ∑' e, π (t (e + 1)) * c ^ (e + 1) := by
      rw [translateEval_sub_eq_tsum A C z hα hπ hc, ← tsum_mul_left]
      congr 1
      ext e
      rw [ht, map_mul]
      ring
    have h1 : ‖translateEval A C z hα (π := π) (c := c) f - π f‖ < ‖(f : Ω)‖ := by
      rw [hsum, norm_mul, hx2]
      have htail := norm_tsum_tail_le (fun e => π (t e)) (fun e => norm_apply_le_one_of_isInUnitBall C hπ _) hc
      calc ‖(f : Ω)‖ * ‖∑' e, π (t (e + 1)) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * ‖c‖ := by gcongr
        _ < ‖(f : Ω)‖ * 1 := by gcongr
        _ = ‖(f : Ω)‖ := mul_one _
    have hsplit : translateEval A C z hα (π := π) (c := c) f - f
        = (translateEval A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 hx1)

theorem isFlowTranslate_translateAlgHom (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z π (translateAlgHom A C z hα hπ hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toFieldElem C f = g := Subtype.ext hg.symm
    rw [translateAlgHom_apply]
    refine translateEval_eq_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_eq_C A e g hτ, if_neg he, mul_zero]
    rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toFieldElem C f' = f := Subtype.ext hff'.symm
    have hz : ∀ e, scaledCoeff A C z hα e f' = z ^ e * co e := by
      intro e
      apply Subtype.ext
      rw [coe_scaledCoeff, hfL]
      push_cast
      rfl
    have heq : (fun e => π (co e) * (π z * c) ^ e) = fun e => π (scaledCoeff A C z hα e f') * c ^ e := by
      ext e
      rw [hz, map_mul, map_pow]
      ring
    rw [heq, translateAlgHom_apply]
    exact (summable_scaledCoeff_mul_pow A C z hα hπ hc f').hasSum

theorem exists_isFlowTranslate_of_scaledCoeffsMemCenterRing (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) :
    ScaledCoeffsMemCenterRing A C (z : Ω) → ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' :=
  fun hα _ hπ _ hc =>
    ⟨translateAlgHom A C z hα hπ hc, isInUnitBall_translateAlgHom A C z hα hπ hc, isFlowTranslate_translateAlgHom A C z hα hπ hc Z hZ hSg⟩

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end FlowTranslate

section Convolution

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable (R : Subalgebra k Ω)

def convolution (s t : ℕ → Ω) (e : ℕ) : Ω := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p.1 * t p.2

theorem convolution_eq (s t : ℕ → Ω) (e : ℕ) : convolution s t e = ∑ i ∈ Finset.range (e + 1), s i * t (e - i) := by
  unfold convolution
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ e |>.trans rfl

theorem convolution_mem {s t : ℕ → Ω} (hs : ∀ e, s e ∈ R) (ht : ∀ e, t e ∈ R) (e : ℕ) : convolution s t e ∈ R :=
  Subalgebra.sum_mem _ (fun _ _ => Subalgebra.mul_mem _ (hs _) (ht _))

theorem norm_convolution_lt_one {s t : ℕ → Ω} (hs : ∀ e, ‖s e‖ ≤ 1) (ht : ∀ e, ‖t e‖ ≤ 1) (hs' : ∀ e, 0 < e → ‖s e‖ < 1)
    (ht' : ∀ e, 0 < e → ‖t e‖ < 1) (e : ℕ) (he : 0 < e) : ‖convolution s t e‖ < 1 := by
  unfold convolution
  obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, e), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal e).Nonempty) (fun p => s p.1 * t p.2)
  refine lt_of_le_of_lt hle ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · have h2 : 0 < p.2 := by omega
    calc ‖s p.1‖ * ‖t p.2‖ ≤ 1 * ‖t p.2‖ := by gcongr; exact hs _
      _ < 1 := by rw [one_mul]; exact ht' _ h2
  · calc ‖s p.1‖ * ‖t p.2‖ ≤ ‖s p.1‖ * 1 := by gcongr; exact ht _
      _ < 1 := by rw [mul_one]; exact hs' _ h1

theorem mem_of_convolution_eq_single {s t : ℕ → Ω} (hs0 : s 0 = 1) (hs : ∀ e, s e ∈ R)
    (hst : ∀ e, convolution s t e = if e = 0 then 1 else 0) : ∀ e, t e ∈ R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h := hst e
    rw [convolution_eq, Finset.sum_range_succ', hs0, one_mul, Nat.sub_zero] at h
    have : t e = (if e = 0 then 1 else 0) - ∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1)) := by
      rw [← h]; ring
    rw [this]
    refine Subalgebra.sub_mem _ (by split_ifs <;> simp) ?_
    refine Subalgebra.sum_mem _ (fun i hi => Subalgebra.mul_mem _ (hs _) (ih _ ?_))
    rw [Finset.mem_range] at hi; omega

theorem norm_lt_one_of_convolution_eq_single {s t : ℕ → Ω} (hs0 : s 0 = 1) (_hs : ∀ e, ‖s e‖ ≤ 1) (hs' : ∀ e, 0 < e → ‖s e‖ < 1)
    (hst : ∀ e, convolution s t e = if e = 0 then 1 else 0) : ∀ e, ‖t e‖ ≤ 1 ∧ (0 < e → ‖t e‖ < 1) := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h := hst e
    rw [convolution_eq, Finset.sum_range_succ', hs0, one_mul, Nat.sub_zero] at h
    have : t e = (if e = 0 then 1 else 0) - ∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1)) := by
      rw [← h]; ring
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp at this; rw [this]; simp
    have hsum : ‖∑ i ∈ Finset.range e, s (i + 1) * t (e - (i + 1))‖ < 1 := by
      obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (⟨0, by simp [he]⟩ : (Finset.range e).Nonempty) (fun i => s (i + 1) * t (e - (i + 1)))
      refine lt_of_le_of_lt hle ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      calc ‖s (i + 1)‖ * ‖t (e - (i + 1))‖ ≤ ‖s (i + 1)‖ * 1 := by gcongr; exact (ih _ (by omega)).1
        _ < 1 := by rw [mul_one]; exact hs' _ (Nat.succ_pos i)
    rw [this, if_neg (by omega), zero_sub, norm_neg]
    exact ⟨hsum.le, fun _ => hsum⟩

end

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end Convolution

section NormalizedCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω)

noncomputable def normalizedCoeff (g : L) (e : ℕ) : Ω := z ^ e * A.coeff e g / (g : Ω)

theorem normalizedCoeff_apply_zero (g : L) (hg : (g : Ω) ≠ 0) : normalizedCoeff A z g 0 = 1 := by
  simp [normalizedCoeff, coeff_zero_eq_self, hg]

theorem normalizedCoeff_mul (g h : L) (hg : (g : Ω) ≠ 0) (hh : (h : Ω) ≠ 0) (e : ℕ) :
    normalizedCoeff A z (g * h) e = convolution (normalizedCoeff A z g) (normalizedCoeff A z h) e := by
  unfold normalizedCoeff convolution
  rw [coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add, IntermediateField.coe_mul]
  field_simp

theorem normalizedCoeff_one (e : ℕ) : normalizedCoeff A z 1 e = if e = 0 then 1 else 0 := by
  have h := coeff_algebraMap A e (1 : k)
  rw [map_one, map_one] at h
  unfold normalizedCoeff
  rw [h]
  split_ifs with he
  · subst he; simp
  · simp

theorem convolution_normalizedCoeff_inv (g : L) (hg : (g : Ω) ≠ 0) (e : ℕ) :
    convolution (normalizedCoeff A z g) (normalizedCoeff A z g⁻¹) e = if e = 0 then 1 else 0 := by
  have hg' : (g : L) ≠ 0 := fun h => hg (by rw [h]; rfl)
  have hi : ((g⁻¹ : L) : Ω) ≠ 0 := by rw [IntermediateField.coe_inv]; exact inv_ne_zero hg
  rw [← normalizedCoeff_mul A z g g⁻¹ hg hi, mul_inv_cancel₀ hg', normalizedCoeff_one]

section
variable (C : ValuationChart (normValuation Ω) L)

def HasNormalizedCoeffsInChart (g : L) : Prop := (g : Ω) ≠ 0 ∧ ∀ e, normalizedCoeff A z g e ∈ C.R

theorem HasNormalizedCoeffsInChart.mul {g h : L} (hg : HasNormalizedCoeffsInChart A z C g) (hh : HasNormalizedCoeffsInChart A z C h) : HasNormalizedCoeffsInChart A z C (g * h) := by
  refine ⟨by rw [IntermediateField.coe_mul]; exact mul_ne_zero hg.1 hh.1, fun e => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1 hh.1]
  exact convolution_mem C.R hg.2 hh.2 e

theorem HasNormalizedCoeffsInChart.inv {g : L} (hg : HasNormalizedCoeffsInChart A z C g) : HasNormalizedCoeffsInChart A z C g⁻¹ := by
  refine ⟨by rw [IntermediateField.coe_inv]; exact inv_ne_zero hg.1, ?_⟩
  exact mem_of_convolution_eq_single C.R (normalizedCoeff_apply_zero A z g hg.1) hg.2 (convolution_normalizedCoeff_inv A z g hg.1)

theorem HasNormalizedCoeffsInChart.one : HasNormalizedCoeffsInChart A z C 1 := by
  refine ⟨by simp, fun e => ?_⟩
  rw [normalizedCoeff_one]; split_ifs <;> simp

theorem HasNormalizedCoeffsInChart.pow {g : L} (hg : HasNormalizedCoeffsInChart A z C g) (n : ℕ) : HasNormalizedCoeffsInChart A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact HasNormalizedCoeffsInChart.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem HasNormalizedCoeffsInChart.zpow {g : L} (hg : HasNormalizedCoeffsInChart A z C g) (n : ℤ) : HasNormalizedCoeffsInChart A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]; exact hg.pow A z C n
  · rw [zpow_negSucc]; exact (hg.pow A z C _).inv A z C

theorem HasNormalizedCoeffsInChart.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, HasNormalizedCoeffsInChart A z C (F i)) :
    HasNormalizedCoeffsInChart A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasNormalizedCoeffsInChart.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end NormalizedCoefficients

section MonomialNormalizedCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω)

theorem hasNormalizedCoeffsInChart_of_isMonomial (hα : ScaledCoeffsMemCenterRing A C z) (g : L) (hg : C.IsMonomial (g : Ω)) : HasNormalizedCoeffsInChart A z C g := by
  obtain ⟨e, he, hw, a, hga⟩ := hg
  let eL : L := ⟨e, mem_of_mem_centerRing C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hgL : g = eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at hw; exact zero_ne_one hw
  have hE : HasNormalizedCoeffsInChart A z C eL := by
    refine ⟨he0, fun n => ?_⟩
    have h1 : z ^ n * A.coeff n eL ∈ C.R := hα.1 eL he n
    have h2 : e⁻¹ ∈ C.R := by
      refine (ValuationChart.isMonomial_of_valuation_eq_one C he hw).inv.mem_centerRing_of_valuation_eq_one ?_
      rw [map_inv₀, hw, inv_one]
    show z ^ n * A.coeff n eL / e ∈ C.R
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ h1 h2
  have hX : ∀ i, HasNormalizedCoeffsInChart A z C (xL i) := fun i => ⟨C.valIndep.1 i, fun n => hα.2 i (xL i) rfl n⟩
  rw [hgL]
  exact hE.mul A z C (HasNormalizedCoeffsInChart.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

theorem norm_apply_eq_of_isMonomial {π : C.R →ₐ[k] Ω} (hπ : IsInUnitBall C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, hw, a, hga⟩ := hf
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hkey : (f : Ω) * ∏ i, C.x i ^ neg i = e * ∏ i, C.x i ^ pos i := by
    rw [hga, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]; omega
  have hkeyR : f * ∏ i, X i ^ neg i = E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow] at hπk
  have hXn : ∀ i, ‖π (X i)‖ = ‖C.x i‖ := fun i => (norm_sub_lt_and_norm_eq_of_monomialCoords C hπ i (X i) rfl).2
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hπE : ‖π E‖ = 1 := by
    have h1 : ‖π E - E‖ < 1 := norm_sub_lt_one_of_isInUnitBall hπ E
    have : π E = (π E - E) + E := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact ne_of_lt h1)]
    rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact max_eq_right h1.le
  have n1 := congrArg norm hπk
  have n2 := congrArg norm hkey
  simp only [norm_mul, norm_prod, norm_pow, hXn, hπE, hE1] at n1 n2
  have hP : ∏ i, ‖C.x i‖ ^ neg i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 i)))
  exact mul_right_cancel₀ hP (n1.trans n2.symm)

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end MonomialNormalizedCoefficients
