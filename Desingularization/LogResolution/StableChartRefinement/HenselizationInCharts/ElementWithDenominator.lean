module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SmallNormalizedCoefficients

@[expose] public section

section DecayingCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω) (C : ValuationChart (normValuation Ω) L)

theorem tendsToZero_pow_mul_coeff (hα : ScaledCoeffsMemCenterRing A C z) (hβ : ¬ ExistsScaledCoeffNormOne A C z) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominators A₀) (hz1 : ‖z‖ < 1)
    (f : L) (hf : (f : Ω) ∈ C.R) : TendsToZero (fun e => z ^ e * A.coeff e f) := by
  obtain ⟨b0, hbA, hbM, hfb⟩ := hDen.2 f hf
  let bL : L := ⟨b0, mem_of_mem_centerRing C (hDen.1 hbA)⟩
  have hbM' : C.IsMonomial (bL : Ω) := hbM
  have hb0 : (bL : Ω) ≠ 0 := hbM.ne_zero
  have hbSg : (bL : Ω) ∈ A.Sg := hA₀ hbA
  have hnSg : ((f * bL : L) : Ω) ∈ A.Sg := by rw [IntermediateField.coe_mul]; exact hA₀ hfb
  have hbpos : 0 < ‖(bL : Ω)‖ := norm_pos_iff.2 hb0
  let ν : ℕ → Ω := fun e => z ^ e * A.coeff e (f * bL) / bL
  have hν : ∀ e, ‖ν e‖ ≤ ‖(bL : Ω)‖⁻¹ * ‖z‖ ^ e := by
    intro e
    simp only [ν, norm_div, norm_mul, norm_pow]
    have : ‖A.coeff e (f * bL)‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hSg (A.Sg_co _ e hnSg))
    rw [div_eq_inv_mul]
    gcongr
    calc ‖z‖ ^ e * ‖A.coeff e (f * bL)‖ ≤ ‖z‖ ^ e * 1 := by gcongr
      _ = ‖z‖ ^ e := mul_one _
  have hδ : ∀ e, ‖normalizedCoeff A z bL e‖ ≤ ‖(bL : Ω)‖⁻¹ * ‖z‖ ^ e := by
    intro e
    simp only [normalizedCoeff, norm_div, norm_mul, norm_pow]
    have : ‖A.coeff e bL‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hSg (A.Sg_co _ e hbSg))
    rw [div_eq_inv_mul]
    gcongr
    calc ‖z‖ ^ e * ‖A.coeff e bL‖ ≤ ‖z‖ ^ e * 1 := by gcongr
      _ = ‖z‖ ^ e := mul_one _
  have hgood := hasSmallNormalizedCoeffs_of_isMonomial A z C hα hβ bL hbM'
  have hδnull := tendsToZero_of_norm_le_geometric _ _ _ (norm_nonneg z) hz1 hδ
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_norm_le_lt_one_of_tendsToZero _ hδnull hgood.2
  obtain ⟨ht1, htnull⟩ := norm_le_one_and_tendsToZero_of_convolution_inverse (normalizedCoeff_apply_zero A z bL hb0) θ hθ0 hθ1 hθ hδnull (convolution_normalizedCoeff_inv A z bL hb0)
  have hid : (fun e => z ^ e * A.coeff e f) = convolution ν (normalizedCoeff A z bL⁻¹) := by
    ext e
    have hf' : f = (f * bL) * bL⁻¹ := by
      have : (bL : L) ≠ 0 := fun h => hb0 (by rw [h]; rfl)
      field_simp
    conv_lhs => rw [hf', coeff_mul, Finset.mul_sum]
    unfold convolution
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [ν, normalizedCoeff, IntermediateField.coe_inv]
    rw [← hp, pow_add]
    field_simp
  rw [hid]
  exact tendsToZero_convolution _ 1 (inv_nonneg.2 hbpos.le) zero_le_one
    (fun e => (hν e).trans (by
      calc ‖(bL : Ω)‖⁻¹ * ‖z‖ ^ e ≤ ‖(bL : Ω)‖⁻¹ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hz1.le
        _ = ‖(bL : Ω)‖⁻¹ := mul_one _)) ht1 (tendsToZero_of_norm_le_geometric _ _ _ (norm_nonneg z) hz1 hν) htnull

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end DecayingCoefficients

section IdentityTranslation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem nonarchimedeanRing : NonarchimedeanRing Ω := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩

theorem summable_mul_pow_of_tendsToZero (s : ℕ → Ω) (hs : TendsToZero s) (c : Ω) (hc : ‖c‖ ≤ 1) :
    Summable (fun e => s e * c ^ e) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 2) (by positivity)
  refine ⟨N, fun e he => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
  calc ‖s e‖ * ‖c‖ ^ e ≤ ‖s e‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hc
    _ ≤ ε / 2 := by rw [mul_one]; exact hN e he
    _ < ε := by linarith

theorem tsum_mul_tsum_of_tendsToZero (s t : ℕ → Ω) (hs : TendsToZero s) (ht : TendsToZero t) (c : Ω) (hc : ‖c‖ ≤ 1) :
    (∑' e, s e * c ^ e) * (∑' e, t e * c ^ e) =
      ∑' e, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p.1 * t p.2) * c ^ e := by
  have := nonarchimedeanRing (Ω := Ω)
  have hf := summable_mul_pow_of_tendsToZero s hs c hc
  have hg := summable_mul_pow_of_tendsToZero t ht c hc
  have hfg := hf.mul_of_nonarchimedean hg
  have h := hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg
  rw [h]
  congr 1; ext e
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) {c : Ω}

noncomputable def translateIdentityEval (f : C.R) : Ω := ∑' e, (scaledCoeff A C z hα e f : Ω) * c ^ e

theorem translateIdentityEval_eq_self_of_scaledCoeff_eq_zero (f : C.R) (h : ∀ e, e ≠ 0 → scaledCoeff A C z hα e f = 0) :
    translateIdentityEval A C z hα (c := c) f = f := by
  unfold translateIdentityEval
  rw [tsum_eq_single 0 (fun e he => by rw [h e he, Subalgebra.coe_zero, zero_mul]), scaledCoeff_zero_eq_self, pow_zero, mul_one]

noncomputable def translateIdentityAlgHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1) :
    C.R →ₐ[k] Ω where
  toFun := translateIdentityEval A C z hα (c := c)
  map_one' := by
    have h1 := translateIdentityEval_eq_self_of_scaledCoeff_eq_zero A C z hα (c := c) 1 (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e 1
      rw [map_one, if_neg he] at this; exact this)
    rw [h1]; rfl
  map_mul' := fun f g => by
    simp only [translateIdentityEval]
    rw [tsum_mul_tsum_of_tendsToZero _ _ (hnull f) (hnull g) c hc]
    congr 1; ext e; rw [scaledCoeff_mul]; push_cast; rfl
  map_zero' := by
    have h1 := translateIdentityEval_eq_self_of_scaledCoeff_eq_zero A C z hα (c := c) 0 (fun e _ => scaledCoeff_apply_zero A C z hα e)
    rw [h1]; rfl
  map_add' := fun f g => by
    simp only [translateIdentityEval]
    rw [← (summable_mul_pow_of_tendsToZero _ (hnull f) c hc).tsum_add (summable_mul_pow_of_tendsToZero _ (hnull g) c hc)]
    congr 1; ext e; rw [scaledCoeff_add, Subalgebra.coe_add, add_mul]
  commutes' := fun r => by
    have h1 := translateIdentityEval_eq_self_of_scaledCoeff_eq_zero A C z hα (c := c) (algebraMap k C.R r) (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e r
      rw [if_neg he] at this; exact this)
    show translateIdentityEval A C z hα (c := c) (algebraMap k C.R r) = _
    rw [h1]; rfl

theorem translateIdentityAlgHom_apply (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1) (f : C.R) :
    translateIdentityAlgHom A C z hα hnull hc f = translateIdentityEval A C z hα (c := c) f := rfl

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end IdentityTranslation

section IdentityFlowTranslate

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FormalFlows

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

namespace RingAlphaBetaBallCriterion

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) {c : Ω}

theorem isInUnitBall_translateIdentityAlgHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ = 1)
    (hβ : ¬ ExistsScaledCoeffNormOne A C (z : Ω)) (hU : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.UniformlyCloseOfGroundClose k Ω (normValuation Ω)) (κ : Subfield Ω) (hG : C.IsCenterOfFiniteType κ)
    (hκ : ∀ y ∈ κ, y ∈ A.Sg) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz1 : ‖(z : Ω)‖ < 1) :
    IsInUnitBall C.R C.x (translateIdentityAlgHom A C z hα hnull hc.le) := by
  have hlink : ∀ f : C.R, (f : Ω) ∈ κ → ‖translateIdentityAlgHom A C z hα hnull hc.le f - f‖ ≤ ‖(z : Ω)‖ := by
    intro f hf
    rw [translateIdentityAlgHom_apply]
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold translateIdentityEval
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one, add_sub_cancel_left]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun e => ?_)
    rw [norm_mul, norm_pow, hc, one_pow, mul_one, coe_scaledCoeff, norm_mul, norm_pow, pow_succ]
    have h1 : ‖A.coeff (e + 1) (toFieldElem C f)‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hSg (A.Sg_co _ _ (hκ _ hf)))
    have h2 : ‖(z : Ω)‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1.le
    calc ‖(z : Ω)‖ ^ e * ‖(z : Ω)‖ * ‖A.coeff (e + 1) (toFieldElem C f)‖ ≤ 1 * ‖(z : Ω)‖ * 1 := by gcongr
      _ = ‖(z : Ω)‖ := by ring
  have key : (∀ f : C.R, ‖translateIdentityAlgHom A C z hα hnull hc.le f - f‖ < 1) →
      ∃ θ : ℝ, θ < 1 ∧ ∀ f : C.R, ‖translateIdentityAlgHom A C z hα hnull hc.le f - f‖ ≤ θ := by
    intro hp
    obtain ⟨θ, hθ1, hθ⟩ := hU κ L C hG Ω (normValuation Ω) C.R.val (translateIdentityAlgHom A C z hα hnull hc.le)
      (fun f => ⟨C.valuation_le_one f.2, fun h => h⟩) (fun f => (normValuation_lt_one_iff _).2 (hp f))
      ⟨‖(z : Ω)‖₊, by exact_mod_cast hz1, fun f hf => by
        have := hlink f hf
        exact_mod_cast this⟩
    exact ⟨θ, by exact_mod_cast hθ1, fun f => by have := hθ f; exact_mod_cast this⟩
  refine ⟨key (fun f => ?_), fun i f hf => ?_⟩
  · rw [translateIdentityAlgHom_apply]
    have hlt : ∀ e, 0 < e → ‖(scaledCoeff A C z hα e f : Ω)‖ < 1 := fun e he =>
      lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (scaledCoeff A C z hα e f).2)
        (fun h => hβ ⟨toFieldElem C f, e, he, Or.inl ⟨f.2, h⟩⟩)
    obtain ⟨B, -, hB1, hB⟩ := exists_norm_le_lt_one_of_tendsToZero _ (hnull f) hlt
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold translateIdentityEval
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one, add_sub_cancel_left]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (le_trans (norm_nonneg _) (hB 1 one_pos)) (fun e => ?_)) hB1
    rw [norm_mul, norm_pow, hc, one_pow, mul_one]
    exact hB _ (Nat.succ_pos e)
  · rw [translateIdentityAlgHom_apply, ← hf]
    have hx0 : (f : Ω) ≠ 0 := by rw [hf]; exact C.valIndep.1 i
    have hxpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hx0
    let q : ℕ → Ω := fun e => (scaledCoeff A C z hα e f : Ω) / f
    have hq : ∀ e, (scaledCoeff A C z hα e f : Ω) = f * q e := fun e => by
      simp only [q]; field_simp
    have hqnull : TendsToZero q := by
      intro ε hε
      obtain ⟨N, hN⟩ := hnull f (ε * ‖(f : Ω)‖) (mul_pos hε hxpos)
      refine ⟨N, fun e he => ?_⟩
      simp only [q, norm_div]
      rw [div_le_iff₀ hxpos]
      exact hN e he
    have hqlt : ∀ e, 0 < e → ‖q e‖ < 1 := fun e he => by
      have hmem : (z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i ∈ C.R := hα.2 i (toFieldElem C f) hf e
      have heq : q e = (z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i := by simp only [q, coe_scaledCoeff, hf]
      rw [heq]
      exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C hmem) (fun h => hβ ⟨toFieldElem C f, e, he, Or.inr ⟨i, hf, h⟩⟩)
    obtain ⟨B, -, hB1, hB⟩ := exists_norm_le_lt_one_of_tendsToZero _ hqnull hqlt
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold translateIdentityEval
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one, add_sub_cancel_left]
    have hsplit : (∑' e, (scaledCoeff A C z hα (e + 1) f : Ω) * c ^ (e + 1)) =
        f * ∑' e, q (e + 1) * c ^ (e + 1) := by
      rw [← tsum_mul_left]; congr 1; ext e; rw [hq]; ring
    rw [hsplit, norm_mul]
    have hle : ‖∑' e, q (e + 1) * c ^ (e + 1)‖ ≤ B :=
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_trans (norm_nonneg _) (hB 1 one_pos))
        (fun e => by rw [norm_mul, norm_pow, hc, one_pow, mul_one]; exact hB _ (Nat.succ_pos e))
    calc ‖(f : Ω)‖ * ‖∑' e, q (e + 1) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * B := by gcongr
      _ < ‖(f : Ω)‖ * 1 := by gcongr
      _ = ‖(f : Ω)‖ := mul_one _

theorem isFlowTranslate_translateIdentityAlgHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1)
    (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z C.R.val (translateIdentityAlgHom A C z hα hnull hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toFieldElem C f = g := Subtype.ext hg.symm
    rw [translateIdentityAlgHom_apply]
    refine translateIdentityEval_eq_self_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_eq_C A e g hτ, if_neg he, mul_zero]
    rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toFieldElem C f' = f := Subtype.ext hff'.symm
    have heq : (fun e => C.R.val (co e) * (C.R.val z * c) ^ e) =
        fun e => (scaledCoeff A C z hα e f' : Ω) * c ^ e := by
      ext e; rw [coe_scaledCoeff, hfL]; simp only [Subalgebra.coe_val, co]; ring
    rw [heq, translateIdentityAlgHom_apply]
    exact (summable_mul_pow_of_tendsToZero _ (hnull f') c hc).hasSum

end RingAlphaBetaBallCriterion

end Desingularization.LogResolution.FormalFlows

end IdentityFlowTranslate

section UnitNormScaledCoefficient

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem exists_norm_eq_one_norm_sub_eq_one [IsAlgClosed Ω] (S : Finset Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) :
    ∃ c : Ω, ‖c‖ = 1 ∧ ∀ s ∈ S, ‖c - s‖ = 1 := by
  classical
  let T : Finset Ω := insert 0 S
  have hT : ∀ s ∈ T, ‖s‖ ≤ 1 := fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | h
    · simp
    · exact hS s h
  have hmon : (∏ s ∈ T, (Polynomial.X - Polynomial.C s)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)
  have hdeg : (∏ s ∈ T, (Polynomial.X - Polynomial.C s) : Polynomial Ω).natDegree = T.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)]; simp
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  have hd : (∏ s ∈ T, (Polynomial.X - Polynomial.C s) - Polynomial.C (1 : Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_sub_C (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hpos),
      Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast hpos.ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hd
  have hprod : ∏ s ∈ T, ‖c - s‖ = 1 := by
    have : ∏ s ∈ T, (c - s) = 1 := by
      have h := hc.eq_zero
      simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.1 h
    rw [← norm_prod, this, norm_one]
  have hc1 : ‖c‖ ≤ 1 := by
    by_contra h
    push Not at h
    have hall : ∀ s ∈ T, ‖c - s‖ = ‖c‖ := fun s hs => by
      rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact (lt_of_le_of_lt (hT s hs) h).ne'), norm_neg]
      exact max_eq_left ((hT s hs).trans h.le)
    rw [Finset.prod_congr rfl hall, Finset.prod_const] at hprod
    exact absurd hprod (one_lt_pow₀ h hpos.ne').ne'
  have hle : ∀ s ∈ T, ‖c - s‖ ≤ 1 := fun s hs => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc1 (by rw [norm_neg]; exact hT s hs))
  have heq : ∀ s ∈ T, ‖c - s‖ = 1 := fun s hs => by
    by_contra hne
    have hlt : ‖c - s‖ < 1 := lt_of_le_of_ne (hle s hs) hne
    rw [← Finset.mul_prod_erase T _ hs] at hprod
    have h2 : ∏ x ∈ T.erase s, ‖c - x‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun x hx => hle x (Finset.mem_of_mem_erase hx))
    have : ‖c - s‖ * ∏ x ∈ T.erase s, ‖c - x‖ < 1 :=
      mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hlt h2
    exact absurd hprod this.ne
  exact ⟨c, by simpa using heq 0 (Finset.mem_insert_self _ _), fun s hs => heq s (Finset.mem_insert_of_mem hs)⟩

variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem existsScaledCoeffNormOne_of_exists_finset [IsAlgClosed Ω] (hU : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.UniformlyCloseOfGroundClose k Ω (normValuation Ω)) (κ : Subfield Ω) (hG : C.IsCenterOfFiniteType κ)
    (hκ : ∀ y ∈ κ, y ∈ A.Sg) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz1 : ‖(z : Ω)‖ < 1) (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominators A₀)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hα : ScaledCoeffsMemCenterRing A C (z : Ω))
    (hS : ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') :
    ExistsScaledCoeffNormOne A C (z : Ω) := by
  by_contra hβ
  obtain ⟨S, hS1, hSb⟩ := hS
  obtain ⟨c, hc, hcS⟩ := exists_norm_eq_one_norm_sub_eq_one S hS1
  have hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω)) := fun f =>
    tendsToZero_pow_mul_coeff A (z : Ω) C hα hβ hSg A₀ hA₀ hDen hz1 (toFieldElem C f) f.2
  exact hSb C.R.val (isInUnitBall_val C) c hc hcS
    ⟨translateIdentityAlgHom A C z hα hnull hc.le, isInUnitBall_translateIdentityAlgHom A C z hα hnull hc hβ hU κ hG hκ hSg hz1, isFlowTranslate_translateIdentityAlgHom A C z hα hnull hc.le Z hZ hSg⟩

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end UnitNormScaledCoefficient

section UnitNormSeries

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem exists_norm_eq_one_norm_tsum_eq_one [IsAlgClosed Ω] (β : ℕ → Ω) (N : ℕ) (θ : ℝ)
    (hθ : θ < 1) (hβ1 : ∀ e, ‖β e‖ ≤ 1) (hβN : ∀ e, N < e → ‖β e‖ ≤ θ) (e₀ : ℕ) (he₀ : e₀ ≤ N)
    (hβe : ‖β e₀‖ = 1) (hs : ∀ γ : Ω, ‖γ‖ = 1 → Summable (fun e => β e * γ ^ e)) :
    ∃ γ : Ω, ‖γ‖ = 1 ∧ ‖∑' e, β e * γ ^ e‖ = 1 := by
  classical
  let G : Polynomial Ω := ∑ e ∈ Finset.range (N + 1), Polynomial.C (β e) * X ^ e
  have hGc : ∀ i, G.coeff i = if i < N + 1 then β i else 0 := by
    intro i
    simp only [G]
    rw [finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  obtain ⟨γ, hγ, hγS⟩ := exists_norm_eq_one_norm_sub_eq_one ((G.roots.toFinset).filter (fun ρ => ‖ρ‖ ≤ 1))
    (fun s hs => (Finset.mem_filter.1 hs).2)
  refine ⟨γ, hγ, ?_⟩
  have hG1 : ‖G.eval γ‖ = 1 := by
    refine norm_eval_eq_one_of_roots G (fun i => ?_) e₀ ?_ γ hγ
      (fun ρ hρ h1 => hγS ρ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hρ, h1⟩))
    · rw [hGc]
      split_ifs
      · exact hβ1 i
      · simp
    · rw [hGc, if_pos (by omega)]
      exact hβe
  let f2 : ℕ → Ω := fun e => if e < N + 1 then β e * γ ^ e else 0
  have hf2s : Summable f2 := summable_of_ne_finset_zero (s := Finset.range (N + 1))
    (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])
  have hGe : G.eval γ = ∑' e, f2 e := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))
      (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])]
    simp only [G, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl (fun e he => by simp only [f2, if_pos (Finset.mem_range.1 he)])
  have hdiff : ‖∑' e, β e * γ ^ e - G.eval γ‖ ≤ max θ 0 := by
    rw [hGe, ← (hs γ hγ).tsum_sub hf2s]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_right _ _) (fun e => ?_)
    simp only [f2]
    split_ifs with he
    · rw [sub_self, norm_zero]
      exact le_max_right _ _
    · rw [sub_zero, norm_mul, norm_pow, hγ, one_pow, mul_one]
      exact le_max_of_le_left (hβN e (by omega))
  have hlt : ‖∑' e, β e * γ ^ e - G.eval γ‖ < 1 := lt_of_le_of_lt hdiff (max_lt hθ zero_lt_one)
  have hsplit : ∑' e, β e * γ ^ e = G.eval γ + (∑' e, β e * γ ^ e - G.eval γ) := by ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [hG1]; exact (ne_of_lt hlt).symm), hG1]
  exact max_eq_left hlt.le

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end UnitNormSeries

section CoefficientNormBound

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem norm_coeff_le_of_norm_tsum_le [IsAlgClosed Ω] (z : Ω) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (a : ℕ → Ω) (K : ℝ) (ha : ∀ e, ‖a e‖ ≤ K * ‖z‖ ^ e) (D : ℝ) (hD : 0 ≤ D)
    (hF : ∀ c : Ω, ‖c‖ < 1 → ‖∑' e, a e * c ^ e‖ ≤ D) (e₀ : ℕ) : ‖a e₀‖ ≤ D := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hV0 : 0 < ‖a e₀‖ := lt_of_le_of_lt hD hlt
  set q := D / ‖a e₀‖ with hq
  have hq0 : 0 ≤ q := div_nonneg hD hV0.le
  have hq1 : q < 1 := by rw [hq, div_lt_one hV0]; exact hlt
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (pow_pos hzpos e₀) hq1
  set m := m₀ + 1
  have hm : q ^ m < ‖z‖ ^ e₀ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hq0 hq1.le (by omega)) hm₀
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.succ_pos m₀)
  set ρ := ‖t‖ with hρ
  have hρm : ρ ^ m = ‖z‖ := by rw [hρ, ← norm_pow, ht]
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := m) h
    rw [hρm] at this
    linarith
  have hρe : q < ρ ^ e₀ := by
    by_contra h
    rw [not_lt] at h
    have h1 : (ρ ^ e₀) ^ m ≤ q ^ m := pow_le_pow_left₀ (pow_nonneg hρ0 _) h m
    rw [← pow_mul, mul_comm, pow_mul, hρm] at h1
    linarith
  set V := ‖a e₀‖ * ρ ^ e₀ with hV
  have hVD : D < V := by
    rw [hV]
    rw [hq, div_lt_iff₀ hV0] at hρe
    linarith
  set K' := |K| + 1
  have hK' : 0 < K' := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (lt_of_le_of_lt hD hVD) hK') hz1
  have hbig : ∀ e, n ≤ e → ‖a e‖ ≤ K' * ‖z‖ ^ n := by
    intro e he
    calc ‖a e‖ ≤ K * ‖z‖ ^ e := ha e
      _ ≤ |K| * ‖z‖ ^ e :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg (norm_nonneg _) _)
      _ ≤ K' * ‖z‖ ^ n :=
          mul_le_mul (by linarith) (pow_le_pow_of_le_one (norm_nonneg _) hz1.le he)
            (pow_nonneg (norm_nonneg _) _) (by linarith)
  have hKV : K' * ‖z‖ ^ n < V := by
    rw [lt_div_iff₀ hK'] at hn
    linarith
  let g : ℕ → ℝ := fun e => ‖a e‖ * ρ ^ e
  set N := max n e₀
  obtain ⟨es, hes, hmax⟩ :=
    Finset.exists_max_image (Finset.range (N + 1)) g ⟨e₀, by simp [N]⟩
  set M := g es with hM
  have hVM : V ≤ M := hmax e₀ (by simp [N])
  have hMpos : 0 < M := lt_of_le_of_lt hD (lt_of_lt_of_le hVD hVM)
  have hg_le : ∀ e, g e ≤ M := by
    intro e
    by_cases he : e < N + 1
    · exact hmax e (Finset.mem_range.2 he)
    · have : g e ≤ K' * ‖z‖ ^ n := by
        calc g e ≤ ‖a e‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
          _ ≤ K' * ‖z‖ ^ n := by rw [mul_one]; exact hbig e (by omega)
      linarith
  set A := a es * t ^ es with hA
  have hAn : ‖A‖ = M := by rw [hA, norm_mul, norm_pow]
  have hA0 : A ≠ 0 := by rw [← norm_ne_zero_iff, hAn]; exact hMpos.ne'
  let β : ℕ → Ω := fun e => a e * t ^ e / A
  have hβn : ∀ e, ‖β e‖ = g e / M := fun e => by
    simp only [β, g, norm_div, norm_mul, norm_pow, hAn, hρ]
  have hβ1 : ∀ e, ‖β e‖ ≤ 1 := fun e => by
    rw [hβn, div_le_one hMpos]; exact hg_le e
  set θ := K' * ‖z‖ ^ n / M
  have hθ : θ < 1 := by rw [div_lt_one hMpos]; linarith
  have hβN : ∀ e, N < e → ‖β e‖ ≤ θ := by
    intro e he
    rw [hβn]
    refine (div_le_div_iff_of_pos_right hMpos).2 ?_
    calc g e ≤ ‖a e‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
      _ ≤ K' * ‖z‖ ^ n := by rw [mul_one]; exact hbig e (by omega)
  have hβbd : ∀ e, ‖β e‖ ≤ (K' / M) * ‖z‖ ^ e := by
    intro e
    rw [hβn, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hMpos]
    calc g e ≤ ‖a e‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1.le) (norm_nonneg _)
      _ ≤ K * ‖z‖ ^ e := by rw [mul_one]; exact ha e
      _ ≤ K' * ‖z‖ ^ e :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self K])
            (pow_nonneg (norm_nonneg _) _)
  obtain ⟨γ, hγ, hγ1⟩ := exists_norm_eq_one_norm_tsum_eq_one β N θ hθ hβ1 hβN es
    (by simpa using Finset.mem_range.1 hes)
    (by rw [hβn, div_self hMpos.ne'])
    (fun γ hγ => summable_mul_pow_of_norm_le_geometric _ _ _ (norm_nonneg _) hz1 hβbd γ hγ.le)
  have hc : ‖t * γ‖ < 1 := by rw [norm_mul, hγ, mul_one]; exact hρ1
  have hsum : ∑' e, a e * (t * γ) ^ e = A * ∑' e, β e * γ ^ e := by
    rw [← tsum_mul_left]
    congr 1
    ext e
    simp only [β]
    field_simp
    ring
  have := hF (t * γ) hc
  rw [hsum, norm_mul, hAn, hγ1, mul_one] at this
  linarith

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end CoefficientNormBound

section LaurentMonomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_eq_sum_mul_of_isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] (g : ℕ → R) :
    ∃ E : ℕ, ∀ e, ∃ r : Fin (E + 1) → R, g e = ∑ j, r j * g j := by
  let J : ℕ →o Ideal R :=
    ⟨fun E => Ideal.span (Set.range (fun j : Fin (E + 1) => g j)), fun E E' h => by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.castLE (by omega) j, rfl⟩⟩
  obtain ⟨E, hE⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance J
  refine ⟨E, fun e => ?_⟩
  have hmem : g e ∈ J (max e E) := Ideal.subset_span ⟨⟨e, by omega⟩, rfl⟩
  rw [← hE (max e E) (le_max_right _ _)] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  exact ⟨r, hr.symm⟩

variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem exists_eq_unit_mul_laurentMonomial_of_isMonomial {d : Ω} (hd : C.IsMonomial d) :
    ∃ (u : Ω) (a : Fin C.r → ℤ), u ∈ C.R ∧ u⁻¹ ∈ C.R ∧ ‖u‖ = 1 ∧ d = u * laurentMonomial C.x a := by
  obtain ⟨u, hu, hw, a, rfl⟩ := hd
  refine ⟨u, a, hu, ?_, ?_, rfl⟩
  · refine (ValuationChart.isMonomial_of_valuation_eq_one C hu hw).inv.mem_centerRing_of_valuation_eq_one ?_
    rw [map_inv₀, hw, inv_one]
  · have : ‖u‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]

theorem laurentMonomial_add (a b : Fin C.r → ℤ) : laurentMonomial C.x (a + b) = laurentMonomial C.x a * laurentMonomial C.x b := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (C.valIndep.1 i)]

theorem laurentMonomial_ne_zero (a : Fin C.r → ℤ) : laurentMonomial C.x a ≠ 0 := by
  unfold laurentMonomial
  exact Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (C.valIndep.1 i))

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end LaurentMonomial

section PowerScaledCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem pow_mul_coeff_mem_centerRing (hSg : (A.Sg : Set Ω) ⊆ C.R) (g : L) (hg : (g : Ω) ∈ A.Sg) (e : ℕ) :
    (z : Ω) ^ e * A.coeff e g ∈ C.R :=
  Subalgebra.mul_mem _ (Subalgebra.pow_mem _ z.2 e) (hSg (A.Sg_co g e hg))

theorem norm_apply_pow_mul_coeff_le [IsAlgClosed Ω] (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (hball : ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π')
    (f : L) (hf : (f : Ω) ∈ C.R) (d : L) (hdM : C.IsMonomial (d : Ω)) (hdR : (d : Ω) ∈ C.R)
    (hnSg : ((f * d : L) : Ω) ∈ A.Sg) (D : ℝ) (hD : 0 ≤ D)
    (hfD : ∀ π', IsInUnitBall C.R C.x π' → ‖π' ⟨f, hf⟩‖ * ‖(d : Ω)‖ ≤ D)
    (π : C.R →ₐ[k] Ω) (hπ : IsInUnitBall C.R C.x π) (e : ℕ) :
    ‖π ⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_centerRing A C z hSg _ hnSg e⟩‖ ≤ D := by
  have hz : ‖π z‖ = ‖(z : Ω)‖ := norm_apply_eq_of_isMonomial C hπ z hzM
  let coR : ℕ → C.R := fun e => ⟨A.coeff e (f * d), hSg (A.Sg_co _ e hnSg)⟩
  have hsplit : ∀ e, (⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_centerRing A C z hSg _ hnSg e⟩ : C.R) = z ^ e * coR e :=
    fun e => Subtype.ext (by simp [coR])
  let a : ℕ → Ω := fun e => π ⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_centerRing A C z hSg _ hnSg e⟩
  have ha : ∀ e, ‖a e‖ ≤ 1 * ‖(z : Ω)‖ ^ e := by
    intro e
    simp only [a]
    rw [hsplit, map_mul, map_pow, norm_mul, norm_pow, hz, one_mul]
    calc ‖(z : Ω)‖ ^ e * ‖π (coR e)‖ ≤ ‖(z : Ω)‖ ^ e * 1 := by
          gcongr; exact norm_apply_le_one_of_isInUnitBall C hπ _
      _ = ‖(z : Ω)‖ ^ e := mul_one _
  refine norm_coeff_le_of_norm_tsum_le (z : Ω) hz0 hz1 a 1 ha D hD (fun c hc => ?_) e
  obtain ⟨π', hπ', hmv⟩ := hball π hπ c hc
  obtain ⟨co, hco, hs⟩ := hmv.2 (f * d) ⟨((f * d : L) : Ω), hSg hnSg⟩ hnSg rfl
  have heq : (fun e => π (co e) * (π z * c) ^ e) = fun e => a e * c ^ e := by
    ext e
    have hce : co e = coR e := Subtype.ext (hco e)
    simp only [a]
    rw [hsplit, hce, map_mul, map_pow, mul_pow]; ring
  rw [heq] at hs
  rw [hs.tsum_eq]
  have hfd : (⟨((f * d : L) : Ω), hSg hnSg⟩ : C.R) = ⟨f, hf⟩ * ⟨d, hdR⟩ :=
    Subtype.ext (by simp)
  rw [hfd, map_mul, norm_mul, norm_apply_eq_of_isMonomial C hπ' ⟨d, hdR⟩ hdM]
  exact hfD π' hπ'

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end PowerScaledCoefficients

section ToricRefinement

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem centerRing_le_of_isToricRefinement {C' : ValuationChart (normValuation Ω) L} (h : IsToricRefinement C C') : C.R ≤ C'.R := h.1.1.1

theorem exists_isToricRefinement_div_laurentMonomial_mem (hN : IsNoetherianRing C.R) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) {ι : Type*} [Fintype ι] (g : ι → ℕ → C.R) (a : ι → Fin C.r → ℤ)
    (hg : ∀ j π, IsInUnitBall C.R C.x π → ∀ e, ‖π (g j e)‖ ≤ ‖laurentMonomial C.x (a j)‖) :
    ∃ C' : ValuationChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (g j e : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
  classical
  choose E r hr using fun j => exists_eq_sum_mul_of_isNoetherianRing (g j)
  let s₂ : Finset (C.R × (Fin C.r → ℤ)) :=
    Finset.univ.biUnion (fun j => (Finset.range (E j + 1)).image (fun e => (g j e, a j)))
  obtain ⟨C', hT, -, hdiv⟩ := hToricMonomializationOnBall L C ∅ s₂ (by simp) (by
    intro p hp π hπ
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
    obtain ⟨j, e, -, rfl⟩ := hp
    exact hg j π hπ e)
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := centerRing_le_of_isToricRefinement C hT
  have hgen : ∀ i : Fin (E j + 1), (g j i : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
    intro i
    refine hdiv (g j i, a j) ?_
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨j, i, Finset.mem_range.2 i.2, rfl⟩
  rw [hr j e]
  push_cast
  rw [Finset.sum_div]
  refine Subalgebra.sum_mem _ (fun i _ => ?_)
  rw [mul_div_assoc]
  exact Subalgebra.mul_mem _ (hle (r j e i).2) (hgen i)

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ToricRefinement

section ElementWithDenominator

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

structure ElementWithDenominator where
  f : L
  hf : (f : Ω) ∈ C.R
  μ : C.R
  hμ : C.IsMonomial (μ : Ω)
  hbd : ∀ π', IsInUnitBall C.R C.x π' → ‖π' ⟨f, hf⟩‖ ≤ ‖(μ : Ω)‖
  d : L
  hdM : C.IsMonomial (d : Ω)
  hdR : (d : Ω) ∈ C.R
  hdSg : (d : Ω) ∈ A.Sg
  hnSg : ((f * d : L) : Ω) ∈ A.Sg

theorem exists_isToricRefinement_scaled_coeff_div_mem_centerRing [IsAlgClosed Ω] (hN : IsNoetherianRing C.R) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) (Z : Set Ω)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (hball : ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π')
    {ι : Type*} [Fintype ι] (D : ι → ElementWithDenominator A C) :
    ∃ C' : ValuationChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (z : Ω) ^ e * A.coeff e (D j).f / (D j).μ ∈ C'.R := by
  classical
  choose ud ad hud hud' hud1 hd using fun j => exists_eq_unit_mul_laurentMonomial_of_isMonomial C (D j).hdM
  choose uμ aμ huμ huμ' huμ1 hμe using fun j => exists_eq_unit_mul_laurentMonomial_of_isMonomial C (D j).hμ
  have hn1 : ∀ j, (((1 : L) * (D j).d : L) : Ω) ∈ A.Sg := fun j => by rw [one_mul]; exact (D j).hdSg
  let g : ι ⊕ ι → ℕ → C.R := fun s e => match s with
    | Sum.inl j => ⟨(z : Ω) ^ e * A.coeff e ((D j).f * (D j).d), pow_mul_coeff_mem_centerRing A C z hSg _ (D j).hnSg e⟩
    | Sum.inr j => ⟨(z : Ω) ^ e * A.coeff e ((1 : L) * (D j).d), pow_mul_coeff_mem_centerRing A C z hSg _ (hn1 j) e⟩
  let a : ι ⊕ ι → Fin C.r → ℤ := fun s => match s with
    | Sum.inl j => ad j + aμ j
    | Sum.inr j => ad j
  have hdn : ∀ j, ‖((D j).d : Ω)‖ = ‖laurentMonomial C.x (ad j)‖ := fun j => by rw [hd j, norm_mul, hud1 j, one_mul]
  have hμn : ∀ j, ‖((D j).μ : Ω)‖ = ‖laurentMonomial C.x (aμ j)‖ := fun j => by rw [hμe j, norm_mul, huμ1 j, one_mul]
  obtain ⟨C', hT, hdiv⟩ := exists_isToricRefinement_div_laurentMonomial_mem C hN hToricMonomializationOnBall g a (by
    intro s π hπ e
    rcases s with j | j
    · show ‖π ⟨(z : Ω) ^ e * A.coeff e ((D j).f * (D j).d), _⟩‖ ≤ ‖laurentMonomial C.x (ad j + aμ j)‖
      rw [laurentMonomial_add, norm_mul, ← hdn, ← hμn]
      refine norm_apply_pow_mul_coeff_le A C z Z hSg hz0 hz1 hzM hball (D j).f (D j).hf (D j).d (D j).hdM (D j).hdR
        (D j).hnSg _ (by positivity) (fun π' hπ' => ?_) π hπ e
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((D j).hbd π' hπ') (norm_nonneg _)
    · show ‖π ⟨(z : Ω) ^ e * A.coeff e ((1 : L) * (D j).d), _⟩‖ ≤ ‖laurentMonomial C.x (ad j)‖
      rw [← hdn]
      refine norm_apply_pow_mul_coeff_le A C z Z hSg hz0 hz1 hzM hball 1 C.R.one_mem (D j).d (D j).hdM (D j).hdR
        (hn1 j) _ (norm_nonneg _) (fun π' hπ' => ?_) π hπ e
      have : (⟨((1 : L) : Ω), C.R.one_mem⟩ : C.R) = 1 := rfl
      rw [this, map_one, norm_one, one_mul])
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := centerRing_le_of_isToricRefinement C hT
  have hd0 : ((D j).d : Ω) ≠ 0 := (D j).hdM.ne_zero
  have hμ0 : ((D j).μ : Ω) ≠ 0 := (D j).hμ.ne_zero
  have hm1 := laurentMonomial_ne_zero C (ad j)
  have hm2 := laurentMonomial_ne_zero C (aμ j)
  have hν : ∀ e, (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ) ∈ C'.R := by
    intro e
    have h1 := hdiv (Sum.inl j) e
    simp only [g, a, laurentMonomial_add] at h1
    have : (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ) =
        (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / (laurentMonomial C.x (ad j) * laurentMonomial C.x (aμ j)) * ((ud j)⁻¹ * (uμ j)⁻¹) := by
      rw [hd j, hμe j]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ h1 (Subalgebra.mul_mem _ (hle (hud' j)) (hle (huμ' j)))
  have hδ : HasNormalizedCoeffsInChart A (z : Ω) C' (D j).d := by
    refine ⟨hd0, fun e => ?_⟩
    have h1 := hdiv (Sum.inr j) e
    simp only [g, a, one_mul] at h1
    have : normalizedCoeff A (z : Ω) (D j).d e = (z : Ω) ^ e * A.coeff e (D j).d / laurentMonomial C.x (ad j) * (ud j)⁻¹ := by
      unfold normalizedCoeff; rw [hd j]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ h1 (hle (hud' j))
  have ht := (hδ.inv A (z : Ω) C').2
  have hid : (z : Ω) ^ e * A.coeff e (D j).f / (D j).μ =
      convolution (fun e => (z : Ω) ^ e * A.coeff e ((D j).f * (D j).d) / ((D j).d * (D j).μ)) (normalizedCoeff A (z : Ω) (D j).d⁻¹) e := by
    have hdL : ((D j).d : L) ≠ 0 := fun h => hd0 (by rw [h]; rfl)
    have hf' : (D j).f = ((D j).f * (D j).d) * (D j).d⁻¹ := by field_simp
    conv_lhs => rw [hf', coeff_mul, Finset.mul_sum, Finset.sum_div]
    unfold convolution
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [normalizedCoeff, IntermediateField.coe_inv]
    rw [← hp, pow_add]
    field_simp
  rw [hid]
  exact convolution_mem C'.R hν ht e

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ElementWithDenominator
