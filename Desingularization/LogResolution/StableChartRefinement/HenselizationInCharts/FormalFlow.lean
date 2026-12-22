module

public import Desingularization.LogResolution.StableChartRefinement.ToricRefinementTower
public import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationAction
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ElementWithDenominator
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.MonomialNormalizedCoefficients
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.LogJacobian
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.UnitBall
public import Desingularization.LogResolution.ThickLocalUniformization.CoeffNormEstimates
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.StableToricRefinement
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartTranslation
public import Desingularization.LogResolution.ValuationCharts.PrimeSubfield

@[expose] public section

section ToricRefinementScaledCoefficients

section ScaledCoefficientMembership

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω)

def ScaledCoeffsMem (S : Subalgebra k Ω) (y : Ω) : Prop := ∀ hy : y ∈ L, ∀ e, z ^ e * A.coeff e ⟨y, hy⟩ ∈ S

theorem scaledCoeffsMem_add {S : Subalgebra k Ω} {y y' : Ω} (h : ScaledCoeffsMem A z S y) (h' : ScaledCoeffsMem A z S y') (hy : y ∈ L) (hy' : y' ∈ L) :
    ScaledCoeffsMem A z S (y + y') := fun hyy e => by
  have hsum : (⟨y + y', hyy⟩ : L) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  rw [hsum, coeff_add, mul_add]
  exact Subalgebra.add_mem _ (h hy e) (h' hy' e)

theorem scaledCoeffsMem_mul {S : Subalgebra k Ω} {y y' : Ω} (h : ScaledCoeffsMem A z S y) (h' : ScaledCoeffsMem A z S y') (hy : y ∈ L) (hy' : y' ∈ L) :
    ScaledCoeffsMem A z S (y * y') := fun hyy e => by
  have hprod : (⟨y * y', hyy⟩ : L) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
  rw [hprod, coeff_mul, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hsplit : z ^ e * (A.coeff p.1 ⟨y, hy⟩ * A.coeff p.2 ⟨y', hy'⟩) =
      (z ^ p.1 * A.coeff p.1 ⟨y, hy⟩) * (z ^ p.2 * A.coeff p.2 ⟨y', hy'⟩) := by
    rw [← hp, pow_add]; ring
  rw [hsplit]
  exact Subalgebra.mul_mem _ (h hy _) (h' hy' _)

theorem scaledCoeffsMem_algebraMap (S : Subalgebra k Ω) (r : k) : ScaledCoeffsMem A z S (algebraMap k Ω r) := fun hy e => by
  have hr : (⟨algebraMap k Ω r, hy⟩ : L) = algebraMap k L r := rfl
  rw [hr, coeff_algebraMap]
  split_ifs with he
  · subst he
    rw [pow_zero, one_mul]
    exact S.algebraMap_mem r
  · rw [mul_zero]
    exact S.zero_mem

theorem scaledCoeffsMem_inv (C' : ValuationChart (normValuation Ω) L) {y : Ω} (h : ScaledCoeffsMem A z C'.R y) (hy : y ∈ L) (hyi : y⁻¹ ∈ C'.R)
    (hy0 : y ≠ 0) : ScaledCoeffsMem A z C'.R y⁻¹ := fun hyy e => by
  have hgood : HasNormalizedCoeffsInChart A z C' ⟨y, hy⟩ := ⟨hy0, fun e => by
    unfold normalizedCoeff; rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ (h hy e) hyi⟩
  have hinv := hgood.inv A z C'
  have hyinv : (⟨y⁻¹, hyy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := by apply Subtype.ext; simp
  rw [hyinv]
  have h2 := hinv.2 e
  unfold normalizedCoeff at h2
  rw [IntermediateField.coe_inv, div_inv_eq_mul] at h2
  have hre : z ^ e * A.coeff e (⟨y, hy⟩ : L)⁻¹ = (z ^ e * A.coeff e (⟨y, hy⟩ : L)⁻¹ * (y : Ω)) * y⁻¹ := by
    field_simp
  rw [hre]
  exact Subalgebra.mul_mem _ h2 hyi

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ScaledCoefficientMembership

section ScaledCoefficientsOfAdjoin

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L)

theorem scaledCoeffsMem_of_mem_adjoin (z : Ω) (S : Subalgebra k Ω) (s : Set Ω) (hs : ∀ y ∈ s, ScaledCoeffsMem A z S y ∧ y ∈ L) :
    ∀ y ∈ Algebra.adjoin k s, ScaledCoeffsMem A z S y ∧ y ∈ L := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact ⟨scaledCoeffsMem_algebraMap A z S r, L.algebraMap_mem r⟩
  | add x y _ _ hx hy => exact ⟨scaledCoeffsMem_add A z hx.1 hy.1 hx.2 hy.2, L.add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy => exact ⟨scaledCoeffsMem_mul A z hx.1 hy.1 hx.2 hy.2, L.mul_mem hx.2 hy.2⟩

theorem scaledCoeffsMem_of_mem_centerSubalgebra (z : Ω) (C' : ValuationChart (normValuation Ω) L) (T : Subalgebra k Ω) (hT : ∀ y ∈ T, ScaledCoeffsMem A z C'.R y ∧ y ∈ L)
    (hTR : T ≤ C'.R) : ∀ y ∈ centerSubalgebra (normValuation Ω) T, ScaledCoeffsMem A z C'.R y := by
  rintro _ ⟨g, hg, h, hh, hw, rfl⟩
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw
    exact zero_ne_one hw
  have hhi : h⁻¹ ∈ C'.R := by
    refine (ValuationChart.isMonomial_of_valuation_eq_one C' (hTR hh) hw).inv.mem_centerRing_of_valuation_eq_one ?_
    rw [map_inv₀, hw, inv_one]
  have h1 := scaledCoeffsMem_inv A z C' (hT h hh).1 (hT h hh).2 hhi hh0
  rw [div_eq_mul_inv]
  exact scaledCoeffsMem_mul A z (hT g hg).1 h1 (hT g hg).2 (L.inv_mem (hT h hh).2)

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ScaledCoefficientsOfAdjoin

section ToricRefinementScaledCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem exists_isToricRefinement_scaledCoeffsMemCenterRing [IsAlgClosed Ω] (hN : IsNoetherianRing C.R) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) (κ : Subfield Ω) (hG' : C.IsCenterOfFiniteType κ)
    (hκ : ∀ y ∈ κ, y ∈ A.Sg) (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (A₀ : Subalgebra k Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominators A₀)
    (hball : ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') :
    ∃ C', IsToricRefinement C C' ∧ ScaledCoeffsMemCenterRing A C' (z : Ω) := by
  classical
  obtain ⟨B, hBa, hR0⟩ := hG'
  have hR : C.R = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective (hR0.trans (coe_centerSubalgebra (w := normValuation Ω) B).symm)
  obtain ⟨s, hs⟩ := hBa.exists_finset_eq_adjoin_union
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra (w := normValuation Ω) B
  have hsR : ∀ b ∈ (s : Set Ω), b ∈ C.R := fun b hb => hBR (hs ▸ Algebra.subset_adjoin (Or.inr hb))
  have den : ∀ y : Ω, y ∈ C.R → ∃ d : L, C.IsMonomial (d : Ω) ∧ (d : Ω) ∈ C.R ∧ (d : Ω) ∈ A.Sg ∧ y * d ∈ A₀ := by
    intro y hy
    obtain ⟨d, hdA, hdM, hyd⟩ := hDen.2 y hy
    exact ⟨⟨d, mem_of_mem_centerRing C (hDen.1 hdA)⟩, hdM, hDen.1 hdA, hA₀ hdA, hyd⟩
  choose dg hdgM hdgR hdgSg hdgn using fun b : (s : Set Ω) => den b (hsR b b.2)
  choose dx hdxM hdxR hdxSg hdxn using fun i : Fin C.r => den (C.x i) (C.x_mem i).1
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  let D : (s : Set Ω) ⊕ Fin C.r → ElementWithDenominator A C := fun j => match j with
    | Sum.inl b =>
      { f := ⟨b, mem_of_mem_centerRing C (hsR b b.2)⟩, hf := hsR b b.2, μ := 1, hμ := ValuationChart.isMonomial_one C,
        hbd := fun π' hπ' => by rw [Subalgebra.coe_one, norm_one]; exact norm_apply_le_one_of_isInUnitBall C hπ' _,
        d := dg b, hdM := hdgM b, hdR := hdgR b, hdSg := hdgSg b,
        hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ (hdgn b) }
    | Sum.inr i =>
      { f := xL i, hf := (C.x_mem i).1, μ := ⟨C.x i, (C.x_mem i).1⟩, hμ := ValuationChart.isMonomial_monomialCoords C i,
        hbd := fun π' hπ' => (norm_sub_lt_and_norm_eq_of_monomialCoords C hπ' i ⟨C.x i, (C.x_mem i).1⟩ rfl).2.le,
        d := dx i, hdM := hdxM i, hdR := hdxR i, hdSg := hdxSg i,
        hnSg := by rw [IntermediateField.coe_mul]; exact hA₀ (hdxn i) }
  obtain ⟨C', hT, hG⟩ := exists_isToricRefinement_scaled_coeff_div_mem_centerRing A C z hN hToricMonomializationOnBall Z hSg hz0 hz1 hzM hball D
  have hle := centerRing_le_of_isToricRefinement C hT
  have hxG : ∀ i, HasNormalizedCoeffsInChart A (z : Ω) C' (xL i) := fun i => ⟨C.valIndep.1 i, fun e => hG (Sum.inr i) e⟩
  have hx'G : ∀ j (f : L), (f : Ω) = C'.x j → HasNormalizedCoeffsInChart A (z : Ω) C' f := by
    intro j f hf
    obtain ⟨a, ha⟩ := hT.2.1 j
    have hfL : f = ∏ i, xL i ^ a i := by
      apply Subtype.ext
      rw [hf, ha]
      show _ = L.val (∏ i, xL i ^ a i)
      rw [map_prod]
      simp only [map_zpow₀]
      rfl
    rw [hfL]
    exact HasNormalizedCoeffsInChart.prod A (z : Ω) C' _ (fun i _ => (hxG i).zpow A (z : Ω) C' (a i))
  have hgen : ∀ y ∈ ((κ : Set Ω) ∪ (s : Set Ω)) ∪ Set.range C'.x, ScaledCoeffsMem A (z : Ω) C'.R y ∧ y ∈ L := by
    rintro y ((hy | hy) | ⟨j, rfl⟩)
    · exact ⟨fun hyL e => hle (C.R.mul_mem (C.R.pow_mem z.2 e) (hSg (A.Sg_co ⟨y, hyL⟩ e (hκ y hy)))),
        mem_of_mem_centerRing C (hSg (hκ y hy))⟩
    · refine ⟨fun hyL e => ?_, mem_of_mem_centerRing C (hsR y hy)⟩
      have := hG (Sum.inl ⟨y, hy⟩) e
      simp only [D, Subalgebra.coe_one, div_one] at this
      exact this
    · have hxR : C'.x j ∈ C'.R := (C'.x_mem j).1
      refine ⟨fun hyL e => ?_, mem_of_mem_centerRing C' hxR⟩
      have h1 := (hx'G j ⟨C'.x j, hyL⟩ rfl).2 e
      unfold normalizedCoeff at h1
      have hx0 : C'.x j ≠ 0 := C'.valIndep.1 j
      have : (z : Ω) ^ e * A.coeff e ⟨C'.x j, hyL⟩ =
          (z : Ω) ^ e * A.coeff e ⟨C'.x j, hyL⟩ / C'.x j * C'.x j := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ h1 hxR
  have hR' : C'.R = centerSubalgebra (normValuation Ω) (Algebra.adjoin k (((κ : Set Ω) ∪ (s : Set Ω)) ∪ Set.range C'.x)) := by
    rw [hT.2.2.2.2, hR, centerSubalgebra_sup_centerSubalgebra, Algebra.adjoin_union, ← hs]
  have hadj := scaledCoeffsMem_of_mem_adjoin A (z : Ω) C'.R _ hgen
  have hadjR : Algebra.adjoin k (((κ : Set Ω) ∪ (s : Set Ω)) ∪ Set.range C'.x) ≤ C'.R := by
    rw [hR']; exact le_centerSubalgebra _
  have hall : ∀ y ∈ C'.R, ScaledCoeffsMem A (z : Ω) C'.R y := by
    intro y hy
    rw [hR'] at hy
    exact scaledCoeffsMem_of_mem_centerSubalgebra A (z : Ω) C' _ hadj hadjR y hy
  refine ⟨C', hT, fun f hf e => ?_, fun j f hf e => by
    have := (hx'G j f hf).2 e; unfold normalizedCoeff at this; rwa [hf] at this⟩
  exact hall f hf f.2 e

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ToricRefinementScaledCoefficients

end ToricRefinementScaledCoefficients

section BallCriterion

open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FormalFlows

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

theorem ringAlphaBetaBallCriterion_of_toricMonomializationOnBall {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) :
    RingAlphaBetaBallCriterion k Ω := by
  intro _ _ κ L A C z Z hSg hz0 hz1 hzM hA₀ hZ
  obtain ⟨A₀, hAff, hA₀Sg, hDen⟩ := hA₀
  have hG : C.IsCenterOfFiniteType κ := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk κ L C).1 A₀ hAff hDen
  have hκ : ∀ y ∈ κ, y ∈ A.Sg := fun y hy => hA₀Sg (hAff.ground_subset y hy)
  refine ⟨RingAlphaBetaBallCriterion.exists_isFlowTranslate_of_scaledCoeffsMemCenterRing A C z Z hSg hZ,
    RingAlphaBetaBallCriterion.exists_isToricRefinement_scaledCoeffsMemCenterRing A C z (C.isNoetherianRing_centerRing hk) hToricMonomializationOnBall κ hG hκ Z hSg hz0 hz1 hzM A₀ hA₀Sg hDen,
    fun hα => ⟨RingAlphaBetaBallCriterion.exists_finset_not_isFlowTranslate_of_existsScaledCoeff A C z Z hSg hz1 hzM A₀ hA₀Sg hDen hα,
      RingAlphaBetaBallCriterion.existsScaledCoeffNormOne_of_exists_finset A C z Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.uniformlyClose_of_groundClose κ hG hκ Z hSg hz1 A₀ hA₀Sg hDen hZ hα⟩⟩

end Desingularization.LogResolution.FormalFlows

end BallCriterion

section ToricStability

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization Desingularization.LogResolution.FormalFlows.RingAlphaBetaBallCriterion
namespace ToricScaledCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω)

def ScaledCoeffsMem (R : Subalgebra k Ω) (g : L) : Prop := ∀ e, z ^ e * A.coeff e g ∈ R

theorem ScaledCoeffsMem.mul {R : Subalgebra k Ω} {g h : L} (hg : ScaledCoeffsMem A z R g) (hh : ScaledCoeffsMem A z R h) : ScaledCoeffsMem A z R (g * h) := by
  intro e
  rw [coeff_mul, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : z ^ e * (A.coeff p.1 g * A.coeff p.2 h) = (z ^ p.1 * A.coeff p.1 g) * (z ^ p.2 * A.coeff p.2 h) := by
    rw [← hp, pow_add]; ring
  rw [this]; exact Subalgebra.mul_mem _ (hg _) (hh _)

theorem ScaledCoeffsMem.add {R : Subalgebra k Ω} {g h : L} (hg : ScaledCoeffsMem A z R g) (hh : ScaledCoeffsMem A z R h) : ScaledCoeffsMem A z R (g + h) := by
  intro e
  rw [coeff_add, mul_add]
  exact Subalgebra.add_mem _ (hg _) (hh _)

theorem ScaledCoeffsMem.algebraMap (R : Subalgebra k Ω) (r : k) : ScaledCoeffsMem A z R (Algebra.algebraMap k L r) := by
  intro e
  rw [coeff_algebraMap]
  split_ifs with he
  · subst he; rw [pow_zero, one_mul]; exact R.algebraMap_mem r
  · rw [mul_zero]; exact R.zero_mem

def scaledCoeffSubalgebra (R : Subalgebra k Ω) : Subalgebra k Ω where
  carrier := {y | ∃ g : L, (g : Ω) = y ∧ ScaledCoeffsMem A z R g}
  mul_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g * h, rfl, hg.mul A z hh⟩
  add_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g + h, rfl, hg.add A z hh⟩
  algebraMap_mem' r := ⟨algebraMap k L r, rfl, ScaledCoeffsMem.algebraMap A z R r⟩

variable (C : ValuationChart (normValuation Ω) L)

theorem scaledCoeffsMem_of_hasNormalizedCoeffsInChart {g : L} (hg : HasNormalizedCoeffsInChart A z C g) (hm : (g : Ω) ∈ C.R) : ScaledCoeffsMem A z C.R g := by
  intro e
  have h := Subalgebra.mul_mem _ hm (hg.2 e)
  unfold RingAlphaBetaBallCriterion.normalizedCoeff at h
  rwa [mul_div_cancel₀ _ hg.1] at h

theorem hasNormalizedCoeffsInChart_of_scaledCoeffsMem {g : L} (hg0 : (g : Ω) ≠ 0) (hg : ScaledCoeffsMem A z C.R g) (hi : (g : Ω)⁻¹ ∈ C.R) : HasNormalizedCoeffsInChart A z C g := by
  refine ⟨hg0, fun e => ?_⟩
  unfold RingAlphaBetaBallCriterion.normalizedCoeff
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (hg e) hi

theorem scaledCoeffsMemCenterRing_of_isToricRefinement (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C') (hα : ScaledCoeffsMemCenterRing A C z) : ScaledCoeffsMemCenterRing A C' z := by
  obtain ⟨hLE, hx, -, -, hR'⟩ := hT
  have hRR : C.R ≤ C'.R := hLE.1.1
  have hxj : ∀ j (f : L), (f : Ω) = C.x j → HasNormalizedCoeffsInChart A z C' f := by
    intro j f hf
    refine ⟨hf ▸ ValuationChart.monomialCoords_ne_zero C j, fun e => ?_⟩
    show z ^ e * A.coeff e f / (f : Ω) ∈ C'.R
    rw [hf]; exact hRR (hα.2 j f hf e)
  have hx'good : ∀ i (f : L), (f : Ω) = C'.x i → HasNormalizedCoeffsInChart A z C' f := by
    intro i f hf
    obtain ⟨a, ha⟩ := hx i
    let xL : Fin C.r → L := fun j => ⟨C.x j, mem_of_mem_centerRing C (C.x_mem j).1⟩
    have hfL : f = ∏ j, xL j ^ a j := by
      apply Subtype.ext
      rw [hf, ha]
      show _ = L.val (∏ j, xL j ^ a j)
      rw [map_prod]
      simp only [map_zpow₀]
      rfl
    rw [hfL]
    exact HasNormalizedCoeffsInChart.prod A z C' _ (fun j _ => (hxj j (xL j) rfl).zpow A z C' (a j))
  have hBR : C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ C'.R := by
    intro y hy
    have : y ∈ centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range C'.x)) :=
      ⟨y, hy, 1, Subalgebra.one_mem _, map_one _, (div_one y).symm⟩
    rwa [← hR'] at this
  have hB : C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ scaledCoeffSubalgebra A z C'.R := by
    refine sup_le (fun y hy => ⟨⟨y, mem_of_mem_centerRing C hy⟩, rfl, fun e => hRR (hα.1 _ hy e)⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨C'.x i, mem_of_mem_centerRing C' (C'.x_mem i).1⟩, rfl,
      scaledCoeffsMem_of_hasNormalizedCoeffsInChart A z C' (hx'good i _ rfl) (C'.x_mem i).1⟩
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · have hf' : (f : Ω) ∈ centerSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range C'.x)) := by
      rw [← hR']; exact hf
    obtain ⟨g, hg, h, hh, h1, hfgh⟩ := hf'
    obtain ⟨gL, hgL, hgT⟩ := hB hg
    obtain ⟨hL, hhL, hhT⟩ := hB hh
    have h0 : h ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : h⁻¹ ∈ C'.R := ValuationChart.inv_mem C' (hBR hh) h1
    have hG : HasNormalizedCoeffsInChart A z C' hL := hasNormalizedCoeffsInChart_of_scaledCoeffsMem A z C' (by rw [hhL]; exact h0) hhT (by rw [hhL]; exact hinv)
    have hGi : HasNormalizedCoeffsInChart A z C' hL⁻¹ := hG.inv A z C'
    have hTi : ScaledCoeffsMem A z C'.R hL⁻¹ := scaledCoeffsMem_of_hasNormalizedCoeffsInChart A z C' hGi (by rw [IntermediateField.coe_inv, hhL]; exact hinv)
    have hfL : f = gL * hL⁻¹ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, hgL, hhL, hfgh, div_eq_mul_inv]
    rw [hfL]
    exact (hgT.mul A z hTi) e
  · have h := (hx'good i f hf).2 e
    unfold RingAlphaBetaBallCriterion.normalizedCoeff at h
    rwa [hf] at h

def HasSmallNormalizedCoeffs (C : ValuationChart (normValuation Ω) L) (g : L) : Prop := HasNormalizedCoeffsInChart A z C g ∧ ∀ n, 0 < n → ‖RingAlphaBetaBallCriterion.normalizedCoeff A z g n‖ < 1

theorem HasSmallNormalizedCoeffs.mul {g h : L} (hg : HasSmallNormalizedCoeffs A z C g) (hh : HasSmallNormalizedCoeffs A z C h) : HasSmallNormalizedCoeffs A z C (g * h) := by
  refine ⟨hg.1.mul A z C hh.1, fun n hn => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1.1 hh.1.1]
  exact norm_convolution_lt_one (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) (fun e => norm_le_one_of_mem_centerRing C (hh.1.2 e)) hg.2 hh.2 n hn

theorem HasSmallNormalizedCoeffs.inv {g : L} (hg : HasSmallNormalizedCoeffs A z C g) : HasSmallNormalizedCoeffs A z C g⁻¹ := by
  refine ⟨hg.1.inv A z C, fun n hn => ?_⟩
  exact (norm_lt_one_of_convolution_eq_single (normalizedCoeff_apply_zero A z g hg.1.1) (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) hg.2 (convolution_normalizedCoeff_inv A z g hg.1.1) n).2 hn

theorem HasSmallNormalizedCoeffs.one : HasSmallNormalizedCoeffs A z C 1 := by
  refine ⟨Desingularization.LogResolution.FormalFlows.RingAlphaBetaBallCriterion.HasNormalizedCoeffsInChart.one A z C, fun n hn => ?_⟩
  rw [normalizedCoeff_one, if_neg (by omega), norm_zero]; exact one_pos

theorem HasSmallNormalizedCoeffs.pow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℕ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact HasSmallNormalizedCoeffs.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem HasSmallNormalizedCoeffs.zpow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℤ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hg.pow A z C n
  · rw [zpow_negSucc]; exact (hg.pow A z C _).inv A z C

theorem HasSmallNormalizedCoeffs.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, HasSmallNormalizedCoeffs A z C (F i)) :
    HasSmallNormalizedCoeffs A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasSmallNormalizedCoeffs.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem hasSmallNormalizedCoeffs_of_isMonomial (hα : ScaledCoeffsMemCenterRing A C z) (hno : ¬ ExistsScaledCoeffNormOne A C z) (g : L) (hg : C.IsMonomial (g : Ω)) :
    HasSmallNormalizedCoeffs A z C g := by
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
  have hE1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hE : HasSmallNormalizedCoeffs A z C eL := by
    refine ⟨hasNormalizedCoeffsInChart_of_isMonomial A C z hα eL (ValuationChart.isMonomial_of_valuation_eq_one C he hw), fun n hn => ?_⟩
    have hle : ‖z ^ n * A.coeff n eL‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hα.1 eL he n)
    have hne : ‖z ^ n * A.coeff n eL‖ ≠ 1 := fun h1 => hno ⟨eL, n, hn, Or.inl ⟨he, h1⟩⟩
    unfold RingAlphaBetaBallCriterion.normalizedCoeff
    rw [norm_div]
    show ‖z ^ n * A.coeff n eL‖ / ‖e‖ < 1
    rw [hE1, div_one]
    exact lt_of_le_of_ne hle hne
  have hX : ∀ i, HasSmallNormalizedCoeffs A z C (xL i) := by
    intro i
    have hG := hasNormalizedCoeffsInChart_of_isMonomial A C z hα (xL i) (ValuationChart.isMonomial_monomialCoords C i)
    refine ⟨hG, fun n hn => ?_⟩
    have hle : ‖RingAlphaBetaBallCriterion.normalizedCoeff A z (xL i) n‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hG.2 n)
    have hne : ‖RingAlphaBetaBallCriterion.normalizedCoeff A z (xL i) n‖ ≠ 1 := fun h1 => hno ⟨xL i, n, hn, Or.inr ⟨i, rfl, h1⟩⟩
    exact lt_of_le_of_ne hle hne
  rw [hgL]
  exact hE.mul A z C (HasSmallNormalizedCoeffs.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

theorem existsScaledCoeffNormOne_of_isToricRefinement (C C' : ValuationChart (normValuation Ω) L) (hT : IsToricRefinement C C') (hα' : ScaledCoeffsMemCenterRing A C' z) (hβ : ExistsScaledCoeffNormOne A C z) :
    ExistsScaledCoeffNormOne A C' z := by
  have hRR : C.R ≤ C'.R := hT.1.1.1
  obtain ⟨f, e, he, hcase⟩ := hβ
  rcases hcase with ⟨hfR, hn⟩ | ⟨i, hfi, hn⟩
  · exact ⟨f, e, he, Or.inl ⟨hRR hfR, hn⟩⟩
  by_contra hno
  have hM : C'.IsMonomial (f : Ω) := by rw [hfi]; exact hT.1.2 i
  have h := (hasSmallNormalizedCoeffs_of_isMonomial A z C' hα' hno f hM).2 e he
  unfold RingAlphaBetaBallCriterion.normalizedCoeff at h
  rw [hfi, hn] at h
  exact lt_irrefl _ h

end ToricScaledCoefficients

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ringAlphaBetaToricStable : ThickUniformizationToricStable k Ω := by
  intro L A C C' z hT _ _ hα
  have hα' := ToricScaledCoefficients.scaledCoeffsMemCenterRing_of_isToricRefinement A z C C' hT hα
  exact ⟨hα', ToricScaledCoefficients.existsScaledCoeffNormOne_of_isToricRefinement A z C C' hT hα'⟩

end Desingularization.LogResolution.FormalFlows

end ToricStability

section PositiveCharacteristicStability

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.PushedBall (adjoinTuple IsGaussTuple)

namespace MonomialScaledCoefficients
section
open MvPolynomial
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {R : Type u} [CommRing R]

theorem dvd_coeff_of_hasSum_of_gaussNorm [IsNoetherianRing R] [IsLocalRing R] {N : ℕ} (ψ : R →+* Ω) (m : Ideal R) (hle : ∀ r, ‖ψ r‖ ≤ 1)
    (hm : ∀ r, r ∈ m ↔ ‖ψ r‖ < 1) (hu : ∀ r, r ∉ m → IsUnit r)
    (hch : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ r, ‖ψ r‖ < ε → r ∈ m ^ n)
    (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (hG : ∀ (p : MvPolynomial (Fin N) R) d, ‖ψ (p.coeff d)‖ ≤ ‖eval₂ ψ a p‖)
    (j : Fin N) (c : ℕ → R) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hc : ∀ e, ‖ψ (c e)‖ ≤ θ ^ e) (ζ : Ω)
    (hζ : HasSum (fun e => ψ (c e) * a j ^ e) ζ) (b : R) (hb : ψ b ≠ 0)
    (hz : ∀ ε : ℝ, 0 < ε → ∃ B H : MvPolynomial (Fin N) R, ‖eval₂ ψ a H‖ = 1 ∧
      ‖ζ / ψ b - eval₂ ψ a B / eval₂ ψ a H‖ < ε) (e₀ : ℕ) : b ∣ c e₀ := by
  classical
  have hm1 : m ≠ ⊤ := fun h => by have := (hm 1).1 (h ▸ trivial); simp at this
  rw [← Ideal.mem_span_singleton]
  refine Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.mem_of_forall_mem_sup_pow m _ hm1 _ fun n => ?_
  set I := Ideal.span {b} ⊔ m ^ n
  obtain ⟨ε, hε, hch⟩ := hch n
  obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε hθ
  set M := max M₀ (e₀ + 1)
  let P : MvPolynomial (Fin N) R := ∑ e ∈ Finset.range M, monomial (Finsupp.single j e) (c e)
  have hPe : eval₂ ψ a P = ∑ e ∈ Finset.range M, ψ (c e) * a j ^ e := by
    simp only [P, eval₂_sum, eval₂_monomial]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.prod_single_index (by simp)]
  have hv : ‖ζ - eval₂ ψ a P‖ < ε := by
    have h1 := (hasSum_nat_add_iff' M).2 hζ
    rw [hPe, ← h1.tsum_eq]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg hθ0 M₀) fun e => ?_) hM₀
    rw [norm_mul, norm_pow]
    calc ‖ψ (c (e + M))‖ * ‖a j‖ ^ (e + M) ≤ θ ^ (e + M) * 1 :=
          mul_le_mul (hc _) (pow_le_one₀ (norm_nonneg _) (ha j)) (by positivity) (by positivity)
      _ ≤ θ ^ M₀ := by rw [mul_one]; exact pow_le_pow_of_le_one hθ0 hθ.le (le_add_left (le_max_left _ _))
  obtain ⟨B, H, hH, hB⟩ := hz ε hε
  have hH0 : eval₂ ψ a H ≠ 0 := fun h => by rw [h] at hH; simp at hH
  have hD : ‖eval₂ ψ a (P * H - C b * B)‖ < ε := by
    have : eval₂ ψ a (P * H - C b * B) =
        (ζ / ψ b - eval₂ ψ a B / eval₂ ψ a H) * (ψ b * eval₂ ψ a H) - (ζ - eval₂ ψ a P) * eval₂ ψ a H := by
      rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C]; field_simp; ring
    rw [this]
    refine (Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.norm_sub_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt hB
      rw [norm_mul, hH, mul_one]; exact hle b
    · rw [norm_mul, hH, mul_one]; exact hv
  obtain ⟨d₀, hd₀⟩ := Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.exists_not_norm_coeff_lt_one ψ a ha H hH
  have hP : ∀ d, P.coeff d ∈ I := Desingularization.LogResolution.ThickLocalUniformization.ChevalleyLemma.coeff_mem_of_coeff_mul_mem_of_coeff_notMem m I hu n le_sup_right H _ d₀ (fun h => hd₀ ((hm _).1 h)) fun d => by
    have h1 : (P * H - C b * B).coeff d ∈ I := Ideal.mem_sup_right (hch _ ((hG _ d).trans_lt hD))
    have h2 : (C b * B).coeff d ∈ I := by
      rw [coeff_C_mul]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))
    have := I.add_mem h1 h2
    rwa [MvPolynomial.coeff_sub, sub_add_cancel] at this
  have h := hP (Finsupp.single j e₀)
  have he : P.coeff (Finsupp.single j e₀) = c e₀ := by
    simp only [P, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne
      rw [if_neg (fun h => hne (Finsupp.single_injective j h))]
    · intro h; exact absurd (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))) h
  rwa [he] at h
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin (R : Subalgebra k Ω) {N : ℕ} (a : Fin N → Ω) {y : Ω} (hy : y ∈ R ⊔ Algebra.adjoin k (Set.range a)) :
    ∃ B : MvPolynomial (Fin N) R.toSubring, MvPolynomial.eval₂ R.toSubring.subtype a B = y := by
  let T : Subalgebra k Ω :=
    { (MvPolynomial.eval₂Hom R.toSubring.subtype a).range with
      algebraMap_mem' := fun c => ⟨MvPolynomial.C ⟨algebraMap k Ω c, R.algebraMap_mem c⟩, MvPolynomial.eval₂Hom_C _ _ _⟩ }
  have : R ⊔ Algebra.adjoin k (Set.range a) ≤ T :=
    sup_le (fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.eval₂Hom_C _ _ _⟩)
      (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, MvPolynomial.eval₂Hom_X' _ _ _⟩))
  exact this hy

theorem scaled_coeff_div_mem_centerRing_of_isFormalFlowAutomorphism [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    (A : PowerSeriesFlow L) (z : Ω) (j : Fin N) (g : Ω ≃ₐ[k] Ω) (C : ValuationChart (normValuation Ω) L) (hT : IsThick (normValuation Ω) L)
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) (hAx : IsFormalFlowAutomorphism (a := a) A z j g) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz : z ∈ C.R)
    (hz1 : ‖z‖ < 1) (n : L) (μ : Ω) (hn : (n : Ω) ∈ A.Sg) (hμ : C.IsMonomial μ) (hμR : μ ∈ C.R)
    (hζ : g n / μ ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a))) (e : ℕ) : z ^ e * A.coeff e n / μ ∈ C.R := by
  obtain ⟨hN, hch⟩ := isNoetherianRing_centerRing_and_small_mem_pow hk p C hT
  obtain ⟨D, hD, -, -⟩ := exists_chart_adjoinTuple (existsChartAdjoinGaussUnits p hk) C hGa
  have hcl : g n / μ ∈ centerRingClosure D := by
    refine mem_centerRingClosure_of_mem_localHenselization (κ := κ) D (D.isNoetherianRing_centerRing hk) ?_
    rw [hD, localHenselization_centerSubalgebra]; exact hζ
  letI : IsLocalRing C.R.toSubring := isLocalRing_chartRing C
  have hmem : ∀ r : C.R.toSubring, r ∈ Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal C.R.toSubring ↔ ‖(r : Ω)‖ < 1 :=
    fun r => Desingularization.LogResolution.ThickLocalUniformization.henselValues.mem_normLtOneIdeal_iff (isValuationLocal_centerRing C).le r
  let c : ℕ → C.R.toSubring := fun e => ⟨z ^ e * A.coeff e n, C.R.mul_mem (C.R.pow_mem hz e) (hSg (A.Sg_co n e hn))⟩
  have hdvd := dvd_coeff_of_hasSum_of_gaussNorm C.R.toSubring.subtype (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal C.R.toSubring) (fun r => (isValuationLocal_centerRing C).le r r.2) hmem
    (fun r hr => by
      have h1 : ‖(r : Ω)‖ = 1 := le_antisymm ((isValuationLocal_centerRing C).le r r.2) (not_lt.1 fun h => hr ((hmem r).2 h))
      have h0 : (r : Ω) ≠ 0 := fun h => by rw [h] at h1; simp at h1
      exact IsUnit.of_mul_eq_one ⟨(r : Ω)⁻¹, (isValuationLocal_centerRing C).inv r r.2 h1⟩ (Subtype.ext (mul_inv_cancel₀ h0)))
    hch a (fun i => le_of_eq (normValuation_eq_one_iff.1 (hGa.1 i)))
    (fun q d => by
      let φ : C.R.toSubring →+* L := C.R.toSubring.subtype.codRestrict L.toSubalgebra.toSubring (fun r => C.mem_of_mem_centerRing r.2)
      have h := hGa.2 (MvPolynomial.map φ q) d
      rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at h
      simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
      exact normValuation_le_iff.1 h)
    j c ‖z‖ (norm_nonneg _) hz1
    (fun e => by
      change ‖z ^ e * A.coeff e n‖ ≤ _
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (RingAlphaBetaBallCriterion.norm_le_one_of_mem_centerRing C (hSg (A.Sg_co n e hn))))
    (g n) (by
      convert hAx.1 n hn using 2 with e
      change z ^ e * A.coeff e n * a j ^ e = _
      rw [mul_pow]; ring)
    ⟨μ, hμR⟩ hμ.ne_zero
    (fun ε hε => by
      obtain ⟨r, hr, hd⟩ := Metric.mem_closure_iff.1 hcl ε hε
      have hr' : r ∈ centerRingAdjoin C a := hD ▸ hr
      obtain ⟨u, hu, v, hv, h1, rfl⟩ := mem_centerSubalgebra.1 hr'
      obtain ⟨B, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin C.R a hu
      obtain ⟨H, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin C.R a hv
      exact ⟨B, H, normValuation_eq_one_iff.1 h1, by rwa [dist_eq_norm] at hd⟩) e
  obtain ⟨q, hq⟩ := hdvd
  have : z ^ e * A.coeff e n = μ * (q : Ω) := congrArg Subtype.val hq
  rw [this, mul_div_cancel_left₀ _ hμ.ne_zero]; exact q.2

theorem mem_of_antidiagonal_sum_mem_of_zero_eq_one (R : Subalgebra k Ω) (F β ν : ℕ → Ω) (hβ0 : β 0 = 1) (hβ : ∀ e, β e ∈ R)
    (hν : ∀ e, ν e ∈ R) (h : ∀ e, ν e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * β p.2) : ∀ e, F e ∈ R := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    have h1 := h e
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, hβ0,
      mul_one] at h1
    have h2 : F e = ν e - ∑ i ∈ Finset.range e, F i * β (e - i) := by rw [h1]; ring
    rw [h2]
    exact sub_mem (hν e) (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) (hβ _))

theorem scaled_coeff_mul_div_mul_eq_sum_antidiagonal {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z m₁ m₂ : Ω) (f b : L) (e : ℕ) :
    z ^ e * A.coeff e (f * b) / (m₁ * m₂) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, (z ^ p.1 * A.coeff p.1 f / m₁) * (z ^ p.2 * A.coeff p.2 b / m₂) := by
  rw [RingAlphaBetaBallCriterion.coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem zpow_mem_of_inv_mem (S : Subalgebra k Ω) {t : Ω} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (m : ℤ) : t ^ m ∈ S := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hti _

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b : Ω} (hb : C.IsMonomial b) : b ≠ 0 := by
  obtain ⟨u, -, hu, m, rfl⟩ := hb
  refine mul_ne_zero (fun h0 => ?_) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.valIndep.1 i))
  rw [h0, map_zero] at hu; exact zero_ne_one hu

theorem isMonomial_mul {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b b' : Ω} (hb : C.IsMonomial b)
    (hb' : C.IsMonomial b') : C.IsMonomial (b * b') := by
  obtain ⟨u, huR, hu, m, rfl⟩ := hb
  obtain ⟨u', huR', hu', m', rfl⟩ := hb'
  refine ⟨u * u', mul_mem huR huR', by rw [map_mul, hu, hu', one_mul], m + m', ?_⟩
  have : ∏ i, C.x i ^ (m + m') i = (∏ i, C.x i ^ m i) * ∏ i, C.x i ^ m' i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (C.valIndep.1 i)]
  rw [this]; ring

theorem isMonomial_monomialCoords {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, one_mem _, map_one _, fun l => if l = i then 1 else 0, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun l _ hl => by simp [hl])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem apply_monomialCoords_div_mem_and_inv_mem {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (κ : Subfield Ω) (g : Ω ≃ₐ[k] Ω) (hiso : ∀ y, ‖g y‖ = ‖y‖)
    (S : Subalgebra k Ω) (hSe : (S : Set Ω) = Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : IsStableOnHenselization κ C a g) (i : Fin C.r) :
    g (C.x i) / C.x i ∈ S ∧ (g (C.x i) / C.x i)⁻¹ ∈ S := by
  have h1 : g (C.x i) / C.x i ∈ S := by
    have := hSt.2 i; rw [← hSe] at this; exact this
  refine ⟨h1, hinv _ h1 ?_⟩
  show ‖g (C.x i) / C.x i‖₊ = 1
  have hn : ‖g (C.x i)‖₊ = ‖C.x i‖₊ := Subtype.ext (hiso _)
  rw [nnnorm_div, hn, div_self (nnnorm_ne_zero_iff.2 (C.valIndep.1 i))]

theorem apply_div_self_mem_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (κ : Subfield Ω) (g : Ω ≃ₐ[k] Ω) (hiso : ∀ y, ‖g y‖ = ‖y‖)
    (S : Subalgebra k Ω) (hSe : (S : Set Ω) = Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hRS : ∀ f ∈ C.R, f ∈ S) (hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) (hSt : IsStableOnHenselization κ C a g)
    {b : Ω} (hb : C.IsMonomial b) : g b / b ∈ S := by
  have gS : ∀ f ∈ S, g f ∈ S := fun f hf => by
    have hf' : f ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := by rw [← hSe]; exact hf
    have := Set.mem_image_of_mem g hf'
    rw [hSt.1, ← hSe] at this; exact this
  obtain ⟨u, huR, hu, m, rfl⟩ := hb
  have key : g (u * ∏ i, C.x i ^ m i) / (u * ∏ i, C.x i ^ m i) =
      (g u * u⁻¹) * ∏ i, (g (C.x i) / C.x i) ^ m i := by
    rw [map_mul, map_prod]; simp only [map_zpow₀, div_zpow, Finset.prod_div_distrib]; ring
  rw [key]
  refine mul_mem (mul_mem (gS u (hRS u huR)) (hinv u (hRS u huR) hu)) (prod_mem fun i _ => ?_)
  obtain ⟨h1, h2⟩ := apply_monomialCoords_div_mem_and_inv_mem C κ g hiso S hSe hinv hSt i
  exact zpow_mem_of_inv_mem S h1 h2 (m i)

end MonomialScaledCoefficients

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ringAlphaOfStable_of_charP (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) :
    HenselianChartStability k Ω := by
  intro _ _ κ L N a A z j g C hT hGa hiso hAx hSt hA₀ hSg hz hz1
  obtain ⟨A₀, hAff, hA₀S, hDen⟩ := hA₀
  have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((chartGroundedOfDenOverOrLE_of_charP p hk κ L C).1 A₀ hAff hDen) hGa
  set S := H.henselizationSubalgebra
  have hSe : (S : Set Ω) = Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := Set.ext fun _ => H.mem_henselizationSubalgebra_iff
  have hRS : ∀ f ∈ C.R, f ∈ S := fun f hf => H.le_henselizationSubalgebra (Algebra.mem_sup_left hf)
  have hinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S := fun f hf h => H.inv_mem hf (normValuation_eq_one_iff.1 h)
  have hP' := MonomialScaledCoefficients.scaled_coeff_div_mem_centerRing_of_isFormalFlowAutomorphism (κ := κ) p hk A z j g C hT hGa hAx hSg hz hz1
  have gS : ∀ f ∈ C.R, g f ∈ S := fun f hf => by
    have hf' : f ∈ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := by rw [← hSe]; exact hRS f hf
    have := Set.mem_image_of_mem g hf'
    rw [hSt.1, ← hSe] at this; exact this
  have hbeta : ∀ b : L, (b : Ω) ∈ A₀ → C.IsMonomial (b : Ω) → ∀ e, z ^ e * A.coeff e b / b ∈ C.R := fun b hbA hbM =>
    hP' b b (hA₀S hbA) hbM (hDen.1 hbA) (by rw [← hSe]; exact MonomialScaledCoefficients.apply_div_self_mem_of_isMonomial C κ g hiso S hSe hRS hinv hSt hbM)
  refine ⟨fun f hf e => ?_, fun i f hf e => ?_⟩
  · obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hf
    set bL : L := ⟨b, RingAlphaBetaBallCriterion.mem_of_mem_centerRing C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := MonomialScaledCoefficients.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = f * b := rfl
    have hν := hP' (f * bL) b (by rw [hn]; exact hA₀S hfb) hbM (hDen.1 hbA) (by
      rw [← hSe, hn, map_mul, mul_div_assoc]
      exact mul_mem (gS f hf) (MonomialScaledCoefficients.apply_div_self_mem_of_isMonomial C κ g hiso S hSe hRS hinv hSt hbM))
    refine MonomialScaledCoefficients.mem_of_antidiagonal_sum_mem_of_zero_eq_one C.R (fun e => z ^ e * A.coeff e f) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / b) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, RingAlphaBetaBallCriterion.coeff_zero_eq_self]; exact div_self hb0
    · have := MonomialScaledCoefficients.scaled_coeff_mul_div_mul_eq_sum_antidiagonal A z 1 b f bL e
      simp only [one_mul, div_one] at this
      exact this
  · have hxR : C.x i ∈ C.R := (C.x_mem i).1
    obtain ⟨b, hbA, hbM, hfb⟩ := hDen.2 _ hxR
    set bL : L := ⟨b, RingAlphaBetaBallCriterion.mem_of_mem_centerRing C (hDen.1 hbA)⟩ with hbL
    have hb0 : (b : Ω) ≠ 0 := MonomialScaledCoefficients.ne_zero_of_isMonomial C hbM
    have hn : (((f * bL : L)) : Ω) = C.x i * b := by rw [← hf]; rfl
    have hμ : C.IsMonomial (C.x i * b) := MonomialScaledCoefficients.isMonomial_mul C (MonomialScaledCoefficients.isMonomial_monomialCoords C i) hbM
    have hν := hP' (f * bL) (C.x i * b) (by rw [hn]; exact hA₀S hfb) hμ (mul_mem hxR (hDen.1 hbA)) (by
      rw [← hSe, hn, map_mul, mul_div_mul_comm]
      exact mul_mem (MonomialScaledCoefficients.apply_monomialCoords_div_mem_and_inv_mem C κ g hiso S hSe hinv hSt i).1 (MonomialScaledCoefficients.apply_div_self_mem_of_isMonomial C κ g hiso S hSe hRS hinv hSt hbM))
    refine MonomialScaledCoefficients.mem_of_antidiagonal_sum_mem_of_zero_eq_one C.R (fun e => z ^ e * A.coeff e f / C.x i) (fun e => z ^ e * A.coeff e bL / b)
      (fun e => z ^ e * A.coeff e (f * bL) / (C.x i * b)) ?_ (hbeta bL hbA hbM) hν (fun e => ?_) e
    · simp only [pow_zero, one_mul, RingAlphaBetaBallCriterion.coeff_zero_eq_self]; exact div_self hb0
    · exact MonomialScaledCoefficients.scaled_coeff_mul_div_mul_eq_sum_antidiagonal A z (C.x i) b f bL e

end Desingularization.LogResolution.FormalFlows

end PositiveCharacteristicStability

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LargeHahnField
open Desingularization.LogResolution.LocalMonomialization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {L : IntermediateField k Ω}

def toFormalFlow (A : FormalFlow L) : Desingularization.LogResolution.FormalFlows.PowerSeriesFlow L :=
  ⟨A.τ, A.τ0, A.cap, A.cap_pos, A.cap_lt, A.Sg, A.Sg_aff, A.Sg_co, A.D, A.tt, A.tt_mem, A.pb, A.span, A.poly, A.lawc,
    A.law_le, A.expansion_groupLawConst, A.law⟩

def ofFormalFlow (A : Desingularization.LogResolution.FormalFlows.PowerSeriesFlow L) : FormalFlow L :=
  ⟨A.τ, A.τ0, A.cap, A.cap_pos, A.cap_lt, A.Sg, A.Sg_aff, A.Sg_co, A.D, A.tt, A.tt_mem, A.pb, A.span, A.poly, A.lawc,
    A.law_le, A.map_lawConst_eq_C, A.law⟩

def toAutomorphismFamily {κ : Subfield Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κ L a) : Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.IsometricAutFixing L a := ⟨Φ.g, Φ.iso, Φ.apply_param_eq⟩

noncomputable def residueFieldCard (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Cardinal.{u} :=
  Cardinal.mk (IsLocalRing.ResidueField (normValuation Ω).valuationSubring)

theorem isCardinalSaturated_residueFieldCard (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsLargeHahnField k Ω) : Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.IsCardinalSaturated k Ω (residueFieldCard Ω) := by
  have h0 : Cardinal.aleph0 < residueFieldCard Ω := (le_max_right _ _).trans_lt hB.sm0
  refine ⟨fun M hM σ hσ => ?_, fun M hM n r hr => hB.gauss M (max_lt hM h0) n r hr⟩
  let M' : IntermediateField k Ω := M.toIntermediateField fun c => (bot_le : (⊥ : Subfield Ω) ≤ M) (hk c)
  obtain ⟨j, hj, hjσ⟩ := hB.ext M' (max_lt hM h0) (Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.algHomOfRingHom hk (L := M') σ) hσ
  exact ⟨j, hj, hjσ⟩

theorem isNormSurjective_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsNormSurjective Ω := by
  intro ρ hρ
  rcases hρ.eq_or_lt with rfl | h
  · exact ⟨0, norm_zero⟩
  obtain ⟨b, hb, -⟩ := hB.gauss ⊥ hB.sm0 1 (fun _ => ⟨ρ, hρ⟩) fun _ => h
  exact ⟨b 0, congrArg (fun x : ℝ≥0 => (x : ℝ)) (hb 0)⟩

theorem corank_eq_numParamCoords (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {κ : Subfield Ω} (C : ValuationChart (normValuation Ω) L) (hC : C.IsCenterOfFiniteType κ) : corank κ L = C.c := by
  have hκ : ∀ c ∈ κ, c ∈ L := by
    obtain ⟨B, hB, -⟩ := hC
    exact fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)
  have hL : ∀ f, f ∈ adjoin κ (L : Set Ω) ↔ f ∈ L := fun f =>
    ⟨fun hf => (adjoin_le_iff.2 (fun x hx => hx) :
      adjoin κ (L : Set Ω) ≤ L.toSubfield.toIntermediateField fun c : κ => hκ c c.2) hf, fun hf => subset_adjoin κ _ hf⟩
  exact (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.trdeg_eq_numCoords_add_residueTrdeg p hk C hC _ hL).2.2.symm

theorem isInUnitBall_normValuation_iff {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} :
    IsInUnitBall (normValuation Ω) S x π ↔ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall S x π := by
  constructor
  · rintro ⟨⟨θ, h1, h2⟩, h3⟩
    exact ⟨⟨θ, h1, h2⟩, h3⟩
  · rintro ⟨⟨θ, h1, h2⟩, h3⟩
    exact ⟨⟨⟨θ, (norm_nonneg _).trans (h2 0)⟩, h1, h2⟩, h3⟩

theorem mem_henselizationOver_of_mem [CompleteSpace Ω] {κ : Subfield Ω} {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ (normValuation Ω) F :=
  Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hf

end Desingularization.LogResolution.PushedBall.LargeHahnField
