module

public import Desingularization.LogResolution.StableChartRefinement.CorankZeroToricRefinement
public import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
public import Desingularization.LogResolution.StableChartRefinement.FormalFlowRadius
public import Desingularization.LogResolution.StableChartRefinement.ChartValuationBounds
public import Desingularization.LogResolution.StableChartRefinement.FormalFlow
public import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
public import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation
public import Desingularization.LogResolution.StableChartRefinement.TorusInvariantField
public import Desingularization.LogResolution.StableChartRefinement.StabilizingChartTheorem
public import Desingularization.LogResolution.StableChartRefinement.TranslationFromCoordinates
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
public import Desingularization.LogResolution.StableChartRefinement.FlowGaussExtension
public import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyExtension
public import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
public import Desingularization.LogResolution.StableTranslationCharts.StableChartDescentAllGrounds

@[expose] public section

section StabilizingChartCorankZero

universe u
namespace Desingularization.LogResolution.PushedBall
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem stabilizingChartTheoremCorankZero_of_torusInvariant (hAx : FormalFlowRadiusProperties k Ω) (hSA : ScaledCoeffsIntegralOfStable k Ω) (hUnitScaledCoeff : ExistsScaledCoeffUnitOfMonomialWitness k Ω)
    (hExistsStableToricRefinement : ExistsStableRefinementOfCorankZero k Ω (normValuation Ω)) (hStabilityCriteria : StabilityProperties k Ω) (hTor : TorusInvariantIsGaussExtension k Ω) : StabilizingChartTheoremCorankZero k Ω :=
  stabilizingChartTheoremCorankZero_of_toricRefinement k Ω hAx hSA hUnitScaledCoeff hExistsStableToricRefinement hStabilityCriteria hTor fun hBig =>
    Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.toricRefinement_of_isTrivialOn fun c hc => NNReal.eq (by simpa using hBig.triv c hc)

end Desingularization.LogResolution.PushedBall

end StabilizingChartCorankZero

section ScaledCoeffsIntegral

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem scaledCoeffsIntegralOfStable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ScaledCoeffsIntegralOfStable k Ω := by
  intro κ _ _ _ _ L N a A z j Φ C hF hG hax _ hst hA₀ hSg hz hz1
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact Desingularization.LogResolution.FormalFlows.ringAlphaOfStable_of_charP p hk κ L N a (toFormalFlow A) z j Φ.g C hF hG Φ.iso hax hst hA₀ hSg hz hz1

end Desingularization.LogResolution.PushedBall

end ScaledCoeffsIntegral

section RescaledExpansion

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

namespace ExistsScaledCoeffUnitOfMonomialWitness
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

def IsPrincipalUnit (P : PowerSeries Ω) : Prop :=
  PowerSeries.constantCoeff P = 1 ∧ ∀ n, 0 < n → ‖PowerSeries.coeff n P‖ < 1

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem IsPrincipalUnit.norm_coeff_le_one {P : PowerSeries Ω} (hP : IsPrincipalUnit P) (n : ℕ) : ‖PowerSeries.coeff n P‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hP.1, norm_one]
  · exact (hP.2 n hn).le

theorem isPrincipalUnit_one : IsPrincipalUnit (1 : PowerSeries Ω) := by
  refine ⟨map_one _, fun n hn => ?_⟩
  rw [PowerSeries.coeff_one, if_neg hn.ne']
  simp

theorem IsPrincipalUnit.mul {P Q : PowerSeries Ω} (hP : IsPrincipalUnit P) (hQ : IsPrincipalUnit Q) : IsPrincipalUnit (P * Q) := by
  refine ⟨by rw [map_mul, hP.1, hQ.1, one_mul], fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_one _ _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos p.1 with h0 | h0
  · have : 0 < p.2 := by omega
    rw [mul_comm]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hQ.2 _ this) (hP.norm_coeff_le_one _)
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hP.2 _ h0) (hQ.norm_coeff_le_one _)

def principalUnitSubmonoid : Submonoid (PowerSeries Ω) where
  carrier := {P | IsPrincipalUnit P}
  one_mem' := isPrincipalUnit_one
  mul_mem' := fun ha hb => IsPrincipalUnit.mul ha hb

theorem IsPrincipalUnit.of_mul {F A : PowerSeries Ω} (hFA : IsPrincipalUnit (F * A)) (hA : IsPrincipalUnit A) : IsPrincipalUnit F := by
  have h0 : PowerSeries.constantCoeff F = 1 := by
    have := hFA.1
    rwa [map_mul, hA.1, mul_one] at this
  refine ⟨h0, fun n hn => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc := PowerSeries.coeff_mul n F A
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j A),
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA.1,
      mul_one] at hc
    have hrest : ‖∑ i ∈ Finset.range n, PowerSeries.coeff i F * PowerSeries.coeff (n - i) A‖ < 1 := by
      refine norm_sum_lt_one _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul]
      have hFi : ‖PowerSeries.coeff i F‖ ≤ 1 := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, norm_one]
        · exact (ih i hi hi0).le
      rw [mul_comm]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hA.2 _ (by omega)) hFi
    have : PowerSeries.coeff n F = PowerSeries.coeff n (F * A) +
        -(∑ i ∈ Finset.range n, PowerSeries.coeff i F * PowerSeries.coeff (n - i) A) := by
      rw [hc]; ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hFA.2 n hn) (by rwa [norm_neg]))

end ExistsScaledCoeffUnitOfMonomialWitness

namespace ExistsScaledCoeffUnitOfMonomialWitness
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : ‖y‖ ≤ 1 := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hy'
  have h1 : ‖g‖₊ ≤ 1 := hB.2.1 g hg
  have h2 : ‖h‖₊ = 1 := hh
  have h2' : ‖h‖ = 1 := by rw [← coe_nnnorm, h2, NNReal.coe_one]
  rw [norm_div, h2', div_one]
  exact_mod_cast h1

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : y ∈ L := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, hhB, _, rfl⟩ := hy'
  exact (hB.2.2 _).2 ⟨g, hg, h, hhB, rfl⟩

noncomputable def rescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) : L →+* PowerSeries Ω :=
  (PowerSeries.rescale z).comp ((PowerSeries.map L.val.toRingHom).comp A.τ.toRingHom)

theorem coeff_rescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) (n : ℕ) :
    PowerSeries.coeff n (rescaledExpansion A z g) = z ^ n * A.coeff n g := by
  simp [rescaledExpansion, PowerSeries.coeff_rescale, PowerSeries.coeff_map, FormalFlow.coeff, axisCoeff]

theorem coeff_zero_rescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) :
    PowerSeries.coeff 0 (rescaledExpansion A z g) = g := by
  rw [coeff_rescaledExpansion, pow_zero, one_mul, FormalFlow.coeff, axisCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    A.τ0]

noncomputable def normalizedRescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) : L →* PowerSeries Ω where
  toFun g := PowerSeries.C (R := Ω) ((g : Ω)⁻¹) * rescaledExpansion A z g
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul]
    push_cast
    rw [mul_inv, map_mul]
    ring

theorem coeff_normalizedRescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) (n : ℕ) :
    PowerSeries.coeff n (normalizedRescaledExpansion A z g) = (g : Ω)⁻¹ * (z ^ n * A.coeff n g) := by
  show PowerSeries.coeff n (PowerSeries.C (R := Ω) ((g : Ω)⁻¹) * rescaledExpansion A z g) = _
  rw [PowerSeries.coeff_C_mul, coeff_rescaledExpansion]

theorem isPrincipalUnit_normalizedRescaledExpansion {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (g : L) (hg0 : (g : Ω) ≠ 0)
    (hlt : ∀ n, 0 < n → ‖z ^ n * A.coeff n g‖ < ‖(g : Ω)‖) : IsPrincipalUnit (normalizedRescaledExpansion A z g) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_normalizedRescaledExpansion, pow_zero, one_mul]
    have := coeff_zero_rescaledExpansion A z g
    rw [coeff_rescaledExpansion, pow_zero, one_mul] at this
    rw [this, inv_mul_cancel₀ hg0]
  · rw [coeff_normalizedRescaledExpansion, norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 hg0), mul_one]
    exact hlt n hn

theorem zpow_mul_pow_toNat_neg {x : Ω} (hx : x ≠ 0) (a : ℤ) : x ^ a * x ^ (-a).toNat = x ^ a.toNat := by
  have h : x ^ a = x ^ a.toNat / x ^ (-a).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hx, Int.toNat_sub_toNat_neg]
  rw [h, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

end ExistsScaledCoeffUnitOfMonomialWitness

open Desingularization.LogResolution.PushedBall.ExistsScaledCoeffUnitOfMonomialWitness in
theorem existsScaledCoeffUnitOfMonomialWitness {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : ExistsScaledCoeffUnitOfMonomialWitness k Ω := by
  intro _ L A C z hα f e he hf hnorm
  by_contra hβ
  have hR : ∀ g : L, (g : Ω) ∈ C.R → ∀ n, 0 < n → ‖z ^ n * A.coeff n g‖ < 1 := by
    intro g hg n hn
    exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.1 g hg n)) fun h1 => hβ ⟨g, n, hn, Or.inl ⟨hg, h1⟩⟩
  have hX : ∀ i (g : L), (g : Ω) = C.x i → ∀ n, 0 < n → ‖z ^ n * A.coeff n g / C.x i‖ < 1 := by
    intro i g hg n hn
    exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.2 i g hg n)) fun h1 => hβ ⟨g, n, hn, Or.inr ⟨i, hg, h1⟩⟩
  obtain ⟨u, huR, hu1, a, hfa⟩ := hf
  have hu1' : ‖u‖ = 1 := by
    have h : ‖u‖₊ = 1 := hu1
    rw [← coe_nnnorm, h, NNReal.coe_one]
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1'
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  let uL : L := ⟨u, mem_of_mem_centerRing C huR⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hf0 : (f : Ω) ≠ 0 := by
    rw [hfa]
    exact mul_ne_zero hu0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i))
  have heq : f * ∏ i, xL i ^ (-a i).toNat = uL * ∏ i, xL i ^ (a i).toNat := by
    apply Subtype.ext
    push_cast
    rw [hfa, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => zpow_mul_pow_toNat_neg (hx0 i) (a i))
  have hgu : IsPrincipalUnit (normalizedRescaledExpansion A z uL) := isPrincipalUnit_normalizedRescaledExpansion A z uL hu0 fun n hn => by
    show ‖z ^ n * A.coeff n uL‖ < ‖u‖
    rw [hu1']
    exact hR uL huR n hn
  have hgx : ∀ i, IsPrincipalUnit (normalizedRescaledExpansion A z (xL i)) := fun i => isPrincipalUnit_normalizedRescaledExpansion A z (xL i) (hx0 i) fun n hn => by
    have := hX i (xL i) rfl n hn
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hx0 i))] at this
    exact this
  have hprod : ∀ m : Fin C.r → ℕ, IsPrincipalUnit (∏ i, normalizedRescaledExpansion A z (xL i) ^ m i) := fun m =>
    Submonoid.prod_mem (principalUnitSubmonoid (Ω := Ω)) fun i _ => Submonoid.pow_mem (principalUnitSubmonoid (Ω := Ω)) (hgx i) _
  have hN := congrArg (normalizedRescaledExpansion A z) heq
  simp only [map_mul, map_prod, map_pow] at hN
  have hf' : IsPrincipalUnit (normalizedRescaledExpansion A z f) := IsPrincipalUnit.of_mul (hN ▸ hgu.mul (hprod _)) (hprod _)
  have := hf'.2 e he
  rw [coeff_normalizedRescaledExpansion, norm_mul, norm_inv, hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hf0)] at this
  exact lt_irrefl _ this

end Desingularization.LogResolution.PushedBall

end RescaledExpansion

section StabilizingChartInduction

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

theorem stabilizingChartTheorem_of_forall_atCorank {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (h : ∀ c, StabilizingChartTheoremAtCorank k Ω c) : StabilizingChartTheorem k Ω := by
  intro κg p _ _ _ _ _ hB K₀ j T hE hA hLevelUnique hV hF
  exact h (corank κg (adjoinTuple K₀ T)) κg p hB K₀ j T hE hA hLevelUnique hV hF rfl

theorem stabilizingChartTheoremAtCorank_of_corankZero_of_corankSucc {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hb : StabilizingChartTheoremCorankZero k Ω) (hs : StabilizingChartTheoremCorankSucc k Ω) : ∀ c, StabilizingChartTheoremAtCorank k Ω c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases c with _ | c
    · exact hb
    · exact hs c fun c' hc' => ih c' (Nat.lt_succ_of_le hc')

theorem stabilizingChartTheoremAtCorank_realHahnSeries (hb : StabilizingChartTheoremCorankZeroHahn.{u}) (hs : StabilizingChartTheoremCorankSuccHahn.{u}) :
    Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => ∀ c, StabilizingChartTheoremAtCorank k (Desingularization.AbsorbingWords.RealHahnSeries κ) c := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact stabilizingChartTheoremAtCorank_of_corankZero_of_corankSucc (hb k κ p hrk) (hs k κ p hrk)

theorem stabilizingChartTheorem_realHahnSeries (hb : StabilizingChartTheoremCorankZeroHahn.{u}) (hs : StabilizingChartTheoremCorankSuccHahn.{u}) :
    Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ _ => StabilizingChartTheorem k (Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  intro k κ _ _ _ _ _ p _ _ hrk
  exact stabilizingChartTheorem_of_forall_atCorank (stabilizingChartTheoremAtCorank_realHahnSeries hb hs k κ p hrk)

end Desingularization.LogResolution.PushedBall

end StabilizingChartInduction

section CoordinateTranslation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem existsTranslationOfCoordinateTranslation (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsTranslationOfCoordinateTranslation k Ω := by
  intro _ _ K Ax
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  let σ : Desingularization.LogResolution.FormalFlows.TaylorTranslationChart.RegularLogChart K := ⟨Ax.σ.r, Ax.σ.c, Ax.σ.s, Ax.σ.x, Ax.σ.y, Ax.σ.W, Ax.σ.R,
    Ax.σ.aff, Ax.σ.x_mem, Ax.σ.y_mem, Ax.σ.W_mem, Ax.σ.max_eq, Ax.σ.res_pb, Ax.σ.res_pind,
    Ax.σ.pb⟩
  obtain ⟨A, h1, h2, h3⟩ := Desingularization.LogResolution.FormalFlows.existsTranslationOfChartTranslation_of_charP p hk K
    ⟨σ, Ax.l, Ax.τ, Ax.id0, Ax.translation_coordinate, Ax.cap, Ax.cap_pos, Ax.cap_lt⟩
  refine ⟨ofFormalFlow A, h1, h2, fun κ ⟨B, hB, hR⟩ => ⟨B, hB, ?_⟩⟩
  change (A.Sg : Set Ω) = _
  rw [h3]
  exact hR

end Desingularization.LogResolution.PushedBall

end CoordinateTranslation

universe u
namespace Desingularization.LogResolution.PushedBall

theorem stabilizingChartTheorem_corankZero_hahn : StabilizingChartTheoremCorankZeroHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc =>
    NNReal.eq (by simpa using hB.triv c hc)
  exact stabilizingChartTheoremCorankZero_of_torusInvariant k _ (formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne k _ (existsChartExpNegEpsEqOne k _)) (scaledCoeffsIntegralOfStable k _) existsScaledCoeffUnitOfMonomialWitness
    (HahnFieldRefinements.existsStableRefinementOfCorankZero_of_isLargeHahnField hB) (stabilityProperties hw) (torusInvariant_isGaussExtension hw)

def StableTranslationChartOfInduction : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ [Fact p.Prime] [CharP k p], IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  StabilizingChartTheorem k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FamiliesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ExistsTranslationOfCoordinateTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.LogResolution.StableCharts.ExistsStableTranslationChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)

theorem existsStableTranslationChart_of_corankSucc_of_induction (hStep : StabilizingChartTheoremCorankSuccHahn.{u}) (hStableChartOfInduction : StableTranslationChartOfInduction.{u}) : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk
  obtain ⟨hB, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact hStableChartOfInduction k κ p hrk hB (stabilizingChartTheorem_realHahnSeries stabilizingChartTheorem_corankZero_hahn hStep k κ p hrk) (formalFlowRadiusProperties_of_existsChartExpNegEpsEqOne k _ (existsChartExpNegEpsEqOne k _))
    (Desingularization.LogResolution.AdditiveWords.familiesExtend k _) (flowExtendsToGaussExtension k _) (existsTranslationOfCoordinateTranslation k _)

end Desingularization.LogResolution.PushedBall
