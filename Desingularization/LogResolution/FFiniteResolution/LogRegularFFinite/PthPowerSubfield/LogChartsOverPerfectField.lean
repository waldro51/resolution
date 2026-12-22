module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesGenerate
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
public import Desingularization.LogResolution.LogChartAlgebra.NormalizedBlowupCharts
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogMonomialNonunit
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
public import Desingularization.LogResolution.LogChartAlgebra.AdjoinMonomialsFG
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorCoeffsInSpan
public import Desingularization.CommutativeAlgebra.Saturation
public import Desingularization.CommutativeAlgebra.StarSubdivisionDefs
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.LogCoordinatesReparametrization
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.SplitMonoidChart
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.GoodPointNormality
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.RegularPointIsGood
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.OpenRegularLocus
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorusBlowupGood
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ExponentSubmonoid
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ChartUnitExponentFaceClosure
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.NormalizationFiniteness
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.FaceComplementPrime
public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ChartPointOfFace

@[expose] public section

section LogChartRingSaturation

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

namespace AdjoinMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem isGeneratedByPthPowersAndMonomials_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) {Q Q' : AddSubmonoid (Fin r → ℤ)} (y : Fin c → K)
    (W : Fin d → K) (hQQ' : Q ≤ Q') (hG : IsGeneratedByPthPowersAndMonomials A e Q y W) : IsGeneratedByPthPowersAndMonomials (adjoinMonomials A e Q') e Q' y W := by
  have hAS : (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ adjoinMonomials A e Q', x = a ^ ringExpChar K} ∪
      {f | ∃ a ∈ Q', f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W) := by
    intro x hx
    refine Subring.closure_mono ?_ (hG hx)
    rintro z (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | hy) | hW)
    · exact Or.inl (Or.inl (Or.inl ⟨a, le_adjoinMonomials A e Q' ha, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨a, hQQ' ha, rfl⟩))
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hW
  intro x hx
  have h1 : x ∈ Subring.closure (Set.range (algebraMap k K) ∪ ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) := by
    rw [← Algebra.adjoin_eq_ring_closure]; exact hx
  refine (Subring.closure_le.2 ?_) h1
  rintro z (⟨c, rfl⟩ | hzA | ⟨a, ha, rfl⟩)
  · exact hAS (A.algebraMap_mem c)
  · exact hAS hzA
  · exact Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))

theorem generatesField_adjoinMonomials (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (hA : GeneratesField A) :
    GeneratesField (adjoinMonomials A e Q') := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA x
  exact ⟨a, le_adjoinMonomials A e Q' ha, b, le_adjoinMonomials A e Q' hb, hb0, hx⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := hR
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end AdjoinMonomials
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.AdjoinMonomials

theorem logChartRingAdjoinSaturated_of_localizationAxioms (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (hCG : WeakLogChartRingPointsGood k)
    (hNG : GoodPointIsNormalOfFG k) : LogChartRingAdjoinSaturated k := by
  intro K _ _ π π' A r c d e Q Q' y W a₀ hLC hQQ' hQ'fg hsat' hrad
  show IsNormal (adjoinMonomials A e Q') ∧ IsLogChartRing π' (adjoinMonomials A e Q') e Q' y W a₀
  obtain ⟨hchart, -, -, hQ, ⟨hPA, hG⟩, hpd, ha₀, hord, -⟩ := hLC
  have hFG : (adjoinMonomials A e Q').FG := adjoinMonomials_fg A e Q' hchart.1 hQ'fg
  have hFrac : GeneratesField (adjoinMonomials A e Q') := generatesField_adjoinMonomials A e Q' hchart.2.1
  have hP' : monomialSubalgebra (k := k) e Q' y W ≤ adjoinMonomials A e Q' := monomialSubalgebra_le_adjoinMonomials A e y W hPA
  have hG' : IsGeneratedByPthPowersAndMonomials (adjoinMonomials A e Q') e Q' y W := isGeneratedByPthPowersAndMonomials_adjoinMonomials A e y W hQQ' hG
  have hord' := exists_nsmul_sub_mem_of_le hQ hQQ' hord
  have hQ' := closure_eq_top_of_le hQ hQQ'
  have hNF : IsWeakLogChartRing π' (adjoinMonomials A e Q') e Q' y W a₀ :=
    ⟨⟨hFG, hFrac⟩, hQ'fg, hsat', hQ', ⟨hP', hG'⟩, hpd, hQQ' ha₀, hord', hrad⟩
  have hnorm : IsNormal (adjoinMonomials A e Q') := by
    intro x hx
    refine hB.mem_local.2 fun R hR => ?_
    exact hNG K π' (adjoinMonomials A e Q') R hFG hFrac hR (hCG K π' (adjoinMonomials A e Q') r c d e Q' y W a₀ hNF R hR) x
      (isIntegral_of_le (le_of_mem_spec hR) hx)
  exact ⟨hnorm, ⟨hFG, hFrac, hnorm⟩, hQ'fg, hsat', hQ', ⟨hP', hG'⟩, hpd, hQQ' ha₀, hord', hrad⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end LogChartRingSaturation

section MonomialIsUnitMulLogMonomial

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialFormTaylor
universe u

theorem monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.BirationalAlgebra.LocalizationAxioms k) (hTP : TaylorMapExistsUnique k)
    (hML : TaylorStableIdealIsMonomial k) : MonomialIsUnitMulLogMonomial k := by
  intro K _ _ π R hpt C m hm
  obtain ⟨τ, h0, hτ, -⟩ := (hTP K π R hpt C).1 1
  have hR := coeffsIn_taylorMap_of_mem hTP hpt C τ h0 hτ
  have hcm := coeffsIn_spanIn_taylor_of_mem_monomials hB hpt C τ h0 hτ hR hm
  have hI : ∀ f ∈ Desingularization.LogRegularModels.spanIn R {m}, CoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ f) :=
    coeffsIn_spanIn_of_forall_mem τ.toRingHom hR (T := {m}) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcm)
  have hSpanSubsetRing : Desingularization.LogRegularModels.spanIn R {m} ⊆ R := fun f hf => MonomialForms.mem_of_mem_spanIn (Set.singleton_subset_iff.2 hm.1) hf
  have hgen := hML K π R hpt C τ (Desingularization.LogRegularModels.spanIn R {m}) h0 hτ hSpanSubsetRing (MonomialForms.spanIn_spanIn R {m}) hI
  have hmS : m ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R {m} ∩ {x | ∃ a ∈ C.Q, x = laurentMonomial C.e a}) := by
    rw [← hgen]
    exact MonomialForms.mem_spanIn_singleton_self R m
  obtain ⟨s, ⟨-, a, ha, rfl⟩, hu⟩ := exists_mem_isUnitIn_div_of_mem_spanIn C hm.2.1 Set.inter_subset_left hmS
  exact ⟨a, ha, hu⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end MonomialIsUnitMulLogMonomial

section WeakLogChartRingPointsGood

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
universe u

theorem weakLogChartRingPointsGood (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    WeakLogChartRingPointsGood k := by
  intro K _ _ π A r c d e Q y W a₀ hL R hR
  obtain ⟨⟨hA, -⟩, hfg, hsat, hgen, ⟨hPA, hLG⟩, hdim, ha₀, hord, hrad⟩ := hL
  obtain ⟨C, -⟩ := PIndependentReparametrization.exists_logCoordinatesFFinite_reparametrization (p := p) π A r c d e Q y W a₀ hA hfg hsat hgen hPA hLG hdim ha₀ hord
    hrad R hR
  exact ⟨C⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end WeakLogChartRingPointsGood

section LogCoordUnitMonomialExponent

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

theorem logCoordUnitMonomialExponentZero_of_logCoordPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : LogCoordPBasisTaylorIntegral k) : LogCoordUnitMonomialExponentZero k := by
  intro K _ _ π R hR C a ha
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  obtain ⟨hgen, hpb, -⟩ := hA K π R hR C
  have ht0 := ne_zero_of_isPBasis hpb
  by_contra h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hrep := isSumOfPowMulMonomials_of_mem_closure ht0 R.toSubring (exponentSubmonoid C.Q C.c C.d) _
    (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators (R : Set K) C.e C.Q C.y C.W (ringExpChar K) x hx).imp_left
      fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
    (fun x hx => hgen (Subalgebra.mem_toSubring.1 hx)) (a i).natAbs (laurentMonomial C.e a) ha.1
  obtain ⟨s, hs, hsum⟩ := hrep
  have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb (a i).natAbs s (Sum.elim a 0) (by rw [intMonomial_logCoordinates_sumElim_zero]; exact hsum)
  have hyR : ∀ j, C.y j ∈ R := fun j => by
    have : C.y j ∈ Desingularization.LogRegularModels.nonUnits R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact this.1
  have hN : intMonomial (logCoordinates C.e C.y C.W) (Sum.elim a 0) ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [hcl, C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    refine multiset_sum_mem _ fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    have hzf := Multiset.mem_filter.1 hz
    obtain ⟨hz1, hzQ, hzpos⟩ := hs z hzf.1
    have hne : (fun i => z.2 (Sum.inl i)) ≠ 0 := by
      intro h
      have e := hzf.2 (Sum.inl i)
      rw [show z.2 (Sum.inl i) = 0 from congrFun h i, Sum.elim_inl, zero_sub, dvd_neg] at e
      refine hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e ?_)
      rw [Int.natAbs_natCast]; exact Nat.lt_pow_self hprime.one_lt
    have hm : laurentMonomial C.e (fun i => z.2 (Sum.inl i)) ∈ Submodule.span R
        ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) :=
      Submodule.subset_span (Or.inl ⟨_, hzQ, hne, rfl⟩)
    have hrest := prod_pow_mem_of_nonneg R C.y C.W hyR C.res.1 z.2 hzpos
    have := Submodule.smul_mem _ (⟨z.1 ^ ringExpChar K ^ (a i).natAbs * _, R.mul_mem (R.pow_mem hz1 _) hrest⟩ : R) hm
    simp only [powMulMonomial]; rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]
    convert this using 1
    rw [Subalgebra.smul_def]; ring
  exact hN.2 (by rw [intMonomial_logCoordinates_sumElim_zero]; exact ha)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end LogCoordUnitMonomialExponent

section LogChartRingPointsGood

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.BirationalAlgebra.LogCharts.GoodLogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonomialMatrix MvPowerSeries Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
universe u

theorem derivation_eq_zero_of_isGeneratedByPthPowersAndMonomials {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (A : Subalgebra k K) (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} (hLG : IsGeneratedByPthPowersAndMonomials A e Q y W)
    (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (he : ∀ i, D (e i : K) = 0) (hy : ∀ i, D (y i) = 0)
    (hW : ∀ i, D (W i) = 0) : D = 0 := by
  have hpw : ∀ x : K, D (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hA : ∀ x ∈ A, D x = 0 := by
    intro x hx
    have hx' := hLG hx
    rw [ringExpChar.eq K p] at hx'
    clear hx
    induction hx' using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact hpw a
      · exact derivation_laurentMonomial_eq_zero D e he a
      · exact hy i
      · exact hW i
    | zero => exact D.map_zero
    | one => exact D.map_one_eq_zero
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | neg u _ hu => rw [map_neg, hu, neg_zero]
    | mul u v _ _ hu hv => rw [Derivation.leibniz, hu, hv, smul_zero, smul_zero, add_zero]
  ext f
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac f
  have h1 : D (a / b * b) = 0 := by rw [div_mul_cancel₀ _ hb0]; exact hA a ha
  rw [Derivation.leibniz, hA b hb, smul_zero, zero_add, smul_eq_mul] at h1
  rw [Derivation.zero_apply]
  exact (mul_eq_zero.1 h1).resolve_left hb0

theorem logChartRingPointsGood_of_logChartRingPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hLA : LogChartRingPBasisTaylorIntegral k) : LogChartRingPointsGood k := by
  intro K _ _ π A r c d e Q y W a₀ hL R hR
  have hL' := hL
  obtain ⟨⟨hfgA, hfrac, -⟩, hfg, hsat, hgen, ⟨hPA, hLG⟩, hdim, ha₀, hord, hrad⟩ := hL'
  obtain ⟨C, φ, h1, h2, h3, h4, htay⟩ := PIndependentReparametrization.exists_logCoordinatesFFinite_reparametrization (p := p) π A r c d e Q y W a₀ hfgA hfg hsat hgen
    hPA hLG hdim ha₀ hord hrad R hR
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact ⟨C, φ, h1, h2, h3, h4, htay (derivation_eq_zero_of_isGeneratedByPthPowersAndMonomials p A hfrac hLG) (hLA K π A r c d e Q y W a₀ hL).2⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end LogChartRingPointsGood

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

universe u

section
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ringExpChar_prime_and_charP : (ringExpChar k).Prime ∧ CharP k (ringExpChar k) := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos

theorem logCoordPBasisTaylorIntegral : LogCoordPBasisTaylorIntegral k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact logCoordPBasisTaylorIntegral_of_frobeniusFinite k (ringExpChar k)

theorem logChartRingPBasisTaylorIntegral : LogChartRingPBasisTaylorIntegral k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact logChartRingPBasisTaylorIntegral_of_frobeniusFinite k (ringExpChar k)

theorem goodPointHasLogChartRing : GoodPointHasLogChartRing k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral k (ringExpChar k) (logCoordPBasisTaylorIntegral k)

theorem weakLogChartRingPointsGood : WeakLogChartRingPointsGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.weakLogChartRingPointsGood k (ringExpChar k)

theorem taylorMapExistsUnique_of_existsUniqueTaylorMap (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k)) : TaylorMapExistsUnique k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.taylorMapExistsUnique_of_existsUniqueTaylorMap k (ringExpChar k) hT

theorem logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k)) : LogChartRingTaylorExistsUnique k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap k (ringExpChar k) hT

theorem logChartRingAdjoinSaturated_of_weakLogChartRingPointsGood (hCG : WeakLogChartRingPointsGood k) (hNG : GoodPointIsNormalOfFG k) : LogChartRingAdjoinSaturated k :=
  logChartRingAdjoinSaturated_of_localizationAxioms k (Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k) hCG hNG

theorem existsUniqueTaylorMap : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k) := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (ringExpChar k)

theorem taylorMapExistsUnique : TaylorMapExistsUnique k := taylorMapExistsUnique_of_existsUniqueTaylorMap k (existsUniqueTaylorMap k)

theorem logChartRingTaylorExistsUnique : LogChartRingTaylorExistsUnique k := logChartRingTaylorExistsUnique_of_existsUniqueTaylorMap k (existsUniqueTaylorMap k)

theorem monomialIsUnitMulLogMonomial_of_existsUniqueTaylorMap (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} (ringExpChar k)) (hML : TaylorStableIdealIsMonomial k) : MonomialIsUnitMulLogMonomial k :=
  monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial k (Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k) (taylorMapExistsUnique_of_existsUniqueTaylorMap k hT) hML

theorem monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial (hML : TaylorStableIdealIsMonomial k) : MonomialIsUnitMulLogMonomial k := monomialIsUnitMulLogMonomial_of_existsUniqueTaylorMap k (existsUniqueTaylorMap k) hML

theorem splitMonoidChartGood_of_goodPointIsNormalOfFG (hNG : GoodPointIsNormalOfFG k) : SplitMonoidChartGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @splitMonoidChartGood_of_frobeniusFinite k _ _ (ringExpChar k) _ _ (weakLogChartRingPointsGood k) hNG

theorem logChartRingAdjoinSaturated_of_goodPointIsNormalOfFG (hNG : GoodPointIsNormalOfFG k) : LogChartRingAdjoinSaturated k := logChartRingAdjoinSaturated_of_weakLogChartRingPointsGood k (weakLogChartRingPointsGood k) hNG

theorem goodPointIsNormalOfFG : GoodPointIsNormalOfFG k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact goodPointIsNormalOfFG_of_charP k (ringExpChar k)

theorem splitMonoidChartGood : SplitMonoidChartGood k := splitMonoidChartGood_of_goodPointIsNormalOfFG k (goodPointIsNormalOfFG k)

theorem logChartRingAdjoinSaturated : LogChartRingAdjoinSaturated k := logChartRingAdjoinSaturated_of_goodPointIsNormalOfFG k (goodPointIsNormalOfFG k)

theorem taylorStableIdealIsMonomial : TaylorStableIdealIsMonomial k := taylorStableIdealIsMonomial_of_fFiniteCharPos k

theorem monomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k := monomialIsUnitMulLogMonomial_of_taylorStableIdealIsMonomial k (taylorStableIdealIsMonomial k)

theorem regularPointIsGood : RegularPointIsGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.regularPointIsGood k (ringExpChar k)

theorem sncIffRegularMonomialBoundary_of_pDegreeAddTrdeg (hPF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} (ringExpChar k)) : SncIffRegularMonomialBoundary k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.sncIffRegularMonomialBoundary_of_pDegreeAddTrdeg k (ringExpChar k) hPF

theorem torusBlowupGood_of_invariantPartIsLogChart (hHomogeneousLogCoordsExist : HomogeneousLogCoordinatesExist k) (hInvariantPartLogChart : InvariantPartIsLogChart k) : TorusBlowupGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact @torusBlowupGood_of_splitMonoidChartGood k _ _ (ringExpChar k) _ _ (splitMonoidChartGood k) hHomogeneousLogCoordsExist hInvariantPartLogChart

theorem logCoordUnitMonomialExponentZero : LogCoordUnitMonomialExponentZero k := logCoordUnitMonomialExponentZero_of_logCoordPBasisTaylorIntegral k (logCoordPBasisTaylorIntegral k)

theorem chartUnitExponentMemFaceClosure : ChartUnitExponentMemFaceClosure k := chartUnitExponentMemFaceClosure_of_logChartRingPBasisTaylorIntegral k (logChartRingPBasisTaylorIntegral k)

theorem freeCoordinatesEmptyOfMonomialRadical : FreeCoordinatesEmptyOfMonomialRadical k := freeCoordinatesEmptyOfMonomialRadical_of_monomialIsUnitMulLogMonomial k (logCoordPBasisTaylorIntegral k) (monomialIsUnitMulLogMonomial k)

theorem logChartRingPointsGood : LogChartRingPointsGood k := by
  have : Fact (ringExpChar k).Prime := ⟨(ringExpChar_prime_and_charP k).1⟩
  have := (ringExpChar_prime_and_charP k).2
  exact logChartRingPointsGood_of_logChartRingPBasisTaylorIntegral k (ringExpChar k) (logChartRingPBasisTaylorIntegral k)

theorem faceComplementSpanIsPrime : FaceComplementSpanIsPrime k := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.faceComplementSpanIsPrime k

theorem chartExistsPointOfFace : ChartExistsPointOfFace k := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.chartExistsPointOfFace k

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.GoodPointProperties
