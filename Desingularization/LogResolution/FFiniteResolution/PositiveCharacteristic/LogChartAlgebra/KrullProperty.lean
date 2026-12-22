module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HeightOneLocalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

section NormalHeightOneIntersection

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

namespace HeightOnePrimes

open IsLocalRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

theorem height_eq_one_of_mul_mem_span (P : Ideal R) [hP : P.IsPrime] (g u : R) (hg : g ∈ P)
    (hg0 : g ≠ 0) (hu : u ∉ P) (t : R → R) (ht : ∀ h ∈ P, u * h = t h * g) : P.height = 1 := by
  let Rp := Localization.AtPrime P
  have hmax : maximalIdeal Rp = Ideal.span {algebraMap R Rp g} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro h hh
      have hunit : IsUnit (algebraMap R Rp u) :=
        IsLocalization.map_units Rp (⟨u, hu⟩ : P.primeCompl)
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨hunit.unit⁻¹ * algebraMap R Rp (t h), ?_⟩
      rw [mul_assoc, ← map_mul, ← ht h hh, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hg
  have hnf : ¬ IsField Rp := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (IsLocalization.injective Rp P.primeCompl_le_nonZeroDivisors)).mpr hg0
  have hdvr : IsDiscreteValuationRing Rp :=
    ((IsDiscreteValuationRing.TFAE Rp hnf).out 1 5).mpr (⟨⟨_, hmax⟩⟩ : (maximalIdeal Rp).IsPrincipal)
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height P Rp
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h1
  exact_mod_cast h1.symm

theorem height_eq_one_of_mem_iff_mul_mem_span [IsIntegrallyClosed R] (F : Type u) [Field F] [Algebra R F]
    [IsFractionRing R F] (b c : R) (hb : b ≠ 0) (hc : c ∉ Ideal.span {b}) (P : Ideal R)
    [P.IsPrime] (hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {b}) : P.height = 1 := by
  have hex : ∀ h ∈ P, ∃ t, h * c = b * t := fun h hh => by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp ((hPc h).mp hh)
    exact ⟨t, by rw [← ht, mul_comm]⟩
  choose! t ht using hex
  have hbP : b ∈ P := (hPc b).mpr (Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩)
  by_cases hA : ∀ h ∈ P, t h ∈ P
  · exfalso
    have hb' : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
    set y := algebraMap R F c / algebraMap R F b with hydef
    have hy : ∀ h ∈ P, y * algebraMap R F h = algebraMap R F (t h) := by
      intro h hh
      rw [div_mul_eq_mul_div, div_eq_iff hb', ← map_mul, ← map_mul, mul_comm c, ht h hh, mul_comm]
    let N : Submodule R F := Submodule.map (Algebra.linearMap R F) P
    have hN : N ≠ ⊥ := fun h0 => hb' (by
      have hmem : algebraMap R F b ∈ N := ⟨b, hbP, rfl⟩
      rw [h0] at hmem
      exact (Submodule.mem_bot R).mp hmem)
    have hNfg : N.FG := (IsNoetherian.noetherian P).map _
    have hint : IsIntegral R y := isIntegral_of_smul_mem_submodule N hN hNfg y (by
      rintro n ⟨h, hh, rfl⟩
      refine ⟨t h, hA h hh, ?_⟩
      show algebraMap R F (t h) = y * algebraMap R F h
      rw [hy h hh])
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    apply hc
    rw [Ideal.mem_span_singleton']
    refine ⟨r, IsFractionRing.injective R F ?_⟩
    rw [map_mul, hr, hydef, div_mul_cancel₀ _ hb']
  · push Not at hA
    obtain ⟨g, hg, hu⟩ := hA
    have hg0 : g ≠ 0 := by
      rintro rfl
      have h0 := ht 0 hg
      rw [zero_mul, eq_comm, mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hb h0
      · exact hu (by rw [h0]; exact P.zero_mem)
    refine height_eq_one_of_mul_mem_span P g (t g) hg hg0 hu t ?_
    intro h hh
    apply mul_left_cancel₀ hb
    linear_combination (-h) * ht g hg + g * ht h hh

end HeightOnePrimes

theorem normalDomain_eq_iInf_localization_height_one : NormalEqInterHeightOneLocalizations.{u} := by
  intro R _ _ _ _ F _ _ _ x hx
  by_contra hxR
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb0
  have ha : a ∉ Ideal.span {b} := by
    intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    exact hxR ⟨r, by rw [← hr, map_mul, mul_div_cancel_right₀ _ hb']⟩
  have hm : (Ideal.Quotient.mk (Ideal.span {b}) a : R ⧸ Ideal.span {b}) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hm
  obtain ⟨hPp, z, hz⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {b} := by
    intro r
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hc : c ∉ Ideal.span {b} := fun h =>
    hPp.ne_top ((Ideal.eq_top_iff_one P).mpr ((hPc 1).mpr (by rwa [one_mul])))
  have h1 := HeightOnePrimes.height_eq_one_of_mem_iff_mul_mem_span F b c hb0 hc P hPc
  obtain ⟨a', b', hb'P, hab⟩ := hx P hPp h1
  apply hb'P
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton']
  refine ⟨a', IsFractionRing.injective R F ?_⟩
  rw [map_mul, map_mul, ← hab, div_mul_eq_mul_div, div_mul_cancel₀ _ hb', mul_comm]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end NormalHeightOneIntersection

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates IsLocalRing
universe u

namespace ValuativeCriterion
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_iff_forall_dvr_mem {R : Subalgebra k K} {x : K} (hR : IsPoint R) :
    x ∈ R ↔ ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → x ∈ ξ := by
  refine ⟨fun hx ξ hξ _ => LocalSubalgebras.le_of_mem_spec hξ hx, fun h => ?_⟩
  obtain ⟨-, -, -, hN, hF, hIC, -⟩ := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
  obtain ⟨a, ha⟩ := LogCharts.normalDomain_eq_iInf_localization_height_one R K x fun P hP h1 => by
    have h0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.height_bot] at h1
      exact zero_ne_one h1
    obtain ⟨a, b, hb, e⟩ :=
      (mem_localizationAt hP).1 (h (localizationAt R P) ⟨P, hP, rfl⟩ (isDiscreteValuationRing_localizationAt_of_height_le_one hR P h1.le h0))
    exact ⟨a, b, hb, by rw [e]; exact div_mul_cancel₀ _ (coe_ne_zero_of_notMem hb)⟩
  rw [ha]
  exact a.2

theorem finite_setOf_dvr_not_isUnitIn {A : Subalgebra k K} {f : K} (hA : IsNoetherianRing A) (hf : f ∈ A) (hf0 : f ≠ 0) :
    {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f}.Finite := by
  obtain ⟨f', rfl⟩ : ∃ f' : A, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  refine (((Ideal.span {f'}).finite_minimalPrimes_of_isNoetherianRing A).image (localizationAt A)).subset ?_
  rintro ξ ⟨⟨P, hP, rfl⟩, hD, hu⟩
  refine ⟨P, ?_, rfl⟩
  refine ⟨⟨hP, ?_⟩, fun Q hQ hQP => ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
  · intro a ha
    obtain ⟨n, y, hy⟩ := exists_dvd_pow_of_not_isUnit (D := localizationAt A P) (x := toLocalization A P f') (y := toLocalization A P a)
      (fun e => hf0 (congrArg Subtype.val e)) (not_isUnit_toLocalization_of_mem hP ha)
    have hy' : (a : K) ^ n = f' * (y : K) := congrArg Subtype.val hy
    obtain ⟨r, s, hs, e⟩ := (mem_localizationAt hP).1 y.2
    have hsQ : s ∉ Q := fun h => hs (hQP h)
    have key : s * a ^ n = f' * r := Subtype.ext (by
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul, hy', e]
      field_simp [coe_ne_zero_of_notMem hs])
    have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
    have hmem : s * a ^ n ∈ Q := key ▸ Q.mul_mem_right r hfQ
    exact hQ.1.mem_of_pow_mem n ((hQ.1.mem_or_mem hmem).resolve_left hsQ)

theorem isDiscreteValuationRing_iff_minimal_not_isUnitIn {R ξ : Subalgebra k K} {f : K} (hR : IsPoint R) (hf : f ∈ R) (hf0 : f ≠ 0)
    (hξ : ξ ∈ spec R) (hu : ¬ IsUnitIn ξ f) :
    IsDiscreteValuationRing ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ := by
  obtain ⟨P, hP, rfl⟩ := hξ
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  constructor
  · rintro hD ξ' ⟨q, hq, rfl⟩ hu'
    have hfq : toLocalization R P f' ∈ q := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hq _).2 hu'
    have hq0 : q ≠ ⊥ := fun e =>
      hf0 (by rw [e, Ideal.mem_bot] at hfq; exact congrArg Subtype.val hfq)
    have hqm : q = maximalIdeal _ :=
      eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance q hq0 hq)
    subst hqm
    exact localizationAt_maximalIdeal
  · intro h
    have hfP : f' ∈ P := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
    have hmin : P ∈ (Ideal.span {f'}).minimalPrimes := by
      refine ⟨⟨hP, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfP⟩,
        fun Q hQ hQP => ?_⟩
      have hspec : localizationAt R Q ∈ spec (localizationAt R P) :=
        LocalSubalgebras.mem_spec_of_le_of_le ⟨Q, hQ.1, rfl⟩ (le_localizationAt R P) (localizationAt_le_localizationAt_of_le hQ.1 hQP)
      have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
      have e := h _ hspec ((LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 _).1 hfQ)
      intro a ha
      have h1 := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP a).1 ha
      rw [← e] at h1
      exact (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 a).2 h1
    obtain ⟨-, -, -, hN, -⟩ := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
    exact isDiscreteValuationRing_localizationAt_of_height_le_one hR P (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hmin)
      (fun e => hf0 (by rw [e, Ideal.mem_bot] at hfP; exact congrArg Subtype.val hfP))

theorem exists_dvr_mem_spec_not_isUnitIn {R : Subalgebra k K} {f : K} (hR : IsPoint R) (hf : f ∈ nonUnitsIn R) (hf0 : f ≠ 0) :
    ∃ ξ ∈ spec R, IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f := by
  obtain ⟨-, -, -, hN, -⟩ := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf.1⟩, rfl⟩
  have hne : Ideal.span {f'} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun h => hf.2 ((LocalSubalgebras.isUnitIn_coe_iff_isUnit f').2 h)
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hPp := hP.isPrime
  have hfP : f' ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f')
  exact ⟨localizationAt R P, ⟨P, hPp, rfl⟩,
    isDiscreteValuationRing_localizationAt_of_height_le_one hR P (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
      (fun e => hf0 (by rw [e, Ideal.mem_bot] at hfP; exact congrArg Subtype.val hfP)),
    (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hPp f').1 hfP⟩

theorem isValuationSubalgebra_of_isDiscreteValuationRing {ξ : Subalgebra k K} (hF : IsFractionSubalgebra ξ) (hD : IsDiscreteValuationRing ξ) :
    IsValuationSubalgebra ξ := by
  have hV : ValuationRing ξ :=
    ((IsDiscreteValuationRing.TFAE ξ (IsDiscreteValuationRing.not_isField ξ)).out 1 2).1 hD
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨a, ha⟩ : ξ) ⟨b, hb⟩
  · right
    have hc' : a * (c : K) = b := congrArg Subtype.val hc
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hc'
      exact hb0 hc'.symm
    rw [inv_div, ← hc', mul_div_cancel_left₀ _ ha0]
    exact c.2
  · left
    have hc' : b * (c : K) = a := congrArg Subtype.val hc
    rw [← hc', mul_div_cancel_left₀ _ hb0]
    exact c.2

end ValuativeCriterion

theorem krullProperty (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) : KrullProperty k where
  mem := fun hR => ValuativeCriterion.mem_iff_forall_dvr_mem hR
  fin := fun hA hf hf0 => ValuativeCriterion.finite_setOf_dvr_not_isUnitIn hA hf hf0
  minimal := fun hR hf hf0 hξ hu => ValuativeCriterion.isDiscreteValuationRing_iff_minimal_not_isUnitIn hR hf hf0 hξ hu
  ex := fun hR hf hf0 => ValuativeCriterion.exists_dvr_mem_spec_not_isUnitIn hR hf hf0
  val := fun hF hD => ValuativeCriterion.isValuationSubalgebra_of_isDiscreteValuationRing hF hD

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
