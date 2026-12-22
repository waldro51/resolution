module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties

@[expose] public section

section KrullAkizuki

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion
universe u
open IsLocalRing Submodule

theorem exists_pow_mul_eq_pow_succ_mul_add {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [CommRing B] [IsDomain B] (ι : A →+* B) (hι : Function.Injective ι)
    (hfr : ∀ b : B, ∃ c d : A, d ≠ 0 ∧ ι d * b = ι c) (a : A) (ha0 : a ≠ 0) (ha : a ∈ maximalIdeal A) :
    ∃ m : ℕ, ∀ b : B, ∃ (b' : B) (u : A), ι a ^ m * b = ι a ^ (m + 1) * b' + ι u := by
  have hart : IsArtinian A (A ⧸ Ideal.span {a}) := (isFiniteLength_iff_isNoetherian_isArtinian.1
    (isFiniteLength_quotient_span_singleton (R := A) (mem_nonZeroDivisors_of_ne_zero ha0))).2
  let J : ℕ → Ideal A := fun n => (Ideal.span {ι a ^ n}).comap ι
  have hJ : ∀ {n m}, n ≤ m → J m ≤ J n := fun h =>
    Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h))
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := A) (M := A ⧸ Ideal.span {a})
    ⟨fun n => OrderDual.toDual (Submodule.map (mkQ (Ideal.span {a})) (J n)), fun n k h => map_mono (hJ h)⟩
  have hm' : ∀ n, m ≤ n → ∀ u ∈ J n, ∃ u' ∈ J (n + 1), ∃ w, u = u' + w * a := by
    intro n hn u hu
    have e : (Submodule.map (mkQ (Ideal.span {a})) (J n)) = Submodule.map (mkQ (Ideal.span {a})) (J (n + 1)) :=
      (hm n hn).symm.trans (hm (n + 1) (by omega))
    obtain ⟨u', hu', e'⟩ := e.le (mem_map_of_mem hu)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.eq _).1 e'.symm)
    exact ⟨u', hu', w, by rw [hw]; ring⟩
  have hιa : ι a ≠ 0 := fun e => ha0 (hι (by simpa using e))
  refine ⟨m, fun b => ?_⟩
  have step : ∀ n, m ≤ n → (∃ (b' : B) (u : A), ι a ^ (n + 1) * b = ι a ^ (n + 1 + 1) * b' + ι u) →
      ∃ (b' : B) (u : A), ι a ^ n * b = ι a ^ (n + 1) * b' + ι u := by
    rintro n hn ⟨b', u, e⟩
    obtain ⟨u', hu', w, rfl⟩ := hm' (n + 1) (by omega) u
      (Ideal.mem_span_singleton'.2 ⟨b - ι a * b', by linear_combination e⟩)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hu'
    refine ⟨b' + z, w, mul_left_cancel₀ hιa ?_⟩
    rw [map_add, map_mul, ← hz] at e
    linear_combination e
  obtain ⟨c, d, hd, e⟩ := hfr b
  have hrad : a ∈ (Ideal.span {d}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨h1, h2⟩
    have : P ≠ ⊥ := fun e => hd (by simpa [e] using h1)
    rw [eq_maximalIdeal (Ring.krullDimLE_one_iff_of_isPrime_bot.1 inferInstance P this h2)]
    exact ha
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hn
  have all : ∀ k, (∃ (b' : B) (u : A), ι a ^ (m + k) * b = ι a ^ (m + k + 1) * b' + ι u) →
      ∃ (b' : B) (u : A), ι a ^ m * b = ι a ^ (m + 1) * b' + ι u := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (step (m + k) (by omega) h)
  refine all n ⟨0, a ^ m * w * c, ?_⟩
  rw [pow_add, ← map_pow ι a n, ← hw]
  simp only [map_mul, map_pow, ← e]
  ring

theorem krull_akizuki {A B : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [CommRing B] [IsDomain B] (ι : A →+* B) (hι : Function.Injective ι)
    (hfr : ∀ b : B, ∃ c d : A, d ≠ 0 ∧ ι d * b = ι c) (x : A) (hx0 : x ≠ 0) (hx : x ∈ maximalIdeal A) :
    IsNoetherianRing B := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; exact fg_bot
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨c, d, hd, e⟩ := hfr y
  have inj : ∀ a : A, a ≠ 0 → ι a ≠ 0 := fun a ha e => ha (hι (by simpa using e))
  have hc : c ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (inj d hd) hy0 (by simpa using e)
  have haI : ι (c * x) ∈ I := by rw [map_mul, ← e]; exact I.mul_mem_right _ (I.mul_mem_left _ hy)
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_pow_succ_mul_add ι hι hfr (c * x) (mul_ne_zero hc hx0) (Ideal.mul_mem_left _ _ hx)
  have ha0 := inj _ (mul_ne_zero hc hx0)
  set a := ι (c * x)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian ((Ideal.span {a ^ m} * I).comap ι)
  have h1 : ∀ t ∈ (Ideal.span {a ^ m} * I).comap ι, ∃ z ∈ I, a ^ m * z = ι t := fun t ht =>
    Ideal.mem_span_singleton_mul.1 ht
  choose! σ hσ using h1
  refine ⟨insert a (T.image σ), le_antisymm ?_ fun z hz => ?_⟩
  · rw [Ideal.span_le]
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hz
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · exact haI
    · exact (hσ t (hT ▸ subset_span ht)).1
  · set N := Ideal.span ((insert a (T.image σ) : Finset B) : Set B)
    obtain ⟨b', u, e⟩ := hm z
    have hu : u ∈ (Ideal.span {a ^ m} * I).comap ι := Ideal.mem_span_singleton_mul.2
      ⟨z - a * b', sub_mem hz (I.mul_mem_right _ haI), by linear_combination e⟩
    have h2 : (Ideal.span {a ^ m} * I).comap ι ≤ (Ideal.span {a ^ m} * N).comap ι := by
      conv_lhs => rw [← hT]
      rw [span_le]
      intro t ht
      exact Ideal.mem_span_singleton_mul.2 ⟨σ t, Ideal.subset_span (by
        simp only [Finset.coe_insert, Finset.coe_image]; exact Or.inr ⟨t, ht, rfl⟩), (hσ t (hT ▸ subset_span ht)).2⟩
    obtain ⟨z', hz', e'⟩ := Ideal.mem_span_singleton_mul.1 (h2 hu)
    have : z = b' * a + z' := mul_left_cancel₀ (pow_ne_zero m ha0) (by linear_combination e - e')
    rw [this]
    exact add_mem (N.mul_mem_left _ (Ideal.subset_span (by simp))) hz'

open IsLocalRing Submodule

def IsFractionFieldOf {K : Type u} [Field K] (S : Subring K) : Prop := ∀ z : K, ∃ c ∈ S, ∃ d ∈ S, d ≠ 0 ∧ d * z = c

theorem IsFractionFieldOf.mono {K : Type u} [Field K] {S T : Subring K} (h : S ≤ T) (H : IsFractionFieldOf S) : IsFractionFieldOf T := fun z =>
  let ⟨c, hc, d, hd, e⟩ := H z
  ⟨c, h hc, d, h hd, e⟩

theorem exists_dvr_valuation_lt_one_of_not_isUnit {K : Type u} [Field K] (S : Subring K) [IsNoetherianRing S] (hS : IsFractionFieldOf S) (x : S)
    (hx0 : x ≠ 0) (hx : ¬ IsUnit x) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ S ≤ V.toSubring ∧ V.valuation (x : K) < 1 := by
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {x}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hPp : P.IsPrime := hP.isPrime
  let A := LocalSubring.ofPrime S P
  have hSA : S ≤ A.toSubring := LocalSubring.le_ofPrime S P
  have hN : IsNoetherianRing A.toSubring := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hD : Ring.KrullDimLE 1 A.toSubring := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height P]
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  obtain ⟨V, hAV, hl⟩ := A.exists_le_valuationSubring
  have hxm : algebraMap S A.toSubring x ∈ maximalIdeal A.toSubring :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x).2 (hP.1.2 (Ideal.mem_span_singleton_self x))
  have hx0' : algebraMap S A.toSubring x ≠ 0 := fun e =>
    have e' := congrArg Subtype.val e
    hx0 (Subtype.ext e')
  have hV : IsNoetherianRing V := krull_akizuki (A := A.toSubring) (B := V) (Subring.inclusion hAV)
    (Subring.inclusion_injective hAV) (fun b => by
      obtain ⟨c, hc, d, hd, h0, e⟩ := hS.mono hSA b
      exact ⟨⟨c, hc⟩, ⟨d, hd⟩, fun e => h0 (congrArg Subtype.val e), Subtype.ext e⟩) _ hx0' hxm
  have hm : (Subring.inclusion hAV (algebraMap S A.toSubring x) : V) ∈ maximalIdeal V :=
    fun hu => hxm (hl.1 _ hu)
  have hnf : ¬ IsField V := by
    rw [isField_iff_maximalIdeal_eq]
    intro e
    rw [e] at hm
    have e' := congrArg Subtype.val (Ideal.mem_bot.1 hm)
    exact hx0 (Subtype.ext e')
  exact ⟨V, ((IsDiscreteValuationRing.TFAE V hnf).out 1 0).1 (inferInstance : ValuationRing V), hSA.trans hAV,
    (V.valuation_lt_one_iff _).1 hm⟩

theorem exists_dvr_valuation_lt_one_of_finset {K : Type u} [Field K] (R : Subring K) [IsNoetherianRing R] (hR : IsFractionFieldOf R)
    (V₀ : ValuationSubring K) (h : R ≤ V₀.toSubring) (T : Finset K) (hT : ∀ t ∈ T, V₀.valuation t < 1)
    (t₀ : K) (ht₀ : t₀ ∈ T) (h0 : t₀ ≠ 0) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ R ≤ V.toSubring ∧ ∀ t ∈ T, V.valuation t < 1 := by
  classical
  obtain ⟨x, hx, hmax⟩ := T.exists_max_image V₀.valuation ⟨t₀, ht₀⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hmax t₀ ht₀)
  let S : Subalgebra R K := Algebra.adjoin R (insert x (T.image (· / x)) : Finset K)
  have hN : IsNoetherianRing S.toSubring := isNoetherianRing_of_fg (S := S) ⟨_, rfl⟩
  have hRS : R ≤ S.toSubring := fun r hr => S.algebraMap_mem ⟨r, hr⟩
  have hSV : ∀ z ∈ S, z ∈ V₀ := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hz
      rcases hz with rfl | ⟨t, ht, rfl⟩
      · exact (V₀.valuation_le_one_iff _).1 (hT _ hx).le
      · rw [← V₀.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hmax t ht) zero_le
    | algebraMap r => exact h r.2
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  have hxS : x ∈ S.toSubring := Algebra.subset_adjoin (by simp)
  obtain ⟨V, h1, h2, h3⟩ := exists_dvr_valuation_lt_one_of_not_isUnit S.toSubring (hR.mono hRS) ⟨x, hxS⟩
    (fun e => hx0 (congrArg Subtype.val e)) (fun hu => by
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have e : x * y = 1 := congrArg Subtype.val hy
      have := congrArg V₀.valuation e
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_lt_of_le (hT x hx) ((V₀.valuation_le_one_iff _).2 (hSV _ y.2))).ne this)
  refine ⟨V, h1, hRS.trans h2, fun t ht => ?_⟩
  have : t / x ∈ V := h2 (Algebra.subset_adjoin (by
    simp only [Finset.coe_insert, Finset.coe_image]; exact Or.inr ⟨t, ht, rfl⟩))
  rw [← div_mul_cancel₀ t hx0, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 this) zero_le h3

theorem exists_dvr_dominating_not_mem {K : Type u} [Field K] (R : Subring K) [IsLocalRing R] [IsNoetherianRing R] [IsFractionRing R K]
    [IsIntegrallyClosed R] (f : K) (hf : f ∉ R) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ R ≤ V.toSubring ∧
      (∀ x : R, x ∈ maximalIdeal R → V.valuation (x : K) < 1) ∧ f ∉ V := by
  classical
  have hR : IsFractionFieldOf R := fun z => by
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have : (d : K) ≠ 0 := fun e => nonZeroDivisors.ne_zero hd (Subtype.ext e)
    exact ⟨c, c.2, d, d.2, this, mul_div_cancel₀ _ this⟩
  have hf0 : f ≠ 0 := fun e => hf (e ▸ R.zero_mem)
  have hI : IsIntegrallyClosedIn (LocalSubring.mk R).toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := R) K).1 inferInstance
  obtain ⟨V₀, ⟨h1, hl⟩, h2⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := LocalSubring.mk R) hf
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal R)
  obtain ⟨V, a1, a2, a3⟩ := exists_dvr_valuation_lt_one_of_finset R hR V₀ h1 (insert f⁻¹ (T.image Subtype.val)) (fun t ht => by
    simp only [Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨t, ht, rfl⟩
    · exact V₀.inv_mem_nonunits_iff.2 (Or.inr h2)
    · have : t ∈ maximalIdeal R := hT ▸ subset_span ht
      exact (V₀.valuation_lt_one_iff (Subring.inclusion h1 t)).1 fun hu => this (hl.1 _ hu))
    f⁻¹ (by simp) (inv_ne_zero hf0)
  refine ⟨V, a1, a2, fun x hx => ?_, (V.inv_mem_nonunits_iff.1 (a3 _ (by simp))).resolve_left hf0⟩
  have : maximalIdeal R ≤ (maximalIdeal V).comap (Subring.inclusion a2) := by
    conv_lhs => rw [← hT]
    rw [span_le]
    intro t ht
    exact (V.valuation_lt_one_iff (Subring.inclusion a2 t)).2
      (a3 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)))
  exact (V.valuation_lt_one_iff (Subring.inclusion a2 x)).1 (this hx)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion

end KrullAkizuki

section DominatingDVRPoint

section RealValuationPoint

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped WithZero NNReal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem nnreal_one_lt_two : (1 : ℝ≥0) < 2 := one_lt_two

section
variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K]

noncomputable def realValuation (x : K) : ℝ :=
  ((WithZeroMulInt.toNNReal (ne_zero_of_lt nnreal_one_lt_two)
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K x) : ℝ≥0) : ℝ)

variable {A}

theorem realValuation_mul (x y : K) : realValuation (K := K) A (x * y) = realValuation A x * realValuation A y := by
  simp only [realValuation, map_mul, NNReal.coe_mul]

theorem realValuation_one : realValuation (K := K) A 1 = 1 := by
  simp only [realValuation, map_one, NNReal.coe_one]

theorem realValuation_nonneg (x : K) : 0 ≤ realValuation A x := NNReal.coe_nonneg _

theorem realValuation_eq_zero_iff (x : K) : realValuation A x = 0 ↔ x = 0 := by
  simp only [realValuation, NNReal.coe_eq_zero, map_eq_zero]

theorem withZeroMulInt_toReal_mono {a b : ℤᵐ⁰} (h : a ≤ b) :
    ((WithZeroMulInt.toNNReal (ne_zero_of_lt nnreal_one_lt_two) a : ℝ≥0) : ℝ) ≤
      ((WithZeroMulInt.toNNReal (ne_zero_of_lt nnreal_one_lt_two) b : ℝ≥0) : ℝ) :=
  NNReal.coe_le_coe.2 ((WithZeroMulInt.toNNReal_strictMono nnreal_one_lt_two).monotone h)

theorem realValuation_add_le_max (x y : K) : realValuation A (x + y) ≤ max (realValuation A x) (realValuation A y) := by
  have h := Valuation.map_add ((IsDiscreteValuationRing.maximalIdeal A).valuation K) x y
  rcases le_total ((IsDiscreteValuationRing.maximalIdeal A).valuation K x)
    ((IsDiscreteValuationRing.maximalIdeal A).valuation K y) with h' | h'
  · rw [max_eq_right h'] at h
    exact (withZeroMulInt_toReal_mono h).trans (le_max_right _ _)
  · rw [max_eq_left h'] at h
    exact (withZeroMulInt_toReal_mono h).trans (le_max_left _ _)

theorem realValuation_le_one_iff (x : K) : realValuation A x ≤ 1 ↔ ∃ a : A, algebraMap A K a = x := by
  constructor
  · intro h
    apply IsDiscreteValuationRing.exists_lift_of_le_one
    have h' : WithZeroMulInt.toNNReal (ne_zero_of_lt nnreal_one_lt_two)
        ((IsDiscreteValuationRing.maximalIdeal A).valuation K x) ≤
        WithZeroMulInt.toNNReal (ne_zero_of_lt nnreal_one_lt_two) 1 := by
      rw [map_one]; exact_mod_cast h
    exact (WithZeroMulInt.toNNReal_strictMono nnreal_one_lt_two).le_iff_le.1 h'
  · rintro ⟨a, rfl⟩
    have := withZeroMulInt_toReal_mono (valuation_le_one (K := K) (IsDiscreteValuationRing.maximalIdeal A) a)
    simpa [realValuation] using this

noncomputable def pointOfDVR (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) : SeminormPoint k K where
  R := ⊤
  v := realValuation A
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := realValuation_nonneg
  one := realValuation_one
  mul := fun x _ y _ => realValuation_mul x y
  add := fun x _ y _ => realValuation_add_le_max x y
  triv := fun c => (realValuation_le_one_iff _).2 (hk c)
  supp := fun x _ => by
    rw [realValuation_eq_zero_iff]
    exact ⟨fun h hu => hu.2.1 h, fun h => by by_contra h0; exact h ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

end

theorem mem_support_of_support_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by rw [hw]; exact Algebra.mem_top

theorem hasCenter_of_subset_of_inv_not_mem {w : SeminormPoint k K} (hw : w.R = ⊤) {O : Set K} (hO : ∀ x, w.v x ≤ 1 ↔ x ∈ O)
    {R : Subalgebra k K} (hRO : (R : Set K) ⊆ O) (hnon : ∀ f ∈ R, ¬ IsUnitIn R f → f ≠ 0 → f⁻¹ ∉ O) :
    w.HasCenterOn R := by
  refine ⟨by rw [hw]; exact le_top, fun f hf => ⟨(hO f).2 (hRO hf), ?_⟩⟩
  have h1 : ∀ x : K, x ≠ 0 → w.v x * w.v x⁻¹ = 1 := fun x hx => by
    rw [← w.mul _ (mem_support_of_support_eq_top hw _) _ (mem_support_of_support_eq_top hw _), mul_inv_cancel₀ hx, w.one]
  constructor
  · intro hlt hu
    have h2 := (hO _).2 (hRO hu.2.2)
    have h3 := h1 f hu.2.1
    nlinarith [w.nonneg f, w.nonneg f⁻¹]
  · intro hu
    by_cases h0 : f = 0
    · subst h0
      have : w.v 0 = 0 := (w.supp 0 (mem_support_of_support_eq_top hw 0)).2 (fun h => h.2.1 rfl)
      rw [this]; norm_num
    · have hgt : 1 < w.v f⁻¹ := lt_of_not_ge fun h => hnon f hf hu h0 ((hO _).1 h)
      have h3 := h1 f h0
      nlinarith [w.nonneg f, w.nonneg f⁻¹]

theorem exists_seminormPoint_of_valuationSubring (V : ValuationSubring K) [IsDiscreteValuationRing V] (hk : ∀ c : k, algebraMap k K c ∈ V) :
    ∃ w : SeminormPoint k K, w.R = ⊤ ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ V :=
  ⟨pointOfDVR (A := V) (fun c => ⟨⟨_, hk c⟩, rfl⟩), rfl, fun x => (realValuation_le_one_iff x).trans
    ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩⟩

theorem isFractionSubalgebra_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsFractionSubalgebra O := fun x => by
  rcases hO x with h | h
  · exact ⟨x, h, 1, O.one_mem, one_ne_zero, (div_one x).symm⟩
  · by_cases hx : x = 0
    · exact ⟨0, O.zero_mem, 1, O.one_mem, one_ne_zero, by simp [hx]⟩
    · exact ⟨1, O.one_mem, x⁻¹, h, inv_ne_zero hx, by rw [one_div, inv_inv]⟩

theorem exists_seminormPoint_of_isValuationSubalgebra (O : Subalgebra k K) (hO : IsValuationSubalgebra O) [IsDiscreteValuationRing O] :
    ∃ w : SeminormPoint k K, w.R = ⊤ ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ O := by
  have := LocalSubalgebras.isFractionRing_of_isFractionSubalgebra (isFractionSubalgebra_of_isValuationSubalgebra hO)
  exact ⟨pointOfDVR (A := O) (fun c => ⟨algebraMap k O c, rfl⟩), rfl, fun x => (realValuation_le_one_iff x).trans
    ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩⟩

def toSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : Subalgebra k K :=
  { V.toSubring.toSubsemiring with algebraMap_mem' := h }

def toSubalgebraRingEquiv (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : V ≃+* toSubalgebra V h where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isDiscreteValuationRing_toSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) [IsDiscreteValuationRing V] :
    IsDiscreteValuationRing (toSubalgebra V h) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (toSubalgebraRingEquiv V h)

theorem isValuationSubalgebra_toSubalgebra (V : ValuationSubring K) (h : ∀ c : k, algebraMap k K c ∈ V) : IsValuationSubalgebra (toSubalgebra V h) :=
  fun x => V.mem_or_inv_mem x

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion

end RealValuationPoint

section DominatingDVRPoint

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates IsLocalRing Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_dvr_dominating_valuation_lt_one_on_finset (R : Subring K) [IsLocalRing R] [IsNoetherianRing R] [IsFractionRing R K]
    (V₀ : ValuationSubring K) (h : R ≤ V₀.toSubring) (hl : ∀ x : R, x ∈ maximalIdeal R → V₀.valuation (x : K) < 1)
    (S : Finset K) (hS : ∀ t ∈ S, V₀.valuation t < 1) (t₀ : K) (ht₀ : t₀ ∈ S) (h0 : t₀ ≠ 0) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ R ≤ V.toSubring ∧
      (∀ x : R, x ∈ maximalIdeal R → V.valuation (x : K) < 1) ∧ ∀ t ∈ S, V.valuation t < 1 := by
  classical
  have hR : IsFractionFieldOf R := fun z => by
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have : (d : K) ≠ 0 := fun e => nonZeroDivisors.ne_zero hd (Subtype.ext e)
    exact ⟨c, c.2, d, d.2, this, mul_div_cancel₀ _ this⟩
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal R)
  obtain ⟨V, a1, a2, a3⟩ := exists_dvr_valuation_lt_one_of_finset R hR V₀ h (S ∪ T.image Subtype.val) (fun t ht => by
    simp only [Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ht | ⟨t, ht, rfl⟩
    · exact hS t ht
    · exact hl t (hT ▸ subset_span ht)) t₀ (Finset.mem_union_left _ ht₀) h0
  refine ⟨V, a1, a2, fun x hx => ?_, fun t ht => a3 t (Finset.mem_union_left _ ht)⟩
  have : maximalIdeal R ≤ (maximalIdeal V).comap (Subring.inclusion a2) := by
    conv_lhs => rw [← hT]
    rw [span_le]
    intro t ht
    exact (V.valuation_lt_one_iff (Subring.inclusion a2 t)).2
      (a3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  exact (V.valuation_lt_one_iff (Subring.inclusion a2 x)).1 (this hx)

theorem isLocalRing_and_isNoetherianRing_of_isPoint {R : Subalgebra k K} (hR : IsPoint R) :
    IsLocalRing R.toSubring ∧ IsNoetherianRing R.toSubring ∧ IsFractionRing R.toSubring K ∧
      IsIntegrallyClosed R.toSubring := by
  obtain ⟨hL, -, -, hN, hF, hI, -⟩ := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
  exact ⟨LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hL, hN, hF, hI⟩

theorem mem_maximalIdeal_of_not_isUnitIn {R : Subalgebra k K} (hL : IsLocalRing R.toSubring) {x : K} (hx : x ∈ R) (hu : ¬ IsUnitIn R x) :
    (⟨x, hx⟩ : R.toSubring) ∈ maximalIdeal R.toSubring := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun h => hu ((LocalSubalgebras.isUnitIn_coe_iff_isUnit (⟨x, hx⟩ : R)).2 h)

theorem inv_not_mem_of_valuation_lt_one {V : ValuationSubring K} {x : K} (hx : x ≠ 0) (h : V.valuation x < 1) : x⁻¹ ∉ V := by
  intro hi
  have e : V.valuation x * V.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact (mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 hi)).ne e

theorem valuation_lt_one_of_inv_not_mem {V : ValuationSubring K} {x : K} (hx : x ∈ V) (h : x⁻¹ ∉ V) : V.valuation x < 1 := by
  refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 hx) fun e => h ?_
  rw [← V.valuation_le_one_iff, map_inv₀, e, inv_one]

theorem exists_dvr_valuationSubring_dominating_not_mem {R : Subalgebra k K} (hR : IsPoint R) {f : K} (hf : f ∉ R) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ (R : Set K) ⊆ V ∧
      (∀ x ∈ R, ¬ IsUnitIn R x → V.valuation x < 1) ∧ f ∉ V := by
  obtain ⟨h1, h2, h3, h4⟩ := isLocalRing_and_isNoetherianRing_of_isPoint hR
  obtain ⟨V, a1, a2, a3, a4⟩ := exists_dvr_dominating_not_mem R.toSubring f hf
  exact ⟨V, a1, fun x hx => a2 hx, fun x hx hu => a3 ⟨x, hx⟩ (mem_maximalIdeal_of_not_isUnitIn h1 hx hu), a4⟩

theorem toFun_lt_one_of_inv_not_mem {w : SeminormPoint k K} (hw : w.R = ⊤) {O : Set K} (hO : ∀ x, w.v x ≤ 1 ↔ x ∈ O) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : w.v x < 1 := by
  have h1 : w.v x * w.v x⁻¹ = 1 := by
    rw [← w.mul _ (mem_support_of_support_eq_top hw _) _ (mem_support_of_support_eq_top hw _), mul_inv_cancel₀ hx, w.one]
  have hgt : 1 < w.v x⁻¹ := lt_of_not_ge fun h' => h ((hO _).1 h')
  nlinarith [w.nonneg x, w.nonneg x⁻¹]

theorem exists_seminormPoint_hasCenter_of_dominating_dvr {R : Subalgebra k K} (V : ValuationSubring K) [IsDiscreteValuationRing V] (hRV : (R : Set K) ⊆ V)
    (hdom : ∀ x ∈ R, ¬ IsUnitIn R x → V.valuation x < 1) :
    ∃ w : SeminormPoint k K, w.R = ⊤ ∧ w.HasCenterOn R ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ V := by
  obtain ⟨w, hw, hv⟩ := exists_seminormPoint_of_valuationSubring (k := k) V (fun c => hRV (R.algebraMap_mem c))
  exact ⟨w, hw, hasCenter_of_subset_of_inv_not_mem hw hv hRV fun f hf hu h0 => inv_not_mem_of_valuation_lt_one h0 (hdom f hf hu), hv⟩

open Classical in
noncomputable def trivialPoint : SeminormPoint k K where
  R := ⊤
  v := fun x => if x = 0 then 0 else 1
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := fun x => by split_ifs <;> norm_num
  one := by simp
  mul := fun x _ y _ => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  add := fun x _ y _ => by
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, if_false]
      split_ifs <;> norm_num
  triv := fun c => by split_ifs <;> norm_num
  supp := fun x _ => by
    by_cases hx : x = 0
    · simp only [hx, if_true, true_iff]; exact fun h => h.2.1 rfl
    · simp only [hx, if_false, one_ne_zero, false_iff, not_not]; exact ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

open Classical in
theorem trivialPoint_le_one (x : K) : (trivialPoint : SeminormPoint k K).v x ≤ 1 := by
  simp only [trivialPoint]; split_ifs <;> norm_num

theorem trivialPoint_support_and_hasCenter : (trivialPoint : SeminormPoint k K).R = ⊤ ∧ (trivialPoint : SeminormPoint k K).HasCenterOn ⊤ :=
  ⟨rfl, hasCenter_of_subset_of_inv_not_mem (O := Set.univ) rfl (fun x => iff_of_true (trivialPoint_le_one x) trivial) (Set.subset_univ _)
    fun f _ hu h0 _ => hu ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeCriterion

end DominatingDVRPoint

end DominatingDVRPoint

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates IsLocalRing Submodule
universe u

namespace ValuativeCriterion
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_ne_zero_not_isUnitIn {R : Subalgebra k K} (hR : IsPoint R) (hne : R ≠ ⊤) : ∃ g ∈ R, g ≠ 0 ∧ ¬ IsUnitIn R g := by
  by_contra h
  push_neg at h
  apply hne
  rw [eq_top_iff]
  intro x _
  obtain ⟨-, -, hF, -⟩ := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
  rw [div_eq_mul_inv]
  exact mul_mem ha (h b hb hb0).2.2

theorem exists_isValuationSubalgebra_dvr_dominates {R : Subalgebra k K} (hR : IsPoint R) (hne : R ≠ ⊤) :
    ∃ O, IsValuationSubalgebra O ∧ IsDiscreteValuationRing O ∧ Dominates O R := by
  obtain ⟨g, hg, hg0, hgu⟩ := exists_ne_zero_not_isUnitIn hR hne
  have hf : g⁻¹ ∉ R := fun h => hgu ⟨hg, hg0, h⟩
  obtain ⟨V, h1, h2, h3, -⟩ := exists_dvr_valuationSubring_dominating_not_mem hR hf
  have hk : ∀ c : k, algebraMap k K c ∈ V := fun c => h2 (R.algebraMap_mem c)
  exact ⟨toSubalgebra V hk, isValuationSubalgebra_toSubalgebra V hk, isDiscreteValuationRing_toSubalgebra V hk, fun x hx => h2 hx,
    fun x hx => ⟨h2 hx.1, fun hu => inv_not_mem_of_valuation_lt_one hu.2.1 (h3 x hx.1 hx.2) hu.2.2⟩⟩

theorem exists_seminormPoint_hasCenter_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) (hD : IsDiscreteValuationRing O) :
    ∃ w : SeminormPoint k K, w.R = ⊤ ∧ w.HasCenterOn O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1 := by
  obtain ⟨w, hw, hv⟩ := exists_seminormPoint_of_isValuationSubalgebra O hO
  exact ⟨w, hw, hasCenter_of_subset_of_inv_not_mem hw hv subset_rfl fun f hf hu h0 hi => hu ⟨hf, h0, hi⟩,
    fun x => (hv x).symm⟩

theorem exists_seminormPoint_hasCenter {R : Subalgebra k K} (hR : IsPoint R) : ∃ w : SeminormPoint k K, w.R = ⊤ ∧ w.HasCenterOn R := by
  by_cases hne : R = ⊤
  · subst hne
    exact ⟨trivialPoint, trivialPoint_support_and_hasCenter⟩
  · obtain ⟨O, hO, hD, hdom⟩ := exists_isValuationSubalgebra_dvr_dominates hR hne
    obtain ⟨w, hw, hc, -⟩ := exists_seminormPoint_hasCenter_of_isValuationSubalgebra hO hD
    exact ⟨w, hw, hasCenter_of_dominates hc hdom⟩

theorem mem_iff_forall_seminormPoint_le_one {R : Subalgebra k K} {f : K} (hR : IsPoint R) :
    f ∈ R ↔ ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn R → w.v f ≤ 1 := by
  refine ⟨fun hf w _ hc => (hc.2 f hf).1, fun h => by_contra fun hf => ?_⟩
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_dvr_valuationSubring_dominating_not_mem hR hf
  obtain ⟨w, hw, hc, hv⟩ := exists_seminormPoint_hasCenter_of_dominating_dvr V h2 h3
  exact h4 ((hv f).1 (h w hw hc))

def toValuationSubring (O : Subalgebra k K) (hO : IsValuationSubalgebra O) : ValuationSubring K :=
  { O.toSubring with mem_or_inv_mem' := hO }

theorem valuation_lt_one_of_mem_nonUnitsIn {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {x : K} (h : x ∈ nonUnitsIn O) :
    (toValuationSubring O hO).valuation x < 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_one
  · exact valuation_lt_one_of_inv_not_mem h.1 fun hi => h.2 ⟨h.1, hx, hi⟩

theorem toFun_pos_of_ne_zero {w : SeminormPoint k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  refine lt_of_le_of_ne (w.nonneg x) fun e => ?_
  have := (w.supp x (mem_support_of_support_eq_top hw x)).1 e.symm
  exact this ⟨mem_support_of_support_eq_top hw x, hx, mem_support_of_support_eq_top hw _⟩

theorem mem_integralClosureIdeal_iff_forall_seminormPoint (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) {R : Subalgebra k K} {T : Set K} {f : K} (hR : IsPoint R)
    (hT : T.Finite) (hT0 : ∃ g ∈ T, g ≠ 0) :
    (f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T ↔ ∀ w : SeminormPoint k K, w.R = ⊤ → w.HasCenterOn R → ∃ g ∈ T, w.v f ≤ w.v g) := by
  classical
  obtain ⟨g1, hg1, hg10⟩ := hT0
  constructor
  · intro hf w hw hc
    obtain ⟨g₀, hg₀, hmax⟩ := hT.toFinset.exists_max_image w.v ⟨g1, hT.mem_toFinset.2 hg1⟩
    rw [Set.Finite.mem_toFinset] at hg₀
    exact ⟨g₀, hg₀, hI.norm hc (fun x _ => mem_support_of_support_eq_top hw x) (mem_support_of_support_eq_top hw f) hf (w.nonneg g₀)
      fun g hg => hmax g (hT.mem_toFinset.2 hg)⟩
  · intro h
    by_contra hf
    obtain ⟨hL, -⟩ := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint hR
    rw [hI.val_dom hL] at hf
    push_neg at hf
    obtain ⟨O, hO, hdom, hfO⟩ := hf
    obtain ⟨g0, hg0, hsp⟩ := (hB.val hO).2.2 T hT ⟨g1, hg1⟩
    have memsp : ∀ t ∈ T, ∃ o ∈ O, t = o * g0 := fun t ht => by
      have : t ∈ spanIn O {g0} := by
        rw [← hsp]
        exact subset_span ht
      obtain ⟨o, ho⟩ := mem_span_singleton.1 this
      exact ⟨o, o.2, ho.symm⟩
    have hg00 : g0 ≠ 0 := by
      rintro rfl
      obtain ⟨o, -, e⟩ := memsp g1 hg1
      exact hg10 (by rw [e, mul_zero])
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hfO (zero_mem (span O T))
    have hfg : f / g0 ∉ O := fun h => hfO (by
      rw [show (spanIn O T) = spanIn O {g0} from hsp]
      exact mem_span_singleton.2 ⟨⟨f / g0, h⟩, show f / g0 * g0 = f from div_mul_cancel₀ f hg00⟩)
    have hgf : g0 / f ∈ O := by
      rcases hO (f / g0) with h' | h'
      · exact absurd h' hfg
      · rwa [inv_div] at h'
    let V₀ := toValuationSubring O hO
    have hS : ∀ t ∈ hT.toFinset.image (· / f), V₀.valuation t < 1 := by
      intro t ht
      simp only [Finset.mem_image, Set.Finite.mem_toFinset] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      obtain ⟨o, ho, rfl⟩ := memsp t ht
      rw [mul_div_assoc, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((V₀.valuation_le_one_iff _).2 ho) zero_le
        (valuation_lt_one_of_inv_not_mem hgf (by rw [inv_div]; exact hfg))
    obtain ⟨h1, h2, h3, h4⟩ := isLocalRing_and_isNoetherianRing_of_isPoint hR
    obtain ⟨V, a1, a2, a3, a4⟩ := exists_dvr_dominating_valuation_lt_one_on_finset R.toSubring V₀ (fun x hx => hdom.1 hx)
      (fun x hx => valuation_lt_one_of_mem_nonUnitsIn hO (hdom.2 ⟨x.2, fun hu =>
        (mem_maximalIdeal _).1 hx ((LocalSubalgebras.isUnitIn_coe_iff_isUnit (⟨x, x.2⟩ : R)).1 hu)⟩))
      (hT.toFinset.image (· / f)) hS (g0 / f) (Finset.mem_image.2 ⟨g0, hT.mem_toFinset.2 hg0, rfl⟩)
      (div_ne_zero hg00 hf0)
    obtain ⟨w, hw, hc, hv⟩ := exists_seminormPoint_hasCenter_of_dominating_dvr (R := R) V (fun x hx => a2 hx)
      (fun x hx hu => a3 ⟨x, hx⟩ (mem_maximalIdeal_of_not_isUnitIn h1 hx hu))
    obtain ⟨g, hg, hle⟩ := h w hw hc
    have hlt : w.v (g / f) * w.v f < w.v f := by
      by_cases hg0' : g = 0
      · rw [hg0', zero_div, (w.supp 0 (mem_support_of_support_eq_top hw 0)).2 (fun h => h.2.1 rfl), zero_mul]
        exact toFun_pos_of_ne_zero hw hf0
      · have := toFun_lt_one_of_inv_not_mem hw hv (div_ne_zero hg0' hf0)
          (inv_not_mem_of_valuation_lt_one (div_ne_zero hg0' hf0)
            (a4 _ (Finset.mem_image.2 ⟨g, hT.mem_toFinset.2 hg, rfl⟩)))
        nlinarith [toFun_pos_of_ne_zero hw hf0]
    rw [← w.mul _ (mem_support_of_support_eq_top hw _) _ (mem_support_of_support_eq_top hw _), div_mul_cancel₀ g hf0] at hlt
    linarith

end ValuativeCriterion

theorem valuativeCriterion (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) : ValuativeCriterion k where
  dvr := fun hR hne => ValuativeCriterion.exists_isValuationSubalgebra_dvr_dominates hR hne
  ofDvr := fun hO hD => ValuativeCriterion.exists_seminormPoint_hasCenter_of_isValuationSubalgebra hO hD
  ex := fun hR => ValuativeCriterion.exists_seminormPoint_hasCenter hR
  test := fun hR hT hT0 => ValuativeCriterion.mem_integralClosureIdeal_iff_forall_seminormPoint hB hI hR hT hT0
  mem := fun hR => ValuativeCriterion.mem_iff_forall_seminormPoint_le_one hR

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
