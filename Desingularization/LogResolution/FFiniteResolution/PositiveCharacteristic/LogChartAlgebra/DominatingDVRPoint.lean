import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAkizuki
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization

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

theorem pointOfDVR_support (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) : (pointOfDVR hk).R = ⊤ := rfl
theorem pointOfDVR_toFun (hk : ∀ c : k, ∃ a : A, algebraMap A K a = algebraMap k K c) (x : K) :
    (pointOfDVR hk).v x = realValuation A x := rfl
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
