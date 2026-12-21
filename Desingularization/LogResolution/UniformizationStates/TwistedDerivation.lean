module

public import Desingularization.LogResolution.UniformizationStates.TaylorStarData
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

section ValueGroupCountability

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

theorem finite_image_valuation_of_finiteDimensional (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (V : Submodule k K) [FiniteDimensional k V] : (v '' (V : Set K)).Finite := by
  classical
  set T : Set ℝ≥0 := v '' (V : Set K) \ {0} with hT
  have hx : ∀ γ : T, ∃ x ∈ V, v x = γ := by
    intro γ; obtain ⟨x, hxV, hx⟩ := γ.2.1; exact ⟨x, hxV, hx⟩
  choose x hxV hxv using hx
  let f : T → V := fun γ => ⟨x γ, hxV γ⟩
  have hsm : ∀ (c : k) (z : K), v (c • z) = (if c = 0 then 0 else v z) := by
    intro c z
    split_ifs with hc
    · simp [hc]
    · rw [Algebra.smul_def, map_mul, hk c hc, one_mul]
  have hli : LinearIndependent k f := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    set s' := s.filter (fun j => g j ≠ 0)
    have hne : s'.Nonempty := ⟨i, by simp [s', hi, hgi]⟩
    obtain ⟨j, hj, hjmax⟩ := s'.exists_max_image (fun j : T => (j : ℝ≥0)) hne
    have hsum' : (∑ l ∈ s', g l • x l) = 0 := by
      have h1 := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, f] at h1
      rw [Finset.sum_filter_of_ne (p := fun j => g j ≠ 0) (fun l _ h hg => h (by simp [hg]))]
      exact h1
    have hj' : g j ≠ 0 := (Finset.mem_filter.1 hj).2
    have hv := Valuation.map_sum_eq_of_lt v (f := fun l => g l • x l) hj (fun l hl => by
      obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.1 hl
      have hlj : l ≠ j := by simpa using hl2
      have hgl : g l ≠ 0 := (Finset.mem_filter.1 hl1).2
      simp only [hsm, hgl, hj', if_false, hxv]
      exact lt_of_le_of_ne (hjmax l hl1) (fun h => hlj (Subtype.ext h)))
    rw [hsum', map_zero, hsm, if_neg hj', hxv] at hv
    exact j.2.2 hv.symm
  have hTfin : T.Finite := by
    have := hli.finite_of_isNoetherian
    exact Set.toFinite T
  apply (hTfin.union (Set.finite_singleton (0 : ℝ≥0))).subset
  intro γ hγ
  by_cases h0 : γ = 0
  · right; exact h0
  · left; exact ⟨hγ, h0⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

theorem countable_range_valuation_of_essFiniteType (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hE : Algebra.EssFiniteType k K) : (Set.range v).Countable := by
  classical
  obtain ⟨s, hloc⟩ := hE.cond
  set B := Algebra.adjoin k (s : Set K)
  let mon : ((s : Set K) →₀ ℕ) → K := fun m =>
    MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K)) (MvPolynomial.monomial m (1 : k))
  have hsub : (B : Set K) ⊆ ⋃ F : Finset ((s : Set K) →₀ ℕ),
      (Submodule.span k (mon '' (F : Set _)) : Set K) := by
    intro z hz
    have hz' : z ∈ (MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; simpa using hz
    obtain ⟨P, rfl⟩ := hz'
    refine Set.mem_iUnion.2 ⟨P.support, ?_⟩
    have he : (MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K))) P =
        ∑ m ∈ P.support, P.coeff m • mon m := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [show MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : k) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    change (MvPolynomial.aeval (R := k) (fun i : (s : Set K) => (i : K))) P ∈ _
    rw [he]
    exact Submodule.sum_mem _ (fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩))
  have hB : (v '' (B : Set K)).Countable := by
    refine Set.Countable.mono (Set.image_mono hsub) ?_
    rw [Set.image_iUnion]
    refine Set.countable_iUnion (fun F => ?_)
    have := FiniteDimensional.span_of_finite k (F.finite_toSet.image mon)
    exact (finite_image_valuation_of_finiteDimensional v hk _).countable
  refine (hB.image2 hB (fun a b => a / b)).mono ?_
  rintro γ ⟨z, rfl⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective
    ((IsUnit.submonoid K).comap (algebraMap B K)) z
  have hspec := IsLocalization.mk'_spec K x y
  have hy : v (algebraMap B K y) ≠ 0 := by
    have hu : IsUnit (algebraMap B K y) := y.2
    exact (Valuation.ne_zero_iff v).2 hu.ne_zero
  refine ⟨v (algebraMap B K x), ⟨_, (x : B).2, rfl⟩, v (algebraMap B K y), ⟨_, (y : B).2, rfl⟩, ?_⟩
  simp only
  rw [← hspec, map_mul, mul_div_assoc, div_self hy, mul_one]

theorem exists_mem_Ioo_val_mul_pow_injective (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1)
    (hE : Algebra.EssFiniteType k K) {a b : ℝ≥0} (hab : a < b) :
    ∃ ρ : ℝ≥0, a < ρ ∧ ρ < b ∧
      ∀ (x y : K) (i j : ℕ), x ≠ 0 → v x * ρ ^ i = v y * ρ ^ j → i = j := by
  set Bad : Set ℝ≥0 := ⋃ n : ℕ, ⋃ γ ∈ Set.range v, {ρ | ρ ^ (n + 1) = γ}
  have hBad : Bad.Countable := by
    refine Set.countable_iUnion (fun n => (countable_range_valuation_of_essFiniteType v hk hE).biUnion (fun γ _ => ?_))
    refine Set.Subsingleton.countable (fun r hr r' hr' => ?_)
    exact pow_left_injective (Nat.succ_ne_zero n) (hr.trans hr'.symm)
  have hI : ¬ (Set.Ioo a b).Countable := by
    intro h
    have h2 : ((fun r : ℝ≥0 => (r : ℝ)) '' Set.Ioo a b).Countable := h.image _
    have h3 : Set.Ioo (a : ℝ) b ⊆ (fun r : ℝ≥0 => (r : ℝ)) '' Set.Ioo a b := by
      intro t ht
      refine ⟨⟨t, le_trans a.2 ht.1.le⟩, ⟨?_, ?_⟩, rfl⟩
      · exact_mod_cast ht.1
      · exact_mod_cast ht.2
    have := (h2.mono h3)
    rw [Cardinal.Real.Ioo_countable_iff] at this
    exact absurd hab (not_lt.2 (by exact_mod_cast this))
  obtain ⟨ρ, hρI, hρB⟩ : ∃ ρ ∈ Set.Ioo a b, ρ ∉ Bad := by
    by_contra hc; push Not at hc; exact hI (hBad.mono hc)
  have hρ0 : 0 < ρ := pos_of_gt hρI.1
  refine ⟨ρ, hρI.1, hρI.2, fun x y i j hx h => ?_⟩
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx
  have hbad : ∀ d : ℕ, ∀ z : K, ρ ^ (d + 1) ≠ v z := fun d z hz =>
    hρB (Set.mem_iUnion.2 ⟨d, Set.mem_biUnion ⟨z, rfl⟩ hz⟩)
  rcases lt_trichotomy i j with hij | hij | hij
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hvy : v y ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h
      exact mul_ne_zero hvx (pow_ne_zero _ hρ0.ne') h
    refine hbad d (x / y) ?_
    rw [map_div₀, eq_div_iff hvy]
    have h' : v x * ρ ^ i = (v y * ρ ^ (d + 1)) * ρ ^ i := by rw [h]; ring
    rw [mul_comm]; exact (mul_right_cancel₀ (pow_ne_zero _ hρ0.ne') h').symm
  · exact hij
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine hbad d (y / x) ?_
    rw [map_div₀, eq_div_iff hvx]
    have h' : (v x * ρ ^ (d + 1)) * ρ ^ j = v y * ρ ^ j := by rw [← h]; ring
    rw [mul_comm]; exact mul_right_cancel₀ (pow_ne_zero _ hρ0.ne') h'

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end ValueGroupCountability

section WeightedValue

open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0)

noncomputable def weightedValue (ρ : ℝ≥0) (f : PowerSeries K) (m : ℕ) : ℝ≥0 := v (coeff m f) * ρ ^ m

def ConstantCoeffStrictlyDominates (ρ : ℝ≥0) (f : PowerSeries K) : Prop :=
  coeff 0 f ≠ 0 ∧ ∀ m, 0 < m → weightedValue v ρ f m < weightedValue v ρ f 0

def WeightedCoeffTendsToZero (ρ : ℝ≥0) (f : PowerSeries K) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m, N ≤ m → weightedValue v ρ f m < ε

variable {v}

theorem weightedValue_zero_eq (ρ : ℝ≥0) (f : PowerSeries K) : weightedValue v ρ f 0 = v (coeff 0 f) := by
  simp [weightedValue]

theorem valuation_sum_mul_lt {ι : Type*} (s : Finset ι) (a : ι → K) (r B : ℝ≥0) (hB : 0 < B)
    (h : ∀ i ∈ s, v (a i) * r < B) : v (∑ i ∈ s, a i) * r < B := by
  by_cases hr : r = 0
  · simp [hr, hB]
  have hr' : 0 < r := pos_iff_ne_zero.2 hr
  have : v (∑ i ∈ s, a i) < B / r :=
    v.map_sum_lt (div_pos hB hr').ne' (fun i hi => (lt_div_iff₀ hr').2 (h i hi))
  exact (lt_div_iff₀ hr').1 this

theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (a : ι → K) (r B : ℝ≥0)
    (h : ∀ i ∈ s, v (a i) * r ≤ B) : v (∑ i ∈ s, a i) * r ≤ B := by
  by_cases hr : r = 0
  · simp [hr]
  have hr' : 0 < r := pos_iff_ne_zero.2 hr
  have : v (∑ i ∈ s, a i) ≤ B / r :=
    v.map_sum_le (fun i hi => (le_div_iff₀ hr').2 (h i hi))
  exact (le_div_iff₀ hr').1 this

theorem valuation_coeff_mul_coeff_mul_pow (ρ : ℝ≥0) (f g : PowerSeries K) {m : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal m) :
    v (coeff p.1 f * coeff p.2 g) * ρ ^ m = weightedValue v ρ f p.1 * weightedValue v ρ g p.2 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add, map_mul, weightedValue, weightedValue]; ring

theorem weightedValue_mul_le (ρ : ℝ≥0) (f g : PowerSeries K) (m : ℕ) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ B) : weightedValue v ρ (f * g) m ≤ B := by
  rw [weightedValue, coeff_mul]
  exact valuation_sum_mul_le _ _ _ _ (fun p hp => (valuation_coeff_mul_coeff_mul_pow ρ f g hp).le.trans (h p hp))

theorem weightedValue_add_le (ρ : ℝ≥0) (f g : PowerSeries K) (m : ℕ) :
    weightedValue v ρ (f + g) m ≤ max (weightedValue v ρ f m) (weightedValue v ρ g m) := by
  simp only [weightedValue, map_add]
  calc v (coeff m f + coeff m g) * ρ ^ m ≤ max (v (coeff m f)) (v (coeff m g)) * ρ ^ m :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) (by positivity)
    _ = _ := max_mul_of_nonneg _ _ (by positivity)

theorem constantCoeffStrictlyDominates_mul {ρ : ℝ≥0} {f g : PowerSeries K} (hf : ConstantCoeffStrictlyDominates v ρ f) (hg : ConstantCoeffStrictlyDominates v ρ g) :
    ConstantCoeffStrictlyDominates v ρ (f * g) := by
  have h0 : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by simp [coeff_mul]
  refine ⟨by rw [h0]; exact mul_ne_zero hf.1 hg.1, fun m hm => ?_⟩
  have hF : 0 < weightedValue v ρ f 0 := by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hf.1)
  have hG : 0 < weightedValue v ρ g 0 := by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg.1)
  have hw0 : weightedValue v ρ (f * g) 0 = weightedValue v ρ f 0 * weightedValue v ρ g 0 := by simp [weightedValue_zero_eq, h0]
  rw [hw0, weightedValue, coeff_mul]
  refine valuation_sum_mul_lt _ _ _ _ (mul_pos hF hG) (fun p hp => ?_)
  rw [valuation_coeff_mul_coeff_mul_pow ρ f g hp]
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · have h2 : 0 < p.2 := by omega
    rw [h1]; exact mul_lt_mul_of_pos_left (hg.2 _ h2) hF
  · have hle : weightedValue v ρ g p.2 ≤ weightedValue v ρ g 0 := by
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2]
      · exact (hg.2 _ h2).le
    calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ weightedValue v ρ f p.1 * weightedValue v ρ g 0 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ < weightedValue v ρ f 0 * weightedValue v ρ g 0 := mul_lt_mul_of_pos_right (hf.2 _ h1) hG

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem weightedValue_mul_lt (ρ : ℝ≥0) (f g : PowerSeries K) (m : ℕ) (B : ℝ≥0) (hB : 0 < B)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, weightedValue v ρ f p.1 * weightedValue v ρ g p.2 < B) :
    weightedValue v ρ (f * g) m < B := by
  rw [weightedValue, coeff_mul]
  exact valuation_sum_mul_lt _ _ _ _ hB (fun p hp => (valuation_coeff_mul_coeff_mul_pow ρ f g hp).le.trans_lt (h p hp))

theorem coeff_zero_eq_constantCoeff (f : PowerSeries K) : coeff 0 f = constantCoeff f := by simp

theorem weightedValue_inv_le (ρ : ℝ≥0) (f : PowerSeries K) {m : ℕ} (hm : m ≠ 0) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.2 < m →
      weightedValue v ρ f p.1 * weightedValue v ρ f⁻¹ p.2 ≤ B) :
    weightedValue v ρ f⁻¹ m ≤ (v (coeff 0 f))⁻¹ * B := by
  rw [weightedValue, coeff_inv, if_neg hm, map_mul, v.map_neg, map_inv₀, mul_assoc, ← coeff_zero_eq_constantCoeff]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine valuation_sum_mul_le _ _ _ _ (fun p hp => ?_)
  split_ifs with h2
  · rw [valuation_coeff_mul_coeff_mul_pow ρ f f⁻¹ hp]; exact h p hp h2
  · simp

theorem weightedValue_inv_lt (ρ : ℝ≥0) (f : PowerSeries K) {m : ℕ} (hm : m ≠ 0) (B : ℝ≥0) (hB : 0 < B)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m, p.2 < m →
      weightedValue v ρ f p.1 * weightedValue v ρ f⁻¹ p.2 < B) (hf : coeff 0 f ≠ 0) :
    weightedValue v ρ f⁻¹ m < (v (coeff 0 f))⁻¹ * B := by
  rw [weightedValue, coeff_inv, if_neg hm, map_mul, v.map_neg, map_inv₀, mul_assoc, ← coeff_zero_eq_constantCoeff]
  have hF : 0 < (v (coeff 0 f))⁻¹ := by
    have := (v.ne_zero_iff).2 hf; positivity
  refine mul_lt_mul_of_pos_left ?_ hF
  refine valuation_sum_mul_lt _ _ _ _ hB (fun p hp => ?_)
  split_ifs with h2
  · rw [valuation_coeff_mul_coeff_mul_pow ρ f f⁻¹ hp]; exact h p hp h2
  · simp [hB]

theorem weightedValue_inv_zero_eq (ρ : ℝ≥0) (f : PowerSeries K) : weightedValue v ρ f⁻¹ 0 = (v (coeff 0 f))⁻¹ := by
  rw [weightedValue_zero_eq, coeff_zero_eq_constantCoeff, constantCoeff_inv, map_inv₀, coeff_zero_eq_constantCoeff]

theorem constantCoeffStrictlyDominates_inv {ρ : ℝ≥0} {f : PowerSeries K} (hf : ConstantCoeffStrictlyDominates v ρ f) : ConstantCoeffStrictlyDominates v ρ f⁻¹ := by
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hf.1)
  refine ⟨by rw [coeff_zero_eq_constantCoeff, constantCoeff_inv, ← coeff_zero_eq_constantCoeff]; exact inv_ne_zero hf.1,
    fun m hm => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [weightedValue_inv_zero_eq]
  have := weightedValue_inv_lt (v := v) ρ f hm.ne' 1 one_pos (fun p hp h2 => ?_) hf.1
  · simpa using this
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : 0 < p.1 := by omega
  have hle : weightedValue v ρ f⁻¹ p.2 ≤ (v (coeff 0 f))⁻¹ := by
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · rw [h0, weightedValue_inv_zero_eq]
    · have := ih p.2 h2 h0; rw [weightedValue_inv_zero_eq] at this; exact this.le
  calc weightedValue v ρ f p.1 * weightedValue v ρ f⁻¹ p.2 ≤ weightedValue v ρ f p.1 * (v (coeff 0 f))⁻¹ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ < v (coeff 0 f) * (v (coeff 0 f))⁻¹ := by
        have := hf.2 _ h1; rw [weightedValue_zero_eq] at this
        exact mul_lt_mul_of_pos_right this (by positivity)
    _ = 1 := mul_inv_cancel₀ hF.ne'

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem exists_weightedValue_le_of_weightedCoeffTendsToZero {ρ : ℝ≥0} {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ m, weightedValue v ρ f m ≤ B := by
  obtain ⟨N, hN⟩ := hf 1 one_pos
  refine ⟨1 + ∑ m ∈ Finset.range N, weightedValue v ρ f m, by positivity, fun m => ?_⟩
  by_cases hm : m < N
  · exact (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_range.2 hm)).trans
      (le_add_of_nonneg_left zero_le)
  · exact (hN m (not_lt.1 hm)).le.trans (le_add_of_nonneg_right zero_le)

theorem weightedCoeffTendsToZero_add {ρ : ℝ≥0} {f g : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) (hg : WeightedCoeffTendsToZero v ρ g) :
    WeightedCoeffTendsToZero v ρ (f + g) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hf ε hε
  obtain ⟨N2, h2⟩ := hg ε hε
  exact ⟨max N1 N2, fun m hm => (weightedValue_add_le ρ f g m).trans_lt
    (max_lt (h1 m (le_of_max_le_left hm)) (h2 m (le_of_max_le_right hm)))⟩

theorem weightedCoeffTendsToZero_mul {ρ : ℝ≥0} {f g : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) (hg : WeightedCoeffTendsToZero v ρ g) :
    WeightedCoeffTendsToZero v ρ (f * g) := by
  intro ε hε
  obtain ⟨Bf, hBf, hf'⟩ := exists_weightedValue_le_of_weightedCoeffTendsToZero hf
  obtain ⟨Bg, hBg, hg'⟩ := exists_weightedValue_le_of_weightedCoeffTendsToZero hg
  obtain ⟨N1, h1⟩ := hf (ε / Bg) (div_pos hε hBg)
  obtain ⟨N2, h2⟩ := hg (ε / Bf) (div_pos hε hBf)
  refine ⟨N1 + N2, fun m hm => weightedValue_mul_lt ρ f g m ε hε (fun p hp => ?_)⟩
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  by_cases hp1 : N1 ≤ p.1
  · calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ weightedValue v ρ f p.1 * Bg := mul_le_mul_of_nonneg_left (hg' _) zero_le
      _ < ε / Bg * Bg := mul_lt_mul_of_pos_right (h1 _ hp1) hBg
      _ = ε := div_mul_cancel₀ _ hBg.ne'
  · have hp2 : N2 ≤ p.2 := by omega
    calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ Bf * weightedValue v ρ g p.2 := mul_le_mul_of_nonneg_right (hf' _) zero_le
      _ < Bf * (ε / Bf) := mul_lt_mul_of_pos_left (h2 _ hp2) hBf
      _ = ε := mul_div_cancel₀ _ hBf.ne'

theorem exists_lt_one_weightedValue_le_mul {ρ : ℝ≥0} {f : PowerSeries K} (hs : ConstantCoeffStrictlyDominates v ρ f) (hf : WeightedCoeffTendsToZero v ρ f) :
    ∃ s : ℝ≥0, s < 1 ∧ ∀ m, 0 < m → weightedValue v ρ f m ≤ s * v (coeff 0 f) := by
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hs.1)
  obtain ⟨N, hN⟩ := hf (v (coeff 0 f) / 2) (by positivity)
  let s : ℝ≥0 := max (1 / 2) ((Finset.range N).sup (fun m =>
    if m = 0 then 0 else weightedValue v ρ f m / v (coeff 0 f)))
  refine ⟨s, max_lt (by norm_num) ?_, fun m hm => ?_⟩
  · refine (Finset.sup_lt_iff one_pos).2 (fun m _ => ?_)
    split_ifs with h0
    · exact one_pos
    · have := hs.2 m (Nat.pos_of_ne_zero h0); rw [weightedValue_zero_eq] at this
      exact (div_lt_one hF).2 this
  · by_cases hmN : m < N
    · have h1 : weightedValue v ρ f m / v (coeff 0 f) ≤ s := by
        refine le_trans ?_ (le_max_right _ _)
        have := Finset.le_sup (f := fun m => if m = 0 then (0 : ℝ≥0) else weightedValue v ρ f m / v (coeff 0 f))
          (Finset.mem_range.2 hmN)
        simpa [hm.ne'] using this
      exact (div_le_iff₀ hF).1 h1
    · calc weightedValue v ρ f m ≤ v (coeff 0 f) / 2 := (hN m (not_lt.1 hmN)).le
        _ = 1 / 2 * v (coeff 0 f) := by ring
        _ ≤ s * v (coeff 0 f) := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem weightedValue_mono {ρ ρ' : ℝ≥0} (h : ρ ≤ ρ') (f : PowerSeries K) (m : ℕ) :
    weightedValue v ρ f m ≤ weightedValue v ρ' f m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h m) zero_le

theorem weightedValue_mul_radius (Λ r : ℝ≥0) (f : PowerSeries K) (m : ℕ) :
    weightedValue v (Λ * r) f m = weightedValue v Λ f m * r ^ m := by
  simp only [weightedValue, mul_pow]; ring

theorem weightedCoeffTendsToZero_inv {ρ : ℝ≥0} {f : PowerSeries K} (hs : ConstantCoeffStrictlyDominates v ρ f) (hf : WeightedCoeffTendsToZero v ρ f) :
    WeightedCoeffTendsToZero v ρ f⁻¹ := by
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hs.1)
  set F0 := v (coeff 0 f)
  obtain ⟨s, hs1, hsf⟩ := exists_lt_one_weightedValue_le_mul hs hf
  have hsi := constantCoeffStrictlyDominates_inv hs
  have hg0 : ∀ m, weightedValue v ρ f⁻¹ m ≤ F0⁻¹ := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, weightedValue_inv_zero_eq]
    · have := hsi.2 m h0; rw [weightedValue_inv_zero_eq] at this; exact this.le
  intro ε hε
  set δ := ε * F0 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N', hN'⟩ := hf (δ * F0) (by positivity)
  set N := N' + 1
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (mul_pos hε hF) hs1
  have claim : ∀ j : ℕ, ∀ m, j * N ≤ m → weightedValue v ρ f⁻¹ m ≤ F0⁻¹ * max δ (s ^ j) := by
    intro j
    induction j with
    | zero =>
      intro m _
      exact (hg0 m).trans (le_mul_of_one_le_right zero_le (by simp))
    | succ j ih =>
      intro m hm
      have hm0 : m ≠ 0 := by
        have : N ≤ m := le_trans (by nlinarith) hm
        omega
      refine weightedValue_inv_le ρ f hm0 _ (fun p hp h2 => ?_)
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases hp1 : N' ≤ p.1
      · calc weightedValue v ρ f p.1 * weightedValue v ρ f⁻¹ p.2 ≤ (δ * F0) * F0⁻¹ :=
              mul_le_mul (hN' _ hp1).le (hg0 _) zero_le zero_le
          _ = δ := by field_simp
          _ ≤ _ := le_max_left _ _
      · have hp2 : j * N ≤ p.2 := by
          have : (j + 1) * N = j * N + N := by ring
          omega
        have hp1' : 0 < p.1 := by omega
        calc weightedValue v ρ f p.1 * weightedValue v ρ f⁻¹ p.2 ≤ (s * F0) * (F0⁻¹ * max δ (s ^ j)) :=
              mul_le_mul (hsf _ hp1') (ih _ hp2) zero_le zero_le
          _ = s * max δ (s ^ j) := by field_simp
          _ = max (s * δ) (s ^ (j + 1)) := by rw [mul_max_of_nonneg _ _ zero_le, pow_succ']
          _ ≤ max δ (s ^ (j + 1)) :=
              max_le_max (mul_le_of_le_one_left zero_le hs1.le) le_rfl
  refine ⟨q * N, fun m hm => (claim q m hm).trans_lt ?_⟩
  rcases le_total δ (s ^ q) with h | h
  · rw [max_eq_right h]
    calc F0⁻¹ * s ^ q < F0⁻¹ * (ε * F0) := mul_lt_mul_of_pos_left hq (by positivity)
      _ = ε := by field_simp
  · rw [max_eq_left h, hδ]
    calc F0⁻¹ * (ε * F0 / 2) = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

theorem weightedCoeffTendsToZero_of_weightedValue_le_of_lt {ρ Λ' C : ℝ≥0} {f : PowerSeries K} (hρ : ρ < Λ')
    (h : ∀ m, weightedValue v Λ' f m ≤ C) : WeightedCoeffTendsToZero v ρ f := by
  have hΛ : 0 < Λ' := lt_of_le_of_lt zero_le hρ
  set r := ρ / Λ'
  have hr : r < 1 := (div_lt_one hΛ).2 hρ
  have hρr : ρ = Λ' * r := by simp only [r]; field_simp
  intro ε hε
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ≥0) < C + 1)) hr
  refine ⟨q, fun m hm => ?_⟩
  rw [hρr, weightedValue_mul_radius]
  calc weightedValue v Λ' f m * r ^ m ≤ (C + 1) * r ^ q :=
        mul_le_mul ((h m).trans (le_add_of_nonneg_right zero_le))
          (pow_le_pow_of_le_one zero_le hr.le hm) zero_le zero_le
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
    _ = ε := by field_simp

theorem eventually_constantCoeffStrictlyDominates {Λ Λ' C : ℝ≥0} {f : PowerSeries K} (hΛ : Λ < Λ')
    (hs : ConstantCoeffStrictlyDominates v Λ f) (h : ∀ m, weightedValue v Λ' f m ≤ C) : ∀ᶠ ρ in 𝓝 Λ, ConstantCoeffStrictlyDominates v ρ f := by
  obtain ⟨Λm, h1, h2⟩ := exists_between hΛ
  have hΛ' : 0 < Λ' := lt_of_le_of_lt zero_le hΛ
  have hF : 0 < v (coeff 0 f) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hs.1)
  set r := Λm / Λ'
  have hr : r < 1 := (div_lt_one hΛ').2 h2
  have hmr : Λm = Λ' * r := by simp only [r]; field_simp
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one
    (div_pos hF (by positivity : (0 : ℝ≥0) < C + 1)) hr
  have e1 : ∀ᶠ ρ in 𝓝 Λ, ρ < Λm := Iio_mem_nhds h1
  have e2 : ∀ᶠ ρ in 𝓝 Λ, ∀ m ∈ Finset.range q, 0 < m → weightedValue v ρ f m < v (coeff 0 f) := by
    refine (Filter.eventually_all_finset _).2 (fun m _ => ?_)
    by_cases hm : 0 < m
    · have ht : Filter.Tendsto (fun ρ : ℝ≥0 => weightedValue v ρ f m) (𝓝 Λ) (𝓝 (weightedValue v Λ f m)) :=
        ((continuous_const.mul (continuous_pow m)).tendsto Λ)
      have hlt : weightedValue v Λ f m < v (coeff 0 f) := by have := hs.2 m hm; rwa [weightedValue_zero_eq] at this
      filter_upwards [ht.eventually_lt_const hlt] with ρ hρ _ using hρ
    · exact Filter.Eventually.of_forall (fun ρ h => absurd h hm)
  filter_upwards [e1, e2] with ρ hρ1 hρ2
  refine ⟨hs.1, fun m hm => ?_⟩
  rw [weightedValue_zero_eq]
  by_cases hmq : m < q
  · exact hρ2 m (Finset.mem_range.2 hmq) hm
  · calc weightedValue v ρ f m ≤ weightedValue v Λm f m := weightedValue_mono hρ1.le f m
      _ = weightedValue v Λ' f m * r ^ m := by rw [hmr, weightedValue_mul_radius]
      _ ≤ (C + 1) * r ^ q := mul_le_mul ((h m).trans (le_add_of_nonneg_right zero_le))
          (pow_le_pow_of_le_one zero_le hr.le (not_lt.1 hmq)) zero_le zero_le
      _ < (C + 1) * (v (coeff 0 f) / (C + 1)) := mul_lt_mul_of_pos_left hq (by positivity)
      _ = v (coeff 0 f) := by field_simp

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end WeightedValue

section TwistedDerivation

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra k R]

theorem twistedDerivation_map_one (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : E 1 = 0 := by
  have := hE 1 1; simp only [mul_one, map_one, one_mul] at this
  have h2 : E 1 + E 1 = E 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

def twistedDerivationKernel (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : Subalgebra k K where
  carrier := {x | E x = 0}
  mul_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a * b) = 0 by
    rw [hE, ha, hb]; ring
  add_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => show E (algebraMap k K c) = 0 by
    rw [Algebra.algebraMap_eq_smul_one, E.map_smul, twistedDerivation_map_one Φ Ψ E hE, smul_zero]

theorem twistedDerivation_eq_zero_on_adjoin [Nontrivial R] (Φ Ψ : K →ₐ[k] R) (E : K →ₗ[k] R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) {ι : Type*} (τ : ι → K)
    (hτ : ∀ i, E (τ i) = 0) : ∀ x ∈ IntermediateField.adjoin k (Set.range τ), E x = 0 := by
  let Z := (twistedDerivationKernel Φ Ψ E hE).toIntermediateField (fun x (hx : E x = 0) => by
    show E x⁻¹ = 0
    by_cases hx0 : x = 0
    · simp [hx0]
    have := hE x x⁻¹
    rw [mul_inv_cancel₀ hx0, twistedDerivation_map_one Φ Ψ E hE, hx, zero_mul, add_zero] at this
    exact ((IsUnit.mk0 x hx0).map Φ).mul_right_eq_zero.1 this.symm)
  have hle : IntermediateField.adjoin k (Set.range τ) ≤ Z :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hτ i)
  exact fun x hx => hle hx

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end TwistedDerivation
