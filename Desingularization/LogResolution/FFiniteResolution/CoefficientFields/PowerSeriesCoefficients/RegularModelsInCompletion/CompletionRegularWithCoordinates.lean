module

public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IntersectCompletion
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal

@[expose] public section

section DvdProductFactorization

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitMulProduct

theorem exists_eq_unit_mul_prod_of_dvd_multiset_prod {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M] {ι : Type*} (x : ι → M)
    (hx : ∀ i, Prime (x i)) (s : Multiset ι) :
    ∀ δ : M, δ ∣ (s.map x).prod → ∃ (u : Mˣ) (t : Multiset ι), t ≤ s ∧ δ = u * (t.map x).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro δ h
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    exact ⟨(isUnit_of_dvd_one h).unit, 0, le_refl _, by simp⟩
  | cons j s ih =>
    intro δ h
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    obtain ⟨c, hc⟩ := h
    have hj : x j ∣ δ * c := ⟨(s.map x).prod, hc.symm⟩
    rcases (hx j).dvd_or_dvd hj with ⟨δ', rfl⟩ | ⟨c', rfl⟩
    · have h' : δ' ∣ (s.map x).prod := ⟨c, by
        have h2 : x j * (s.map x).prod = x j * (δ' * c) := hc.trans (mul_assoc _ _ _)
        exact mul_left_cancel₀ (hx j).ne_zero h2⟩
      obtain ⟨u, t, ht, he⟩ := ih δ' h'
      refine ⟨u, j ::ₘ t, Multiset.cons_le_cons j ht, ?_⟩
      rw [he, Multiset.map_cons, Multiset.prod_cons]
      exact mul_left_comm _ _ _
    · have h' : δ ∣ (s.map x).prod := ⟨c', by
        have h2 : x j * (s.map x).prod = x j * (δ * c') := hc.trans (mul_left_comm _ _ _)
        exact mul_left_cancel₀ (hx j).ne_zero h2⟩
      obtain ⟨u, t, ht, he⟩ := ih δ h'
      exact ⟨u, t, ht.trans (Multiset.le_cons_self s j), he⟩

theorem exists_eq_unit_mul_prod_pow_of_dvd_prod_pow {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M] {r : ℕ} (x : Fin r → M)
    (hx : ∀ i, Prime (x i)) (δ : M) (n : ℕ) (h : δ ∣ (∏ i, x i) ^ n) :
    ∃ (u : Mˣ) (a : Fin r → ℕ), δ = u * ∏ i, x i ^ a i := by
  have hs : (∏ i, x i) ^ n = ((n • (Finset.univ : Finset (Fin r)).val).map x).prod := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul]; rfl
  rw [hs] at h
  obtain ⟨u, t, -, he⟩ := exists_eq_unit_mul_prod_of_dvd_multiset_prod x hx _ δ h
  refine ⟨u, fun i => t.count i, ?_⟩
  rw [he, Finset.prod_multiset_map_count]
  congr 1
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hi
  rw [hi, pow_zero]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.UnitMulProduct

end DvdProductFactorization

section MonomialOfDvdProductPow

open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialDivisors

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)

theorem isMonomialInCompletion_of_dvd_prod_pow {r : ℕ} (x : Fin r → Ω) (hxS : ∀ i, x i ∈ adicCompletion w R)
    (hx : ∀ i, Prime (⟨x i, hxS i⟩ : completionSubring w R hw)) (δ : Ω) (hδ : δ ∈ adicCompletion w R) (n : ℕ)
    (h : (⟨δ, hδ⟩ : completionSubring w R hw) ∣ (∏ i, (⟨x i, hxS i⟩ : completionSubring w R hw)) ^ n) : IsMonomialInCompletion w R x δ := by
  obtain ⟨u, a, he⟩ := UnitMulProduct.exists_eq_unit_mul_prod_pow_of_dvd_prod_pow _ hx _ n h
  have hδe : δ = ((u : completionSubring w R hw) : Ω) * ∏ i, x i ^ ((a i : ℕ) : ℤ) := by
    have := congrArg (fun z : completionSubring w R hw => (z : Ω)) he
    simp only at this
    rw [this]; push_cast; simp [zpow_natCast]
  have hu0 : ((u : completionSubring w R hw) : Ω) ≠ 0 := by
    intro h0
    have h1 : ((u : completionSubring w R hw) : Ω) * (((u⁻¹ : (completionSubring w R hw)ˣ) : completionSubring w R hw) : Ω) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hinv : ((u : completionSubring w R hw) : Ω)⁻¹ = (((u⁻¹ : (completionSubring w R hw)ˣ) : completionSubring w R hw) : Ω) := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← Subring.coe_mul, Units.inv_mul]; rfl
  refine ⟨(u : completionSubring w R hw), (u : completionSubring w R hw).2, hu0, ?_, fun i => (a i : ℤ), hδe⟩
  rw [hinv]; exact ((u⁻¹ : (completionSubring w R hw)ˣ) : completionSubring w R hw).2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialDivisors

end MonomialOfDvdProductPow

section SubalgebraLocalizingToRegularModel

section RegularModelOfPSpanningMultiplier

open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def boundaryCoordInCompletion {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Fin d.r → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) :=
  fun i => ⟨((d.x i : d.R) : Ω), mem_adicCompletion_of_mem w _ (d.x i).2⟩

def paramInCompletion {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Fin d.c → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) :=
  fun i => ⟨((d.y i : d.R) : Ω), mem_adicCompletion_of_mem w _ (d.y i).2⟩

def CompletionIsRegularInClosure {κ' : Subfield Ω} (K : IntermediateField κ' Ω) {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∃ _ : IsRegularLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)),
  IsAdicComplete (maximalIdeal (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))) (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∧
  (∀ f : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d), f ∈ maximalIdeal _ ↔ w (f : Ω) < 1) ∧
  Ideal.span (Set.range (Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d))) = maximalIdeal _ ∧
  ringKrullDim (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) = d.r + d.c ∧
  (∀ i, Prime (boundaryCoordInCompletion p w d i)) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω))) ∧
  adicCompletion w d.R.toSubring ⊆ (closureSubfield w (K : Set Ω) : Set Ω)

theorem isMonomialInCompletion_of_dvd_prod_boundaryCoord_pow {κ' : Subfield Ω} (K : IntermediateField κ' Ω) {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω}
    (d : RegularLocalChartData p w κ τ) (hF : CompletionIsRegularInClosure p w K d) (δ : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) (N : ℕ)
    (h : δ ∣ (∏ i, boundaryCoordInCompletion p w d i) ^ N) : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (δ : Ω) :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialDivisors.isMonomialInCompletion_of_dvd_prod_pow w d.R.toSubring (regularLocalChartData_valuation_le_one d) (fun i => ((d.x i : d.R) : Ω))
    (fun i => mem_adicCompletion_of_mem w _ (d.x i).2) hF.2.2.2.2.2.1 (δ : Ω) δ.2 N h

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

end RegularModelOfPSpanningMultiplier

section ClosureSubfieldOfCompletion

open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInClosure

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω)

theorem exists_pow_lt_of_lt_one {c ε : ℝ≥0} (hc : c < 1) (hε : 0 < ε) : ∃ j : ℕ, c ^ j < ε := by
  have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  exact (h.eventually (gt_mem_nhds hε)).exists

theorem mem_closureSubfield_of_mem_adicCompletion (hw : ∀ y : R, w (y : Ω) ≤ 1) (L : Set Ω) (hL : ∀ a ∈ L, ∀ b ∈ L, a / b ∈ L)
    {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0) (hμ : w (∏ i, x i) < 1) (A : Set Ω) (hAL : A ⊆ L)
    (hD : ∀ f ∈ R, f ∈ monomialFractionClosure w A R x) :
    ∀ f ∈ adicCompletion w R, f ∈ (closureSubfield w L : Set Ω) := by
  intro f hf
  apply Subfield.subset_closure
  intro ε hε
  obtain ⟨rs, -, hconv⟩ := hf
  obtain ⟨N₀, hN₀⟩ := hconv ε hε
  have h1 := hN₀ N₀ le_rfl
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hμ hε
  obtain ⟨-, hDj⟩ := hD _ (rs N₀).2
  obtain ⟨a, ha, m, hm, -, -, hq⟩ := hDj j
  have hμ0 : (∏ i, x i) ^ j ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i)
  have hle := valuation_le_one_of_mem_adicCompletion w R hw hq
  rw [map_div₀] at hle
  have hpos : 0 < w ((∏ i, x i) ^ j) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr hμ0)
  have h2 : w ((rs N₀ : Ω) - a / m) < ε := by
    have h3 := (div_le_one₀ hpos).mp hle
    rw [map_pow] at h3
    exact h3.trans_lt hj
  refine ⟨a / m, hL a (hAL ha) m (hAL hm), ?_⟩
  have h4 : f - a / m = (f - rs N₀) + ((rs N₀ : Ω) - a / m) := by ring
  rw [h4]
  exact w.map_add_lt h1 h2

theorem adicCompletion_subset_closureSubfield {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} (K : IntermediateField κ Ω)
    (A₀ : Subalgebra κ K) {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ)
    (hD : ∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring
      (fun i => ((d.x i : d.R) : Ω))) :
    adicCompletion w d.R.toSubring ⊆ (closureSubfield w (K : Set Ω) : Set Ω) := by
  intro f hf
  refine mem_closureSubfield_of_mem_adicCompletion w d.R.toSubring (regularLocalChartData_valuation_le_one d) (K : Set Ω) (fun a ha b hb => K.div_mem ha hb) _
    d.val.1 (regularLocalChartData_valuation_prod_lt_one d) _ ?_ (fun f hf => hD f hf) f hf
  rintro _ ⟨g, -, rfl⟩
  exact g.2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInClosure

end ClosureSubfieldOfCompletion

section ApproximatingSubalgebra

open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def CompletionIsRegularWithValuationMaxIdeal {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∃ _ : IsRegularLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)),
  IsAdicComplete (maximalIdeal (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))) (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∧
  (∀ f : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d), f ∈ maximalIdeal _ ↔ w (f : Ω) < 1) ∧
  Ideal.span (Set.range (Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d))) = maximalIdeal _ ∧
  ringKrullDim (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) = d.r + d.c ∧
  (∀ i, Prime (boundaryCoordInCompletion p w d i)) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))

def CompletionIsRegularWithValuationMaxIdealOfIsComplete : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularWithValuationMaxIdeal p Ω w d

def IsApproximatingSubalgebra {κ : Subfield Ω} (K : IntermediateField κ Ω) (A₀ : Subalgebra κ K) {n : ℕ} {τ : Fin n → Ω}
    (d : RegularLocalChartData p w κ τ) (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K) : Prop :=
  A.FG ∧ A₀ ≤ A ∧ m ∈ A₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (m : Ω) ∧
  (∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k) ∧ (∀ f ∈ A, (f : Ω) ∈ adicCompletion w d.R.toSubring) ∧
  (∀ s ∈ adicCompletion w d.R.toSubring, ∃ a ∈ A, ∃ b ∈ A, w (b : Ω) = 1 ∧ w (s - (a : Ω) / b) < 1) ∧
  (∀ i, u0 i ∈ A) ∧ (∀ i, W0 i ∈ A) ∧
  (∀ i : Fin d.r, ∃ e : Ω, e ∈ adicCompletion w d.R.toSubring ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w d.R.toSubring ∧
    (u0 (Fin.castAdd d.c i) : Ω) = ((d.x i : d.R) : Ω) * e) ∧
  (∀ f ∈ adicCompletion w d.R.toSubring, w f < 1 ↔
    ∃ c : Fin (d.r + d.c) → Ω, (∀ i, c i ∈ adicCompletion w d.R.toSubring) ∧ f = ∑ i, c i * (u0 i : Ω)) ∧
  (∀ a : (Fin d.s → Fin p) → Ω, (∀ I, a I ∈ adicCompletion w d.R.toSubring) →
    w (∑ I, (∏ i, (W0 i : Ω) ^ (I i : ℕ)) * a I ^ p) < 1 → ∀ I, w (a I) < 1) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω))) ∧
  PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω))) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (K : Set Ω) (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω))) ∧
  j ∈ A ∧ j ≠ 0 ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (j : Ω) ∧
  ∀ a ∈ A, ∃ b : (Fin (d.r + d.c + d.s) → Fin p) → K, (∀ I, b I ∈ A) ∧
    (j : Ω) ^ p * a = ∑ I, (∏ i, (Fin.append (fun i => (u0 i : Ω)) (fun i => (W0 i : Ω)) i) ^ (I i : ℕ)) * (b I : Ω) ^ p

def ExistsApproximatingSubalgebra : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularInClosure p w K d →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∃ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0

def ExistsRegularModelOfApproximatingSubalgebra : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      CompletionIsRegularInClosure p w K d →
      ∀ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0 →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K))
        (x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → K) (u : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω),
        (∀ i, u i ∈ adicCompletion w d.R.toSubring ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w d.R.toSubring ∧
          (x0 i : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u i) →
        ∀ hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ,
          (∃ (c : ℕ) (y : Fin c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i => ⟨x0 i, hx i⟩) y)) ∧
          ∃ (A' : Subalgebra κ K) (b : K), A'.FG ∧ A₀ ≤ A' ∧ b ∈ A₀ ∧ b ≠ 0 ∧
            IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b : Ω) ∧
            (∀ f ∈ A', ∃ n : ℕ, ∃ a ∈ A₀, f = a / b ^ n) ∧
            ∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A', ∃ h ∈ A', w (h : Ω) = 1 ∧ f = g / h

variable {p Ω w}

theorem completionIsRegularInClosure_of_withValuationMaxIdeal {κ : Subfield Ω} (K : IntermediateField κ Ω) (A₀ : Subalgebra κ K) {N : ℕ} {τ : Fin N → Ω}
    (d : RegularLocalChartData p w κ τ)
    (hD : ∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)))
    (hC : CompletionIsRegularWithValuationMaxIdeal p Ω w d) : CompletionIsRegularInClosure p w K d := by
  obtain ⟨i1, h1, h2, h3, h4, h5, h6⟩ := hC
  exact ⟨i1, h1, h2, h3, h4, h5, h6, Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionInClosure.adicCompletion_subset_closureSubfield w K A₀ d hD⟩

theorem regularModelLocalization_of_existsRegularModelOfApproximating (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithValuationMaxIdealOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : ExistsRegularModelOfApproximatingSubalgebra p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hx
  have hF : CompletionIsRegularInClosure p w K d :=
    completionIsRegularInClosure_of_withValuationMaxIdeal K A₀ d hD (h1 hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD)
  obtain ⟨A, m, j, u0, W0, hout⟩ := h2 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hF hb
  exact h3 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr x0 u hu hx

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

end ApproximatingSubalgebra

section MonomialCommonDenominator

open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCommonDenominator

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)
  {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)

include hw hx0 in
theorem isMonomialInCompletion_pow {m : Ω} (hm : IsMonomialInCompletion w R x m) (k : ℕ) : IsMonomialInCompletion w R x (m ^ k) := by
  induction k with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ k ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

include hw hx0 in
theorem exists_isMonomialInCompletion_common_denominator {κ : Subfield Ω} {K : IntermediateField κ Ω} (A₀ A A' : Subalgebra κ K) (m j : K)
    (hm : m ∈ A₀) (hmm : IsMonomialInCompletion w R x (m : Ω)) (hA : ∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k)
    (hj : j ∈ A) (hj0 : j ≠ 0) (hjm : IsMonomialInCompletion w R x (j : Ω)) (hA' : ∀ f ∈ A', ∃ s : ℕ, j ^ s * f ∈ A) :
    ∃ b : K, b ∈ A₀ ∧ b ≠ 0 ∧ IsMonomialInCompletion w R x (b : Ω) ∧ ∀ f ∈ A', ∃ n : ℕ, ∃ a ∈ A₀, f = a / b ^ n := by
  have hm0 : m ≠ 0 := by
    intro h; apply ne_zero_of_isMonomialInCompletion w R x hx0 hmm; rw [h]; rfl
  obtain ⟨k, aj, haj, hjk⟩ := hA j hj
  have haj' : aj = j * m ^ k := by rw [hjk, div_mul_cancel₀ _ (pow_ne_zero _ hm0)]
  have hb0 : m * aj ≠ 0 := by
    rw [haj']; exact mul_ne_zero hm0 (mul_ne_zero hj0 (pow_ne_zero _ hm0))
  refine ⟨m * aj, A₀.mul_mem hm haj, hb0, ?_, ?_⟩
  · have : ((m * aj : K) : Ω) = (m : Ω) * ((j : Ω) * (m : Ω) ^ k) := by rw [haj']; push_cast; rfl
    rw [this]
    exact isMonomialInCompletion_mul w R hw x hx0 hmm (isMonomialInCompletion_mul w R hw x hx0 hjm (isMonomialInCompletion_pow w R hw x hx0 hmm k))
  · intro f hf
    obtain ⟨s, hs⟩ := hA' f hf
    obtain ⟨t, a, ha, hjf⟩ := hA _ hs
    have ha' : a = j ^ s * f * m ^ t := by rw [← div_mul_cancel₀ a (pow_ne_zero t hm0), ← hjf]
    refine ⟨s + t, a * m ^ (k * s) * m ^ s * aj ^ t,
      A₀.mul_mem (A₀.mul_mem (A₀.mul_mem ha (A₀.pow_mem hm _)) (A₀.pow_mem hm _)) (A₀.pow_mem haj _), ?_⟩
    rw [eq_div_iff (pow_ne_zero _ hb0), ha', haj']
    ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCommonDenominator

end MonomialCommonDenominator

section RegularLocalModelOfAssociatedCoords

open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AssociatedCoordinates

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

theorem span_range_eq_of_associated {R : Type*} [CommRing R] {n : ℕ} (z z' : Fin n → R)
    (h : ∀ i, Associated (z i) (z' i)) : Ideal.span (Set.range z) = Ideal.span (Set.range z') := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, rfl⟩
  · obtain ⟨u, hu⟩ := h i
    have : z i = z' i * ((u⁻¹ : Rˣ) : R) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · obtain ⟨u, hu⟩ := h i
    rw [← hu]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem isRegularLocalModel_of_coords_eq_mul_units {κ : Subfield Ω} (K : IntermediateField κ Ω) (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1)
    (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w S) {r c : ℕ} (x0 x0' : Fin r → K)
    (hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ) (hx' : ∀ i, x0' i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ)
    (y : Fin c → MonomialFractionClosure.intersectCompletion w K S hw hκ) (xs : Fin r → Ω) (hxs0 : ∀ i, xs i ≠ 0) (u e : Fin r → Ω)
    (hu : ∀ i, u i ∈ adicCompletion w S ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w S ∧ (x0 i : Ω) = xs i * u i)
    (he : ∀ i, e i ∈ adicCompletion w S ∧ e i ≠ 0 ∧ (e i)⁻¹ ∈ adicCompletion w S ∧ (x0' i : Ω) = xs i * e i)
    (hreg : Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K S hw hκ) (Fin.append (fun i => ⟨x0' i, hx' i⟩) y)) :
    Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K S hw hκ) (Fin.append (fun i => ⟨x0 i, hx i⟩) y) := by
  obtain ⟨inst, h1, h2, h3, h4, hspan, hdim⟩ := hreg
  refine ⟨inst, h1, h2, h3, h4, ?_, hdim⟩
  rw [← hspan]
  apply span_range_eq_of_associated
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    have hx00 : (x0 i : Ω) ≠ 0 := by
      rw [(hu i).2.2.2]
      exact mul_ne_zero (hxs0 i) (hu i).2.1
    have hx0K : x0 i ≠ 0 := fun h => hx00 (by rw [h]; rfl)
    have hx0'0 : (x0' i : Ω) ≠ 0 := by
      rw [(he i).2.2.2]
      exact mul_ne_zero (hxs0 i) (he i).2.1
    have hx0'K : x0' i ≠ 0 := fun h => hx0'0 (by rw [h]; rfl)
    have hv : ((x0' i / x0 i : K) : Ω) = e i * (u i)⁻¹ := by
      rw [IntermediateField.coe_div, (hu i).2.2.2, (he i).2.2.2]
      field_simp [hxs0 i, (hu i).2.1]
    have hvi : (((x0' i / x0 i)⁻¹ : K) : Ω) = u i * (e i)⁻¹ := by
      rw [IntermediateField.coe_inv, hv, mul_inv, inv_inv, mul_comm]
    have hvN : x0' i / x0 i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ := by
      show ((x0' i / x0 i : K) : Ω) ∈ adicCompletion w S
      rw [hv]
      exact mul_mem_adicCompletion w S hw (he i).1 (hu i).2.2.1
    have hviN : (x0' i / x0 i)⁻¹ ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ := by
      show (((x0' i / x0 i)⁻¹ : K) : Ω) ∈ adicCompletion w S
      rw [hvi]
      exact mul_mem_adicCompletion w S hw (hu i).1 (he i).2.2.1
    have hv0 : x0' i / x0 i ≠ 0 := div_ne_zero hx0'K hx0K
    refine ⟨⟨⟨_, hvN⟩, ⟨_, hviN⟩, Subtype.ext (mul_inv_cancel₀ hv0), Subtype.ext (inv_mul_cancel₀ hv0)⟩, ?_⟩
    apply Subtype.ext
    show x0 i * (x0' i / x0 i) = x0' i
    rw [mul_div_cancel₀ _ hx0K]
  · simp only [Fin.append_right]
    exact Associated.refl _

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AssociatedCoordinates

end RegularLocalModelOfAssociatedCoords

section SubalgebraLocalizingToRegularModel

open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsSubalgebraLocalizingToRegularModel : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      CompletionIsRegularInClosure p w K d →
      ∀ (A : Subalgebra κ K) (m j : K) (u0 : Fin (d.r + d.c) → K) (W0 : Fin d.s → K), IsApproximatingSubalgebra p Ω w K A₀ d A m j u0 W0 →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K)),
        ∃ A'' : Subalgebra κ K, A''.FG ∧ A ≤ A'' ∧ (∀ f ∈ A'', ∃ s : ℕ, j ^ s * f ∈ A) ∧
          (∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A'', ∃ h ∈ A'', w (h : Ω) = 1 ∧ f = g / h) ∧
          ∃ (hu0 : ∀ i, u0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
            (y : Fin d.c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) =>
                (⟨u0 (Fin.castAdd d.c (Fin.cast hr.symm i)), hu0 _⟩ :
                  MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)) y)

variable {p Ω w}

theorem existsRegularModelOfApproximating_of_existsSubalgebraLocalizing (h23 : ExistsSubalgebraLocalizingToRegularModel p Ω w) : ExistsRegularModelOfApproximatingSubalgebra p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr x0 u hu hx
  obtain ⟨A'', hA''fg, hAA'', hA''j, hloc, hu0, y, hreg⟩ :=
    h23 κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hF A m j u0 W0 hout hκ' hr
  obtain ⟨-, hA0A, hm, hmm, hAm, -, -, -, -, he, -, -, -, -, -, hjA, hj0, hjm, -⟩ := hout
  choose e he using he
  obtain ⟨b, hbA0, hb0, hbm, hden⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCommonDenominator.exists_isMonomialInCompletion_common_denominator w d.R.toSubring (regularLocalChartData_valuation_le_one d)
    (fun i => ((d.x i : d.R) : Ω)) d.val.1 A₀ A A'' m j hm hmm hAm hjA hj0 hjm hA''j
  refine ⟨⟨d.c, y, ?_⟩, A'', b, hA''fg, hA0A.trans hAA'', hbA0, hb0, hbm, hden, hloc⟩
  exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AssociatedCoordinates.isRegularLocalModel_of_coords_eq_mul_units w K d.R.toSubring _ hκ' x0
    (fun i => u0 (Fin.castAdd d.c (Fin.cast hr.symm i))) hx (fun i => hu0 _) y
    (fun i => ((d.x (Fin.cast hr.symm i) : d.R) : Ω)) (fun i => d.val.1 _) u (fun i => e (Fin.cast hr.symm i))
    hu (fun i => he (Fin.cast hr.symm i)) hreg

theorem regularModelLocalization_of_existsSubalgebraLocalizing (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithValuationMaxIdealOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : ExistsSubalgebraLocalizingToRegularModel p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w :=
  regularModelLocalization_of_existsRegularModelOfApproximating hc h1 h2 (existsRegularModelOfApproximating_of_existsSubalgebraLocalizing h3)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

end SubalgebraLocalizingToRegularModel

end SubalgebraLocalizingToRegularModel

open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem mem_maximalIdeal_completionSubring_iff {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ)
    [IsLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))] (f : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) :
    f ∈ maximalIdeal _ ↔ w (f : Ω) < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have hle : w (f : Ω) ≤ 1 := valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) f.2
  constructor
  · intro hnu
    refine lt_of_le_of_ne hle fun h1 => hnu ?_
    have hinv : (f : Ω)⁻¹ ∈ adicCompletion w d.R.toSubring := ClosedBallIdeal.inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) f.2 h1
    have hf0 : (f : Ω) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have he : f * ⟨_, hinv⟩ = 1 := Subtype.ext (by
      show (f : Ω) * (f : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ hf0)
    exact IsUnit.of_mul_eq_one _ he
  · intro hlt hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hg' : (f : Ω) * (g : Ω) = 1 := congrArg Subtype.val hg
    have hgle : w (g : Ω) ≤ 1 := valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) g.2
    have key : w ((f : Ω) * (g : Ω)) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hgle).trans_lt hlt
    rw [hg', map_one] at key
    exact lt_irrefl _ key

def CompletionIsRegularWithCoords {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∃ _ : IsRegularLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)),
  IsAdicComplete (maximalIdeal (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))) (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∧
  Ideal.span (Set.range (Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d))) = maximalIdeal _ ∧
  ringKrullDim (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) = d.r + d.c ∧
  (∀ i, Prime (boundaryCoordInCompletion p w d i)) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))

def CompletionIsRegularWithCoordsOfIsComplete : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularWithCoords p Ω w d

variable {p Ω w}

theorem completionIsRegularWithValuationMaxIdeal_of_withCoords {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) (h : CompletionIsRegularWithCoords p Ω w d) :
    CompletionIsRegularWithValuationMaxIdeal p Ω w d := by
  obtain ⟨i1, h1, h3, h4, h5, h6⟩ := h
  exact ⟨i1, h1, mem_maximalIdeal_completionSubring_iff p Ω w d, h3, h4, h5, h6⟩

theorem completionIsRegularWithValuationMaxIdealOfIsComplete_of_withCoords (h : CompletionIsRegularWithCoordsOfIsComplete p Ω w) : CompletionIsRegularWithValuationMaxIdealOfIsComplete p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  exact completionIsRegularWithValuationMaxIdeal_of_withCoords d (h hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD)

theorem regularModelLocalization_of_withCoords_of_existsSubalgebra (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithCoordsOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : ExistsSubalgebraLocalizingToRegularModel p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w :=
  regularModelLocalization_of_existsSubalgebraLocalizing hc (completionIsRegularWithValuationMaxIdealOfIsComplete_of_withCoords h1) h2 h3

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
