module

public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZetaExpansion

@[expose] public section

section ZetaExpansionApproximation

open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R : Subring Ω} {m : ℕ} {Z : Fin m → R} {ζ : Ω} {b : ℕ}

theorem sum_mem_adicCompletionOrderGe {ι : Type*} (T : Finset ι) {f : ι → Ω} {n : ℕ} (hf : ∀ i ∈ T, f i ∈ adicCompletionOrderGe w R Z n) :
    ∑ i ∈ T, f i ∈ adicCompletionOrderGe w R Z n := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using zero_mem_adicCompletionOrderGe w n
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_adicCompletionOrderGe w (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem exists_zetaExpansion_approx_of_valuationHasSum (hc : ThickLocalUniformization.IsCompleteValuation w) (hR : ∀ x : R, w (x : Ω) ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    (hZ : ∀ k, w (Z k : Ω) ≤ δ) (hζ : w ζ = 1) (hb : 0 < b) {Rs : Subring Ω} (hRs : ∀ x : Rs, w (x : Ω) ≤ 1)
    {ms : ℕ} (zs : Fin ms → Rs) (hzs : ∀ k, w (zs k : Ω) ≤ δ)
    (hsplit : ∀ k, ∃ s : R, s ∈ Ideal.span (Set.range Z) ∧ ∃ B, B ≤ b ∧ (zs k : Ω) = (s : Ω) * ζ ^ B)
    (hstep : ∀ f : Rs, ∃ a : Rs, (a : Ω) ∈ R ∧ f - a ∈ Ideal.span (Set.range zs))
    (s0 : R) (hs0 : s0 ∈ Ideal.span (Set.range Z)) {B0 : ℕ} (hB0 : B0 ≤ b) {U0 ψ μ : Ω} (hU : U0 = s0 * ζ ^ B0)
    (psc : ℕ → Ω) (J : ℕ) (g : ℕ → ℕ → Rs) (hg : ∀ j, J < j → psc j = ∑ i ∈ Finset.range (J + 1), g j i * psc i)
    (Ee : ℕ → Rs) (mm : ℕ → R) (B : ℕ → ℕ) (hE1 : ∀ i, w (Ee i : Ω) = 1)
    (hterm : ∀ i, i ≤ J → psc i * U0 ^ i = Ee i * mm i * ζ ^ B i) (hψ : ValuationHasSum w (fun j => psc j * U0 ^ j) ψ)
    (P : ℕ → ℕ → Prop) [∀ t j, Decidable (P t j)] (hμ : 0 < w μ) (hle : ∀ j, j ≤ J → w (psc j * U0 ^ j) ≤ w μ)
    (hP : ∀ j, j ≤ J → w (psc j * U0 ^ j) = w μ → ∀ t, (P t j ↔ B j = t)) :
    ∃ Ψζ : ℕ → Ω, (∀ t, Ψζ t ∈ adicCompletionOrderGe w R Z 0) ∧ (∀ K, ∃ t₀, ∀ t, t₀ ≤ t → Ψζ t ∈ adicCompletionOrderGe w R Z K) ∧
      ValuationHasSum w (fun t => Ψζ t * ζ ^ t) ψ ∧
      ∀ t, w (Ψζ t * ζ ^ t - ∑ j ∈ (Finset.range (J + 1)).filter (fun j => P t j), psc j * U0 ^ j) < w μ := by
  classical
  have hEp := hasZetaExpansion_of_mem_span_pow w hc hR hδ hZ hζ hb hRs zs hzs hsplit hstep
  have hUn : ∀ (x : Rs) n, HasZetaExpansion w R Z ζ b (U0 ^ n * x) n := fun x n => by
    induction n with
    | zero => simpa using hEp 0 x (by simp)
    | succ n ih =>
      have := hasZetaExpansion_mul_zetaPow_succ w hR hb s0 hs0 hB0 ih
      rwa [← hU, ← mul_assoc, ← pow_succ'] at this
  have hUδ : w U0 ≤ δ := by
    have := valuation_le_pow_of_mem_span_pow w hR Z hZ 1 (by rw [pow_one]; exact hs0)
    rw [hU, map_mul, map_pow, hζ, one_pow, mul_one]; simpa using this
  let f : ℕ → ℕ → Ω := fun i k => U0 ^ (J + 1 + k - i) * ((Ee i * g (J + 1 + k) i : Rs) : Ω)
  have hQ : ∀ i, ∃ Q, i ≤ J → ValuationHasSum w (f i) Q := fun i => by
    by_cases hi : i ≤ J
    · obtain ⟨Q, hQ⟩ := WeierstrassPreparation.exists_valuationHasSum_of_tendsto_zero w hc (a := f i) fun ε hε => by
        obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hδ
        refine ⟨N, fun k hk => ?_⟩
        simp only [f, map_mul w, map_pow]
        refine ((mul_le_of_le_one_right zero_le (hRs _)).trans ?_).trans_lt hN
        exact (pow_le_pow_left' hUδ _).trans (pow_le_pow_right_of_le_one' hδ.le (by omega))
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Q hQ using hQ
  choose a haR ha using fun i => hstep (Ee i)
  have hG : ∀ i, ∃ Γ : ℕ → Ω, i ≤ J → (∀ k, Γ k ∈ adicCompletionOrderGe w R Z (max 1 (k / b))) ∧
      ValuationHasSum w (fun k => Γ k * ζ ^ k) (((Ee i - a i : Rs) : Ω) + Q i) := fun i => by
    by_cases hi : i ≤ J
    · obtain ⟨Γ, h⟩ := hasZetaExpansion_add w (hEp 1 (Ee i - a i) (by rw [pow_one]; exact ha i))
        (hasZetaExpansion_of_valuationHasSum w hc hR hδ hZ hζ (d := 1) (fun k => hasZetaExpansion_mono w (by omega) (hUn _ _)) (hQ i hi))
      exact ⟨Γ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Γ hΓ using hG
  let A : ℕ → ℕ → Ω := fun i k => (if k = 0 then (a i : Ω) else 0) + Γ i k
  have hAH : ∀ i, i ≤ J → ∀ k, A i k ∈ adicCompletionOrderGe w R Z (k / b) := fun i hi k => by
    refine add_mem_adicCompletionOrderGe w ?_ (mem_adicCompletionOrderGe_of_le w (le_max_right _ _) ((hΓ i hi).1 k))
    split_ifs with hk
    · subst hk; rw [Nat.zero_div]; exact coe_mem_adicCompletionOrderGe_zero w (Z := Z) ⟨a i, haR i⟩
    · exact zero_mem_adicCompletionOrderGe w _
  have hAs : ∀ i, i ≤ J → ValuationHasSum w (fun k => A i k * ζ ^ k) (Ee i + Q i) := fun i hi => by
    have h1 := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero (w := w) (a := fun k => (if k = 0 then (a i : Ω) else 0) * ζ ^ k) 1
      (fun k hk => by rw [if_neg (by omega), zero_mul])
    have h2 := WeierstrassPreparation.valuationHasSum_add w h1 (hΓ i hi).2
    have e : ∑ k ∈ Finset.range 1, (if k = 0 then (a i : Ω) else 0) * ζ ^ k + (((Ee i - a i : Rs) : Ω) + Q i) =
        Ee i + Q i := by
      rw [Finset.sum_range_one, if_pos rfl, pow_zero]; push_cast; ring
    rw [e] at h2
    exact AdicExpansion.valuationHasSum_congr w (fun k => by simp only [A]; ring) h2
  have hJ : ∀ {i}, i ∈ Finset.range (J + 1) → i ≤ J := fun hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hψe : ψ = ∑ i ∈ Finset.range (J + 1), (mm i : Ω) * ζ ^ B i * (Ee i + Q i) := by
    have h1 := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero (w := w) (a := fun j => if j < J + 1 then psc j * U0 ^ j else 0) (J + 1)
      (fun k hk => if_neg (by omega))
    have h2 := WeierstrassPreparation.valuationHasSum_shift w (WeierstrassPreparation.valuationHasSum_finsetSum w (Finset.range (J + 1)) _ _ fun i hi =>
      AdicExpansion.valuationHasSum_mul_left w ((mm i : Ω) * ζ ^ B i) (hQ i (hJ hi))) (J + 1)
    have h3 := WeierstrassPreparation.valuationHasSum_add w h1 h2
    refine (WeierstrassPreparation.valuationHasSum_unique w hψ (AdicExpansion.valuationHasSum_congr w (fun j => ?_) h3)).trans ?_
    · by_cases hj : j < J + 1
      · rw [if_pos hj, if_neg (by omega), add_zero]
      · rw [if_neg hj, if_pos (by omega), zero_add, hg j (by omega), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := hJ hi
        have e1 : J + 1 + (j - (J + 1)) = j := by omega
        have e2 : U0 ^ j = U0 ^ i * U0 ^ (j - i) := by rw [← pow_add]; congr 1; omega
        simp only [f, e1]
        rw [e2]; push_cast
        linear_combination (-(g j i : Ω) * U0 ^ (j - i)) * hterm i hi'
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos (Finset.mem_range.1 hi), hterm i (hJ hi)]; ring
  let T : ℕ → ℕ → Ω := fun i t => (mm i : Ω) * if B i ≤ t then A i (t - B i) else 0
  have hTH : ∀ n t, (∀ i, i ≤ J → B i ≤ t → n ≤ (t - B i) / b) → ∑ i ∈ Finset.range (J + 1), T i t ∈ adicCompletionOrderGe w R Z n :=
    fun n t h => sum_mem_adicCompletionOrderGe w _ fun i hi => mul_mem_adicCompletionOrderGe w hR _ (by
      split_ifs with hB
      · exact mem_adicCompletionOrderGe_of_le w (h i (hJ hi) hB) (hAH i (hJ hi) _)
      · exact zero_mem_adicCompletionOrderGe w _)
  refine ⟨fun t => ∑ i ∈ Finset.range (J + 1), T i t, fun t => hTH 0 t fun _ _ _ => Nat.zero_le _, fun K =>
    ⟨(Finset.range (J + 1)).sup B + K * b, fun t ht => hTH K t fun i hi _ => ?_⟩, ?_, fun t => ?_⟩
  · have : B i ≤ (Finset.range (J + 1)).sup B := Finset.le_sup (f := B) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact (Nat.le_div_iff_mul_le hb).2 (by omega)
  · rw [hψe]
    refine AdicExpansion.valuationHasSum_congr w (fun t => ?_) (WeierstrassPreparation.valuationHasSum_finsetSum w (Finset.range (J + 1)) _ _ fun i hi =>
      AdicExpansion.valuationHasSum_mul_left w ((mm i : Ω) * ζ ^ B i) (WeierstrassPreparation.valuationHasSum_shift w (hAs i (hJ hi)) (B i)))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T]
    split_ifs with hB
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hB
      rw [Nat.add_sub_cancel_left, pow_add]; ring
    · ring
  · rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine w.map_sum_lt hμ.ne' fun i hi => ?_
    have hi' := hJ hi
    have hm : w (psc i * U0 ^ i) = w (mm i : Ω) := by
      rw [hterm i hi', map_mul, map_mul, map_pow, hE1, hζ, one_pow, one_mul, mul_one]
    have hΓ1 : ∀ k, w (Γ i k) < 1 := fun k =>
      (valuation_le_pow_of_mem_adicCompletionOrderGe w hR hZ (mem_adicCompletionOrderGe_of_le w (le_max_left _ _) ((hΓ i hi').1 k))).trans_lt (by rw [pow_one]; exact hδ)
    have key : ∀ x : Ω, w x < 1 → w ((mm i : Ω) * x * ζ ^ t) < w μ := fun x hx => by
      rw [map_mul, map_mul, map_pow, hζ, one_pow, mul_one, ← hm]
      exact (mul_le_mul_of_nonneg_right (hle i hi') zero_le).trans_lt (mul_lt_of_lt_one_right hμ hx)
    rcases (hle i hi').lt_or_eq with hlt | heq
    · refine w.map_sub_lt ?_ (by split_ifs; exacts [hlt, by simpa using hμ])
      have : w (if B i ≤ t then A i (t - B i) else 0) ≤ 1 := by
        split_ifs
        · simpa using valuation_le_pow_of_mem_adicCompletionOrderGe w hR hZ (mem_adicCompletionOrderGe_of_le w (Nat.zero_le _) (hAH i hi' _))
        · simp
      simp only [T]
      rw [map_mul, map_mul, map_pow, hζ, one_pow, mul_one, ← hm]
      exact (mul_le_of_le_one_right zero_le this).trans_lt hlt
    · by_cases hBt : B i = t
      · rw [if_pos ((hP i hi' heq t).2 hBt), hterm i hi']
        have e : T i t * ζ ^ t - Ee i * mm i * ζ ^ B i = (mm i : Ω) * (Γ i 0 - ((Ee i - a i : Rs) : Ω)) * ζ ^ t := by
          simp only [T, A, hBt, le_refl, if_true, Nat.sub_self]; push_cast; ring
        rw [e]
        refine key _ (w.map_sub_lt (hΓ1 0) ?_)
        exact (valuation_le_pow_of_mem_span_pow w hRs zs hzs 1 (by rw [pow_one]; exact ha i)).trans_lt (by rw [pow_one]; exact hδ)
      · rw [if_neg (fun h => hBt ((hP i hi' heq t).1 h)), sub_zero]
        refine key _ ?_
        split_ifs with hB
        · simp only [A]; rw [if_neg (by omega), zero_add]; exact hΓ1 _
        · simp

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion

end ZetaExpansionApproximation

section ZetaExpansionOfMonomialSeries

open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRefinement.ZetaExpansion IsLocalRing

variable (p : ℕ) [Fact p.Prime]

def ExistsZetaExpansionOfMonomialSeries : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → IsTriviallyValued w κ → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w l) →
  ∀ (Sp : CoordinateChart p w κ l) (κS κ1 : Subfield Ω) (l1 : IntermediateField κ1 Ω) (S1 : CoordinateChart p w κ1 l1)
    (ζ U0 ψ μ : Ω) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω) (psc E : ℕ → Ω) (J : ℕ)
    (N : ℕ → Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ → ℕ) (P : ℕ → ℕ → Prop) [∀ t j, Decidable (P t j)],
  w ζ = 1 → Desingularization.MultiplicativelyIndependentValues w xn → (∀ k, w (xn k) < 1) →
  (∀ i, ∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ), Sp.boundary p w i = (∏ k, xn k ^ A k) * ζ ^ B) →
  (∃ (A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ) (B : ℕ), (∀ k, 1 ≤ A k) ∧ U0 = (∏ k, xn k ^ A k) * ζ ^ B) →
  (∀ x ∈ κS, x ∈ adicCompletion w Sp.ambientSubring) → (∀ f ∈ adicCompletion w Sp.ambientSubring, ∃ g ∈ κS, w (f - g) < 1) → IsTriviallyValued w κS →
  κ1 ≤ κS →
  (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪
    Set.range (fun i => ((Sp.y i : Sp.S) : Ω))) : Set Ω) →
  (∀ f : Ω, f ∈ S1.ambientSubring ↔ ∃ g ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))),
      ∃ h ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))), w h = 1 ∧ f = g / h) →
  (∀ j, psc j ∈ adicCompletion w Sp.ambientSubring) → ValuationHasSum w (fun j => psc j * U0 ^ j) ψ →
  (∀ j, J < j → ∃ g : Fin (J + 1) → Ω, (∀ i, g i ∈ adicCompletion w Sp.ambientSubring) ∧ psc j = ∑ i, g i * psc i) →
  (∀ j, j ≤ J → psc j ≠ 0 → E j ∈ adicCompletion w Sp.ambientSubring ∧ E j ≠ 0 ∧ (E j)⁻¹ ∈ adicCompletion w Sp.ambientSubring ∧
    psc j * U0 ^ j = E j * (∏ k, xn k ^ N j k) * ζ ^ B j) →
  0 < w μ → (∀ j, j ≤ J → w (psc j * U0 ^ j) ≤ w μ) →
  (∀ j, j ≤ J → w (psc j * U0 ^ j) = w μ → ∀ t, (P t j ↔ B j = t)) →
  ∃ Ψζ : ℕ → Ω, (∀ t, Ψζ t ∈ adicCompletion w S1.ambientSubring) ∧ (∀ K, ∃ t₀, ∀ t, t₀ ≤ t → StepCompletionInclusions.IsAdicLimitInPow w S1.ambientSubring K (Ψζ t)) ∧
    ValuationHasSum w (fun t => Ψζ t * ζ ^ t) ψ ∧
    ∀ t, w (Ψζ t * ζ ^ t - ∑ j ∈ (Finset.range (J + 1)).filter (fun j => P t j), psc j * U0 ^ j) < w μ

theorem exists_zetaExpansion_of_monomialSeries : ExistsZetaExpansionOfMonomialSeries.{u} p := by
  intro Ω _ _ _ w hc κ l hFF hκ hvff hth Sp κS κ1 l1 S1 ζ U0 ψ μ xn psc E J N B P _ hζ hxind hxlt hbd hU0 hκS1 hκS2
    htrivS hκ1 hl1 hS1 hpsc hψ htail hE hμ hdom hP
  classical
  obtain ⟨_, _, _, hle, hmax, hspan, _⟩ := Sp.regm
  obtain ⟨_, _, _, hle1, _, _, _⟩ := S1.regm
  have memSp : ∀ y : Sp.S, ((y : l) : Ω) ∈ Sp.ambientSubring := fun y => ⟨_, y.2, rfl⟩
  have hwSp : ∀ x : Sp.ambientSubring, w (x : Ω) ≤ 1 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    rw [← hyx]; exact hle ⟨y, hy⟩
  have hwS1 : ∀ x : S1.ambientSubring, w (x : Ω) ≤ 1 := by
    intro x
    obtain ⟨y, hy, hyx⟩ := x.2
    rw [← hyx]; exact hle1 ⟨y, hy⟩
  have hy_lt : ∀ i, w (((Sp.y i : Sp.S) : l) : Ω) < 1 := by
    intro i
    have : Fin.append Sp.x Sp.y (Fin.natAdd _ i) ∈ maximalIdeal Sp.S := by
      rw [← hspan]; exact Ideal.subset_span ⟨_, rfl⟩
    rw [Fin.append_right] at this
    exact (hmax _).1 this
  have hz_mem : ∀ k, Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k ∈ Sp.ambientSubring := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact memSp _
    · rw [Fin.append_right]; exact memSp _
  have hz_lt : ∀ k, w (Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k) < 1 := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact valuation_boundary_lt_one Sp i
    · rw [Fin.append_right]; exact hy_lt i
  have adj_mem : ∀ g ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range (fun i => ((Sp.y i : Sp.S) : Ω))),
      g ∈ S1.ambientSubring := fun g hg => (hS1 g).2 ⟨g, hg, 1, Subalgebra.one_mem _, map_one w, (div_one g).symm⟩
  have hZ1mem : ∀ k, Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k ∈ S1.ambientSubring := by
    intro k
    refine adj_mem _ (Algebra.subset_adjoin ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · left; exact ⟨i, by rw [Fin.append_left]⟩
    · right; exact ⟨i, by rw [Fin.append_right]⟩
  have hZ1_lt : ∀ k, w (Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k) < 1 := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hxlt i
    · rw [Fin.append_right]; exact hy_lt i
  obtain ⟨Z1, hZ1v⟩ : ∃ Z1 : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + Sp.c) → S1.ambientSubring,
      ∀ k, (Z1 k : Ω) = Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k :=
    ⟨fun k => ⟨_, hZ1mem k⟩, fun _ => rfl⟩
  have hZ1x : ∀ j, (Z1 (Fin.castAdd Sp.c j) : Ω) = xn j := fun j => by
    rw [hZ1v, Fin.append_left]
  let δ : ℝ≥0 := (Finset.univ.sup fun k => w (Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k)) ⊔
    (Finset.univ.sup fun k => w (Fin.append xn (fun i => ((Sp.y i : Sp.S) : Ω)) k))
  have hδ : δ < 1 := sup_lt_iff.2 ⟨(Finset.sup_lt_iff (by simp)).2 fun k _ => hz_lt k,
    (Finset.sup_lt_iff (by simp)).2 fun k _ => hZ1_lt k⟩
  have hzδ : ∀ k, w (Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k) ≤ δ := fun k =>
    le_sup_of_le_left (Finset.le_sup (f := fun k => w (Fin.append (Sp.boundary p w)
      (fun i => ((Sp.y i : Sp.S) : Ω)) k)) (Finset.mem_univ k))
  have hZδ : ∀ k, w (Z1 k : Ω) ≤ δ := fun k => hZ1v k ▸
    le_sup_of_le_right (Finset.le_sup (f := fun k => w (Fin.append xn
      (fun i => ((Sp.y i : Sp.S) : Ω)) k)) (Finset.mem_univ k))
  have prodI : ∀ A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ, (∃ j, 1 ≤ A j) →
      (∏ j, Z1 (Fin.castAdd Sp.c j) ^ A j) ∈ Ideal.span (Set.range Z1) := by
    intro A ⟨j, hj⟩
    classical
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
      (Ideal.subset_span (Set.mem_range_self (Fin.castAdd Sp.c j))) _ (by omega))
  have prodC : ∀ A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ,
      ((∏ j, Z1 (Fin.castAdd Sp.c j) ^ A j : S1.ambientSubring) : Ω) = ∏ j, xn j ^ A j := by
    intro A
    push_cast
    exact Finset.prod_congr rfl fun j _ => by rw [hZ1x]
  let Rs := AdicCompletionMembership.completionSubring w Sp.ambientSubring hwSp
  have hRs : ∀ x : Rs, w (x : Ω) ≤ 1 := fun x => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w Sp.ambientSubring hwSp x.2
  obtain ⟨zs, hzsv⟩ : ∃ zs : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + Sp.c) → Rs,
      ∀ k, (zs k : Ω) = Fin.append (Sp.boundary p w) (fun i => ((Sp.y i : Sp.S) : Ω)) k :=
    ⟨fun k => ⟨_, AdicCompletionMembership.mem_adicCompletion_of_mem w Sp.ambientSubring (hz_mem k)⟩, fun _ => rfl⟩
  have hzsδ : ∀ k, w (zs k : Ω) ≤ δ := fun k => by rw [hzsv]; exact hzδ k
  choose Ab Bb hAB using hbd
  obtain ⟨exponents, B0, hA0, hU0e⟩ := hU0
  have hBb : ∀ i, Bb i ≤ Finset.univ.sup Bb + B0 + 1 := fun i => by
    have := Finset.le_sup (f := Bb) (Finset.mem_univ i); omega
  have hsplit : ∀ k, ∃ s : S1.ambientSubring, s ∈ Ideal.span (Set.range Z1) ∧ ∃ B, B ≤ Finset.univ.sup Bb + B0 + 1 ∧
      (zs k : Ω) = (s : Ω) * ζ ^ B := by
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have hA : ∃ j, 1 ≤ Ab i j := by
        by_contra hne
        push Not at hne
        have h0 : Sp.boundary p w i = ζ ^ Bb i := by
          rw [hAB i]
          have : ∀ j, xn j ^ Ab i j = 1 := fun j => by
            rw [show Ab i j = 0 by have := hne j; omega, pow_zero]
          simp [this]
        have := valuation_boundary_lt_one Sp i
        rw [h0, map_pow, hζ, one_pow] at this
        exact lt_irrefl _ this
      refine ⟨_, prodI _ hA, Bb i, hBb i, ?_⟩
      rw [hzsv, Fin.append_left, hAB i, prodC]
    · refine ⟨Z1 (Fin.natAdd _ i), Ideal.subset_span (Set.mem_range_self _), 0, Nat.zero_le _, ?_⟩
      rw [hzsv, hZ1v, Fin.append_right, Fin.append_right, pow_zero, mul_one]
  have hstep : ∀ f : Rs, ∃ a : Rs, (a : Ω) ∈ S1.ambientSubring ∧ f - a ∈ Ideal.span (Set.range zs) := by
    intro f
    obtain ⟨g, hgκ, hlt⟩ := hκS2 f f.2
    have hgS1 : g ∈ S1.ambientSubring := adj_mem g (Subalgebra.algebraMap_mem _ (⟨g, hgκ⟩ : κS))
    let a : Rs := ⟨g, hκS1 g hgκ⟩
    obtain ⟨s, hs, heq⟩ := ChartRefinement.MonomialTaylorExpansion.exists_eq_sum_mul_of_mem_adicCompletion_of_lt_one hc hFF hvff hth Sp ((f : Ω) - g) (f - a).2 hlt
    refine ⟨a, hgS1, ?_⟩
    have e : f - a = ∑ k, (⟨s k, hs k⟩ : Rs) * zs k := by
      apply Subtype.ext
      show (f : Ω) - g = ((∑ k, (⟨s k, hs k⟩ : Rs) * zs k : Rs) : Ω)
      rw [heq]
      push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [hzsv, mul_comm]
    rw [e]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))
  have hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l) := MonomialFractions.rationalRank_pos_of_isRankOneFunctionFieldValuation κ l hvff
  have hs0 := prodI exponents ⟨⟨0, hr⟩, hA0 _⟩
  have hg : ∀ j, ∃ g : ℕ → Rs, J < j → psc j = ∑ i ∈ Finset.range (J + 1), (g i : Ω) * psc i := fun j => by
    by_cases hj : J < j
    · obtain ⟨g, hg, he⟩ := htail j hj
      refine ⟨fun i => if h : i < J + 1 then ⟨g ⟨i, h⟩, hg _⟩ else 0, fun _ => ?_⟩
      rw [he, ← Fin.sum_univ_eq_sum_range
        (fun i => (((if h : i < J + 1 then ⟨g ⟨i, h⟩, hg _⟩ else 0 : Rs)) : Ω) * psc i)]
      exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
    · exact ⟨0, fun h => absurd h hj⟩
  choose g hg using hg
  have hEm : ∀ i, ∃ (e : Rs) (m : S1.ambientSubring), w (e : Ω) = 1 ∧
      (i ≤ J → psc i * U0 ^ i = e * m * ζ ^ B i) := fun i => by
    by_cases hi : i ≤ J ∧ psc i ≠ 0
    · obtain ⟨h1, h2, h3, h4⟩ := hE i hi.1 hi.2
      refine ⟨⟨E i, h1⟩, ∏ j, Z1 (Fin.castAdd Sp.c j) ^ N i j, ?_, fun _ => by rw [prodC]; exact h4⟩
      have h5 := hRs ⟨_, h3⟩
      have hpos : 0 < w (E i) := (Valuation.pos_iff w).2 h2
      exact le_antisymm (hRs ⟨_, h1⟩) (by rwa [map_inv₀, inv_le_one₀ hpos] at h5)
    · refine ⟨1, 0, by simp, fun h => ?_⟩
      have : psc i = 0 := by by_contra h0; exact hi ⟨h, h0⟩
      simp [this]
  choose Ee mm hE1 hterm using hEm
  obtain ⟨Φ, h0, hK, hs, hb⟩ := exists_zetaExpansion_approx_of_valuationHasSum w hc hwS1 hδ hZδ hζ (b := Finset.univ.sup Bb + B0 + 1)
    (by omega) hRs zs hzsδ hsplit hstep _ hs0 (B0 := B0) (by omega) (by rw [prodC]; exact hU0e)
    psc J g hg Ee mm B hE1 hterm hψ P hμ hdom hP
  refine ⟨Φ, fun t => mem_adicCompletion_of_mem_adicCompletionOrderGe_zero w hδ hZδ (h0 t), fun K => ?_, hs, hb⟩
  obtain ⟨t₀, ht₀⟩ := hK K
  have hle' : Ideal.span (Set.range Z1) ≤ StepCompletionInclusions.smallValueIdeal w S1.ambientSubring := Ideal.span_le.2 (by
    rintro _ ⟨k, rfl⟩; exact Ideal.subset_span ((hZδ k).trans_lt hδ))
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := ht₀ t ht
  exact ⟨r, fun n => Ideal.pow_right_mono hle' _ (h1 n), fun n => Ideal.pow_right_mono hle' _ (h2 n), h3⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

end ZetaExpansionOfMonomialSeries

end
