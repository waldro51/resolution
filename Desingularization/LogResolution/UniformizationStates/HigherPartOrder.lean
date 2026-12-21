import Desingularization.LogResolution.UniformizationStates.IteratedTaylorAlgHom

section LinearHigherDecomposition

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem hasSubst_sumVariables : HasSubst (fun _ : Unit => (sumVariables : MvPowerSeries (Option Unit) K)) :=
  hasSubst_of_constantCoeff_zero (fun _ => by simp [sumVariables])

theorem hasSubst_X_none : HasSubst (fun _ : Unit => (X none : MvPowerSeries (Option (Fin n)) K)) :=
  hasSubst_of_constantCoeff_zero (fun _ => by simp)

noncomputable def substSum (f : PowerSeries K) : MvPowerSeries (Option Unit) K :=
  subst (fun _ : Unit => (sumVariables : MvPowerSeries (Option Unit) K)) f

noncomputable def substFirstVariable (f : PowerSeries K) : MvPowerSeries (Option (Fin n)) K :=
  subst (fun _ : Unit => (X none : MvPowerSeries (Option (Fin n)) K)) f

theorem substSum_mul (f g : PowerSeries K) : substSum (f * g) = substSum f * substSum g := subst_mul hasSubst_sumVariables f g

theorem substSum_one : substSum (1 : PowerSeries K) = 1 := by
  rw [substSum, ← coe_substAlgHom hasSubst_sumVariables, map_one]

theorem substSum_zero : substSum (0 : PowerSeries K) = 0 := by
  rw [substSum, ← coe_substAlgHom hasSubst_sumVariables, map_zero]

noncomputable def substSumRingHom : PowerSeries K →+* MvPowerSeries (Option Unit) K :=
  (substAlgHom (hasSubst_sumVariables (K := K))).toRingHom

theorem substSumRingHom_apply (f : PowerSeries K) : substSumRingHom f = substSum f := by
  show substAlgHom hasSubst_sumVariables f = _
  rw [coe_substAlgHom]
  rfl

theorem subst_shiftSubstMap_substFirstVariable {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (f : PowerSeries K) : subst (shiftSubstMap ε) (substFirstVariable f) = substSum f := by
  rw [substFirstVariable, subst_comp_subst_apply hasSubst_X_none (hasSubst_shiftSubstMap hε0), substSum]
  congr 1
  funext _
  rw [subst_X (hasSubst_shiftSubstMap hε0)]
  rfl

theorem coeff_substFirstVariable (f : PowerSeries K) (D : Option (Fin n) →₀ ℕ) :
    coeff D (substFirstVariable f : MvPowerSeries (Option (Fin n)) K) =
      if D.some = 0 then PowerSeries.coeff (D none) f else 0 := by
  classical
  rw [substFirstVariable, coeff_subst hasSubst_X_none, finsum_eq_single _ (Finsupp.single () (D none))]
  · rw [Finsupp.prod_single_index (by simp), X_pow_eq, coeff_monomial, smul_eq_mul, coeff_unit_eq_powerSeries_coeff]
    simp only [Finsupp.single_eq_same]
    by_cases h : D.some = 0
    · rw [if_pos, if_pos h, mul_one]
      rw [← optionElim_none_some_eq_self D, h]
      ext o
      cases o <;> simp
    · rw [if_neg, if_neg h, mul_zero]
      intro hD
      apply h
      rw [hD]
      ext
      simp
  · intro D' hD'
    rw [smul_eq_mul]
    have : D' = Finsupp.single () (D' ()) := by ext; simp
    rw [this, Finsupp.prod_single_index (by simp), X_pow_eq, coeff_monomial, if_neg, mul_zero]
    rintro rfl
    apply hD'
    rw [this]
    simp

theorem weightedCoeffBoundedUpToDegree_substSum {ρ B : ℝ≥0} {f : PowerSeries K} (hf : ∀ m, weightedValue v ρ f m ≤ B) (d : ℕ) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (substSum f) B d := by
  refine weightedCoeffBoundedUpToDegree_subst _ hasSubst_sumVariables (fun _ => ?_) (fun _ => ρ) (fun _ => weightedCoeffBoundedUpToDegree_sumVariables ρ d) f B (fun D _ => ?_)
  · intro e he
    have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
    subst this
    simp [sumVariables]
  · rw [mvWeightedValue, monomialWeight_const, coeff_unit_eq_powerSeries_coeff]
    have : D.degree = D () := by rw [Finsupp.degree_eq_sum]; simp
    rw [this]
    exact hf _

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

noncomputable def linearPart (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) : MvPowerSeries (Option (Fin n)) K :=
  ∑ j, substFirstVariable (coeffwiseDerivative T j (θ (τ i))) * X (some j)

theorem some_eq_zero_iff (F : Option (Fin n) →₀ ℕ) : F.some = 0 ↔ ∀ i, F (some i) = 0 := by
  constructor
  · intro h i
    have := congrArg (fun G => G i) h
    simpa using this
  · intro h
    ext i
    simp [h]

theorem exists_eq_single_of_degree_eq_one (F : Fin n →₀ ℕ) (h : F.degree = 1) : ∃ j, F = Finsupp.single j 1 := by
  classical
  rw [Finsupp.degree_eq_sum] at h
  have hne : ∃ j, F j ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  obtain ⟨j, hj⟩ := hne
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => F i) (Finset.mem_univ j)
  rw [h] at hsplit
  have hj1 : F j = 1 := by omega
  have hrest : ∀ i ∈ Finset.univ.erase j, F i = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega)
  refine ⟨j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij
    simp [hj1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hij)]
    exact hrest i (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)

theorem coeff_substFirstVariable_mul_X (f : PowerSeries K) (j : Fin n) (D : Option (Fin n) →₀ ℕ) :
    coeff D (substFirstVariable f * X (some j) : MvPowerSeries (Option (Fin n)) K) =
      if 1 ≤ D (some j) ∧ ∀ i, i ≠ j → D (some i) = 0 then
        (if D (some j) = 1 then PowerSeries.coeff (D none) f else 0) else 0 := by
  classical
  rw [X, coeff_mul_monomial, mul_one]
  by_cases h1 : 1 ≤ D (some j)
  · rw [if_pos (Finsupp.single_le_iff.2 h1), coeff_substFirstVariable]
    have hs : ((D - Finsupp.single (some j) 1).some = 0) ↔
        (D (some j) = 1 ∧ ∀ i, i ≠ j → D (some i) = 0) := by
      rw [some_eq_zero_iff]
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h j
          simp at this
          omega
        · have := h i
          simpa [Finsupp.single_apply, hi, Ne.symm hi] using this
      · rintro ⟨ha, hb⟩ i
        by_cases hij : i = j
        · subst hij
          simp [ha]
        · simp [Finsupp.single_apply, hij, Ne.symm hij, hb i hij]
    by_cases h2 : D (some j) = 1 ∧ ∀ i, i ≠ j → D (some i) = 0
    · rw [if_pos (hs.2 h2), if_pos ⟨h1, h2.2⟩, if_pos h2.1]
      simp
    · rw [if_neg (fun h => h2 (hs.1 h))]
      by_cases h3 : ∀ i, i ≠ j → D (some i) = 0
      · rw [if_pos ⟨h1, h3⟩, if_neg (fun h => h2 ⟨h, h3⟩)]
      · rw [if_neg (fun h => h3 h.2)]
  · rw [if_neg (fun h => h1 (Finsupp.single_le_iff.1 h)), if_neg (fun h => h1 h.1)]

theorem coeff_linearPart_of_eq_single (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i j : Fin n) (D : Option (Fin n) →₀ ℕ) (hD : D.some = Finsupp.single j 1) :
    coeff D (linearPart θ T τ i) = PowerSeries.coeff (D none) (coeffwiseDerivative T j (θ (τ i))) := by
  classical
  have hD' : ∀ i', D (some i') = if i' = j then 1 else 0 := by
    intro i'
    have := congrArg (fun G => G i') hD
    simp only [Finsupp.some_apply] at this
    rw [this, Finsupp.single_apply]
    by_cases h : i' = j
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [linearPart, map_sum, Finset.sum_eq_single j]
  · rw [coeff_substFirstVariable_mul_X, if_pos ⟨by simp [hD'], fun i' hi' => by simp [hD', hi']⟩,
      if_pos (by simp [hD'])]
  · intro j' _ hj'
    rw [coeff_substFirstVariable_mul_X, if_neg]
    intro h
    have := h.1
    rw [hD' j', if_neg hj'] at this
    omega
  · simp

theorem coeff_linearPart_of_degree_ne_one (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) (D : Option (Fin n) →₀ ℕ) (hD : D.some.degree ≠ 1) :
    coeff D (linearPart θ T τ i) = 0 := by
  classical
  rw [linearPart, map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [coeff_substFirstVariable_mul_X]
  split_ifs with h1 h2
  · exfalso
    apply hD
    have : D.some = Finsupp.single j 1 := by
      ext i'
      by_cases hij : i' = j
      · subst hij
        simp [h2]
      · simp [Finsupp.single_apply, hij, Ne.symm hij, h1.2 i' hij]
    rw [this]
    simp
  · rfl
  · rfl

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

noncomputable def higherPart (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) : MvPowerSeries (Option (Fin n)) K :=
  partInvolvingX (composedTaylorRingHom θ T (τ i)) - linearPart θ T τ i

theorem coeff_higherPart_of_degree_le_one (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (i : Fin n) (D : Option (Fin n) →₀ ℕ) (hD : D.some.degree ≤ 1) :
    coeff D (higherPart θ T τ i) = 0 := by
  rw [higherPart, map_sub, coeff_partInvolvingX]
  rcases Nat.lt_or_ge D.some.degree 1 with h0 | h1
  · have hz : D.some = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
    rw [if_pos ((some_eq_zero_iff D).1 hz), coeff_linearPart_of_degree_ne_one θ T τ i D (by omega), sub_zero]
  · obtain ⟨j, hj⟩ := exists_eq_single_of_degree_eq_one D.some (by omega)
    rw [if_neg, coeff_linearPart_of_eq_single θ T τ i j D hj, coeff_composedTaylorRingHom, hj, coeff_coeffwiseDerivative]
    · exact sub_self _
    · intro h
      have := (some_eq_zero_iff D).2 h
      rw [hj] at this
      simp at this

theorem mvWeightedValue_higherPart_le (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {τ : Fin n → K} {c x ρ : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1) (i : Fin n)
    (hτb : ∀ m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) (D : Option (Fin n) →₀ ℕ) :
    mvWeightedValue v (variableWeights ρ x (fun i => v (τ i))) (higherPart θ T τ i) D ≤ (c ^ 2 * x) ^ 2 * v (τ i) := by
  by_cases hD : D.some.degree ≤ 1
  · rw [mvWeightedValue, coeff_higherPart_of_degree_le_one θ T τ i D hD]
    simp
  push Not at hD
  rw [mvWeightedValue, higherPart, map_sub, coeff_linearPart_of_degree_ne_one θ T τ i D (by omega), sub_zero, coeff_partInvolvingX, if_neg]
  swap
  · intro h
    have := (some_eq_zero_iff D).2 h
    rw [this] at hD
    simp at hD
  rw [coeff_composedTaylorRingHom, monomialWeight_variableWeights]
  have hT := hTay (PowerSeries.coeff (D none) (θ (τ i))) D.some
  simp only [Finsupp.some_apply] at hT
  have hB := hτb (D none)
  rw [weightedValue] at hB
  set d := D.some.degree
  calc v (coeff D.some (T (PowerSeries.coeff (D none) (θ (τ i))))) *
        (ρ ^ D none * (x ^ d * ∏ i, v (τ i) ^ D (some i)))
      = (v (coeff D.some (T (PowerSeries.coeff (D none) (θ (τ i))))) * ∏ i, v (τ i) ^ D (some i)) *
          (x ^ d * ρ ^ D none) := by ring
    _ ≤ (c ^ (2 * d) * v (PowerSeries.coeff (D none) (θ (τ i)))) * (x ^ d * ρ ^ D none) :=
        mul_le_mul_of_nonneg_right hT zero_le
    _ = (c ^ 2 * x) ^ d * (v (PowerSeries.coeff (D none) (θ (τ i))) * ρ ^ D none) := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ (c ^ 2 * x) ^ 2 * v (τ i) :=
        mul_le_mul (pow_le_pow_of_le_one zero_le hcx (by omega)) hB zero_le zero_le

noncomputable def higherPartSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    MvPowerSeries (Option Unit) K := subst (shiftSubstMap ε) (higherPart θ T τ i)

theorem shiftedTaylorSubst_eq_add_linear_add_higherPartSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) {ε : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (i : Fin n) :
    shiftedTaylorSubst θ T ε (τ i) = shiftedTaylorSubst θ T (fun _ => 0) (τ i) +
      ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * ε j + higherPartSubst θ T τ ε i := by
  have h1 := subst_sub_subst_zero_eq_subst_partInvolvingX hε0 (composedTaylorRingHom θ T (τ i))
  have h2 : partInvolvingX (composedTaylorRingHom θ T (τ i)) = linearPart θ T τ i + higherPart θ T τ i := by rw [higherPart]; ring
  have h3 : subst (shiftSubstMap ε) (linearPart θ T τ i) = ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * ε j := by
    rw [linearPart, ← coe_substAlgHom (hasSubst_shiftSubstMap hε0), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, coe_substAlgHom, subst_shiftSubstMap_substFirstVariable hε0, subst_X (hasSubst_shiftSubstMap hε0)]
    rfl
  have h4 : subst (shiftSubstMap ε) (partInvolvingX (composedTaylorRingHom θ T (τ i))) =
      subst (shiftSubstMap ε) (linearPart θ T τ i) + subst (shiftSubstMap ε) (higherPart θ T τ i) := by
    rw [h2, subst_add (hasSubst_shiftSubstMap hε0)]
  rw [shiftedTaylorSubst, shiftedTaylorSubst, higherPartSubst, ← h3, add_assoc, ← h4, ← h1]
  ring

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end LinearHigherDecomposition

section HigherPartOrder

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {σ : Type*} [DecidableEq σ]

theorem hasOrderAtLeast_zero (N : ℕ) : HasOrderAtLeast N (0 : MvPowerSeries σ K) := fun e _ => by simp

theorem hasOrderAtLeast_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K) {N : ℕ}
    (h : ∀ i ∈ s, HasOrderAtLeast N (f i)) : HasOrderAtLeast N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasOrderAtLeast_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem hasOrderAtLeast_pow_sub_pow {x y : MvPowerSeries σ K} (hx : HasOrderAtLeast 1 x) (hy : HasOrderAtLeast 1 y) {d : ℕ}
    (hxy : HasOrderAtLeast (d + 1) (x - y)) (N : ℕ) : HasOrderAtLeast (d + N) (x ^ N - y ^ N) := by
  rcases N with _ | M
  · simpa using hasOrderAtLeast_zero (σ := σ) (K := K) d
  rw [← geom_sum₂_mul]
  have hs : HasOrderAtLeast M (∑ i ∈ Finset.range (M + 1), x ^ i * y ^ (M + 1 - 1 - i)) := by
    refine hasOrderAtLeast_sum _ _ (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have hm := hasOrderAtLeast_mul (hasOrderAtLeast_pow hx i) (hasOrderAtLeast_pow hy (M + 1 - 1 - i))
    exact hasOrderAtLeast_mono hm (by omega)
  have hm := hasOrderAtLeast_mul hs hxy
  exact hasOrderAtLeast_mono hm (by omega)

theorem hasOrderAtLeast_finsuppProd_pow_sub {τ' : Type*} (a a' : τ' → MvPowerSeries σ K) (ha : ∀ s, HasOrderAtLeast 1 (a s))
    (ha' : ∀ s, HasOrderAtLeast 1 (a' s)) {d : ℕ} (hd : ∀ s, HasOrderAtLeast (d + 1) (a s - a' s)) (D : τ' →₀ ℕ) :
    HasOrderAtLeast (d + D.degree) ((D.prod fun s e => a s ^ e) - (D.prod fun s e => a' s ^ e)) := by
  classical
  rw [finsuppProd_pow_eq_prod_support, finsuppProd_pow_eq_prod_support, Finsupp.degree_apply]
  induction D.support using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero (σ := σ) (K := K) (d + 0)
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hP : HasOrderAtLeast (∑ s ∈ t, D s) (∏ s ∈ t, a s ^ D s) := by
      clear ih hx
      induction t using Finset.induction_on with
      | empty => simpa using hasOrderAtLeast_zero_left (1 : MvPowerSeries σ K)
      | insert y t hy ih2 =>
        rw [Finset.prod_insert hy, Finset.sum_insert hy]
        exact hasOrderAtLeast_mul (hasOrderAtLeast_pow (ha y) _) ih2
    have e1 : (a x ^ D x * ∏ s ∈ t, a s ^ D s) - (a' x ^ D x * ∏ s ∈ t, a' s ^ D s) =
        (a x ^ D x - a' x ^ D x) * ∏ s ∈ t, a s ^ D s +
          a' x ^ D x * ((∏ s ∈ t, a s ^ D s) - ∏ s ∈ t, a' s ^ D s) := by ring
    rw [e1]
    refine hasOrderAtLeast_add ?_ ?_
    · have hm := hasOrderAtLeast_mul (hasOrderAtLeast_pow_sub_pow (ha x) (ha' x) (hd x) (D x)) hP
      exact hasOrderAtLeast_mono hm (by omega)
    · have hm := hasOrderAtLeast_mul (hasOrderAtLeast_pow (ha' x) (D x)) ih
      exact hasOrderAtLeast_mono hm (by omega)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem degree_some_le (D : Option (Fin n) →₀ ℕ) : D.some.degree ≤ D.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]; simp

theorem hasOrderAtLeast_higherPartSubst_sub (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) {ε ε' : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε0' : ∀ i, constantCoeff (ε' i) = 0) {d : ℕ}
    (hd : ∀ j, HasOrderAtLeast (d + 1) (ε j - ε' j)) (i : Fin n) :
    HasOrderAtLeast (d + 2) (higherPartSubst θ T τ ε i - higherPartSubst θ T τ ε' i) := by
  intro e he
  have h1 := hasSubst_shiftSubstMap hε0
  have h2 := hasSubst_shiftSubstMap hε0'
  rw [higherPartSubst, higherPartSubst, map_sub, coeff_subst h1, coeff_subst h2,
    ← finsum_sub_distrib (coeff_subst_finite h1 _ e) (coeff_subst_finite h2 _ e)]
  refine finsum_eq_zero_of_forall_eq_zero (fun D => ?_)
  rw [← smul_sub]
  by_cases hD : D.some.degree ≤ 1
  · rw [coeff_higherPart_of_degree_le_one θ T τ i D hD, zero_smul]
  · push Not at hD
    have hdiff := hasOrderAtLeast_finsuppProd_pow_sub (shiftSubstMap ε) (shiftSubstMap ε') (hasOrderAtLeast_one_shiftSubstMap hε0) (hasOrderAtLeast_one_shiftSubstMap hε0') (d := d)
      (fun o => by
        cases o with
        | none => simpa [shiftSubstMap] using hasOrderAtLeast_zero (σ := Option Unit) (K := K) (d + 1)
        | some j => exact hd j) D
    have hz := hdiff e (by have := degree_some_le D; omega)
    rw [map_sub] at hz
    rw [hz, smul_zero]

theorem weightedCoeffBoundedUpToDegree_higherPartSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {τ : Fin n → K} {c x ρ : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) {d : ℕ}
    (hεb : ∀ j, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε j) (x * v (τ j)) d) (i : Fin n)
    (hτb : ∀ m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (higherPartSubst θ T τ ε i) ((c ^ 2 * x) ^ 2 * v (τ i)) d :=
  weightedCoeffBoundedUpToDegree_subst (shiftSubstMap ε) (hasSubst_shiftSubstMap hε0) (hasOrderAtLeast_one_shiftSubstMap hε0) (variableWeights ρ x (fun i => v (τ i))) (weightedCoeffBoundedUpToDegree_shiftSubstMap hεb) _ _
    (fun D _ => mvWeightedValue_higherPart_le θ T hTay hcx i hτb D)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end HigherPartOrder
