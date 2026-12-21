import Desingularization.LogResolution.UniformizationStates.BoundedUpToDegree

section IteratedTaylorSubstitution

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem optionElim_none_some_eq_self {σ : Type*} (x : Option σ →₀ ℕ) :
    Finsupp.optionElim (x none) x.some = x := by
  ext o; cases o <;> simp

theorem coeff_optionEquivLeft_symm {σ : Type*} (p : PowerSeries (MvPowerSeries σ K)) (x : Option σ →₀ ℕ) :
    coeff x ((optionEquivLeft σ K).symm p) = coeff x.some (PowerSeries.coeff (x none) p) := by
  have := coeff_coeff_optionEquivLeft ((optionEquivLeft σ K).symm p) (x none) x.some
  rw [AlgEquiv.apply_symm_apply, optionElim_none_some_eq_self] at this
  exact this.symm

theorem coeff_unit_eq_powerSeries_coeff (f : PowerSeries K) (y : Unit →₀ ℕ) :
    coeff y f = PowerSeries.coeff (y ()) f := by
  have : y = Finsupp.single () (y ()) := by ext; simp
  rw [this]; simp [PowerSeries.coeff]

noncomputable def iteratedTaylorRingHom (θ : K →ₐ[k] PowerSeries K) : K →+* MvPowerSeries (Option Unit) K :=
  (optionEquivLeft Unit K).symm.toRingEquiv.toRingHom.comp
    ((PowerSeries.map θ.toRingHom).comp θ.toRingHom)

theorem coeff_iteratedTaylorRingHom (θ : K →ₐ[k] PowerSeries K) (g : K) (x : Option Unit →₀ ℕ) :
    coeff x (iteratedTaylorRingHom θ g) =
      PowerSeries.coeff (x (some ())) (θ (PowerSeries.coeff (x none) (θ g))) := by
  simp only [iteratedTaylorRingHom, RingHom.comp_apply]
  erw [coeff_optionEquivLeft_symm]
  rw [PowerSeries.coeff_map, coeff_unit_eq_powerSeries_coeff]
  rfl

noncomputable def composedTaylorRingHom {n : ℕ} (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) :
    K →+* MvPowerSeries (Option (Fin n)) K :=
  (optionEquivLeft (Fin n) K).symm.toRingEquiv.toRingHom.comp
    ((PowerSeries.map T.toRingHom).comp θ.toRingHom)

theorem coeff_composedTaylorRingHom {n : ℕ} (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (g : K)
    (x : Option (Fin n) →₀ ℕ) :
    coeff x (composedTaylorRingHom θ T g) = coeff x.some (T (PowerSeries.coeff (x none) (θ g))) := by
  simp only [composedTaylorRingHom, RingHom.comp_apply]
  erw [coeff_optionEquivLeft_symm]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

noncomputable def sumVariables : MvPowerSeries (Option Unit) K := X none + X (some ())

theorem eq_single_none_add_single_some (e : Option Unit →₀ ℕ) :
    e = Finsupp.single none (e none) + Finsupp.single (some ()) (e (some ())) := by
  ext o; rcases o with _ | ⟨⟨⟩⟩ <;> simp

theorem coeff_sumVariables_pow (N : ℕ) (e : Option Unit →₀ ℕ) :
    coeff e ((sumVariables : MvPowerSeries (Option Unit) K) ^ N) =
      if e none + e (some ()) = N then (N.choose (e none) : K) else 0 := by
  rw [sumVariables, add_pow, map_sum]
  simp only [X_pow_eq, monomial_mul_monomial, mul_one]
  have hm : ∀ m ∈ Finset.range (N + 1), coeff e (monomial (Finsupp.single none m +
      Finsupp.single (some ()) (N - m)) (1 : K) * ((N.choose m : ℕ) : MvPowerSeries (Option Unit) K)) =
      if e none = m ∧ e (some ()) = N - m then (N.choose m : K) else 0 := by
    intro m _
    rw [← map_natCast (C (σ := Option Unit) (R := K)), mul_comm, coeff_C_mul, coeff_monomial]
    have : (e = Finsupp.single none m + Finsupp.single (some ()) (N - m)) ↔
        (e none = m ∧ e (some ()) = N - m) := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, h2⟩; rw [eq_single_none_add_single_some e, h1, h2]
    by_cases h : e none = m ∧ e (some ()) = N - m
    · rw [if_pos (this.2 h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hm]
  by_cases hN : e none + e (some ()) = N
  · rw [if_pos hN, Finset.sum_eq_single (e none)]
    · rw [if_pos ⟨rfl, by omega⟩]
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm)]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · rw [if_neg hN]
    exact Finset.sum_eq_zero (fun m hm => by
      rw [if_neg]; rintro ⟨h1, h2⟩
      have := Finset.mem_range.1 hm; omega)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

noncomputable def shiftSubstMap (ε : Fin n → MvPowerSeries (Option Unit) K) :
    Option (Fin n) → MvPowerSeries (Option Unit) K := fun o => Option.elim o sumVariables ε

theorem hasSubst_shiftSubstMap {ε : Fin n → MvPowerSeries (Option Unit) K}
    (hε : ∀ i, constantCoeff (ε i) = 0) : HasSubst (shiftSubstMap ε) :=
  hasSubst_of_constantCoeff_zero (fun o => by cases o <;> simp [shiftSubstMap, sumVariables, hε])

noncomputable def shiftedTaylorSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (ε : Fin n → MvPowerSeries (Option Unit) K) (g : K) : MvPowerSeries (Option Unit) K :=
  subst (shiftSubstMap ε) (composedTaylorRingHom θ T g)

theorem finsuppProd_pow_shiftSubstMap_eq_sumVariables_pow (ε : Fin n → MvPowerSeries (Option Unit) K) (D : Option (Fin n) →₀ ℕ)
    (hD : ∀ i, D (some i) = 0) : (D.prod fun o e => shiftSubstMap ε o ^ e) = sumVariables ^ (D none) := by
  classical
  have : D = Finsupp.single none (D none) := by
    ext o; cases o <;> simp [hD]
  rw [this, Finsupp.prod_single_index (by simp)]
  simp [shiftSubstMap]

theorem finsuppProd_pow_shiftSubstMap_zero_eq_zero (D : Option (Fin n) →₀ ℕ) (i : Fin n) (hi : D (some i) ≠ 0) :
    (D.prod fun o e => shiftSubstMap (fun _ => (0 : MvPowerSeries (Option Unit) K)) o ^ e) = 0 := by
  classical
  rw [finsuppProd_pow_eq_prod_support]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [shiftSubstMap, zero_pow hi])

theorem coeff_shiftedTaylorSubst_zero (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) (g : K) (e : Option Unit →₀ ℕ) :
    coeff e (shiftedTaylorSubst θ T (fun _ => 0) g) = ((e none + e (some ())).choose (e none) : K) *
      PowerSeries.coeff (e none + e (some ())) (θ g) := by
  classical
  set N := e none + e (some ())
  rw [shiftedTaylorSubst, coeff_subst (hasSubst_shiftSubstMap (by simp)), finsum_eq_single _ (Finsupp.single none N)]
  · rw [finsuppProd_pow_shiftSubstMap_eq_sumVariables_pow _ _ (by simp), coeff_sumVariables_pow, Finsupp.single_eq_same, if_pos rfl,
      coeff_composedTaylorRingHom, smul_eq_mul]
    simp [hTc, mul_comm, N]
  · intro D hD
    by_cases h : ∀ i, D (some i) = 0
    · rw [finsuppProd_pow_shiftSubstMap_eq_sumVariables_pow _ _ h, coeff_sumVariables_pow, if_neg, smul_zero]
      intro hN; apply hD
      ext o; cases o <;> simp [h, hN, N]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [finsuppProd_pow_shiftSubstMap_zero_eq_zero D i hi]; simp

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

def partInvolvingX (F : MvPowerSeries (Option (Fin n)) K) : MvPowerSeries (Option (Fin n)) K :=
  fun D => if ∀ i, D (some i) = 0 then 0 else F D

theorem coeff_partInvolvingX (F : MvPowerSeries (Option (Fin n)) K) (D : Option (Fin n) →₀ ℕ) :
    coeff D (partInvolvingX F) = if ∀ i, D (some i) = 0 then 0 else coeff D F := rfl

theorem subst_sub_subst_zero_eq_subst_partInvolvingX {ε : Fin n → MvPowerSeries (Option Unit) K}
    (hε : ∀ i, constantCoeff (ε i) = 0) (F : MvPowerSeries (Option (Fin n)) K) :
    subst (shiftSubstMap ε) F - subst (shiftSubstMap (fun _ => 0)) F = subst (shiftSubstMap ε) (partInvolvingX F) := by
  classical
  have h1 := hasSubst_shiftSubstMap hε
  have h0 := hasSubst_shiftSubstMap (K := K) (n := n) (ε := fun _ => 0) (by simp)
  ext e
  rw [map_sub, coeff_subst h1, coeff_subst h0, coeff_subst h1,
    ← finsum_sub_distrib (coeff_subst_finite h1 F e) (coeff_subst_finite h0 F e)]
  refine finsum_congr (fun D => ?_)
  rw [coeff_partInvolvingX]
  by_cases h : ∀ i, D (some i) = 0
  · rw [if_pos h, finsuppProd_pow_shiftSubstMap_eq_sumVariables_pow _ _ h, finsuppProd_pow_shiftSubstMap_eq_sumVariables_pow _ _ h]; simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [finsuppProd_pow_shiftSubstMap_zero_eq_zero D i hi]; simp

noncomputable def variableWeights (ρ x : ℝ≥0) (τv : Fin n → ℝ≥0) : Option (Fin n) → ℝ≥0 :=
  fun o => Option.elim o ρ (fun i => x * τv i)

theorem monomialWeight_variableWeights (ρ x : ℝ≥0) (τv : Fin n → ℝ≥0) (D : Option (Fin n) →₀ ℕ) :
    monomialWeight (variableWeights ρ x τv) D = ρ ^ D none * (x ^ D.some.degree * ∏ i, τv i ^ D (some i)) := by
  classical
  rw [monomialWeight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [variableWeights, Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum, Finsupp.some_apply]

theorem mvWeightedValue_partInvolvingX_composedTaylorRingHom_le {v : Valuation K ℝ≥0} (θ : K →ₐ[k] PowerSeries K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) {τ : Fin n → K} {c x ρ B : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1) (g : K)
    (hg : ∀ m, weightedValue v ρ (θ g) m ≤ B) (D : Option (Fin n) →₀ ℕ) :
    mvWeightedValue v (variableWeights ρ x (fun i => v (τ i))) (partInvolvingX (composedTaylorRingHom θ T g)) D ≤ c ^ 2 * x * B := by
  rw [mvWeightedValue, coeff_partInvolvingX]
  split_ifs with h
  · simp
  have hI : 1 ≤ D.some.degree := by
    push Not at h; obtain ⟨i, hi⟩ := h
    rw [Finsupp.degree_eq_sum]
    exact le_trans (Nat.one_le_iff_ne_zero.2 (by simpa using hi))
      (Finset.single_le_sum (f := fun j => D.some j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [coeff_composedTaylorRingHom, monomialWeight_variableWeights]
  have hT := hTay (PowerSeries.coeff (D none) (θ g)) D.some
  simp only [Finsupp.some_apply] at hT
  have hB := hg (D none)
  rw [weightedValue] at hB
  set d := D.some.degree
  calc v (coeff D.some (T (PowerSeries.coeff (D none) (θ g)))) *
        (ρ ^ D none * (x ^ d * ∏ i, v (τ i) ^ D (some i)))
      = (v (coeff D.some (T (PowerSeries.coeff (D none) (θ g)))) * ∏ i, v (τ i) ^ D (some i)) *
          (x ^ d * ρ ^ D none) := by ring
    _ ≤ (c ^ (2 * d) * v (PowerSeries.coeff (D none) (θ g))) * (x ^ d * ρ ^ D none) :=
        mul_le_mul_of_nonneg_right hT zero_le
    _ = (c ^ 2 * x) ^ d * (v (PowerSeries.coeff (D none) (θ g)) * ρ ^ D none) := by
        rw [pow_mul, mul_pow]; ring
    _ ≤ (c ^ 2 * x) ^ 1 * B := by
        refine mul_le_mul (pow_le_pow_of_le_one zero_le hcx hI) hB zero_le zero_le
    _ = c ^ 2 * x * B := by rw [pow_one]

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end IteratedTaylorSubstitution

section ShiftSubstitutionBounds

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem monomialWeight_const {σ : Type*} (ρ : ℝ≥0) (e : σ →₀ ℕ) : monomialWeight (fun _ => ρ) e = ρ ^ e.degree := by
  rw [monomialWeight, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem degree_eq_apply_none_add_apply_some (e : Option Unit →₀ ℕ) : e.degree = e none + e (some ()) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

theorem weightedCoeffBoundedUpToDegree_sumVariables (ρ : ℝ≥0) (d : ℕ) : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (sumVariables : MvPowerSeries (Option Unit) K) ρ d := by
  intro e _
  rw [mvWeightedValue, monomialWeight_const, degree_eq_apply_none_add_apply_some, show (sumVariables : MvPowerSeries (Option Unit) K) = sumVariables ^ 1 by rw [pow_one],
    coeff_sumVariables_pow]
  split_ifs with h
  · rw [h, pow_one]
    refine mul_le_of_le_one_left zero_le ?_
    rcases Nat.lt_or_ge (e none) 2 with h2 | h2
    · interval_cases (e none) <;> simp
    · omega
  · simp

theorem weightedCoeffBoundedUpToDegree_shiftSubstMap {ρ x : ℝ≥0} {τv : Fin n → ℝ≥0} {ε : Fin n → MvPowerSeries (Option Unit) K} {d : ℕ}
    (hε : ∀ i, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε i) (x * τv i) d) (o : Option (Fin n)) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (shiftSubstMap ε o) (variableWeights ρ x τv o) d := by
  cases o with
  | none => exact weightedCoeffBoundedUpToDegree_sumVariables ρ d
  | some i => exact hε i

theorem hasOrderAtLeast_one_shiftSubstMap {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (o : Option (Fin n)) : HasOrderAtLeast 1 (shiftSubstMap ε o) := by
  intro e' he'
  have : e' = 0 := (Finsupp.degree_eq_zero_iff e').1 (by omega)
  subst this
  cases o <;> simp [shiftSubstMap, sumVariables, hε0]

theorem valuation_coeff_sub_le_of_iteratedTaylorRingHom_eq (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) {τ : Fin n → K} {c x ρ B : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (hεb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε i) (x * v (τ i)) d)
    (g : K) (hΦ : iteratedTaylorRingHom θ g = shiftedTaylorSubst θ T ε g) (hg : ∀ m, weightedValue v ρ (θ g) m ≤ B) (l m : ℕ) :
    v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) - ((m + l).choose l : K) *
      PowerSeries.coeff (m + l) (θ g)) * ρ ^ (m + l) ≤ c ^ 2 * x * B := by
  classical
  set e : Option Unit →₀ ℕ := Finsupp.single none l + Finsupp.single (some ()) m
  have he1 : e none = l := by simp [e]
  have he2 : e (some ()) = m := by simp [e]
  have hdiff : iteratedTaylorRingHom θ g - shiftedTaylorSubst θ T (fun _ => 0) g = subst (shiftSubstMap ε) (partInvolvingX (composedTaylorRingHom θ T g)) := by
    rw [hΦ, shiftedTaylorSubst, shiftedTaylorSubst, subst_sub_subst_zero_eq_subst_partInvolvingX hε0]
  have hbd := weightedCoeffBoundedUpToDegree_subst (shiftSubstMap ε) (hasSubst_shiftSubstMap hε0) (hasOrderAtLeast_one_shiftSubstMap hε0)
    (variableWeights ρ x (fun i => v (τ i))) (d := e.degree) (weightedCoeffBoundedUpToDegree_shiftSubstMap (fun i => hεb i _)) _ _
    (fun D _ => mvWeightedValue_partInvolvingX_composedTaylorRingHom_le θ T hTay hcx g hg D)
  rw [← hdiff] at hbd
  have := hbd e le_rfl
  rw [mvWeightedValue, monomialWeight_const, degree_eq_apply_none_add_apply_some, map_sub, coeff_iteratedTaylorRingHom, coeff_shiftedTaylorSubst_zero θ T hTc, he1, he2] at this
  rw [add_comm m l]; exact this

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end ShiftSubstitutionBounds

section IteratedTaylorAlgHom

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem apply_algebraMap_eq_C (θ : K →ₐ[k] PowerSeries K) (c : k) :
    θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := by
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]; rfl

theorem composedTaylorRingHom_algebraMap (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (c : k) :
    composedTaylorRingHom θ T (algebraMap k K c) = C (algebraMap k K c) := by
  ext x
  rw [coeff_composedTaylorRingHom, apply_algebraMap_eq_C, PowerSeries.coeff_C, coeff_C]
  by_cases h0 : x none = 0
  · rw [if_pos h0, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    by_cases h1 : x.some = 0
    · rw [if_pos h1, if_pos]
      rw [← optionElim_none_some_eq_self x, h0, h1]; ext o; cases o <;> simp
    · rw [if_neg h1, if_neg]; rintro rfl; exact h1 (by simp)
  · rw [if_neg h0, if_neg, map_zero]
    · simp
    · rintro rfl; exact h0 (by simp)

noncomputable def shiftedTaylorAlgHom (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) :
    K →ₐ[k] MvPowerSeries (Option Unit) K :=
  { (substAlgHom (hasSubst_shiftSubstMap hε0)).toRingHom.comp (composedTaylorRingHom θ T) with
    commutes' := fun c => by
      show (substAlgHom (hasSubst_shiftSubstMap hε0)) (composedTaylorRingHom θ T (algebraMap k K c)) = _
      have h : (C (algebraMap k K c) : MvPowerSeries (Option (Fin n)) K) =
          algebraMap K _ (algebraMap k K c) := by
        rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [composedTaylorRingHom_algebraMap, h, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }

theorem shiftedTaylorAlgHom_apply (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (g : K) :
    shiftedTaylorAlgHom θ T hε0 g = shiftedTaylorSubst θ T ε g := by
  show (substAlgHom (hasSubst_shiftSubstMap hε0)) (composedTaylorRingHom θ T g) = _
  rw [coe_substAlgHom]; rfl

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}

theorem constantCoeff_iteratedTaylorRingHom (θ : K →ₐ[k] PowerSeries K) (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (x : K) :
    constantCoeff (iteratedTaylorRingHom θ x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_iteratedTaylorRingHom]; simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [hθc, hθc]

theorem constantCoeff_shiftedTaylorSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, constantCoeff (T x) = x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (x : K) :
    constantCoeff (shiftedTaylorSubst θ T ε x) = x := by
  classical
  rw [shiftedTaylorSubst, constantCoeff_subst (hasSubst_shiftSubstMap hε0), finsum_eq_single _ 0]
  · simp [coeff_composedTaylorRingHom, hθc, hTc]
  · intro D hD
    have hdeg : 0 < D.degree := by
      rcases Nat.eq_zero_or_pos D.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff D).1 h) hD
      · exact h
    rw [← coeff_zero_eq_constantCoeff_apply, hasOrderAtLeast_degree_finsuppProd_pow _ (hasOrderAtLeast_one_shiftSubstMap hε0) D 0 (by simpa using hdeg),
      smul_zero]

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end IteratedTaylorAlgHom
