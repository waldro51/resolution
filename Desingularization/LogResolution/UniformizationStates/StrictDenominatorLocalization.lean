import Desingularization.LogResolution.UniformizationStates.HigherPartOrder

section NewtonMap

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem hasOrderAtLeast_one_of_constantCoeff_eq_zero {σ : Type*} [DecidableEq σ] {f : MvPowerSeries σ K}
    (h : constantCoeff f = 0) : HasOrderAtLeast 1 f := by
  intro e he
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
  subst this; simpa using h

theorem constantCoeff_eq_zero_of_hasOrderAtLeast_one {σ : Type*} [DecidableEq σ] {f : MvPowerSeries σ K} (h : HasOrderAtLeast 1 f) :
    constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)

variable (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
  (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K))

noncomputable def newtonMap (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    MvPowerSeries (Option Unit) K :=
  ∑ j, substSum (PowerSeries.C (τ i / τ j) * Jinv i j) *
    (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε j)

theorem sum_substSum_mul_newtonMap (hτ0 : ∀ i, τ i ≠ 0) (hJ : normalizedJacobian T θ τ * Jinv = 1)
    (ε : Fin n → MvPowerSeries (Option Unit) K) (i : Fin n) :
    ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * newtonMap θ T τ Jinv ε j =
      iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i) - higherPartSubst θ T τ ε i := by
  classical
  set y := fun l => iteratedTaylorRingHom θ (τ l) - shiftedTaylorSubst θ T (fun _ => 0) (τ l) - higherPartSubst θ T τ ε l
  have hrow : ∀ l, ∑ j, coeffwiseDerivative T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l) =
      if i = l then 1 else 0 := by
    intro l
    have h1 := congrArg (fun M => M i l) hJ
    simp only [Matrix.mul_apply, normalizedJacobian, Matrix.one_apply] at h1
    have h2 : ∀ j, coeffwiseDerivative T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l) =
        PowerSeries.C (τ i / τ l) * (PowerSeries.C (τ j / τ i) * coeffwiseDerivative T j (θ (τ i)) * Jinv j l) := by
      intro j
      have : τ j / τ l = τ i / τ l * (τ j / τ i) := by field_simp [hτ0 i, hτ0 l]
      rw [this, map_mul]; ring
    simp only [h2, ← Finset.mul_sum, h1]
    split_ifs with h
    · subst h; simp [div_self (hτ0 i)]
    · simp
  have hG : ∀ j, substSum (coeffwiseDerivative T j (θ (τ i))) * newtonMap θ T τ Jinv ε j =
      ∑ l, substSum (coeffwiseDerivative T j (θ (τ i))) * (substSum (PowerSeries.C (τ j / τ l) * Jinv j l) * y l) :=
    fun j => by rw [newtonMap, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hG j), Finset.sum_comm]
  have h3 : ∀ l, ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * (substSum (PowerSeries.C (τ j / τ l) * Jinv j l) * y l)
      = substSum (∑ j, coeffwiseDerivative T j (θ (τ i)) * (PowerSeries.C (τ j / τ l) * Jinv j l)) * y l := by
    intro l
    rw [← substSumRingHom_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, substSumRingHom_apply, substSumRingHom_apply, mul_assoc]
  simp only [h3, hrow]
  rw [Finset.sum_eq_single i]
  · simp [substSum_one, y]
  · intro l _ hl; rw [if_neg (Ne.symm hl), substSum_zero, zero_mul]
  · simp

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
  (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K))

theorem hasOrderAtLeast_one_higherPartSubst {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (j : Fin n) : HasOrderAtLeast 1 (higherPartSubst θ T τ ε j) := by
  refine hasOrderAtLeast_one_of_constantCoeff_eq_zero (constantCoeff_subst_eq_zero (hasSubst_shiftSubstMap hε0)
    (fun o => constantCoeff_eq_zero_of_hasOrderAtLeast_one (hasOrderAtLeast_one_shiftSubstMap hε0 o)) ?_)
  rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_higherPart_of_degree_le_one θ T τ j 0 (by simp)

theorem hasOrderAtLeast_one_newtonMap (hr0 : ∀ j, constantCoeff (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) = 0)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) (i : Fin n) :
    HasOrderAtLeast 1 (newtonMap θ T τ Jinv ε i) := by
  refine hasOrderAtLeast_sum _ _ (fun j _ => ?_)
  have h := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (substSum (PowerSeries.C (τ i / τ j) * Jinv i j)))
    (hasOrderAtLeast_add (hasOrderAtLeast_one_of_constantCoeff_eq_zero (hr0 j)) (fun e he => by
      have := hasOrderAtLeast_one_higherPartSubst θ T τ hε0 j e he; rw [map_neg, this, neg_zero]) :
      HasOrderAtLeast 1 ((iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) + -higherPartSubst θ T τ ε j))
  rw [← sub_eq_add_neg] at h
  simpa using h

theorem hasOrderAtLeast_newtonMap_sub {ε ε' : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε0' : ∀ i, constantCoeff (ε' i) = 0) {d : ℕ}
    (hd : ∀ j, HasOrderAtLeast (d + 1) (ε j - ε' j)) (i : Fin n) :
    HasOrderAtLeast (d + 2) (newtonMap θ T τ Jinv ε i - newtonMap θ T τ Jinv ε' i) := by
  rw [newtonMap, newtonMap, ← Finset.sum_sub_distrib]
  refine hasOrderAtLeast_sum _ _ (fun j _ => ?_)
  have e1 : substSum (PowerSeries.C (τ i / τ j) * Jinv i j) *
        (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε j) -
      substSum (PowerSeries.C (τ i / τ j) * Jinv i j) *
        (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε' j) =
      substSum (PowerSeries.C (τ i / τ j) * Jinv i j) * -(higherPartSubst θ T τ ε j - higherPartSubst θ T τ ε' j) := by ring
  rw [e1]
  have h := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (substSum (PowerSeries.C (τ i / τ j) * Jinv i j)))
    (fun e he => by
      have := hasOrderAtLeast_higherPartSubst_sub θ T τ hε0 hε0' hd j e he; rw [map_neg, this, neg_zero] :
      HasOrderAtLeast (d + 2) (-(higherPartSubst θ T τ ε j - higherPartSubst θ T τ ε' j)))
  simpa using h

theorem weightedCoeffBoundedUpToDegree_newtonMap (hτ0 : ∀ i, τ i ≠ 0) {c x ρ κ c0' : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    (hτb : ∀ i m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) (hJb : ∀ i j m, weightedValue v ρ (Jinv i j) m ≤ κ)
    (hrb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hx1 : κ * c0' ≤ x) (hx2 : κ * (c ^ 2 * x) ^ 2 ≤ x)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) {d : ℕ}
    (hεb : ∀ j, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε j) (x * v (τ j)) d) (i : Fin n) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (newtonMap θ T τ Jinv ε i) (x * v (τ i)) d := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  refine weightedCoeffBoundedUpToDegree_sum _ _ (fun j _ => ?_)
  set M := max c0' ((c ^ 2 * x) ^ 2)
  have h1 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (substSum (PowerSeries.C (τ i / τ j) * Jinv i j)) (v (τ i / τ j) * κ) d :=
    weightedCoeffBoundedUpToDegree_substSum (fun m => by rw [weightedValue_C_mul]; exact mul_le_mul_of_nonneg_left (hJb i j m) zero_le) d
  have h2 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j) - higherPartSubst θ T τ ε j)
      (M * v (τ j)) d :=
    weightedCoeffBoundedUpToDegree_sub (weightedCoeffBoundedUpToDegree_mono (hrb j d) (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le) le_rfl)
      (weightedCoeffBoundedUpToDegree_mono (weightedCoeffBoundedUpToDegree_higherPartSubst θ T hTay hcx hε0 hεb j (hτb j))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le) le_rfl)
  refine weightedCoeffBoundedUpToDegree_mono (weightedCoeffBoundedUpToDegree_mul h1 h2) ?_ le_rfl
  rw [map_div₀]
  calc v (τ i) / v (τ j) * κ * (M * v (τ j)) = (κ * M) * v (τ i) := by
        field_simp [(hvτ j).ne']
    _ ≤ x * v (τ i) := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [mul_max_of_nonneg _ _ zero_le]; exact max_le hx1 hx2

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem exists_shiftedTaylorSubst_eq_iteratedTaylorRingHom (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K) {τ : Fin n → K}
    (Jinv : Matrix (Fin n) (Fin n) (PowerSeries K)) (hτ0 : ∀ i, τ i ≠ 0)
    (hJ : normalizedJacobian T θ τ * Jinv = 1) {c x ρ κ c0' : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    (hτb : ∀ i m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) (hJb : ∀ i j m, weightedValue v ρ (Jinv i j) m ≤ κ)
    (hr0 : ∀ j, constantCoeff (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) = 0)
    (hrb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hx1 : κ * c0' ≤ x) (hx2 : κ * (c ^ 2 * x) ^ 2 ≤ x) :
    ∃ ε : Fin n → MvPowerSeries (Option Unit) K, (∀ i, constantCoeff (ε i) = 0) ∧
      (∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε i) (x * v (τ i)) d) ∧
      ∀ i, iteratedTaylorRingHom θ (τ i) = shiftedTaylorSubst θ T ε (τ i) := by
  classical
  let G := newtonMap θ T τ Jinv
  let seq : ℕ → Fin n → MvPowerSeries (Option Unit) K :=
    fun k => Nat.rec (fun _ => 0) (fun _ s => fun i => G s i) k
  have hs0 : seq 0 = fun _ => 0 := rfl
  have hsS : ∀ k, seq (k + 1) = fun i => G (seq k) i := fun _ => rfl
  have hP : ∀ k, (∀ i, constantCoeff (seq k i) = 0) ∧
      ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (seq k i) (x * v (τ i)) d := by
    intro k
    induction k with
    | zero => exact ⟨fun i => by simp [hs0], fun i d => by rw [hs0]; exact weightedCoeffBoundedUpToDegree_zero _ _ _⟩
    | succ k ih =>
      rw [hsS]
      exact ⟨fun i => constantCoeff_eq_zero_of_hasOrderAtLeast_one (hasOrderAtLeast_one_newtonMap θ T τ Jinv hr0 ih.1 i),
        fun i d => weightedCoeffBoundedUpToDegree_newtonMap θ T τ Jinv hτ0 hTay hcx hτb hJb hrb hx1 hx2 ih.1 (fun j => ih.2 j d) i⟩
  have hQ : ∀ k i, HasOrderAtLeast (k + 1) (seq (k + 1) i - seq k i) := by
    intro k
    induction k with
    | zero =>
      intro i; rw [hsS, hs0]; simpa using hasOrderAtLeast_one_newtonMap θ T τ Jinv hr0 (fun _ => by simp) i
    | succ k ih =>
      intro i
      rw [hsS (k + 1), hsS k]
      exact hasOrderAtLeast_newtonMap_sub θ T τ Jinv (hP (k + 1)).1 (hP k).1 (fun j => ih j) i
  have hA : ∀ (e : Option Unit →₀ ℕ) i j,
      coeff e (seq (e.degree + j) i) = coeff e (seq e.degree i) := by
    intro e i j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      have := hQ (e.degree + j) i e (by omega)
      rw [map_sub, sub_eq_zero] at this; exact this
  let lim : Fin n → MvPowerSeries (Option Unit) K := fun i e => coeff e (seq e.degree i)
  have hlim : ∀ i e, coeff e (lim i) = coeff e (seq e.degree i) := fun _ _ => rfl
  have hB : ∀ N i, HasOrderAtLeast (N + 1) (lim i - seq N i) := by
    intro N i e he
    rw [map_sub, hlim, sub_eq_zero]
    have := hA e i (N - e.degree)
    rw [Nat.add_sub_cancel' (by omega)] at this; exact this.symm
  have hl0 : ∀ i, constantCoeff (lim i) = 0 := by
    intro i; rw [← coeff_zero_eq_constantCoeff_apply, hlim]; simp [hs0]
  have hfix : ∀ i, G lim i = lim i := by
    intro i; ext e
    have h1 := hasOrderAtLeast_newtonMap_sub θ T τ Jinv hl0 (hP e.degree).1 (fun j => hB e.degree j) i e (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1, hlim]
    have h2 := hA e i 1
    rw [hsS] at h2; exact h2
  refine ⟨lim, hl0, fun i d e he => ?_, fun i => ?_⟩
  · rw [mvWeightedValue, hlim]; exact (hP e.degree).2 i d e he
  · rw [shiftedTaylorSubst_eq_add_linear_add_higherPartSubst θ T τ hl0 i]
    have : ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * lim j = ∑ j, substSum (coeffwiseDerivative T j (θ (τ i))) * G lim j :=
      Finset.sum_congr rfl (fun j _ => by rw [hfix])
    rw [this, sum_substSum_mul_newtonMap θ T τ Jinv hτ0 hJ]; ring

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end NewtonMap

section NewtonIterationConvergence

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem coeff_substSum (f : PowerSeries K) (e : Option Unit →₀ ℕ) :
    coeff e (substSum f) = ((e none + e (some ())).choose (e none) : K) *
      PowerSeries.coeff (e none + e (some ())) f := by
  classical
  set N := e none + e (some ())
  rw [substSum, coeff_subst hasSubst_sumVariables, finsum_eq_single _ (Finsupp.single () N)]
  · rw [Finsupp.prod_single_index (by simp), coeff_sumVariables_pow, if_pos rfl, smul_eq_mul, coeff_unit_eq_powerSeries_coeff]
    simp [mul_comm, N]
  · intro D hD
    have : D = Finsupp.single () (D ()) := by ext; simp
    rw [this, Finsupp.prod_single_index (by simp), coeff_sumVariables_pow, if_neg, smul_zero]
    intro h; apply hD; rw [this, ← h]

theorem shiftedTaylorSubst_zero_eq_substSum (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) (g : K) :
    shiftedTaylorSubst θ T (fun _ => 0) g = substSum (θ g) := by
  ext e; rw [coeff_shiftedTaylorSubst_zero θ T hTc, coeff_substSum]

theorem weightedCoeffBoundedUpToDegree_sub_of_mul_eq (Φ Θ : K →+* MvPowerSeries (Option Unit) K) {ρ c0' : ℝ≥0} (hc : c0' ≤ 1)
    {τ a h : K} (hτah : τ * h = a) (hh : h ≠ 0)
    (hΦc : ∀ g, constantCoeff (Φ g) = g) (hΘc : ∀ g, constantCoeff (Θ g) = g)
    (hΘτ : ∀ d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Θ τ) (v τ) d)
    (hΘinv : ∃ u, Θ h * u = 1 ∧ ∀ d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) u (v h)⁻¹ d)
    (hEa : ∀ d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Φ a - Θ a) (c0' * v a) d)
    (hEh : ∀ d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Φ h - Θ h) (c0' * v h) d) :
    ∀ d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Φ τ - Θ τ) (c0' * v τ) d := by
  obtain ⟨u, hu, hub⟩ := hΘinv
  have hvh : 0 < v h := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hh)
  set Eτ := Φ τ - Θ τ
  set Eh := Φ h - Θ h
  have hEh0 : HasOrderAtLeast 1 Eh := hasOrderAtLeast_one_of_constantCoeff_eq_zero (by simp [Eh, hΦc, hΘc])
  have hEτ0 : constantCoeff Eτ = 0 := by simp [Eτ, hΦc, hΘc]
  have key : Eτ = u * ((Φ a - Θ a) - Θ τ * Eh - Eh * Eτ) := by
    have h1 : Φ a - Θ a = Φ τ * Φ h - Θ τ * Θ h := by rw [← hτah, map_mul, map_mul]
    have h2 : Eτ * Θ h = (Φ a - Θ a) - Θ τ * Eh - Eh * Eτ := by rw [h1]; simp only [Eτ, Eh]; ring
    calc Eτ = Eτ * (Θ h * u) := by rw [hu, mul_one]
      _ = u * (Eτ * Θ h) := by ring
      _ = _ := by rw [h2]
  intro d
  induction d with
  | zero =>
    intro e he
    have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
    subst this; simp [mvWeightedValue, hEτ0]
  | succ d ih =>
    rw [key]
    have hva : v a = v τ * v h := by rw [← hτah, map_mul]
    have b1 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Φ a - Θ a) (c0' * v τ * v h) (d + 1) := by
      have := hEa (d + 1); rwa [hva, ← mul_assoc] at this
    have b2 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Θ τ * Eh) (c0' * v τ * v h) (d + 1) := by
      have := weightedCoeffBoundedUpToDegree_mul (hΘτ (d + 1)) (hEh (d + 1))
      refine weightedCoeffBoundedUpToDegree_mono this (le_of_eq (by ring)) le_rfl
    have b3 : WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (Eh * Eτ) (c0' * v τ * v h) (d + 1) := by
      have := weightedCoeffBoundedUpToDegree_mul_of_hasOrderAtLeast_one hEh0 (hEh (d + 1)) ih
      refine weightedCoeffBoundedUpToDegree_mono this ?_ le_rfl
      calc c0' * v h * (c0' * v τ) = c0' * (c0' * v τ * v h) := by ring
        _ ≤ 1 * (c0' * v τ * v h) := mul_le_mul_of_nonneg_right hc zero_le
        _ = c0' * v τ * v h := one_mul _
    have := weightedCoeffBoundedUpToDegree_mul (hub (d + 1)) (weightedCoeffBoundedUpToDegree_sub (weightedCoeffBoundedUpToDegree_sub b1 b2) b3)
    refine weightedCoeffBoundedUpToDegree_mono this (le_of_eq ?_) le_rfl
    field_simp [hvh.ne']

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}
open Filter Topology

theorem valuation_natCast_le_one (N : ℕ) : v (N : K) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem eventually_coeff_iterate_sub_choose_mul_le (θ : K →ₐ[k] PowerSeries K) (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g)
    {Λ Λ' c0 c0' : ℝ≥0} (hΛ : Λ < Λ') (hΛ0 : 0 < Λ) (hc : c0 < c0')
    (hgrp : ∀ g l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g)
    (a : K) (ha : a ≠ 0) (C : ℝ≥0)
    (hover : ∀ l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a)))) * Λ' ^ (m + l) ≤ C) :
    ∀ᶠ ρ in 𝓝 Λ, ∀ l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ c0' * v a := by
  have hva : 0 < v a := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 ha)
  obtain ⟨Λ2, h1, h2⟩ := exists_between hΛ
  have hΛ' : 0 < Λ' := lt_trans hΛ0 hΛ
  set r := Λ2 / Λ'
  have hr : r < 1 := (div_lt_one hΛ').2 h2
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos (lt_of_le_of_lt zero_le hc) hva) (by positivity : (0 : ℝ≥0) < C + 1)) hr
  have e1 : ∀ᶠ ρ in 𝓝 Λ, ρ < Λ2 := Iio_mem_nhds h1
  have e2 : ∀ᶠ ρ in 𝓝 Λ, ∀ N ∈ Finset.range N0, c0 * ρ ^ N < c0' * Λ ^ N := by
    refine (Filter.eventually_all_finset _).2 (fun N _ => ?_)
    have ht : Tendsto (fun ρ : ℝ≥0 => c0 * ρ ^ N) (𝓝 Λ) (𝓝 (c0 * Λ ^ N)) :=
      (continuous_const.mul (continuous_pow N)).tendsto Λ
    exact ht.eventually_lt_const (mul_lt_mul_of_pos_right hc (pow_pos hΛ0 N))
  filter_upwards [e1, e2] with ρ hρ1 hρ2 l m
  set D := v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a))
  by_cases hN : m + l < N0
  · have hg := hgrp a l m
    have hpos : 0 < Λ ^ (m + l) := pow_pos hΛ0 _
    have h3 := hρ2 (m + l) (Finset.mem_range.2 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc D * ρ ^ (m + l) * Λ ^ (m + l) = (D * Λ ^ (m + l)) * ρ ^ (m + l) := by ring
      _ ≤ (c0 * v a) * ρ ^ (m + l) := mul_le_mul_of_nonneg_right hg zero_le
      _ = v a * (c0 * ρ ^ (m + l)) := by ring
      _ ≤ v a * (c0' * Λ ^ (m + l)) := mul_le_mul_of_nonneg_left h3.le zero_le
      _ = c0' * v a * Λ ^ (m + l) := by ring
  · push Not at hN
    have hD : D * Λ' ^ (m + l) ≤ C := by
      have hb1 := hover l m
      have hb2 : v (PowerSeries.coeff (m + l) (θ a)) * Λ' ^ (m + l) ≤ C := by
        have := hover 0 (m + l); rwa [hθc, add_zero] at this
      calc D * Λ' ^ (m + l) ≤ max (v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a)))))
            (v (((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a))) * Λ' ^ (m + l) :=
            mul_le_mul_of_nonneg_right (v.map_sub _ _) zero_le
        _ ≤ C := by
          rw [max_mul_of_nonneg _ _ zero_le]
          refine max_le hb1 (le_trans ?_ hb2)
          rw [map_mul]
          refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le ?_) zero_le
          exact valuation_natCast_le_one _
    have hρr : ρ ≤ Λ' * r := by simp only [r]; rw [mul_div_cancel₀ _ hΛ'.ne']; exact hρ1.le
    calc D * ρ ^ (m + l) ≤ D * (Λ' * r) ^ (m + l) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ zero_le hρr _) zero_le
      _ = (D * Λ' ^ (m + l)) * r ^ (m + l) := by rw [mul_pow]; ring
      _ ≤ (C + 1) * r ^ N0 := mul_le_mul (hD.trans (le_add_of_nonneg_right zero_le))
          (pow_le_pow_of_le_one zero_le hr.le hN) zero_le zero_le
      _ ≤ (C + 1) * (c0' * v a / (C + 1)) := mul_le_mul_of_nonneg_left hN0.le zero_le
      _ = c0' * v a := mul_div_cancel₀ _ (by positivity)

theorem weightedCoeffBoundedUpToDegree_iteratedTaylorRingHom_sub (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) {ρ B : ℝ≥0} (a : K)
    (h : ∀ l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ B) (d : ℕ) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ a - shiftedTaylorSubst θ T (fun _ => 0) a) B d := by
  intro e _
  rw [mvWeightedValue, monomialWeight_const, degree_eq_apply_none_add_apply_some, map_sub, coeff_iteratedTaylorRingHom, coeff_shiftedTaylorSubst_zero θ T hTc]
  have := h (e none) (e (some ()))
  rw [add_comm (e (some ())) (e none)] at this
  exact this

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end NewtonIterationConvergence

section StrictDenominatorLocalization

open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem map_inv_eq_inv (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {h : K} (hh : h ≠ 0) :
    θ h⁻¹ = (θ h)⁻¹ := by
  refine ((PowerSeries.inv_eq_iff_mul_eq_one ?_).2 ?_).symm
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh
  · rw [← map_mul, inv_mul_cancel₀ hh, map_one]

theorem map_div_eq_mul_inv (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (a : K) {h : K}
    (hh : h ≠ 0) : θ (a / h) = θ a * (θ h)⁻¹ := by
  rw [div_eq_mul_inv, map_mul, map_inv_eq_inv θ hc hh]

theorem constantCoeffStrictlyDominates_one (ρ : ℝ≥0) : ConstantCoeffStrictlyDominates v ρ (1 : PowerSeries K) :=
  ⟨by simp, fun m hm => by simp [weightedValue, coeff_one, hm.ne']⟩

theorem ne_zero_of_constantCoeffStrictlyDominates {θ : K →ₐ[k] PowerSeries K} (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {h : K}
    (hs : ConstantCoeffStrictlyDominates v ρ (θ h)) : h ≠ 0 := by
  have := hs.1; rwa [hc] at this

theorem constantCoeffStrictlyDominates_of_ne_zero (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {Λ : ℝ≥0}
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g) {g : K} (hg : g ≠ 0) :
    ConstantCoeffStrictlyDominates v Λ (θ g) :=
  ⟨by rw [hc]; exact hg, fun m hm => by rw [weightedValue_zero_eq, hc]; exact hinZ g hg m hm⟩

theorem weightedCoeffTendsToZero_of_iterate_bounded (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ Λ' : ℝ≥0}
    (hρ : ρ < Λ') {a : K} (hover : ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ a)))) * Λ' ^ (m + l) ≤ C) :
    WeightedCoeffTendsToZero v ρ (θ a) := by
  obtain ⟨C, hC⟩ := hover
  exact weightedCoeffTendsToZero_of_weightedValue_le_of_lt hρ (fun m => by have := hC 0 m; rwa [hc, add_zero] at this)

theorem constantCoeffStrictlyDominates_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {a h : K}
    (ha : ConstantCoeffStrictlyDominates v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h)) : ConstantCoeffStrictlyDominates v ρ (θ (a / h)) := by
  rw [map_div_eq_mul_inv θ hc a (ne_zero_of_constantCoeffStrictlyDominates hc hh)]; exact constantCoeffStrictlyDominates_mul ha (constantCoeffStrictlyDominates_inv hh)

theorem weightedCoeffTendsToZero_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {ρ : ℝ≥0} {a h : K}
    (ha : WeightedCoeffTendsToZero v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h)) (hh' : WeightedCoeffTendsToZero v ρ (θ h)) : WeightedCoeffTendsToZero v ρ (θ (a / h)) := by
  rw [map_div_eq_mul_inv θ hc a (ne_zero_of_constantCoeffStrictlyDominates hc hh)]; exact weightedCoeffTendsToZero_mul ha (weightedCoeffTendsToZero_inv hh hh')

def strictDenominatorLocalization (θ : K →ₐ[k] PowerSeries K) (A : Subalgebra k K) (ρ : ℝ≥0) : Subalgebra k K where
  carrier := {g | ∃ a ∈ A, ∃ h ∈ A, ConstantCoeffStrictlyDominates v ρ (θ h) ∧ g = a / h}
  mul_mem' := by
    rintro _ _ ⟨a, ha, h, hh, hs, rfl⟩ ⟨a', ha', h', hh', hs', rfl⟩
    refine ⟨a * a', A.mul_mem ha ha', h * h', A.mul_mem hh hh', ?_, div_mul_div_comm _ _ _ _⟩
    rw [map_mul]; exact constantCoeffStrictlyDominates_mul hs hs'
  add_mem' := by
    rintro _ _ ⟨a, ha, h, hh, hs, rfl⟩ ⟨a', ha', h', hh', hs', rfl⟩
    have h0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hs; exact hs.1 (by simp)
    have h0' : h' ≠ 0 := by intro h0; rw [h0, map_zero] at hs'; exact hs'.1 (by simp)
    refine ⟨a * h' + h * a', A.add_mem (A.mul_mem ha hh') (A.mul_mem hh ha'), h * h',
      A.mul_mem hh hh', ?_, div_add_div _ _ h0 h0'⟩
    rw [map_mul]; exact constantCoeffStrictlyDominates_mul hs hs'
  algebraMap_mem' := fun c => ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem,
    by rw [map_one]; exact constantCoeffStrictlyDominates_one ρ, by rw [div_one]⟩

theorem mem_strictDenominatorLocalization_of_mem {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {ρ : ℝ≥0} {a : K}
    (ha : a ∈ A) : a ∈ strictDenominatorLocalization (v := v) θ A ρ :=
  ⟨a, ha, 1, A.one_mem, by rw [map_one]; exact constantCoeffStrictlyDominates_one ρ, by rw [div_one]⟩

theorem inv_mem_strictDenominatorLocalization {θ : K →ₐ[k] PowerSeries K} {A : Subalgebra k K} {ρ : ℝ≥0} {h : K}
    (hh : h ∈ A) (hs : ConstantCoeffStrictlyDominates v ρ (θ h)) : h⁻¹ ∈ strictDenominatorLocalization (v := v) θ A ρ :=
  ⟨1, A.one_mem, h, hh, hs, by rw [one_div]⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K) {ρ : ℝ≥0}

include hc in
theorem isIndexZero_iff_constantCoeffStrictlyDominates (g : K) : IsIndexZero v θ ρ g ↔ ConstantCoeffStrictlyDominates v ρ (θ g) := by
  unfold IsIndexZero ConstantCoeffStrictlyDominates familyCoeff
  rw [weightedValue_zero_eq, hc]
  simp only [weightedValue]

include hc in
theorem weightedCoeffTendsToZero_of_mem_strictDenominatorLocalization {Λ' : ℝ≥0} (hρ : ρ < Λ')
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C) :
    ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, WeightedCoeffTendsToZero v ρ (θ g) := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩
  exact weightedCoeffTendsToZero_div θ hc (weightedCoeffTendsToZero_of_iterate_bounded θ hc hρ (hover a ha)) hs (weightedCoeffTendsToZero_of_iterate_bounded θ hc hρ (hover h hh))

include hc in
theorem coeff_inv_mem_strictDenominatorLocalization {h : K} (hh : h ∈ A) (hs : ConstantCoeffStrictlyDominates v ρ (θ h))
    (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A) (j : ℕ) :
    coeff j (θ h)⁻¹ ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rw [coeff_inv]
  split_ifs with hj
  · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact inv_mem_strictDenominatorLocalization hh hs
  · refine Subalgebra.mul_mem _ (Subalgebra.neg_mem _ ?_) (Subalgebra.sum_mem _ (fun x hx => ?_))
    · rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact inv_mem_strictDenominatorLocalization hh hs
    · split_ifs with h2
      · exact Subalgebra.mul_mem _ (mem_strictDenominatorLocalization_of_mem (hstab h hh _)) (ih _ h2)
      · exact Subalgebra.zero_mem _

include hc in
theorem coeff_mem_strictDenominatorLocalization (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A) :
    ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, ∀ l, coeff l (θ g) ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ l
  rw [map_div_eq_mul_inv θ hc a (ne_zero_of_constantCoeffStrictlyDominates hc hs), coeff_mul]
  exact Subalgebra.sum_mem _ (fun p _ => Subalgebra.mul_mem _ (mem_strictDenominatorLocalization_of_mem (hstab a ha _))
    (coeff_inv_mem_strictDenominatorLocalization θ hc A hh hs hstab _))

include hc in
theorem inv_mem_strictDenominatorLocalization_of_isIndexZero : ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, IsIndexZero v θ ρ g → g⁻¹ ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ hg
  rw [isIndexZero_iff_constantCoeffStrictlyDominates θ hc] at hg
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hs
  have hsa : ConstantCoeffStrictlyDominates v ρ (θ a) := by
    have : a = a / h * h := by field_simp
    rw [this, map_mul]; exact constantCoeffStrictlyDominates_mul hg hs
  exact ⟨h, hh, a, ha, hsa, by rw [inv_div]⟩

include hc in
theorem exists_ne_zero_not_isIndexZero (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h)
    (hex : ∃ g : K, g ≠ 0 ∧ ¬ ConstantCoeffStrictlyDominates v ρ (θ g)) :
    ∃ g ∈ strictDenominatorLocalization (v := v) θ A ρ, g ≠ 0 ∧ ¬ IsIndexZero v θ ρ g := by
  obtain ⟨g, hg0, hgs⟩ := hex
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  have ha0 : a ≠ 0 := by rintro rfl; simp at hg0
  have hh0 : h ≠ 0 := by rintro rfl; simp at hg0
  by_cases hsa : ConstantCoeffStrictlyDominates v ρ (θ a)
  · by_cases hsh : ConstantCoeffStrictlyDominates v ρ (θ h)
    · exact absurd (constantCoeffStrictlyDominates_div θ hc hsa hsh) hgs
    · exact ⟨h, mem_strictDenominatorLocalization_of_mem hh, hh0, by rw [isIndexZero_iff_constantCoeffStrictlyDominates θ hc]; exact hsh⟩
  · exact ⟨a, mem_strictDenominatorLocalization_of_mem ha, ha0, by rw [isIndexZero_iff_constantCoeffStrictlyDominates θ hc]; exact hsa⟩

theorem tendsto_of_weightedCoeffTendsToZero {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) :
    Tendsto (fun m => v (coeff m f) * ρ ^ m) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => absurd ha (not_lt_zero' ), fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := hf a ha
  exact eventually_atTop.2 ⟨N, fun m hm => hN m hm⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end StrictDenominatorLocalization
