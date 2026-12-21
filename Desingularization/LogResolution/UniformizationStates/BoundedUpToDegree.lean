import Desingularization.LogResolution.UniformizationStates.AlternatingTaylorSum

section NormalizedJacobian

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem weightedCoeffTendsToZero_one (ρ : ℝ≥0) : WeightedCoeffTendsToZero v ρ (1 : PowerSeries K) := fun ε hε =>
  ⟨1, fun m hm => by
    have : m ≠ 0 := by omega
    simp [weightedValue, coeff_one, this, hε]⟩

theorem weightedCoeffTendsToZero_neg {ρ : ℝ≥0} {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) : WeightedCoeffTendsToZero v ρ (-f) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun m hm => by simpa [weightedValue, v.map_neg] using hN m hm⟩

theorem weightedCoeffTendsToZero_sum {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, WeightedCoeffTendsToZero v ρ (f i)) : WeightedCoeffTendsToZero v ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun ε hε => ⟨0, fun m _ => by simp [weightedValue, hε]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffTendsToZero_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightedCoeffTendsToZero_prod {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, WeightedCoeffTendsToZero v ρ (f i)) : WeightedCoeffTendsToZero v ρ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffTendsToZero_one ρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact weightedCoeffTendsToZero_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightedCoeffTendsToZero_det {n : ℕ} {ρ : ℝ≥0} (M : Matrix (Fin n) (Fin n) (PowerSeries K))
    (h : ∀ i j, WeightedCoeffTendsToZero v ρ (M i j)) : WeightedCoeffTendsToZero v ρ M.det := by
  rw [Matrix.det_apply]
  refine weightedCoeffTendsToZero_sum _ _ (fun σ _ => ?_)
  have hp := weightedCoeffTendsToZero_prod Finset.univ (fun i => M (σ i) i) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact weightedCoeffTendsToZero_neg hp

theorem weightedValue_C_mul (ρ : ℝ≥0) (a : K) (f : PowerSeries K) (m : ℕ) :
    weightedValue v ρ (C a * f) m = v a * weightedValue v ρ f m := by
  simp [weightedValue, coeff_C_mul, mul_assoc]

theorem weightedCoeffTendsToZero_C_mul {ρ : ℝ≥0} (a : K) {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) : WeightedCoeffTendsToZero v ρ (C a * f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / (v a + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm => ?_⟩
  rw [weightedValue_C_mul]
  calc v a * weightedValue v ρ f m ≤ (v a + 1) * weightedValue v ρ f m := mul_le_mul_of_nonneg_right (by simp) zero_le
    _ < (v a + 1) * (ε / (v a + 1)) := mul_lt_mul_of_pos_left (hN m hm) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem weightedValue_coeffwiseDerivative_le {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (taylorDerivative T j x) * v (τ j) ≤ c ^ 2 * v x) (ρ : ℝ≥0) (j : Fin n)
    (f : PowerSeries K) (m : ℕ) : weightedValue v ρ (coeffwiseDerivative T j f) m ≤ c ^ 2 / v (τ j) * weightedValue v ρ f m := by
  have hv : 0 < v (τ j) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 j))
  rw [weightedValue, weightedValue, coeff_coeffwiseDerivative, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  exact hT1 j _

theorem weightedCoeffTendsToZero_coeffwiseDerivative {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (taylorDerivative T j x) * v (τ j) ≤ c ^ 2 * v x) {ρ : ℝ≥0} (j : Fin n)
    {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) : WeightedCoeffTendsToZero v ρ (coeffwiseDerivative T j f) := by
  intro ε hε
  set a := c ^ 2 / v (τ j) + 1
  obtain ⟨N, hN⟩ := hf (ε / a) (div_pos hε (by positivity))
  refine ⟨N, fun m hm => (weightedValue_coeffwiseDerivative_le hτ0 hT1 ρ j f m).trans_lt ?_⟩
  calc c ^ 2 / v (τ j) * weightedValue v ρ f m ≤ a * weightedValue v ρ f m :=
        mul_le_mul_of_nonneg_right (by simp [a]) zero_le
    _ < a * (ε / a) := mul_lt_mul_of_pos_left (hN m hm) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

theorem coeffwiseDerivative_C (j : Fin n) (a : K) : coeffwiseDerivative T j (C a) = C (taylorDerivative T j a) := by
  ext m; rw [coeff_coeffwiseDerivative, coeff_C, coeff_C]; split_ifs <;> simp

variable (T) in
noncomputable def normalizedJacobian (θ : K →ₐ[k] PowerSeries K) (τ : Fin n → K) : Matrix (Fin n) (Fin n) (PowerSeries K) :=
  fun i j => C (τ j / τ i) * coeffwiseDerivative T j (θ (τ i))

theorem constantCoeffStrictlyDominates_det_normalizedJacobian (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeff 0 (θ g) = g)
    {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    {Λ c c0 : ℝ≥0} (hinZ : ∀ g m, weightedValue v Λ (θ g) m ≤ v g)
    (hgrp : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g)
    (hT1 : ∀ j x, v (taylorDerivative T j x) * v (τ j) ≤ c ^ 2 * v x)
    (hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorDerivative T i g) * coeffwiseDerivative T j (θ (τ i)))
    (hnM : ∀ i k l, WeightedCoeffTendsToZero v Λ (θ (taylorDerivative T k (coeff l (θ (τ i))))))
    (hnτ : ∀ i, WeightedCoeffTendsToZero v Λ (θ (τ i))) (hs : c ^ 2 * c0 < 1) :
    ConstantCoeffStrictlyDominates v Λ (normalizedJacobian T θ τ).det := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  let Mn : Matrix (Fin n) (Fin n) (PowerSeries K) :=
    fun i k => C (τ k / τ i) * alternatingTaylorSum θ (coeffwiseDerivative T k (θ (τ i)))
  let E : Matrix (Fin n) (Fin n) (PowerSeries K) :=
    fun i j => C (τ j / τ i) * coeffwiseDerivative T j (alternatingTaylorSum θ (θ (τ i)) - C (τ i))
  have hNE : Mn * normalizedJacobian T θ τ = 1 + E := by
    ext i j
    rw [Matrix.mul_apply, Matrix.add_apply]
    simp only [Mn, normalizedJacobian, E, coeffwiseDerivative_sub, coeffwiseDerivative_C, taylorDerivative_coordinate hτ, mul_sub]
    have hX := coeffwiseDerivative_alternatingTaylorSum (T := T) θ (fun i j => coeffwiseDerivative T j (θ (τ i))) j (hch j) (θ (τ i))
    have h1 : ∀ x, C (τ x / τ i) * alternatingTaylorSum θ (coeffwiseDerivative T x (θ (τ i))) * (C (τ j / τ x) * coeffwiseDerivative T j (θ (τ x))) =
        C (τ j / τ i) * (alternatingTaylorSum θ (coeffwiseDerivative T x (θ (τ i))) * coeffwiseDerivative T j (θ (τ x))) := by
      intro x
      have : τ x / τ i * (τ j / τ x) = τ j / τ i := by field_simp [hτ0 x, hτ0 i]
      rw [← this, map_mul]; ring
    simp only [h1, ← Finset.mul_sum]
    rw [← hX]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply, div_self (hτ0 i)]
    · simp [Matrix.one_apply, hij]
  have hE : ∀ i j, SmallWithZeroConstantCoeff v Λ (c ^ 2 * c0) (E i j) := by
    intro i j
    have hx := smallWithZeroConstantCoeff_alternatingTaylorSum_sub_C θ hconst Λ c0 hgrp (τ i)
    refine ⟨by
      show coeff 0 (C _ * coeffwiseDerivative T j _) = 0
      rw [coeff_C_mul, coeff_coeffwiseDerivative, hx.1, map_zero, mul_zero], fun m => ?_⟩
    simp only [E]
    rw [weightedValue_C_mul, map_div₀]
    calc v (τ j) / v (τ i) * weightedValue v Λ (coeffwiseDerivative T j (alternatingTaylorSum θ (θ (τ i)) - C (τ i))) m
        ≤ v (τ j) / v (τ i) * (c ^ 2 / v (τ j) * (c0 * v (τ i))) :=
          mul_le_mul_of_nonneg_left ((weightedValue_coeffwiseDerivative_le hτ0 hT1 Λ j _ m).trans
            (mul_le_mul_of_nonneg_left (hx.2 m) zero_le)) zero_le
      _ = c ^ 2 * c0 := by field_simp [(hvτ i).ne', (hvτ j).ne']
  have hdetN : ConstantCoeffStrictlyDominates v Λ (Mn * normalizedJacobian T θ τ).det := by
    rw [hNE]; exact constantCoeffStrictlyDominates_of_smallWithZeroConstantCoeff hs (smallWithZeroConstantCoeff_det_one_add_sub_one (le_of_lt hs) E hE)
  rw [Matrix.det_mul, mul_comm] at hdetN
  have hnullJ : ∀ i j, WeightedCoeffTendsToZero v Λ (normalizedJacobian T θ τ i j) := fun i j =>
    weightedCoeffTendsToZero_C_mul _ (weightedCoeffTendsToZero_coeffwiseDerivative hτ0 hT1 j (hnτ i))
  have hnullM : ∀ i k, WeightedCoeffTendsToZero v Λ (Mn i k) := by
    intro i k
    refine weightedCoeffTendsToZero_C_mul _ (weightedCoeffTendsToZero_alternatingTaylorSum θ Λ _ (fun l => by rw [coeff_coeffwiseDerivative]; exact hnM i k l)
      (fun l => v (coeff l (coeffwiseDerivative T k (θ (τ i))))) (fun l m => hinZ _ m) ?_)
    intro ε hε
    obtain ⟨L, hL⟩ := hnτ i (ε / (c ^ 2 / v (τ k) + 1)) (div_pos hε (by positivity))
    refine ⟨L, fun l hl => ?_⟩
    rw [coeff_coeffwiseDerivative]
    have h1 := weightedValue_coeffwiseDerivative_le hτ0 hT1 Λ k (θ (τ i)) l
    rw [weightedValue, coeff_coeffwiseDerivative] at h1
    calc v (taylorDerivative T k (coeff l (θ (τ i)))) * Λ ^ l ≤ c ^ 2 / v (τ k) * weightedValue v Λ (θ (τ i)) l := h1
      _ ≤ (c ^ 2 / v (τ k) + 1) * weightedValue v Λ (θ (τ i)) l :=
          mul_le_mul_of_nonneg_right (by simp) zero_le
      _ < (c ^ 2 / v (τ k) + 1) * (ε / (c ^ 2 / v (τ k) + 1)) :=
          mul_lt_mul_of_pos_left (hL l hl) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact constantCoeffStrictlyDominates_of_mul (weightedCoeffTendsToZero_det _ hnullJ) (weightedCoeffTendsToZero_det _ hnullM) hdetN

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end NormalizedJacobian

section BoundedAdjugate

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem weightedCoeffBounded_adjugate {ρ B : ℝ≥0} (hB : 1 ≤ B) (M : Matrix (Fin n) (Fin n) (PowerSeries K))
    (h : ∀ i j, WeightedCoeffBounded v ρ (M i j) B) (i j : Fin n) : WeightedCoeffBounded v ρ (M.adjugate i j) (B ^ n) := by
  rw [Matrix.adjugate_apply]
  have := weightedCoeffBounded_det (M.updateRow j (Pi.single i 1)) (fun _ => B) (fun a b => by
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact weightedCoeffBounded_mono (by simpa using weightedCoeffBounded_C (v := v) (ρ := ρ) (1 : K)) hB
      · exact weightedCoeffBounded_zero ρ B
    · exact h a b)
  simpa using this

theorem weightedCoeffBounded_taylorDerivative (θ : K →ₐ[k] PowerSeries K) {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c ρ : ℝ≥0}
    (hT1 : ∀ j x, v (taylorDerivative T j x) * v (τ j) ≤ c ^ 2 * v x)
    (hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorDerivative T i g) * coeffwiseDerivative T j (θ (τ i)))
    (hdet : ConstantCoeffStrictlyDominates v ρ (normalizedJacobian T θ τ).det) (hJb : ∀ i j, WeightedCoeffBounded v ρ (normalizedJacobian T θ τ i j) (max (c ^ 2) 1))
    (g : K) (B : ℝ≥0) (hg : WeightedCoeffBounded v ρ (θ g) B) (l : Fin n) :
    WeightedCoeffBounded v ρ (θ (taylorDerivative T l g))
      ((v (coeff 0 (normalizedJacobian T θ τ).det))⁻¹ * (c ^ 2 * B * max (c ^ 2) 1 ^ n) / v (τ l)) := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  set Jn' := normalizedJacobian T θ τ
  set y : Fin n → PowerSeries K := fun i => C (τ i) * θ (taylorDerivative T i g)
  set w : Fin n → PowerSeries K := fun j => C (τ j) * coeffwiseDerivative T j (θ g)
  have hw : Matrix.vecMul y Jn' = w := by
    funext j
    simp only [Matrix.vecMul, dotProduct, y, w, Jn', normalizedJacobian, hch j g, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hC : C (τ i) * C (τ j / τ i) = C (τ j) := by
      rw [← map_mul]; congr 1; field_simp [hτ0 i]
    rw [← hC]; ring
  have hadj : Matrix.vecMul w Jn'.adjugate = Jn'.det • y := by
    rw [← hw, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hyl : y l = (Jn'.det)⁻¹ * Matrix.vecMul w Jn'.adjugate l := by
    rw [hadj, Pi.smul_apply, smul_eq_mul, ← mul_assoc, PowerSeries.inv_mul_cancel, one_mul]
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hdet.1
  have hwb : ∀ j, WeightedCoeffBounded v ρ (w j) (c ^ 2 * B) := by
    intro j m
    simp only [w]
    rw [weightedValue_C_mul]
    calc v (τ j) * weightedValue v ρ (coeffwiseDerivative T j (θ g)) m ≤ v (τ j) * (c ^ 2 / v (τ j) * B) :=
          mul_le_mul_of_nonneg_left ((weightedValue_coeffwiseDerivative_le hτ0 hT1 ρ j _ m).trans
            (mul_le_mul_of_nonneg_left (hg m) zero_le)) zero_le
      _ = c ^ 2 * B := by field_simp [(hvτ j).ne']
  have hinv : WeightedCoeffBounded v ρ (Jn'.det)⁻¹ (v (coeff 0 Jn'.det))⁻¹ := by
    intro m
    have hs := constantCoeffStrictlyDominates_inv hdet
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, weightedValue_inv_zero_eq]
    · exact (hs.2 m h0).le.trans (by rw [weightedValue_inv_zero_eq])
  have hsum : WeightedCoeffBounded v ρ (Matrix.vecMul w Jn'.adjugate l) (c ^ 2 * B * max (c ^ 2) 1 ^ n) := by
    simp only [Matrix.vecMul, dotProduct]
    exact weightedCoeffBounded_sum _ _ (fun j _ => weightedCoeffBounded_mul (hwb j) (weightedCoeffBounded_adjugate (le_max_right _ _) Jn' hJb j l))
  have hy := weightedCoeffBounded_mul hinv hsum
  rw [← hyl] at hy
  intro m
  have : θ (taylorDerivative T l g) = C (τ l)⁻¹ * y l := by
    simp only [y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hτ0 l), map_one, one_mul]
  rw [this, weightedValue_C_mul, map_inv₀, div_eq_mul_inv, mul_comm _ (v (τ l))⁻¹]
  exact mul_le_mul_of_nonneg_left (hy m) zero_le

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end BoundedAdjugate

section BoundedUpToDegree

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {σ : Type*} [DecidableEq σ]

noncomputable def monomialWeight (w : σ → ℝ≥0) (e : σ →₀ ℕ) : ℝ≥0 := e.prod (fun s k => w s ^ k)

theorem monomialWeight_add (w : σ → ℝ≥0) (e₁ e₂ : σ →₀ ℕ) : monomialWeight w (e₁ + e₂) = monomialWeight w e₁ * monomialWeight w e₂ := by
  classical
  unfold monomialWeight
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem monomialWeight_zero (w : σ → ℝ≥0) : monomialWeight w 0 = 1 := by simp [monomialWeight]

variable (v) in
noncomputable def mvWeightedValue (w : σ → ℝ≥0) (f : MvPowerSeries σ K) (e : σ →₀ ℕ) : ℝ≥0 :=
  v (MvPowerSeries.coeff e f) * monomialWeight w e

variable (v) in
def WeightedCoeffBoundedUpToDegree (w : σ → ℝ≥0) (f : MvPowerSeries σ K) (B : ℝ≥0) (d : ℕ) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree ≤ d → mvWeightedValue v w f e ≤ B

def HasOrderAtLeast (N : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < N → MvPowerSeries.coeff e f = 0

theorem weightedCoeffBoundedUpToDegree_mono {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {A B : ℝ≥0} {d d' : ℕ}
    (h : WeightedCoeffBoundedUpToDegree v w f A d) (hAB : A ≤ B) (hd : d' ≤ d) : WeightedCoeffBoundedUpToDegree v w f B d' :=
  fun e he => (h e (he.trans hd)).trans hAB

theorem weightedCoeffBoundedUpToDegree_zero (w : σ → ℝ≥0) (B : ℝ≥0) (d : ℕ) : WeightedCoeffBoundedUpToDegree v w (0 : MvPowerSeries σ K) B d :=
  fun e _ => by simp [mvWeightedValue]

theorem weightedCoeffBoundedUpToDegree_add {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) (hg : WeightedCoeffBoundedUpToDegree v w g B d) : WeightedCoeffBoundedUpToDegree v w (f + g) B d := by
  intro e he
  simp only [mvWeightedValue, map_add]
  calc v (MvPowerSeries.coeff e f + MvPowerSeries.coeff e g) * monomialWeight w e
      ≤ max (v (MvPowerSeries.coeff e f)) (v (MvPowerSeries.coeff e g)) * monomialWeight w e :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le
    _ = max (mvWeightedValue v w f e) (mvWeightedValue v w g e) := max_mul_of_nonneg _ _ zero_le
    _ ≤ B := max_le (hf e he) (hg e he)

theorem weightedCoeffBoundedUpToDegree_neg {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) : WeightedCoeffBoundedUpToDegree v w (-f) B d := fun e he => by
  simpa [mvWeightedValue, v.map_neg] using hf e he

theorem weightedCoeffBoundedUpToDegree_sub {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) (hg : WeightedCoeffBoundedUpToDegree v w g B d) : WeightedCoeffBoundedUpToDegree v w (f - g) B d := by
  rw [sub_eq_add_neg]; exact weightedCoeffBoundedUpToDegree_add hf (weightedCoeffBoundedUpToDegree_neg hg)

theorem weightedCoeffBoundedUpToDegree_sum {ι : Type*} (s : Finset ι) {w : σ → ℝ≥0} (f : ι → MvPowerSeries σ K) {B : ℝ≥0}
    {d : ℕ} (h : ∀ i ∈ s, WeightedCoeffBoundedUpToDegree v w (f i) B d) : WeightedCoeffBoundedUpToDegree v w (∑ i ∈ s, f i) B d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBoundedUpToDegree_zero w B d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact weightedCoeffBoundedUpToDegree_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem mvWeightedValue_mul_le {w : σ → ℝ≥0} (f g : MvPowerSeries σ K) (e : σ →₀ ℕ) (B : ℝ≥0)
    (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, mvWeightedValue v w f p.1 * mvWeightedValue v w g p.2 ≤ B) :
    mvWeightedValue v w (f * g) e ≤ B := by
  rw [mvWeightedValue, MvPowerSeries.coeff_mul]
  refine valuation_sum_mul_le _ _ _ _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  calc v (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) * monomialWeight w e
      = mvWeightedValue v w f p.1 * mvWeightedValue v w g p.2 := by rw [← hs, monomialWeight_add, map_mul, mvWeightedValue, mvWeightedValue]; ring
    _ ≤ B := h p hp

theorem weightedCoeffBoundedUpToDegree_mul {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f A d) (hg : WeightedCoeffBoundedUpToDegree v w g B d) : WeightedCoeffBoundedUpToDegree v w (f * g) (A * B) d := by
  intro e he
  refine mvWeightedValue_mul_le f g e _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : p.1.degree ≤ d := by
    have := congrArg Finsupp.degree hs; rw [map_add] at this; omega
  have h2 : p.2.degree ≤ d := by
    have := congrArg Finsupp.degree hs; rw [map_add] at this; omega
  exact mul_le_mul (hf _ h1) (hg _ h2) zero_le zero_le

theorem weightedCoeffBoundedUpToDegree_mul_of_hasOrderAtLeast_one {w : σ → ℝ≥0} {f g : MvPowerSeries σ K} {A B : ℝ≥0} {d : ℕ}
    (h0 : HasOrderAtLeast 1 f) (hf : WeightedCoeffBoundedUpToDegree v w f A (d + 1)) (hg : WeightedCoeffBoundedUpToDegree v w g B d) :
    WeightedCoeffBoundedUpToDegree v w (f * g) (A * B) (d + 1) := by
  intro e he
  refine mvWeightedValue_mul_le f g e _ (fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hdeg := congrArg Finsupp.degree hs; rw [map_add] at hdeg
  by_cases hp1 : p.1.degree = 0
  · have : p.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 hp1
    simp [mvWeightedValue, this, h0 0 (by simp)]
  · exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) zero_le zero_le

theorem hasOrderAtLeast_mul {f g : MvPowerSeries σ K} {p q : ℕ} (hf : HasOrderAtLeast p f) (hg : HasOrderAtLeast q g) :
    HasOrderAtLeast (p + q) (f * g) := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hdeg := congrArg Finsupp.degree hs; rw [map_add] at hdeg
  by_cases h1 : x.1.degree < p
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem hasOrderAtLeast_zero_left (f : MvPowerSeries σ K) : HasOrderAtLeast 0 f := fun e he => absurd he (Nat.not_lt_zero _)

theorem hasOrderAtLeast_pow {f : MvPowerSeries σ K} (hf : HasOrderAtLeast 1 f) (n : ℕ) : HasOrderAtLeast n (f ^ n) := by
  induction n with
  | zero => exact hasOrderAtLeast_zero_left _
  | succ n ih => rw [pow_succ]; exact hasOrderAtLeast_mul ih hf

theorem hasOrderAtLeast_add {f g : MvPowerSeries σ K} {N : ℕ} (hf : HasOrderAtLeast N f) (hg : HasOrderAtLeast N g) : HasOrderAtLeast N (f + g) :=
  fun e he => by rw [map_add, hf e he, hg e he, add_zero]

theorem hasOrderAtLeast_mono {f : MvPowerSeries σ K} {N M : ℕ} (hf : HasOrderAtLeast N f) (h : M ≤ N) : HasOrderAtLeast M f :=
  fun e he => hf e (lt_of_lt_of_le he h)

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {σ : Type*} [DecidableEq σ]

theorem weightedCoeffBoundedUpToDegree_one (w : σ → ℝ≥0) (d : ℕ) : WeightedCoeffBoundedUpToDegree v w (1 : MvPowerSeries σ K) 1 d := by
  intro e _
  simp only [mvWeightedValue, MvPowerSeries.coeff_one]
  split_ifs with h
  · simp [h, monomialWeight_zero]
  · simp

theorem weightedCoeffBoundedUpToDegree_pow {w : σ → ℝ≥0} {f : MvPowerSeries σ K} {B : ℝ≥0} {d : ℕ}
    (hf : WeightedCoeffBoundedUpToDegree v w f B d) (n : ℕ) : WeightedCoeffBoundedUpToDegree v w (f ^ n) (B ^ n) d := by
  induction n with
  | zero => simpa using weightedCoeffBoundedUpToDegree_one w d
  | succ n ih => rw [pow_succ, pow_succ]; exact weightedCoeffBoundedUpToDegree_mul ih hf

theorem finsuppProd_pow_eq_prod_support {τ' : Type*} (a : τ' → MvPowerSeries σ K) (D : τ' →₀ ℕ) :
    (D.prod fun s e => a s ^ e) = ∏ s ∈ D.support, a s ^ D s := rfl

theorem hasOrderAtLeast_degree_finsuppProd_pow {τ' : Type*} (a : τ' → MvPowerSeries σ K) (ha : ∀ s, HasOrderAtLeast 1 (a s))
    (D : τ' →₀ ℕ) : HasOrderAtLeast D.degree (D.prod fun s e => a s ^ e) := by
  classical
  rw [finsuppProd_pow_eq_prod_support, Finsupp.degree_apply]
  induction D.support using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero_left (1 : MvPowerSeries σ K)
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact hasOrderAtLeast_mul (hasOrderAtLeast_pow (ha x) _) ih

theorem weightedCoeffBoundedUpToDegree_finsuppProd_pow {τ' : Type*} {w : σ → ℝ≥0} (a : τ' → MvPowerSeries σ K) (w' : τ' → ℝ≥0)
    {d : ℕ} (ha : ∀ s, WeightedCoeffBoundedUpToDegree v w (a s) (w' s) d) (D : τ' →₀ ℕ) :
    WeightedCoeffBoundedUpToDegree v w (D.prod fun s e => a s ^ e) (monomialWeight w' D) d := by
  classical
  rw [finsuppProd_pow_eq_prod_support, monomialWeight]
  show WeightedCoeffBoundedUpToDegree v w (∏ s ∈ D.support, a s ^ D s) (∏ s ∈ D.support, w' s ^ D s) d
  induction D.support using Finset.induction_on with
  | empty => simpa using weightedCoeffBoundedUpToDegree_one (v := v) w d
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact weightedCoeffBoundedUpToDegree_mul (weightedCoeffBoundedUpToDegree_pow (ha x) _) ih

theorem weightedCoeffBoundedUpToDegree_subst {τ' : Type*} {w : σ → ℝ≥0} (a : τ' → MvPowerSeries σ K)
    (ha : MvPowerSeries.HasSubst a) (ha1 : ∀ s, HasOrderAtLeast 1 (a s)) (w' : τ' → ℝ≥0) {d : ℕ}
    (hab : ∀ s, WeightedCoeffBoundedUpToDegree v w (a s) (w' s) d) (F : MvPowerSeries τ' K) (B : ℝ≥0)
    (hF : ∀ D : τ' →₀ ℕ, D.degree ≤ d → mvWeightedValue v w' F D ≤ B) :
    WeightedCoeffBoundedUpToDegree v w (MvPowerSeries.subst a F) B d := by
  intro e he
  rw [mvWeightedValue, MvPowerSeries.coeff_subst ha, finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite ha F e)]
  refine valuation_sum_mul_le _ _ _ _ (fun D _ => ?_)
  rw [smul_eq_mul, map_mul, mul_assoc]
  by_cases hD : e.degree < D.degree
  · rw [hasOrderAtLeast_degree_finsuppProd_pow a ha1 D e hD]; simp
  · have h1 := weightedCoeffBoundedUpToDegree_finsuppProd_pow a w' hab D e he
    rw [mvWeightedValue] at h1
    calc v (MvPowerSeries.coeff D F) * (v (MvPowerSeries.coeff e (D.prod fun s e => a s ^ e)) * monomialWeight w e)
        ≤ v (MvPowerSeries.coeff D F) * monomialWeight w' D := mul_le_mul_of_nonneg_left h1 zero_le
      _ ≤ B := hF D (by omega)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end BoundedUpToDegree
