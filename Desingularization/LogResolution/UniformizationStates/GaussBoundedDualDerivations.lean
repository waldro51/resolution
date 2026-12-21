import Desingularization.LogResolution.UniformizationStates.StrictDenominatorLocalization

section TaylorDerivativeLocalization

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K) (ρ : ℝ≥0)

include hc in
theorem essFiniteType_strictDenominatorLocalization (hFG : A.FG) : Algebra.EssFiniteType k (strictDenominatorLocalization (v := v) θ A ρ) := by
  have hle : A ≤ strictDenominatorLocalization (v := v) θ A ρ := fun a ha => mem_strictDenominatorLocalization_of_mem ha
  letI : Algebra A (strictDenominatorLocalization (v := v) θ A ρ) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k A (strictDenominatorLocalization (v := v) θ A ρ) :=
    IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext rfl)
  let U : Submonoid A :=
    { carrier := {h | ConstantCoeffStrictlyDominates v ρ (θ (h : K))}
      mul_mem' := fun {a b} ha hb => by
        show ConstantCoeffStrictlyDominates v ρ (θ ((a : K) * b))
        rw [map_mul]
        exact constantCoeffStrictlyDominates_mul ha hb
      one_mem' := by
        show ConstantCoeffStrictlyDominates v ρ (θ ((1 : A) : K))
        rw [OneMemClass.coe_one, map_one]
        exact constantCoeffStrictlyDominates_one ρ }
  haveI : IsLocalization U (strictDenominatorLocalization (v := v) θ A ρ) := by
    refine (isLocalization_iff_isLocalizationMap _ _).2
      ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨((y : A) : K)⁻¹, inv_mem_strictDenominatorLocalization (y : A).2 y.2⟩, ?_⟩
      apply Subtype.ext
      show ((y : A) : K) * ((y : A) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (ne_zero_of_constantCoeffStrictlyDominates hc y.2)
    · obtain ⟨a, ha, h, hh, hs, hz⟩ := z.2
      refine ⟨(⟨a, ha⟩, ⟨⟨h, hh⟩, hs⟩), Subtype.ext ?_⟩
      show (z : K) * h = a
      rw [hz, div_mul_cancel₀ _ (ne_zero_of_constantCoeffStrictlyDominates hc hs)]
    · refine ⟨1, ?_⟩
      have h' : ((x : A) : K) = ((y : A) : K) :=
        congrArg (fun z : strictDenominatorLocalization (v := v) θ A ρ => (z : K)) h
      have hxy : x = y := Subtype.ext h'
      rw [hxy]
  haveI : Algebra.EssFiniteType A (strictDenominatorLocalization (v := v) θ A ρ) :=
    Algebra.EssFiniteType.of_isLocalization (S := strictDenominatorLocalization (v := v) θ A ρ) U
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hFG
  exact Algebra.EssFiniteType.comp k A (strictDenominatorLocalization (v := v) θ A ρ)

theorem exists_mem_strictDenominatorLocalization_eq_div (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) :
    ∀ g : K, ∃ a ∈ strictDenominatorLocalization (v := v) θ A ρ, ∃ h ∈ strictDenominatorLocalization (v := v) θ A ρ, g = a / h := by
  intro g
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  exact ⟨a, mem_strictDenominatorLocalization_of_mem ha, h, mem_strictDenominatorLocalization_of_mem hh, rfl⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorDerivative_one (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) : taylorDerivative T j 1 = 0 := by
  have h := taylorDerivative_mul hTc j 1 1
  simp only [mul_one, one_mul] at h
  have h2 : taylorDerivative T j 1 + taylorDerivative T j 1 = taylorDerivative T j 1 + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

theorem taylorDerivative_algebraMap (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (c : k) :
    taylorDerivative T j (algebraMap k K c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, taylorDerivative_one hTc, smul_zero]

theorem taylorDerivative_inv (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) {h : K} (hh : h ≠ 0) :
    taylorDerivative T j h⁻¹ = -(h⁻¹ * h⁻¹ * taylorDerivative T j h) := by
  have h1 := taylorDerivative_mul hTc j h h⁻¹
  rw [mul_inv_cancel₀ hh, taylorDerivative_one hTc] at h1
  have h2 : h * taylorDerivative T j h⁻¹ = -(taylorDerivative T j h * h⁻¹) := by
    rw [eq_neg_iff_add_eq_zero]
    exact h1.symm
  calc taylorDerivative T j h⁻¹ = h⁻¹ * (h * taylorDerivative T j h⁻¹) := by field_simp
    _ = -(h⁻¹ * h⁻¹ * taylorDerivative T j h) := by rw [h2]; ring

theorem taylorDerivative_mem_strictDenominatorLocalization (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (A : Subalgebra k K) (ρ : ℝ≥0)
    (G : Finset K) (hG : Algebra.adjoin k (G : Set K) = A)
    (hgen : ∀ s ∈ G, ∀ j, taylorDerivative T j s ∈ strictDenominatorLocalization (v := v) θ A ρ) :
    ∀ g ∈ strictDenominatorLocalization (v := v) θ A ρ, ∀ j, taylorDerivative T j g ∈ strictDenominatorLocalization (v := v) θ A ρ := by
  have hA : ∀ a ∈ A, ∀ j, taylorDerivative T j a ∈ strictDenominatorLocalization (v := v) θ A ρ := by
    intro a ha j
    rw [← hG] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx j
    | algebraMap c => rw [taylorDerivative_algebraMap hTc]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y hx' hy' hx hy =>
      rw [taylorDerivative_mul hTc]
      rw [hG] at hx' hy'
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (mem_strictDenominatorLocalization_of_mem hx') hy)
        (Subalgebra.mul_mem _ hx (mem_strictDenominatorLocalization_of_mem hy'))
  rintro _ ⟨a, ha, h, hh, hs, rfl⟩ j
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hs
  rw [div_eq_mul_inv, taylorDerivative_mul hTc, taylorDerivative_inv hTc j hh0]
  have hi := inv_mem_strictDenominatorLocalization (v := v) (θ := θ) hh hs
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (mem_strictDenominatorLocalization_of_mem ha)
    (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hi hi) (hA h hh j))))
    (Subalgebra.mul_mem _ (hA a ha j) hi)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end TaylorDerivativeLocalization

section NormalizedJacobianInverse

open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem exists_eq_div_ne_zero (A : Subalgebra k K) (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) (g : K) :
    ∃ a ∈ A, ∃ h ∈ A, h ≠ 0 ∧ g = a / h := by
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  by_cases h0 : h = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨a, ha, h, hh, h0, rfl⟩

theorem weightedCoeffTendsToZero_of_forall_eq_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K)
    (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) {Λ Λ' : ℝ≥0} (hΛ : Λ < Λ')
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g)
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C)
    (g : K) : WeightedCoeffTendsToZero v Λ (θ g) := by
  obtain ⟨a, ha, h, hh, h0, rfl⟩ := exists_eq_div_ne_zero A hfrac g
  exact weightedCoeffTendsToZero_div θ hc (weightedCoeffTendsToZero_of_iterate_bounded θ hc hΛ (hover a ha)) (constantCoeffStrictlyDominates_of_ne_zero θ hc hinZ h0)
    (weightedCoeffTendsToZero_of_iterate_bounded θ hc hΛ (hover h hh))

theorem eventually_constantCoeffStrictlyDominates_of_mem (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K)
    {Λ Λ' : ℝ≥0} (hΛ : Λ < Λ')
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g)
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C)
    {a : K} (ha : a ∈ A) (ha0 : a ≠ 0) : ∀ᶠ r in 𝓝 Λ, ConstantCoeffStrictlyDominates v r (θ a) := by
  obtain ⟨C, hC⟩ := hover a ha
  exact eventually_constantCoeffStrictlyDominates hΛ (constantCoeffStrictlyDominates_of_ne_zero θ hc hinZ ha0)
    (fun m => by have := hC 0 m; rwa [hc, add_zero] at this)

theorem constantCoeffStrictlyDominates_of_le {ρ ρ₀ : ℝ≥0} (h : ρ ≤ ρ₀) {f : PowerSeries K} (hf : ConstantCoeffStrictlyDominates v ρ₀ f) :
    ConstantCoeffStrictlyDominates v ρ f :=
  ⟨hf.1, fun m hm => by rw [weightedValue_zero_eq]; exact (weightedValue_mono h f m).trans_lt (by rw [← weightedValue_zero_eq ρ₀]; exact hf.2 m hm)⟩

theorem exists_forall_mem_Ioo_of_eventually_nhds {Λ : ℝ≥0} {P : ℝ≥0 → Prop} (h : ∀ᶠ r in 𝓝 Λ, P r) :
    ∃ b, Λ < b ∧ ∀ r, Λ < r → r < b → P r := by
  have h' : ∀ᶠ r in 𝓝[>] Λ, P r := nhdsWithin_le_nhds h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h'
  exact ⟨u, hu, fun r hr1 hr2 => hsub ⟨hr1, hr2⟩⟩

theorem exists_one_lt_pow_mul_le_one {c0' : ℝ≥0} (h : c0' < 1) (M : ℕ) : ∃ c : ℝ≥0, 1 < c ∧ c ^ M * c0' ≤ 1 := by
  have ht : Tendsto (fun t : ℝ≥0 => t ^ M * c0') (𝓝 1) (𝓝 (1 ^ M * c0')) :=
    ((continuous_pow M).mul continuous_const).tendsto 1
  rw [one_pow, one_mul] at ht
  obtain ⟨b, hb, hP⟩ := exists_forall_mem_Ioo_of_eventually_nhds (ht.eventually_lt_const h)
  obtain ⟨c, hc1, hc2⟩ := exists_between hb
  exact ⟨c, hc1, (hP c hc1 hc2).le⟩

theorem weightedValue_le_of_constantCoeffStrictlyDominates {ρ : ℝ≥0} {f : PowerSeries K} (hf : ConstantCoeffStrictlyDominates v ρ f) (m : ℕ) :
    weightedValue v ρ f m ≤ v (coeff 0 f) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, weightedValue_zero_eq]
  · rw [← weightedValue_zero_eq ρ f]; exact (hf.2 m h).le

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem le_trdeg_of_algebraicIndependent [Algebra.EssFiniteType k K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent k τ) : n ≤ (Algebra.trdeg k K).toNat := by
  have h1 := hτ.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at h1
  have h2 : Algebra.trdeg k K < Cardinal.aleph0 := trdeg_lt_aleph0 k K
  have h1' : (n : Cardinal) ≤ Algebra.trdeg k K := by simpa using h1
  have := Cardinal.toNat_le_toNat h1' h2
  simpa using this

theorem mul_lt_one_of_pow_mul_le_one {c c0 c0' : ℝ≥0} {n N : ℕ} (hc1 : 1 < c) (hnN : n ≤ N) (hc0 : c0 < c0')
    (h : c ^ (4 * N + 4) * c0' ≤ 1) :
    c ^ 2 * c0 < 1 ∧ c ^ 2 * (max (c ^ 2) 1 ^ n * c0') < 1 ∧
      max (c ^ 2) 1 ^ n * (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ^ 2 ≤ max (c ^ 2) 1 ^ n * c0' := by
  have hc1' : 1 ≤ c := hc1.le
  have hm : max (c ^ 2) 1 = c ^ 2 := max_eq_left (one_le_pow₀ hc1')
  rw [hm]
  have hpos : 0 < c0' := lt_of_le_of_lt zero_le hc0
  have hmono : ∀ a b : ℕ, a ≤ b → c ^ a ≤ c ^ b := fun a b hab => pow_le_pow_right₀ hc1' hab
  refine ⟨?_, ?_, ?_⟩
  · calc c ^ 2 * c0 < c ^ 2 * c0' := mul_lt_mul_of_pos_left hc0 (by positivity)
      _ ≤ c ^ (4 * N + 4) * c0' := mul_le_mul_of_nonneg_right (hmono _ _ (by omega)) zero_le
      _ ≤ 1 := h
  · calc c ^ 2 * ((c ^ 2) ^ n * c0') = c ^ (2 * n + 2) * c0' := by ring
      _ < c ^ (4 * N + 4) * c0' :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hc1 (by omega)) hpos
      _ ≤ 1 := h
  · have e : (c ^ 2) ^ n * (c ^ 2 * ((c ^ 2) ^ n * c0')) ^ 2 =
        ((c ^ 2) ^ n * c0') * (c ^ (4 * n + 4) * c0') := by ring
    rw [e]
    refine mul_le_of_le_one_right zero_le ?_
    exact le_trans (mul_le_mul_of_nonneg_right (hmono _ _ (by omega)) zero_le) h

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem coeff_zero_det_normalizedJacobian (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {τ : Fin n → K}
    (hτ0 : ∀ i, τ i ≠ 0) (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) :
    coeff 0 (normalizedJacobian T θ τ).det = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, RingHom.map_det]
  have : (constantCoeff : PowerSeries K →+* K).mapMatrix (normalizedJacobian T θ τ) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, normalizedJacobian, map_mul, constantCoeff_C,
      Matrix.one_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffwiseDerivative, hc, taylorDerivative_coordinate hτ]
    split_ifs with h
    · subst h; rw [div_self (hτ0 i), mul_one]
    · rw [mul_zero]
  rw [this, Matrix.det_one]

theorem weightedCoeffBounded_normalizedJacobian {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (taylorDerivative T j x) * v (τ j) ≤ c ^ 2 * v x) (θ : K →ₐ[k] PowerSeries K) {r : ℝ≥0}
    (B : Fin n → ℝ≥0) (hτs : ∀ i m, weightedValue v r (θ (τ i)) m ≤ B i) (i j : Fin n) :
    WeightedCoeffBounded v r (normalizedJacobian T θ τ i j) (c ^ 2 * B i / v (τ i)) := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  intro m
  simp only [normalizedJacobian]
  rw [weightedValue_C_mul, map_div₀]
  calc v (τ j) / v (τ i) * weightedValue v r (coeffwiseDerivative T j (θ (τ i))) m
      ≤ v (τ j) / v (τ i) * (c ^ 2 / v (τ j) * B i) :=
        mul_le_mul_of_nonneg_left ((weightedValue_coeffwiseDerivative_le hτ0 hT1 r j _ m).trans
          (mul_le_mul_of_nonneg_left (hτs i m) zero_le)) zero_le
    _ = c ^ 2 * B i / v (τ i) := by field_simp [(hvτ j).ne', (hvτ i).ne']

theorem exists_inv_normalizedJacobian_weightedValue_le (θ : K →ₐ[k] PowerSeries K) {τ : Fin n → K} {r B : ℝ≥0} (hB : 1 ≤ B)
    (hdet : ConstantCoeffStrictlyDominates v r (normalizedJacobian T θ τ).det) (h0 : coeff 0 (normalizedJacobian T θ τ).det = 1)
    (hb : ∀ i j, WeightedCoeffBounded v r (normalizedJacobian T θ τ i j) B) :
    ∃ Jinv : Matrix (Fin n) (Fin n) (PowerSeries K), normalizedJacobian T θ τ * Jinv = 1 ∧
      ∀ i j m, weightedValue v r (Jinv i j) m ≤ B ^ n := by
  set J := normalizedJacobian T θ τ
  refine ⟨J.det⁻¹ • J.adjugate, ?_, fun i j m => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, PowerSeries.inv_mul_cancel, one_smul]
    rw [← coeff_zero_eq_constantCoeff_apply, h0]; exact one_ne_zero
  · rw [Matrix.smul_apply, smul_eq_mul]
    have hinv : WeightedCoeffBounded v r J.det⁻¹ 1 := by
      intro m
      have h1 : (v (coeff 0 J.det))⁻¹ = 1 := by rw [h0, map_one, inv_one]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, weightedValue_inv_zero_eq, h1]
      · exact ((constantCoeffStrictlyDominates_inv hdet).2 m hm).le.trans (by rw [weightedValue_inv_zero_eq, h1])
    have := weightedCoeffBounded_mul hinv (weightedCoeffBounded_adjugate hB J hb i j) m
    rwa [one_mul] at this

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end NormalizedJacobianInverse

section GaussBoundedDualDerivations

open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem weightedValue_le_gaussNorm (θ : K →ₐ[k] PowerSeries K) {ρ : ℝ≥0} {g : K} (hg : WeightedCoeffTendsToZero v ρ (θ g)) (m : ℕ) :
    weightedValue v ρ (θ g) m ≤ gaussNorm v θ ρ g := by
  obtain ⟨B, _, hB⟩ := exists_weightedValue_le_of_weightedCoeffTendsToZero hg
  exact le_ciSup (f := fun m => v (familyCoeff θ m g) * ρ ^ m) ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m⟩ m

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem weightedCoeffBoundedUpToDegree_sub_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    {ρ c0' : ℝ≥0} (hc1 : c0' ≤ 1) {a h : K} (ha : ConstantCoeffStrictlyDominates v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h))
    (hga : ∀ l m, v (coeff m (θ (coeff l (θ a))) - ((m + l).choose l : K) *
      coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ c0' * v a)
    (hgh : ∀ l m, v (coeff m (θ (coeff l (θ h))) - ((m + l).choose l : K) *
      coeff (m + l) (θ h)) * ρ ^ (m + l) ≤ c0' * v h) (d : ℕ) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (a / h) - shiftedTaylorSubst θ T (fun _ => 0) (a / h)) (c0' * v (a / h)) d := by
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hh
  let Θ : K →+* MvPowerSeries (Option Unit) K := substSumRingHom.comp θ.toRingHom
  have hΘ : ∀ g, Θ g = shiftedTaylorSubst θ T (fun _ => 0) g := fun g => by
    show substSumRingHom (θ g) = _; rw [substSumRingHom_apply, shiftedTaylorSubst_zero_eq_substSum θ T hTc]
  have hΘc : ∀ g, MvPowerSeries.constantCoeff (Θ g) = g := fun g => by
    rw [hΘ]; exact constantCoeff_shiftedTaylorSubst θ T hc hTc (by simp) g
  have hτs := constantCoeffStrictlyDominates_div θ hc ha hh
  have key := weightedCoeffBoundedUpToDegree_sub_of_mul_eq (v := v) (ρ := ρ) (iteratedTaylorRingHom θ) Θ hc1 (τ := a / h) (a := a) (h := h) (div_mul_cancel₀ a hh0) hh0
    (constantCoeff_iteratedTaylorRingHom θ hc) hΘc
    (fun d => by
      rw [hΘ, shiftedTaylorSubst_zero_eq_substSum θ T hTc]
      exact weightedCoeffBoundedUpToDegree_substSum (fun m => by have := weightedValue_le_of_constantCoeffStrictlyDominates hτs m; rwa [hc] at this) d)
    ⟨substSum (θ h)⁻¹, by
      rw [hΘ, shiftedTaylorSubst_zero_eq_substSum θ T hTc, ← substSum_mul, PowerSeries.mul_inv_cancel, substSum_one]
      rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh0,
     fun d => weightedCoeffBoundedUpToDegree_substSum (fun m => by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, weightedValue_inv_zero_eq, hc]
      · have := (constantCoeffStrictlyDominates_inv hh).2 m hm; rw [weightedValue_inv_zero_eq, hc] at this; exact this.le) d⟩
    (fun d => by rw [hΘ]; exact weightedCoeffBoundedUpToDegree_iteratedTaylorRingHom_sub θ T hTc a hga d)
    (fun d => by rw [hΘ]; exact weightedCoeffBoundedUpToDegree_iteratedTaylorRingHom_sub θ T hTc h hgh d) d
  rwa [hΘ] at key

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end GaussBoundedDualDerivations
