import Desingularization.LogResolution.UniformizationStates.TwistedDerivation

section CoeffwiseDerivative

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  (T : K →ₐ[k] MvPowerSeries (Fin n) K)

noncomputable def taylorDerivative (j : Fin n) : K →ₗ[k] K where
  toFun g := MvPowerSeries.coeff (Finsupp.single j 1) (T g)
  map_add' x y := by simp
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorDerivative_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (x y : K) :
    taylorDerivative T j (x * y) = x * taylorDerivative T j y + taylorDerivative T j x * y := by
  show MvPowerSeries.coeff _ (T (x * y)) = x * MvPowerSeries.coeff _ (T y) +
    MvPowerSeries.coeff _ (T x) * y
  rw [map_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd]
  rw [Finset.Nat.antidiagonal_succ]
  simp [hc]

theorem taylorDerivative_coordinate {τ : Fin n → K} (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (i j : Fin n) : taylorDerivative T j (τ i) = if i = j then 1 else 0 := by
  show MvPowerSeries.coeff _ (T (τ i)) = _
  rw [hτ, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  have h1 : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ 0 := by simp
  simp only [h1, if_false, zero_add]
  by_cases hij : i = j
  · simp [hij]
  · have : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; exact hij ((Finsupp.single_left_injective one_ne_zero) h).symm
    simp [hij, this]

variable (T) in
noncomputable def coeffwiseDerivative (j : Fin n) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun m => taylorDerivative T j (coeff m f))

theorem coeff_coeffwiseDerivative (j : Fin n) (f : PowerSeries K) (m : ℕ) : coeff m (coeffwiseDerivative T j f) = taylorDerivative T j (coeff m f) := by
  simp [coeffwiseDerivative]

theorem coeffwiseDerivative_mul (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (j : Fin n) (f g : PowerSeries K) :
    coeffwiseDerivative T j (f * g) = f * coeffwiseDerivative T j g + coeffwiseDerivative T j f * g := by
  ext m
  simp only [coeff_coeffwiseDerivative, coeff_mul, map_add, map_sum, taylorDerivative_mul hc, Finset.sum_add_distrib]

theorem coeffwiseDerivative_add (j : Fin n) (f g : PowerSeries K) : coeffwiseDerivative T j (f + g) = coeffwiseDerivative T j f + coeffwiseDerivative T j g := by
  ext m; simp [coeff_coeffwiseDerivative]

theorem coeffwiseDerivative_sub (j : Fin n) (f g : PowerSeries K) : coeffwiseDerivative T j (f - g) = coeffwiseDerivative T j f - coeffwiseDerivative T j g := by
  ext m; simp [coeff_coeffwiseDerivative]

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end CoeffwiseDerivative

section StrictDominanceOfProduct

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem exists_last_max_weightedValue {ρ : ℝ≥0} {f : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) (h0 : coeff 0 f ≠ 0) :
    ∃ t, (∀ m, weightedValue v ρ f m ≤ weightedValue v ρ f t) ∧ ∀ m, t < m → weightedValue v ρ f m < weightedValue v ρ f t := by
  have hF : 0 < weightedValue v ρ f 0 := by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 h0)
  obtain ⟨N, hN⟩ := hf _ hF
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨a, ha, hamax⟩ := (Finset.range (N + 1)).exists_max_image (weightedValue v ρ f) hne
  set S := (Finset.range (N + 1)).filter (fun m => weightedValue v ρ f m = weightedValue v ρ f a)
  have hS : S.Nonempty := ⟨a, by simp [S, ha]⟩
  set t := S.max' hS
  have ht : t ∈ S := S.max'_mem hS
  have htv : weightedValue v ρ f t = weightedValue v ρ f a := (Finset.mem_filter.1 ht).2
  have hall : ∀ m, weightedValue v ρ f m ≤ weightedValue v ρ f a := by
    intro m
    by_cases hm : m < N + 1
    · exact hamax m (Finset.mem_range.2 hm)
    · exact (hN m (by omega)).le.trans (hamax 0 (by simp))
  refine ⟨t, fun m => htv ▸ hall m, fun m hm => ?_⟩
  rw [htv]
  rcases (hall m).lt_or_eq with h | h
  · exact h
  · exfalso
    by_cases hmN : m < N + 1
    · have : m ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hmN, h⟩
      exact absurd (S.le_max' m this) (not_le.2 hm)
    · have := hN m (by omega)
      rw [h] at this
      exact absurd (hamax 0 (by simp)) (not_le.2 this)

theorem constantCoeffStrictlyDominates_of_mul {ρ : ℝ≥0} {f g : PowerSeries K} (hf : WeightedCoeffTendsToZero v ρ f) (hg : WeightedCoeffTendsToZero v ρ g)
    (hfg : ConstantCoeffStrictlyDominates v ρ (f * g)) : ConstantCoeffStrictlyDominates v ρ f := by
  have h00 : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by simp [coeff_mul]
  have hf0 : coeff 0 f ≠ 0 := fun h => hfg.1 (by rw [h00, h, zero_mul])
  have hg0 : coeff 0 g ≠ 0 := fun h => hfg.1 (by rw [h00, h, mul_zero])
  obtain ⟨tf, hf1, hf2⟩ := exists_last_max_weightedValue hf hf0
  obtain ⟨tg, hg1, hg2⟩ := exists_last_max_weightedValue hg hg0
  suffices htf : tf = 0 by
    subst htf; exact ⟨hf0, fun m hm => hf2 m hm⟩
  by_contra htf
  have hFp : 0 < weightedValue v ρ f tf :=
    lt_of_lt_of_le (by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hf0)) (hf1 0)
  have hGp : 0 < weightedValue v ρ g tg :=
    lt_of_lt_of_le (by rw [weightedValue_zero_eq]; exact pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hg0)) (hg1 0)
  have hρ : ρ ≠ 0 := by
    intro h0
    have := hFp; simp [weightedValue, h0, zero_pow htf] at this
  have hmem : (tf, tg) ∈ Finset.HasAntidiagonal.antidiagonal (tf + tg) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have htop : weightedValue v ρ (f * g) (tf + tg) = weightedValue v ρ f tf * weightedValue v ρ g tg := by
    rw [weightedValue, coeff_mul]
    have hρm : 0 < ρ ^ (tf + tg) := pow_pos (pos_iff_ne_zero.2 hρ) _
    rw [v.map_sum_eq_of_lt hmem (fun p hp => ?_)]
    · exact valuation_coeff_mul_coeff_mul_pow ρ f g hmem
    · obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
      have hpne : p ≠ (tf, tg) := by simpa using hp2
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hp1
      rw [← mul_lt_mul_iff_left₀ hρm, valuation_coeff_mul_coeff_mul_pow ρ f g hp1, valuation_coeff_mul_coeff_mul_pow ρ f g hmem]
      rcases lt_trichotomy p.1 tf with h | h | h
      · have h2 : tg < p.2 := by omega
        calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ weightedValue v ρ f tf * weightedValue v ρ g p.2 :=
              mul_le_mul_of_nonneg_right (hf1 _) zero_le
          _ < weightedValue v ρ f tf * weightedValue v ρ g tg := mul_lt_mul_of_pos_left (hg2 _ h2) hFp
      · exfalso; apply hpne; ext <;> simp <;> omega
      · calc weightedValue v ρ f p.1 * weightedValue v ρ g p.2 ≤ weightedValue v ρ f p.1 * weightedValue v ρ g tg :=
              mul_le_mul_of_nonneg_left (hg1 _) zero_le
          _ < weightedValue v ρ f tf * weightedValue v ρ g tg := mul_lt_mul_of_pos_right (hf2 _ h) hGp
  have hlt := hfg.2 (tf + tg) (by omega)
  rw [htop, weightedValue_zero_eq, h00, map_mul, ← weightedValue_zero_eq ρ f, ← weightedValue_zero_eq ρ g] at hlt
  exact absurd (mul_le_mul (hf1 0) (hg1 0) zero_le zero_le) (not_le.2 hlt)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end StrictDominanceOfProduct

section WeightedCoeffBounded

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

variable (v) in
def WeightedCoeffBounded (ρ : ℝ≥0) (f : PowerSeries K) (B : ℝ≥0) : Prop := ∀ m, weightedValue v ρ f m ≤ B

theorem weightedCoeffBounded_mono {ρ : ℝ≥0} {f : PowerSeries K} {A B : ℝ≥0} (h : WeightedCoeffBounded v ρ f A) (hAB : A ≤ B) :
    WeightedCoeffBounded v ρ f B := fun m => (h m).trans hAB

theorem weightedCoeffBounded_zero (ρ B : ℝ≥0) : WeightedCoeffBounded v ρ (0 : PowerSeries K) B := fun m => by simp [weightedValue]

theorem weightedCoeffBounded_add {ρ : ℝ≥0} {f g : PowerSeries K} {B : ℝ≥0} (hf : WeightedCoeffBounded v ρ f B) (hg : WeightedCoeffBounded v ρ g B) :
    WeightedCoeffBounded v ρ (f + g) B := fun m => (weightedValue_add_le ρ f g m).trans (max_le (hf m) (hg m))

theorem weightedCoeffBounded_neg {ρ : ℝ≥0} {f : PowerSeries K} {B : ℝ≥0} (hf : WeightedCoeffBounded v ρ f B) : WeightedCoeffBounded v ρ (-f) B :=
  fun m => by simpa [weightedValue, v.map_neg] using hf m

theorem weightedCoeffBounded_mul {ρ : ℝ≥0} {f g : PowerSeries K} {A B : ℝ≥0} (hf : WeightedCoeffBounded v ρ f A) (hg : WeightedCoeffBounded v ρ g B) :
    WeightedCoeffBounded v ρ (f * g) (A * B) := fun m =>
  weightedValue_mul_le ρ f g m _ (fun p _ => mul_le_mul (hf _) (hg _) zero_le zero_le)

theorem weightedCoeffBounded_sum {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K) {B : ℝ≥0}
    (h : ∀ i ∈ s, WeightedCoeffBounded v ρ (f i) B) : WeightedCoeffBounded v ρ (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBounded_zero ρ B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffBounded_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightedCoeffBounded_prod {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K) (B : ι → ℝ≥0)
    (h : ∀ i ∈ s, WeightedCoeffBounded v ρ (f i) (B i)) : WeightedCoeffBounded v ρ (∏ i ∈ s, f i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m; simp only [Finset.prod_empty, weightedValue, coeff_one]
    split_ifs <;> simp_all
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact weightedCoeffBounded_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightedCoeffBounded_C {ρ : ℝ≥0} (a : K) : WeightedCoeffBounded v ρ (C a) (v a) := by
  intro m; simp only [weightedValue, coeff_C]; split_ifs with h <;> simp [h]

theorem weightedCoeffBounded_det {n : ℕ} {ρ : ℝ≥0} (M : Matrix (Fin n) (Fin n) (PowerSeries K)) (B : Fin n → ℝ≥0)
    (h : ∀ i j, WeightedCoeffBounded v ρ (M i j) (B i)) : WeightedCoeffBounded v ρ M.det (∏ i, B i) := by
  rw [Matrix.det_apply]
  refine weightedCoeffBounded_sum _ _ (fun σ _ => ?_)
  have hp : WeightedCoeffBounded v ρ (∏ i, M (σ i) i) (∏ i, B i) := by
    have := weightedCoeffBounded_prod Finset.univ (fun i => M (σ i) i) (fun i => B (σ i)) (fun i _ => h _ _)
    rwa [Equiv.prod_comp σ B] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact weightedCoeffBounded_neg hp

end

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

def SmallWithZeroConstantCoeff (v : Valuation K ℝ≥0) (ρ s : ℝ≥0) (f : PowerSeries K) : Prop := coeff 0 f = 0 ∧ WeightedCoeffBounded v ρ f s

theorem smallWithZeroConstantCoeff_add {ρ s : ℝ≥0} {f g : PowerSeries K} (hf : SmallWithZeroConstantCoeff v ρ s f) (hg : SmallWithZeroConstantCoeff v ρ s g) :
    SmallWithZeroConstantCoeff v ρ s (f + g) := ⟨by rw [map_add, hf.1, hg.1, add_zero], weightedCoeffBounded_add hf.2 hg.2⟩

theorem smallWithZeroConstantCoeff_mul {ρ s : ℝ≥0} {x e : PowerSeries K} (hx : WeightedCoeffBounded v ρ x 1) (he : SmallWithZeroConstantCoeff v ρ s e) :
    SmallWithZeroConstantCoeff v ρ s (x * e) := ⟨by simp [coeff_mul, he.1], by simpa using weightedCoeffBounded_mul hx he.2⟩

theorem smallWithZeroConstantCoeff_prod_add_sub_prod {ι : Type*} (t : Finset ι) {ρ s : ℝ≥0} (δ e : ι → PowerSeries K)
    (hδ : ∀ i ∈ t, WeightedCoeffBounded v ρ (δ i) 1) (hx : ∀ i ∈ t, WeightedCoeffBounded v ρ (δ i + e i) 1)
    (he : ∀ i ∈ t, SmallWithZeroConstantCoeff v ρ s (e i)) :
    SmallWithZeroConstantCoeff v ρ s (∏ i ∈ t, (δ i + e i) - ∏ i ∈ t, δ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self]; exact ⟨by simp, weightedCoeffBounded_zero ρ s⟩
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => hδ i (by simp [hi])) (fun i hi => hx i (by simp [hi]))
      (fun i hi => he i (by simp [hi]))
    have h2 : WeightedCoeffBounded v ρ (∏ i ∈ t, δ i) 1 := by
      simpa using weightedCoeffBounded_prod t δ (fun _ => 1) (fun i hi => hδ i (by simp [hi]))
    have := smallWithZeroConstantCoeff_add (smallWithZeroConstantCoeff_mul (hx a (by simp)) h1) (smallWithZeroConstantCoeff_mul h2 (he a (by simp)))
    convert this using 1; ring

theorem smallWithZeroConstantCoeff_det_one_add_sub_one {n : ℕ} {ρ s : ℝ≥0} (hs : s ≤ 1) (E : Matrix (Fin n) (Fin n) (PowerSeries K))
    (hE : ∀ i j, SmallWithZeroConstantCoeff v ρ s (E i j)) : SmallWithZeroConstantCoeff v ρ s ((1 + E).det - 1) := by
  classical
  have hδ : ∀ i j : Fin n, WeightedCoeffBounded v ρ ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) i j) 1 := by
    intro i j m
    simp only [Matrix.one_apply]
    split_ifs
    · simp only [weightedValue, coeff_one]; split_ifs <;> simp_all
    · simp [weightedValue]
  have hx : ∀ i j : Fin n, WeightedCoeffBounded v ρ ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) i j + E i j) 1 := by
    intro i j m
    exact (weightedValue_add_le ρ _ _ m).trans (max_le (hδ i j m) ((hE i j).2 m |>.trans hs))
  have hsum : (1 + E).det - 1 = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
      (∏ i, ((1 : Matrix (Fin n) (Fin n) (PowerSeries K)) (σ i) i + E (σ i) i) -
        ∏ i, (1 : Matrix (Fin n) (Fin n) (PowerSeries K)) (σ i) i) := by
    rw [Matrix.det_apply]
    simp only [smul_sub, Finset.sum_sub_distrib, Matrix.add_apply]
    congr 1
    rw [← Matrix.det_apply, Matrix.det_one]
  rw [hsum]
  have hz : ∀ f : PowerSeries K, SmallWithZeroConstantCoeff v ρ s f → ∀ σ : Equiv.Perm (Fin n),
      SmallWithZeroConstantCoeff v ρ s (Equiv.Perm.sign σ • f) := by
    intro f hf σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact hf
    · rw [h, Units.neg_smul, one_smul]; exact ⟨by rw [map_neg, hf.1, neg_zero], weightedCoeffBounded_neg hf.2⟩
  have hsumI : ∀ (t : Finset (Equiv.Perm (Fin n))) (F : Equiv.Perm (Fin n) → PowerSeries K),
      (∀ σ ∈ t, SmallWithZeroConstantCoeff v ρ s (F σ)) → SmallWithZeroConstantCoeff v ρ s (∑ σ ∈ t, F σ) := by
    intro t F hF
    induction t using Finset.induction_on with
    | empty => exact ⟨by simp, weightedCoeffBounded_zero ρ s⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact smallWithZeroConstantCoeff_add (hF a (by simp)) (ih (fun σ hσ => hF σ (by simp [hσ])))
  exact hsumI _ _ (fun σ _ => hz _ (smallWithZeroConstantCoeff_prod_add_sub_prod Finset.univ _ _ (fun i _ => hδ _ _)
    (fun i _ => hx _ _) (fun i _ => hE _ _)) σ)

theorem constantCoeffStrictlyDominates_of_smallWithZeroConstantCoeff {ρ s : ℝ≥0} (hs : s < 1) {f : PowerSeries K} (hf : SmallWithZeroConstantCoeff v ρ s (f - 1)) :
    ConstantCoeffStrictlyDominates v ρ f := by
  have h0 : coeff 0 f = 1 := by
    have := hf.1; rw [map_sub, coeff_one, if_pos rfl, sub_eq_zero] at this; exact this
  refine ⟨by rw [h0]; exact one_ne_zero, fun m hm => ?_⟩
  rw [weightedValue_zero_eq, h0, map_one]
  have := hf.2 m
  have hc : coeff m (f - 1) = coeff m f := by simp [coeff_one, hm.ne']
  rw [weightedValue, hc] at this
  exact this.trans_lt hs

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end WeightedCoeffBounded

section AlternatingTaylorSum

open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def alternatingTaylorSum (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk (fun N => ∑ l ∈ Finset.range (N + 1), (-1) ^ l * coeff (N - l) (θ (coeff l F)))

noncomputable def alternatingTaylorSumTrunc (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) (M : ℕ) : PowerSeries K :=
  ∑ l ∈ Finset.range (M + 1), (-X) ^ l * θ (coeff l F)

theorem coeff_neg_X_pow_mul (l N : ℕ) (f : PowerSeries K) :
    coeff N ((-X) ^ l * f) = if l ≤ N then (-1) ^ l * coeff (N - l) f else 0 := by
  rw [neg_pow, mul_assoc, show ((-1 : PowerSeries K)) ^ l = C ((-1) ^ l) by simp, coeff_C_mul,
    coeff_X_pow_mul']
  split_ifs <;> simp

theorem coeff_alternatingTaylorSum_eq_trunc (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) {N M : ℕ} (h : N ≤ M) :
    coeff N (alternatingTaylorSum θ F) = coeff N (alternatingTaylorSumTrunc θ F M) := by
  simp only [alternatingTaylorSum, coeff_mk, alternatingTaylorSumTrunc, map_sum, coeff_neg_X_pow_mul]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_succ h))]
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
  · intro l _ hl
    rw [if_neg]; simpa using hl

theorem coeff_mul_congr_left {f f' g : PowerSeries K} {N : ℕ} (h : ∀ a ≤ N, coeff a f = coeff a f') :
    coeff N (f * g) = coeff N (f' * g) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [h p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem taylorDerivative_neg_one_pow_mul (j : Fin n) (l : ℕ) (x : K) : taylorDerivative T j ((-1) ^ l * x) = (-1) ^ l * taylorDerivative T j x := by
  have h : ((-1 : K) ^ l * x) = ((-1 : k) ^ l) • x := by simp [Algebra.smul_def]
  rw [h, map_smul]; simp [Algebra.smul_def]

theorem coeffwiseDerivative_neg_X_pow_mul (j : Fin n) (l : ℕ) (f : PowerSeries K) :
    coeffwiseDerivative T j ((-X) ^ l * f) = (-X) ^ l * coeffwiseDerivative T j f := by
  ext N
  rw [coeff_coeffwiseDerivative, coeff_neg_X_pow_mul, coeff_neg_X_pow_mul, coeff_coeffwiseDerivative]
  split_ifs
  · exact taylorDerivative_neg_one_pow_mul j l _
  · simp

theorem coeffwiseDerivative_sum {ι : Type*} (s : Finset ι) (j : Fin n) (f : ι → PowerSeries K) :
    coeffwiseDerivative T j (∑ i ∈ s, f i) = ∑ i ∈ s, coeffwiseDerivative T j (f i) := by
  ext N; simp [coeff_coeffwiseDerivative, map_sum]

theorem coeffwiseDerivative_alternatingTaylorSum (θ : K →ₐ[k] PowerSeries K) (J : Matrix (Fin n) (Fin n) (PowerSeries K)) (j : Fin n)
    (hch : ∀ g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorDerivative T i g) * J i j) (F : PowerSeries K) :
    coeffwiseDerivative T j (alternatingTaylorSum θ F) = ∑ i, alternatingTaylorSum θ (coeffwiseDerivative T i F) * J i j := by
  ext N
  rw [coeff_coeffwiseDerivative, coeff_alternatingTaylorSum_eq_trunc θ F le_rfl, ← coeff_coeffwiseDerivative, alternatingTaylorSumTrunc, coeffwiseDerivative_sum]
  simp only [coeffwiseDerivative_neg_X_pow_mul, hch, Finset.mul_sum]
  rw [Finset.sum_comm, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∑ l ∈ Finset.range (N + 1), (-X) ^ l * (θ (taylorDerivative T i (coeff l F)) * J i j) =
      alternatingTaylorSumTrunc θ (coeffwiseDerivative T i F) N * J i j := by
    rw [alternatingTaylorSumTrunc, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [coeff_coeffwiseDerivative, mul_assoc]
  rw [this]
  exact coeff_mul_congr_left (fun a ha => (coeff_alternatingTaylorSum_eq_trunc θ _ ha).symm)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem coeff_alternatingTaylorSum (θ : K →ₐ[k] PowerSeries K) (F : PowerSeries K) (N : ℕ) :
    coeff N (alternatingTaylorSum θ F) = ∑ l ∈ Finset.range (N + 1), (-1) ^ l * coeff (N - l) (θ (coeff l F)) := by
  simp [alternatingTaylorSum]

theorem sum_range_neg_one_pow_mul_choose (N : ℕ) (hN : 0 < N) :
    ∑ l ∈ Finset.range (N + 1), (-1 : K) ^ l * (N.choose l : K) = 0 := by
  have h := add_pow (-1 : K) 1 N
  simp only [one_pow, mul_one, neg_add_cancel, zero_pow hN.ne'] at h
  rw [h]

theorem smallWithZeroConstantCoeff_alternatingTaylorSum_sub_C (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeff 0 (θ g) = g) (Λ c0 : ℝ≥0)
    (hgrp : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g) (g : K) :
    SmallWithZeroConstantCoeff v Λ (c0 * v g) (alternatingTaylorSum θ (θ g) - C g) := by
  have h00 : coeff 0 (alternatingTaylorSum θ (θ g)) = g := by
    rw [coeff_alternatingTaylorSum]; simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, Nat.sub_zero]
    rw [hconst, hconst]
  have hC0 : coeff 0 (C g) = g := by simp
  refine ⟨by rw [map_sub, h00, hC0, sub_self], fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; rw [weightedValue, map_sub, h00, hC0, sub_self]; simp
  have hCN : coeff N (C g) = 0 := by simp [coeff_C, hN.ne']
  rw [weightedValue, map_sub, hCN, sub_zero, coeff_alternatingTaylorSum]
  have hrw : ∑ l ∈ Finset.range (N + 1), (-1 : K) ^ l * coeff (N - l) (θ (coeff l (θ g))) =
      ∑ l ∈ Finset.range (N + 1), (-1) ^ l * (coeff (N - l) (θ (coeff l (θ g))) -
        ((N - l + l).choose l : K) * coeff (N - l + l) (θ g)) := by
    have h2 : ∑ l ∈ Finset.range (N + 1), (-1 : K) ^ l * (((N - l + l).choose l : K) *
        coeff (N - l + l) (θ g)) = 0 := by
      have : ∀ l ∈ Finset.range (N + 1), (-1 : K) ^ l * (((N - l + l).choose l : K) *
          coeff (N - l + l) (θ g)) = ((-1) ^ l * (N.choose l : K)) * coeff N (θ g) := by
        intro l hl
        have : N - l + l = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
        rw [this]; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_range_neg_one_pow_mul_choose N hN, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero]
  rw [hrw]
  refine valuation_sum_mul_le _ _ _ _ (fun l hl => ?_)
  have hlN : N - l + l = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  rw [map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  have := hgrp g l (N - l)
  rw [hlN] at this ⊢
  exact this

theorem weightedCoeffTendsToZero_alternatingTaylorSum (θ : K →ₐ[k] PowerSeries K) (Λ : ℝ≥0) (F : PowerSeries K)
    (hF : ∀ l, WeightedCoeffTendsToZero v Λ (θ (coeff l F))) (β : ℕ → ℝ≥0)
    (hβ : ∀ l m, weightedValue v Λ (θ (coeff l F)) m ≤ β l)
    (hβ0 : ∀ ε : ℝ≥0, 0 < ε → ∃ L, ∀ l, L ≤ l → β l * Λ ^ l < ε) : WeightedCoeffTendsToZero v Λ (alternatingTaylorSum θ F) := by
  intro ε hε
  obtain ⟨L, hL⟩ := hβ0 ε hε
  set P : ℝ≥0 := (max 1 Λ) ^ L
  have hP : 0 < P := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hN := fun l => hF l (ε / P) (div_pos hε hP)
  choose Nf hNf using hN
  refine ⟨L + (Finset.range L).sup Nf, fun m hm => ?_⟩
  rw [weightedValue, coeff_alternatingTaylorSum]
  refine valuation_sum_mul_lt _ _ _ _ hε (fun l hl => ?_)
  have hlm : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have hsplit : v ((-1 : K) ^ l * coeff (m - l) (θ (coeff l F))) * Λ ^ m =
      weightedValue v Λ (θ (coeff l F)) (m - l) * Λ ^ l := by
    rw [map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul, weightedValue, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hlm]
  rw [hsplit]
  by_cases hlL : L ≤ l
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hβ l _) zero_le) (hL l hlL)
  · have hl' : l ∈ Finset.range L := Finset.mem_range.2 (not_le.1 hlL)
    have hNl : Nf l ≤ m - l := by
      have := Finset.le_sup (f := Nf) hl'; omega
    have h1 := hNf l (m - l) hNl
    have h2 : Λ ^ l ≤ P := by
      calc Λ ^ l ≤ (max 1 Λ) ^ l := pow_le_pow_left₀ zero_le (le_max_right _ _) l
        _ ≤ (max 1 Λ) ^ L := pow_le_pow_right₀ (le_max_left _ _) (not_le.1 hlL).le
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ Λ ^ l) with h0 | h0
    · rw [← h0, mul_zero]; exact hε
    calc weightedValue v Λ (θ (coeff l F)) (m - l) * Λ ^ l < ε / P * Λ ^ l := mul_lt_mul_of_pos_right h1 h0
      _ ≤ ε / P * P := mul_le_mul_of_nonneg_left h2 zero_le
      _ = ε := div_mul_cancel₀ _ hP.ne'

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

end AlternatingTaylorSum
