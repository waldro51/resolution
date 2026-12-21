module

public import Desingularization.LogResolution.UniformizationStates.ArcSeriesEvaluation
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

section ArcFamilyCoeff

open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem coeff_map_eq_familyCoeff (η : K →ₐ[k] P) (θ : K →ₐ[k] PowerSeries K) (g : K) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.map (η : K →+* P) (θ g)) = η (familyCoeff θ m g) := by
  rw [PowerSeries.coeff_map]; rfl

theorem arcPoint_eq_eval (φ : K →ₐ[k] PowerSeries P) (b : P) (g : K) : arcPoint φ b g = eval (φ g) b := rfl

variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

theorem isGaussBoundedBy_map_of_isConvergentArc (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc' : c' ≤ 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g) (g : K) :
    IsGaussBoundedBy Λ (PowerSeries.map (η : K →+* P) (θ g)) (v g) := by
  intro m
  rw [coeff_map_eq_familyCoeff]
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg harc.pos.le m
  have h1 := isGaussBoundedBy_of_isConvergentArc v η φ Λ hη harc g m
  calc ‖η (familyCoeff θ m g)‖ * Λ ^ m
      ≤ max ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ ‖PowerSeries.coeff m (φ g)‖ * Λ ^ m := by
        apply mul_le_mul_of_nonneg_right _ hΛm
        simpa using IsUltrametricDist.norm_add_le_max
          (η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)) (PowerSeries.coeff m (φ g))
    _ = max (‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m)
          (‖PowerSeries.coeff m (φ g)‖ * Λ ^ m) := max_mul_of_nonneg _ _ hΛm
    _ ≤ v g := max_le ((hkey g m).trans (mul_le_of_le_one_left (by positivity) hc')) h1

theorem familyCoeff_mul_pow_lt_of_pos (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc' : c' < 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g) (g : K)
    (hg : g ≠ 0) (m : ℕ) (hm : 0 < m) : (v (familyCoeff θ m g) : ℝ) * Λ ^ m < v g := by
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg harc.pos.le m
  have hvg : 0 < (v g : ℝ) := by
    rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hg
  have h1 := harc.coeff_mul_pow_degree_lt g hg m hm
  rw [hη] at h1
  rw [← hη]
  calc ‖η (familyCoeff θ m g)‖ * Λ ^ m
      ≤ max ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ ‖PowerSeries.coeff m (φ g)‖ * Λ ^ m := by
        apply mul_le_mul_of_nonneg_right _ hΛm
        simpa using IsUltrametricDist.norm_add_le_max
          (η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)) (PowerSeries.coeff m (φ g))
    _ = max (‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m)
          (‖PowerSeries.coeff m (φ g)‖ * Λ ^ m) := max_mul_of_nonneg _ _ hΛm
    _ < v g := max_lt ((hkey g m).trans_lt (by nlinarith)) h1

theorem norm_eval_map_sub_arcPoint_le [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc' : 0 ≤ c')
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g))) (g : K) {b : P} (hb : ‖b‖ ≤ Λ) :
    ‖eval (PowerSeries.map (η : K →+* P) (θ g)) b - arcPoint φ b g‖ ≤ c' * v g := by
  have hΛ := harc.pos.le
  rw [arcPoint_eq_eval, ← eval_sub hΛ (hnull g) (weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc g) hb]
  refine norm_eval_le hΛ (by positivity) (fun m => ?_) hb
  rw [map_sub, coeff_map_eq_familyCoeff]
  exact hkey g m

theorem exists_valuation_le_familyCoeff_mul_pow_of_isNonNullArc [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc0 : 0 ≤ c')
    (hc1 : c' < 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnn : IsNonNullArc η φ Λ) (Λ₁ : ℝ) (hΛ₁ : Λ < Λ₁) :
    ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ (v g : ℝ) ≤ v (familyCoeff θ m g) * Λ₁ ^ m := by
  by_contra hcon
  push Not at hcon
  have hΛ := harc.pos
  have hΛ₁0 : 0 < Λ₁ := hΛ.trans hΛ₁
  set r := Λ / Λ₁ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hΛ₁0).2 hΛ₁
  have hΛr : Λ = Λ₁ * r := by rw [hr]; field_simp
  obtain ⟨b, hb, hnear⟩ := hnn
  apply hnear
  refine ⟨max r c', max_lt hr1 hc1, fun h => ?_⟩
  show ‖arcPoint φ b h - η h‖ ≤ max r c' * ‖η h‖
  rw [hη, arcPoint_eq_eval, ← eval_C (η h) b, ← eval_sub hΛ.le (weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc h) (weightedCoeffTendstoZero_C _) hb]
  have hmx : 0 ≤ max r c' := le_max_of_le_right hc0
  refine norm_eval_le hΛ.le (by positivity) (fun m => ?_) hb
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg hΛ.le m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [map_sub, PowerSeries.coeff_C, if_pos rfl, harc.const, sub_self, norm_zero, zero_mul]
    positivity
  rw [map_sub, PowerSeries.coeff_C, if_neg hm.ne', sub_zero]
  have h2 : ‖η (familyCoeff θ m h)‖ * Λ ^ m ≤ r * v h := by
    by_cases h0 : h = 0
    · simp [h0, familyCoeff]
    rw [hη, hΛr, mul_pow]
    have h3 := hcon h h0 m hm
    calc (v (familyCoeff θ m h) : ℝ) * (Λ₁ ^ m * r ^ m) = (v (familyCoeff θ m h) * Λ₁ ^ m) * r ^ m := by ring
      _ ≤ v h * r := mul_le_mul h3.le (pow_le_of_le_one hr0 hr1.le hm.ne') (by positivity)
          (by positivity)
      _ = r * v h := by ring
  calc ‖PowerSeries.coeff m (φ h)‖ * Λ ^ m
      ≤ max ‖PowerSeries.coeff m (φ h) - η (familyCoeff θ m h)‖ ‖η (familyCoeff θ m h)‖ * Λ ^ m := by
        apply mul_le_mul_of_nonneg_right _ hΛm
        simpa using IsUltrametricDist.norm_add_le_max
          (PowerSeries.coeff m (φ h) - η (familyCoeff θ m h)) (η (familyCoeff θ m h))
    _ = max (‖PowerSeries.coeff m (φ h) - η (familyCoeff θ m h)‖ * Λ ^ m) (‖η (familyCoeff θ m h)‖ * Λ ^ m) :=
        max_mul_of_nonneg _ _ hΛm
    _ ≤ max r c' * v h := by
        apply max_le
        · rw [norm_sub_rev]
          exact (hkey h m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end ArcFamilyCoeff

section ArcFamilyCoeffSum

open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem summable_of_norm_le_weightedCoeff [CompleteSpace P] {Λ : ℝ} {F : PowerSeries P} (hF : WeightedCoeffTendstoZero Λ F)
    (f : ℕ → P) (hf : ∀ l, ‖f l‖ ≤ ‖PowerSeries.coeff l F‖ * Λ ^ l) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right]
  exact ((hf m).trans (hN m hm)).trans_lt (half_lt_self hε)

theorem norm_add_add_add_le {a b c d : P} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B)
    (hd : ‖d‖ ≤ B) : ‖a + b + c + d‖ ≤ B := by
  have h := fun x y : P => IsUltrametricDist.norm_add_le_max x y
  have hab : ‖a + b‖ ≤ B := (h _ _).trans (max_le ha hb)
  have habc : ‖a + b + c‖ ≤ B := (h _ _).trans (max_le hab hc)
  exact (h _ _).trans (max_le habc hd)

end

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

theorem norm_tsum_eval_familyCoeff_sub_eval_add_le [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc0 : 0 ≤ c')
    (hc1 : c' ≤ 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (b b'' : P) (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) (σ : P ≃ₐ[k] P) (hiso : ∀ x, ‖σ x‖ = ‖x‖)
    (hσ : ∀ h, σ (η h) = arcPoint φ b h) (cN : ℝ)
    (hD : Desingularization.NonarchimedeanAnalysis.DistLE (arcPoint φ (b + b'')) (fun h => σ (arcPoint φ (σ.symm b'') h)) cN) (h : K) :
    ‖(∑' l, eval (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h))) b * b'' ^ l) -
        eval (PowerSeries.map (η : K →+* P) (θ h)) (b + b'')‖ ≤ max c' (max cN 0) * v h := by
  have hΛ := harc.pos.le
  set χ : K → PowerSeries P := fun y => PowerSeries.map (η : K →+* P) (θ y) with hχ
  set B := max c' (max cN 0) * (v h : ℝ)
  have hvh : 0 ≤ (v h : ℝ) := by positivity
  have hcB : c' * v h ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) hvh
  have hxl : ∀ l, (v (familyCoeff θ l h) : ℝ) * Λ ^ l = ‖PowerSeries.coeff l (χ h)‖ * Λ ^ l := fun l => by
    rw [hχ, coeff_map_eq_familyCoeff, hη]
  have hxl' : ∀ l, (v (familyCoeff θ l h) : ℝ) * Λ ^ l ≤ v h := fun l => by
    rw [hxl]; exact isGaussBoundedBy_map_of_isConvergentArc v η φ Λ θ c' hη harc hc1 hkey h l
  have hb''l : ∀ l, ‖b'' ^ l‖ ≤ Λ ^ l := fun l => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb'' l
  have hs1 : Summable fun l => eval (χ (familyCoeff θ l h)) b * b'' ^ l := by
    refine summable_of_norm_le_weightedCoeff (hnull h) _ (fun l => ?_)
    rw [norm_mul, ← hxl]
    exact mul_le_mul (norm_eval_le hΛ (by positivity) (isGaussBoundedBy_map_of_isConvergentArc v η φ Λ θ c' hη harc hc1 hkey _) hb)
      (hb''l l) (norm_nonneg _) (by positivity)
  have hs2 : Summable fun l => σ (η (familyCoeff θ l h)) * b'' ^ l := by
    refine summable_of_norm_le_weightedCoeff (hnull h) _ (fun l => ?_)
    rw [norm_mul, hiso, coeff_map_eq_familyCoeff]
    exact mul_le_mul_of_nonneg_left (hb''l l) (norm_nonneg _)
  set bt := σ.symm b''
  have hbt : ‖bt‖ ≤ Λ := by
    have := hiso bt; rw [show σ bt = b'' from σ.apply_symm_apply b''] at this; rw [← this]; exact hb''
  have hcont : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hiso).continuous
  have hT1 : ∑' l, σ (η (familyCoeff θ l h)) * b'' ^ l = σ (eval (χ h) bt) := by
    have h1 := ((summable_coeff_mul_pow hΛ (hnull h) hbt).hasSum).map σ hcont
    refine HasSum.tsum_eq ?_
    convert h1 using 1
    · ext l
      simp only [Function.comp_apply, map_mul, map_pow, coeff_map_eq_familyCoeff, bt, AlgEquiv.apply_symm_apply]
    · rfl
  have hbb : ‖b + b''‖ ≤ Λ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb hb'')
  have e : (∑' l, eval (χ (familyCoeff θ l h)) b * b'' ^ l) - eval (χ h) (b + b'') =
      ((∑' l, eval (χ (familyCoeff θ l h)) b * b'' ^ l) - ∑' l, σ (η (familyCoeff θ l h)) * b'' ^ l) +
      (σ (eval (χ h) bt) - σ (arcPoint φ bt h)) + (σ (arcPoint φ bt h) - arcPoint φ (b + b'') h) +
      (arcPoint φ (b + b'') h - eval (χ h) (b + b'')) := by rw [hT1]; ring
  rw [e]
  apply norm_add_add_add_le
  · rw [← hs1.tsum_sub hs2]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun l => ?_)
    rw [← sub_mul, norm_mul, hσ]
    refine le_trans ?_ hcB
    calc ‖eval (χ (familyCoeff θ l h)) b - arcPoint φ b (familyCoeff θ l h)‖ * ‖b'' ^ l‖
        ≤ (c' * v (familyCoeff θ l h)) * Λ ^ l :=
          mul_le_mul (norm_eval_map_sub_arcPoint_le v η φ Λ θ c' hη harc hc0 hkey hnull _ hb) (hb''l l)
            (norm_nonneg _) (by positivity)
      _ = c' * (v (familyCoeff θ l h) * Λ ^ l) := by ring
      _ ≤ c' * v h := mul_le_mul_of_nonneg_left (hxl' l) hc0
  · rw [← map_sub, hiso]
    exact (norm_eval_map_sub_arcPoint_le v η φ Λ θ c' hη harc hc0 hkey hnull h hbt).trans hcB
  · refine (hD h).trans ?_
    have h1 : ‖arcPoint φ (b + b'') h‖ ≤ v h :=
      norm_eval_le hΛ (by positivity) (isGaussBoundedBy_of_isConvergentArc v η φ Λ hη harc h) hbb
    calc cN * ‖arcPoint φ (b + b'') h‖ ≤ max cN 0 * ‖arcPoint φ (b + b'') h‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max cN 0 * v h := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) hvh
  · rw [norm_sub_rev]
    exact (norm_eval_map_sub_arcPoint_le v η φ Λ θ c' hη harc hc0 hkey hnull h hbb).trans hcB

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end ArcFamilyCoeffSum

section DoubleSeries

open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

noncomputable def iteratedDoubleSeriesTerm (h : K) (b b'' : P) (p : ℕ × ℕ) : P :=
  η (familyCoeff θ p.1 (familyCoeff θ p.2 h)) * b ^ p.1 * b'' ^ p.2

noncomputable def binomialDoubleSeriesTerm (h : K) (b b'' : P) (p : ℕ × ℕ) : P :=
  ((p.1 + p.2).choose p.2 : P) * η (familyCoeff θ (p.1 + p.2) h) * b ^ p.1 * b'' ^ p.2

theorem summable_iteratedDoubleSeriesTerm [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc1 : c' ≤ 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) : Summable (iteratedDoubleSeriesTerm η θ h b b'') := by
  classical
  have hΛ := harc.pos
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
  obtain ⟨L, hL⟩ := hnull h (ε / 2) (half_pos hε)
  have hM : ∀ l, ∃ M, ∀ m, M ≤ m →
      ‖PowerSeries.coeff m (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h)))‖ * Λ ^ m ≤
        ε / 2 / (Λ ^ l + 1) := fun l => hnull _ _ (by positivity)
  choose M hM using hM
  refine (((Finset.range L).biUnion fun l => (Finset.range (M l)) ×ˢ {l}).finite_toSet).subset ?_
  rintro ⟨m, l⟩ hp
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hp
  have hnorm : ‖iteratedDoubleSeriesTerm η θ h b b'' (m, l)‖ ≤
      ‖PowerSeries.coeff m (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h)))‖ * Λ ^ m * Λ ^ l := by
    rw [iteratedDoubleSeriesTerm, norm_mul, norm_mul, norm_pow, norm_pow, coeff_map_eq_familyCoeff]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb m)
      (norm_nonneg _)) (pow_le_pow_left₀ (norm_nonneg _) hb'' l) (by positivity) (by positivity)
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Set.mem_Iio, Finset.coe_product,
    Finset.coe_singleton, Set.mem_prod, Set.mem_singleton_iff, exists_prop]
  by_contra hcon
  push Not at hcon
  by_cases hlL : L ≤ l
  · have h1 := isGaussBoundedBy_map_of_isConvergentArc v η φ Λ θ c' hη harc hc1 hkey (familyCoeff θ l h) m
    have h2 := hL l hlL
    rw [coeff_map_eq_familyCoeff, hη] at h2
    have : ‖iteratedDoubleSeriesTerm η θ h b b'' (m, l)‖ ≤ ε / 2 := by
      refine hnorm.trans ?_
      calc _ ≤ (v (familyCoeff θ l h) : ℝ) * Λ ^ l :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ ε / 2 := h2
    linarith
  · push Not at hlL
    have hmM : M l ≤ m := by
      by_contra hmM; push Not at hmM; exact absurd rfl (hcon l hlL hmM)
    have h3 := hM l m hmM
    have hpos : 0 < Λ ^ l + 1 := by positivity
    have : ‖iteratedDoubleSeriesTerm η θ h b b'' (m, l)‖ ≤ ε / 2 := by
      refine hnorm.trans ?_
      calc _ ≤ ε / 2 / (Λ ^ l + 1) * Λ ^ l := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ ε / 2 / (Λ ^ l + 1) * (Λ ^ l + 1) := mul_le_mul_of_nonneg_left (by linarith)
            (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ hpos.ne'
    linarith

theorem summable_binomialDoubleSeriesTerm [CompleteSpace P] (hΛ : 0 ≤ Λ) (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) : Summable (binomialDoubleSeriesTerm η θ h b b'') := by
  classical
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine Metric.tendsto_nhds.2 fun ε hε => Filter.eventually_cofinite.2 ?_
  obtain ⟨L, hL⟩ := hnull h (ε / 2) (half_pos hε)
  refine ((Finset.range L ×ˢ Finset.range L).finite_toSet).subset ?_
  rintro ⟨m, l⟩ hp
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hp
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  by_contra hcon
  have hml : L ≤ m + l := by omega
  have h2 := hL (m + l) hml
  rw [coeff_map_eq_familyCoeff] at h2
  have : ‖binomialDoubleSeriesTerm η θ h b b'' (m, l)‖ ≤ ε / 2 := by
    rw [binomialDoubleSeriesTerm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    refine le_trans ?_ h2
    rw [pow_add]
    have hc := IsUltrametricDist.norm_natCast_le_one P ((m + l).choose l)
    calc ‖((m + l).choose l : P)‖ * ‖η (familyCoeff θ (m + l) h)‖ * ‖b‖ ^ m * ‖b''‖ ^ l
        ≤ 1 * ‖η (familyCoeff θ (m + l) h)‖ * Λ ^ m * Λ ^ l := by
          have h1 : 0 ≤ Λ ^ m := pow_nonneg hΛ m
          have h2 : 0 ≤ Λ ^ l := pow_nonneg hΛ l
          gcongr
      _ = _ := by ring
  linarith

theorem tsum_iteratedDoubleSeriesTerm [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc1 : c' ≤ 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) :
    ∑' p, iteratedDoubleSeriesTerm η θ h b b'' p =
      ∑' l, eval (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h))) b * b'' ^ l := by
  have hs := summable_iteratedDoubleSeriesTerm v η φ Λ θ c' hη harc hc1 hkey hnull h hb hb''
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  show ∑' p, (iteratedDoubleSeriesTerm η θ h b b'' ∘ Equiv.prodComm ℕ ℕ) p = _
  rw [((Equiv.prodComm ℕ ℕ).summable_iff.2 hs).tsum_prod' (fun l => ?_)]
  · congr 1; ext l
    rw [eval, ← tsum_mul_right]
    refine tsum_congr (fun m => ?_)
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, iteratedDoubleSeriesTerm, coeff_map_eq_familyCoeff]
  · simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, iteratedDoubleSeriesTerm]
    refine ((summable_coeff_mul_pow harc.pos.le (hnull (familyCoeff θ l h)) hb).mul_right (b'' ^ l)).congr (fun m => ?_)
    rw [coeff_map_eq_familyCoeff]

theorem tsum_binomialDoubleSeriesTerm [CompleteSpace P] (hΛ : 0 ≤ Λ) (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (h : K) {b b'' : P} (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) :
    ∑' p, binomialDoubleSeriesTerm η θ h b b'' p = eval (PowerSeries.map (η : K →+* P) (θ h)) (b + b'') := by
  have hs := summable_binomialDoubleSeriesTerm η Λ θ hΛ hnull h hb hb''
  rw [eval]
  have e : ∀ n, PowerSeries.coeff n (PowerSeries.map (η : K →+* P) (θ h)) * (b + b'') ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, binomialDoubleSeriesTerm η θ h b b'' p := by
    intro n
    rw [coeff_map_eq_familyCoeff, (Commute.all b b'').add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [binomialDoubleSeriesTerm, hp, nsmul_eq_mul, ← hp, Nat.choose_symm_add]
    ring
  simp_rw [e]
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (binomialDoubleSeriesTerm η θ h b b'')]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hs).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end DoubleSeries

section ArcGroupLaw

open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

theorem le_of_forall_pos_le_max {A B : ℝ} (hB : 0 ≤ B) (h : ∀ ε : ℝ, 0 < ε → A ≤ max B ε) : A ≤ B := by
  refine le_of_not_gt fun hAB => ?_
  have := h ((A + B) / 2) (by linarith)
  rcases le_max_iff.1 this with h1 | h1 <;> linarith

theorem exists_familyCoeff_comp_sub_choose_le_of_arcGroupLawAt [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc0 : 0 ≤ c')
    (hc1 : c' < 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g))) (hgrp : ArcGroupLawAt η φ Λ) :
    ∃ cG : ℝ, 0 ≤ cG ∧ cG < 1 ∧ ∀ h l m,
      ‖η (familyCoeff θ m (familyCoeff θ l h) - ((m + l).choose l : K) * familyCoeff θ (m + l) h)‖ * Λ ^ (m + l) ≤
        cG * v h := by
  obtain ⟨b, b'', σ, hGP, hiso, hσ, cN, hcN, hD⟩ := hgrp
  have hb : ‖b‖ ≤ Λ := hGP.1.le
  have hb'' : ‖b''‖ ≤ Λ := hGP.2.1.le
  have hΛ := harc.pos.le
  refine ⟨max c' (max cN 0), le_max_of_le_left hc0, max_lt hc1 (max_lt hcN one_pos),
    fun h l m => ?_⟩
  have hS := (summable_iteratedDoubleSeriesTerm v η φ Λ θ c' hη harc hc1.le hkey hnull h hb hb'').hasSum.sub
    (summable_binomialDoubleSeriesTerm η Λ θ hΛ hnull h hb hb'').hasSum
  rw [tsum_iteratedDoubleSeriesTerm v η φ Λ θ c' hη harc hc1.le hkey hnull h hb hb'',
    tsum_binomialDoubleSeriesTerm η Λ θ hΛ hnull h hb hb''] at hS
  have hc := norm_tsum_eval_familyCoeff_sub_eval_add_le v η φ Λ θ c' hη harc hc0 hc1.le hkey hnull b b'' hb hb'' σ hiso hσ cN hD h
  apply le_of_forall_pos_le_max (by positivity)
  intro ε hε
  have ht : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, (iteratedDoubleSeriesTerm η θ h b b'' p - binomialDoubleSeriesTerm η θ h b b'' p))
      atTop (nhds _) := hS
  have hmono : Tendsto (fun N => Finset.range N ×ˢ Finset.range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun a c hac => Finset.product_subset_product (Finset.range_mono hac) (Finset.range_mono hac))
      (fun x => ⟨max x.1 x.2 + 1, by simp only [Finset.mem_product, Finset.mem_range]; omega⟩)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((ht.comp hmono).eventually (Metric.ball_mem_nhds _ hε))
  set N := max N0 (m + l + 1)
  have hN := hN0 N (le_max_left _ _)
  simp only [Function.comp_apply, dist_eq_norm] at hN
  let arr : Fin N → Fin N → K := fun m' l' =>
    familyCoeff θ m' (familyCoeff θ l' h) - (((m' : ℕ) + l').choose l' : K) * familyCoeff θ ((m' : ℕ) + l') h
  have hG := hGP.2.2 N arr ⟨m, by omega⟩ ⟨l, by omega⟩
  have hsum : (∑ m' : Fin N, ∑ l' : Fin N, η (arr m' l') * b ^ (m' : ℕ) * b'' ^ (l' : ℕ)) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, (iteratedDoubleSeriesTerm η θ h b b'' p - binomialDoubleSeriesTerm η θ h b b'' p) := by
    rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range N, (iteratedDoubleSeriesTerm η θ h b b'' (i, j) - binomialDoubleSeriesTerm η θ h b b'' (i, j)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun j => iteratedDoubleSeriesTerm η θ h b b'' (i, j) - binomialDoubleSeriesTerm η θ h b b'' (i, j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [arr, map_sub, map_mul, map_natCast, iteratedDoubleSeriesTerm, binomialDoubleSeriesTerm]
    ring
  rw [hsum] at hG
  refine hG.trans ?_
  set F := ∑ p ∈ Finset.range N ×ˢ Finset.range N, (iteratedDoubleSeriesTerm η θ h b b'' p - binomialDoubleSeriesTerm η θ h b b'' p)
  have e : F = (F - ((∑' l, eval (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h))) b * b'' ^ l) -
      eval (PowerSeries.map (η : K →+* P) (θ h)) (b + b''))) +
      ((∑' l, eval (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h))) b * b'' ^ l) -
      eval (PowerSeries.map (η : K →+* P) (θ h)) (b + b'')) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [max_comm]
  exact max_le_max hc hN.le

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end ArcGroupLaw

section NearArcPolynomialAction

open scoped NNReal
open Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

theorem polyActOfNearArc {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hopb : ExistsOrthoPBasisOfThick k p) (htay : TaylorMapBound k p) : PolyActOfNearArc k := by
  intro K _ _ v hvff hthick P _ _ _ hbig η φ Λ hη harc hrows hnn hgrp
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hbig.sph
  obtain ⟨θ, c', hc0, hc1, hθ0, hkey, hnull, n, τ, hsep, hpoly⟩ :=
    exists_powerSeries_algHom_approx_arc hopb htay v hvff.2.1 hthick η φ Λ hη harc hrows
  obtain ⟨cG, hcG0, hcG1, hgr⟩ := exists_familyCoeff_comp_sub_choose_le_of_arcGroupLawAt v η φ Λ θ c' hη harc hc0 hc1 hkey hnull hgrp
  have hΛ := harc.pos
  set Λ' : ℝ≥0 := ⟨Λ, hΛ.le⟩ with hΛ'
  have hΛc : (Λ' : ℝ) = Λ := rfl
  refine ⟨θ, Λ', ⟨?_, hθ0, ?_, ?_, ?_⟩, ?_, n, τ, hsep, hpoly⟩
  · rw [← NNReal.coe_pos, hΛc]
    exact hΛ
  · intro g hg m hm
    rw [← NNReal.coe_lt_coe]
    push_cast
    rw [hΛc]
    exact familyCoeff_mul_pow_lt_of_pos v η φ Λ θ c' hη harc hc1 hkey g hg m hm
  · refine ⟨cG.toNNReal, Real.toNNReal_lt_one.2 hcG1, fun g l m => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hcG0, hΛc, ← hη]
    exact hgr g l m
  · intro Λ₁ hΛ₁
    have hΛ₁' : Λ < (Λ₁ : ℝ) := by
      rw [← hΛc]
      exact_mod_cast hΛ₁
    obtain ⟨g, hg, m, hm, hle⟩ := exists_valuation_le_familyCoeff_mul_pow_of_isNonNullArc v η φ Λ θ c' hη harc hc0 hc1 hkey hnn Λ₁ hΛ₁'
    exact ⟨g, hg, m, hm, by exact_mod_cast hle⟩
  · intro g
    rw [← NNReal.tendsto_coe]
    push_cast
    rw [hΛc, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hnull g (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    rw [coeff_map_eq_familyCoeff, hη] at h1
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith

end Desingularization.LogResolution.AlgClosedValuedFields

end NearArcPolynomialAction
