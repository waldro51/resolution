import Desingularization.Imports.LocalRings
import Desingularization.HahnEmbedding.ExtensionToClosure
import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies

section CoefficientSubring

open Set

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

section
variable {κ : Type*} [Field κ]

noncomputable def hahnMap {R : Type*} [CommRing R] (f : R →+* κ) : HahnSeries ℝ R →+* Desingularization.AbsorbingWords.RealHahnSeries κ where
  toFun x := (HahnSeries.map x f : HahnSeries ℝ κ)
  map_one' := by
    have := HahnSeries.map_C (Γ := ℝ) (1 : R) f
    rw [map_one, map_one, map_one] at this
    exact this
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) (f : R →ₙ+* κ)
  map_zero' := Desingularization.AbsorbingWords.RealHahnSeries.ext fun _ => map_zero f
  map_add' x y := HahnSeries.map_add (x := x) (y := y) (f : R →+ κ)

theorem hahnMap_coeff {R : Type*} [CommRing R] (f : R →+* κ) (x : HahnSeries ℝ R) (γ : ℝ) :
    (hahnMap f x).coeff γ = f (x.coeff γ) := rfl

noncomputable def coeffSubring (R : Subring κ) : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := (hahnMap R.subtype).range

theorem mem_coeffSubring {R : Subring κ} {x : Desingularization.AbsorbingWords.RealHahnSeries κ} : x ∈ coeffSubring R ↔ ∀ γ, x.coeff γ ∈ R := by
  constructor
  · rintro ⟨y, rfl⟩ γ
    exact (y.coeff γ).2
  · intro h
    refine ⟨⟨fun γ => ⟨x.coeff γ, h γ⟩, x.isPWO_support_coeff.mono fun γ hγ e => hγ (Subtype.ext e)⟩, ?_⟩
    exact Desingularization.AbsorbingWords.RealHahnSeries.ext fun γ => rfl

theorem hahnMap_subtype_injective (R : Subring κ) : Function.Injective (hahnMap R.subtype) := fun x y e =>
  HahnSeries.ext (funext fun γ => Subtype.ext (congrArg (fun z : Desingularization.AbsorbingWords.RealHahnSeries κ => z.coeff γ) e))

noncomputable def coeffSubringEquiv (R : Subring κ) : HahnSeries ℝ R ≃+* coeffSubring R :=
  RingEquiv.ofBijective (hahnMap R.subtype).rangeRestrict
    ⟨fun x y e => hahnMap_subtype_injective R (congrArg Subtype.val e), (hahnMap R.subtype).rangeRestrict_surjective⟩

noncomputable def mapCoeffs (R : Subring κ) (φ : R →+* κ) : coeffSubring R →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (hahnMap φ).comp ((coeffSubringEquiv R).symm : coeffSubring R →+* HahnSeries ℝ R)

theorem mapCoeffs_coeff (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R) (γ : ℝ) :
    (mapCoeffs R φ x).coeff γ = φ ⟨(x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ := by
  have e : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) = hahnMap R.subtype ((coeffSubringEquiv R).symm x) :=
    (congrArg Subtype.val ((coeffSubringEquiv R).apply_symm_apply x)).symm
  change φ (((coeffSubringEquiv R).symm x).coeff γ) = _
  congr 1
  exact Subtype.ext (congrArg (fun z : Desingularization.AbsorbingWords.RealHahnSeries κ => z.coeff γ) e).symm

theorem isClosed_coeffSubring (R : Subring κ) : IsClosed (coeffSubring R : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) := by
  refine isClosed_of_closure_subset fun x hx => mem_coeffSubring.2 fun γ => ?_
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hx (Real.exp (-γ)) (Real.exp_pos _)
  rw [dist_eq_norm] at hd
  have := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_exp_neg_iff.1 hd γ le_rfl
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, sub_eq_zero] at this
  rw [this]
  exact mem_coeffSubring.1 hy γ

theorem norm_mapCoeffs_le (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R) : ‖mapCoeffs R φ x‖ ≤ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
  Desingularization.AbsorbingWords.RealHahnSeries.norm_le_norm_of_support_subset fun γ h => by
    rw [mapCoeffs_coeff]
    have : (⟨(x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ : R) = 0 := Subtype.ext h
    rw [this, map_zero]

theorem continuous_mapCoeffs (R : Subring κ) (φ : R →+* κ) : Continuous (mapCoeffs R φ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  exact norm_mapCoeffs_le R φ (a - b)

theorem mapCoeffs_eq_self (R : Subring κ) (φ : R →+* κ) (x : coeffSubring R)
    (h : ∀ γ, φ ⟨(x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ, mem_coeffSubring.1 x.2 γ⟩ = (x : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff γ) : mapCoeffs R φ x = x :=
  Desingularization.AbsorbingWords.RealHahnSeries.ext fun γ => by rw [mapCoeffs_coeff, h]

theorem single_mem_coeffSubring {R : Subring κ} (γ : ℝ) {c : κ} (hc : c ∈ R) : Desingularization.AbsorbingWords.RealHahnSeries.single γ c ∈ coeffSubring R :=
  mem_coeffSubring.2 fun δ => by
    by_cases h : δ = γ
    · subst h; rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_same]; exact hc
    · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_of_ne h]; exact R.zero_mem

theorem C_mem_coeffSubring {R : Subring κ} {c : κ} (hc : c ∈ R) : Desingularization.AbsorbingWords.RealHahnSeries.C c ∈ coeffSubring R := single_mem_coeffSubring 0 hc

theorem mapCoeffs_C (R : Subring κ) (φ : R →+* κ) {c : κ} (hc : c ∈ R) :
    mapCoeffs R φ ⟨Desingularization.AbsorbingWords.RealHahnSeries.C c, C_mem_coeffSubring hc⟩ = Desingularization.AbsorbingWords.RealHahnSeries.C (φ ⟨c, hc⟩) := Desingularization.AbsorbingWords.RealHahnSeries.ext fun γ => by
  rw [mapCoeffs_coeff]
  by_cases h : γ = 0
  · subst h; simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
  · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h (φ ⟨c, hc⟩)]
    convert map_zero φ
    exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h c

theorem inv_mem_coeffSubring {R : Subring κ} {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ coeffSubring R) (h0 : x ≠ 0) {d : κ} (hd : d ∈ R)
    (hdx : d * x.coeff x.order = 1) : x⁻¹ ∈ coeffSubring R := by
  set s := Desingularization.AbsorbingWords.RealHahnSeries.single (-x.order) d
  have hs0 : s ≠ 0 := by
    intro e
    have := congrArg (fun z : Desingularization.AbsorbingWords.RealHahnSeries κ => z.coeff (-x.order)) e
    simp only [s, Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_same, Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero] at this
    rw [this, zero_mul] at hdx
    exact zero_ne_one hdx
  have hz : s * x ∈ coeffSubring R := (coeffSubring R).mul_mem (single_mem_coeffSubring _ hd) hx
  have hc : ∀ δ, (s * x).coeff δ = d * x.coeff (δ + x.order) := fun δ => by
    have := HahnSeries.coeff_single_mul_add (r := d) (x := (x : HahnSeries ℝ κ)) (a := δ + x.order)
      (b := -x.order)
    rw [add_neg_cancel_right] at this
    exact this
  have h1 : ‖1 - s * x‖ < 1 := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_one_iff.2 fun δ hδ => by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, hc]
    rcases hδ.lt_or_eq with hδ | rfl
    · rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_eq_zero_of_lt_order (x := x) (γ := δ + x.order) (by linarith), mul_zero, sub_zero]
      exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero hδ.ne 1
    · rw [zero_add, hdx, sub_eq_zero]
      exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero 1
  have h2 := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.inv_mem_of_isClosed_of_norm_one_sub_lt (isClosed_coeffSubring R) hz h1
  have : x⁻¹ = (s * x)⁻¹ * s := by
    rw [mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  rw [this]
  exact (coeffSubring R).mul_mem h2 (single_mem_coeffSubring _ hd)

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end CoefficientSubring

section EvaluationAway

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → F} {θ : ℝ} (hθ : 0 ≤ θ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ θ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hθ
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · have : ‖∏ i ∈ s, a i‖ ≤ 1 := by
        rw [norm_prod]; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ha i
      nlinarith [hab j, norm_nonneg (a j - b j), norm_nonneg (∏ i ∈ s, a i)]
    · nlinarith [hb j, norm_nonneg (b j), norm_nonneg (∏ i ∈ s, a i - ∏ i ∈ s, b i)]

theorem norm_pow_sub_pow_le {a b : F} {θ : ℝ} (hθ : 0 ≤ θ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : ‖a - b‖ ≤ θ) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ θ := by
  have := norm_prod_sub_prod_le (Finset.range n) (a := fun _ => a) (b := fun _ => b) hθ
    (fun _ => ha) (fun _ => hb) (fun _ => hab)
  simpa using this

theorem norm_div_sub_div_le_of_norm_sub_le {x₁ x₂ y₁ y₂ : F} {θ : ℝ} (hθ : 0 ≤ θ) (h₁ : ‖x₁ - y₁‖ ≤ θ * ‖y₁‖)
    (h₂ : ‖x₂ - y₂‖ ≤ θ * ‖y₂‖) (hn : ‖x₂‖ = ‖y₂‖) :
    ‖x₁ / x₂ - y₁ / y₂‖ ≤ θ * ‖y₁ / y₂‖ := by
  by_cases hy : y₂ = 0
  · have : x₂ = 0 := norm_eq_zero.1 (by rw [hn, hy, norm_zero])
    simp [hy, this]
  have hx : x₂ ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy
  rw [div_sub_div _ _ hx hy, norm_div, norm_div, norm_mul, hn]
  have e : x₁ * y₂ - x₂ * y₁ = (x₁ - y₁) * y₂ - y₁ * (x₂ - y₂) := by ring
  rw [e]
  have hy' : 0 < ‖y₂‖ := norm_pos_iff.2 hy
  rw [div_le_iff₀ (mul_pos hy' hy'), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hy']
  have := (Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_le_max_norm_sub ((x₁ - y₁) * y₂) 0 (y₁ * (x₂ - y₂)))
  rw [sub_zero, zero_sub, norm_neg, norm_mul, norm_mul] at this
  have h3 : max (‖x₁ - y₁‖ * ‖y₂‖) (‖y₁‖ * ‖x₂ - y₂‖) ≤ θ * ‖y₁‖ * ‖y₂‖ :=
    max_le (by nlinarith [norm_nonneg y₁]) (by nlinarith [norm_nonneg y₁])
  nlinarith [norm_nonneg y₁]

theorem norm_div_sub_div_lt_of_norm_sub_lt {x₁ x₂ y₁ y₂ : F} (h₁ : ‖x₁ - y₁‖ < ‖y₁‖) (h₂ : ‖x₂ - y₂‖ < ‖y₂‖) :
    ‖x₁ / x₂ - y₁ / y₂‖ < ‖y₁ / y₂‖ := by
  have hy₁ : y₁ ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h₁; exact (norm_nonneg _).not_gt h₁
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h₂; exact (norm_nonneg _).not_gt h₂
  have hn : ‖x₂‖ = ‖y₂‖ := Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt h₂
  have hx : x₂ ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy₂
  set θ := max (‖x₁ - y₁‖ / ‖y₁‖) (‖x₂ - y₂‖ / ‖y₂‖)
  have hp₁ : 0 < ‖y₁‖ := norm_pos_iff.2 hy₁
  have hp₂ : 0 < ‖y₂‖ := norm_pos_iff.2 hy₂
  have hθ : θ < 1 := max_lt ((div_lt_one hp₁).2 h₁) ((div_lt_one hp₂).2 h₂)
  have h1 : ‖x₁ - y₁‖ ≤ θ * ‖y₁‖ := by
    rw [← div_le_iff₀ hp₁]; exact le_max_left _ _
  have h2 : ‖x₂ - y₂‖ ≤ θ * ‖y₂‖ := by
    rw [← div_le_iff₀ hp₂]; exact le_max_right _ _
  have := norm_div_sub_div_le_of_norm_sub_le (le_max_of_le_left (div_nonneg (norm_nonneg _) hp₁.le)) h1 h2 hn
  have hq : 0 < ‖y₁ / y₂‖ := norm_pos_iff.2 (div_ne_zero hy₁ hy₂)
  nlinarith

end

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ}

noncomputable def evalAt (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : MvPolynomial (Fin N) K →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  eval₂Hom (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c

theorem evalAt_eq_eval₂ (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (p : MvPolynomial (Fin N) K) :
    evalAt Q c p = eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c p := rfl

theorem evalAt_C (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (a : K) : evalAt Q c (C a) = Q a := by
  rw [evalAt_eq_eval₂, eval₂_C]; rfl

theorem evalAt_X (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (i : Fin N) : evalAt Q c (X i) = c i := by
  rw [evalAt_eq_eval₂, eval₂_X]

theorem norm_evalAt_sub_evalAt_le {Q₀ Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (hQ₀ : ∀ f, ‖Q₀ f‖ = v f) (hQ₁ : ∀ f, ‖Q₁ f‖ = v f)
    (hc₁ : ∀ i, ‖c₁ i‖ ≤ 1) (hc₂ : ∀ i, ‖c₂ i‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ)
    (p : MvPolynomial (Fin N) K) : ‖evalAt Q₁ c₁ p - evalAt Q₂ c₂ p‖ ≤ θ * ‖evalAt Q₀ c₀ p‖ := by
  rw [evalAt_eq_eval₂, evalAt_eq_eval₂, evalAt_eq_eval₂, Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hθ (norm_nonneg _)) fun m _ => ?_
  have hv : v (p.coeff m) ≤ ‖eval₂ (Q₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c₀ p‖ := (hQ₀ _).symm.trans_le (h₀.2 p m)
  have hM : ‖∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i‖ ≤ θ :=
    norm_prod_sub_prod_le _ hθ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc₁ i))
      (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc₂ i))
      (fun i => norm_pow_sub_pow_le hθ (hc₁ i) (hc₂ i) (hc i) _)
  have hM2 : ‖∏ i, c₂ i ^ m i‖ ≤ 1 := Desingularization.AbsorbingWords.GaussPointIsometries.norm_prod_pow_le_one hc₂ m
  have e : Q₁ (p.coeff m) * ∏ i, c₁ i ^ m i - Q₂ (p.coeff m) * ∏ i, c₂ i ^ m i =
      Q₁ (p.coeff m) * (∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i) +
        (Q₁ (p.coeff m) - Q₂ (p.coeff m)) * ∏ i, c₂ i ^ m i := by ring
  change ‖Q₁ (p.coeff m) * ∏ i, c₁ i ^ m i - Q₂ (p.coeff m) * ∏ i, c₂ i ^ m i‖ ≤ _
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · rw [hQ₁]
    nlinarith [norm_nonneg (∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i), (v.nonneg (p.coeff m))]
  · have := hQ (p.coeff m)
    nlinarith [norm_nonneg (Q₁ (p.coeff m) - Q₂ (p.coeff m)), norm_nonneg (∏ i, c₂ i ^ m i),
      v.nonneg (p.coeff m)]

variable (U : MvPolynomial (Fin N) K)

noncomputable def awayLift (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : evalAt Q c U ≠ 0) :
    Localization.Away U →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  IsLocalization.Away.lift U (g := evalAt Q c) (isUnit_iff_ne_zero.2 h)

theorem awayLift_algebraMap (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : evalAt Q c U ≠ 0)
    (p : MvPolynomial (Fin N) K) :
    awayLift U Q c h (algebraMap _ (Localization.Away U) p) = evalAt Q c p :=
  IsLocalization.Away.lift_eq _ _ _

theorem exists_mul_pow_eq_algebraMap (r : Localization.Away U) : ∃ (p : MvPolynomial (Fin N) K) (n : ℕ),
    r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p := by
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers U) r
  exact ⟨p, n, IsLocalization.mk'_spec _ _ _⟩

theorem awayLift_mul_pow_eq_evalAt (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : evalAt Q c U ≠ 0)
    {r : Localization.Away U} {p : MvPolynomial (Fin N) K} {n : ℕ}
    (e : r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p) :
    awayLift U Q c h r * evalAt Q c U ^ n = evalAt Q c p := by
  have := congrArg (awayLift U Q c h) e
  rwa [map_mul, awayLift_algebraMap, awayLift_algebraMap, map_pow] at this

theorem norm_awayLift_eq_norm_evalAt {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {h : evalAt Q c U ≠ 0}
    (hU : ‖evalAt Q c U‖ = 1) {r : Localization.Away U} {p : MvPolynomial (Fin N) K} {n : ℕ}
    (e : r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p) :
    ‖awayLift U Q c h r‖ = ‖evalAt Q c p‖ := by
  have := congrArg norm (awayLift_mul_pow_eq_evalAt U Q c h e)
  rwa [norm_mul, norm_pow, hU, one_pow, mul_one] at this

theorem eq_awayLift_of_mul_pow_eq {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {h : evalAt Q c U ≠ 0}
    {φ : Localization.Away U → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hφ : ∀ (r : Localization.Away U) (p : MvPolynomial (Fin N) K) (n : ℕ),
      r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p →
        φ r * evalAt Q c U ^ n = evalAt Q c p) (r : Localization.Away U) : φ r = awayLift U Q c h r := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := hφ r p n e
  rw [← awayLift_mul_pow_eq_evalAt U Q c h e] at h1
  exact mul_right_cancel₀ (pow_ne_zero n h) h1

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end EvaluationAway
