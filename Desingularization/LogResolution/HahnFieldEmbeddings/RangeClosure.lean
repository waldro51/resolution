module

public import Desingularization.HahnEmbedding.ExtensionToClosure
public import Desingularization.LogResolution.HahnFieldEmbeddings.SystemOfFamilies

@[expose] public section

section GaussPoints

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
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha i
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

section ClosureEvaluation

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} (U : MvPolynomial (Fin N) K)

variable (v) in
structure IsAdmissible (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop where
  norm_Q : ∀ f, ‖Q f‖ = v f
  norm_c : ∀ i, ‖c i‖ ≤ 1
  norm_U : ‖evalAt Q c U‖ = 1

variable {U}

theorem IsAdmissible.evalAt_ne_zero {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v U Q c) : evalAt Q c U ≠ 0 := by
  intro e
  have h1 := h.norm_U
  rw [e, norm_zero] at h1
  exact zero_ne_one h1

variable {Q₀ Q Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem norm_awayLift_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) : ‖awayLift U Q c h.evalAt_ne_zero r‖ ≤ ‖awayLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift_eq_norm_evalAt U h.norm_U e, norm_awayLift_eq_norm_evalAt U h₀.norm_U e]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_isGaussPoint h.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h.norm_Q f).symm) p

theorem norm_awayLift_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (r : Localization.Away U) :
    ‖awayLift U Q₁ c₁ h₁.evalAt_ne_zero r - awayLift U Q₂ c₂ h₂.evalAt_ne_zero r‖ ≤ θ * ‖awayLift U Q₀ c₀ h₀.evalAt_ne_zero r‖ := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  rw [norm_awayLift_eq_norm_evalAt U h₀.norm_U e]
  have m₁ := awayLift_mul_pow_eq_evalAt U Q₁ c₁ h₁.evalAt_ne_zero e
  have m₂ := awayLift_mul_pow_eq_evalAt U Q₂ c₂ h₂.evalAt_ne_zero e
  set a₁ := evalAt Q₁ c₁ U
  set a₂ := evalAt Q₂ c₂ U
  set j₁ := awayLift U Q₁ c₁ h₁.evalAt_ne_zero r
  set j₂ := awayLift U Q₂ c₂ h₂.evalAt_ne_zero r
  have ha₁ : a₁ ^ n ≠ 0 := pow_ne_zero _ h₁.evalAt_ne_zero
  have ha₂ : a₂ ^ n ≠ 0 := pow_ne_zero _ h₂.evalAt_ne_zero
  have hn₁ : ‖a₁ ^ n‖ = 1 := by rw [norm_pow, h₁.norm_U, one_pow]
  have hn₂ : ‖a₂ ^ n‖ = 1 := by rw [norm_pow, h₂.norm_U, one_pow]
  have ee : j₁ - j₂ = (evalAt Q₁ c₁ p - evalAt Q₂ c₂ p) / a₁ ^ n +
      evalAt Q₂ c₂ p * (a₂ ^ n - a₁ ^ n) / (a₁ ^ n * a₂ ^ n) := by
    rw [← m₁, ← m₂]; field_simp; ring
  rw [ee]
  have hp := norm_evalAt_sub_evalAt_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc p
  have hU := norm_evalAt_sub_evalAt_le g₀ h₀.norm_Q h₁.norm_Q h₁.norm_c h₂.norm_c hθ hQ hc U
  rw [h₀.norm_U, mul_one] at hU
  have hpow : ‖a₂ ^ n - a₁ ^ n‖ ≤ θ := by
    rw [norm_sub_rev]
    exact norm_pow_sub_pow_le hθ h₁.norm_U.le h₂.norm_U.le hU n
  have h2 : ‖evalAt Q₂ c₂ p‖ ≤ ‖evalAt Q₀ c₀ p‖ :=
    Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_isGaussPoint h₂.norm_c g₀ (fun f => (h₀.norm_Q f).trans (h₂.norm_Q f).symm) p
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, hn₁, div_one]; exact hp
  · rw [norm_div, norm_mul, norm_mul, hn₁, hn₂, mul_one, div_one]
    nlinarith [norm_nonneg (evalAt Q₂ c₂ p), norm_nonneg (a₂ ^ n - a₁ ^ n)]

noncomputable def closureEval (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure _ _ (norm_awayLift_le h₀ g₀ h)

theorem closureEval_awayLift (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (r : Localization.Away U) :
    closureEval h₀ g₀ h ⟨awayLift U Q₀ c₀ h₀.evalAt_ne_zero r, Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure _ r⟩ = awayLift U Q c h.evalAt_ne_zero r := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_apply _ r

theorem apply_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (f : K) : Q₀ f ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  rwa [awayLift_algebraMap, evalAt_C] at this

theorem param_mem_rangeClosure (h₀ : IsAdmissible v U Q₀ c₀) (i : Fin N) : c₀ i ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) := by
  have := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero) (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  rwa [awayLift_algebraMap, evalAt_X] at this

theorem closureEval_algHom_apply (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (f : K) :
    closureEval h₀ g₀ h ⟨Q₀ f, apply_mem_rangeClosure h₀ f⟩ = Q f := by
  have := closureEval_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (C f))
  simp only [awayLift_algebraMap, evalAt_C] at this
  exact this

theorem closureEval_param_apply (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) (i : Fin N) :
    closureEval h₀ g₀ h ⟨c₀ i, param_mem_rangeClosure h₀ i⟩ = c i := by
  have := closureEval_awayLift h₀ g₀ h (algebraMap (MvPolynomial (Fin N) K) (Localization.Away U) (X i))
  simp only [awayLift_algebraMap, evalAt_X] at this
  exact this

theorem norm_closureEval_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) : ‖closureEval h₀ g₀ h x‖ ≤ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.norm_extendToClosure_le _ x

theorem norm_closureEval_sub_le (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h₁ : IsAdmissible v U Q₁ c₁)
    (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f)
    (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    ‖closureEval h₀ g₀ h₁ x - closureEval h₀ g₀ h₂ x‖ ≤ θ * ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.norm_extendToClosure_sub_le _ _ (norm_awayLift_sub_le h₀ g₀ h₁ h₂ hθ hQ hc) x

theorem closureEval_self (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    closureEval h₀ g₀ h₀ x = x := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_self _ x

theorem continuous_closureEval (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c) :
    Continuous (closureEval h₀ g₀ h) := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.continuous_extendToClosure _

theorem isAdmissible_comp_algEquiv (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (h : IsAdmissible v U Q c) :
    IsAdmissible v U ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (fun i => g (c i)) :=
  ⟨fun f => (hg _).trans (h.norm_Q f), fun i => (hg _).trans_le (h.norm_c i), by
    have e := Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂ (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) Q c U
    have e' : ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c U)‖ = 1 := (hg _).trans h.norm_U
    rw [e] at e'
    exact e'⟩

theorem algEquiv_closureEval_eq (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    g (closureEval h₀ g₀ h x) = closureEval h₀ g₀ (isAdmissible_comp_algEquiv g hg h) x := by
  have hd : ∀ a b : Desingularization.AbsorbingWords.RealHahnSeries κ, dist (g a) (g b) ≤ ((1 : NNReal) : ℝ) * dist a b := fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg, NNReal.coe_one, one_mul]
  have hcont : Continuous (g : Desingularization.AbsorbingWords.RealHahnSeries κ → Desingularization.AbsorbingWords.RealHahnSeries κ) := (LipschitzWith.of_dist_le_mul hd).continuous
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.map_extendToClosure_eq (g : Desingularization.AbsorbingWords.RealHahnSeries κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ) hcont _ _ (fun r => ?_) x
  refine (eq_awayLift_of_mul_pow_eq U (Q := (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (c := fun i => g (c i))
    (h := (isAdmissible_comp_algEquiv g hg h).evalAt_ne_zero) (φ := fun r => g (awayLift U Q c h.evalAt_ne_zero r)) (fun r p n e => ?_) r)
  have := congrArg g (awayLift_mul_pow_eq_evalAt U Q c h.evalAt_ne_zero e)
  rw [map_mul, map_pow] at this
  have e1 : ∀ q, evalAt ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) (fun i => g (c i)) q = g (evalAt Q c q) :=
    fun q => (Desingularization.AbsorbingWords.GaussPointIsometries.map_eval₂ (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) Q c q).symm
  rw [e1, e1, ← this]

section
variable (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k κ a)

noncomputable def mapCoeffsComp (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQR : ∀ f, Q f ∈ coeffSubring R) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ where
  toRingHom := (mapCoeffs R φ).comp ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict (coeffSubring R) hQR)
  commutes' a := by
    obtain ⟨hm, e⟩ := hφk a
    change mapCoeffs R φ ⟨Q (algebraMap k K a), hQR _⟩ = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a
    have h1 : (⟨Q (algebraMap k K a), hQR _⟩ : coeffSubring R) = ⟨Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k κ a), C_mem_coeffSubring hm⟩ :=
      Subtype.ext (show Q (algebraMap k K a) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k κ a) by
        rw [AlgHom.commutes, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C])
    rw [h1, mapCoeffs_C R φ hm, e, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]

theorem mapCoeffsComp_apply (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQR : ∀ f, Q f ∈ coeffSubring R) (f : K) :
    mapCoeffsComp R φ hφk Q hQR f = mapCoeffs R φ ⟨Q f, hQR f⟩ := rfl

noncomputable def evalCoeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) :
    MvPolynomial (Fin N) K →+* coeffSubring R :=
  eval₂Hom ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict (coeffSubring R) hQR) fun i => ⟨c i, hcR i⟩

theorem subtype_comp_evalCoeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) :
    (coeffSubring R).subtype.comp (evalCoeffSubring R hQR hcR) = evalAt Q c :=
  MvPolynomial.ringHom_ext (fun a => by
      simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; try rfl)
    (fun i => by simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)

theorem evalAt_mem_coeffSubring (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (p : MvPolynomial (Fin N) K) :
    evalAt Q c p ∈ coeffSubring R := by
  rw [← subtype_comp_evalCoeffSubring R hQR hcR]; exact (evalCoeffSubring R hQR hcR p).2

theorem mapCoeffs_evalAt (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (p : MvPolynomial (Fin N) K) :
    mapCoeffs R φ ⟨_, evalAt_mem_coeffSubring R hQR hcR p⟩ =
      evalAt (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffs R φ ⟨c i, hcR i⟩) p := by
  have h2 : (mapCoeffs R φ).comp (evalCoeffSubring R hQR hcR) =
      evalAt (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffs R φ ⟨c i, hcR i⟩) :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C, mapCoeffsComp_apply]; try rfl)
      (fun i => by simp only [evalCoeffSubring, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; try rfl)
  rw [← h2, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (DFunLike.congr_fun (subtype_comp_evalCoeffSubring R hQR hcR) p).symm

theorem norm_mapCoeffs_of_mul_eq_one {x y : coeffSubring R} (hxy : (x : Desingularization.AbsorbingWords.RealHahnSeries κ) * y = 1) (hx : ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ * ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) :
    ‖mapCoeffs R φ x‖ = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
  have h1 := norm_mapCoeffs_le R φ x
  have h2 := norm_mapCoeffs_le R φ y
  have h3 : mapCoeffs R φ x * mapCoeffs R φ y = 1 := by
    rw [← map_mul, ← map_one (mapCoeffs R φ)]; congr 1; exact Subtype.ext hxy
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have hy : 0 < ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    rcases (norm_nonneg (y : Desingularization.AbsorbingWords.RealHahnSeries κ)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx; exact absurd hx zero_ne_one
  have : ‖mapCoeffs R φ x‖ * ‖mapCoeffs R φ y‖ < ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ * ‖(y : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ :=
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hlt hy)
  linarith

theorem isAdmissible_mapCoeffs (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) :
    IsAdmissible v U (mapCoeffsComp R φ hφk Q hQR) (fun i => mapCoeffs R φ ⟨c i, hcR i⟩) := by
  refine ⟨fun f => ?_, fun i => (norm_mapCoeffs_le R φ _).trans (h.norm_c i), ?_⟩
  · rw [mapCoeffsComp_apply, ← h.norm_Q f]
    by_cases hf : f = 0
    · subst hf; simp only [map_zero]; exact (norm_mapCoeffs_le R φ _).antisymm (by simp)
    refine norm_mapCoeffs_of_mul_eq_one R φ (y := ⟨Q f⁻¹, hQR _⟩)
      (show Q f * Q f⁻¹ = 1 by rw [← map_mul, mul_inv_cancel₀ hf, map_one]) ?_
    rw [h.norm_Q, h.norm_Q, ← map_mul, mul_inv_cancel₀ hf, map_one]
  · rw [← mapCoeffs_evalAt R φ hφk hQR hcR U]
    refine (norm_mapCoeffs_of_mul_eq_one R φ (x := ⟨_, evalAt_mem_coeffSubring R hQR hcR U⟩) (y := ⟨_, hUR⟩)
      (mul_inv_cancel₀ h.evalAt_ne_zero) ?_).trans h.norm_U
    change ‖evalAt Q c U‖ * ‖(evalAt Q c U)⁻¹‖ = 1
    rw [norm_inv, h.norm_U, inv_one, one_mul]

theorem awayLift_mem_coeffSubring (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) (r : Localization.Away U) : awayLift U Q c h.evalAt_ne_zero r ∈ coeffSubring R := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow_eq_evalAt U Q c h.evalAt_ne_zero e
  have h2 : awayLift U Q c h.evalAt_ne_zero r = evalAt Q c p * (evalAt Q c U)⁻¹ ^ n := by
    rw [← h1, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ h.evalAt_ne_zero)]
  rw [h2]
  exact (coeffSubring R).mul_mem (evalAt_mem_coeffSubring R hQR hcR p) ((coeffSubring R).pow_mem hUR n)

theorem mapCoeffs_awayLift (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R) (r : Localization.Away U) :
    mapCoeffs R φ ⟨_, awayLift_mem_coeffSubring R h hQR hcR hUR r⟩ =
      awayLift U _ _ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR).evalAt_ne_zero r := by
  refine eq_awayLift_of_mul_pow_eq U (φ := fun r => mapCoeffs R φ ⟨_, awayLift_mem_coeffSubring R h hQR hcR hUR r⟩)
    (fun r p n e => ?_) r
  rw [← mapCoeffs_evalAt R φ hφk hQR hcR p, ← mapCoeffs_evalAt R φ hφk hQR hcR U, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (awayLift_mul_pow_eq_evalAt U Q c h.evalAt_ne_zero e)

theorem closureEval_mem_coeffSubring (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) : closureEval h₀ g₀ h x ∈ coeffSubring R :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_mem (isClosed_coeffSubring R) _ (awayLift_mem_coeffSubring R h hQR hcR hUR) x

theorem mapCoeffs_closureEval (h₀ : IsAdmissible v U Q₀ c₀) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (h : IsAdmissible v U Q c)
    (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R) (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (x : Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U Q₀ c₀ h₀.evalAt_ne_zero)) :
    mapCoeffs R φ ⟨_, closureEval_mem_coeffSubring R h₀ g₀ h hQR hcR hUR x⟩ =
      closureEval h₀ g₀ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) x := by
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure_induction (p := fun x => mapCoeffs R φ ⟨_, closureEval_mem_coeffSubring R h₀ g₀ h hQR hcR hUR x⟩ =
      closureEval h₀ g₀ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) x)
    (isClosed_eq ((continuous_mapCoeffs R φ).comp ((continuous_closureEval h₀ g₀ h).subtype_mk _))
      (continuous_closureEval _ _ _)) (fun r => ?_) x
  have := mapCoeffs_awayLift R φ hφk h hQR hcR hUR r
  rw [closureEval_awayLift h₀ g₀ (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR), ← this]
  congr 1
  exact Subtype.ext (closureEval_awayLift h₀ g₀ h r)

end

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end ClosureEvaluation

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

theorem isFractionRing_of_forall_eq_div {K : Type*} [Field K] (S : Subring K)
    (h : ∀ z : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b) : IsFractionRing S K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} e => ?_⟩
  · refine IsUnit.mk0 _ fun h0 => ?_
    have : (y : S) = 0 := Subtype.ext h0
    exact nonZeroDivisors.ne_zero y.2 this
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h z
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero
      fun e => hb0 (congrArg Subtype.val e)⟩), ?_⟩
    change a / b * b = a
    field_simp
  · exact ⟨1, by rw [Subtype.ext e]⟩

theorem order_eq_and_leadingCoeff_eq_of_norm_sub_lt {κ : Type*} [Field κ] {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (h : ‖x - y‖ < ‖y‖) :
    x.order = y.order ∧ x.coeff x.order = y.coeff y.order := by
  have hy : y ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h; exact (norm_nonneg _).not_gt h
  have hn : ‖x‖ = ‖y‖ := Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt h
  have hx : x ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy
  have ho : x.order = y.order := by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hx, Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hy] at hn
    have := Real.exp_injective hn
    linarith
  refine ⟨ho, ?_⟩
  rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hy] at h
  have := Desingularization.AbsorbingWords.RealHahnSeries.norm_lt_exp_neg_iff.1 h y.order le_rfl
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, sub_eq_zero] at this
  rw [ho, this]

section
variable (k : Type*) {K : Type*} (κ : Type*) [Field k] [Field K] [Algebra k K] [Field κ]
  [Algebra k κ] (v : AbsoluteValue K ℝ) {N : ℕ} (U : MvPolynomial (Fin N) K)

structure GaussBase where
  P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  c₀ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ
  adm : IsAdmissible v U P₀ c₀
  gauss : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀
  W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ
  sg : Desingularization.AbsorbingWords.SameGraded P₀ W₀
  frac : ∀ z : K, ∃ a b : K, W₀ a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ adm.evalAt_ne_zero) ∧ W₀ b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ adm.evalAt_ne_zero) ∧
    b ≠ 0 ∧ z = a / b

namespace GaussBase
variable {k κ v U} (B : GaussBase k κ v U)

noncomputable abbrev closureSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero)

noncomputable def preimageClosure : Subring K := B.closureSubring.comap (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)

noncomputable instance instIsFractionRingPreimageClosure : IsFractionRing B.preimageClosure K :=
  isFractionRing_of_forall_eq_div _ fun z => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  exact ⟨a, ha, b, hb, hb0, rfl⟩

variable {Q Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}

noncomputable def closureEvalComp (h : IsAdmissible v U Q c) : B.preimageClosure →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (closureEval B.adm B.gauss h).comp ((B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).restrict B.preimageClosure B.closureSubring fun _ hx => hx)

theorem closureEvalComp_apply (h : IsAdmissible v U Q c) (f : B.preimageClosure) :
    B.closureEvalComp h f = closureEval B.adm B.gauss h ⟨B.W₀ f, f.2⟩ := rfl

theorem norm_closureEvalComp_sub_lt (h : IsAdmissible v U Q c) (f : B.preimageClosure) (hf : (f : K) ≠ 0) :
    ‖B.closureEvalComp h f - Q f‖ < ‖Q f‖ := by
  have e := closureEval_algHom_apply B.adm B.gauss h (f : K)
  calc ‖B.closureEvalComp h f - Q f‖ = ‖closureEval B.adm B.gauss h (⟨B.W₀ f, f.2⟩ - ⟨B.P₀ f, apply_mem_rangeClosure B.adm _⟩)‖ := by
        rw [map_sub, e]; rfl
    _ ≤ ‖B.W₀ f - B.P₀ f‖ := norm_closureEval_le B.adm B.gauss h _
    _ < ‖B.P₀ f‖ := B.sg f hf
    _ = ‖Q f‖ := by rw [h.norm_Q, B.adm.norm_Q]

theorem closureEvalComp_injective (h : IsAdmissible v U Q c) : Function.Injective (B.closureEvalComp h) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h0
  have h0' : (f : K) ≠ 0 := fun e => h0 (Subtype.ext e)
  have := B.norm_closureEvalComp_sub_lt h f h0'
  rw [hf, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

theorem algebraMap_mem_preimageClosure (a : k) : algebraMap k K a ∈ B.preimageClosure := by
  change B.W₀ (algebraMap k K a) ∈ B.closureSubring
  rw [AlgHom.commutes, ← B.P₀.commutes]
  exact apply_mem_rangeClosure B.adm _

noncomputable def pointOf (h : IsAdmissible v U Q c) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  { IsFractionRing.lift (B.closureEvalComp_injective h) with
    commutes' := fun a => by
      change IsFractionRing.lift (B.closureEvalComp_injective h) (algebraMap B.preimageClosure K ⟨_, B.algebraMap_mem_preimageClosure a⟩) = _
      rw [IsFractionRing.lift_algebraMap, closureEvalComp_apply]
      have e : (⟨B.W₀ (algebraMap k K a), B.algebraMap_mem_preimageClosure a⟩ : B.closureSubring) =
          ⟨B.P₀ (algebraMap k K a), apply_mem_rangeClosure B.adm _⟩ :=
        Subtype.ext (show B.W₀ (algebraMap k K a) = B.P₀ (algebraMap k K a) by
          rw [AlgHom.commutes, AlgHom.commutes])
      rw [e, closureEval_algHom_apply, AlgHom.commutes] }

theorem pointOf_eq_closureEval_of_mem (h : IsAdmissible v U Q c) (f : K) (hf : f ∈ B.preimageClosure) :
    B.pointOf h f = closureEval B.adm B.gauss h ⟨B.W₀ f, hf⟩ :=
  IsFractionRing.lift_algebraMap (B.closureEvalComp_injective h) ⟨f, hf⟩

theorem ringHom_eq_of_eqOn_preimageClosure {φ₁ φ₂ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ} (hφ : ∀ f ∈ B.preimageClosure, φ₁ f = φ₂ f) (z : K) : φ₁ z = φ₂ z := by
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [map_div₀, map_div₀, hφ a ha, hφ b hb]

theorem sameGraded_pointOf (h : IsAdmissible v U Q c) : Desingularization.AbsorbingWords.SameGraded Q (B.pointOf h) := fun z hz => by
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  have ha0 : a ≠ 0 := by rintro rfl; exact hz (zero_div b)
  rw [map_div₀, map_div₀]
  refine norm_div_sub_div_lt_of_norm_sub_lt ?_ ?_
  · rw [B.pointOf_eq_closureEval_of_mem h a ha]; exact B.norm_closureEvalComp_sub_lt h ⟨a, ha⟩ ha0
  · rw [B.pointOf_eq_closureEval_of_mem h b hb]; exact B.norm_closureEvalComp_sub_lt h ⟨b, hb⟩ hb0

theorem norm_pointOf (h : IsAdmissible v U Q c) (f : K) : ‖B.pointOf h f‖ = v f :=
  ((B.sameGraded_pointOf h).norm_eq f).trans (h.norm_Q f)

theorem norm_pointOf_sub_le (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ) (z : K) :
    ‖B.pointOf h₁ z - B.pointOf h₂ z‖ ≤ θ * ‖B.pointOf h₂ z‖ := by
  have key : ∀ f ∈ B.preimageClosure, ‖B.pointOf h₁ f - B.pointOf h₂ f‖ ≤ θ * ‖B.pointOf h₂ f‖ := fun f hf => by
    have e1 := B.pointOf_eq_closureEval_of_mem h₁ f hf
    have e2 := B.pointOf_eq_closureEval_of_mem h₂ f hf
    have hn : ‖B.pointOf h₂ f‖ = ‖B.W₀ f‖ := by rw [B.norm_pointOf, ← B.adm.norm_Q, B.sg.norm_eq]
    calc ‖B.pointOf h₁ f - B.pointOf h₂ f‖ = ‖closureEval B.adm B.gauss h₁ ⟨B.W₀ f, hf⟩ -
          closureEval B.adm B.gauss h₂ ⟨B.W₀ f, hf⟩‖ := by rw [e1, e2]
      _ ≤ θ * ‖B.W₀ f‖ := norm_closureEval_sub_le B.adm B.gauss h₁ h₂ hθ hQ hc ⟨B.W₀ f, hf⟩
      _ = θ * ‖B.pointOf h₂ f‖ := by rw [hn]
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  simp only [map_div₀]
  exact norm_div_sub_div_le_of_norm_sub_le hθ (key a ha) (key b hb) (by rw [B.norm_pointOf, B.norm_pointOf])

theorem pointOf_isAdmissible_eq_endPoint : B.pointOf B.adm = B.W₀ := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageClosure (φ₁ := (B.pointOf B.adm : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (φ₂ := (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (fun f hf => by
      change B.pointOf B.adm f = B.W₀ f
      rw [B.pointOf_eq_closureEval_of_mem B.adm f hf, closureEval_self]) z

theorem comp_pointOf (h : IsAdmissible v U Q c) (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) :
    (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (B.pointOf h) = B.pointOf (isAdmissible_comp_algEquiv γ hγ h) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageClosure (φ₁ := ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (B.pointOf h) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (φ₂ := (B.pointOf (isAdmissible_comp_algEquiv γ hγ h) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (fun f hf => by
      change γ (B.pointOf h f) = B.pointOf (isAdmissible_comp_algEquiv γ hγ h) f
      rw [B.pointOf_eq_closureEval_of_mem h f hf, B.pointOf_eq_closureEval_of_mem _ f hf, algEquiv_closureEval_eq _ _ _ γ hγ]) z

section
variable (R : Subring κ) (φ : R →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ R, φ ⟨_, hm⟩ = algebraMap k κ a)

theorem pointOf_mem_coeffSubring (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) (z : K) :
    B.pointOf h z ∈ coeffSubring R := by
  have hTransportedMemSeries : ∀ f ∈ B.preimageClosure, B.pointOf h f ∈ coeffSubring R := fun f hf => by
    rw [B.pointOf_eq_closureEval_of_mem h f hf]; exact closureEval_mem_coeffSubring R B.adm B.gauss h hQR hcR hUR _
  obtain ⟨a, b, ha, hb, hb0, rfl⟩ := B.frac z
  rw [map_div₀, div_eq_mul_inv]
  refine (coeffSubring R).mul_mem (hTransportedMemSeries a ha) ?_
  have hWb : B.pointOf h b ≠ 0 := by
    rw [← norm_ne_zero_iff, B.norm_pointOf, ← h.norm_Q]; simpa using hb0
  obtain ⟨d, hd, hd1⟩ := hlc b hb0
  obtain ⟨e1, e2⟩ := order_eq_and_leadingCoeff_eq_of_norm_sub_lt (B.sameGraded_pointOf h b hb0)
  exact inv_mem_coeffSubring (hTransportedMemSeries b hb) hWb hd (by rw [e2]; exact hd1)

theorem exists_mul_leadingCoeff_pointOf_eq_one (h : IsAdmissible v U Q c) (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1)
    (f : K) (hf : f ≠ 0) : ∃ d ∈ R, d * (B.pointOf h f).coeff (B.pointOf h f).order = 1 := by
  obtain ⟨-, e2⟩ := order_eq_and_leadingCoeff_eq_of_norm_sub_lt (B.sameGraded_pointOf h f hf)
  rw [e2]; exact hlc f hf

theorem mapCoeffsComp_pointOf (h : IsAdmissible v U Q c) (hQR : ∀ f, Q f ∈ coeffSubring R) (hcR : ∀ i, c i ∈ coeffSubring R)
    (hUR : (evalAt Q c U)⁻¹ ∈ coeffSubring R)
    (hlc : ∀ f : K, f ≠ 0 → ∃ d ∈ R, d * (Q f).coeff (Q f).order = 1) :
    mapCoeffsComp R φ hφk (B.pointOf h) (B.pointOf_mem_coeffSubring R h hQR hcR hUR hlc) =
      B.pointOf (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) := AlgHom.ext fun z =>
  B.ringHom_eq_of_eqOn_preimageClosure (φ₁ := (mapCoeffsComp R φ hφk (B.pointOf h) (B.pointOf_mem_coeffSubring R h hQR hcR hUR hlc) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ))
    (φ₂ := (B.pointOf (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (fun f hf => by
      change mapCoeffsComp R φ hφk (B.pointOf h) _ f = B.pointOf _ f
      rw [mapCoeffsComp_apply, B.pointOf_eq_closureEval_of_mem (isAdmissible_mapCoeffs R φ hφk h hQR hcR hUR) f hf,
        ← mapCoeffs_closureEval R φ hφk B.adm B.gauss h hQR hcR hUR]
      congr 1
      exact Subtype.ext (B.pointOf_eq_closureEval_of_mem h f hf)) z

end

end GaussBase

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end GaussPoints

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c₀ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)

theorem mem_range_awayLift_iff {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} :
    x ∈ range (awayLift U P₀ c₀ h) ↔ ∃ p n, x * evalAt P₀ c₀ U ^ n = evalAt P₀ c₀ p := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
    exact ⟨p, n, awayLift_mul_pow_eq_evalAt U P₀ c₀ h e⟩
  · rintro ⟨p, n, e⟩
    let r := IsLocalization.mk' (Localization.Away U) p (⟨U ^ n, n, rfl⟩ : Submonoid.powers U)
    have e2 := awayLift_mul_pow_eq_evalAt U P₀ c₀ h (IsLocalization.mk'_spec (Localization.Away U) p
      (⟨U ^ n, n, rfl⟩ : Submonoid.powers U))
    exact ⟨r, mul_right_cancel₀ (pow_ne_zero n h) (e2.trans e.symm)⟩

theorem mem_rangeClosure_of_mul_pow_eq {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (p : MvPolynomial (Fin N) K)
    (n : ℕ) (e : x * evalAt P₀ c₀ U ^ n = evalAt P₀ c₀ p) : x ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h) := by
  obtain ⟨r, rfl⟩ := (mem_range_awayLift_iff P₀ c₀ h).2 ⟨p, n, e⟩
  exact Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure _ r

theorem evalAt_mem_rangeClosure {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) (p : MvPolynomial (Fin N) K) :
    evalAt P₀ c₀ p ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h) :=
  mem_rangeClosure_of_mul_pow_eq P₀ c₀ h p 0 (by rw [pow_zero, mul_one])

theorem norm_eq_one_of_coeff_zero_ne_zero {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hx0 : x.coeff 0 ≠ 0) : ‖x‖ = 1 := by
  refine hx.antisymm ?_
  have := Desingularization.AbsorbingWords.RealHahnSeries.exp_neg_le_norm_of_coeff_ne_zero hx0
  rwa [neg_zero, Real.exp_zero] at this

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
