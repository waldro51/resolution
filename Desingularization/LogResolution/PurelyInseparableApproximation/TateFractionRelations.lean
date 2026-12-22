module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

section IntegralEvaluation

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type*} [Field k] {m : ℕ}

lemma le_totalDegree_pow (π : MvPolynomial (Fin m) k) (hπ : π ≠ 0) (h1 : 1 ≤ π.totalDegree) :
    ∀ K : ℕ, K ≤ (π ^ K).totalDegree
  | 0 => Nat.zero_le _
  | K + 1 => by
    rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hπ) hπ]
    have := le_totalDegree_pow π hπ h1 K
    omega

lemma one_le_totalDegree_of_not_isUnit {π : MvPolynomial (Fin m) k} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    1 ≤ π.totalDegree := by
  by_contra h0
  push Not at h0
  have h := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := π)).1 (by omega)
  apply hu
  rw [h]
  have : π.coeff 0 ≠ 0 := by
    intro hc; apply hπ; rw [h, hc, map_zero]
  exact (Ne.isUnit this).map MvPolynomial.C

lemma dvd_of_pow_dvd_mul_pow (c : MvPolynomial (Fin m) k) (hc : c ≠ 0) :
    ∀ (N : ℕ) (g f : MvPolynomial (Fin m) k), g.totalDegree ≤ N → g ≠ 0 →
      (∀ n : ℕ, g ^ n ∣ c * f ^ n) → g ∣ f := by
  intro N
  induction N with
  | zero =>
    intro g f hdeg hg _
    by_contra hnd
    have hu : ¬ IsUnit g := fun hu => hnd hu.dvd
    have := one_le_totalDegree_of_not_isUnit hg hu
    omega
  | succ N ih =>
    intro g f hdeg hg h
    by_cases hu : IsUnit g
    · exact hu.dvd
    obtain ⟨π, hπirr, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hu hg
    have hπ : Prime π := hπirr.prime
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hπf : π ∣ f := by
      by_contra hnf
      have h1 : π ^ (c.totalDegree + 1) ∣ c :=
        hπ.pow_dvd_of_dvd_mul_right _ (fun h' => hnf (hπ.dvd_of_dvd_pow h'))
          ((pow_dvd_pow_of_dvd hπg _).trans (h _))
      have h2 := MvPolynomial.totalDegree_le_of_dvd_of_isDomain h1 hc
      have h3 := le_totalDegree_pow π hπ0 (one_le_totalDegree_of_not_isUnit hπ0 hπ.not_isUnit)
        (c.totalDegree + 1)
      omega
    obtain ⟨g1, rfl⟩ := hπg
    obtain ⟨f1, rfl⟩ := hπf
    have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
    have hdeg1 : g1.totalDegree ≤ N := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hπ0 hg1] at hdeg
      have := one_le_totalDegree_of_not_isUnit hπ0 hπ.not_isUnit
      omega
    have h' : ∀ n : ℕ, g1 ^ n ∣ c * f1 ^ n := by
      intro n
      have := h n
      rw [mul_pow, mul_pow, mul_left_comm] at this
      exact (mul_dvd_mul_iff_left (pow_ne_zero n hπ0)).1 this
    exact mul_dvd_mul_left π (ih g1 f1 hdeg1 hg1 h')

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_pow_sub_pow_le_norm_sub {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ ‖a - b‖
  | 0 => by simp
  | n + 1 => by
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (norm_pow_sub_pow_le_norm_sub ha hb n)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

lemma norm_eq_of_norm_sub_lt {a b : H} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); rwa [add_sub_cancel] at this
  have h2 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a)
    rwa [add_sub_cancel, norm_sub_rev] at this
  rcases le_total ‖b‖ ‖a - b‖ with h3 | h3
  · rw [max_eq_right h3] at h1; linarith
  · rw [max_eq_left h3] at h1
    rw [max_eq_left h.le] at h2; linarith

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} {P : Subfield H}
  {w : Fin m → H}

noncomputable def integersSubtype (P : Subfield H) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* H := P.subtype.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype

noncomputable def evalIntegral (P : Subfield H) (w : Fin m → H) (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) : H :=
  MvPolynomial.eval₂ (integersSubtype P) w G

noncomputable def residueReduction (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    MvPolynomial (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
  MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) G

lemma evalIntegral_eq_eval₂_map (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    evalIntegral P w G = MvPolynomial.eval₂ P.subtype w (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G) := by
  rw [evalIntegral, MvPolynomial.eval₂_map]; rfl

lemma norm_integersSubtype_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : ‖integersSubtype P a‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

lemma norm_evalIntegral_lt_one_iff (hG : IsGaussVariables P w) (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    ‖evalIntegral P w G‖ < 1 ↔ residueReduction G = 0 := by
  constructor
  · intro h
    ext I
    rw [residueReduction, MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have h1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
    have h2 := norm_coeff_le_norm_eval₂_of_isGaussVariables hG (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G) I
    rw [← evalIntegral_eq_eval₂_map, MvPolynomial.coeff_map] at h2
    have h3 : ‖((((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (G.coeff I)) : P) : H)‖ = 1 := h1
    linarith
  · intro h
    rw [evalIntegral, ← MvPolynomial.eval_map]
    refine norm_eval_lt_of_norm_coeff_lt hG.1 _ zero_lt_one fun I => ?_
    rw [MvPolynomial.coeff_map]
    have h0 : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (G.coeff I) = 0 := by
      have := congrArg (AddMonoidAlgebra.coeff · I) h
      rwa [residueReduction, MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
    have h1 : ¬ ‖((G.coeff I : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)‖ = 1 := fun h1 => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 h1 h0
    exact lt_of_le_of_ne (norm_integersSubtype_le_one _) h1

lemma exists_map_subtype_eq_of_norm_coeff_le_one (A : MvPolynomial (Fin m) P) (hA : ∀ I, ‖((A.coeff I : P) : H)‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G = A := by
  have : A ∈ Set.range (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨A.coeff I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hA I)⟩, rfl⟩
  exact this

lemma exists_evalIntegral_eq_of_mem_polynomialValues (hG : IsGaussVariables P w) {x : H} (hx : x ∈ polynomialValues P w) (h1 : ‖x‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), evalIntegral P w G = x := by
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨G, hG'⟩ := exists_map_subtype_eq_of_norm_coeff_le_one A fun I => (norm_coeff_le_norm_eval₂_of_isGaussVariables hG A I).trans h1
  exact ⟨G, by rw [evalIntegral_eq_eval₂_map, hG']; rfl⟩

lemma exists_norm_sub_evalIntegral_lt_one_of_mem_tateAlgebra (hG : IsGaussVariables P w) {x : H} (hx : x ∈ tateAlgebra P w) (h1 : ‖x‖ ≤ 1) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), ‖x - evalIntegral P w G‖ < 1 := by
  have hx' : x ∈ closure (polynomialValues P w : Set H) := hx
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 hx' 1 zero_lt_one
  rw [dist_eq_norm] at hd
  have hp1 : ‖p‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max x (p - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le h1 hd.le)
  obtain ⟨G, rfl⟩ := exists_evalIntegral_eq_of_mem_polynomialValues hG hp hp1
  exact ⟨G, hd⟩

end

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end IntegralEvaluation

section IntegralEvaluationApproximation

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} {P : Subfield H} {w : Fin m → H}

lemma evalIntegral_sub (G G' : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) : evalIntegral P w (G - G') = evalIntegral P w G - evalIntegral P w G' :=
  MvPolynomial.eval₂_sub _ _ _

lemma evalIntegral_mul (G G' : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) : evalIntegral P w (G * G') = evalIntegral P w G * evalIntegral P w G' :=
  MvPolynomial.eval₂_mul _ _

lemma evalIntegral_pow (G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (n : ℕ) : evalIntegral P w (G ^ n) = evalIntegral P w G ^ n :=
  MvPolynomial.eval₂_pow _ _

lemma subfield_subset_closure_adjoinVariables {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) :
    (P : Set H) ⊆ Pc := by
  rw [hPc]
  exact fun x hx => subset_closure ((le_sup_left : P ≤ adjoinVariables P w) hx)

variable [CompleteSpace H]

theorem exists_norm_sub_evalIntegral_lt_one_of_mul_pow_mem (hG : IsGaussVariables P w) (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {z c : H} (hz : z ∈ Pc) (hz1 : ‖z‖ = 1)
    (hc : c ∈ tateAlgebra P w) (hc1 : ‖c‖ = 1) (hcz : ∀ n : ℕ, c * z ^ n ∈ tateAlgebra P w) :
    ∃ G : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P), ‖z - evalIntegral P w G‖ < 1 := by
  have hz' : z ∈ closure (adjoinVariables P w : Set H) := by rw [← hPc]; exact hz
  obtain ⟨r, hr, hzr⟩ := Metric.mem_closure_iff.1 hz' 1 zero_lt_one
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_div_eq_of_mem_adjoinVariables hr
  rw [dist_eq_norm] at hzr
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [div_zero, sub_zero, hz1] at hzr
    exact lt_irrefl _ hzr
  obtain ⟨π, hπP, hπ⟩ := hnorm ‖b‖ (norm_nonneg _)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hπ
    exact hb0 (norm_eq_zero.1 hπ.symm)
  set f := a / π with hfdef
  set g := b / π with hgdef
  have hg1 : ‖g‖ = 1 := by rw [hgdef, norm_div, hπ, div_self (norm_ne_zero_iff.2 hb0)]
  have hgf : ‖z * g - f‖ < 1 := by
    have e : z * g - f = g * (z - a / b) := by rw [hgdef, hfdef]; field_simp
    rw [e, norm_mul, hg1, one_mul]
    exact hzr
  have hf1 : ‖f‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (z * g) (f - z * g)
    rw [add_sub_cancel, norm_sub_rev, norm_mul, hz1, hg1, one_mul] at this
    exact this.trans (max_le le_rfl hgf.le)
  have hπinv : π⁻¹ ∈ polynomialValues P w := mem_polynomialValues_of_mem (P.inv_mem hπP)
  have hfPW : f ∈ polynomialValues P w := by rw [hfdef, div_eq_mul_inv]; exact (polynomialValues P w).mul_mem ha hπinv
  have hgPW : g ∈ polynomialValues P w := by rw [hgdef, div_eq_mul_inv]; exact (polynomialValues P w).mul_mem hb hπinv
  obtain ⟨Gf, hGf⟩ := exists_evalIntegral_eq_of_mem_polynomialValues hG hfPW hf1
  obtain ⟨Gg, hGg⟩ := exists_evalIntegral_eq_of_mem_polynomialValues hG hgPW hg1.le
  obtain ⟨Gc, hGc⟩ := exists_norm_sub_evalIntegral_lt_one_of_mem_tateAlgebra hG hc hc1.le
  have hcz1 : ∀ n : ℕ, ‖c * z ^ n‖ = 1 := fun n => by rw [norm_mul, norm_pow, hz1, hc1]; simp
  choose Gq hGq using fun n : ℕ => exists_norm_sub_evalIntegral_lt_one_of_mem_tateAlgebra hG (hcz n) (hcz1 n).le
  have hzg1 : ‖z * g‖ ≤ 1 := by rw [norm_mul, hz1, hg1, one_mul]
  have hred : ∀ n : ℕ, residueReduction Gc * residueReduction Gf ^ n = residueReduction (Gq n) * residueReduction Gg ^ n := by
    intro n
    have hlt : ‖evalIntegral P w (Gc * Gf ^ n - Gq n * Gg ^ n)‖ < 1 := by
      have e : evalIntegral P w (Gc * Gf ^ n - Gq n * Gg ^ n) = (evalIntegral P w Gc - c) * f ^ n
          + c * (f ^ n - (z * g) ^ n) + (c * z ^ n - evalIntegral P w (Gq n)) * g ^ n := by
        simp only [evalIntegral_sub, evalIntegral_mul, evalIntegral_pow, hGf, hGg]; ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_mul, norm_pow, norm_sub_rev]
          exact lt_of_le_of_lt
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hf1)) hGc
        · rw [norm_mul, hc1, one_mul]
          exact lt_of_le_of_lt (norm_pow_sub_pow_le_norm_sub hf1 hzg1 n) (by rw [norm_sub_rev]; exact hgf)
      · rw [norm_mul, norm_pow, hg1, one_pow, mul_one]
        exact hGq n
    have h2 := (norm_evalIntegral_lt_one_iff hG _).1 hlt
    simp only [residueReduction, map_sub, map_mul, map_pow] at h2
    exact sub_eq_zero.1 h2
  have hgne : residueReduction Gg ≠ 0 := fun h0 => by
    have := (norm_evalIntegral_lt_one_iff hG Gg).2 h0
    rw [hGg, hg1] at this
    exact lt_irrefl _ this
  have hcne : residueReduction Gc ≠ 0 := fun h0 => by
    have h1 := (norm_evalIntegral_lt_one_iff hG Gc).2 h0
    have h2 : ‖evalIntegral P w Gc‖ = ‖c‖ := norm_eq_of_norm_sub_lt (by rw [hc1]; exact hGc)
    rw [h2, hc1] at h1
    exact lt_irrefl _ h1
  have hdvd : residueReduction Gg ∣ residueReduction Gf := dvd_of_pow_dvd_mul_pow (residueReduction Gc) hcne _ (residueReduction Gg) (residueReduction Gf) le_rfl hgne
    fun n => ⟨residueReduction (Gq n), by rw [hred n, mul_comm]⟩
  obtain ⟨Qb, hQb⟩ := hdvd
  obtain ⟨GQ, hGQ⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Qb
  have hr0 : residueReduction (Gf - Gg * GQ) = 0 := by
    have e : residueReduction (Gf - Gg * GQ) = residueReduction Gf - residueReduction Gg * residueReduction GQ := by simp only [residueReduction, map_sub, map_mul]
    rw [e, show residueReduction GQ = Qb from hGQ, ← hQb, sub_self]
  have hlt2 := (norm_evalIntegral_lt_one_iff hG _).2 hr0
  rw [evalIntegral_sub, evalIntegral_mul, hGf, hGg] at hlt2
  refine ⟨GQ, ?_⟩
  calc ‖z - evalIntegral P w GQ‖ = ‖g * (z - evalIntegral P w GQ)‖ := by rw [norm_mul, hg1, one_mul]
    _ = ‖(z * g - f) + (f - g * evalIntegral P w GQ)‖ := by congr 1; ring
    _ < 1 := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hgf hlt2)

theorem exists_norm_sub_eval₂_lt_norm_of_mul_pow_mem (hG : IsGaussVariables P w) (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {z c : H} (hz : z ∈ Pc) (hz0 : z ≠ 0)
    (hc : c ∈ tateAlgebra P w) (hc0 : c ≠ 0) (hcz : ∀ n : ℕ, c * z ^ n ∈ tateAlgebra P w) :
    ∃ A : MvPolynomial (Fin m) P, ‖z - MvPolynomial.eval₂ P.subtype w A‖ < ‖z‖ := by
  obtain ⟨π, hπP, hπ⟩ := hnorm ‖z‖ (norm_nonneg _)
  obtain ⟨σ, hσP, hσ⟩ := hnorm ‖c‖ (norm_nonneg _)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hπ
    exact hz0 (norm_eq_zero.1 hπ.symm)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hσ
    exact hc0 (norm_eq_zero.1 hσ.symm)
  have hTT : ∀ x ∈ P, x ∈ tateAlgebra P w := fun x hx => polynomialValues_le_tateAlgebra (mem_polynomialValues_of_mem hx)
  have hz' : z * π⁻¹ ∈ Pc := Pc.mul_mem hz (subfield_subset_closure_adjoinVariables hPc (P.inv_mem hπP))
  have hz1 : ‖z * π⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hπ, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0)]
  have hc' : c * σ⁻¹ ∈ tateAlgebra P w := (tateAlgebra P w).mul_mem hc (hTT _ (P.inv_mem hσP))
  have hc1 : ‖c * σ⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hσ, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc0)]
  have hcz' : ∀ n : ℕ, c * σ⁻¹ * (z * π⁻¹) ^ n ∈ tateAlgebra P w := by
    intro n
    have e : c * σ⁻¹ * (z * π⁻¹) ^ n = (c * z ^ n) * (σ⁻¹ * π⁻¹ ^ n) := by ring
    rw [e]
    exact (tateAlgebra P w).mul_mem (hcz n) ((tateAlgebra P w).mul_mem (hTT _ (P.inv_mem hσP))
      ((tateAlgebra P w).pow_mem (hTT _ (P.inv_mem hπP)) n))
  obtain ⟨G, hG'⟩ := exists_norm_sub_evalIntegral_lt_one_of_mul_pow_mem hG hnorm hPc hz' hz1 hc' hc1 hcz'
  refine ⟨MvPolynomial.C ⟨π, hπP⟩ * MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype G, ?_⟩
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← evalIntegral_eq_eval₂_map]
  have e : z - (P.subtype ⟨π, hπP⟩) * evalIntegral P w G = π * (z * π⁻¹ - evalIntegral P w G) := by
    show z - π * evalIntegral P w G = _
    field_simp
  rw [e, norm_mul, hπ]
  exact mul_lt_of_lt_one_right (norm_pos_iff.2 hz0) hG'

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end IntegralEvaluationApproximation

section BoundedDenominators

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def normedAlgebraSubfield (P : Subfield H) : NormedAlgebra P H :=
  { (inferInstance : Algebra P H) with
    norm_smul_le := fun c x => by rw [Algebra.smul_def, norm_mul]; rfl }

noncomputable def boundedDenominators (P : Subfield H) (w : Fin m → H) (Pc : Subfield H)
    (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) : Subalgebra P H where
  carrier := {z | z ∈ Pc ∧ ∃ c ∈ tateAlgebra P w, c ≠ 0 ∧ ∀ n : ℕ, c * z ^ n ∈ tateAlgebra P w}
  mul_mem' := by
    rintro z1 z2 ⟨h1, c1, hc1, hc10, hn1⟩ ⟨h2, c2, hc2, hc20, hn2⟩
    refine ⟨Pc.mul_mem h1 h2, c1 * c2, (tateAlgebra P w).mul_mem hc1 hc2, mul_ne_zero hc10 hc20, fun n => ?_⟩
    have e : c1 * c2 * (z1 * z2) ^ n = (c1 * z1 ^ n) * (c2 * z2 ^ n) := by ring
    rw [e]; exact (tateAlgebra P w).mul_mem (hn1 n) (hn2 n)
  add_mem' := by
    rintro z1 z2 ⟨h1, c1, hc1, hc10, hn1⟩ ⟨h2, c2, hc2, hc20, hn2⟩
    refine ⟨Pc.add_mem h1 h2, c1 * c2, (tateAlgebra P w).mul_mem hc1 hc2, mul_ne_zero hc10 hc20, fun n => ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine (tateAlgebra P w).sum_mem fun k _ => ?_
    have e : c1 * c2 * (z1 ^ k * z2 ^ (n - k) * (n.choose k : H))
        = (c1 * z1 ^ k) * (c2 * z2 ^ (n - k)) * (n.choose k : H) := by ring
    rw [e]
    exact (tateAlgebra P w).mul_mem ((tateAlgebra P w).mul_mem (hn1 k) (hn2 _)) (natCast_mem (tateAlgebra P w) _)
  algebraMap_mem' := by
    intro c
    refine ⟨subfield_subset_closure_adjoinVariables hPc c.2, 1, (tateAlgebra P w).one_mem, one_ne_zero, fun n => ?_⟩
    rw [one_mul]
    exact (tateAlgebra P w).pow_mem (polynomialValues_le_tateAlgebra (mem_polynomialValues_of_mem c.2)) n

theorem mem_tateAlgebra_of_mul_pow_mem (hP3 : FiberSystems.ApproxByPolynomialsOfLeadingForms.{u}) (hG : IsGaussVariables P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {x c : H} (hx : x ∈ Pc)
    (hc : c ∈ tateAlgebra P w) (hc0 : c ≠ 0) (hcx : ∀ n : ℕ, c * x ^ n ∈ tateAlgebra P w) : x ∈ tateAlgebra P w := by
  letI := normedAlgebraSubfield P
  have hR : x ∈ boundedDenominators P w Pc hPc := ⟨hx, c, hc, hc0, hcx⟩
  have hcl : x ∈ closure (IntermediateField.adjoin P (Set.range w) : Set H) := by
    have h1 : (adjoinVariables P w : Set H) ⊆ (IntermediateField.adjoin P (Set.range w) : Set H) := by
      have : adjoinVariables P w ≤ (IntermediateField.adjoin P (Set.range w)).toSubfield := by
        refine sup_le (fun p hp => ?_) (Subfield.closure_le.2 (IntermediateField.subset_adjoin _ _))
        exact IntermediateField.algebraMap_mem _ (⟨p, hp⟩ : P)
      exact this
    have : x ∈ closure (adjoinVariables P w : Set H) := by rw [← hPc]; exact hx
    exact closure_mono h1 this
  have key := hP3 P H m w (boundedDenominators P w Pc hPc)
    (fun a => ⟨hG.1 a, polynomialValues_subset_adjoinVariables.trans (subset_closure.trans hPc.symm.subset) (apply_mem_polynomialValues a),
      1, (tateAlgebra P w).one_mem, one_ne_zero, fun n => by
        rw [one_mul]; exact (tateAlgebra P w).pow_mem (polynomialValues_le_tateAlgebra (apply_mem_polynomialValues a)) n⟩)
    (fun r hr => by obtain ⟨y, hy, hy'⟩ := hnorm r hr; exact ⟨⟨y, hy⟩, hy'⟩)
    (fun G I => norm_coeff_le_norm_eval₂_of_isGaussVariables hG G I)
    (fun z hz hz0 => by
      obtain ⟨hzP, c', hc', hc'0, hcz'⟩ := hz
      obtain ⟨A, hA⟩ := exists_norm_sub_eval₂_lt_norm_of_mul_pow_mem hG hnorm hPc hzP hz0 hc' hc'0 hcz'
      exact ⟨A, hA⟩)
    x hR hcl
  show x ∈ closure (polynomialValues P w : Set H)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨G, hG'⟩ := key ε hε
  exact ⟨_, ⟨G, rfl⟩, by rw [dist_eq_norm]; exact hG'⟩

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end BoundedDenominators

section TateFractionField

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def tateFractionField (P : Subfield H) (w : Fin m → H) : Subfield H := Subfield.closure (tateAlgebra P w : Set H)

lemma mem_tateFractionField_of_mem_tateAlgebra {x : H} (hx : x ∈ tateAlgebra P w) : x ∈ tateFractionField P w := Subfield.subset_closure hx

lemma mem_tateFractionField_of_mem_adjoinVariables {x : H} (hx : x ∈ adjoinVariables P w) : x ∈ tateFractionField P w := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_div_eq_of_mem_adjoinVariables hx
  exact (tateFractionField P w).div_mem (mem_tateFractionField_of_mem_tateAlgebra (polynomialValues_le_tateAlgebra ha)) (mem_tateFractionField_of_mem_tateAlgebra (polynomialValues_le_tateAlgebra hb))

lemma tateFractionField_le_closure_adjoinVariables {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) :
    tateFractionField P w ≤ Pc := Subfield.closure_le.2 (tateAlgebra_subset_closure_adjoinVariables hPc)

lemma exists_div_ne_zero_eq_of_mem_adjoinVariables {r : H} (hr : r ∈ adjoinVariables P w) :
    ∃ a ∈ polynomialValues P w, ∃ d ∈ polynomialValues P w, d ≠ 0 ∧ a / d = r := by
  obtain ⟨a, ha, d, hd, rfl⟩ := exists_div_eq_of_mem_adjoinVariables hr
  by_cases hd0 : d = 0
  · exact ⟨0, (polynomialValues P w).zero_mem, 1, (polynomialValues P w).one_mem, one_ne_zero, by rw [hd0]; simp⟩
  · exact ⟨a, ha, d, hd, hd0, rfl⟩

lemma mem_subring_of_mem_tateAlgebra (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w) {A : Subring H}
    (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A) {x : H} (hx : x ∈ tateAlgebra P w) : x ∈ A :=
  hTA x _ (memTateAlgebra_norm_of_mem_tateAlgebra hP hG hx)

theorem exists_approx_relation_in_tateFractionField {s : ℕ} {κ : Type} [Fintype κ] (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    (t : κ → H) (ht : ∀ k, t k ∈ A ∧ ‖t k‖ ≤ 1) (γ : Fin s ⊕ κ → H) (hγP : ∀ j, γ j ∈ Pc)
    (hγ : ∑ j, γ j * Sum.elim b t j = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin s ⊕ κ → H, (∀ j, r j ∈ tateFractionField P w ∧ r j ∈ Pc) ∧ ∑ j, r j * Sum.elim b t j = 0 ∧
      ∀ j, ‖r j - γ j‖ < ε := by
  classical
  set z := Sum.elim b t with hz
  have hzA : ∀ j, z j ∈ A ∧ ‖z j‖ ≤ 1 := by
    rintro (l | k)
    · exact hb l
    · exact ht k
  have hδ : 0 < ε / 2 := half_pos hε
  have hq : ∀ j, ∃ q ∈ adjoinVariables P w, ‖γ j - q‖ < ε / 2 := by
    intro j
    have : γ j ∈ closure (adjoinVariables P w : Set H) := by rw [← hPc]; exact hγP j
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 this _ hδ
    exact ⟨q, hq, by rwa [← dist_eq_norm]⟩
  choose q hqR hqγ using hq
  choose a ha d hd hd0 had using fun j => exists_div_ne_zero_eq_of_mem_adjoinVariables (hqR j)
  set D := ∏ j, d j with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hd0 j
  have hDT : D ∈ tateAlgebra P w := (tateAlgebra P w).prod_mem fun j _ => polynomialValues_le_tateAlgebra (hd j)
  have hDq : ∀ j, D * q j ∈ tateAlgebra P w := by
    intro j
    have e : D * q j = a j * ∏ k ∈ Finset.univ.erase j, d k := by
      rw [hD, ← had j, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)]
      field_simp [hd0 j]
    rw [e]
    exact (tateAlgebra P w).mul_mem (polynomialValues_le_tateAlgebra (ha j)) ((tateAlgebra P w).prod_mem fun k _ => polynomialValues_le_tateAlgebra (hd k))
  set u := ∑ j, q j * z j with hu
  have hDu : D * u ∈ A := by
    rw [hu, Finset.mul_sum]
    refine A.sum_mem fun j _ => ?_
    rw [← mul_assoc]
    exact A.mul_mem (mem_subring_of_mem_tateAlgebra hP hG hTA (hDq j)) (hzA j).1
  have hu_le : ‖u‖ ≤ ε / 2 := by
    have e : u = ∑ j, (q j - γ j) * z j := by
      rw [hu]; simp only [sub_mul, Finset.sum_sub_distrib, hγ, sub_zero]
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun j _ => ?_
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hzA j).2).trans (hqγ j).le
  obtain ⟨S, hS, hSe⟩ := hctl _ hDu
  have hST : ∀ l, S l ∈ tateAlgebra P w := fun l => mem_tateAlgebra_of_memTateAlgebra hG.1 (hS l)
  have hSle : ∀ l, ‖S l / D‖ ≤ ε / 2 := by
    intro l
    rw [norm_div]
    have h1 := norm_le_of_memTateAlgebra hG.1 (hS l)
    rw [norm_mul] at h1
    have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD0
    rw [div_le_iff₀ hDn]
    calc ‖S l‖ ≤ ‖D‖ * ‖u‖ := h1
      _ ≤ ε / 2 * ‖D‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu_le hDn.le
  set corr : Fin s ⊕ κ → H := Sum.elim (fun l => S l / D) (fun _ => 0) with hcorr
  refine ⟨fun j => q j - corr j, fun j => ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · refine (tateFractionField P w).sub_mem (mem_tateFractionField_of_mem_adjoinVariables (hqR j)) ?_
    rcases j with l | k
    · exact (tateFractionField P w).div_mem (mem_tateFractionField_of_mem_tateAlgebra (hST l)) (mem_tateFractionField_of_mem_tateAlgebra hDT)
    · exact (tateFractionField P w).zero_mem
  · refine Pc.sub_mem (tateFractionField_le_closure_adjoinVariables hPc (mem_tateFractionField_of_mem_adjoinVariables (hqR j))) ?_
    rcases j with l | k
    · exact Pc.div_mem (tateAlgebra_subset_closure_adjoinVariables hPc (hST l)) (tateAlgebra_subset_closure_adjoinVariables hPc hDT)
    · exact Pc.zero_mem
  · have e1 : ∑ j, corr j * z j = u := by
      rw [Fintype.sum_sum_type]
      simp only [hcorr, hz, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      have : ∑ l, S l / D * b l = (∑ l, S l * b l) / D := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hSe]; field_simp
    simp only [sub_mul, Finset.sum_sub_distrib, e1, ← hu, sub_self]
  · have e : q j - corr j - γ j = (q j - γ j) + -corr j := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_sub_rev]; exact (hqγ j).trans (half_lt_self hε)
    · rw [norm_neg]
      rcases j with l | k
      · exact lt_of_le_of_lt (hSle l) (half_lt_self hε)
      · simp [hcorr, hε]

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end TateFractionField

section TateFractionRelations

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable abbrev nontriviallyNormedFieldOfClosure (Pc : Subfield H) (x : H) (hx : x ∈ Pc) (h2 : 1 < ‖x‖) :
    NontriviallyNormedField Pc :=
  { SubfieldClass.toNormedField Pc with non_trivial := ⟨⟨x, hx⟩, h2⟩ }

noncomputable def tateFractionFieldInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Subfield Pc :=
  (tateFractionField P w).comap Pc.subtype

def fractionRelations {ι : Type} [Fintype ι] (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) (z : ι → H) :
    Set (ι → Pc) :=
  {v | (∀ j, ((v j : Pc) : H) ∈ tateFractionField P w) ∧ ∑ j, ((v j : Pc) : H) * z j = 0}

theorem mem_span_fractionRelations_of_sum_mul_eq_zero {s : ℕ} {κ : Type} [Fintype κ] (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    (t : κ → H) (ht : ∀ k, t k ∈ A ∧ ‖t k‖ ≤ 1) (γ : Fin s ⊕ κ → Pc)
    (hγ : ∑ j, ((γ j : Pc) : H) * Sum.elim b t j = 0) :
    γ ∈ Submodule.span Pc (fractionRelations P w Pc (Sum.elim b t)) := by
  obtain ⟨x, hxP, hx2⟩ := hnorm 2 (by norm_num)
  have hcl0 : IsClosed (Pc : Set H) := by rw [hPc]; exact isClosed_closure
  have h2 : 1 < ‖x‖ := by rw [hx2]; norm_num
  letI := nontriviallyNormedFieldOfClosure Pc x (subfield_subset_closure_adjoinVariables hPc hxP) h2
  haveI : CompleteSpace Pc := by exact hcl0.completeSpace_coe
  have hcl := Submodule.closed_of_finiteDimensional (Submodule.span Pc (fractionRelations P w Pc (Sum.elim b t)))
  refine hcl.closure_subset ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hrz, hrγ⟩ := exists_approx_relation_in_tateFractionField hP hG hPc hb hTA hctl t ht (fun j => (γ j : H))
    (fun j => (γ j).2) hγ hε
  refine ⟨fun j => ⟨r j, (hr j).2⟩, Submodule.subset_span ⟨fun j => (hr j).1, hrz⟩, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro j
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  exact hrγ j

theorem sum_retraction_mul_eq_zero_of_mem_span_fractionRelations {ι : Type} [Fintype ι] {Pc : Subfield H} (z : ι → H)
    (l : Pc →ₗ[tateFractionFieldInClosure P w Pc] tateFractionFieldInClosure P w Pc) (γ : ι → Pc)
    (hγ : γ ∈ Submodule.span Pc (fractionRelations P w Pc z)) :
    ∑ j, (((l (γ j) : Pc) : H)) * z j = 0 := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hγ
  have hg : ∀ k j, (((g k : ι → Pc) j : Pc) : H) ∈ tateFractionField P w := fun k j => (g k).2.1 j
  have hg2 : ∀ k, ∑ j, ((((g k : ι → Pc) j : Pc) : H)) * z j = 0 := fun k => (g k).2.2
  have hγj : ∀ j, γ j = ∑ k, (⟨(g k : ι → Pc) j, hg k j⟩ : tateFractionFieldInClosure P w Pc) • f k := by
    intro j
    rw [← hfg, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Subfield.smul_def, smul_eq_mul, mul_comm]
  have hl : ∀ j, (((l (γ j) : Pc) : H)) =
      ∑ k, (((g k : ι → Pc) j : Pc) : H) * (((l (f k) : Pc) : H)) := by
    intro j
    rw [hγj j, map_sum]
    simp only [map_smul, smul_eq_mul]
    push_cast
    rfl
  simp only [hl, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have e : ∑ j, (((g k : ι → Pc) j : Pc) : H) * (((l (f k) : Pc) : H)) * z j
      = (((l (f k) : Pc) : H)) * ∑ j, (((g k : ι → Pc) j : Pc) : H) * z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hg2 k, mul_zero]

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end TateFractionRelations
