module

public import Desingularization.OrthogonalPBasis.OrthogonalPowExpansion
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

section PthRootNorm

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_sub_le_max {M : Type u} [NormedField M] [IsUltrametricDist M] (x y : M) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [← sub_eq_add_neg, norm_neg] at this

noncomputable def pthRoot (p : ℕ) (r : ℝ) : ℝ := r ^ ((p : ℝ)⁻¹)

lemma pthRoot_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ pthRoot p r := Real.rpow_nonneg hr _

lemma le_pthRoot_iff {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : t ≤ pthRoot p r ↔ t ^ p ≤ r := by
  have e : pthRoot p r ^ p = r := Real.rpow_inv_natCast_pow hr hp.out.ne_zero
  conv_rhs => rw [← e]
  exact (pow_le_pow_iff_left₀ ht (pthRoot_nonneg hr) hp.out.ne_zero).symm

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [CharP C p]
  (f : C →+* M) {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → C)

lemma map_sum_basisMonomial_mul_pow (c : (σ → Fin p) → C) :
    f (∑ I, (∏ m, z m ^ (I m : ℕ)) * c I ^ p) = ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * f (c I) ^ p := by
  simp [map_sum, map_mul, map_prod, map_pow]

lemma norm_pow_le_norm_sum_mul_pow (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthonormalPBasis p z)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) (a : (σ → Fin p) → M) (J : σ → Fin p) :
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p‖ := by
  have : CharP M p := charP_of_injective_ringHom f.injective p
  have hfz : ∀ m, ‖f (z m)‖ ≤ 1 := fun m => by rw [hf]; exact norm_le_one_of_isOrthonormalPBasis hp.out.pos hz m
  obtain ⟨J', -, hJ'⟩ := Finset.exists_max_image Finset.univ (fun I => ‖a I‖)
    ⟨fun _ => ⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
  by_cases h0 : a J' = 0
  · have : a J = 0 := by
      have := hJ' J (Finset.mem_univ _); rw [h0, norm_zero] at this
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    rw [this, norm_zero, zero_pow hp.out.ne_zero]; exact norm_nonneg _
  set b : (σ → Fin p) → M := fun I => a I / a J' with hb
  have hb1 : ∀ I, ‖b I‖ ≤ 1 := fun I => by
    rw [hb, norm_div, div_le_one (norm_pos_iff.mpr h0)]; exact hJ' I (Finset.mem_univ _)
  have happ : ∀ I, ∃ c : C, ‖b I - f c‖ < 1 ∧ (I = J' → c = 1) := by
    intro I
    by_cases hI : I = J'
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [hI, hb]; simp [div_self h0]
    · by_cases hbI : b I = 0
      · exact ⟨0, by simp [hbI], fun h => absurd h hI⟩
      · obtain ⟨c, hc⟩ := himm (b I) hbI
        exact ⟨c, lt_of_lt_of_le hc (hb1 I), fun h => absurd h hI⟩
  choose c hc1 hc2 using happ
  set Sb := ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * b I ^ p
  have hSc : 1 ≤ ‖∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * f (c I) ^ p‖ := by
    rw [← map_sum_basisMonomial_mul_pow, hf]
    have := (hz.2 c J').1
    rwa [hc2 J' rfl, norm_one, one_pow] at this
  have hdiff : ‖Sb - ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * f (c I) ^ p‖ < 1 := by
    have e := sum_basisMonomial_mul_sub_pow (p := p) (k := 1) (fun m => f (z m)) b (fun I => f (c I))
    simp only [pow_one, basisMonomial] at e
    rw [← e]
    obtain ⟨I, -, hI⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.univ_nonempty (α := σ → Fin p))
      (fun I => (∏ m, f (z m) ^ (I m : ℕ)) * (b I - f (c I)) ^ p)
    refine lt_of_le_of_lt hI ?_
    rw [norm_mul, norm_pow]
    calc ‖∏ m, f (z m) ^ (I m : ℕ)‖ * ‖b I - f (c I)‖ ^ p ≤ 1 * ‖b I - f (c I)‖ ^ p :=
          mul_le_mul_of_nonneg_right (norm_basisMonomial_le_one hfz I) (pow_nonneg (norm_nonneg _) _)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) (hc1 I) hp.out.ne_zero
  have hSb : 1 ≤ ‖Sb‖ := by
    by_contra hlt
    push Not at hlt
    have := norm_sub_le_max Sb (Sb - ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * f (c I) ^ p)
    rw [sub_sub_cancel] at this
    have := lt_of_le_of_lt this (max_lt hlt hdiff)
    linarith
  have hsum : ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p = a J' ^ p * Sb := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hb]; simp only; rw [div_pow]; field_simp
  rw [hsum, norm_mul, norm_pow]
  calc ‖a J‖ ^ p ≤ ‖a J'‖ ^ p := pow_le_pow_left₀ (norm_nonneg _) (hJ' J (Finset.mem_univ _)) _
    _ = ‖a J'‖ ^ p * 1 := (mul_one _).symm
    _ ≤ ‖a J'‖ ^ p * ‖Sb‖ := mul_le_mul_of_nonneg_left hSb (pow_nonneg (norm_nonneg _) _)

end

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

end PthRootNorm

section IsometricPBasisMap

open Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {C M : Type u} [NormedField C] [NormedField M] [IsUltrametricDist M] [CharP C p]
  (f : C →+* M) {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → C)

theorem exists_eq_sum_mul_pow_of_isometry (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthonormalPBasis p z) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) (x : M) :
    ∃ a : (σ → Fin p) → M, x = ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p := by
  have : CharP M p := charP_of_injective_ringHom f.injective p
  have hfz : ∀ m, ‖f (z m)‖ ≤ 1 := fun m => by rw [hf]; exact norm_le_one_of_isOrthonormalPBasis hp.out.pos hz m
  let Φ : ((σ → Fin p) → M) → M := fun a => ∑ I, (∏ m, f (z m) ^ (I m : ℕ)) * a I ^ p
  have hsub : ∀ a a', Φ a - Φ a' = Φ (fun I => a I - a' I) := fun a a' => by
    have e := sum_basisMonomial_mul_sub_pow (p := p) (k := 1) (fun m => f (z m)) a a'
    simp only [pow_one, basisMonomial] at e
    exact e.symm
  have hadd : ∀ a a', Φ (fun I => a I + a' I) = Φ a + Φ a' := fun a a' => by
    have e := sum_basisMonomial_mul_add_pow (p := p) (k := 1) (fun m => f (z m)) a a'
    simp only [pow_one, basisMonomial] at e
    exact e
  let r : ((σ → Fin p) → M) → ℝ := fun a => ‖x - Φ a‖
  have hr0 : ∀ a, 0 ≤ r a := fun a => norm_nonneg _
  have hpair : ∀ a a' I, ‖a I - a' I‖ ^ p ≤ max (r a) (r a') := by
    intro a a' I
    have h1 := norm_pow_le_norm_sum_mul_pow f z hf hz himm (fun I => a I - a' I) I
    refine h1.trans ?_
    change ‖Φ (fun I => a I - a' I)‖ ≤ _
    rw [← hsub]
    have : Φ a - Φ a' = (x - Φ a') - (x - Φ a) := by ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (le_of_eq (max_comm _ _))
  have hy : ∀ I, ∃ y : M, ∀ a, ‖y - a I‖ ^ p ≤ r a := by
    intro I
    obtain ⟨y, hy⟩ := hsph (Set.range fun a => (a I, pthRoot p (r a)))
      ⟨_, fun _ => 0, rfl⟩ (by
        rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
        have hd := hpair a a' I
        rcases le_total (r a) (r a') with h | h
        · refine ⟨a I, Metric.mem_closedBall_self (pthRoot_nonneg (hr0 a)), ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, le_pthRoot_iff (hr0 a') (norm_nonneg _)]
          exact hd.trans (max_le h le_rfl)
        · refine ⟨a' I, ?_, Metric.mem_closedBall_self (pthRoot_nonneg (hr0 a'))⟩
          rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub,
            le_pthRoot_iff (hr0 a) (norm_nonneg _)]
          exact hd.trans (max_le le_rfl h))
    refine ⟨y, fun a => ?_⟩
    have := Set.mem_iInter₂.mp hy _ ⟨a, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, le_pthRoot_iff (hr0 a) (norm_nonneg _)] at this
    exact this
  choose y hy using hy
  have hbest : ∀ a, r y ≤ r a := by
    intro a
    have h1 : ‖Φ y - Φ a‖ ≤ r a := by
      rw [hsub]
      exact norm_sum_basisMonomial_mul_pow_le (q := p) (z := fun m => f (z m)) hfz (fun I => y I - a I) (hr0 a)
        (fun I => hy I a)
    have : x - Φ y = (x - Φ a) - (Φ y - Φ a) := by ring
    change ‖x - Φ y‖ ≤ r a
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le le_rfl h1)
  refine ⟨y, ?_⟩
  by_contra hne
  have hd : x - Φ y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨c, hc⟩ := himm _ hd
  obtain ⟨e, he⟩ := hz.1 c
  have hfc : f c = Φ (fun I => f (e I)) := by rw [he, map_sum_basisMonomial_mul_pow]
  have h2 := hbest (fun I => y I + f (e I))
  change ‖x - Φ y‖ ≤ ‖x - Φ (fun I => y I + f (e I))‖ at h2
  rw [hadd, ← hfc, ← sub_sub] at h2
  linarith

theorem isOrthonormalPBasis_map_of_isometry (hf : ∀ x, ‖f x‖ = ‖x‖) (hz : IsOrthonormalPBasis p z) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - f c‖ < ‖x‖) : IsOrthonormalPBasis p fun s => f (z s) :=
  ⟨exists_eq_sum_mul_pow_of_isometry f z hf hz hsph himm, fun a J => ⟨norm_pow_le_norm_sum_mul_pow f z hf hz himm a J,
    fun m => by rw [hf]; exact norm_le_one_of_isOrthonormalPBasis hp.out.pos hz m⟩⟩

end

end Desingularization.PowerSeriesHomomorphisms.OrthonormalPBasis

end IsometricPBasisMap
