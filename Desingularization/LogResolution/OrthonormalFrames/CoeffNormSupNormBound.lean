module

public import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation
public import Desingularization.CompleteValuedFields.IntegralSeries

@[expose] public section

section ExactRepresentation

section ApproximateRepresentation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := IsRestricted.hasBoundedCoeffs hf

lemma supNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) F) {θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.supNorm (f i) ≤ θ) : Desingularization.NonarchimedeanAnalysis.supNorm (∑ i ∈ s, f i) ≤ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hθ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hb a (Finset.mem_insert_self a s))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i hi => hb i (Finset.mem_insert_of_mem hi))).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => hb i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi))))

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) F)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries (Fin m) F))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma comp_smul (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (a : F) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (a • f) = a • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := by
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, map_smul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, smul_eq_mul, ← tsum_mul_left]
  congr 1; ext I; rw [map_smul, smul_eq_mul, mul_assoc]

lemma isRestricted_X_pow_mul (l : Fin m) {g : MvPowerSeries (Fin m) F} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted ((X l : MvPowerSeries (Fin m) F) ^ n * g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ', mul_assoc]; exact isRestricted_mul (isRestricted_X l) ih

lemma isRestricted_monomial (J : Fin m →₀ ℕ) (a : F) : Desingularization.NonarchimedeanAnalysis.IsRestricted (monomial J a : MvPowerSeries (Fin m) F) := by
  rw [← MvPolynomial.coe_monomial]; exact isRestricted_coe _

variable [CompleteSpace F]

lemma comp_sum {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {ι : Type*} (s : Finset ι)
    (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_add hτ (h a (Finset.mem_insert_self a s))
        (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

variable {ι : Type} [Fintype ι]

def IsApproxRepresented (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (θ : ℝ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : Prop :=
  ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, (∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c u) ≤ 1) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (g - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u) ≤ θ

variable {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u))
include hτ hτR hb

lemma isRestricted_sum_comp_mul (c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (hc : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u) :=
  isRestricted_sum _ _ fun u _ => isRestricted_mul (isRestricted_comp hτ hτR (hc u)) (hb u)

lemma isApproxRepresented_X_mul {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, IsApproxRepresented τ b θ (X l * b u)) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F}
    (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hr : IsApproxRepresented τ b θ g) (l : Fin m) : IsApproxRepresented τ b θ (X l * g) := by
  classical
  obtain ⟨c, hc, he⟩ := hr
  choose d hd he' using hstep l
  have hcd : ∀ u t, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u * d u t) := fun u t => isRestricted_mul (hc u).1 (hd u t).1
  refine ⟨fun t => ∑ u, c u * d u t, fun t => ⟨isRestricted_sum _ _ fun u _ => hcd u t,
    supNorm_sum_le _ _ zero_le_one (fun u _ => hasBoundedCoeffs_of_isRestricted (hcd u t)) fun u _ =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_isRestricted (hc u).1) (hasBoundedCoeffs_of_isRestricted (hd u t).1)).trans (by
        nlinarith [(hc u).2, (hd u t).2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (c u), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (d u t)])⟩, ?_⟩
  set cc : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun u => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u)
  set T : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun u => ∑ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d u t) * b t
  have h0 : ∀ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ u, c u * d u t) = ∑ u, cc u * Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d u t) := fun t => by
    rw [comp_sum hτ _ _ fun u _ => hcd u t]
    exact Finset.sum_congr rfl fun u _ => comp_mul hτ (hc u).1 (hd u t).1
  have h1 : X l * ∑ u, cc u * b u = ∑ u, cc u * (X l * b u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ u, c u * d u t) * b t = ∑ u, cc u * T u := by
    simp_rw [h0, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [T]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 : ∑ u, cc u * (X l * b u - T u) = ∑ u, cc u * (X l * b u) - ∑ u, cc u * T u := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have key : X l * g - ∑ t, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ u, c u * d u t) * b t =
      X l * (g - ∑ u, cc u * b u) + ∑ u, cc u * (X l * b u - T u) := by
    linear_combination h1 - h2 - h3
  rw [key]
  have hR1 : Desingularization.NonarchimedeanAnalysis.IsRestricted (g - ∑ u, cc u * b u) := isRestricted_sub hg (isRestricted_sum_comp_mul hτ hτR hb c fun u => (hc u).1)
  have hR2 : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (X l * b u - T u) := fun u =>
    isRestricted_sub (isRestricted_mul (isRestricted_X l) (hb u)) (isRestricted_sum_comp_mul hτ hτR hb _ fun t => (hd u t).1)
  have hCoeffRestricted : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (cc u) := fun u => isRestricted_comp hτ hτR (hc u).1
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_of_isRestricted (isRestricted_mul (isRestricted_X l) hR1))
    (hasBoundedCoeffs_of_isRestricted (isRestricted_sum _ _ fun u _ => isRestricted_mul (hCoeffRestricted u) (hR2 u)))).trans (max_le ?_ ?_)
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l) (hasBoundedCoeffs_of_isRestricted hR1), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X, one_mul]; exact he
  · refine supNorm_sum_le _ _ hθ (fun u _ => hasBoundedCoeffs_of_isRestricted (isRestricted_mul (hCoeffRestricted u) (hR2 u))) fun u _ => ?_
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_isRestricted (hCoeffRestricted u)) (hasBoundedCoeffs_of_isRestricted (hR2 u))).trans ?_
    have a1 : Desingularization.NonarchimedeanAnalysis.supNorm (cc u) ≤ 1 := (Desingularization.LogResolution.FiberSystems.TranslationComposition.supNorm_comp_le hτ (hasBoundedCoeffs_of_isRestricted (hc u).1)).trans (hc u).2
    have a2 : Desingularization.NonarchimedeanAnalysis.supNorm (X l * b u - T u) ≤ θ := he' u
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (cc u), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (X l * b u - T u)]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end ApproximateRepresentation

section MonomialApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u))
include hτ hτR hb

lemma isApproxRepresented_X_pow_mul {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, IsApproxRepresented τ b θ (X l * b u)) (l : Fin m)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hr : IsApproxRepresented τ b θ g) (n : ℕ) : IsApproxRepresented τ b θ (X l ^ n * g) := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact isApproxRepresented_X_mul hτ hτR hb hθ hstep (isRestricted_X_pow_mul l hg n) ih l

lemma isApproxRepresented_monomial {θ : ℝ} (hθ : 0 ≤ θ) (hstep : ∀ l u, IsApproxRepresented τ b θ (X l * b u))
    (h1 : IsApproxRepresented τ b θ 1) (J : Fin m →₀ ℕ) : IsApproxRepresented τ b θ (monomial J (1 : F)) := by
  induction J using Finsupp.induction with
  | zero => simpa using h1
  | single_add a n f _ _ ih =>
    have : (monomial (Finsupp.single a n + f) (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = X a ^ n * monomial f 1 := by
      rw [X_pow_eq, monomial_mul_monomial, one_mul]
    rw [this]
    exact isApproxRepresented_X_pow_mul hτ hτR hb hθ hstep a (isRestricted_monomial f 1) ih n

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u))

omit [CompleteSpace F] in
lemma coe_eq_sum_monomial (p : MvPolynomial (Fin m) F) :
    (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ J ∈ p.support, p.coeff J • (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) := by
  classical
  ext I
  rw [MvPolynomial.coeff_coe, map_sum]
  simp only [map_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact MvPolynomial.notMem_support_iff.1 h

include hτ hτR hb

lemma exists_approx_sum_comp_mul {θ : ℝ} (hθ : 0 < θ) (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F)))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, (∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c u) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u) ≤ θ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  by_cases h0 : Desingularization.NonarchimedeanAnalysis.supNorm f = 0
  · refine ⟨0, fun u => ⟨Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero, by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, h0]⟩, ?_⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_of_isRestricted hf) h0]; simp [Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, h0]
  have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm f := lt_of_le_of_ne (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (Ne.symm h0)
  obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf (mul_pos hθ hpos)
  choose d hd he using hmono
  have hpc : ∀ J, ‖p.coeff J‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := fun J => by
    have := hp2 J; rw [MvPolynomial.coeff_coe] at this; exact this.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) J)
  refine ⟨fun u => ∑ J ∈ p.support, p.coeff J • d J u,
    fun u => ⟨isRestricted_sum _ _ fun J _ => isRestricted_smul _ (hd J u).1, ?_⟩, ?_⟩
  · refine supNorm_sum_le _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (hd J u).1)) fun J _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (hd J u).1)]
    nlinarith [(hd J u).2, norm_nonneg (p.coeff J), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (d J u), hpc J]
  · set S : (Fin m →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun J => ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d J u) * b u with hS
    have hc : ∀ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ J ∈ p.support, p.coeff J • d J u) =
        ∑ J ∈ p.support, p.coeff J • Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (d J u) := fun u => by
      rw [comp_sum hτ _ _ fun J _ => isRestricted_smul _ (hd J u).1]
      exact Finset.sum_congr rfl fun J _ => comp_smul _ _ _
    have hsum : ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ J ∈ p.support, p.coeff J • d J u) * b u =
        ∑ J ∈ p.support, p.coeff J • S J := by
      simp_rw [hc, Finset.sum_mul, smul_mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => by rw [hS, Finset.smul_sum]
    have key : f - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ J ∈ p.support, p.coeff J • d J u) * b u =
        (f - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) + ∑ J ∈ p.support, p.coeff J • ((monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - S J) := by
      rw [hsum, coe_eq_sum_monomial p]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [key]
    have hE : ∀ J, Desingularization.NonarchimedeanAnalysis.IsRestricted ((monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - S J) := fun J =>
      isRestricted_sub (isRestricted_monomial J 1) (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hd J u).1)
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_of_isRestricted (isRestricted_sub hf (isRestricted_coe p)))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (hE J)))).trans (max_le ?_ ?_)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_pos hθ hpos).le fun I => (hp1 I).le
    · refine supNorm_sum_le _ _ (mul_pos hθ hpos).le (fun J _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (hE J))) fun J _ => ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (hE J))]
      have := he J
      nlinarith [norm_nonneg (p.coeff J), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ((monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - S J), hpc J]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end MonomialApproximation

section ExactRepresentation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

lemma eq_zero_of_norm_le_pow_mul {F : Type u} [NormedField F] {x : F} {θ A : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ N : ℕ, ‖x‖ ≤ θ ^ N * A) : x = 0 := by
  by_contra hx
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hA : 0 < A := by
    have := h 0
    simp at this
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hx' hA) hθ1
  have := h N
  rw [lt_div_iff₀ hA] at hN
  linarith

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]
  {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
  {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u)) (hb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (b u) ≤ 1)
include hτ hτR hb hb1

theorem exists_eq_sum_comp_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F)))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, (∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c u) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
      f = ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u := by
  classical
  choose C hC hE using fun g : {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} => exists_approx_sum_comp_mul hτ hτR hb hθ0 hmono g.2
  let nx : {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} → {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} := fun g =>
    ⟨g.1 - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C g u) * b u, isRestricted_sub g.2 (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hC g u).1)⟩
  let sq : ℕ → {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F // Desingularization.NonarchimedeanAnalysis.IsRestricted g} := fun n => nx^[n] ⟨f, hf⟩
  have sq_succ : ∀ n, sq (n + 1) = nx (sq n) := fun n => Function.iterate_succ_apply' nx n _
  set A := Desingularization.NonarchimedeanAnalysis.supNorm f
  have hA : 0 ≤ A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hsq : ∀ n, Desingularization.NonarchimedeanAnalysis.supNorm (sq n).1 ≤ θ ^ n * A := by
    intro n
    induction n with
    | zero => simp [sq, A]
    | succ n ih =>
      rw [sq_succ]
      refine (hE (sq n)).trans ?_
      rw [pow_succ]
      nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (sq n).1]
  set cn : ℕ → ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun n => C (sq n)
  have hcn : ∀ n u, Desingularization.NonarchimedeanAnalysis.IsRestricted (cn n u) ∧ ∀ I, ‖coeff I (cn n u)‖ ≤ θ ^ n * A := fun n u =>
    ⟨(hC (sq n) u).1, fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hC (sq n) u).1) I).trans ((hC (sq n) u).2.trans (hsq n))⟩
  have hgeo : Summable fun n : ℕ => θ ^ n * A :=
    (summable_geometric_of_lt_one hθ0.le hθ1).mul_right A
  have hsum : ∀ u I, Summable fun n => coeff I (cn n u) := fun u I =>
    Summable.of_norm_bounded hgeo fun n => (hcn n u).2 I
  let c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun u I => ∑' n, coeff I (cn n u)
  have hcI : ∀ u I, coeff I (c u) = ∑' n, coeff I (cn n u) := fun u I => rfl
  let R : ℕ → ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := fun N u => c u - ∑ n ∈ Finset.range N, cn n u
  have hR : ∀ N u I, ‖coeff I (R N u)‖ ≤ θ ^ N * A := by
    intro N u I
    have h1 : coeff I (R N u) = ∑' n, coeff I (cn (n + N) u) := by
      simp only [R, map_sub, map_sum, hcI]
      rw [← (hsum u I).sum_add_tsum_nat_add N]
      ring
    rw [h1]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun n => (hcn (n + N) u).2 I |>.trans ?_
    rw [pow_add]
    have : θ ^ n ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    calc θ ^ n * θ ^ N * A = θ ^ n * (θ ^ N * A) := by ring
      _ ≤ 1 * (θ ^ N * A) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = θ ^ N * A := one_mul _
  have hPr : ∀ N u, Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ n ∈ Finset.range N, cn n u) := fun N u =>
    isRestricted_sum _ _ fun n _ => (hcn n u).1
  have hcR : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (c u) := by
    intro u ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (A + 1)) hθ1
    have hN' : θ ^ N * A < ε := by
      rw [lt_div_iff₀ (by linarith)] at hN
      nlinarith [pow_nonneg hθ0.le N]
    refine (hPr N u ε hε).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    have e1 : coeff I (c u) = coeff I (∑ n ∈ Finset.range N, cn n u) + coeff I (R N u) := by
      simp only [R, map_sub]
      ring
    have h2 := hR N u I
    have h3 := IsUltrametricDist.norm_add_le_max (coeff I (∑ n ∈ Finset.range N, cn n u)) (coeff I (R N u))
    rw [← e1] at h3
    rcases le_max_iff.1 h3 with h | h <;> [linarith; linarith]
  have hRr : ∀ N u, Desingularization.NonarchimedeanAnalysis.IsRestricted (R N u) := fun N u => isRestricted_sub (hcR u) (hPr N u)
  have hRs : ∀ N u, Desingularization.NonarchimedeanAnalysis.supNorm (R N u) ≤ θ ^ N * A := fun N u =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) (hR N u)
  refine ⟨c, fun u => ⟨hcR u, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hA fun I => ?_⟩, ?_⟩
  · rw [hcI]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hA fun n => (hcn n u).2 I |>.trans ?_
    have : θ ^ n ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    nlinarith
  have htel : ∀ N, f = ∑ n ∈ Finset.range N, ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (cn n u) * b u + (sq N).1 := by
    intro N
    induction N with
    | zero => simp [sq]
    | succ N ih =>
      rw [Finset.sum_range_succ, sq_succ]
      simp only [nx, cn] at ih ⊢
      rw [ih]
      abel
  rw [← sub_eq_zero]
  ext I
  rw [map_zero]
  refine eq_zero_of_norm_le_pow_mul hθ0.le hθ1 (A := A) fun N => ?_
  have hD : f - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) * b u = (sq N).1 - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u) * b u := by
    have hc' : ∀ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (c u) = ∑ n ∈ Finset.range N, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (cn n u) + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u) := by
      intro u
      have : c u = ∑ n ∈ Finset.range N, cn n u + R N u := by
        simp only [R]
        abel
      rw [this, Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_add hτ (hPr N u) (hRr N u), comp_sum hτ _ _ fun n _ => (hcn n u).1]
    conv_lhs => rw [htel N]
    simp_rw [hc', add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ)]
    abel
  rw [hD]
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u) * b u) := isRestricted_sum_comp_mul hτ hτR hb _ fun u => hRr N u
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (isRestricted_sub (sq N).2 hX)) I).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le (hasBoundedCoeffs_of_isRestricted (sq N).2) (hasBoundedCoeffs_of_isRestricted hX)).trans
    (max_le (hsq N) ?_))
  refine supNorm_sum_le _ _ (by positivity) (fun u _ => hasBoundedCoeffs_of_isRestricted (isRestricted_mul (isRestricted_comp hτ hτR (hRr N u)) (hb u)))
    fun u _ => ?_
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_isRestricted (isRestricted_comp hτ hτR (hRr N u))) (hasBoundedCoeffs_of_isRestricted (hb u))).trans ?_
  have h1 := (Desingularization.LogResolution.FiberSystems.TranslationComposition.supNorm_comp_le hτ (hasBoundedCoeffs_of_isRestricted (hRr N u))).trans (hRs N u)
  nlinarith [hb1 u, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (R N u)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (b u), pow_nonneg hθ0.le N]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end ExactRepresentation

end ExactRepresentation

section RestrictedSeriesReduction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

abbrev ResidueField (F : Type u) [NormedField F] [IsUltrametricDist F] := IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)
noncomputable abbrev residueHom (F : Type u) [NormedField F] [IsUltrametricDist F] : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F →+* ResidueField F :=
  IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)

noncomputable def liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) := fun I =>
  if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

noncomputable abbrev mapSubtypeHom (F : Type u) [NormedField F] [IsUltrametricDist F] (m : ℕ) :
    MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype

lemma coeff_liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) (h : ‖coeff I f‖ ≤ 1) : ((coeff I (liftCoeffs f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = coeff I f := by
  show ((liftCoeffs f I : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = _
  simp [liftCoeffs, h]

lemma mapSubtypeHom_liftCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) : mapSubtypeHom F m (liftCoeffs f) = f := by
  ext I
  rw [coeff_map]
  exact coeff_liftCoeffs f I (hf I)

lemma liftCoeffs_mapSubtypeHom (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : liftCoeffs (mapSubtypeHom F m g) = g := by
  ext I
  rw [coeff_liftCoeffs _ _ (by rw [coeff_map]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2), coeff_map]
  rfl

lemma coeffNormLeOne_mapSubtypeHom (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : CoeffNormLeOne (mapSubtypeHom F m g) := fun I => by
  rw [coeff_map]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2

lemma mapSubtypeHom_injective : Function.Injective (mapSubtypeHom F m) := fun a b h => by
  rw [← liftCoeffs_mapSubtypeHom a, ← liftCoeffs_mapSubtypeHom b, h]

lemma liftCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : liftCoeffs (f + g) = liftCoeffs f + liftCoeffs g :=
  mapSubtypeHom_injective (by rw [map_add, mapSubtypeHom_liftCoeffs hf, mapSubtypeHom_liftCoeffs hg, mapSubtypeHom_liftCoeffs (fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I)))])

lemma liftCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : liftCoeffs (f * g) = liftCoeffs f * liftCoeffs g :=
  mapSubtypeHom_injective (by rw [map_mul, mapSubtypeHom_liftCoeffs hf, mapSubtypeHom_liftCoeffs hg, mapSubtypeHom_liftCoeffs (coeffNormLeOne_mul hf hg)])

noncomputable def reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (ResidueField F) := map (residueHom F) (liftCoeffs f)

lemma reduction_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : reduction (f + g) = reduction f + reduction g := by
  rw [reduction, liftCoeffs_add hf hg, map_add]
  rfl

lemma reduction_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : reduction (f * g) = reduction f * reduction g := by
  rw [reduction, liftCoeffs_mul hf hg, map_mul]
  rfl

lemma coeffNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffNormLeOne_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    CoeffNormLeOne (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffNormLeOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := liftCoeffs_mapSubtypeHom (F := F) (m := m) 0
    rw [map_zero] at this
    simp [reduction, this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add (h a (Finset.mem_insert_self a s))
        (coeffNormLeOne_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma coeff_reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) : coeff I (reduction f) = residueHom F (coeff I (liftCoeffs f)) := by
  rw [reduction, coeff_map]

lemma reduction_eq_zero {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (h : ∀ I, ‖coeff I f‖ < 1) : reduction f = 0 := by
  ext I
  rw [coeff_reduction, map_zero]
  by_contra hne
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
  rw [coeff_liftCoeffs f I (h I).le] at this
  exact absurd this (h I).ne

lemma norm_coeff_eq_one_of_reduction_ne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) {I} (h : coeff I (reduction f) ≠ 0) :
    ‖coeff I f‖ = 1 := by
  rw [coeff_reduction] at h
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 h
  rwa [coeff_liftCoeffs f I (hf I)] at this

lemma reduction_monomial (J : Fin m →₀ ℕ) :
    reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = monomial J (1 : ResidueField F) := by
  classical
  ext I
  rw [coeff_reduction, coeff_monomial]
  have hI : ‖coeff I (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)‖ ≤ 1 := by
    rw [coeff_monomial]; split_ifs <;> simp
  have : coeff I (liftCoeffs (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) = if I = J then 1 else 0 := by
    apply Subtype.ext; rw [coeff_liftCoeffs _ _ hI, coeff_monomial]; split_ifs <;> rfl
  rw [this]; split_ifs <;> simp

lemma exists_polynomial_eq_reduction_of_isRestricted {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (ResidueField F), (q : MvPowerSeries (Fin m) (ResidueField F)) = reduction f := by
  classical
  set S := (hf 1 one_pos).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I (reduction f)), ?_⟩
  ext J
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    have hJ : ‖coeff J f‖ < 1 := by
      by_contra h'
      push Not at h'
      exact h (by simp [S, h'])
    rw [coeff_reduction]
    by_contra hne
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
    rw [coeff_liftCoeffs f J hJ.le] at this
    exact absurd this hJ.ne

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end RestrictedSeriesReduction

section EvaluationOfLifts

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma exists_map_subtype_eq_of_norm_coeff_le_one {p : MvPolynomial (Fin m) F} (hp : ∀ I, ‖p.coeff I‖ ≤ 1) :
    ∃ pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p := by
  classical
  refine ⟨∑ I ∈ p.support, MvPolynomial.monomial I ⟨p.coeff I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hp I)⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  conv_rhs => rw [p.as_sum]
  rfl

noncomputable def evalLiftsHom (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) :
    MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) :=
  MvPolynomial.eval₂Hom C (fun l => liftCoeffs (τ l))

lemma mapSubtypeHom_evalLiftsHom {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    mapSubtypeHom F m (evalLiftsHom τ pO) = MvPolynomial.aeval τ (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO) := by
  show ((mapSubtypeHom F m).comp (evalLiftsHom τ)) pO =
    ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype)) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLiftsHom, map_C]; rfl
  · simp [evalLiftsHom, mapSubtypeHom_liftCoeffs (hτ i)]

lemma map_residueHom_evalLiftsHom {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} {w : Fin m → MvPolynomial (Fin m) (ResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (ResidueField F)) = reduction (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    map (residueHom F) (evalLiftsHom τ pO) = (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (ResidueField F)) := by
  show ((map (residueHom F)).comp (evalLiftsHom τ)) pO = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (residueHom F)))) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLiftsHom, map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp [evalLiftsHom, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hw i, reduction]

lemma reduction_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {w : Fin m → MvPolynomial (Fin m) (ResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (ResidueField F)) = reduction (τ l)) {p : MvPolynomial (Fin m) F}
    (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) (hpO : MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p) :
    reduction (MvPolynomial.aeval τ p) =
      (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (ResidueField F)) := by
  rw [← hpO, ← mapSubtypeHom_evalLiftsHom hτ, reduction, liftCoeffs_mapSubtypeHom, map_residueHom_evalLiftsHom hw]

lemma coeffNormLeOne_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {p : MvPolynomial (Fin m) F}
    (hp : ∀ I, ‖p.coeff I‖ ≤ 1) : CoeffNormLeOne (MvPolynomial.aeval τ p) := by
  obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hp
  rw [← hpO, ← mapSubtypeHom_evalLiftsHom hτ]
  exact coeffNormLeOne_mapSubtypeHom _

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end EvaluationOfLifts

section CoeffNormSupNormBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]

theorem norm_coeff_le_supNorm_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u)) (hb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (b u) ≤ 1) {θ : ℝ} (hθ1 : θ < 1)
    (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F))) :
    ∀ (G : MvPolynomial (Fin m) F) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G) := by
  classical
  choose w hw using fun l => exists_polynomial_eq_reduction_of_isRestricted (hτR l)
  choose g hg using fun u => exists_polynomial_eq_reduction_of_isRestricted (hb u)
  have hbI : ∀ u, CoeffNormLeOne (b u) := fun u I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hb u)) I).trans (hb1 u)
  set A := Algebra.adjoin (ResidueField F) (Set.range w) with hAdef
  have hA : ∀ D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, Desingularization.NonarchimedeanAnalysis.IsRestricted D → Desingularization.NonarchimedeanAnalysis.supNorm D ≤ 1 → ∃ q ∈ A,
      (q : MvPowerSeries (Fin m) (ResidueField F)) = reduction (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ D) := by
    intro D hD hD1
    obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_norm_coeff_sub_lt hD (by norm_num : (0 : ℝ) < 1 / 2)
    have hpI : ∀ I, ‖p.coeff I‖ ≤ 1 := fun I => by
      have := hp2 I; rw [MvPolynomial.coeff_coe] at this
      exact this.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hD) I).trans hD1)
    obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hpI
    refine ⟨MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO), ?_, ?_⟩
    · rw [hAdef, Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (D - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) := isRestricted_sub hD (isRestricted_coe p)
      have hsplit : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ D = MvPolynomial.aeval τ p + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D - p) := by
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_add hτ (isRestricted_coe p) hR]; congr 1; abel
      have hs : Desingularization.NonarchimedeanAnalysis.supNorm (D - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) ≤ 1 / 2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hp1 I).le
      have hsm : ∀ J, ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D - p))‖ < 1 := fun J =>
        ((norm_coeff_comp_le hτ (hasBoundedCoeffs_of_isRestricted hR) J).trans hs).trans_lt (by norm_num)
      rw [hsplit, reduction_add (coeffNormLeOne_aeval hτ hpI) (fun J => (hsm J).le), reduction_eq_zero hsm, add_zero,
        reduction_aeval hτ hw pO hpO]
  have hmon : ∀ J, (MvPolynomial.monomial J (1 : ResidueField F)) ∈ Submodule.span A (Set.range g) := by
    intro J
    obtain ⟨D, hD, he⟩ := hmono J
    choose q hqA hq using fun u => hA (D u) (hD u).1 (hD u).2
    have hcI : ∀ u, CoeffNormLeOne (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u)) := fun u I =>
      (norm_coeff_comp_le hτ (hasBoundedCoeffs_of_isRestricted (hD u).1) I).trans (hD u).2
    set e := (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u with he_def
    have heR : Desingularization.NonarchimedeanAnalysis.IsRestricted e := isRestricted_sub (isRestricted_monomial J 1) (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hD u).1)
    have hel : ∀ I, ‖coeff I e‖ < 1 := fun I => ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted heR) I).trans he).trans_lt hθ1
    have hsI : CoeffNormLeOne (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u) :=
      coeffNormLeOne_sum _ _ fun u _ => coeffNormLeOne_mul (hcI u) (hbI u)
    have hsplit : (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u + e := by
      rw [he_def]; abel
    have hred : reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ u, reduction (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u)) * reduction (b u) := by
      rw [hsplit, reduction_add hsI (fun I => (hel I).le), reduction_eq_zero hel, add_zero,
        reduction_sum _ _ fun u _ => coeffNormLeOne_mul (hcI u) (hbI u)]
      exact Finset.sum_congr rfl fun u _ => reduction_mul (hcI u) (hbI u)
    have hpoly : MvPolynomial.monomial J (1 : ResidueField F) = ∑ u, q u * g u := by
      apply MvPolynomial.coe_injective
      rw [MvPolynomial.coe_monomial, ← reduction_monomial, hred,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
      exact Finset.sum_congr rfl fun u _ => by
        rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, hq u, hg u]
    rw [hpoly]
    refine Submodule.sum_mem _ fun u _ => ?_
    have : q u * g u = (⟨q u, hqA u⟩ : A) • g u := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have htop : Submodule.span A (Set.range g) = ⊤ := by
    refine eq_top_iff.2 fun P _ => ?_
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : MvPolynomial.monomial I (P.coeff I) =
        (⟨algebraMap (ResidueField F) _ (P.coeff I), A.algebraMap_mem _⟩ : A) • MvPolynomial.monomial I (1 : ResidueField F) := by
      show _ = algebraMap (ResidueField F) _ (P.coeff I) * MvPolynomial.monomial I (1 : ResidueField F)
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (hmon I)
  have : Module.Finite A (MvPolynomial (Fin m) (ResidueField F)) :=
    ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
  have : Algebra.IsIntegral A (MvPolynomial (Fin m) (ResidueField F)) := Algebra.IsIntegral.of_finite A _
  have : Algebra.IsAlgebraic A (MvPolynomial (Fin m) (ResidueField F)) := Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul (ResidueField F) (MvPolynomial (Fin m) (ResidueField F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (MvPolynomial.C_injective _ _)
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (ResidueField F) w (by simp)
  have hind : AlgebraicIndependent (ResidueField F) w := hB.1
  intro G I
  by_cases hG : G = 0
  · subst hG; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
  obtain ⟨I0, hI0, hmax⟩ := G.support.exists_max_image (fun I => ‖G.coeff I‖)
    (Finset.nonempty_iff_ne_empty.2 (by simpa using hG))
  set a := G.coeff I0
  have ha : a ≠ 0 := MvPolynomial.mem_support_iff.1 hI0
  have hle : ∀ I, ‖G.coeff I‖ ≤ ‖a‖ := fun I => by
    by_cases hI : I ∈ G.support
    · exact hmax I hI
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  set G' := a⁻¹ • G with hG'
  have hG'c : ∀ I, ‖G'.coeff I‖ ≤ 1 := by
    intro I
    rw [hG', MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 ha), mul_one]
    exact hle I
  obtain ⟨GO, hGO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hG'c
  have hGO1 : GO.coeff I0 = 1 := by
    apply Subtype.ext
    have := congrArg (AddMonoidAlgebra.coeff · I0) hGO
    rw [MvPolynomial.coeff_map] at this
    change ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype (GO.coeff I0)) = _
    rw [this, hG', MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ ha]; rfl
  have hGne : MvPolynomial.map (residueHom F) GO ≠ 0 := by
    intro h0
    have := congrArg (AddMonoidAlgebra.coeff · I0) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.zero_apply, hGO1, map_one] at this
    exact one_ne_zero this
  have hne : reduction (MvPolynomial.aeval τ G') ≠ 0 := by
    rw [reduction_aeval hτ hw GO hGO]
    intro h
    rw [MvPolynomial.coe_eq_zero_iff] at h
    exact hGne (hind (h.trans (map_zero _).symm))
  obtain ⟨J, hJ⟩ : ∃ J, coeff J (reduction (MvPolynomial.aeval τ G')) ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (MvPowerSeries.ext hc)
  have h1 : 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G') :=
    (norm_coeff_eq_one_of_reduction_ne (coeffNormLeOne_aeval hτ hG'c) hJ).symm.le.trans
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (isRestricted_aeval hτR _)) J)
  have hsm : MvPolynomial.aeval τ G' = a⁻¹ • MvPolynomial.aeval τ G := map_smul _ _ _
  rw [hsm, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (isRestricted_aeval hτR G)), norm_inv] at h1
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_mul] at this
  exact (hle I).trans this

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end CoeffNormSupNormBound
