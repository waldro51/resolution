module

public import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation

@[expose] public section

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
  | empty => simp [comp_zero]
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
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_of_isRestricted hf) h0]; simp [comp_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, h0]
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
