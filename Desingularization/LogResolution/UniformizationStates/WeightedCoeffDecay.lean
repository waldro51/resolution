module

public import Desingularization.LogResolution.UniformizationStates.TwistedDerivation
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

section SeparableTaylorCoefficients

open MvPowerSeries MvPowerSeries.WithPiTopology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [Field P] {n : ℕ}

theorem finite_support_coeff_taylor_term (x : (Fin n →₀ ℕ) → PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0) (m : ℕ) :
    (Function.support fun d : Fin n →₀ ℕ =>
      PowerSeries.coeff m (x d * d.prod fun i e => δ i ^ e)).Finite := by
  letI : UniformSpace P := ⊥
  haveI : DiscreteUniformity P := ⟨rfl⟩
  haveI : DiscreteTopology P := ⟨rfl⟩
  let δ' : Fin n → MvPowerSeries Unit P := δ
  have hE : HasEval δ' := ⟨fun i => isTopologicallyNilpotent_of_constantCoeff_zero (hδ i), by simp⟩
  let F : MvPowerSeries (Fin n) (MvPowerSeries Unit P) := x
  have h1 := (hasSum_aeval hE F).map (coeff (Finsupp.single () m)) (continuous_coeff P _)
  exact Summable.hasFiniteSupport_of_discreteTopology _ h1.summable

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end SeparableTaylorCoefficients

section GaussBound

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → P) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB h

def IsGaussBoundedBy (Λ : ℝ) (f : PowerSeries P) (B : ℝ) : Prop := ∀ m, ‖PowerSeries.coeff m f‖ * Λ ^ m ≤ B

theorem isGaussBoundedBy_mul {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : PowerSeries P} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : IsGaussBoundedBy Λ f A) (hg : IsGaussBoundedBy Λ g B) : IsGaussBoundedBy Λ (f * g) (A * B) := by
  intro m
  rw [PowerSeries.coeff_mul]
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg hΛ m
  have : ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ ≤
      A * B / Λ ^ m ∨ Λ ^ m = 0 := by
    rcases hΛm.eq_or_lt with h0 | hpos
    · exact Or.inr h0.symm
    left
    apply norm_sum_le_of_forall_norm_le _ _ (div_nonneg (mul_nonneg hA hB) hΛm)
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [le_div_iff₀ hpos, norm_mul, ← hp, pow_add]
    calc ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * (Λ ^ p.1 * Λ ^ p.2)
        = (‖PowerSeries.coeff p.1 f‖ * Λ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * Λ ^ p.2) := by ring
      _ ≤ A * B := mul_le_mul (hf _) (hg _) (by positivity) hA
  rcases this with h | h
  · rcases hΛm.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · exact (le_div_iff₀ hpos).1 h
  · rw [h, mul_zero]; positivity

theorem isGaussBoundedBy_one {Λ : ℝ} : IsGaussBoundedBy Λ (1 : PowerSeries P) 1 := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · simp [h]
  · simp

theorem isGaussBoundedBy_pow {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : PowerSeries P} {A : ℝ} (hA : 0 ≤ A) (hf : IsGaussBoundedBy Λ f A)
    (e : ℕ) : IsGaussBoundedBy Λ (f ^ e) (A ^ e) := by
  induction e with
  | zero => simpa using isGaussBoundedBy_one
  | succ e ih => rw [pow_succ, pow_succ]; exact isGaussBoundedBy_mul hΛ (pow_nonneg hA _) hA ih hf

theorem isGaussBoundedBy_prod {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hf : ∀ i, IsGaussBoundedBy Λ (f i) (A i)) :
    IsGaussBoundedBy Λ (∏ i ∈ s, f i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGaussBoundedBy_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isGaussBoundedBy_mul hΛ (hA a) (Finset.prod_nonneg fun i _ => hA i) (hf a) ih

theorem isGaussBoundedBy_mono {Λ : ℝ} {f : PowerSeries P} {A B : ℝ} (hf : IsGaussBoundedBy Λ f A) (h : A ≤ B) : IsGaussBoundedBy Λ f B :=
  fun m => (hf m).trans h

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end GaussBound

section SeparableTaylorCoeffBound

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {n : ℕ}

theorem isGaussBoundedBy_taylor_term (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 ≤ Λ) (τ : Fin n → K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (φ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (c0 : ℝ≥0) (hφb : ∀ h, IsGaussBoundedBy Λ (φ h) (v h)) (hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i)))
    (g : K) (d : Fin n →₀ ℕ) :
    IsGaussBoundedBy Λ (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e)
      (((c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) : ℝ≥0) : ℝ)) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h1 := isGaussBoundedBy_mul hΛ (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
    (hφb (coeff d (T g)))
    (isGaussBoundedBy_prod hΛ Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
      (fun i => by positivity) (fun i => isGaussBoundedBy_pow hΛ (by positivity) (hδb i) _))
  refine isGaussBoundedBy_mono h1 (le_of_eq ?_)
  rw [Finsupp.degree_eq_sum]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  ring

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end SeparableTaylorCoeffBound

section WeightedCoeffDecay

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def WeightedCoeffTendstoZero (Λ : ℝ) (f : PowerSeries P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m, N ≤ m → ‖PowerSeries.coeff m f‖ * Λ ^ m ≤ ε

theorem weightedCoeffTendstoZero_mul {Λ : ℝ} (hΛ : 0 < Λ) {f g : PowerSeries P} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : IsGaussBoundedBy Λ f A) (hg : IsGaussBoundedBy Λ g B) (hfn : WeightedCoeffTendstoZero Λ f) (hgn : WeightedCoeffTendstoZero Λ g) : WeightedCoeffTendstoZero Λ (f * g) := by
  intro ε hε
  set M := max A B + 1
  have hM : 0 < M := by positivity
  obtain ⟨N1, hN1⟩ := hfn (ε / M) (div_pos hε hM)
  obtain ⟨N2, hN2⟩ := hgn (ε / M) (div_pos hε hM)
  refine ⟨N1 + N2, fun m hm => ?_⟩
  rw [PowerSeries.coeff_mul]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le_of_forall_norm_le _ _ (div_nonneg hε.le hΛm.le)
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [le_div_iff₀ hΛm, norm_mul, ← hp, pow_add]
  have e1 : ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * (Λ ^ p.1 * Λ ^ p.2)
      = (‖PowerSeries.coeff p.1 f‖ * Λ ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * Λ ^ p.2) := by ring
  rw [e1]
  have hBLeM : B ≤ M := by
    have := le_max_right A B; simp only [M]; linarith
  have hAM' : A ≤ M := by have := le_max_left A B; simp only [M]; linarith
  rcases le_or_gt N1 p.1 with h1 | h1
  · calc _ ≤ (ε / M) * M := mul_le_mul (hN1 _ h1) ((hg _).trans hBLeM) (by positivity)
          (div_nonneg hε.le hM.le)
      _ = ε := div_mul_cancel₀ ε hM.ne'
  · have h2 : N2 ≤ p.2 := by omega
    calc _ ≤ M * (ε / M) := mul_le_mul ((hf _).trans hAM') (hN2 _ h2) (by positivity) hM.le
      _ = ε := mul_div_cancel₀ ε hM.ne'

theorem weightedCoeffTendstoZero_one {Λ : ℝ} : WeightedCoeffTendstoZero Λ (1 : PowerSeries P) := by
  intro ε hε
  refine ⟨1, fun m hm => ?_⟩
  rw [PowerSeries.coeff_one, if_neg (by omega)]
  simp [hε.le]

theorem weightedCoeffTendstoZero_pow {Λ : ℝ} (hΛ : 0 < Λ) {f : PowerSeries P} {A : ℝ} (hA : 0 ≤ A) (hf : IsGaussBoundedBy Λ f A)
    (hfn : WeightedCoeffTendstoZero Λ f) (e : ℕ) : WeightedCoeffTendstoZero Λ (f ^ e) := by
  induction e with
  | zero => simpa using weightedCoeffTendstoZero_one
  | succ e ih =>
    rw [pow_succ]
    exact weightedCoeffTendstoZero_mul hΛ (pow_nonneg hA e) hA (isGaussBoundedBy_pow hΛ.le hA hf e) hf ih hfn

theorem weightedCoeffTendstoZero_prod {Λ : ℝ} (hΛ : 0 < Λ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P)
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hf : ∀ i, IsGaussBoundedBy Λ (f i) (A i)) (hfn : ∀ i, WeightedCoeffTendstoZero Λ (f i)) :
    WeightedCoeffTendstoZero Λ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffTendstoZero_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact weightedCoeffTendstoZero_mul hΛ (hA a) (Finset.prod_nonneg fun i _ => hA i) (hf a)
      (isGaussBoundedBy_prod hΛ.le s f A hA hf) (hfn a) ih

end

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end WeightedCoeffDecay
