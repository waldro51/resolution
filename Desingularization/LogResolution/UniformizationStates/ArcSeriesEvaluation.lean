module

public import Desingularization.LogResolution.UniformizationStates.TwistedDerivation
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Desingularization.LogResolution.UniformizationStates.PBasisStabilization
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

@[expose] public section

section WeightedCoeffDecay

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

end WeightedCoeffDecay

section PBasisWeightedCoeffDecay

open scoped NNReal
open MvPowerSeries MvPowerSeries.WithPiTopology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

theorem ne_zero_of_isPBasis {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ} {t : Fin n → K}
    (hτ : IsPBasis t) (i : Fin n) : t i ≠ 0 := by
  have hq : ringExpChar K = p := ringExpChar.eq K p
  have h : ∀ f : K, ∃! a : (Fin n → Fin p) → K, f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
    have h' : ∀ f : K, ∃! a : (Fin n → Fin (ringExpChar K)) → K,
        f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ ringExpChar K := hτ
    rw [hq] at h'; exact h'
  intro h0
  set I₀ : Fin n → Fin p := Function.update (fun _ => ⟨0, hp.out.pos⟩) i ⟨1, hp.out.one_lt⟩
  set b : (Fin n → Fin p) → K := fun I => if I = I₀ then 1 else 0
  have hb : (0 : K) = ∑ I, (∏ j, t j ^ (I j : ℕ)) * b I ^ p := by
    rw [Finset.sum_eq_single I₀ (fun I _ hI => by simp [b, hI, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I₀, h0]), zero_mul]
  have hz : (0 : K) = ∑ I : Fin n → Fin p, (∏ j, t j ^ (I j : ℕ)) * (fun _ => (0 : K)) I ^ p := by
    simp [zero_pow hp.out.ne_zero]
  have := (h 0).unique hb hz
  have h1 := congrFun this I₀
  simp [b] at h1

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [Field P] [Algebra k P] {n : ℕ}

theorem coeff_eq_finsum_taylor_of_isPBasis (τ : Fin n → K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hτ : IsPBasis τ)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i) (g : K) (m : ℕ) :
    PowerSeries.coeff m (χ g) =
      ∑ᶠ d : Fin n →₀ ℕ, PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
  classical
  letI : UniformSpace P := ⊥
  haveI : DiscreteUniformity P := ⟨rfl⟩
  haveI : DiscreteTopology P := ⟨rfl⟩
  let δ' : Fin n → MvPowerSeries Unit P := δ
  have hE : HasEval δ' := ⟨fun i => isTopologicallyNilpotent_of_constantCoeff_zero
    (hδ i), by simp⟩
  let A := MvPowerSeries.aeval (R := MvPowerSeries Unit P) hE
  let Mp : MvPowerSeries (Fin n) K →+* MvPowerSeries (Fin n) (MvPowerSeries Unit P) :=
    MvPowerSeries.map (φ : K →+* PowerSeries P)
  let ψr : K →+* PowerSeries P := A.toRingHom.comp (Mp.comp (T : K →+* MvPowerSeries (Fin n) K))
  have hψr : ∀ g, ψr g = A (Mp (T g)) := fun _ => rfl
  have hcoef : ∀ g m, PowerSeries.coeff m (ψr g) =
      ∑ᶠ d : Fin n →₀ ℕ, PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
    intro g m
    have h1 := (hasSum_aeval hE (Mp (T g))).map (coeff (Finsupp.single () m))
      (continuous_coeff P _)
    have hfin := Summable.hasFiniteSupport_of_discreteTopology _ h1.summable
    rw [hψr]
    change MvPowerSeries.coeff (Finsupp.single () m) _ = _
    rw [← h1.tsum_eq, tsum_eq_finsum hfin]
    apply finsum_congr
    intro d
    simp only [Function.comp_apply, smul_eq_mul, Mp, MvPowerSeries.coeff_map]
    rfl
  let ψ : K →ₐ[k] PowerSeries P :=
    { ψr with
      commutes' := by
        intro c
        change A (Mp (T (algebraMap k K c))) = _
        rw [T.commutes, MvPowerSeries.algebraMap_apply]
        simp only [Mp, MvPowerSeries.map_C]
        rw [← MvPolynomial.coe_C, MvPowerSeries.aeval_coe, MvPolynomial.aeval_C]
        simp }
  have hψ : ∀ g, ψ g = ψr g := fun _ => rfl
  have hψτ : ∀ i, ψ (τ i) = φ (τ i) + δ i := by
    intro i
    rw [hψ, hψr, hT1, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add,
      ← MvPolynomial.coe_C, ← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPowerSeries.aeval_coe,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl
  have hψ0 : ∀ g, PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (φ g) := by
    intro g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ, hcoef,
      finsum_eq_single _ (0 : Fin n →₀ ℕ)]
    · simp [hT0]
    · intro d hd
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd (Finsupp.ext h)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Finsupp.prod, map_prod,
        Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi), mul_zero]
      rw [map_pow, hδ, zero_pow hi]
  have heq : χ = ψ := Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion.algHom_ext_of_isPBasis (p := p) τ hτ χ ψ (fun g => (hχ0 g).trans (hψ0 g).symm)
    (fun i => by rw [hχτ, hψτ])
  rw [heq, hψ, hcoef]

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {n : ℕ}

theorem norm_coeff_sub_mul_pow_le_of_isPBasis (τ : Fin n → K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hτ : IsPBasis τ)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i)
    (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 < Λ) (c c0 : ℝ≥0) (hcc : c ^ 2 * c0 ≤ 1)
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (hφb : ∀ h, IsGaussBoundedBy Λ (φ h) (v h)) (hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i))) (g : K) (m : ℕ) :
    ‖PowerSeries.coeff m (χ g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ ((c ^ 2 * c0 * v g : ℝ≥0) : ℝ) := by
  classical
  set t : (Fin n →₀ ℕ) → P := fun d => PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e)
    with ht
  have hfin := finite_support_coeff_taylor_term (fun d => φ (coeff d (T g))) δ hδ m
  rw [coeff_eq_finsum_taylor_of_isPBasis τ p hτ T hT0 hT1 φ χ δ hδ hχ0 hχτ g m]
  set s := hfin.toFinset ∪ {0}
  have hsub : Function.support t ⊆ ↑s := by
    intro d hd; simp only [s, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]; exact Or.inl hd
  rw [finsum_eq_sum_of_support_subset t hsub]
  have ht0 : t 0 = PowerSeries.coeff m (φ g) := by
    simp [t, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
  rw [← ht0, ← Finset.sum_erase_eq_sub (by simp [s])]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le_of_forall_norm_le _ _ (by positivity)
  intro d hd
  have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
  rw [le_div_iff₀ hΛm]
  refine (isGaussBoundedBy_taylor_term v hΛ.le τ T φ δ c0 hφb hδb g d m).trans ?_
  have hdeg : d.degree ≠ 0 := by
    intro h0; exact hd0 ((Finsupp.degree_eq_zero_iff d).1 h0)
  norm_cast
  calc c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i)
      ≤ c0 ^ d.degree * (c ^ (2 * d.degree) * v g) := mul_le_mul_of_nonneg_left (hTb g d) (by positivity)
    _ = (c ^ 2 * c0) ^ d.degree * v g := by rw [mul_pow, pow_mul]; ring
    _ ≤ c ^ 2 * c0 * v g := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hcc hdeg) (by positivity)

theorem weightedCoeffTendstoZero_of_taylor_of_isPBasis (τ : Fin n → K)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hτ : IsPBasis τ)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i)
    (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 < Λ) (c c0 : ℝ≥0) (hcc : c ^ 2 * c0 < 1)
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (hφb : ∀ h, IsGaussBoundedBy Λ (φ h) (v h)) (hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i)))
    (hφn : ∀ h, WeightedCoeffTendstoZero Λ (φ h)) (hδn : ∀ i, WeightedCoeffTendstoZero Λ (δ i)) (g : K) : WeightedCoeffTendstoZero Λ (χ g) := by
  classical
  intro ε hε
  set q : ℝ := ((c ^ 2 * c0 : ℝ≥0) : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq]; exact_mod_cast hcc
  obtain ⟨D0, hD0⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0:ℝ) < v g + 1)) hq1
  have hterm : ∀ d : Fin n →₀ ℕ, WeightedCoeffTendstoZero Λ (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    exact weightedCoeffTendstoZero_mul hΛ (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
      (hφb (coeff d (T g)))
      (isGaussBoundedBy_prod hΛ.le Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
        (fun i => by positivity) (fun i => isGaussBoundedBy_pow hΛ.le (by positivity) (hδb i) _))
      (hφn _)
      (weightedCoeffTendstoZero_prod hΛ Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
        (fun i => by positivity) (fun i => isGaussBoundedBy_pow hΛ.le (by positivity) (hδb i) _)
        (fun i => weightedCoeffTendstoZero_pow hΛ (by positivity) (hδb i) (hδn i) _))
  choose Nd hNd using fun d => hterm d ε hε
  set E : Finset (Fin n →₀ ℕ) :=
    (Finset.range D0).biUnion (fun j => Finset.finsuppAntidiag Finset.univ j)
  refine ⟨E.sup Nd, fun m hm => ?_⟩
  have hfin := finite_support_coeff_taylor_term (fun d => φ (coeff d (T g))) δ hδ m
  rw [coeff_eq_finsum_taylor_of_isPBasis τ p hτ T hT0 hT1 φ χ δ hδ hχ0 hχτ g m,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le_of_forall_norm_le _ _ (div_nonneg hε.le hΛm.le)
  intro d _
  rw [le_div_iff₀ hΛm]
  by_cases hdD : d.degree < D0
  · have hdE : d ∈ E := by
      simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
      exact ⟨d.degree, hdD, by rw [Finsupp.degree_eq_sum], by simp⟩
    exact hNd d m ((Finset.le_sup hdE).trans hm)
  · push Not at hdD
    refine (isGaussBoundedBy_taylor_term v hΛ.le τ T φ δ c0 hφb hδb g d m).trans ?_
    have h1 : c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) ≤
        (c ^ 2 * c0) ^ d.degree * v g := by
      calc c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i)
          ≤ c0 ^ d.degree * (c ^ (2 * d.degree) * v g) :=
            mul_le_mul_of_nonneg_left (hTb g d) (by positivity)
        _ = (c ^ 2 * c0) ^ d.degree * v g := by rw [mul_pow, pow_mul]; ring
    have h2 : ((c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) : ℝ≥0) : ℝ) ≤
        q ^ d.degree * v g := by rw [hq]; exact_mod_cast h1
    refine h2.trans ?_
    calc q ^ d.degree * v g ≤ q ^ D0 * (v g + 1) :=
          mul_le_mul (pow_le_pow_of_le_one hq0 hq1.le hdD) (by linarith) (by positivity)
            (by positivity)
      _ ≤ ε := by
          have := (lt_div_iff₀ (by positivity : (0:ℝ) < v g + 1)).1 hD0
          linarith

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end PBasisWeightedCoeffDecay

section ConvergentArc

open scoped NNReal
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem isGaussBoundedBy_of_isConvergentArc (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
    (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (h : K) : IsGaussBoundedBy Λ (φ h) (v h) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [harc.const, hη]
  · by_cases h0 : h = 0
    · simp [h0]
    · rw [← hη]; exact (harc.coeff_mul_pow_degree_lt h h0 m hm).le

theorem weightedCoeffTendstoZero_of_isConvergentArc (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
    (harc : IsConvergentArc η φ Λ) (h : K) : WeightedCoeffTendstoZero Λ (φ h) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (harc.conv h)).2 ε hε)
  exact ⟨N, fun m hm => (hN m hm).le⟩

theorem constantCoeff_subst_of_constantCoeff_eq_zero {n : ℕ} (a : Fin n → PowerSeries K)
    (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) (f : MvPowerSeries (Fin n) K) :
    PowerSeries.constantCoeff (subst (S := K) (fun i => (a i : MvPowerSeries Unit K)) f) =
      constantCoeff f := by
  classical
  have ha : HasSubst (fun i => (a i : MvPowerSeries Unit K)) := hasSubst_of_constantCoeff_zero ha0
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst ha, finsum_eq_single _ (0 : Fin n →₀ ℕ)]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [Finsupp.prod, map_prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi),
      smul_zero]
    rw [map_pow]
    have : MvPowerSeries.constantCoeff (a i : MvPowerSeries Unit K) = 0 := ha0 i
    rw [this, zero_pow hi]

theorem exists_one_lt_sq_mul_lt_one (c0 : ℝ≥0) (h0 : 0 < c0) (h1 : c0 < 1) : ∃ c : ℝ≥0, 1 < c ∧ c ^ 2 * c0 < 1 := by
  refine ⟨NNReal.sqrt ((1 + c0⁻¹) / 2), ?_, ?_⟩
  · have : 1 < c0⁻¹ := one_lt_inv₀ h0 |>.2 h1
    have h2 : (1 : ℝ≥0) < (1 + c0⁻¹) / 2 := by
      rw [lt_div_iff₀ (by norm_num)]
      calc (1 : ℝ≥0) * 2 = 1 + 1 := by norm_num
        _ < 1 + c0⁻¹ := by gcongr
    calc (1 : ℝ≥0) = NNReal.sqrt 1 := NNReal.sqrt_one.symm
      _ < _ := NNReal.sqrt_lt_sqrt.2 h2
  · rw [NNReal.sq_sqrt, div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ h0.ne', one_mul,
      div_lt_one (by norm_num)]
    calc c0 + 1 < 1 + 1 := by gcongr
      _ = 2 := by norm_num

theorem exists_powerSeries_algHom_approx_arc {p : ℕ} [Fact p.Prime] [CharP k p] (hopb : ExistsOrthoPBasisOfThick k p) (htay : TaylorMapBound k p) (v : Valuation K ℝ≥0)
    (hK : HasFinitePBasis K) (hth : HasBoundedDerivations k v) (η : K →ₐ[k] P)
    (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ)
    (hrows : ArcRowsNear η φ Λ (Set.range η)) :
    ∃ (θ : K →ₐ[k] PowerSeries K) (c' : ℝ), 0 ≤ c' ∧ c' < 1 ∧ (∀ g, familyCoeff θ 0 g = g) ∧
      (∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g) ∧
      (∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g))) ∧
      ∃ (n : ℕ) (τ : Fin n → K), IsSeparatingBasis k τ ∧ ∀ i, ∃ N, ∀ m, N < m → familyCoeff θ m (τ i) = 0 := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hΛ : 0 < Λ := harc.pos
  obtain ⟨c1, hc1, hrow⟩ := hrows
  set c0 : ℝ≥0 := ⟨max c1 (1 / 2), le_max_of_le_right (by norm_num)⟩ with hc0
  have hc0r : (c0 : ℝ) = max c1 (1 / 2) := rfl
  have hc0pos : 0 < c0 := by
    rw [← NNReal.coe_pos, hc0r]; exact lt_max_of_lt_right (by norm_num)
  have hc0lt : c0 < 1 := by
    rw [← NNReal.coe_lt_coe, hc0r, NNReal.coe_one]; exact max_lt hc1 (by norm_num)
  have hc1c0 : c1 ≤ c0 := by rw [hc0r]; exact le_max_left _ _
  obtain ⟨c, hc1', hcc⟩ := exists_one_lt_sq_mul_lt_one c0 hc0pos hc0lt
  obtain ⟨n, τ, hopbτ, hsepτ⟩ := hopb K v hK hth c hc1'
  obtain ⟨T, hT0, hT1, hTb⟩ := htay K n τ hsepτ
  have hTb' := fun g I => hTb v c hc1'.le hopbτ g I
  have hτ0 : ∀ i, τ i ≠ 0 := fun i => ne_zero_of_isPBasis p hsepτ i
  have hvτ : ∀ i, 0 < (v (τ i) : ℝ) := fun i => by
    rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 (hτ0 i)
  have hN : ∀ i, ∃ N, ∀ m, N ≤ m → ‖PowerSeries.coeff m (φ (τ i))‖ * Λ ^ m ≤ c0 * v (τ i) :=
    fun i => weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc (τ i) _ (mul_pos (by exact_mod_cast hc0pos) (hvτ i))
  choose N hN using hN
  have hsel' : ∀ g m, 0 < m → ∃ y : K,
      ‖PowerSeries.coeff m (φ g) - η y‖ * Λ ^ m ≤ c1 * ‖η g‖ := by
    intro g m hm
    obtain ⟨a, ⟨y, rfl⟩, h⟩ := hrow g m hm
    exact ⟨y, h⟩
  choose! sel hsel using hsel'
  let cf : Fin n → ℕ → K := fun i m => if 0 < m ∧ m < N i then sel (τ i) m else 0
  let a : Fin n → PowerSeries K := fun i => PowerSeries.mk (cf i)
  have ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [a, cf]
  have ha : HasSubst (fun i => (a i : MvPowerSeries Unit K)) := hasSubst_of_constantCoeff_zero ha0
  let θ : K →ₐ[k] PowerSeries K := ((substAlgHom ha).restrictScalars k).comp T
  have hθ : ∀ g, θ g = subst (fun i => (a i : MvPowerSeries Unit K)) (T g) := fun g => by
    simp [θ]
  have hθ0 : ∀ g, familyCoeff θ 0 g = g := fun g => by
    rw [familyCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ, constantCoeff_subst_of_constantCoeff_eq_zero a ha0, hT0]
  have hθτ : ∀ i m, 0 < m → familyCoeff θ m (τ i) = cf i m := by
    intro i m hm
    rw [familyCoeff, hθ, hT1, subst_add ha, subst_C, subst_X ha]
    change PowerSeries.coeff m (PowerSeries.C (τ i) + a i) = _
    rw [map_add, PowerSeries.coeff_C, if_neg hm.ne', zero_add]
    simp [a]
  let χ : K →ₐ[k] PowerSeries P := (PowerSeries.mapAlgHom η).comp θ
  have hχm : ∀ g, χ g = PowerSeries.map (η : K →+* P) (θ g) := fun g => rfl
  have hχ : ∀ g m, PowerSeries.coeff m (χ g) = η (familyCoeff θ m g) := fun g m => by
    rw [hχm, PowerSeries.coeff_map]; rfl
  let δ : Fin n → PowerSeries P := fun i => χ (τ i) - φ (τ i)
  have hc0' : ∀ g, PowerSeries.coeff 0 (φ g) = η g := harc.const
  have hδ0 : ∀ i, PowerSeries.constantCoeff (δ i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [δ, map_sub, hχ, hθ0, hc0', sub_self]
  have hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g) := fun g => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hχ, hθ0, hc0']
  have hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i := fun i => by simp [δ]
  have hδc : ∀ i m, N i ≤ m → 0 < m → PowerSeries.coeff m (δ i) = -PowerSeries.coeff m (φ (τ i)) := by
    intro i m hm hm0
    simp only [δ, map_sub, hχ, hθτ i m hm0, cf]
    rw [if_neg (by omega), map_zero, zero_sub]
  have hδb : ∀ i, IsGaussBoundedBy Λ (δ i) (c0 * v (τ i)) := by
    intro i m
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hδ0]; simp; positivity
    by_cases hmN : m < N i
    · have : PowerSeries.coeff m (δ i) = η (sel (τ i) m) - PowerSeries.coeff m (φ (τ i)) := by
        simp only [δ, map_sub, hχ, hθτ i m hm0, cf, if_pos (And.intro hm0 hmN)]
      rw [this, norm_sub_rev]
      refine (hsel (τ i) m hm0).trans ?_
      rw [hη]
      exact mul_le_mul_of_nonneg_right hc1c0 (by positivity)
    · rw [hδc i m (not_lt.1 hmN) hm0, norm_neg]
      exact hN i m (not_lt.1 hmN)
  have hδn : ∀ i, WeightedCoeffTendstoZero Λ (δ i) := by
    intro i ε hε
    obtain ⟨M, hM⟩ := weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc (τ i) ε hε
    refine ⟨max M (max (N i) 1), fun m hm => ?_⟩
    rw [hδc i m (by omega) (by omega), norm_neg]
    exact hM m (by omega)
  have hφb := isGaussBoundedBy_of_isConvergentArc v η φ Λ hη harc
  have hφn := weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc
  refine ⟨θ, ((c ^ 2 * c0 : ℝ≥0) : ℝ), by positivity, by exact_mod_cast hcc, hθ0, ?_, ?_,
    n, τ, hsepτ, ?_⟩
  · intro g m
    have := norm_coeff_sub_mul_pow_le_of_isPBasis τ p hsepτ T hT0 hT1 φ χ δ hδ0 hχ0 hχτ v hΛ c c0 hcc.le hTb' hφb hδb g m
    rw [hχ] at this
    simpa using this
  · intro g
    rw [← hχm]
    exact weightedCoeffTendstoZero_of_taylor_of_isPBasis τ p hsepτ T hT0 hT1 φ χ δ hδ0 hχ0 hχτ v hΛ c c0 hcc hTb' hφb hδb hφn hδn g
  · intro i
    refine ⟨N i, fun m hm => ?_⟩
    rw [hθτ i m (by omega)]
    simp only [cf]
    rw [if_neg (by omega)]

end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end ConvergentArc

section ArcSeriesEvaluation

open scoped NNReal
open Filter Set

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def eval (f : PowerSeries P) (b : P) : P := ∑' m, PowerSeries.coeff m f * b ^ m

theorem norm_coeff_mul_pow_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (f : PowerSeries P) {b : P} (hb : ‖b‖ ≤ Λ) (m : ℕ) :
    ‖PowerSeries.coeff m f * b ^ m‖ ≤ ‖PowerSeries.coeff m f‖ * Λ ^ m := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb m) (norm_nonneg _)

theorem summable_coeff_mul_pow [CompleteSpace P] {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : PowerSeries P} (hf : WeightedCoeffTendstoZero Λ f)
    {b : P} (hb : ‖b‖ ≤ Λ) : Summable fun m => PowerSeries.coeff m f * b ^ m := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right]
  exact ((norm_coeff_mul_pow_le hΛ f hb m).trans (hN m hm)).trans_lt (half_lt_self hε)

theorem norm_eval_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B) (hf : IsGaussBoundedBy Λ f B)
    {b : P} (hb : ‖b‖ ≤ Λ) : ‖eval f b‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB fun m => (norm_coeff_mul_pow_le hΛ f hb m).trans (hf m)

theorem eval_sub [CompleteSpace P] {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : PowerSeries P} (hf : WeightedCoeffTendstoZero Λ f)
    (hg : WeightedCoeffTendstoZero Λ g) {b : P} (hb : ‖b‖ ≤ Λ) : eval (f - g) b = eval f b - eval g b := by
  rw [eval, eval, eval, ← (summable_coeff_mul_pow hΛ hf hb).tsum_sub (summable_coeff_mul_pow hΛ hg hb)]
  congr 1; ext m; rw [map_sub, sub_mul]

theorem eval_C (a : P) (b : P) : eval (PowerSeries.C a) b = a := by
  rw [eval, tsum_eq_single 0]
  · simp
  · intro m hm; rw [PowerSeries.coeff_C, if_neg hm, zero_mul]

theorem weightedCoeffTendstoZero_C {Λ : ℝ} (a : P) : WeightedCoeffTendstoZero Λ (PowerSeries.C a) := by
  intro ε hε
  refine ⟨1, fun m hm => ?_⟩
  rw [PowerSeries.coeff_C, if_neg (by omega)]; simp [hε.le]

end
end Desingularization.LogResolution.AlgClosedValuedFields.ConvergentArcs

end ArcSeriesEvaluation
