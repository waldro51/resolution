module

public import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
public import Desingularization.CompleteValuedFields.SupNormMul
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

section CoeffNormBound

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

def CoeffNormLe (r : ℝ) (f : MvPowerSeries σ P) : Prop := ∀ I, ‖coeff I f‖ ≤ r

lemma CoeffNormLe.mono {r s : ℝ} {f : MvPowerSeries σ P} (h : CoeffNormLe r f) (hrs : r ≤ s) : CoeffNormLe s f :=
  fun I => (h I).trans hrs

lemma CoeffNormLe.hasBoundedCoeffs {r : ℝ} {f : MvPowerSeries σ P} (h : CoeffNormLe r f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨r, h⟩

lemma coeffNormLe_zero {r : ℝ} (hr : 0 ≤ r) : CoeffNormLe r (0 : MvPowerSeries σ P) := fun I => by simpa using hr

lemma coeffNormLe_one : CoeffNormLe 1 (1 : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma CoeffNormLe.add {r : ℝ} {f g : MvPowerSeries σ P} (hf : CoeffNormLe r f) (hg : CoeffNormLe r g) : CoeffNormLe r (f + g) :=
  fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma CoeffNormLe.neg {r : ℝ} {f : MvPowerSeries σ P} (hf : CoeffNormLe r f) : CoeffNormLe r (-f) :=
  fun I => by rw [map_neg, norm_neg]; exact hf I

lemma CoeffNormLe.mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {f g : MvPowerSeries σ P} (hf : CoeffNormLe r f)
    (hg : CoeffNormLe s g) : CoeffNormLe (r * s) (f * g) := by
  classical
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hr hs hf hg

lemma CoeffNormLe.smul (c : P) {r : ℝ} {f : MvPowerSeries σ P} (hf : CoeffNormLe r f) : CoeffNormLe (‖c‖ * r) (c • f) :=
  fun I => by
    rw [coeff_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (hf I) (norm_nonneg _)

lemma coeffNormLe_sum {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 0 ≤ r) (f : ι → MvPowerSeries σ P)
    (h : ∀ i ∈ s, CoeffNormLe r (f i)) : CoeffNormLe r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_zero hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffNormLe_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ P)
    (h : ∀ i ∈ s, CoeffNormLe 1 (f i)) : CoeffNormLe 1 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNormLe_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (h a (Finset.mem_insert_self _ _)).mul zero_le_one zero_le_one
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma CoeffNormLe.pow {f : MvPowerSeries σ P} (h : CoeffNormLe 1 f) (n : ℕ) : CoeffNormLe 1 (f ^ n) := by
  induction n with
  | zero => simpa using coeffNormLe_one
  | succ n ih => rw [pow_succ]; simpa using ih.mul zero_le_one zero_le_one h

lemma norm_coeff_mul_lt_one [DecidableEq σ] {f g : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ < 1)
    (hg : CoeffNormLe 1 g) (J : σ →₀ ℕ) : ‖coeff J (f * g)‖ < 1 := by
  rw [coeff_mul]
  obtain ⟨q, -, hq⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal J) ⟨(0, J), by simp⟩ (fun q => coeff q.1 f * coeff q.2 g)
  refine lt_of_le_of_lt hq ?_
  rw [norm_mul]
  calc ‖coeff q.1 f‖ * ‖coeff q.2 g‖ ≤ ‖coeff q.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

end CoeffNormBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries (Fin m) P) := NoZeroDivisors.to_isDomain _

instance instFaithfulSMulMvPowerSeries : FaithfulSMul P (MvPowerSeries (Fin m) P) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => by
    have := congrArg (MvPowerSeries.coeff (0 : Fin m →₀ ℕ)) h
    simpa [MvPowerSeries.algebraMap_apply] using this

lemma hasBoundedCoeffs_of_mem_spanRange {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖)
    {z : MvPowerSeries (Fin m) P} (hz : z ∈ spanRange Ψ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨h, rfl⟩ := hx; exact ⟨_, hc h⟩
  | zero => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  | add x y _ _ hx hy => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hx hy
  | smul c x _ hx => exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul c hx

end

end Desingularization.LogResolution.FiberSystems.IntegralCoefficientBounds
