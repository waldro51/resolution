module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartRadical
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

section TorusLocalization

section TorusWeight

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

def HasWeight (i : K →ₐ[k] K') (μ : K') (n : ℤ) (x : K') : Prop := ∃ g, x = i g * μ ^ n

theorem hasWeight_zero (i : K →ₐ[k] K') (μ : K') (n : ℤ) : HasWeight i μ n 0 := ⟨0, by simp⟩

theorem hasWeight_add {i : K →ₐ[k] K'} {μ : K'} {n : ℤ} {x y : K'} (hx : HasWeight i μ n x) (hy : HasWeight i μ n y) :
    HasWeight i μ n (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g + g', by rw [map_add, add_mul]⟩

theorem hasWeight_sub {i : K →ₐ[k] K'} {μ : K'} {n : ℤ} {x y : K'} (hx : HasWeight i μ n x) (hy : HasWeight i μ n y) :
    HasWeight i μ n (x - y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g - g', by rw [map_sub, sub_mul]⟩

theorem hasWeight_mul {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) {n n' : ℤ} {x y : K'} (hx : HasWeight i μ n x)
    (hy : HasWeight i μ n' y) : HasWeight i μ (n + n') (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ]; ring⟩

theorem hasWeight_mul_of_mem_range {i : K →ₐ[k] K'} {μ : K'} {n : ℤ} {a x : K'} (ha : a ∈ i.range) (hx : HasWeight i μ n x) :
    HasWeight i μ n (a * x) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', hg'⟩ := ha
  have e : a = i g' := hg'.symm
  exact ⟨g' * g, by rw [e, map_mul]; ring⟩

theorem eq_zero_of_sum_hasWeight_eq_zero {i : K →ₐ[k] K'} {μ : K'} (hμ : Transcendental i.fieldRange μ) (s : Finset ℤ) (c : ℤ → K')
    (hc : ∀ n ∈ s, HasWeight i μ n (c n)) (h0 : ∑ n ∈ s, c n = 0) : ∀ n ∈ s, c n = 0 := by
  classical
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hμ isAlgebraic_zero
  choose! g hg using hc
  set m : ℤ := -(∑ n ∈ s, |n|) with hm
  have hle : ∀ n ∈ s, m ≤ n := by
    intro n hn
    have h1 : |n| ≤ ∑ n ∈ s, |n| :=
      Finset.single_le_sum (f := fun n => |n|) (fun _ _ => abs_nonneg _) hn
    have h2 := neg_abs_le n
    linarith
  let a : ℤ → i.fieldRange := fun n => ⟨i (g n), ⟨g n, rfl⟩⟩
  let p : Polynomial i.fieldRange := ∑ n ∈ s, Polynomial.C (a n) * Polynomial.X ^ (n - m).toNat
  have hp : Polynomial.aeval μ p = 0 := by
    have : Polynomial.aeval μ p = (∑ n ∈ s, c n) * μ ^ (-m) := by
      simp only [p, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hg n hn]
      have h1 : (μ ^ (n - m).toNat : K') = μ ^ (n - m) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [hle n hn])]
      rw [h1, sub_eq_add_neg, zpow_add₀ hμ0]
      simp [a, mul_assoc]
    rw [this, h0, zero_mul]
  have hp0 : p = 0 := (transcendental_iff.1 hμ) p hp
  intro n hn
  have hcoef := congrArg (fun q => q.coeff (n - m).toNat) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoef
  rw [Finset.sum_eq_single n] at hcoef
  · simp only [if_true] at hcoef
    have : i (g n) = 0 := by
      have := congrArg (fun x : i.fieldRange => (x : K')) hcoef
      simpa [a] using this
    rw [hg n hn, this, zero_mul]
  · intro n' hn' hne
    rw [if_neg]
    intro h
    apply hne
    have e1 := Int.toNat_of_nonneg (show 0 ≤ n - m by linarith [hle n hn])
    have e2 := Int.toNat_of_nonneg (show 0 ≤ n' - m by linarith [hle n' hn'])
    omega
  · intro h
    exact absurd hn h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end TorusWeight

section MonomialClosure

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {π : IdealSheaf k K'} {R' : Subalgebra k K'}

theorem one_mem_monomials (hπ : π R' ⊆ R') : (1 : K') ∈ monomials π R' := by
  refine ⟨R'.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  show f ^ 1 ∈ Submodule.span R' {(1 : K')}
  rw [Submodule.mem_span_singleton]
  exact ⟨⟨f, hπ hf⟩, by simp [Subalgebra.smul_def]⟩

theorem mul_mem_monomials {a b : K'} (ha : a ∈ monomials π R') (hb : b ∈ monomials π R') : a * b ∈ monomials π R' := by
  refine ⟨R'.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ⟨(ha.2.2 hf).1, ?_⟩⟩
  obtain ⟨p, hp⟩ := (ha.2.2 hf).2
  obtain ⟨q, hq⟩ := (hb.2.2 hf).2
  refine ⟨p + q, ?_⟩
  change f ^ p ∈ Submodule.span R' {a} at hp
  change f ^ q ∈ Submodule.span R' {b} at hq
  show f ^ (p + q) ∈ Submodule.span R' {a * b}
  rw [Submodule.mem_span_singleton] at hp hq ⊢
  obtain ⟨r, hr⟩ := hp
  obtain ⟨s, hs⟩ := hq
  refine ⟨r * s, ?_⟩
  rw [pow_add, ← hr, ← hs]
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  ring

theorem mul_inv_mem_monomials {a b : K'} (ha : a ∈ monomials π R') (hb : IsUnitIn R' b) : a * b⁻¹ ∈ monomials π R' := by
  refine ⟨R'.mul_mem ha.1 hb.2.2, mul_ne_zero ha.2.1 (inv_ne_zero hb.2.1),
    fun f hf => ⟨(ha.2.2 hf).1, ?_⟩⟩
  obtain ⟨p, hp⟩ := (ha.2.2 hf).2
  refine ⟨p, ?_⟩
  change f ^ p ∈ Submodule.span R' {a} at hp
  show f ^ p ∈ Submodule.span R' {a * b⁻¹}
  rw [Submodule.mem_span_singleton] at hp ⊢
  obtain ⟨r, hr⟩ := hp
  refine ⟨r * ⟨b, hb.1⟩, ?_⟩
  rw [← hr]
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  have := hb.2.1
  simp only [smul_eq_mul]
  field_simp

theorem mem_monomials_of_mem_closure {M : Set K'} (hπ : π R' ⊆ R') (hM : M ⊆ monomials π R') :
    ∀ m ∈ Submonoid.closure M, m ∈ monomials π R' := by
  intro m hm
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact hM hx
  | one => exact one_mem_monomials hπ
  | mul x y _ _ hx hy => exact mul_mem_monomials hx hy
end

theorem hasWeight_mul_inv {i : K →ₐ[k] K'} {μ : K'} (hμ : μ ≠ 0) {n l : ℤ} {t m : K'} (ht : HasWeight i μ (n + l) t)
    (hm : HasWeight i μ n m) (hm0 : m ≠ 0) : HasWeight i μ l (t * m⁻¹) := by
  obtain ⟨g, rfl⟩ := ht
  obtain ⟨g', rfl⟩ := hm
  have hg' : i g' ≠ 0 := left_ne_zero_of_mul hm0
  refine ⟨g * g'⁻¹, ?_⟩
  rw [map_mul, map_inv₀, zpow_add₀ hμ]
  have : μ ^ n ≠ 0 := zpow_ne_zero n hμ
  field_simp

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end MonomialClosure

section WeightSubmodule

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (i : K →ₐ[k] K') (μ : K') (R' : Subalgebra k K') (M : Set K')

def weightZeroSubalgebra : Subalgebra k K' := Algebra.adjoin k (Set.range i ∩ (R' : Set K'))

def weightMonomials (n : ℤ) : Set K' := {m | m ∈ Submonoid.closure M ∧ HasWeight i μ n m}

def weightSubmodule (n : ℤ) : Submodule (weightZeroSubalgebra i R') K' := Submodule.span (weightZeroSubalgebra i R') (weightMonomials i μ M n)
end

variable {i : K →ₐ[k] K'} {μ : K'} {R' : Subalgebra k K'} {M : Set K'}

theorem mem_range_and_mem_of_mem_weightZeroSubalgebra {a : K'} (ha : a ∈ weightZeroSubalgebra i R') : a ∈ i.range ∧ a ∈ R' := by
  have : weightZeroSubalgebra i R' ≤ i.range ⊓ R' := Algebra.adjoin_le (fun x hx => ⟨hx.1, hx.2⟩)
  exact this ha

theorem hasWeight_of_mem_weightSubmodule {n : ℤ} {x : K'} (hx : x ∈ weightSubmodule i μ R' M n) : HasWeight i μ n x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact hasWeight_zero i μ n
  | add x y _ _ hx hy => exact hasWeight_add hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact hasWeight_mul_of_mem_range (mem_range_and_mem_of_mem_weightZeroSubalgebra a.2).1 hx

theorem mem_spanIn_monomialsOfWeight_of_mem_weightSubmodule {n : ℤ} {x : K'} (hx : x ∈ weightSubmodule i μ R' M n) : x ∈ spanIn R' (weightMonomials i μ M n) := by
  show x ∈ Submodule.span R' (weightMonomials i μ M n)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨(a : K'), (mem_range_and_mem_of_mem_weightZeroSubalgebra a.2).2⟩ : R') • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem mul_mem_monomialsOfWeight_add (hμ : μ ≠ 0) {n n' : ℤ} {x y : K'} (hx : x ∈ weightMonomials i μ M n) (hy : y ∈ weightMonomials i μ M n') :
    x * y ∈ weightMonomials i μ M (n + n') :=
  ⟨Submonoid.mul_mem _ hx.1 hy.1, hasWeight_mul hμ hx.2 hy.2⟩

theorem mul_mem_weightSubmodule_add (hμ : μ ≠ 0) {n n' : ℤ} {x y : K'} (hx : x ∈ weightSubmodule i μ R' M n) (hy : y ∈ weightSubmodule i μ R' M n') :
    x * y ∈ weightSubmodule i μ R' M (n + n') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (mul_mem_monomialsOfWeight_add hμ hx hy)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem mul_mem_iSup_weightSubmodule (hμ : μ ≠ 0) {x y : K'} (hx : x ∈ ⨆ n, weightSubmodule i μ R' M n) (hy : y ∈ ⨆ n, weightSubmodule i μ R' M n) :
    x * y ∈ ⨆ n, weightSubmodule i μ R' M n := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ n, weightSubmodule i μ R' M n) hx ?_ ?_ ?_
  · intro n x hx
    refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ ⨆ n, weightSubmodule i μ R' M n) hy ?_ ?_ ?_
    · intro n' y hy; exact Submodule.mem_iSup_of_mem (n + n') (mul_mem_weightSubmodule_add hμ hx hy)
    · show x * 0 ∈ _; rw [mul_zero]; exact Submodule.zero_mem _
    · intro y z hy hz; show x * (y + z) ∈ _; rw [mul_add]; exact Submodule.add_mem _ hy hz
  · show 0 * y ∈ _; rw [zero_mul]; exact Submodule.zero_mem _
  · intro x z hx hz; show (x + z) * y ∈ _; rw [add_mul]; exact Submodule.add_mem _ hx hz

theorem one_mem_monomialsOfWeight_zero : (1 : K') ∈ weightMonomials i μ M 0 := ⟨Submonoid.one_mem _, 1, by simp⟩

theorem mem_weightSubmodule_zero_of_mem_weightZeroSubalgebra {a : K'} (ha : a ∈ weightZeroSubalgebra i R') : a ∈ weightSubmodule i μ R' M 0 := by
  have : a = (⟨a, ha⟩ : weightZeroSubalgebra i R') • (1 : K') := by rw [Subalgebra.smul_def]; simp
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span one_mem_monomialsOfWeight_zero)

theorem mem_iSup_weightSubmodule_of_mem_adjoin (hμ : μ ≠ 0) (hM : ∀ m ∈ M, ∃ g, ∃ n : ℤ, m = i g * μ ^ n) {x : K'}
    (hx : x ∈ Algebra.adjoin k ((Set.range i ∩ (R' : Set K')) ∪ M)) : x ∈ ⨆ n, weightSubmodule i μ R' M n := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submodule.mem_iSup_of_mem 0 (mem_weightSubmodule_zero_of_mem_weightZeroSubalgebra (Algebra.subset_adjoin hx))
    · obtain ⟨g, n, rfl⟩ := hM _ hx
      exact Submodule.mem_iSup_of_mem n
        (Submodule.subset_span ⟨Submonoid.subset_closure hx, g, rfl⟩)
  | algebraMap r => exact Submodule.mem_iSup_of_mem 0 (mem_weightSubmodule_zero_of_mem_weightZeroSubalgebra (Subalgebra.algebraMap_mem _ r))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_iSup_weightSubmodule hμ hx hy

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end WeightSubmodule

section MonomialWeightIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {π : IdealSheaf k K'} {R' : Subalgebra k K'} {M : Set K'}

theorem mem_monomials_of_mem_weightMonomials (hπ : π R' ⊆ R') (hM : ∀ m ∈ M, m ∈ monomials π R') {n : ℤ} {m : K'} (hm : m ∈ weightMonomials i μ M n) :
    m ∈ monomials π R' :=
  mem_monomials_of_mem_closure hπ hM m hm.1

theorem mem_nonUnitsIn_of_mem_spanIn (hadd : spanIn R' (nonUnitsIn R') = nonUnitsIn R') {T : Set K'} {x : K'} (hT : ∀ t ∈ T, t ∈ nonUnitsIn R')
    (hx : x ∈ spanIn R' T) : x ∈ nonUnitsIn R' := by
  rw [← hadd]
  exact Submodule.span_mono hT hx

theorem mem_span_monomials_of_hasWeight (hμ : Transcendental i.fieldRange μ) (hπ : π R' ⊆ R') (hadd : spanIn R' (nonUnitsIn R') = nonUnitsIn R')
    (hM : ∀ m ∈ M, m ∈ monomials π R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n)
    (hD : BirationalSubalgebras.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set K')) ∪ M)) R') (l : ℤ) {f : K'}
    (hfR : f ∈ R') (hf : HasWeight i μ l f) :
    f ∈ Submodule.span R' {x | x ∈ R' ∧ HasWeight i μ l x ∧ x ∈ monomials π R'} := by
  classical
  have hμ0 : μ ≠ 0 := by rintro rfl; exact hμ isAlgebraic_zero
  have hMm : ∀ m ∈ M, m ∈ monomials π R' := fun m hm => (hM m hm).1
  have hMw : ∀ m ∈ M, ∃ g, ∃ n : ℤ, m = i g * μ ^ n := fun m hm => (hM m hm).2
  have hTR : ∀ {n : ℤ} {m : K'}, m ∈ weightMonomials i μ M n → m ∈ R' := fun hm => (mem_monomials_of_mem_weightMonomials hπ hMm hm).1
  have hWR : ∀ {n : ℤ} {x : K'}, x ∈ weightSubmodule i μ R' M n → x ∈ R' := by
    intro n x hx
    have := mem_spanIn_monomialsOfWeight_of_mem_weightSubmodule hx
    change x ∈ Submodule.span R' _ at this
    clear hx
    induction this using Submodule.span_induction with
    | mem y hy => exact hTR hy
    | zero => exact R'.zero_mem
    | add y z _ _ hy hz => exact R'.add_mem hy hz
    | smul a y _ hy => rw [Subalgebra.smul_def]; exact R'.mul_mem a.2 hy
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hD.2 f hfR
  have hb0 : b ≠ 0 := hbu.2.1
  have hfb : f * b = a := by rw [hfab]; field_simp
  obtain ⟨fa, hfa, hsa⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_weightSubmodule_of_mem_adjoin hμ0 hMw ha)
  obtain ⟨fb, hfbn, hsb⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_weightSubmodule_of_mem_adjoin hμ0 hMw hb)
  obtain ⟨n, hnu⟩ : ∃ n, IsUnitIn R' (fb n) := by
    by_contra hne
    push Not at hne
    have : b ∈ nonUnitsIn R' := by
      refine mem_nonUnitsIn_of_mem_spanIn hadd (T := Set.range fb) (fun t ⟨n, hn⟩ => hn ▸ ⟨hWR (hfbn n), hne n⟩) ?_
      rw [← hsb, Finsupp.sum]
      exact Submodule.sum_mem _ (fun n _ => Submodule.subset_span ⟨n, rfl⟩)
    exact this.2 hbu
  have hcomp : f * fb n = fa (n + l) := by
    let S := fb.support.image (· + l) ∪ fa.support
    let e : ℤ → K' := fun t => f * fb (t - l) - fa t
    have he : ∀ t ∈ S, HasWeight i μ t (e t) := by
      intro t _
      have h1 := hasWeight_mul hμ0 hf (hasWeight_of_mem_weightSubmodule (hfbn (t - l)))
      rw [show l + (t - l) = t by ring] at h1
      exact hasWeight_sub h1 (hasWeight_of_mem_weightSubmodule (hfa t))
    have hsum : ∑ t ∈ S, e t = 0 := by
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ t ∈ S, fb (t - l) = b := by
        rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := fa.support))]
        · rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
          rw [← hsb, Finsupp.sum]
          exact Finset.sum_congr rfl (fun x _ => by simp)
        · intro t _ ht
          by_contra h
          exact ht (Finset.mem_image.2 ⟨t - l, Finsupp.mem_support_iff.2 h, by ring⟩)
      have h2 : ∑ t ∈ S, fa t = a := by
        rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := fb.support.image (· + l)))
          (fun t _ ht => Finsupp.notMem_support_iff.1 ht)]
        rw [← hsa, Finsupp.sum]
      rw [h1, h2, hfb, sub_self]
    have hmem : n + l ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, Finsupp.mem_support_iff.2 hnu.2.1, rfl⟩)
    have := eq_zero_of_sum_hasWeight_eq_zero hμ S e he hsum (n + l) hmem
    simp only [e, add_sub_cancel_right] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, hmT, hmu⟩ : ∃ m ∈ weightMonomials i μ M n, IsUnitIn R' m := by
    by_contra hne
    push Not at hne
    exact (mem_nonUnitsIn_of_mem_spanIn hadd (fun x hx => ⟨hTR hx, hne x hx⟩) (mem_spanIn_monomialsOfWeight_of_mem_weightSubmodule (hfbn n))).2 hnu
  have hspan : f * fb n ∈ Submodule.span R' (weightMonomials i μ M (n + l)) := by
    rw [hcomp]; exact mem_spanIn_monomialsOfWeight_of_mem_weightSubmodule (hfa (n + l))
  have hdiv' : ∀ y ∈ Submodule.span R' (weightMonomials i μ M (n + l)),
      y * m⁻¹ ∈ Submodule.span R' {x | x ∈ R' ∧ HasWeight i μ l x ∧ x ∈ monomials π R'} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem t ht =>
      exact Submodule.subset_span ⟨R'.mul_mem (hTR ht) hmu.2.2, hasWeight_mul_inv hμ0 ht.2 hmT.2 hmu.2.1,
        mul_inv_mem_monomials (mem_monomials_of_mem_weightMonomials hπ hMm ht) hmu⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ hx
  have hdiv := hdiv' _ hspan
  have hfe : f = (m * (fb n)⁻¹) * (f * fb n * m⁻¹) := by
    have := hmu.2.1
    have := hnu.2.1
    field_simp
  rw [hfe]
  have : (m * (fb n)⁻¹) * (f * fb n * m⁻¹) =
      (⟨m * (fb n)⁻¹, R'.mul_mem (hTR hmT) hnu.2.2⟩ : R') • (f * fb n * m⁻¹) := by
    rw [Subalgebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ hdiv

theorem isMonomialIdeal_weightIdeal (hμ : Transcendental i.fieldRange μ) (hπ : π R' ⊆ R') (hadd : spanIn R' (nonUnitsIn R') = nonUnitsIn R')
    (hM : ∀ m ∈ M, m ∈ monomials π R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n)
    (hD : BirationalSubalgebras.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set K')) ∪ M)) R') (l : ℕ) :
    IsMonomialIdeal π (weightIdeal i μ l) R' := by
  unfold IsMonomialIdeal weightIdeal
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro f ⟨hfR, g, rfl⟩
    have hf : HasWeight i μ (l : ℤ) (i g * μ ^ l) := ⟨g, by rw [zpow_natCast]⟩
    refine Submodule.span_mono ?_ (mem_span_monomials_of_hasWeight hμ hπ hadd hM hD (l : ℤ) hfR hf)
    rintro x ⟨hxR, ⟨g', hg'⟩, hxm⟩
    refine ⟨Submodule.subset_span ⟨hxR, g', ?_⟩, hxm⟩
    rw [hg', zpow_natCast]
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    intro x hx
    exact hx.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end MonomialWeightIdeal

section TorusLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def TorusLocalization : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeOneVariable A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w → ∀ y' R',
  IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' → IsLogBlowupPoint B.boundaryIdeal y' R' →
  ∃ M : Set B.K, (∀ m ∈ M, m ∈ monomials B.boundaryIdeal R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n) ∧
    BirationalSubalgebras.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set B.K)) ∪ M)) R' ∧ BirationalSubalgebras.IsLocalSubalgebra R'

variable {k}

theorem pullback_boundaryIdeal_subset (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (R' : Subalgebra k K) :
    pullback F.X F.π R' ⊆ R' := by
  have hX : IsOpenIn F.X F.X := by
    refine ⟨subset_rfl, fun R hR => ?_⟩
    obtain ⟨s, -, -, hs, hXs⟩ := F.var.1
    rw [hXs] at hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
    refine ⟨A, hs A hA, hRA, ?_⟩
    rw [hXs]; exact Set.subset_biUnion_of_mem hA
  intro f hf
  change f ∈ Submodule.span R' _ at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R, hR, hdom, hxR⟩ := hx
    exact hdom.1 ((L.idls.at_pt hX F.idl hR).1 hxR)
  | zero => exact R'.zero_mem
  | add x y _ _ hx hy => exact R'.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R'.mul_mem a.2 hx

theorem cubeWeightIdealMonomial_of_torusLocalization (L : CommutativeAlgebraHypotheses k) (hL : TorusLocalization k) : CubeWeightIdealMonomial k := by
  intro A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint l
  obtain ⟨M, hM, hD, hloc⟩ := hL A B i μ N hc s hs u hu w hw hg y' R' hy' hLogBlowupPoint
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  exact isMonomialIdeal_weightIdeal hμ (pullback_boundaryIdeal_subset L B.F R') (L.base.nonU_add hloc) hM hD l

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial

end TorusLocalization

end TorusLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

structure LogChartData (i : K →ₐ[k] K') (v : Fin 1 → K') (hv0 : ∀ b, v b ≠ 0) (Nf : Fin 1 → ℕ) (g : K)
    (y : Subalgebra k K) (y' : Subalgebra k K') where
  A1 : Subalgebra k K
  r : ℕ
  c : ℕ
  d : ℕ
  e : Fin r → Kˣ
  Q : AddSubmonoid (Fin r → ℤ)
  a : Fin r → ℤ
  yy : Fin c → K
  W : Fin d → K
  a₀ : Fin r → ℤ
  hyA1 : y ∈ spec A1
  hLC : IsLogChart (fun S => spanIn S {i g}) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i A1 e v hv0 Q a Nf) (appendUnits i e v hv0) (cubeChartMonoid Q a Nf) (i ∘ yy) (i ∘ W)
    (Fin.append a₀ 1)
  hy' : y' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i A1 e v hv0 Q a Nf)

theorem nonempty_logChartData [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hGC : LogChartOnBasicOpen k) (hCS : LogChartSaturatedBaseChange k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (i : K →ₐ[k] K') (v : Fin 1 → K') (Nf : Fin 1 → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (hv0 : ∀ b, v b ≠ 0)
    (y : Subalgebra k K) (π : IdealSheaf k K) (g : K) (hRpt : IsPoint y) (hgR : g ∈ y) (hg0 : g ≠ 0)
    (hπR : π y = spanIn y {g}) (hgood : IsLogRegular π y) (y' : Subalgebra k K') (hR' : y' ∈ spec (cubeChartOfGenerator i y g v Nf))
    (hdom : Dominates y' (y.map i)) : Nonempty (LogChartData i v hv0 Nf g y y') := by
  obtain ⟨C⟩ := hgood
  let π₀ : IdealSheaf k K := fun S => spanIn S {g}
  let C₀ : LogCoordinates y (π₀ y) := logCoordOfRadEq C (by rw [hπR])
  have hgMono : g ∈ monomials π₀ y := by
    refine ⟨hgR, hg0, fun x hx => ⟨spanIn_subset y (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, hu⟩ := hMonomialDivEqUnitMulMonomial K π₀ y hRpt C₀ g hgMono
  set u := g / laurentMonomial C₀.e a with hudef
  have hgu : g = u * laurentMonomial C₀.e a := by rw [hudef, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : y ∈ spec (localizationAway A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (localizationAway A f) y hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : y ∈ spec (localizationAway (localizationAway A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : localizationAway A f ≤ localizationAway (localizationAway A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA1 : u ∈ localizationAway (localizationAway A f) s := hA'A1 (hT (by simp))
  have hLCc := hLC
  obtain ⟨-, -, -, -, ⟨-, hPA, -⟩, -, ha₀Q, -, hrad⟩ := hLCc
  have hQA1 : ∀ q ∈ C₀.Q, laurentMonomial C₀.e q ∈ localizationAway (localizationAway A f) s :=
    fun q hq => hPA (Or.inl (Or.inl ⟨q, hq, rfl⟩))
  have hLC1 := isLogChart_cubeBase hB i v hv hgen hv0 hLC
  let π₂ : IdealSheaf k K' := fun S => spanIn S {i g}
  obtain ⟨-, hLC3⟩ := hCS K' _ π₂ (cubeBase i (localizationAway (localizationAway A f) s) v) (C₀.r + 1) C₀.c C₀.d (appendUnits i C₀.e v hv0) (prodNonnegExponents 1 C₀.Q)
    (cubeChartMonoid C₀.Q a Nf) (i ∘ C₀.y) (i ∘ C₀.W) (Fin.append a₀ 1) hLC1 (prodNonnegExponents_le_cubeChartMonoid _ _ _) (cubeChartMonoid_fg C₀.fg a Nf) (mem_saturation_of_nsmul_mem _)
    (radicalIn_spanIn_map_eq_of_mem_spec_cubeChart hB i v hv0 Nf hQA1 haQ ha₀Q huA1 hgu hrad)
  have hR'A3 : y' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubePointGoodOfGood.cubeChart i (localizationAway (localizationAway A f) s) C₀.e v hv0 C₀.Q a Nf) :=
    mem_spec_cubeChart_of_dominates hB i v hv0 Nf hRA1 hQA1 haQ hu hgu hLC3.1 hR' hdom
  exact ⟨⟨_, _, _, _, C₀.e, C₀.Q, a, C₀.y, C₀.W, a₀, hRA1, hLC3, hR'A3⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.CubeWeightIdealMonomial
