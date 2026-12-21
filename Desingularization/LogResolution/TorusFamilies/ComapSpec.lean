module

public import Desingularization.LogResolution.TorusFamilies.LaurentEval

@[expose] public section

section LaurentEvalCoefficients

namespace Desingularization.LogResolution.Torification.LaurentEvaluation
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K'} {x : K'} (h : Desingularization.LogRegularModels.IsUnitIn R x) (z : ℤ) : x ^ z ∈ R := by
  rcases z with n | n
  · simpa using R.pow_mem h.1 n
  · rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem h.2.2 _

theorem isUnitIn_mono {R R' : Subalgebra k K'} (hle : R ≤ R') {x : K'} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R' x :=
  ⟨hle h.1, h.2.1, hle h.2.2⟩

theorem coeff_single_self (n : ℤ) (r : K) : (AddMonoidAlgebra.single n r : K[T;T⁻¹]).coeff n = r := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_single_of_ne {n m : ℤ} (h : m ≠ n) (r : K) :
    (AddMonoidAlgebra.single n r : K[T;T⁻¹]).coeff m = 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm h)]

theorem exists_laurentEval_eq_and_single_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E)
    {f : K'} (hf : f ∈ E) : ∃ φ : K[T;T⁻¹], laurentEval i μ hμ φ = f ∧
      ∀ n, laurentEval i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E := by
  have h := hinv f hf
  clear hf
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxE, l, g, rfl⟩ := hx
    refine ⟨AddMonoidAlgebra.single l g, by rw [laurentEval_single], fun n => ?_⟩
    by_cases hn : n = l
    · subst hn; rw [coeff_single_self, laurentEval_single]; exact hxE
    · rw [coeff_single_of_ne hn, AddMonoidAlgebra.single_zero, map_zero]; exact E.zero_mem
  | zero => exact ⟨0, map_zero _, fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, h1, h2⟩ := hx
    obtain ⟨ψ, h3, h4⟩ := hy
    refine ⟨φ + ψ, by rw [map_add, h1, h3], fun n => ?_⟩
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add, map_add]
    exact E.add_mem (h2 n) (h4 n)
  | smul a x _ hx =>
    obtain ⟨φ, h1, h2⟩ := hx
    refine ⟨AddMonoidAlgebra.single 0 (algebraMap k K a) * φ, ?_, fun n => ?_⟩
    · rw [map_mul, h1, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, Algebra.smul_def]
    · have e : (AddMonoidAlgebra.single 0 (algebraMap k K a) * φ).coeff n =
          algebraMap k K a * φ.coeff n := by
        have := coeff_single_mul 0 n (algebraMap k K a) φ
        rwa [zero_add] at this
      rw [e]
      have e2 : (AddMonoidAlgebra.single n (algebraMap k K a * φ.coeff n) : K[T;T⁻¹]) =
          AddMonoidAlgebra.single 0 (algebraMap k K a) * AddMonoidAlgebra.single n (φ.coeff n) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
      rw [e2, map_mul, laurentEval_single, zpow_zero, mul_one, AlgHom.commutes, ← Algebra.smul_def]
      exact E.smul_mem (h2 n) a

theorem mul_laurentEval_single_coeff_mem_of_mul_mem (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : laurentEval i μ hμ φ = s) (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i F * μ ^ l * laurentEval i μ hμ (AddMonoidAlgebra.single m (φ.coeff m)) ∈ E := by
  obtain ⟨ψ, h1, h2⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hfs
  have e : AddMonoidAlgebra.single l F * φ = ψ := by
    apply laurentEval_injective i μ hμ ht
    rw [map_mul, h1, laurentEval_single, hφ]
  have e2 : ψ.coeff (l + m) = F * φ.coeff m := by rw [← e, coeff_single_mul]
  have := h2 (l + m)
  rw [e2, ← AddMonoidAlgebra.single_mul_single, map_mul, laurentEval_single] at this
  exact this

theorem pow_mul_pow_mul_zpow_eq_map (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) (β c : K) (m : ℤ) (M : ℕ) :
    (i β * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) = i (β ^ M * c ^ (-m)) := by
  have h : (μ ^ m) ^ M * (μ ^ M) ^ (-m) = 1 := by
    rw [← zpow_natCast (μ ^ m), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul, ← zpow_add₀ hμ]
    have : m * (M : ℤ) + (M : ℤ) * -m = 0 := by ring
    rw [this, zpow_zero]
  rw [map_mul, map_pow, map_zpow₀, mul_pow, mul_zpow]
  calc i β ^ M * (μ ^ m) ^ M * ((μ ^ M) ^ (-m) * i c ^ (-m))
      = i β ^ M * i c ^ (-m) * ((μ ^ m) ^ M * (μ ^ M) ^ (-m)) := by ring
    _ = _ := by rw [h, mul_one]

end Desingularization.LogResolution.Torification.LaurentEvaluation

end LaurentEvalCoefficients

section PowerInvariantCoefficients

namespace Desingularization.LogResolution.Torification.LaurentEvaluation

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial

universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_pow_mul_zpow_mem_of_isPowerInvariant (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) (l : ℤ) (F : K) {s : K'} {φ : K[T;T⁻¹]}
    (hφ : laurentEval i μ hμ φ = s) (hφE : ∀ n, laurentEval i μ hμ (AddMonoidAlgebra.single n (φ.coeff n)) ∈ E)
    (hfs : i F * μ ^ l * s ∈ E) (m : ℤ) :
    i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧ i F * μ ^ l * i (φ.coeff m ^ M * c ^ (-m)) ∈ E ∧
      i (φ.coeff m ^ M * c ^ (-m)) = (i (φ.coeff m) * μ ^ m) ^ M * (μ ^ M * i c) ^ (-m) := by
  have hσ := hφE m
  rw [laurentEval_single] at hσ
  have h2 := mul_laurentEval_single_coeff_mem_of_mul_mem i μ hμ ht hinv l F hφ hfs m
  rw [laurentEval_single] at h2
  have eq := (pow_mul_pow_mul_zpow_eq_map i hμ (φ.coeff m) c m M).symm
  refine ⟨?_, ?_, eq⟩
  · rw [eq]
    exact E.mul_mem (E.pow_mem hσ M) (zpow_mem_of_isUnitIn hu _)
  · rw [eq]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ']
    have hre : i F * μ ^ l * (i (φ.coeff m) * μ ^ m * (i (φ.coeff m) * μ ^ m) ^ M' *
        (μ ^ (M' + 1) * i c) ^ (-m))
        = (i F * μ ^ l * (i (φ.coeff m) * μ ^ m)) * (i (φ.coeff m) * μ ^ m) ^ M' *
          (μ ^ (M' + 1) * i c) ^ (-m) := by ring
    rw [hre]
    exact E.mul_mem (E.mul_mem h2 (E.pow_mem hσ M')) (zpow_mem_of_isUnitIn hu _)

theorem exists_coeff_ne_zero_of_laurentEval_ne_zero {i : K →ₐ[k] K'} {μ : K'} {hμ : μ ≠ 0} {φ : K[T;T⁻¹]} (h : laurentEval i μ hμ φ ≠ 0) :
    ∃ m, φ.coeff m ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have hz : φ = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext n
    simp [hc n]
  rw [hz, map_zero]

theorem ne_zero_of_isUnitIn_pow_mul {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'} {M : ℕ} {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) : c ≠ 0 := by
  rintro rfl
  apply hu.2.1
  simp

theorem isUnitIn_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R (i x)) :
    Desingularization.LogRegularModels.IsUnitIn (R.comap i) x := by
  refine ⟨h.1, fun hx => h.2.1 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]
  exact h.2.2

theorem exists_mem_comap_eq_div_of_isAffineChart (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hE : Desingularization.LogRegularModels.IsAffineChart E) (hinv : IsPowerInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) (x : K) :
    ∃ a ∈ E.comap i, ∃ b ∈ E.comap i, b ≠ 0 ∧ x = a / b := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hc := ne_zero_of_isUnitIn_pow_mul hu
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hE.2.1 (i x)
  obtain ⟨φ, hφ, hφE⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hb
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero_of_laurentEval_ne_zero (hφ ▸ hb0)
  have hfs : i x * μ ^ (0 : ℤ) * b ∈ E := by
    rw [zpow_zero, mul_one, hx, div_mul_cancel₀ _ hb0]
    exact ha
  obtain ⟨h1, h2, -⟩ := coeff_pow_mul_zpow_mem_of_isPowerInvariant i μ hμ ht hinv hM hu 0 x hφ hφE hfs m
  have hne : φ.coeff m ^ M * c ^ (-m) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hm) (zpow_ne_zero _ hc)
  refine ⟨x * (φ.coeff m ^ M * c ^ (-m)), ?_, φ.coeff m ^ M * c ^ (-m), h1, hne, ?_⟩
  · show i _ ∈ E
    rw [map_mul]
    simpa using h2
  · rw [mul_div_assoc, div_self hne, mul_one]

end Desingularization.LogResolution.Torification.LaurentEvaluation

end PowerInvariantCoefficients

section ComapSpec

namespace Desingularization.LogResolution.Torification.LaurentEvaluation
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isUnitIn_map_mul_mem_of_mem_spec (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) (l : ℤ) (F : K)
    (hf : i F * μ ^ l ∈ R') :
    ∃ D : K, i D ∈ E ∧ i F * μ ^ l * i D ∈ E ∧ Desingularization.LogRegularModels.IsUnitIn R' (i D) := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨hloc, hle, hfr⟩ := hb.spec_iff.1 hR
  obtain ⟨a, ha, s, hs, hsU, hfe⟩ := hfr _ hf
  obtain ⟨φ, hφ, hφE⟩ := exists_laurentEval_eq_and_single_mem i μ hμ hinv hs
  have hfs : i F * μ ^ l * s ∈ E := by
    rw [hfe, div_mul_cancel₀ _ hsU.2.1]
    exact ha
  have hex : ∃ m, Desingularization.LogRegularModels.IsUnitIn R' (laurentEval i μ hμ (AddMonoidAlgebra.single m (φ.coeff m))) := by
    by_contra hc
    push Not at hc
    have hmem : s ∈ Desingularization.LogRegularModels.nonUnits R' := by
      rw [← hb.nonU_add hloc, ← hφ, laurentEval_eq_sum_single]
      exact Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨hle (hφE n), hc n⟩
    exact hmem.2 hsU
  obtain ⟨m, hm⟩ := hex
  obtain ⟨h1, h2, heq⟩ := coeff_pow_mul_zpow_mem_of_isPowerInvariant i μ hμ ht hinv hM hu l F hφ hφE hfs m
  rw [laurentEval_single] at hm
  refine ⟨_, h1, h2, ⟨hle h1, ?_, ?_⟩⟩
  · rw [heq]
    exact mul_ne_zero (pow_ne_zero _ hm.2.1) (zpow_ne_zero _ hu.2.1)
  · rw [heq, mul_inv, ← inv_pow, zpow_neg, inv_inv]
    exact R'.mul_mem (R'.pow_mem hm.2.2 _) (zpow_mem_of_isUnitIn (isUnitIn_mono hle hu) _)

theorem comap_mem_spec_comap (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (μ : K') (ht : Transcendental i.fieldRange μ)
    {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) :
    R'.comap i ∈ Desingularization.LogRegularModels.spec (E.comap i) := by
  obtain ⟨hloc, hle, -⟩ := hb.spec_iff.1 hR
  refine hb.spec_iff.2 ⟨fun x hx => ?_, fun x hx => hle hx, fun x hx => ?_⟩
  · rcases hloc (i x) hx with h | h
    · exact Or.inl (isUnitIn_comap i h)
    · right
      apply isUnitIn_comap i
      simpa using h
  · have hx' : i x * μ ^ (0 : ℤ) ∈ R' := by simpa using hx
    obtain ⟨D, h1, h2, h3⟩ := exists_isUnitIn_map_mul_mem_of_mem_spec hb i μ ht hinv hM hu hR 0 x hx'
    have hD : D ≠ 0 := fun h => h3.2.1 (by simp [h])
    refine ⟨x * D, ?_, D, h1, isUnitIn_comap i h3, ?_⟩
    · show i (x * D) ∈ E
      rw [map_mul]
      simpa using h2
    · rw [mul_div_assoc, div_self hD, mul_one]

end Desingularization.LogResolution.Torification.LaurentEvaluation

end ComapSpec
