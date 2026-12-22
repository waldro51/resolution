module

public import Desingularization.LogResolution.TorusFamilies.MaxHomogeneousSubideal
public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
public import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
public import Desingularization.LogResolution.LogChartAlgebra.LogCharts
public import Desingularization.NormalizedBlowupModels.ToricLogRegularity
public import Mathlib.GroupTheory.Archimedean

@[expose] public section

section ResidueTranscendenceBasis

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousCoordinates
open Desingularization.LogRegularModels IsLocalRing MvPolynomial
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_image_coe (R : Subalgebra k K) (T : Set R) :
    Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' T) = ((↑) : R → K) '' (Ideal.span T : Set R) := by
  unfold Desingularization.LogRegularModels.spanIn
  have h : (((↑) : R → K)) = (Algebra.linearMap R K : R → K) := rfl
  rw [h, Submodule.span_image, Submodule.map_coe]

theorem mem_spanIn_singleton (R : Subalgebra k K) (a x : K) :
    x ∈ Desingularization.LogRegularModels.spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold Desingularization.LogRegularModels.spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem radical_singleton_subset_of_pow_mem (R : Subalgebra k K) {a b : K} (N : ℕ) (h : a ^ N ∈ Desingularization.LogRegularModels.spanIn R {b}) :
    Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  rw [mem_spanIn_singleton] at h hn
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨r, hr, hra⟩ := hn
  refine ⟨hf, n * N, (mem_spanIn_singleton R _ _).2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩⟩
  rw [pow_mul, hra, mul_pow, hsb]; ring

end

end Desingularization.LogResolution.Torification.HomogeneousCoordinates

end ResidueTranscendenceBasis

section LaurentMonomialUnits

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousCoordinates
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_zpow {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  have hp : ∀ m : ℕ, Desingularization.LogRegularModels.IsUnitIn R (x ^ m) := fun m => by
    induction m with
    | zero => simpa using isUnitIn_one R
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hx
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hp m
  · rw [zpow_neg, zpow_natCast]
    exact isUnitIn_inv (hp m)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul_mem_spanIn {R : Subalgebra k K} {A : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R A) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R A := by
  have := Submodule.smul_mem (Submodule.span R A) (⟨r, hr⟩ : R) (show x ∈ Submodule.span R A from hx)
  show r * x ∈ Submodule.span R A
  simpa [Subalgebra.smul_def] using this

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {A B : Set K} (h : A ⊆ Desingularization.LogRegularModels.spanIn R B) : Desingularization.LogRegularModels.spanIn R A ⊆ Desingularization.LogRegularModels.spanIn R B :=
  fun _ hx => Submodule.span_le.2 h hx

theorem subset_spanIn (R : Subalgebra k K) (A : Set K) : A ⊆ Desingularization.LogRegularModels.spanIn R A := Submodule.subset_span

theorem spanIn_subset_subalgebra {R : Subalgebra k K} {A : Set K} (hA : A ⊆ R) : Desingularization.LogRegularModels.spanIn R A ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R A at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hA hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) : Desingularization.LogRegularModels.spanIn A X ⊆ Desingularization.LogRegularModels.spanIn R X := by
  intro x hx
  change x ∈ Submodule.span A X at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_spanIn R X hy
  | zero => exact (Submodule.span R X).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span R X).add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h r.2) hy

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  simp only [LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by simp [LogCharts.laurentMonomial]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  classical
  unfold LogCharts.laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  unfold LogCharts.laurentMonomial
  exact Units.ne_zero _

end Desingularization.LogResolution.Torification.HomogeneousCoordinates

end LaurentMonomialUnits

section HomogeneousLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_localizationAt_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.localizationAt A q ↔ ∃ a : A, ∃ b : A, b ∉ q ∧ x = a / b := by
  have hb0 : ∀ b : A, b ∉ q → (b : K) ≠ 0 := fun b hb h0 =>
    hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
  have h1 : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, b * b', fun h => (hq.mem_or_mem h).elim hb hb', ?_⟩
      have := hb0 b hb
      have := hb0 b' hb'
      push_cast
      field_simp
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hq.mem_or_mem h).elim hb hb', ?_⟩
      have := hb0 b hb
      have := hb0 b' hb'
      push_cast
      field_simp
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2))
      (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (a : A) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A q) (a : K) ↔ a ∉ q := by
  constructor
  · rintro ⟨-, ha0, hinv⟩ haq
    obtain ⟨x, b, hb, hx⟩ := (mem_localizationAt_iff hq).1 hinv
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
    have e : (b : K) = (a : K) * x := by
      rw [eq_div_iff hb0] at hx
      rw [← hx]
      field_simp
    have : b = a * x := Subtype.ext (by push_cast; exact e)
    exact hb (this ▸ q.mul_mem_right x haq)
  · intro ha
    have ha0 : (a : K) ≠ 0 := fun h0 => ha (by rw [show a = 0 from Subtype.ext h0]; exact q.zero_mem)
    exact ⟨Algebra.subset_adjoin (Or.inl a.2), ha0, Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩

theorem localizationAt_mem_spec {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) : Desingularization.LogRegularModels.localizationAt A q ∈ Desingularization.LogRegularModels.spec A :=
  ⟨q, hq, rfl⟩

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ Desingularization.LogRegularModels.localizationAt A q :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

end

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

noncomputable abbrev localizationMaxHomogeneousSubideal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) : Subalgebra k K' :=
  Desingularization.LogRegularModels.localizationAt E (maxHomogeneousSubideal i μ E ht hinv p)

section
variable (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
include hp

theorem localizationMaxHomogeneousSubideal_mem_spec : localizationMaxHomogeneousSubideal ht hinv p ∈ Desingularization.LogRegularModels.spec E := localizationAt_mem_spec (maxHomogeneousSubideal_isPrime ht hinv hp)

theorem isUnitIn_localizationMaxHomogeneousSubideal_iff (a : E) : Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv p) (a : K') ↔ a ∉ maxHomogeneousSubideal i μ E ht hinv p :=
  isUnitIn_localizationAt_iff (maxHomogeneousSubideal_isPrime ht hinv hp) a

include hb hR hpU in
theorem le_localizationMaxHomogeneousSubideal : R' ≤ localizationMaxHomogeneousSubideal ht hinv p := by
  intro x hx
  obtain ⟨a, ha, b, hbE, hbU, rfl⟩ := (hb.spec_iff.1 hR).2.2 x hx
  refine (mem_localizationAt_iff (maxHomogeneousSubideal_isPrime ht hinv hp)).2 ⟨⟨a, ha⟩, ⟨b, hbE⟩, fun h => ?_, rfl⟩
  exact (hpU ⟨b, hbE⟩).1 (maxHomogeneousSubideal_le ht hinv p h) hbU

include hpU in
theorem isUnitIn_localization_iff_of_isPowerHomogeneous (a : E) (hh : IsPowerHomogeneous i μ (a : K')) : Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv p) (a : K') ↔ Desingularization.LogRegularModels.IsUnitIn R' (a : K') := by
  rw [isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp]
  constructor
  · intro h
    by_contra h'
    exact h (mem_maxHomogeneousSubideal ht hinv hh ((hpU a).2 h'))
  · intro h h'
    exact (hpU a).1 (maxHomogeneousSubideal_le ht hinv p h') h

variable (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hG : GradingProperties k)
include hb hR hpU hG htop

theorem mem_spanIn_of_mem_spanIn_localization {S : Set K'} (hS : ∀ f ∈ S, IsPowerHomogeneous i μ f) {x : K'} (hx : IsPowerHomogeneous i μ x)
    (hxs : x ∈ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) S) : x ∈ Desingularization.LogRegularModels.spanIn R' S := by
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := localizationMaxHomogeneousSubideal ht hinv p)
    (muGrading_isInvariant i ht htop hinv) (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp) (fun f hf => (isHomogeneous_muGrading_iff i ht htop f).2 (hS f hf))
    ((isHomogeneous_muGrading_iff i ht htop x).2 hx) hxs
  have hU' := (isUnitIn_localization_iff_of_isPowerHomogeneous ht hinv hp hpU ⟨h, hE⟩ ((isHomogeneous_muGrading_iff i ht htop h).1 hh)).1 hU
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  have := mul_mem_spanIn hU'.2.2 (spanIn_subset_spanIn_of_le hle S hhx)
  rwa [← mul_assoc, inv_mul_cancel₀ hU'.2.1, one_mul] at this

theorem mem_of_mem_localization_of_isPowerHomogeneous {x : K'} (hx : IsPowerHomogeneous i μ x) (hxs : x ∈ localizationMaxHomogeneousSubideal ht hinv p) : x ∈ R' := by
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {1} :=
    (mem_spanIn_singleton _ _ _).2 ⟨x, hxs, (mul_one x).symm⟩
  have := mem_spanIn_of_mem_spanIn_localization hb ht hinv hR hp hpU htop hG (S := {1})
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact ⟨0, hasPowerWeight_one i⟩) hx h1
  obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton _ _ _).1 this
  simpa using hr

theorem isUnitIn_of_isUnitIn_localization {x : K'} (hx : IsPowerHomogeneous i μ x) (hxU : Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv p) x) : Desingularization.LogRegularModels.IsUnitIn R' x := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨mem_of_mem_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG ⟨l, hl⟩ hxU.1, hxU.2.1,
    mem_of_mem_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG ⟨-l, hasPowerWeight_inv i hl⟩ hxU.2.2⟩

theorem mem_nonUnits_localization_of_isPowerHomogeneous {x : K'} (hx : IsPowerHomogeneous i μ x) (hxR : x ∈ R') (hxU : ¬ Desingularization.LogRegularModels.IsUnitIn R' x) :
    x ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) :=
  ⟨le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU hxR, fun h => hxU (isUnitIn_of_isUnitIn_localization hb ht hinv hR hp hpU htop hG hx h)⟩

end
end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end HomogeneousLocalization

section HomogeneousLogCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : LocalizationAxioms k) (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {p : Ideal E} (hp : p.IsPrime)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
include hb hp

theorem nonUnits_localization_eq_spanIn_homogeneous : Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) =
    Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {f | f ∈ E ∧ f ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ∧ IsHomogeneous (muGrading i ht htop) f} := by
  have hq := maxHomogeneousSubideal_isPrime ht hinv hp
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  apply Set.Subset.antisymm
  · rintro f ⟨hf, hfU⟩
    obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff hq).1 hf
    have hbu := (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp b).2 hbq
    have haq : a ∈ maxHomogeneousSubideal i μ E ht hinv p := by
      by_contra h
      exact hfU (isUnitIn_div ((isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp a).2 h) hbu)
    have h1 := maxHomogeneousSubideal_le_span_homogeneous ht hinv p haq
    have h2 : (a : K') ∈ Desingularization.LogRegularModels.spanIn E (((↑) : E → K') '' {x : E | IsPowerHomogeneous i μ (x : K') ∧ x ∈ p}) := by
      rw [spanIn_image_coe]; exact ⟨a, h1, rfl⟩
    have h3 := spanIn_subset_spanIn_of_le (le_localizationAt E (maxHomogeneousSubideal i μ E ht hinv p)) _ h2
    have h4 : Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) (((↑) : E → K') '' {x : E | IsPowerHomogeneous i μ (x : K') ∧ x ∈ p}) ⊆
        Desingularization.LogRegularModels.spanIn (localizationMaxHomogeneousSubideal ht hinv p) {f | f ∈ E ∧ f ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) ∧ IsHomogeneous (muGrading i ht htop) f} := by
      apply spanIn_subset_of_subset_spanIn
      rintro _ ⟨y, ⟨hyh, hyp⟩, rfl⟩
      apply subset_spanIn
      refine ⟨y.2, ⟨le_localizationAt E _ y.2, fun h => ?_⟩, (isHomogeneous_muGrading_iff i ht htop _).2 hyh⟩
      exact (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp y).1 h (mem_maxHomogeneousSubideal ht hinv hyh hyp)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_mem_spanIn hbu.2.2 (h4 h3)
  · intro f hf
    rw [← hb.nonU_add hloc]
    exact Submodule.span_mono (fun f hf => hf.2.1) hf

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end HomogeneousLogCoordinates

section WeightZeroSubalgebra

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

abbrev weightZeroSubalgebra (i : K →ₐ[k] K') (R' : Subalgebra k K') : Subalgebra k K' := (R'.comap i).map i

theorem mem_weightZeroSubalgebra_iff {R' : Subalgebra k K'} {x : K'} : x ∈ weightZeroSubalgebra i R' ↔ x ∈ R' ∧ HasPowerWeight i μ 0 x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, hasPowerWeight_zero_map i f⟩
  · rintro ⟨hx, g, rfl⟩
    refine ⟨g, ?_, by simp⟩
    show i g ∈ R'
    simpa using hx

theorem weightZeroSubalgebra_le (R' : Subalgebra k K') : weightZeroSubalgebra i R' ≤ R' := by
  rintro _ ⟨f, hf, rfl⟩
  exact hf

theorem mem_span_weightZeroSubalgebra_of_mem_spanIn (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
    {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E)
    {S : Set K'} (hS : ∀ f ∈ S, IsPowerHomogeneous i μ f) {l : ℤ} {x : K'} (hx : HasPowerWeight i μ l x) (hxs : x ∈ Desingularization.LogRegularModels.spanIn R' S) :
    x ∈ Submodule.span (weightZeroSubalgebra i R') {z | ∃ s ∈ S, ∃ a ∈ R', IsPowerHomogeneous i μ a ∧ HasPowerWeight i μ l z ∧ z = a * s} := by
  classical
  have hμ := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := R') (muGrading_isInvariant i ht htop hinv) hR
    (fun f hf => (isHomogeneous_muGrading_iff i ht htop f).2 (hS f hf)) ((isHomogeneous_muGrading_iff i ht htop x).2 ⟨l, hx⟩) hxs
  obtain ⟨wh, hwh⟩ := (isHomogeneous_muGrading_iff i ht htop h).1 hh
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  obtain ⟨n, f, gg, hsum⟩ := (Submodule.mem_span_set' (R := E)).1 (show h * x ∈ Submodule.span E S from hhx)
  have hdec : ∀ j, ∃ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → K'),
      (∀ m, c m ∈ (muGrading i ht htop).pc m ∧ c m ∈ E) ∧ ((f j : E) : K') = ∑ m ∈ s, c m :=
    fun j => hG.decomp (muGrading_isInvariant i ht htop hinv) (f j).2
  choose s c hc hfc using hdec
  have hw : ∀ j, ∃ w, HasPowerWeight i μ w ((gg j : S) : K') := fun j => hS _ (gg j).2
  choose w hw using hw
  set P := (Finset.univ : Finset (Fin n)).sigma s with hP
  let term : (Σ _ : Fin n, Fin 1 → ℤ) → K' := fun q => c q.1 q.2 * (gg q.1 : K')
  let wt : (Σ _ : Fin n, Fin 1 → ℤ) → ℤ := fun q => q.2 0 + w q.1
  have hterm : ∀ q, HasPowerWeight i μ (wt q) (term q) := fun q =>
    hasPowerWeight_mul i hμ ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1) (hw q.1)
  have htot : ∑ q ∈ P, term q = h * x := by
    rw [← hsum, hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, hfc j, smul_eq_mul, Finset.sum_mul]
  set T := P.image wt ∪ {l + wh} with hT
  have hTl : l + wh ∈ T := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let W : ℤ → K' := fun t => (∑ q ∈ P with wt q = t, term q) - if t = l + wh then h * x else 0
  have hWmem : ∀ t ∈ T, W t ∈ WeightGrading.weightSubmodule i μ t := by
    intro t _
    rw [WeightGrading.mem_weightSubmodule]
    refine hasPowerWeight_sub i (hasPowerWeight_sum i _ _ fun q hq => ?_) ?_
    · have := (Finset.mem_filter.1 hq).2
      rw [← this]
      exact hterm q
    · split_ifs with h'
      · rw [h', add_comm]
        exact hasPowerWeight_mul i hμ hwh hx
      · exact hasPowerWeight_zero i t
  have hWsum : ∑ t ∈ T, W t = 0 := by
    simp only [W, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_union_left _ (Finset.mem_image_of_mem wt hq))]
    rw [Finset.sum_ite_eq' T (l + wh) (fun _ => h * x), if_pos hTl, htot, sub_self]
  have h0 := Desingularization.Families.TranscendentalPowers.eq_zero_of_sum_eq_zero_of_iSupIndep (WeightGrading.iSupIndep_weightSubmodule i μ ht) T W hWmem hWsum (l + wh) hTl
  have hfil : h * x = ∑ q ∈ P with wt q = l + wh, term q := by
    simp only [W] at h0
    exact (sub_eq_zero.1 h0).symm
  have hx' : x = ∑ q ∈ P with wt q = l + wh, (h⁻¹ * c q.1 q.2) * (gg q.1 : K') := by
    have : x = h⁻¹ * (h * x) := by rw [← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
    rw [this, hfil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
  rw [hx']
  refine Submodule.sum_mem _ fun q hq => Submodule.subset_span
    ⟨_, (gg q.1).2, h⁻¹ * c q.1 q.2, R'.mul_mem hU.2.2 (hle (hc q.1 q.2).2), ⟨-wh + q.2 0, ?_⟩, ?_, rfl⟩
  · exact hasPowerWeight_mul i hμ (hasPowerWeight_inv i hwh) ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1)
  · have hq' : q.2 0 + w q.1 = l + wh := (Finset.mem_filter.1 hq).2
    have := hasPowerWeight_mul i hμ (hasPowerWeight_mul i hμ (hasPowerWeight_inv i hwh) ((mem_muGrading_component_iff i ht htop _ _).1 (hc q.1 q.2).1)) (hw q.1)
    convert this using 1
    omega

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end WeightZeroSubalgebra

section WeightSpace

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

theorem hasPowerWeight_mul_of_hasPowerWeight_zero {l : ℤ} {c x : K'} (hc : HasPowerWeight i μ 0 c) (hx : HasPowerWeight i μ l x) : HasPowerWeight i μ l (c * x) := by
  obtain ⟨g, rfl⟩ := hc
  obtain ⟨g', rfl⟩ := hx
  exact ⟨g * g', by rw [map_mul, zpow_zero]; ring⟩

variable (i μ) in
def weightSpace (R' : Subalgebra k K') (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' where
  carrier := {f | f ∈ R' ∧ HasPowerWeight i μ l f}
  add_mem' := fun ha hb => ⟨R'.add_mem ha.1 hb.1, hasPowerWeight_add i ha.2 hb.2⟩
  zero_mem' := ⟨R'.zero_mem, hasPowerWeight_zero i l⟩
  smul_mem' := fun c x hx => by
    rw [Subalgebra.smul_def]
    exact ⟨R'.mul_mem (weightZeroSubalgebra_le R' c.2) hx.1, hasPowerWeight_mul_of_hasPowerWeight_zero ((mem_weightZeroSubalgebra_iff (μ := μ)).1 c.2).2 hx.2⟩

theorem exists_isUnitIn_hasPowerWeight_generator (hμ : μ ≠ 0) (R' : Subalgebra k K') : ∃ (lam : ℤ) (ν : K'), Desingularization.LogRegularModels.IsUnitIn R' ν ∧ HasPowerWeight i μ lam ν ∧
    ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam := by
  let L : AddSubgroup ℤ :=
    { carrier := {w | ∃ a, Desingularization.LogRegularModels.IsUnitIn R' a ∧ HasPowerWeight i μ w a}
      zero_mem' := ⟨1, isUnitIn_one R', hasPowerWeight_one i⟩
      add_mem' := fun ⟨a, ha, hwa⟩ ⟨b, hb, hwb⟩ => ⟨a * b, isUnitIn_mul ha hb, hasPowerWeight_mul i hμ hwa hwb⟩
      neg_mem' := fun ⟨a, ha, hwa⟩ => ⟨a⁻¹, isUnitIn_inv ha, hasPowerWeight_inv i hwa⟩ }
  obtain ⟨lam, hL⟩ := Int.subgroup_cyclic L
  have hlam : lam ∈ L := by rw [hL]; exact AddSubgroup.subset_closure rfl
  obtain ⟨ν, hν, hνw⟩ := hlam
  refine ⟨lam, ν, hν, hνw, fun a w ha hw => ?_⟩
  have hwL : w ∈ L := ⟨a, ha, hw⟩
  rw [hL, AddSubgroup.mem_closure_singleton] at hwL
  obtain ⟨n, rfl⟩ := hwL
  exact ⟨n, by simp⟩

theorem exists_eq_mul_zpow_of_isUnitIn {R' : Subalgebra k K'} {lam : ℤ} {ν : K'} (hμ : μ ≠ 0) (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hνw : HasPowerWeight i μ lam ν)
    (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam) {a : K'} {w : ℤ} (ha : Desingularization.LogRegularModels.IsUnitIn R' a)
    (hw : HasPowerWeight i μ w a) : ∃ n : ℤ, w = n * lam ∧ a * ν ^ (-n) ∈ weightZeroSubalgebra i R' ∧ a = a * ν ^ (-n) * ν ^ n := by
  obtain ⟨n, rfl⟩ := hL a w ha hw
  refine ⟨n, rfl, (mem_weightZeroSubalgebra_iff (μ := μ)).2 ⟨R'.mul_mem ha.1 (LaurentEvaluation.zpow_mem_of_isUnitIn hν _), ?_⟩, ?_⟩
  · have h := hasPowerWeight_mul i hμ hw (hasPowerWeight_zpow i hμ hνw (-n))
    convert h using 1
    ring
  · rw [mul_assoc, ← zpow_add₀ hν.2.1, neg_add_cancel, zpow_zero, mul_one]

theorem weightSpace_fg (hb : LocalizationAxioms k) (hG : GradingProperties k) (hGL : GradedLocalChart k) (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {M : ℕ} (hM : 0 < M) (hE : Desingularization.LogRegularModels.IsAffineChart E)
    (hinv : IsPowerInvariant i μ E) {c : K} (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) (l : ℤ) :
    (weightSpace i μ R' l).FG := by
  classical
  obtain ⟨-, hcl2, -, -⟩ := hGL K K' i μ E M c ht htop hM hE hinv hu
  obtain ⟨S, hSf, hSE, hSw, hSspan⟩ := hcl2 l
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  refine ⟨hSf.toFinset, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro s hs
    rw [Set.Finite.coe_toFinset] at hs
    exact ⟨hle (hSE hs), hSw s hs⟩
  · intro f hf
    have h1 : f ∈ Desingularization.LogRegularModels.spanIn R' S := by
      rw [← hSspan R' hR]
      exact subset_spanIn _ _ hf
    have h2 := mem_span_weightZeroSubalgebra_of_mem_spanIn hb hG ht htop hinv hR (fun s hs => ⟨l, hSw s hs⟩) hf.2 h1
    rw [Set.Finite.coe_toFinset]
    refine Submodule.span_le.2 ?_ h2
    rintro z ⟨s, hs, a, ha, hah, hz, rfl⟩
    by_cases h0 : a * s = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · have hw0 : HasPowerWeight i μ (l - l) a :=
        hasPowerWeight_of_mul i ht (by rwa [mul_comm]) (hSw s hs) (by rwa [mul_comm]) hah
      rw [sub_self] at hw0
      have haA : a ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra_iff (μ := μ)).2 ⟨ha, hw0⟩
      have hm := Submodule.smul_mem (Submodule.span (weightZeroSubalgebra i R') S) (⟨a, haA⟩ : weightZeroSubalgebra i R')
        (Submodule.subset_span hs)
      rwa [Subalgebra.smul_def] at hm

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end WeightSpace

section NonUnitsHomogeneous

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

theorem mem_maxHomogeneousSubideal_of_sum_mem_of_injOn (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E} {ι : Type*}
    (s : Finset ι) (w : ι → ℤ) (hw : Set.InjOn w s) (x : ι → E)
    (hx : ∀ j ∈ s, HasPowerWeight i μ (w j) (x j : K')) (hsum : ∑ j ∈ s, x j ∈ maxHomogeneousSubideal i μ E ht hinv p) :
    ∀ j ∈ s, x j ∈ maxHomogeneousSubideal i μ E ht hinv p := by
  classical
  intro j₀ hj₀
  let t : ℤ → E := fun m => ∑ j ∈ s with w j = m, x j
  have h1 : ∑ m ∈ s.image w, t m = ∑ j ∈ s, x j :=
    Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem w hj) x
  have hT : ∀ m ∈ s.image w, HasPowerWeight i μ m (t m : K') := by
    intro m _
    simp only [t]
    push_cast
    exact hasPowerWeight_sum i _ _ fun j hj => (Finset.mem_filter.1 hj).2 ▸ hx j (Finset.mem_filter.1 hj).1
  have h2 := mem_maxHomogeneousSubideal_of_sum_mem ht hinv (s.image w) t hT (h1 ▸ hsum) (w j₀) (Finset.mem_image_of_mem w hj₀)
  have : t (w j₀) = x j₀ := by
    show ∑ j ∈ s with w j = w j₀, x j = x j₀
    refine Finset.sum_eq_single_of_mem (s := Finset.filter (fun j => w j = w j₀) s) (f := fun j => x j) j₀
      (Finset.mem_filter.2 ⟨hj₀, rfl⟩) ?_
    intro j hj hne
    exact absurd (hw (Finset.mem_filter.1 hj).1 hj₀ (Finset.mem_filter.1 hj).2) hne
  rwa [this] at h2

section
variable {k' L : Type u} [Field k'] [Field L] [Algebra k' L]
theorem add_mem_nonUnits (hb : LocalizationAxioms k') {S : Subalgebra k' L} (hloc : IsLocalSubring S) {x y : L} (hx : x ∈ Desingularization.LogRegularModels.nonUnits S)
    (hy : y ∈ Desingularization.LogRegularModels.nonUnits S) : x + y ∈ Desingularization.LogRegularModels.nonUnits S := by
  rw [← hb.nonU_add hloc]; exact Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem mul_mem_nonUnits (hb : LocalizationAxioms k') {S : Subalgebra k' L} (hloc : IsLocalSubring S) {r x : L} (hr : r ∈ S)
    (hx : x ∈ Desingularization.LogRegularModels.nonUnits S) : r * x ∈ Desingularization.LogRegularModels.nonUnits S := by
  rw [← hb.nonU_add hloc]; exact mul_mem_spanIn hr (Submodule.subset_span hx)

theorem neg_mem_nonUnits (hb : LocalizationAxioms k') {S : Subalgebra k' L} (hloc : IsLocalSubring S) {x : L}
    (hx : x ∈ Desingularization.LogRegularModels.nonUnits S) : -x ∈ Desingularization.LogRegularModels.nonUnits S := by
  have := mul_mem_nonUnits hb hloc (S.neg_mem S.one_mem) hx; simpa using this

theorem zero_mem_nonUnits (S : Subalgebra k' L) : (0 : L) ∈ Desingularization.LogRegularModels.nonUnits S := ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem isUnitIn_of_sub_mem_nonUnits (hb : LocalizationAxioms k') {S : Subalgebra k' L} (hloc : IsLocalSubring S) {u e : L} (hu : Desingularization.LogRegularModels.IsUnitIn S u) (he : e ∈ S)
    (hue : u - e ∈ Desingularization.LogRegularModels.nonUnits S) : Desingularization.LogRegularModels.IsUnitIn S e := by
  have h1 : (u - e) * u⁻¹ ∈ Desingularization.LogRegularModels.nonUnits S := by rw [mul_comm]; exact mul_mem_nonUnits hb hloc hu.2.2 hue
  rcases hloc _ h1.1 with h | h
  · exact absurd h h1.2
  · have e2 : e = u * (1 - (u - e) * u⁻¹) := by field_simp [hu.2.1]; ring
    rw [e2]; exact isUnitIn_mul hu h
end

variable (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
include hb hG ht htop hinv hR hp hpU

theorem exists_isUnitIn_mul_mem_of_isPowerHomogeneous {x : K'} (hx : IsPowerHomogeneous i μ x) (hxR : x ∈ R') : ∃ h ∈ E, IsPowerHomogeneous i μ h ∧ Desingularization.LogRegularModels.IsUnitIn R' h ∧ h * x ∈ E := by
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R' {1} := (mem_spanIn_singleton _ _ _).2 ⟨x, hxR, (mul_one x).symm⟩
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := R') (S := {1})
    (muGrading_isInvariant i ht htop hinv) hR
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact (isHomogeneous_muGrading_iff i ht htop _).2 ⟨0, hasPowerWeight_one i⟩)
    ((isHomogeneous_muGrading_iff i ht htop x).2 hx) h1
  refine ⟨h, hE, (isHomogeneous_muGrading_iff i ht htop h).1 hh, hU, ?_⟩
  obtain ⟨r, hr, hr'⟩ := (mem_spanIn_singleton _ _ _).1 hhx
  rw [hr', mul_one]; exact hr

theorem isUnitIn_sum_mul_pow_iff {lam : ℤ} {ν : K'} (hlam0 : lam ≠ 0) (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hνw : HasPowerWeight i μ lam ν)
    (s : Finset ℕ) (a : ℕ → K) (ha : ∀ n, a n ∈ R'.comap i) :
    Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv p) (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn (R'.comap i) (a n) := by
  classical
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  have hle := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  have hterm : ∀ n : ℕ, HasPowerWeight i μ (n * lam) (i (a n) * ν ^ n) := fun n => by
    have := hasPowerWeight_mul i hμ (hasPowerWeight_zero_map i (a n)) (hasPowerWeight_pow i hμ hνw n); simpa using this
  have htR : ∀ n, i (a n) * ν ^ n ∈ R' := fun n => R'.mul_mem (ha n) (R'.pow_mem hν.1 n)
  constructor
  · intro hU
    by_contra hno
    push Not at hno
    have hmem : (∑ n ∈ s, i (a n) * ν ^ n) ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
      rw [← hb.nonU_add hloc]
      refine Submodule.sum_mem _ fun n hn => Submodule.subset_span ?_
      refine mem_nonUnits_localization_of_isPowerHomogeneous hb ht hinv hR hp hpU htop hG ⟨_, hterm n⟩ (htR n) fun h => hno n hn (LaurentEvaluation.isUnitIn_comap i ?_)
      have := isUnitIn_mul h (isUnitIn_zpow hν (-(n : ℤ)))
      rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ hν.2.1, add_neg_cancel, zpow_zero, mul_one] at this
    exact hmem.2 hU
  · rintro ⟨n₀, hn₀, hU₀⟩
    by_contra hno
    have hden : ∀ n : ℕ, ∃ h ∈ E, IsPowerHomogeneous i μ h ∧ Desingularization.LogRegularModels.IsUnitIn R' h ∧ h * (i (a n) * ν ^ n) ∈ E := fun n =>
      exists_isUnitIn_mul_mem_of_isPowerHomogeneous hb hG ht htop hinv hR hp hpU ⟨_, hterm n⟩ (htR n)
    choose D hDE hDh hDU hDx using hden
    choose wD hwD using hDh
    set Δ := ∏ n ∈ s, D n with hΔ
    have hΔU : Desingularization.LogRegularModels.IsUnitIn R' Δ := isUnitIn_prod s D fun n _ => hDU n
    have hΔw : HasPowerWeight i μ (∑ n ∈ s, wD n) Δ := hasPowerWeight_prod i hμ s wD D fun n _ => hwD n
    have hxE : ∀ j : s, i (a j) * ν ^ (j : ℕ) * Δ ∈ E := fun j => by
      rw [hΔ, ← Finset.mul_prod_erase s D j.2, ← mul_assoc, mul_comm _ (D j)]
      exact E.mul_mem (hDx j) (Subalgebra.prod_mem _ fun m _ => hDE m)
    let x : s → E := fun j => ⟨_, hxE j⟩
    let w : s → ℤ := fun j => (j : ℕ) * lam + ∑ n ∈ s, wD n
    have hw : Set.InjOn w (Finset.univ : Finset s) := by
      intro j₁ _ j₂ _ h
      have : ((j₁ : ℕ) : ℤ) * lam = ((j₂ : ℕ) : ℤ) * lam := by simpa [w] using h
      exact Subtype.ext (by exact_mod_cast mul_right_cancel₀ hlam0 this)
    have hsumE : ((∑ j : s, x j : E) : K') = (∑ n ∈ s, i (a n) * ν ^ n) * Δ := by
      push_cast [x]
      rw [Finset.sum_mul]
      exact Finset.sum_coe_sort s (fun n => i (a n) * ν ^ n * Δ)
    have hps : ∑ j : s, x j ∈ maxHomogeneousSubideal i μ E ht hinv p := by
      by_contra h
      have hU := (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp _).2 h
      rw [hsumE] at hU
      have := isUnitIn_mul hU (isUnitIn_inv (LaurentEvaluation.isUnitIn_mono hle hΔU))
      rw [mul_assoc, mul_inv_cancel₀ hΔU.2.1, mul_one] at this
      exact hno this
    have h1 := mem_maxHomogeneousSubideal_of_sum_mem_of_injOn ht hinv Finset.univ w hw x
      (fun j _ => hasPowerWeight_mul i hμ (hterm j) hΔw) hps ⟨n₀, hn₀⟩ (Finset.mem_univ _)
    apply (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp _).1 _ h1
    have hia : Desingularization.LogRegularModels.IsUnitIn R' (i (a n₀)) := ⟨hU₀.1, (map_ne_zero i).2 hU₀.2.1, by rw [← map_inv₀]; exact hU₀.2.2⟩
    exact LaurentEvaluation.isUnitIn_mono hle (isUnitIn_mul (isUnitIn_mul hia (by simpa using isUnitIn_zpow hν (n₀ : ℤ))) hΔU)

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end NonUnitsHomogeneous

section NonUnitsApproximation

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : LocalizationAxioms k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsPowerInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hνw : HasPowerWeight i μ lam ν)
  (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasPowerWeight i μ w a → ∃ n : ℤ, w = n * lam)
include hb hG ht htop hinv hR hp hpU hν hνw hL

theorem exists_pow_mul_sub_mem_nonUnits_of_hasPowerWeight {c : K'} (hcE : c ∈ E) {m : ℤ} (hcw : HasPowerWeight i μ m c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x' ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
      ν ^ N * c - x' ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  have hle := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  by_cases hcp : (⟨c, hcE⟩ : E) ∈ p
  · refine ⟨0, fun N _ => ⟨0, Subalgebra.zero_mem _, ?_⟩⟩
    rw [sub_zero]
    have hcps := mem_maxHomogeneousSubideal ht hinv ⟨m, hcw⟩ hcp
    have hcn : c ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) :=
      ⟨le_localizationAt E _ hcE, fun h => (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp ⟨c, hcE⟩).1 h hcps⟩
    exact mul_mem_nonUnits hb hloc (hle (R'.pow_mem hν.1 N)) hcn
  · have hcU : Desingularization.LogRegularModels.IsUnitIn R' c := by
      by_contra h
      exact hcp ((hpU _).2 h)
    obtain ⟨n, -, hA, -⟩ := exists_eq_mul_zpow_of_isUnitIn hμ hν hνw hL hcU hcw
    refine ⟨(-n).toNat, fun N hN => ⟨ν ^ N * c, ?_, by rw [sub_self]; exact zero_mem_nonUnits _⟩⟩
    have hNn : 0 ≤ (N : ℤ) + n := by omega
    have e : ν ^ N * c = c * ν ^ (-n) * ν ^ ((N : ℤ) + n).toNat := by
      rw [← zpow_natCast ν ((N : ℤ) + n).toNat, Int.toNat_of_nonneg hNn, mul_assoc,
        ← zpow_add₀ hν.2.1, show -n + ((N : ℤ) + n) = (N : ℤ) by ring, zpow_natCast, mul_comm]
    rw [e]
    obtain ⟨f, hf, hf'⟩ := hA
    have h1 : c * ν ^ (-n) ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}) :=
      Algebra.subset_adjoin (Set.mem_union_left _ ⟨f, hf, hf'⟩)
    have h2 : ν ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}) :=
      Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 _)

theorem exists_pow_mul_sub_mem_nonUnits {x : K'} (hx : x ∈ E) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x' ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
      ν ^ N * x - x' ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  classical
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  obtain ⟨s, cc, hcc, rfl⟩ := hG.decomp (muGrading_isInvariant i ht htop hinv) hx
  clear hx
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun N _ => ⟨0, Subalgebra.zero_mem _, by simpa using zero_mem_nonUnits _⟩⟩
  | insert a s ha ih =>
    obtain ⟨N₁, h₁⟩ := exists_pow_mul_sub_mem_nonUnits_of_hasPowerWeight hb hG ht htop hinv hR hp hpU hν hνw hL (hcc a).2
      ((mem_muGrading_component_iff i ht htop a _).1 (hcc a).1)
    obtain ⟨N₂, h₂⟩ := ih
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨x₁, hx₁, d₁⟩ := h₁ N (le_of_max_le_left hN)
    obtain ⟨x₂, hx₂, d₂⟩ := h₂ N (le_of_max_le_right hN)
    refine ⟨x₁ + x₂, Subalgebra.add_mem _ hx₁ hx₂, ?_⟩
    rw [Finset.sum_insert ha]
    have e : ν ^ N * (cc a + ∑ m ∈ s, cc m) - (x₁ + x₂) =
        (ν ^ N * cc a - x₁) + (ν ^ N * ∑ m ∈ s, cc m - x₂) := by ring
    rw [e]
    exact add_mem_nonUnits hb hloc d₁ d₂

theorem exists_adjoin_mul_sub_mem_nonUnits : ∀ f ∈ localizationMaxHomogeneousSubideal ht hinv p, ∃ n ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
      Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv p) e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits (localizationMaxHomogeneousSubideal ht hinv p) := by
  intro f hf
  have hloc : IsLocalSubring (localizationMaxHomogeneousSubideal ht hinv p) := (hb.spec_iff.1 (localizationMaxHomogeneousSubideal_mem_spec ht hinv hp)).1
  have hle := le_localizationMaxHomogeneousSubideal hb ht hinv hR hp hpU
  have hadj : Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}) ≤ localizationMaxHomogeneousSubideal ht hinv p := by
    apply Algebra.adjoin_le
    rintro _ (⟨g, hg, rfl⟩ | h)
    · exact hle hg
    · rw [Set.mem_singleton_iff.1 h]
      exact hle hν.1
  obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff (maxHomogeneousSubideal_isPrime ht hinv hp)).1 hf
  obtain ⟨Na, ha⟩ := exists_pow_mul_sub_mem_nonUnits hb hG ht htop hinv hR hp hpU hν hνw hL a.2
  obtain ⟨Nb, hb'⟩ := exists_pow_mul_sub_mem_nonUnits hb hG ht htop hinv hR hp hpU hν hνw hL b.2
  set N := max Na Nb
  obtain ⟨a', ha', da⟩ := ha N (le_max_left _ _)
  obtain ⟨b', hb'', db⟩ := hb' N (le_max_right _ _)
  have hbU := (isUnitIn_localizationMaxHomogeneousSubideal_iff ht hinv hp b).2 hbq
  have hνS : Desingularization.LogRegularModels.IsUnitIn (localizationMaxHomogeneousSubideal ht hinv p) (ν ^ N) := by
    simpa using isUnitIn_zpow (LaurentEvaluation.isUnitIn_mono hle hν) (N : ℤ)
  refine ⟨a', ha', b', hb'', isUnitIn_of_sub_mem_nonUnits hb hloc (isUnitIn_mul hνS hbU) (hadj hb'') db, ?_⟩
  have e : (a : K') / b * b' - a' = (ν ^ N * a - a') + -((a / b) * (ν ^ N * b - b')) := by
    field_simp [hbU.2.1]
    ring
  rw [e]
  exact add_mem_nonUnits hb hloc da (neg_mem_nonUnits hb hloc (mul_mem_nonUnits hb hloc hf db))

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end NonUnitsApproximation
