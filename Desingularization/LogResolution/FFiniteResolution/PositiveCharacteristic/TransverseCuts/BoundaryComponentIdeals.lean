module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueMapExistence
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section BoundaryComponents

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mono {A B : Subalgebra k K} (h : A ≤ B) {S : Set K} : spanIn A S ⊆ spanIn B S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 =>
    have := Submodule.smul_mem (Submodule.span B S) (⟨a, h a.2⟩ : B) h1
    simpa [Subalgebra.smul_def, spanIn] using this

theorem mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ a ∈ R, x = a * y := by
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ spanIn R S) :
    a * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hx
  simpa [Subalgebra.smul_def, spanIn] using this

theorem spanIn_singleton_subset {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) : spanIn R {x} ⊆ spanIn R S := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 hz
  exact mul_mem_spanIn ha hx

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span hx

theorem mul_mem_nonUnitsIn {ξ : Subalgebra k K} {a x : K} (ha : a ∈ ξ) (hx : x ∈ nonUnitsIn ξ) : a * x ∈ nonUnitsIn ξ := by
  refine ⟨ξ.mul_mem ha hx.1, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl; exact hu.2.1 (mul_zero a)
  · have hx0 : x ≠ 0 := by rintro rfl; exact hu.2.1 (mul_zero a)
    have : x⁻¹ = a * (a * x)⁻¹ := by
      have ha0 : a ≠ 0 := by rintro rfl; exact hu.2.1 (zero_mul x)
      field_simp
    rw [this]; exact ξ.mul_mem ha hu.2.2

theorem spanIn_subset_nonUnitsIn (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) {T : Set K} (hT : T ⊆ nonUnitsIn ξ) :
    spanIn ξ T ⊆ nonUnitsIn ξ := by
  rw [← hB.nonU_add hξ]; exact Submodule.span_mono hT

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : ∀ n : ℕ, IsUnitIn R (a ^ n)
  | 0 => by simpa using isUnitIn_one R
  | n + 1 => by rw [pow_succ]; exact isUnitIn_mul (isUnitIn_pow ha n) ha

theorem mem_nonUnitsIn_of_pow_mem {ξ : Subalgebra k K} {x : K} (hx : x ∈ ξ) {n : ℕ} (h : x ^ n ∈ nonUnitsIn ξ) : x ∈ nonUnitsIn ξ :=
  ⟨hx, fun hu => h.2 (isUnitIn_pow hu n)⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_mem_nonUnitsIn_of_prod_mem {ξ : Subalgebra k K} {ι : Type*} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ ξ)
    (h : (∏ i, f i) ∈ nonUnitsIn ξ) : ∃ i, f i ∈ nonUnitsIn ξ := by
  by_contra hn
  push Not at hn
  exact h.2 (isUnitIn_prod _ _ fun i _ => by_contra fun hu => hn i ⟨hf i, hu⟩)

theorem mem_nonUnitsIn_of_le {ξ ζ : Subalgebra k K} (h : ξ ≤ ζ) {x : K} (hx : x ∈ ξ) (hn : x ∈ nonUnitsIn ζ) : x ∈ nonUnitsIn ξ :=
  ⟨hx, fun hu => hn.2 ⟨h hu.1, hu.2.1, h hu.2.2⟩⟩

theorem isUnitIn_of_le {ξ ζ : Subalgebra k K} (h : ξ ≤ ζ) {x : K} (hx : IsUnitIn ξ x) : IsUnitIn ζ x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem mem_nonUnitsIn_of_mem_radicalIn (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {x y : K}
    (hx : x ∈ radicalIn ξ {y}) (hy : y ∈ nonUnitsIn ζ) : x ∈ nonUnitsIn ζ := by
  obtain ⟨hxξ, n, hn⟩ := hx
  refine mem_nonUnitsIn_of_pow_mem (h hxξ) (n := n) ?_
  exact spanIn_subset_nonUnitsIn hB hζ (by rintro _ rfl; exact hy) (spanIn_mono h hn)

theorem mem_nonUnitsIn_of_mem_spanIn (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {x y : K}
    (hx : x ∈ spanIn ξ {y}) (hy : y ∈ nonUnitsIn ζ) : x ∈ nonUnitsIn ζ :=
  spanIn_subset_nonUnitsIn hB hζ (by rintro _ rfl; exact hy) (spanIn_mono h hx)

theorem le_of_forall_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R ξ ζ : Subalgebra k K} (hξ : ξ ∈ spec R) (hζ : ζ ∈ spec R)
    (h : ∀ x ∈ R, x ∈ nonUnitsIn ζ → x ∈ nonUnitsIn ξ) : ξ ≤ ζ := by
  have hRζ : R ≤ ζ := (hB.spec_iff.1 hζ).2.1
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hξ).2.2 x hx
  have hbζ : IsUnitIn ζ b := by
    by_contra hn
    exact (h b hb ⟨hRζ hb, hn⟩).2 hbu
  rw [div_eq_mul_inv]; exact ζ.mul_mem (hRζ ha) hbζ.2.2

theorem eq_of_mem_spec_of_dominates (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hζ : ζ ∈ spec ξ) (hd : Dominates ζ ξ) :
    ζ = ξ := by
  have hζl : IsLocalSubalgebra ζ := (hB.spec_iff.1 hζ).1
  obtain ⟨R, -, huniq⟩ := hB.centre hζl (hB.spec_iff.1 hζ).2.1
  exact (huniq ζ ⟨hζ, ⟨le_rfl, subset_rfl⟩⟩).trans (huniq ξ ⟨hB.self hξ, hd⟩).symm

theorem mem_spanIn_of_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R ξ ζ : Subalgebra k K} (hξ : ξ ∈ spec R) (hξζ : ξ ≤ ζ) {T : Set K}
    (hT : ∀ x ∈ R, x ∈ nonUnitsIn ζ → x ∈ spanIn R T) {x : K} (hx : x ∈ ξ) (hn : x ∈ nonUnitsIn ζ) : x ∈ spanIn ξ T := by
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hξ).2.2 x hx
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hab : a = b * (a / b) := by field_simp [hbu.2.1]
  have haN : a ∈ nonUnitsIn ζ := by rw [hab]; exact mul_mem_nonUnitsIn (hξζ (hRξ hb)) hn
  have : a / b = b⁻¹ * a := by rw [div_eq_inv_mul]
  rw [this]; exact mul_mem_spanIn hbu.2.2 (spanIn_mono hRξ (hT a ha haN))

structure BoundaryComponents (ξ : Subalgebra k K) {ι : Type*} (a : ι → K) (Z : ι → Subalgebra k K) : Prop where
  le : ∀ i, ξ ≤ Z i
  loc : ∀ i, IsLocalSubalgebra (Z i)
  mem : ∀ i, a i ∈ ξ
  non : ∀ i, a i ∈ nonUnitsIn (Z i)
  unit : ∀ i i', i' ≠ i → IsUnitIn (Z i) (a i')
  gen : ∀ i x, x ∈ ξ → x ∈ nonUnitsIn (Z i) → x ∈ spanIn ξ {a i}

theorem exists_equiv_spanIn_singleton_eq (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} {ι κ : Type*} {a : ι → K} {b : κ → K}
    {Z : ι → Subalgebra k K} {Z' : κ → Subalgebra k K} (ha : BoundaryComponents ξ a Z) (hb : BoundaryComponents ξ b Z')
    (h1 : ∀ j, ∃ i, a i ∈ nonUnitsIn (Z' j)) (h2 : ∀ i, ∃ j, b j ∈ nonUnitsIn (Z i)) :
    ∃ f : κ ≃ ι, ∀ j, spanIn ξ {b j} = spanIn ξ {a (f j)} := by
  classical
  choose F hF using h1
  choose G hG using h2
  have k1 : ∀ j, a (F j) ∈ spanIn ξ {b j} := fun j => hb.gen j _ (ha.mem _) (hF j)
  have k2 : ∀ i, b (G i) ∈ spanIn ξ {a i} := fun i => ha.gen i _ (hb.mem _) (hG i)
  have gf : ∀ j, G (F j) = j := by
    intro j; by_contra hne
    have : b (G (F j)) ∈ nonUnitsIn (Z' j) :=
      mem_nonUnitsIn_of_mem_spanIn hB (hb.loc j) (hb.le j) (spanIn_singleton_subset (k1 j) (k2 (F j))) (hb.non j)
    exact this.2 (hb.unit j _ hne)
  have fg : ∀ i, F (G i) = i := by
    intro i; by_contra hne
    have : a (F (G i)) ∈ nonUnitsIn (Z i) :=
      mem_nonUnitsIn_of_mem_spanIn hB (ha.loc i) (ha.le i) (spanIn_singleton_subset (k2 i) (k1 (G i))) (ha.non i)
    exact this.2 (ha.unit i _ hne)
  refine ⟨⟨F, G, gf, fg⟩, fun j => Set.Subset.antisymm (spanIn_singleton_subset ?_) (spanIn_singleton_subset (k1 j))⟩
  have := k2 (F j); rwa [gf j] at this
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end BoundaryComponents

section StratumTranscendenceDegree

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_closureIdeal_iff {ξ R : Subalgebra k K} (h : R ≤ ξ) {x : K} : x ∈ closureIdeal ξ R ↔ x ∈ R ∧ x ∈ nonUnitsIn ξ :=
  ⟨fun hx => ⟨hx.1, hx.2 h⟩, fun hx => ⟨hx.1, fun _ => hx.2⟩⟩

theorem isEssentiallyFiniteType_of_mem_spec (hB : SubalgebraSpecProperties k) {R ξ : Subalgebra k K} (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) : IsEssentiallyFiniteType ξ := by
  obtain ⟨A, h1, h2, h3⟩ := hR
  exact ⟨A, h1, h2, hB.trans h3 hξ⟩

theorem isLocalSubalgebra_of_isEssentiallyFiniteType (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : IsLocalSubalgebra R := by
  obtain ⟨A, -, -, h3⟩ := hR
  exact (hB.spec_iff.1 h3).1

theorem exists_isResidueMap (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) :
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra k K₂) (ρ : ξ →ₐ[k] K₂), IsResidueMap ξ ρ := by
  have : IsLocalRing ξ := hB.loc_iff.1 hξ
  exact Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut.exists_isResidueMap hB

theorem eq_of_natCast_add_eq_natCast_add {a b N : ℕ} {x : Cardinal.{u}} (h1 : (N : Cardinal.{u}) = (a : Cardinal.{u}) + x)
    (h2 : (N : Cardinal.{u}) = (b : Cardinal.{u}) + x) : a = b := by
  have hx : x < Cardinal.aleph0 :=
    lt_of_le_of_lt (by rw [h1]; exact le_add_self) (Cardinal.natCast_lt_aleph0 (n := N))
  obtain ⟨t, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have e1 : N = a + t := by exact_mod_cast h1
  have e2 : N = b + t := by exact_mod_cast h2
  omega

theorem trdeg_lt_alephZero_of_isEssentiallyFiniteType {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : Algebra.trdeg k K < Cardinal.aleph0 := by
  obtain ⟨A, hfgA, hfr, -⟩ := hR
  have hfg : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfgA
  have h1 : Algebra.trdeg k A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  haveI : Algebra.IsAlgebraic A K := ⟨fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => AddMonoidAlgebra.coeff p 1) h
      simp at this
      exact hb0 (by simpa using congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show b * (a / b) - a = 0
      field_simp; ring⟩
  have h2 := trdeg_add_eq k A (A := K)
  rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h2
  rw [← h2]
  exact h1

theorem prod_mem_nonUnitsIn {ζ : Subalgebra k K} {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ ζ)
    (j : ι) (hj : f j ∈ nonUnitsIn ζ) : (∏ i, f i) ∈ nonUnitsIn ζ := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j), mul_comm]
  exact mul_mem_nonUnitsIn (Subalgebra.prod_mem _ fun i _ => hf i) hj

section
variable (hS : RegularParameterProperties k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
include hS hR hsnc

theorem baseUnits_mem : ∀ i, (C.e i : K) ∈ R := fun i => ((hS.mem C hR hsnc).1 i).1

theorem exists_mem_spec_closureIdeal_eq_spanIn (A : Finset (Fin C.r)) : ∃ ξ ∈ spec R, closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' (A : Set (Fin C.r))) ∧
    (∀ i, i ∉ A → IsUnitIn ξ (C.e i)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k K = (A.card : ℕ) + Algebra.trdeg k K' := by
  obtain ⟨ξ, hξ, hcl, hu, -, htr⟩ := hS.face C hR hsnc A ∅
  refine ⟨ξ, hξ, ?_, hu, fun K' _ _ ρ hρ => ?_⟩
  · rw [hcl]; simp
  · have := htr K' ρ hρ; simpa using this

theorem trdeg_eq_numMonomials_add_numFreeParams_add_trdeg (hB : SubalgebraSpecProperties k) (K' : Type u) [Field K'] [Algebra k K'] (ρ : R →ₐ[k] K') (hρ : IsResidueMap R ρ) :
    Algebra.trdeg k K = ((C.r + C.c : ℕ) : Cardinal) + Algebra.trdeg k K' := by
  obtain ⟨ξ, hξ, hcl, -, -, htr⟩ := hS.face C hR hsnc Finset.univ Finset.univ
  have hmax := (hS.mem C hR hsnc).2.2.2.1
  have hRl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hR
  have hdom : Dominates ξ R := by
    refine ⟨(hB.spec_iff.1 hξ).2.1, fun x hx => ?_⟩
    have : x ∈ closureIdeal ξ R := by
      rw [hcl]; rw [hmax] at hx; simpa [Set.image_univ] using hx
    exact ((mem_closureIdeal_iff (hB.spec_iff.1 hξ).2.1).1 this).2
  have := eq_of_mem_spec_of_dominates hB hRl hξ hdom
  subst this
  have := htr K' ρ hρ
  simpa using this

theorem exists_components_of_baseUnits_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} (hξ : ξ ∈ spec R) {ι : Type*} (g : ι → Fin C.r)
    (hg : Function.Injective g) (hgn : ∀ i, (C.e (g i) : K) ∈ nonUnitsIn ξ) :
    ∃ Z : ι → Subalgebra k K, BoundaryComponents ξ (fun i => (C.e (g i) : K)) Z ∧ ∀ i, Z i ∈ spec R := by
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξ).1
  have hf : ∀ i, ∃ Z ∈ spec R, closureIdeal Z R = spanIn R {(C.e (g i) : K)} ∧ ∀ i', i' ≠ g i → IsUnitIn Z (C.e i') := by
    intro i
    obtain ⟨Z, hZ, hcl, hu, -⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C hR hsnc {g i}
    refine ⟨Z, hZ, by rw [hcl]; simp, fun i' hi' => hu i' (by simpa using hi')⟩
  choose Z hZ hcl hu using hf
  have hRZ : ∀ i, R ≤ Z i := fun i => (hB.spec_iff.1 (hZ i)).2.1
  have hle : ∀ i, ξ ≤ Z i := by
    intro i
    refine le_of_forall_mem_nonUnitsIn hB hξ (hZ i) fun x hx hn => ?_
    have : x ∈ closureIdeal (Z i) R := (mem_closureIdeal_iff (hRZ i)).2 ⟨hx, hn⟩
    rw [hcl i] at this
    exact mem_nonUnitsIn_of_mem_spanIn hB hξl hRξ this (hgn i)
  refine ⟨Z, ⟨hle, fun i => (hB.spec_iff.1 (hZ i)).1, fun i => (hgn i).1, fun i => ?_, fun i i' hi => ?_,
    fun i x hx hn => ?_⟩, hZ⟩
  · have : (C.e (g i) : K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hRZ i)).1 this).2
  · exact hu i (g i') fun h => hi (hg h)
  · refine mem_spanIn_of_mem_nonUnitsIn hB hξ (hle i) (fun y hy hn' => ?_) hx hn
    rw [← hcl i]; exact (mem_closureIdeal_iff (hRZ i)).2 ⟨hy, hn'⟩
end

theorem mem_nonUnitsIn_iff_subset_of_radicalIn_eq (hB : SubalgebraSpecProperties k) {R ζ : Subalgebra k K} {πR : Set K} {g : K} (hπR : πR ⊆ R)
    (hrad : radicalIn R πR = radicalIn R {g}) (hg : g ∈ R) (hζ : IsLocalSubalgebra ζ) (hRζ : R ≤ ζ) : g ∈ nonUnitsIn ζ ↔ πR ⊆ nonUnitsIn ζ := by
  constructor
  · intro hgn t ht
    have : t ∈ radicalIn R πR := ⟨hπR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
    rw [hrad] at this
    exact mem_nonUnitsIn_of_mem_radicalIn hB hζ hRζ this hgn
  · intro h
    have : g ∈ radicalIn R {g} := ⟨hg, 1, by rw [pow_one]; exact mem_spanIn_of_mem rfl⟩
    rw [← hrad] at this
    obtain ⟨-, n, hn⟩ := this
    exact mem_nonUnitsIn_of_pow_mem (hRζ hg) (n := n) (spanIn_subset_nonUnitsIn hB hζ h (spanIn_mono hRζ hn))

theorem spanIn_subset_nonUnitsIn_iff (hB : SubalgebraSpecProperties k) {ξ ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) (h : ξ ≤ ζ) {T : Set K} :
    spanIn ξ T ⊆ nonUnitsIn ζ ↔ T ⊆ nonUnitsIn ζ :=
  ⟨fun h' _ ht => h' (mem_spanIn_of_mem ht), fun h' => (spanIn_mono h).trans (spanIn_subset_nonUnitsIn hB hζ h')⟩

theorem numMonomials_eq_card_and_numFreeParams_eq_zero (hB : SubalgebraSpecProperties k) (hS : RegularParameterProperties k) {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R)
    (hsnc : IsSimpleNormalCrossings C) (A : Finset (Fin C.r)) {ξ : Subalgebra k K} (hξ : ξ ∈ spec R)
    (hcl : closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' (A : Set (Fin C.r)))) (hu : ∀ i, i ∉ A → IsUnitIn ξ (C.e i))
    (htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k K = (A.card : ℕ) + Algebra.trdeg k K')
    {π2 : Set K} (C2 : LogCoordinates ξ π2) (hsnc2 : IsSimpleNormalCrossings C2)
    (hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C2.e j : K)) ∈ nonUnitsIn ζ)) :
    C2.r = A.card ∧ C2.c = 0 := by
  classical
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξ).1
  have hξE : IsEssentiallyFiniteType ξ := isEssentiallyFiniteType_of_mem_spec hB hR hξ
  have hgn : ∀ i : A, (C.e i.1 : K) ∈ nonUnitsIn ξ := by
    intro i
    have : (C.e i.1 : K) ∈ closureIdeal ξ R := by rw [hcl]; exact mem_spanIn_of_mem ⟨i.1, i.2, rfl⟩
    exact ((mem_closureIdeal_iff hRξ).1 this).2
  obtain ⟨Z, hc1, -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C hR hsnc hB hξ (fun i : A => i.1) Subtype.val_injective hgn
  obtain ⟨Z2, hc2, -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have he2 : ∀ j, (C2.e j : K) ∈ ξ := fun j => ((hS.mem C2 hξE hsnc2).1 j).1
  have he : ∀ i, (C.e i : K) ∈ R := baseUnits_mem hS C hR hsnc
  have h1 : ∀ j, ∃ i : A, (C.e i.1 : K) ∈ nonUnitsIn (Z2 j) := by
    intro j
    have hp2 := prod_mem_nonUnitsIn (fun j' => (C2.e j' : K)) (fun j' => hc2.le j (he2 j')) j (hc2.non j)
    have hp1 := (hbnd _ (hc2.loc j) (hc2.le j)).2 hp2
    obtain ⟨i, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem _ (fun i => hc2.le j (hRξ (he i))) hp1
    have hiA : i ∈ A := by
      by_contra h
      exact hi.2 (isUnitIn_of_le (hc2.le j) (hu i h))
    exact ⟨⟨i, hiA⟩, hi⟩
  have h2 : ∀ i : A, ∃ j, (C2.e j : K) ∈ nonUnitsIn (Z i) := by
    intro i
    have hp1 := prod_mem_nonUnitsIn (fun i' => (C.e i' : K)) (fun i' => hc1.le i (hRξ (he i'))) i.1 (hc1.non i)
    have hp2 := (hbnd _ (hc1.loc i) (hc1.le i)).1 hp1
    exact exists_mem_nonUnitsIn_of_prod_mem _ (fun j => hc1.le i (he2 j)) hp2
  obtain ⟨f, -⟩ := exists_equiv_spanIn_singleton_eq hB hc1 hc2 h1 h2
  have hr : C2.r = A.card := by
    have := Fintype.card_congr f
    simpa using this
  obtain ⟨K2, _, _, ρ, hρ⟩ := exists_isResidueMap hB hξl
  have t1 := htr K2 ρ hρ
  have t2 := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C2 hξE hsnc2 hB K2 ρ hρ
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_isEssentiallyFiniteType hR)
  rw [hN] at t1 t2
  have := eq_of_natCast_add_eq_natCast_add t1 t2
  omega
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end StratumTranscendenceDegree

section StratumGenericPoints

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem isOpenIn_self (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun R hR => by obtain ⟨A, h1, h2, h3⟩ := hV.pt hX hR; exact ⟨A, h1, h2, h3⟩⟩

theorem isEssentiallyFiniteType_of_mem_space (hV : VarietyProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) : IsEssentiallyFiniteType R := by
  obtain ⟨O, hO, hRO, -⟩ := hV.pt A.F.var hR
  exact ⟨O, hO.1, hO.2.1, hRO⟩

theorem mem_space_of_mem_spec (hV : VarietyProperties k) (A : LocalizedFrame k) {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ spec R) : ξ ∈ A.space :=
  ((hV.gen A.F.var hR).1 hξ).1

theorem subset_of_isCoherentIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) : J R ⊆ R := (hI.at_pt (isOpenIn_self hV A.F.var) hJ hR).1

theorem eq_spanIn_of_mem_spec (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J)
    {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ spec R) : J ξ = spanIn ξ (J R) :=
  hI.gen A.F.var hJ hR (mem_space_of_mem_spec hV A hR hξ) (hB.spec_iff.1 hξ).2.1

theorem one_mem_of_mem_spec (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J)
    {R ξ : Subalgebra k A.K} (hR : R ∈ A.space) (hξ : ξ ∈ spec R) (h1 : (1 : A.K) ∈ J R) : (1 : A.K) ∈ J ξ := by
  rw [eq_spanIn_of_mem_spec hB hV hI A hJ hR hξ]
  exact mem_spanIn_of_mem h1

theorem prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {R ξ ζ : Subalgebra k A.K}
    (hR : R ∈ A.space) (hξ : ξ ∈ spec R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) (hζ : IsLocalSubalgebra ζ) (hξζ : ξ ≤ ζ) :
    (∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ ↔ A.F.π ξ ⊆ nonUnitsIn ζ := by
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  rw [mem_nonUnitsIn_iff_subset_of_radicalIn_eq hB (subset_of_isCoherentIdeal hV hI A A.F.idl hR) (hS.mem C hRE hsnc).2.2.2.2
    (Subalgebra.prod_mem _ fun i _ => baseUnits_mem hS C hRE hsnc i) hζ (hRξ.trans hξζ),
    eq_spanIn_of_mem_spec hB hV hI A A.F.idl hR hξ, spanIn_subset_nonUnitsIn_iff hB hζ hξζ]

theorem isStratumGenericPoint_of_closureIdeal_eq_spanIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) (s : Finset (Fin C.r)) {ξ : Subalgebra k A.K}
    (hξ : ξ ∈ spec R) (hcl : closureIdeal ξ R = spanIn R ((fun i => (C.e i : A.K)) '' (s : Set (Fin C.r))))
    (hu : ∀ i, i ∉ s → IsUnitIn ξ (C.e i))
    (htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k A.K = (s.card : ℕ) + Algebra.trdeg k K') :
    IsStratumGenericPoint A φ ξ s.card := by
  have hξX := mem_space_of_mem_spec hV A hR hξ
  have hξ1 := one_mem_of_mem_spec hB hV hI A hφ hR hξ h1
  obtain ⟨C2, hsnc2⟩ := hsncφ ξ hξX hξ1
  have hξs : ξ ∈ spec ξ := hB.self (hB.spec_iff.1 hξ).1
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C2.e j : A.K)) ∈ nonUnitsIn ζ) := by
    intro ζ hζ hξζ
    rw [prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hR hξ C hsnc hζ hξζ, prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX hξs C2 hsnc2 hζ hξζ]
  obtain ⟨hr, hc⟩ := numMonomials_eq_card_and_numFreeParams_eq_zero hB hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc s hξ hcl hu htr C2 hsnc2 hbnd
  exact ⟨hξX, hξ1, C2, hsnc2, hc, hr⟩

theorem exists_isStratumGenericPoint_numMonomials (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) : ∃ ξ, IsStratumGenericPoint A φ ξ C.r ∧ R ≤ ξ := by
  obtain ⟨ξ, hξ, hcl, hu, htr⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc Finset.univ
  have := isStratumGenericPoint_of_closureIdeal_eq_spanIn hB hV hI hS A hφ hsncφ hR h1 C hsnc Finset.univ hξ hcl hu htr
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact ⟨ξ, this, (hB.spec_iff.1 hξ).2.1⟩

theorem rank_eq_of_isStratumGenericPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} {ξ : Subalgebra k A.K}
    {r r' : ℕ} (h : IsStratumGenericPoint A φ ξ r) (h' : IsStratumGenericPoint A φ ξ r') : r = r' := by
  obtain ⟨hξX, -, C, hsnc, hc, hr⟩ := h
  obtain ⟨-, -, C', hsnc', hc', hr'⟩ := h'
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  obtain ⟨K2, _, _, ρ, hρ⟩ := exists_isResidueMap hB (isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE)
  have t1 := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C hξE hsnc hB K2 ρ hρ
  have t2 := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C' hξE hsnc' hB K2 ρ hρ
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_isEssentiallyFiniteType hξE)
  rw [hN] at t1 t2
  have := eq_of_natCast_add_eq_natCast_add t1 t2
  omega
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end StratumGenericPoints

section RankOneStrata

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero {K : Type u} [Field K] [Algebra k K] (hS : RegularParameterProperties k) {ξ : Subalgebra k K} {πξ : Set K}
    (C : LogCoordinates ξ πξ) (hE : IsEssentiallyFiniteType ξ) (hsnc : IsSimpleNormalCrossings C) (hc : C.c = 0) :
    nonUnitsIn ξ = spanIn ξ (Set.range (fun i => (C.e i : K))) := by
  rw [(hS.mem C hE hsnc).2.2.2.1]
  congr 1
  have : Set.range C.y = ∅ := by
    rw [Set.range_eq_empty_iff]; rw [hc]; exact Fin.isEmpty'
  rw [this, Set.union_empty]

theorem boundaryIdeal_subset_nonUnitsIn (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (C : LogCoordinates ξ (A.F.π ξ)) (hsnc : IsSimpleNormalCrossings C) (j : Fin C.r) : A.F.π ξ ⊆ nonUnitsIn ξ := by
  have hE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  refine (prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX (hB.self hl) C hsnc hl le_rfl).1 ?_
  classical
  exact prod_mem_nonUnitsIn _ (fun i => baseUnits_mem hS C hE hsnc i) j ((hS.mem C hE hsnc).1 j)

theorem isDiscreteValuationRing_of_isStratumGenericPoint_one (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hS : RegularParameterProperties k) (hK : KrullProperty k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    {ζ : Subalgebra k A.K} (h : IsStratumGenericPoint A φ ζ 1) : IsDiscreteValuationRing ζ := by
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := h
  have hE := isEssentiallyFiniteType_of_mem_space hV A hζX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  obtain ⟨O, hO, hζO, -⟩ := hV.pt A.F.var hζX
  have i0 : Fin C.r := ⟨0, by omega⟩
  have he := (hS.mem C hE hsnc).1 i0
  have hne : (C.e i0 : A.K) ≠ 0 := Units.ne_zero _
  refine (hK.minimal ⟨O, hO, hζO⟩ he.1 hne (hB.self hl) he.2).2 fun ξ' hξ' hn => ?_
  have hle : ζ ≤ ξ' := (hB.spec_iff.1 hξ').2.1
  have hl' : IsLocalSubalgebra ξ' := (hB.spec_iff.1 hξ').1
  refine eq_of_mem_spec_of_dominates hB hl hξ' ⟨hle, ?_⟩
  rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hE hsnc hc]
  refine (spanIn_subset_nonUnitsIn_iff hB hl' hle).2 ?_
  rintro _ ⟨i, rfl⟩
  have : i = i0 := Fin.ext (by omega)
  subst this
  exact ⟨hle he.1, hn⟩

theorem finite_isStratumGenericPoint_one (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hK : KrullProperty k) (A : LocalizedFrame k)
    (φ : IdealSheaf k A.K) : {ζ | IsStratumGenericPoint A φ ζ 1}.Finite := by
  obtain ⟨⟨s, hs, -, hsc, hXs⟩, -⟩ := A.F.var
  have hf : ∀ O, ∃ f : A.K, O ∈ s → f ∈ O ∧ f ≠ 0 ∧ ∀ R ∈ spec O, f ∈ A.F.π R := by
    intro O
    by_cases hO : O ∈ s
    · have hOX : spec O ⊆ A.space := by show spec O ⊆ A.F.X; rw [hXs]; exact Set.subset_biUnion_of_mem hO
      obtain ⟨S, -, hSO, ⟨f, hfS, hf0⟩, hgen⟩ := A.F.idl O (hsc O hO) hOX
      exact ⟨f, fun _ => ⟨hSO hfS, hf0, fun R hR => by rw [hgen R hR]; exact mem_spanIn_of_mem hfS⟩⟩
    · exact ⟨0, fun h => absurd h hO⟩
  choose f hf using hf
  refine Set.Finite.subset (Set.Finite.biUnion hs fun O hO =>
    hK.fin (hB.chart (hsc O hO)).1 (hf O hO).1 (hf O hO).2.1) ?_
  intro ζ hζ
  have hζ' := hζ
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := hζ'
  have hζX' : ζ ∈ A.F.X := hζX
  rw [hXs] at hζX'
  obtain ⟨O, hO, hζO⟩ := Set.mem_iUnion₂.1 hζX'
  refine Set.mem_biUnion hO ⟨hζO, isDiscreteValuationRing_of_isStratumGenericPoint_one hB hV hS hK A hζ, fun hu => ?_⟩
  exact (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hζX C hsnc ⟨0, by omega⟩ ((hf O hO).2.2 ζ hζO)).2 hu
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end RankOneStrata

section BoundaryIdealRadical

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem exists_closureIdeal_eq_spanIn_baseUnit (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    {R : Subalgebra k A.K} (hR : R ∈ A.space) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) {ζ : Subalgebra k A.K}
    (hζ : IsStratumGenericPoint A φ ζ 1) (hRζ : R ≤ ζ) : ∃ i, closureIdeal ζ R = spanIn R {(C.e i : A.K)} := by
  classical
  obtain ⟨hζX, -, Cz, hsncz, hcz, hrz⟩ := hζ
  have hζR : ζ ∈ spec R := (hV.gen A.F.var hR).2 ⟨hζX, hRζ⟩
  have hζl : IsLocalSubalgebra ζ := (hB.spec_iff.1 hζR).1
  have hζE := isEssentiallyFiniteType_of_mem_space hV A hζX
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have hp : (∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ :=
    (prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hR hζR C hsnc hζl le_rfl).2 (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hζX Cz hsncz ⟨0, by omega⟩)
  obtain ⟨i, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem _ (fun i => hRζ (baseUnits_mem hS C hRE hsnc i)) hp
  obtain ⟨Z, hZ, hcl, -, -⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C hRE hsnc {i}
  have hclZ : closureIdeal Z R = spanIn R {(C.e i : A.K)} := by rw [hcl]; simp
  have hRZ : R ≤ Z := (hB.spec_iff.1 hZ).2.1
  have hZl : IsLocalSubalgebra Z := (hB.spec_iff.1 hZ).1
  have hζZ : ζ ≤ Z := le_of_forall_mem_nonUnitsIn hB hζR hZ fun x hx hn => by
    have : x ∈ closureIdeal Z R := (mem_closureIdeal_iff hRZ).2 ⟨hx, hn⟩
    rw [hclZ] at this
    exact mem_nonUnitsIn_of_mem_spanIn hB hζl hRζ this hi
  have heZ : (C.e i : A.K) ∈ nonUnitsIn Z := by
    have : (C.e i : A.K) ∈ closureIdeal Z R := by rw [hclZ]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff hRZ).1 this).2
  have hpZ := prod_mem_nonUnitsIn (fun j => (C.e j : A.K)) (fun j => hRZ (baseUnits_mem hS C hRE hsnc j)) i heZ
  have hπZ := (prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hR hζR C hsnc hZl hζZ).1 hpZ
  have hpz := (prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hζX (hB.self hζl) Cz hsncz hZl hζZ).2 hπZ
  obtain ⟨j, hj⟩ := exists_mem_nonUnitsIn_of_prod_mem _ (fun j => hζZ (baseUnits_mem hS Cz hζE hsncz j)) hpz
  have hdom : Dominates Z ζ := by
    refine ⟨hζZ, ?_⟩
    rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS Cz hζE hsncz hcz]
    refine (spanIn_subset_nonUnitsIn_iff hB hZl hζZ).2 ?_
    rintro _ ⟨j', rfl⟩
    have : j' = j := Fin.ext (by omega)
    subst this; exact hj
  have := eq_of_mem_spec_of_dominates hB hζl (hB.mid hZ hRζ hζZ) hdom
  exact ⟨i, by rw [← this]; exact hclZ⟩

theorem isStable_boundaryIdeal (hV : VarietyProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) : A.IsStable A.F.π := by
  refine ⟨⟨A.F.idl, A.F.πinv, fun R hR => ?_⟩, fun m hm R hR p hp f hf => ?_⟩
  · rw [hI.pull_self A.F.var A.F.idl hR]
    intro t ht
    exact ⟨subset_of_isCoherentIdeal hV hI A A.F.idl hR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
  · have := A.c.πst m hm R hR p hp
    rw [hI.pull_self A.F.var A.F.idl hR] at this
    exact this f hf

theorem radicalIn_nonUnitsIn (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {ζ : Subalgebra k K} (hζ : IsLocalSubalgebra ζ) :
    radicalIn ζ (nonUnitsIn ζ) = nonUnitsIn ζ := by
  ext f; constructor
  · rintro ⟨hf, n, hn⟩
    rw [hB.nonU_add hζ] at hn
    exact mem_nonUnitsIn_of_pow_mem hf hn
  · intro hf; exact ⟨hf.1, 1, by rw [pow_one]; exact mem_spanIn_of_mem hf⟩

theorem radicalIn_boundaryIdeal_of_isStratumGenericPoint_one (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    {ζ : Subalgebra k A.K} (hζ : IsStratumGenericPoint A φ ζ 1) : radicalIn ζ (A.F.π ζ) = nonUnitsIn ζ := by
  obtain ⟨hζX, -, C, hsnc, hc, hr⟩ := hζ
  have hE := isEssentiallyFiniteType_of_mem_space hV A hζX
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hE
  have i0 : Fin C.r := ⟨0, by omega⟩
  ext f; constructor
  · rintro ⟨hf, n, hn⟩
    exact mem_nonUnitsIn_of_pow_mem hf (spanIn_subset_nonUnitsIn hB hl (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hζX C hsnc i0) hn)
  · intro hf
    rw [(hS.mem C hE hsnc).2.2.2.2]
    rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hE hsnc hc] at hf
    have hp : (∏ i, (C.e i : A.K)) = C.e i0 := by
      rw [Finset.prod_eq_single i0]
      · intro b _ hb; exact absurd (Fin.ext (by omega)) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨(spanIn_subset_nonUnitsIn hB hl (by rintro _ ⟨i, rfl⟩; exact (hS.mem C hE hsnc).1 i) hf).1, 1, ?_⟩
    rw [pow_one, hp]
    refine (Submodule.span_mono ?_) hf
    rintro _ ⟨i, rfl⟩
    have : i = i0 := Fin.ext (by omega)
    subst this; rfl

theorem isStable_closureIdeal_of_isStratumGenericPoint_one (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hSt : StrictlyStableIdealProperties k) (A : LocalizedFrame k)
    {φ : IdealSheaf k A.K} {ζ : Subalgebra k A.K} (hζ : IsStratumGenericPoint A φ ζ 1) : A.IsStable (closureIdeal ζ) := by
  obtain ⟨-, s2, -, -, -, -, -, s8, s9, -⟩ := hSt A
  have hζX := hζ.1
  have hl := isLocalSubalgebra_of_isEssentiallyFiniteType hB (isEssentiallyFiniteType_of_mem_space hV A hζX)
  have hsst := s8 ζ hζX (radicalIdeal A.F.π) (s2 _ (isStable_boundaryIdeal hV hI A)).2.2 (fun f hf => hf.1) (by
    show radicalIn ζ (radicalIn ζ (A.F.π ζ)) = nonUnitsIn ζ
    rw [radicalIn_boundaryIdeal_of_isStratumGenericPoint_one hB hV hI hS A hζ, radicalIn_nonUnitsIn hB hl])
  refine s9 ζ hζX hsst fun h1 => ?_
  obtain ⟨-, -, C, hsnc, -, hr⟩ := hζ
  exact (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hζX C hsnc ⟨0, by omega⟩ h1).2 (isUnitIn_one ζ)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end BoundaryIdealRadical

section BoundaryComponentIdeals

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem eq_of_closureIdeal_eq (hB : SubalgebraSpecProperties k) {K : Type u} [Field K] [Algebra k K] {R ξ ζ : Subalgebra k K}
    (hξ : ξ ∈ spec R) (hζ : ζ ∈ spec R) (h : closureIdeal ξ R = closureIdeal ζ R) : ξ = ζ := by
  have hRξ : R ≤ ξ := (hB.spec_iff.1 hξ).2.1
  have hRζ : R ≤ ζ := (hB.spec_iff.1 hζ).2.1
  apply le_antisymm
  · exact le_of_forall_mem_nonUnitsIn hB hξ hζ fun x hx hn => by
      have : x ∈ closureIdeal ζ R := (mem_closureIdeal_iff hRζ).2 ⟨hx, hn⟩
      rw [← h] at this; exact ((mem_closureIdeal_iff hRξ).1 this).2
  · exact le_of_forall_mem_nonUnitsIn hB hζ hξ fun x hx hn => by
      have : x ∈ closureIdeal ξ R := (mem_closureIdeal_iff hRξ).2 ⟨hx, hn⟩
      rw [h] at this; exact ((mem_closureIdeal_iff hRζ).1 this).2

theorem exists_rank_one_strata_of_isSimpleNormalCrossings (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {R : Subalgebra k A.K} (hR : R ∈ A.space)
    (h1 : (1 : A.K) ∈ φ R) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) :
    ∃ Z : Fin C.r → Subalgebra k A.K, (∀ i, Z i ∈ spec R) ∧ (∀ i, closureIdeal (Z i) R = spanIn R {(C.e i : A.K)}) ∧
      (∀ i j, j ≠ i → IsUnitIn (Z i) (C.e j)) ∧ ∀ i, IsStratumGenericPoint A φ (Z i) 1 := by
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  choose Z hZ hcl hu htr using fun i => exists_mem_spec_closureIdeal_eq_spanIn hS C hRE hsnc {i}
  refine ⟨Z, hZ, fun i => by rw [hcl i]; simp, fun i j hj => hu i j (by simpa using hj), fun i => ?_⟩
  have := isStratumGenericPoint_of_closureIdeal_eq_spanIn hB hV hI hS A hφ hsncφ hR h1 C hsnc {i} (hZ i) (hcl i) (hu i) (htr i)
  rwa [Finset.card_singleton] at this

theorem exists_isBoundaryComponentIdeals (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hK : KrullProperty k) (hSt : StrictlyStableIdealProperties k)
    (A : LocalizedFrame k) (φ : IdealSheaf k A.K) (hφ : A.IsStable φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) :
    ∃ (N : ℕ) (E : Fin N → IdealSheaf k A.K), IsBoundaryComponentIdeals A φ E := by
  classical
  set T := (finite_isStratumGenericPoint_one hB hV hI hS hK A φ).toFinset with hT
  have hmemT : ∀ ζ, ζ ∈ T ↔ IsStratumGenericPoint A φ ζ 1 := fun ζ => Set.Finite.mem_toFinset _
  let eqv : {x // x ∈ T} ≃ Fin T.card := T.equivFin
  refine ⟨T.card, fun l => closureIdeal (eqv.symm l).1, ⟨hφ, fun l => isStable_closureIdeal_of_isStratumGenericPoint_one hB hV hI hS hSt A
    ((hmemT _).1 (eqv.symm l).2), fun R hR h1 => ?_⟩⟩
  obtain ⟨C, hsnc⟩ := hsncφ R hR h1
  have hφI : IsCoherentIdeal A.space φ := hφ.1.1
  obtain ⟨Z, hZ, hcl, hu, hZ1⟩ := exists_rank_one_strata_of_isSimpleNormalCrossings hB hV hI hS A hφI hsncφ hR h1 C hsnc
  have hZT : ∀ i, Z i ∈ T := fun i => (hmemT _).2 (hZ1 i)
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have heZ : ∀ i, (C.e i : A.K) ∈ nonUnitsIn (Z i) := fun i => by
    have : (C.e i : A.K) ∈ closureIdeal (Z i) R := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hB.spec_iff.1 (hZ i)).2.1).1 this).2
  let α : Fin C.r → Fin T.card := fun i => eqv ⟨Z i, hZT i⟩
  have hinj : Function.Injective α := by
    intro i j hij
    have hZij : Z i = Z j := congrArg Subtype.val (eqv.injective hij)
    by_contra hne
    have := heZ i
    rw [hZij] at this
    exact this.2 (hu j i hne)
  refine ⟨C, ⟨α, hinj⟩, hsnc, fun i => ?_, fun l hl => ?_⟩
  · show closureIdeal (eqv.symm (eqv ⟨Z i, hZT i⟩)).1 R = _
    rw [Equiv.symm_apply_apply]; exact hcl i
  · set ζ := (eqv.symm l).1 with hζdef
    by_cases hRζ : R ≤ ζ
    · exfalso
      have hζ1 : IsStratumGenericPoint A φ ζ 1 := (hmemT _).1 (eqv.symm l).2
      obtain ⟨i, hi⟩ := exists_closureIdeal_eq_spanIn_baseUnit hB hV hI hS A hR C hsnc hζ1 hRζ
      have hζR : ζ ∈ spec R := (hV.gen A.F.var hR).2 ⟨hζ1.1, hRζ⟩
      have : ζ = Z i := eq_of_closureIdeal_eq hB hζR (hZ i) (by rw [hi, hcl i])
      apply hl
      refine ⟨i, ?_⟩
      show eqv ⟨Z i, hZT i⟩ = l
      rw [← Equiv.apply_symm_apply eqv l]
      congr 1
      exact Subtype.ext this.symm
    · exact ⟨R.one_mem, fun h => absurd h hRζ⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end BoundaryComponentIdeals
