module

public import Desingularization.LogResolution.TorusFamilies.TorificCharts
public import Desingularization.LogResolution.TorusFamilies.ComapSpec
public import Desingularization.MaximalIdealGenerators.TranscendentalPowersIndependent
public import Desingularization.LogResolution.TorusFamilies.PowerGradedCharts
public import Mathlib.RingTheory.GradedAlgebra.Radical

@[expose] public section

section GradingByPowers

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.WeightGrading
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem exists_eq_div_mem_iSup_of_mul_mem {ι : Type*} [AddZeroClass ι] (p : ι → Submodule k K) (h1 : (1 : K) ∈ p 0)
    (hmul : ∀ l l' x y, x ∈ p l → y ∈ p l' → x * y ∈ p (l + l')) (T : Set K)
    (hT : IntermediateField.adjoin k T = ⊤)
    (hTS : T ⊆ Subfield.closure (((⨆ l, p l).toSubalgebra (Submodule.mem_iSup_of_mem 0 h1)
      (Desingularization.Families.TranscendentalPowers.mul_mem_iSup_of_mul_mem hmul)) : Set K)) :
    ∀ x : K, ∃ a ∈ ⨆ l, p l, ∃ b ∈ ⨆ l, p l, b ≠ 0 ∧ x = a / b :=
  Desingularization.Families.TranscendentalPowers.exists_eq_div_of_adjoin_eq_top_of_subset_closure _ T hT hTS

theorem iSupIndep_restrictScalars {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {ι : Type*} {p : ι → Submodule F K} (hp : iSupIndep p) :
    iSupIndep (fun j => (p j).restrictScalars k) := by
  intro j
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (l) (_ : l ≠ j), (p l).restrictScalars k) ≤ (⨆ (l) (_ : l ≠ j), p l).restrictScalars k :=
    iSup₂_le fun l hl => Submodule.restrictScalars_mono k (le_iSup₂ (f := fun l (_ : l ≠ j) => p l) l hl)
  exact (Submodule.disjoint_def.1 (hp j)) x hx (hle hx')
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def weightSubmodule (i : K →ₐ[k] K') (μ : K') (n : ℤ) : Submodule k K' :=
  (Submodule.span i.fieldRange {μ ^ n}).restrictScalars k

theorem mem_weightSubmodule (i : K →ₐ[k] K') (μ : K') (n : ℤ) (x : K') : x ∈ weightSubmodule i μ n ↔ HasPowerWeight i μ n x := by
  unfold weightSubmodule HasPowerWeight
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 a.2
    exact ⟨g, by rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hg]⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨i g, AlgHom.mem_fieldRange.2 ⟨g, rfl⟩⟩, ?_⟩
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

variable (i : K →ₐ[k] K') (μ : K')

theorem mul_mem_weightSubmodule_add (hμ0 : μ ≠ 0) (a b : ℤ) (x y : K') (hx : x ∈ weightSubmodule i μ a) (hy : y ∈ weightSubmodule i μ b) :
    x * y ∈ weightSubmodule i μ (a + b) := by
  rw [mem_weightSubmodule] at *
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ0]; ring⟩

theorem inv_mem_weightSubmodule_neg (a : ℤ) (x : K') (hx : x ∈ weightSubmodule i μ a) : x⁻¹ ∈ weightSubmodule i μ (-a) := by
  rw [mem_weightSubmodule] at *
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem one_mem_weightSubmodule_zero : (1 : K') ∈ weightSubmodule i μ 0 := by
  rw [mem_weightSubmodule]; exact ⟨1, by simp⟩

theorem iSupIndep_weightSubmodule (hμ : Transcendental i.fieldRange μ) : iSupIndep (weightSubmodule i μ) :=
  iSupIndep_restrictScalars (Desingularization.Families.TranscendentalPowers.linearIndependent_zpow_of_transcendental μ hμ).iSupIndep_span_singleton

theorem ne_zero_of_transcendental (hμ : Transcendental i.fieldRange μ) : μ ≠ 0 := fun h => hμ (h ▸ isAlgebraic_zero)

noncomputable def gradingByPowers (hμ : Transcendental i.fieldRange μ)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => μ)) = ⊤) : Desingularization.LogRegularModels.TorusGrading k K' 1 where
  pc l := weightSubmodule i μ (l 0)
  one := one_mem_weightSubmodule_zero i μ
  mul l l' x y hx hy := mul_mem_weightSubmodule_add i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy
  inv l x hx := inv_mem_weightSubmodule_neg i μ _ x hx
  indep := (iSupIndep_weightSubmodule i μ hμ).comp (f := fun l : Fin 1 → ℤ => l 0) (fun l l' h => funext fun j => by
    rw [Subsingleton.elim j 0]; exact h)
  frac := by
    refine exists_eq_div_mem_iSup_of_mul_mem (fun l : Fin 1 → ℤ => weightSubmodule i μ (l 0)) (one_mem_weightSubmodule_zero i μ)
      (fun l l' x y hx hy => mul_mem_weightSubmodule_add i μ (ne_zero_of_transcendental i μ hμ) _ _ x y hx hy) _ hgen ?_
    rintro x hx
    apply Subfield.subset_closure
    rcases hx with ⟨g, rfl⟩ | ⟨_, rfl⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 0) ?_
      rw [mem_weightSubmodule]; exact ⟨g, by simp⟩
    · refine Submodule.mem_iSup_of_mem (fun _ => 1) ?_
      rw [mem_weightSubmodule]; exact ⟨1, by simp⟩

end
end Desingularization.LogResolution.Torification.WeightGrading

end GradingByPowers

section PowerWeight

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

theorem hasPowerWeight_mul (hμ : μ ≠ 0) {a b : ℤ} {x y : K'} (hx : HasPowerWeight i μ a x) (hy : HasPowerWeight i μ b y) :
    HasPowerWeight i μ (a + b) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  refine ⟨g * g', ?_⟩
  rw [map_mul, zpow_add₀ hμ]
  ring

theorem hasPowerWeight_inv {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) : HasPowerWeight i μ (-a) x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  refine ⟨g⁻¹, ?_⟩
  rw [mul_inv, map_inv₀, zpow_neg]

theorem hasPowerWeight_one : HasPowerWeight i μ 0 (1 : K') := ⟨1, by simp⟩

theorem hasPowerWeight_zero (a : ℤ) : HasPowerWeight i μ a (0 : K') := ⟨0, by simp⟩

theorem hasPowerWeight_zero_map (f : K) : HasPowerWeight i μ 0 (i f) := ⟨f, by simp⟩

theorem hasPowerWeight_add {a : ℤ} {x y : K'} (hx : HasPowerWeight i μ a x) (hy : HasPowerWeight i μ a y) : HasPowerWeight i μ a (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  refine ⟨g + g', ?_⟩
  rw [map_add]
  ring

theorem hasPowerWeight_neg {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) : HasPowerWeight i μ a (-x) := by
  obtain ⟨g, rfl⟩ := hx
  refine ⟨-g, ?_⟩
  rw [map_neg]
  ring

theorem hasPowerWeight_sub {a : ℤ} {x y : K'} (hx : HasPowerWeight i μ a x) (hy : HasPowerWeight i μ a y) : HasPowerWeight i μ a (x - y) := by
  rw [sub_eq_add_neg]
  exact hasPowerWeight_add i hx (hasPowerWeight_neg i hy)

theorem hasPowerWeight_pow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) (n : ℕ) : HasPowerWeight i μ (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using hasPowerWeight_one i
  | succ n ih =>
    rw [pow_succ]
    have h := hasPowerWeight_mul i hμ ih hx
    convert h using 1
    push_cast
    ring

theorem hasPowerWeight_zpow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) (n : ℤ) : HasPowerWeight i μ (n * a) (x ^ n) := by
  rcases n with n | n
  · simpa using hasPowerWeight_pow i hμ hx n
  · rw [zpow_negSucc]
    have h := hasPowerWeight_inv i (hasPowerWeight_pow i hμ hx (n + 1))
    convert h using 1
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem hasPowerWeight_sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → K') (h : ∀ j ∈ s, HasPowerWeight i μ a (f j)) :
    HasPowerWeight i μ a (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPowerWeight_zero i a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact hasPowerWeight_add i (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasPowerWeight_prod (hμ : μ ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (f : ι → K')
    (h : ∀ j ∈ s, HasPowerWeight i μ (a j) (f j)) : HasPowerWeight i μ (∑ j ∈ s, a j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPowerWeight_one i
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hasPowerWeight_mul i hμ (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasPowerWeight_unique (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x : K'} (hx0 : x ≠ 0)
    (ha : HasPowerWeight i μ a x) (hb : HasPowerWeight i μ b x) : a = b := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨g, hg⟩ := ha
  obtain ⟨g', hg'⟩ := hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hx0
    rw [hg]
    simp
  have e : LaurentEvaluation.laurentEval i μ hμ (AddMonoidAlgebra.single a g) = LaurentEvaluation.laurentEval i μ hμ (AddMonoidAlgebra.single b g') := by
    rw [LaurentEvaluation.laurentEval_single, LaurentEvaluation.laurentEval_single, ← hg, ← hg']
  have e2 := LaurentEvaluation.laurentEval_injective i μ hμ ht e
  have h3 := congrArg (fun φ : LaurentPolynomial K => φ.coeff a) e2
  simp only [LaurentEvaluation.coeff_single_self] at h3
  by_contra hab
  rw [LaurentEvaluation.coeff_single_of_ne hab] at h3
  exact hg0 h3

theorem hasPowerWeight_of_mul (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x y : K'} (hxy : x * y ≠ 0)
    (hx : HasPowerWeight i μ a x) (hxy' : HasPowerWeight i μ b (x * y)) (hy : IsPowerHomogeneous i μ y) : HasPowerWeight i μ (b - a) y := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨c, hc⟩ := hy
  have h := hasPowerWeight_unique i ht hxy (hasPowerWeight_mul i hμ hx hc) hxy'
  have e : c = b - a := by omega
  rw [← e]
  exact hc

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end PowerWeight

section MaxHomogeneousSubideal

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

noncomputable def muGrading (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) : Desingularization.LogRegularModels.TorusGrading k K' 1 :=
  WeightGrading.gradingByPowers i μ ht (by rwa [Set.range_const])

theorem mem_muGrading_component_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (l : Fin 1 → ℤ) (f : K') :
    f ∈ (muGrading i ht htop).pc l ↔ HasPowerWeight i μ (l 0) f := WeightGrading.mem_weightSubmodule i μ (l 0) f

theorem isHomogeneous_muGrading_iff (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (f : K') :
    IsHomogeneous (muGrading i ht htop) f ↔ IsPowerHomogeneous i μ f := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l 0, (mem_muGrading_component_iff i ht htop l f).1 hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨fun _ => l, (mem_muGrading_component_iff i ht htop _ f).2 hl⟩

theorem muGrading_isInvariant (ht : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E) :
    (muGrading i ht htop).IsInvariant E := by
  intro x hx
  have := hinv x hx
  refine Submodule.span_le.2 ?_ this
  rintro g ⟨hgE, l, hl⟩
  exact Submodule.mem_iSup_of_mem (fun _ => l) (Submodule.mem_inf.2 ⟨(mem_muGrading_component_iff i ht htop _ g).2 hl, hgE⟩)

variable (μ) (E : Subalgebra k K')

noncomputable def weightSubmodule (n : ℤ) : Submodule k E := (Desingularization.LogResolution.Torification.WeightGrading.weightSubmodule i μ n).comap E.val.toLinearMap

theorem mem_weightSubmodule_iff {n : ℤ} {x : E} : x ∈ weightSubmodule i μ E n ↔ HasPowerWeight i μ n (x : K') := WeightGrading.mem_weightSubmodule i μ n x

theorem weightSubmodule_iSupIndep (ht : Transcendental i.fieldRange μ) : iSupIndep (weightSubmodule i μ E) := by
  intro n
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : (x : K') ∈ WeightGrading.weightSubmodule i μ n := hx
  have h2 : (x : K') ∈ ⨆ (j) (_ : j ≠ n), WeightGrading.weightSubmodule i μ j := by
    have : Submodule.map E.val.toLinearMap (⨆ (j) (_ : j ≠ n), weightSubmodule i μ E j) ≤
        ⨆ (j) (_ : j ≠ n), WeightGrading.weightSubmodule i μ j := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun j => ?_
      rw [Submodule.map_iSup]
      exact iSup_mono fun _ => Submodule.map_comap_le _ _
    exact this (Submodule.mem_map_of_mem hx')
  have := (Submodule.disjoint_def.1 ((WeightGrading.iSupIndep_weightSubmodule i μ ht) n)) _ h1 h2
  exact Subtype.ext this

theorem iSup_weightSubmodule_eq_top (hinv : IsPowerInvariant i μ E) : iSup (weightSubmodule i μ E) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have h := hinv x hx
  have key : ∀ y ∈ Submodule.span k {g | g ∈ E ∧ IsPowerHomogeneous i μ g},
      ∃ z : E, (z : K') = y ∧ z ∈ iSup (weightSubmodule i μ E) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨hyE, l, hl⟩ := hy
      exact ⟨⟨y, hyE⟩, rfl, Submodule.mem_iSup_of_mem l ((mem_weightSubmodule_iff i μ E).2 hl)⟩
    | zero => exact ⟨0, rfl, Submodule.zero_mem _⟩
    | add y y' _ _ h h' =>
      obtain ⟨z, rfl, hz⟩ := h
      obtain ⟨z', rfl, hz'⟩ := h'
      exact ⟨z + z', rfl, Submodule.add_mem _ hz hz'⟩
    | smul a y _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      exact ⟨a • z, rfl, Submodule.smul_mem _ a hz⟩
  obtain ⟨z, hz, hz'⟩ := key x h
  have : z = ⟨x, hx⟩ := Subtype.ext hz
  rw [← this]
  exact hz'

theorem weightSubmodule_isInternal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) :
    DirectSum.IsInternal (weightSubmodule i μ E) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨weightSubmodule_iSupIndep i μ E ht, iSup_weightSubmodule_eq_top i μ E hinv⟩

noncomputable def gradedRing (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) : GradedRing (weightSubmodule i μ E) :=
  { (weightSubmodule_isInternal i μ E ht hinv).chooseDecomposition with
    one_mem := (mem_weightSubmodule_iff i μ E).2 (hasPowerWeight_one i)
    mul_mem := fun _ _ _ _ hx hy => (mem_weightSubmodule_iff i μ E).2
      (hasPowerWeight_mul i (WeightGrading.ne_zero_of_transcendental i μ ht) ((mem_weightSubmodule_iff i μ E).1 hx) ((mem_weightSubmodule_iff i μ E).1 hy)) }

noncomputable def maxHomogeneousSubideal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) : Ideal E :=
  letI := gradedRing i μ E ht hinv
  (Ideal.homogeneousCore (weightSubmodule i μ E) p).toIdeal

variable {i μ E}

theorem maxHomogeneousSubideal_isPrime (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E} (hp : p.IsPrime) :
    (maxHomogeneousSubideal i μ E ht hinv p).IsPrime := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.IsPrime.homogeneousCore hp

theorem maxHomogeneousSubideal_le (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) :
    maxHomogeneousSubideal i μ E ht hinv p ≤ p := by
  letI := gradedRing i μ E ht hinv
  exact Ideal.toIdeal_homogeneousCore_le _ _

theorem mem_maxHomogeneousSubideal (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E} {x : E}
    (hx : IsPowerHomogeneous i μ (x : K')) (hxp : x ∈ p) : x ∈ maxHomogeneousSubideal i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  obtain ⟨n, hn⟩ := hx
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨n, (mem_weightSubmodule_iff i μ E).2 hn⟩ hxp

theorem maxHomogeneousSubideal_le_span_homogeneous (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) (p : Ideal E) :
    maxHomogeneousSubideal i μ E ht hinv p ≤ Ideal.span {x : E | IsPowerHomogeneous i μ (x : K') ∧ x ∈ p} := by
  letI := gradedRing i μ E ht hinv
  show Ideal.span _ ≤ _
  apply Ideal.span_mono
  rintro _ ⟨⟨x, n, hn⟩, hx, rfl⟩
  exact ⟨⟨n, (mem_weightSubmodule_iff i μ E).1 hn⟩, hx⟩

theorem mem_maxHomogeneousSubideal_of_sum_mem (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E) {p : Ideal E}
    (s : Finset ℤ) (t : ℤ → E) (hts : ∀ n ∈ s, HasPowerWeight i μ n (t n : K'))
    (hsum : ∑ n ∈ s, t n ∈ maxHomogeneousSubideal i μ E ht hinv p) : ∀ n ∈ s, t n ∈ maxHomogeneousSubideal i μ E ht hinv p := by
  letI := gradedRing i μ E ht hinv
  intro m hm
  have hh := (Ideal.homogeneousCore (weightSubmodule i μ E) p).isHomogeneous m hsum
  have e : (DirectSum.decompose (weightSubmodule i μ E) (∑ n ∈ s, t n) m : E) = t m := by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    rw [Finset.sum_eq_single m]
    · exact DirectSum.decompose_of_mem_same _ ((mem_weightSubmodule_iff i μ E).2 (hts m hm))
    · intro b hb hbm
      exact DirectSum.decompose_of_mem_ne _ ((mem_weightSubmodule_iff i μ E).2 (hts b hb)) hbm
    · intro h
      exact absurd hm h
  rw [← e]
  exact hh

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end MaxHomogeneousSubideal
