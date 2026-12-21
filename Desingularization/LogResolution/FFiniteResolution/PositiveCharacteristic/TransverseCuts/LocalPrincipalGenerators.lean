import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealRadicalSpan

section GenerationOnCharts

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnFiniteChartCover
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.le_of_mem_spec h

theorem spanIn_spanIn_of_le {A B : Subalgebra k K} (h : A ≤ B) (T : Set K) : spanIn B (spanIn A T) = spanIn B T :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_spanIn_of_le h T

def logCoordOfRadicalEq {R : Subalgebra k K} {π₁ π₂ : Set K} (C : LogCoordinates R π₁) (h : radicalIn R π₁ = radicalIn R π₂) : LogCoordinates R π₂ :=
  { C with bdry := by obtain ⟨a₀, h1, h2, h3⟩ := C.bdry; exact ⟨a₀, h1, h2, h.symm.trans h3⟩ }

theorem isSimpleNormalCrossingsAt_of_radicalIn_eq {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : radicalIn R (π R) = radicalIn R (π' R)) (hs : IsSimpleNormalCrossingsAt π R) :
    IsSimpleNormalCrossingsAt π' R := by
  obtain ⟨C, hC⟩ := hs
  exact ⟨logCoordOfRadicalEq C h, hC⟩

theorem isCutOutByBoundaryDivisors_congr {π π' : IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E E' : Fin r → IdealSheaf k K} {c : ℕ}
    (h : radicalIn R (π R) = radicalIn R (π' R)) (hE : ∀ i, E i R = E' i R) (hc : TransverseCutWithBoundaryIdeals π ξ R E c) : TransverseCutWithBoundaryIdeals π' ξ R E' c := by
  obtain ⟨C, b, hr, hs, hcl, hEi⟩ := hc
  exact ⟨logCoordOfRadicalEq C h, b, hr, hs, hcl, fun i => (hE i).symm.trans (hEi i)⟩

theorem radical_spanIn (R : Subalgebra k K) (T : Set K) : radicalIn R (spanIn R T) = radicalIn R T :=
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.radicalIn_spanIn R T

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨one_mem _, one_ne_zero, by simp⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_mul_left {R : Subalgebra k K} {b c : K} (hb : b ∈ R) (hc : c ∈ R) (h : IsUnitIn R (b * c)) : IsUnitIn R b := by
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by simp [h0])
  have hc0 : c ≠ 0 := fun h0 => h.2.1 (by simp [h0])
  refine ⟨hb, hb0, ?_⟩
  have e : b⁻¹ = c * (b * c)⁻¹ := by field_simp
  rw [e]
  exact mul_mem hc h.2.2

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ R)
    (h : IsUnitIn R (∏ i ∈ s, f i)) {i : ι} (hi : i ∈ s) : IsUnitIn R (f i) := by
  classical
  rw [← Finset.mul_prod_erase s f hi] at h
  exact isUnitIn_of_mul_left (hf i hi) (prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj)) h

theorem le_normalize (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  have : IsIntegral A (algebraMap A K ⟨x, hx⟩) := isIntegral_algebraMap
  exact Algebra.subset_adjoin this

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {g : K} (h : IsUnitIn R g) : (1 : K) ∈ spanIn R {g} := by
  have : (1 : K) = (⟨g⁻¹, h.2.2⟩ : R) • g := by
    show (1 : K) = g⁻¹ * g
    rw [inv_mul_cancel₀ h.2.1]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {g : K} (hg : g ∈ R) (h : (1 : K) ∈ spanIn R {g}) : IsUnitIn R g := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
  have ht' : (t : K) * g = 1 := ht
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht'; exact zero_ne_one ht'
  refine ⟨hg, hg0, ?_⟩
  have : (t : K) = g⁻¹ := eq_inv_of_mul_eq_one_left ht'
  rw [← this]
  exact t.2

theorem eq_zero_of_mem_spanIn_zero {R : Subalgebra k K} {f : K} (h : f ∈ spanIn R {(0 : K)}) : f = 0 := by
  unfold spanIn at h
  rw [Submodule.span_singleton_eq_bot.2 rfl] at h
  exact h

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_eq_spanIn_mul (I J : IdealSheaf k K) (R : Subalgebra k K) : mulIdeal I J R = spanIn R (I R * J R) := by
  unfold mulIdeal
  congr 1
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;> exact ⟨a, ha, b, hb, e.symm⟩

theorem powIdeal_eq_spanIn_pow (I : IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) : powIdeal I n R = spanIn R (I R ^ n) := by
  unfold powIdeal spanIn
  rw [Submodule.span_pow]

def GeneratedOnChart (A : Subalgebra k K) (V V₀ : IdealSheaf k K) : Prop := V₀ A ⊆ A ∧ ∀ R ∈ spec A, V R = spanIn R (V₀ A)

theorem generatedOnChart_of_isGeneratedOn {A : Subalgebra k K} {J : IdealSheaf k K} {S : Set K} (h : IsGeneratedOn A J S) : GeneratedOnChart A J (fun _ => S) := h

theorem isGeneratedOn_of_rel {A : Subalgebra k K} {V V₀ : IdealSheaf k K} (h : GeneratedOnChart A V V₀) : IsGeneratedOn A V (V₀ A) := h

theorem generatedOnChart_mul {A : Subalgebra k K} {I I₀ J J₀ : IdealSheaf k K} (hI : GeneratedOnChart A I I₀) (hJ : GeneratedOnChart A J J₀) :
    GeneratedOnChart A (mulIdeal I J) (mulIdeal I₀ J₀) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rw [mulIdeal_eq_spanIn_mul]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.mul_subset_of_subset hI.1 hJ.1)
  · rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.mulIdeal_eq_spanIn_mul (hI.2 R hR) (hJ.2 R hR), mulIdeal_eq_spanIn_mul, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem rel_add {A : Subalgebra k K} {I I₀ J J₀ : IdealSheaf k K} (hI : GeneratedOnChart A I I₀) (hJ : GeneratedOnChart A J J₀) :
    GeneratedOnChart A (addIdeal I J) (addIdeal I₀ J₀) := by
  refine ⟨?_, fun R hR => ?_⟩
  · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset (Set.union_subset hI.1 hJ.1)
  · rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.addIdeal_eq_spanIn_union (hI.2 R hR) (hJ.2 R hR)]
    show _ = spanIn R (spanIn A _)
    rw [spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem generatedOnChart_pow {A : Subalgebra k K} {I I₀ : IdealSheaf k K} (hI : GeneratedOnChart A I I₀) (n : ℕ) :
    GeneratedOnChart A (powIdeal I n) (powIdeal I₀ n) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rw [powIdeal_eq_spanIn_pow]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.pow_subset_of_subset hI.1 n)
  · rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.powIdeal_eq_spanIn_pow (hI.2 R hR), powIdeal_eq_spanIn_pow, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem generatedOnChart_mulSumPowIdeal {A : Subalgebra k K} {J J₀ E E₀ I I₀ : IdealSheaf k K} (hJ : GeneratedOnChart A J J₀) (hE : GeneratedOnChart A E E₀)
    (hI : GeneratedOnChart A I I₀) (e b : ℕ) : GeneratedOnChart A (mulSumPowIdeal J E I e b) (mulSumPowIdeal J₀ E₀ I₀ e b) :=
  generatedOnChart_mul hJ (rel_add hE (rel_add (generatedOnChart_mul (generatedOnChart_pow hJ e) hI) (generatedOnChart_pow hJ (e + b))))

theorem mem_radical_of_forall_mem_spec (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) {x : K}
    (h : ∀ R ∈ spec A, x ∈ radicalIn R (spanIn R T)) : x ∈ radicalIn A T := by
  have h' : ∀ R ∈ spec A, x ∈ spanIn R (radicalIn A T) := fun R hR => by
    rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.radicalIn_spanIn_of_mem_spec hB hR hT]
    exact h R hR
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_radicalIn hT]
  exact hB.span_local.2 h'

theorem mem_integralClosure_of_forall_mem_spec (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) {A : Subalgebra k K} {X : Set K} {w : K}
    (h : ∀ R ∈ spec A, w ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X) : w ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A X := by
  refine hI.val.2 fun V hV hAV => ?_
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre (hB.val hV).1 hAV
  exact hI.val.1 (h R hR) V hV hdom.1

theorem mem_integralClosure_of_le (hI : IntegralClosureProperties k) {A R : Subalgebra k K} (hAR : A ≤ R) {X : Set K} {w : K} (h : w ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A X) :
    w ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X :=
  hI.val.2 fun V hV hRV => hI.val.1 h V hV (hAR.trans hRV)

theorem mem_spanIn_singleton_mul_iff {V : Subalgebra k K} {X : Set K} {u w : K} (hu : u ≠ 0) :
    w ∈ spanIn V ({u} * X) ↔ w / u ∈ spanIn V X := by
  have e : ({u} * X : Set K) = (LinearMap.mulLeft V u) '' X := by
    rw [Set.singleton_mul]
    rfl
  unfold spanIn
  rw [e, Submodule.span_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : (LinearMap.mulLeft V u) y / u = y := by
      rw [LinearMap.mulLeft_apply]
      field_simp
    rw [this]
    exact hy
  · intro hw
    refine ⟨w / u, hw, ?_⟩
    rw [LinearMap.mulLeft_apply]
    field_simp

theorem mem_integralClosure_singleton_mul_iff (hI : IntegralClosureProperties k) {R : Subalgebra k K} {X : Set K} {u w : K} (hu : u ≠ 0) :
    w ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ({u} * X) ↔ w / u ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R X := by
  rw [hI.val, hI.val]
  exact forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ => mem_spanIn_singleton_mul_iff hu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnFiniteChartCover

end GenerationOnCharts

section LocalPrincipalGenerators

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnFiniteChartCover
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_mul_isUnitIn_left {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R a :=
  isUnitIn_of_mul_left ha hb h

theorem isUnitIn_of_mul_isUnitIn_right {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R b :=
  isUnitIn_of_mul_left hb ha (by rw [mul_comm]; exact h)

theorem exists_isUnitIn_spanIn_singleton_of_isPrincipalAt (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {A R : Subalgebra k K} (hJ : IsCoherentIdeal W J)
    (hA : GlobalPresentations.IsAffineChart A) (hAW : spec A ⊆ W) (hR : R ∈ spec A) (hP : IsPrincipalAt J R) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∃ t ∈ A, ∀ R' ∈ spec A, IsUnitIn R' f → J R' = spanIn R' {t} := by
  classical
  obtain ⟨S, hSf, hSA, ⟨f0, hf0S, hf0⟩, hgen⟩ := hJ A hA hAW
  obtain ⟨g, hg⟩ := hP
  have hloc := hB.spec_iff.1 hR
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f0 ∈ J R := by rw [hgen R hR]; exact Submodule.subset_span hf0S
    rw [hg] at this; exact hf0 (eq_zero_of_mem_spanIn_zero this)
  have hspan : spanIn R S = spanIn R {g} := (hgen R hR).symm.trans hg
  obtain ⟨t, htS, -, hts⟩ := hB.gen_of_princ hloc.1 hg0 hspan
  have hb : ∀ s ∈ S, ∃ b ∈ A, IsUnitIn R b ∧ b * s ∈ spanIn A {t} := fun s hs =>
    (hB.span_loc hloc.2).1 (by rw [← hts]; exact Submodule.subset_span hs)
  choose! bf hbA hbU hbs using hb
  refine ⟨∏ s ∈ hSf.toFinset, bf s, prod_mem (fun s hs => hbA s (hSf.mem_toFinset.1 hs)),
    isUnitIn_prod _ _ (fun s hs => hbU s (hSf.mem_toFinset.1 hs)), t, hSA htS, fun R' hR' hU => ?_⟩
  have hAR' := le_of_mem_spec hR'
  rw [hgen R' hR']
  apply Set.Subset.antisymm
  · apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset_spanIn_of_le le_rfl
    intro s hs
    have hbu : IsUnitIn R' (bf s) := isUnitIn_of_isUnitIn_prod hSf.toFinset bf
      (fun i hi => hAR' (hbA i (hSf.mem_toFinset.1 hi))) hU (hSf.mem_toFinset.2 hs)
    have h1 : bf s * s ∈ spanIn R' {t} := by
      rw [← spanIn_spanIn_of_le hAR']; exact Submodule.subset_span (hbs s hs)
    have e : s = (⟨(bf s)⁻¹, hbu.2.2⟩ : R') • (bf s * s) := by
      show s = (bf s)⁻¹ * (bf s * s); rw [← mul_assoc, inv_mul_cancel₀ hbu.2.1, one_mul]
    rw [e]; exact Submodule.smul_mem _ _ h1
  · apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset_spanIn_of_le le_rfl
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact Submodule.subset_span htS

theorem exists_isUnitIn_forall_spanIn_singleton_of_isPrincipalAt (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {ι : Type*} [Fintype ι] {J : ι → IdealSheaf k K}
    {A R : Subalgebra k K} (hJ : ∀ i, IsCoherentIdeal W (J i)) (hA : GlobalPresentations.IsAffineChart A) (hAW : spec A ⊆ W) (hR : R ∈ spec A)
    (hP : ∀ i, IsPrincipalAt (J i) R) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∃ t : ι → K, (∀ i, t i ∈ A) ∧ ∀ R' ∈ spec A, IsUnitIn R' f → ∀ i, J i R' = spanIn R' {t i} := by
  classical
  have h := fun i => exists_isUnitIn_spanIn_singleton_of_isPrincipalAt hB (hJ i) hA hAW hR (hP i)
  choose f hfA hfU t htA ht using h
  refine ⟨∏ i, f i, prod_mem (fun i _ => hfA i), isUnitIn_prod _ _ (fun i _ => hfU i), t, htA,
    fun R' hR' hU i => ht i R' hR' ?_⟩
  exact isUnitIn_of_isUnitIn_prod Finset.univ f (fun j _ => le_of_mem_spec hR' (hfA j)) hU (Finset.mem_univ i)

theorem le_localizationAway (A : Subalgebra k K) (f : K) : A ≤ localizationAway A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem exists_affineChart_isGeneratedOn_singleton (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K}
    (hRW : R ∈ W) {φ π : IdealSheaf k K} {r : ℕ} {E : Fin r → IdealSheaf k K} (hφ : IsCoherentIdeal W φ) (hπ : IsCoherentIdeal W π)
    (hE : ∀ i, IsCoherentIdeal W (E i)) (Pφ : IsPrincipalAt φ R) (Pπ : IsPrincipalAt π R) (PE : ∀ i, IsPrincipalAt (E i) R) :
    ∃ O, GlobalPresentations.IsAffineChart O ∧ R ∈ spec O ∧ spec O ⊆ W ∧ ∃ φ₀ ∈ O, ∃ p ∈ O, ∃ x : Fin r → K, (∀ i, x i ∈ O) ∧
      IsGeneratedOn O φ {φ₀} ∧ IsGeneratedOn O π {p} ∧ ∀ i, IsGeneratedOn O (E i) {x i} := by
  obtain ⟨A, hA, hR, hAW⟩ := hV.pt hW hRW
  obtain ⟨f1, hf1A, hf1U, t1, ht1A, ht1⟩ := exists_isUnitIn_spanIn_singleton_of_isPrincipalAt hB hφ hA hAW hR Pφ
  obtain ⟨f2, hf2A, hf2U, t2, ht2A, ht2⟩ := exists_isUnitIn_spanIn_singleton_of_isPrincipalAt hB hπ hA hAW hR Pπ
  obtain ⟨f3, hf3A, hf3U, t3, ht3A, ht3⟩ := exists_isUnitIn_forall_spanIn_singleton_of_isPrincipalAt hB hE hA hAW hR PE
  have hfA : f1 * f2 * f3 ∈ A := mul_mem (mul_mem hf1A hf2A) hf3A
  have hfU : IsUnitIn R (f1 * f2 * f3) := isUnitIn_mul (isUnitIn_mul hf1U hf2U) hf3U
  obtain ⟨hOc, hOs⟩ := hB.away_chart hA hfA hfU.2.1
  have hAO := le_localizationAway A (f1 * f2 * f3)
  have hsp : ∀ R' ∈ spec (localizationAway A (f1 * f2 * f3)), R' ∈ spec A ∧ IsUnitIn R' f1 ∧ IsUnitIn R' f2 ∧ IsUnitIn R' f3 := by
    intro R' hR'
    rw [hOs] at hR'
    obtain ⟨hR'A, hU⟩ := hR'
    have h := le_of_mem_spec hR'A
    exact ⟨hR'A, isUnitIn_of_mul_isUnitIn_left (h hf1A) (h hf2A) (isUnitIn_of_mul_isUnitIn_left (mul_mem (h hf1A) (h hf2A)) (h hf3A) hU),
      isUnitIn_of_mul_isUnitIn_right (h hf1A) (h hf2A) (isUnitIn_of_mul_isUnitIn_left (mul_mem (h hf1A) (h hf2A)) (h hf3A) hU),
      isUnitIn_of_mul_isUnitIn_right (mul_mem (h hf1A) (h hf2A)) (h hf3A) hU⟩
  refine ⟨localizationAway A (f1 * f2 * f3), hOc, by rw [hOs]; exact ⟨hR, hfU⟩, fun R' hR' => hAW (hsp R' hR').1,
    t1, hAO ht1A, t2, hAO ht2A, t3, fun i => hAO (ht3A i), ⟨Set.singleton_subset_iff.2 (hAO ht1A), ?_⟩,
    ⟨Set.singleton_subset_iff.2 (hAO ht2A), ?_⟩, fun i => ⟨Set.singleton_subset_iff.2 (hAO (ht3A i)), ?_⟩⟩
  · intro R' hR'; obtain ⟨h1, h2, -, -⟩ := hsp R' hR'; exact ht1 R' h1 h2
  · intro R' hR'; obtain ⟨h1, -, h2, -⟩ := hsp R' hR'; exact ht2 R' h1 h2
  · intro R' hR'; obtain ⟨h1, -, -, h2⟩ := hsp R' hR'; exact ht3 R' h1 h2 i

theorem isGeneratedOn_closureIdeal (hI : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {ξ : Subalgebra k K} (hξW : ξ ∈ W)
    (hξ : ξ ≠ ⊤) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) (hOW : spec O ⊆ W) (hOξ : O ≤ ξ) (hξO : ξ ∈ spec O) :
    IsGeneratedOn O (closureIdeal ξ) (closureIdeal ξ O) := by
  obtain ⟨hid, -⟩ := hI.closure hW hξW hξ
  obtain ⟨S, -, hSO, -, hgen⟩ := hid O hO hOW
  have h := (hI.sec_gen (J := closureIdeal ξ) (S := S) ⟨hSO, hgen⟩).2
  have e : sectionsOnChart O (closureIdeal ξ) = closureIdeal ξ O := by
    ext f; constructor
    · rintro ⟨hfO, hall⟩; exact ⟨hfO, fun _ => (hall ξ hξO).2 le_rfl⟩
    · rintro ⟨hfO, hf⟩; exact ⟨hfO, fun R hR => ⟨le_of_mem_spec hR hfO, fun _ => hf hOξ⟩⟩
  rw [← e]; exact h

end

section
variable {k K K' : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_normalization_residueImage {O ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {f : K} (hfO : f ∈ O) (hf : f ∈ ξ) :
    ρ ⟨f, hf⟩ ∈ GlobalPresentations.normalization (residueImage ρ O) :=
  le_normalize _ (Subalgebra.mem_map.2 ⟨⟨f, hf⟩, hfO, rfl⟩)

theorem isGeneratedOn_preimageIdeal_chartPreimagePowIdeal (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) (hRB : ClosureNormalizationProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {ξ : Subalgebra k K} (hξ : ξ ∈ X) {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {π' a : IdealSheaf k K'} {s d : ℕ}
    (hJ' : IsCoherentIdeal (restrictSpace X ρ) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal π' s) (powIdeal a d)))) {O : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O)
    (hOX : spec O ⊆ X) (hOξ : O ≤ ξ) (φ₀ : ξ) (hφ₀ : ρ φ₀ ≠ 0) {S : Set K'}
    (hπ' : ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)), π' R' = spanIn R' {ρ φ₀})
    (ha : ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)), a R' = spanIn R' S) :
    IsGeneratedOn O (preimageIdeal X ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal π' s) (powIdeal a d)))) (chartPreimagePowIdeal O ρ φ₀ S s d) := by
  have h := ((hRB X ξ ρ hX hξ hρ).2.2.2.2.2 _ hJ').2 O hO hOX hOξ
  have key : ∀ z ∈ GlobalPresentations.normalization (residueImage ρ O), (z ∈ sectionsOnChart (GlobalPresentations.normalization (residueImage ρ O)) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal π' s) (powIdeal a d))) ↔
      z / ρ φ₀ ^ s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (GlobalPresentations.normalization (residueImage ρ O))
        ((Submodule.span (GlobalPresentations.normalization (residueImage ρ O)) S ^ d : Submodule (GlobalPresentations.normalization (residueImage ρ O)) K') : Set K')) := by
    intro z hz
    have hu : ρ φ₀ ^ s ≠ 0 := pow_ne_zero _ hφ₀
    have loc : ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)),
        (z ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal π' s) (powIdeal a d)) R' ↔ z / ρ φ₀ ^ s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (S ^ d)) := by
      intro R' hR'
      show z ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (mulIdeal (powIdeal π' s) (powIdeal a d) R') ↔ _
      rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.mulIdeal_eq_spanIn_mul (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.powIdeal_eq_spanIn_pow (hπ' R' hR') s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.powIdeal_eq_spanIn_pow (ha R' hR') d),
        hI.span.2.1, Set.singleton_pow]
      exact mem_integralClosure_singleton_mul_iff hI hu
    rw [Submodule.span_pow]
    show _ ↔ z / ρ φ₀ ^ s ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (GlobalPresentations.normalization (residueImage ρ O)) (spanIn (GlobalPresentations.normalization (residueImage ρ O)) (S ^ d))
    rw [hI.span.2.1]
    constructor
    · rintro ⟨-, hall⟩; exact mem_integralClosure_of_forall_mem_spec hB hI fun R' hR' => (loc R' hR').1 (hall R' hR')
    · intro h; exact ⟨hz, fun R' hR' => (loc R' hR').2 (mem_integralClosure_of_le hI (le_of_mem_spec hR') h)⟩
  convert h using 2
  ext f
  constructor
  · rintro ⟨hfO, hf⟩; exact ⟨hfO, fun hξ' => (key _ (apply_mem_normalization_residueImage ρ hfO hξ')).2 (hf hξ')⟩
  · rintro ⟨hfO, hf⟩; exact ⟨hfO, fun hξ' => (key _ (apply_mem_normalization_residueImage ρ hfO hξ')).1 (hf hξ')⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnFiniteChartCover

end LocalPrincipalGenerators
