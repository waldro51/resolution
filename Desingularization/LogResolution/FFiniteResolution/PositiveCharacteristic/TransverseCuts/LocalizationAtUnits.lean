module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.NonunitProducts

@[expose] public section

section WeightedIdealFactors

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩))

theorem spanIn_subset_spanIn_of_le {O R : Subalgebra k K} (h : O ≤ R) {S : Set K} : spanIn O S ⊆ spanIn R S := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ hx =>
    have := (Submodule.span R S).smul_mem (⟨r, h r.2⟩ : R) hx
    rw [Subalgebra.smul_def] at this ⊢
    exact this

theorem span_spanIn_eq {O R : Subalgebra k K} (h : O ≤ R) {S : Set K} :
    Submodule.span R (spanIn O S) = Submodule.span R S :=
  le_antisymm (Submodule.span_le.2 (spanIn_subset_spanIn_of_le h)) (Submodule.span_mono Submodule.subset_span)

theorem spanIn_subset_of_le {O R : Subalgebra k K} (h : O ≤ R) {S : Set K} {Q : Submodule R K} (hS : S ⊆ Q) :
    spanIn O S ⊆ Q := fun z hz => (Submodule.span_le.2 hS) (spanIn_subset_spanIn_of_le h hz)

theorem spanIn_subset_of_subset {O : Subalgebra k K} {S : Set K} (hS : S ⊆ O) : spanIn O S ⊆ O := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact O.zero_mem
  | add x y _ _ a b => exact O.add_mem a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact O.mul_mem r.2 hx

def nonunitsSupSpanSingleton {R' ξ : Subalgebra k K} (hRξ : R' ≤ ξ) (hξ : IsLocalSubalgebra ξ) (t : K) : Submodule R' K where
  carrier := {z | ∃ u v, z = u + v ∧ u ∈ R' ∧ u ∈ nonUnitsIn ξ ∧ v ∈ spanIn R' {t}}
  add_mem' := by
    rintro a b ⟨u, v, rfl, hu, huN, hv⟩ ⟨u', v', rfl, hu', huN', hv'⟩
    exact ⟨u + u', v + v', by ring, R'.add_mem hu hu', add_mem_nonUnitsIn hξ huN huN', Submodule.add_mem _ hv hv'⟩
  zero_mem' := ⟨0, 0, by ring, R'.zero_mem, zero_mem_nonUnitsIn ξ, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro r a ⟨u, v, rfl, hu, huN, hv⟩
    refine ⟨r * u, r • v, ?_, R'.mul_mem r.2 hu, mul_mem_nonUnitsIn (hRξ r.2) huN, Submodule.smul_mem _ r hv⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, mul_add]

theorem mem_spanIn_pow_of_mem_span_pow {O R' : Subalgebra k K} (hOR : O ≤ R') {Jset : Set K} {j : K}
    (hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j) :
    ∀ n : ℕ, ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z ∈ spanIn R' {j ^ n} := by
  have h1 : ∀ z ∈ Submodule.span O Jset, z ∈ spanIn R' {j} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hJj x hx
      exact mem_spanIn_singleton_iff.2 ⟨w, hw, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ a b => exact Submodule.add_mem _ a b
    | smul r x _ hx =>
      obtain ⟨w, hw, rfl⟩ := mem_spanIn_singleton_iff.1 hx
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mem_spanIn_singleton_iff.2 ⟨r * w, R'.mul_mem (hOR r.2) hw, by ring⟩
  intro n
  induction n with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    exact mem_spanIn_singleton_iff.2 ⟨z, hOR (mem_of_mem_one hz), by ring⟩
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y a b => Submodule.add_mem _ a b)
    obtain ⟨w, hw, rfl⟩ := mem_spanIn_singleton_iff.1 (ih a ha)
    obtain ⟨w', hw', rfl⟩ := mem_spanIn_singleton_iff.1 (h1 b hb)
    exact mem_spanIn_singleton_iff.2 ⟨w * w', R'.mul_mem hw hw', by ring⟩

def weightedIdealSecondFactor (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (e : ℕ) : Set K :=
  addIdeal (fun _ => Set.range x) (addIdeal (mulIdeal (powIdeal (fun _ => Jset) e) (closureIdeal ξ)) (powIdeal (fun _ => Jset) (e + 2 * e))) O

theorem mulSumPowIdeal_closureIdeal_eq (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (e : ℕ) :
    mulSumPowIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O =
      spanIn O {f | ∃ a ∈ Jset, ∃ b ∈ weightedIdealSecondFactor O ξ Jset x e, f = a * b} := rfl

section
variable {O ξ : Subalgebra k K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {e : ℕ}

theorem apply_mem_weightedIdealSecondFactor (i : Fin r) : x i ∈ weightedIdealSecondFactor O ξ Jset x e := Submodule.subset_span (Or.inl ⟨i, rfl⟩)

theorem pow_mem_weightedIdealSecondFactor {j : K} (hj : j ∈ Jset) : j ^ (e + 2 * e) ∈ weightedIdealSecondFactor O ξ Jset x e :=
  Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inr
    (Submodule.pow_mem_pow _ (Submodule.subset_span hj) _))))

theorem pow_mul_mem_weightedIdealSecondFactor {j f : K} (hj : j ∈ Jset) (hf : f ∈ closureIdeal ξ O) : j ^ e * f ∈ weightedIdealSecondFactor O ξ Jset x e :=
  Submodule.subset_span (Or.inr (Submodule.subset_span (Or.inl (Submodule.subset_span
    ⟨j ^ e, Submodule.pow_mem_pow _ (Submodule.subset_span hj) _, f, hf, rfl⟩))))

theorem span_pow_subset (hJO : Jset ⊆ O) (n : ℕ) :
    ((Submodule.span O Jset ^ n : Submodule O K) : Set K) ⊆ O := fun z hz =>
  mem_of_mem_one (pow_le_one_of_le_one (Submodule.span_le.2 fun f hf => mem_one_of_mem (hJO hf)) n hz)

theorem weightedIdealSecondFactor_subset (hJO : Jset ⊆ O) (hx : ∀ i, x i ∈ O) : weightedIdealSecondFactor O ξ Jset x e ⊆ O := by
  refine spanIn_subset_of_subset (Set.union_subset (Set.range_subset_iff.2 hx) (spanIn_subset_of_subset
    (Set.union_subset (spanIn_subset_of_subset ?_) (span_pow_subset hJO _))))
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact O.mul_mem (span_pow_subset hJO e ha) hb.1

theorem weightedIdealSecondFactor_subset_nonunitsSupSpanSingleton {R' : Subalgebra k K} (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hξ : IsLocalSubalgebra ξ) (hJO : Jset ⊆ O)
    (hx : ∀ i, x i ∈ O) (hxN : ∀ i, x i ∈ nonUnitsIn ξ) {j : K} (hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j) :
    weightedIdealSecondFactor O ξ Jset x e ⊆ nonunitsSupSpanSingleton hRξ hξ (j ^ (e + 2 * e)) := by
  have hOξ := hOR.trans hRξ
  refine spanIn_subset_of_le hOR (Set.union_subset ?_ (spanIn_subset_of_le hOR (Set.union_subset ?_ ?_)))
  · rintro _ ⟨i, rfl⟩
    exact ⟨x i, 0, by ring, hOR (hx i), hxN i, Submodule.zero_mem _⟩
  · refine spanIn_subset_of_le hOR ?_
    rintro f ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * b, 0, by ring, hOR (O.mul_mem (span_pow_subset hJO e ha) hb.1),
      mul_mem_nonUnitsIn (hOξ (span_pow_subset hJO e ha)) (hb.2 hOξ), Submodule.zero_mem _⟩
  · intro z hz
    exact ⟨0, z, by ring, R'.zero_mem, zero_mem_nonUnitsIn ξ, mem_spanIn_pow_of_mem_span_pow hOR hJj _ z hz⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end WeightedIdealFactors

section MulSumPowIdealQuotients

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih ha

theorem exists_isUnitIn_div_mem_of_div_mem_mulSumPowIdeal (hB : SubalgebraSpecProperties k) {O ξ R' : Subalgebra k K} (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hR' : IsLocalSubalgebra R')
    (hξ : IsLocalSubalgebra ξ) {Jset : Set K} (hJO : Jset ⊆ O) (hJu : ∃ f ∈ Jset, IsUnitIn ξ f) {r : ℕ} (x : Fin r → K)
    (hxO : ∀ i, x i ∈ O) (hxN : ∀ i, x i ∈ nonUnitsIn ξ) (e : ℕ) {g : K} (hg0 : g ≠ 0)
    (hgJ : g ∈ mulSumPowIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O)
    (hR'g : ∀ h ∈ mulSumPowIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O, h / g ∈ R') :
    ∃ j ∈ Jset, IsUnitIn ξ j ∧ (∀ f ∈ Jset, f / j ∈ R') ∧ (∀ i, x i / j ^ (e + 2 * e) ∈ R') ∧
      (∀ f ∈ closureIdeal ξ O, f / j ^ (2 * e) ∈ R') ∧ IsUnitIn R' (g / j ^ (e + 2 * e + 1)) := by
  have hOξ := hOR.trans hRξ
  rw [mulSumPowIdeal_closureIdeal_eq] at hgJ hR'g
  set M := weightedIdealSecondFactor O ξ Jset x e with hM
  set P := {f | ∃ a ∈ Jset, ∃ b ∈ M, f = a * b} with hP
  have hPg : Submodule.span R' P = Submodule.span R' {g} := by
    apply le_antisymm
    · rw [← span_spanIn_eq hOR]
      refine Submodule.span_le.2 (fun h hh => ?_)
      exact mem_spanIn_singleton_iff.2 ⟨h / g, hR'g h hh, by rw [div_mul_cancel₀ _ hg0]⟩
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (spanIn_subset_spanIn_of_le hOR hgJ))
  have hmul : Submodule.span R' Jset * Submodule.span R' M = Submodule.span R' {g} := by
    rw [Submodule.span_mul_span, ← hPg]
    congr 1
    ext z
    simp only [Set.mem_mul, hP, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  obtain ⟨a, ha0, ha⟩ := hB.princ_factor hR' hg0 hmul
  obtain ⟨j, hjJ, hj0, hj⟩ := hB.gen_of_princ (T := Jset) hR' ha0 (by unfold spanIn; rw [ha])
  have hJj : ∀ f ∈ Jset, ∃ w ∈ R', f = w * j := fun f hf =>
    mem_spanIn_singleton_iff.1 (by rw [← hj]; exact Submodule.subset_span hf)
  have hjξ : IsUnitIn ξ j := by
    obtain ⟨f0, hf0J, hf0U⟩ := hJu
    obtain ⟨w, hw, hf0⟩ := hJj f0 hf0J
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hf0U.2.1 (by rw [hf0, zero_mul])
    refine ⟨hOξ (hJO hjJ), hj0, ?_⟩
    have e1 : j⁻¹ = w * f0⁻¹ := by
      rw [hf0]
      field_simp
    rw [e1]
    exact ξ.mul_mem (hRξ hw) hf0U.2.2
  have hm : ∀ b ∈ M, ∃ w ∈ R', b = w * (g / j) := by
    intro b hb
    have : j * b ∈ Submodule.span R' {g} := by
      rw [← hPg]
      exact Submodule.subset_span ⟨j, hjJ, b, hb, rfl⟩
    obtain ⟨w, hw, hwe⟩ := mem_spanIn_singleton_iff.1 this
    exact ⟨w, hw, by field_simp; linear_combination hwe⟩
  have hdiv : ∀ z ∈ Submodule.span R' P, z / j ∈ spanIn R' M := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      obtain ⟨w, hw, rfl⟩ := hJj a ha
      have e1 : w * j * b / j = w * b := by field_simp
      rw [e1]
      have := (Submodule.span R' M).smul_mem (⟨w, hw⟩ : R') (Submodule.subset_span hb)
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    | zero =>
      rw [zero_div]
      exact Submodule.zero_mem _
    | add x y _ _ a b =>
      rw [add_div]
      exact Submodule.add_mem _ a b
    | smul r z _ hz =>
      have := (Submodule.span R' M).smul_mem r hz
      rw [Subalgebra.smul_def, smul_eq_mul] at this ⊢
      rwa [mul_div_assoc]
  have hgP : g ∈ Submodule.span R' P := by
    rw [← span_spanIn_eq hOR]
    exact Submodule.subset_span hgJ
  have hmsp : g / j ∈ spanIn R' M := hdiv g hgP
  have hMO : M ⊆ O := weightedIdealSecondFactor_subset hJO hxO
  have hmR : g / j ∈ R' := spanIn_subset_of_subset (fun z hz => hOR (hMO hz)) hmsp
  have hmQ : g / j ∈ nonunitsSupSpanSingleton hRξ hξ (j ^ (e + 2 * e)) :=
    Submodule.span_le.2 (weightedIdealSecondFactor_subset_nonunitsSupSpanSingleton hOR hRξ hξ hJO hxO hxN hJj) hmsp
  obtain ⟨u, v, huv, huR, huN, hv⟩ := hmQ
  obtain ⟨w, hw, rfl⟩ := mem_spanIn_singleton_iff.1 hv
  obtain ⟨w0, hw0, h0⟩ := hm _ (pow_mem_weightedIdealSecondFactor (O := O) (ξ := ξ) (x := x) (e := e) hjJ)
  have hm0 : g / j ≠ 0 := div_ne_zero hg0 hj0
  have hjn : j ^ (e + 2 * e) ≠ 0 := pow_ne_zero _ hj0
  have hw00 : w0 ≠ 0 := by
    rintro rfl
    exact hjn (by rw [h0, zero_mul])
  have hmU : IsUnitIn ξ (g / j) := by
    refine ⟨hRξ hmR, hm0, ?_⟩
    have e1 : (g / j)⁻¹ = w0 * (j ^ (e + 2 * e))⁻¹ := by
      rw [h0]
      field_simp
    rw [e1]
    exact ξ.mul_mem (hRξ hw0) (isUnitIn_inv (isUnitIn_pow hjξ _)).1
  have hz : 1 - w * w0 ∈ nonUnitsIn ξ := by
    have e1 : 1 - w * w0 = (g / j)⁻¹ * u := by
      rw [eq_inv_mul_iff_mul_eq₀ hm0]
      linear_combination huv + w * h0
    rw [e1]
    exact mul_mem_nonUnitsIn hmU.2.2 huN
  have hwwU : IsUnitIn R' (w * w0) := by
    rcases hR' (1 - w * w0) (R'.sub_mem R'.one_mem (R'.mul_mem hw hw0)) with h | h
    · exact absurd (isUnitIn_mono hRξ h) hz.2
    · simpa using h
  have hw0U : IsUnitIn R' w0 := by
    refine ⟨hw0, hw00, ?_⟩
    have e1 : w0⁻¹ = w * (w * w0)⁻¹ := by
      have hw' : w ≠ 0 := left_ne_zero_of_mul hwwU.2.1
      field_simp
    rw [e1]
    exact R'.mul_mem hw hwwU.2.2
  refine ⟨j, hjJ, hjξ, fun f hf => ?_, fun i => ?_, fun f hf => ?_, ?_⟩
  · obtain ⟨w', hw', rfl⟩ := hJj f hf
    rw [mul_div_cancel_right₀ _ hj0]
    exact hw'
  · obtain ⟨wi, hwi, hxi⟩ := hm _ (apply_mem_weightedIdealSecondFactor (O := O) (ξ := ξ) (Jset := Jset) (e := e) i)
    have e1 : x i / j ^ (e + 2 * e) = wi * w0⁻¹ := by
      rw [hxi, div_eq_iff hjn, h0]
      field_simp
    rw [e1]
    exact R'.mul_mem hwi hw0U.2.2
  · obtain ⟨wf, hwf, hf'⟩ := hm _ (pow_mul_mem_weightedIdealSecondFactor (x := x) (e := e) hjJ hf)
    have e1 : f / j ^ (2 * e) = wf * w0⁻¹ := by
      have hje : j ^ e ≠ 0 := pow_ne_zero _ hj0
      have h2 : f = wf * (g / j) / j ^ e := by
        rw [← hf']
        field_simp
      have h3 : w0 * (g / j) = j ^ (e + 2 * e) := by rw [h0]
      have h4 : j ^ (2 * e) = w0 * (g / j) / j ^ e := by
        rw [h3, pow_add]
        field_simp
      rw [h2, h4]
      field_simp
    rw [e1]
    exact R'.mul_mem hwf hw0U.2.2
  · have e1 : g / j ^ (e + 2 * e + 1) = w0⁻¹ := by
      have h3 : w0 * (g / j) = j ^ (e + 2 * e) := by rw [h0]
      rw [pow_succ, ← h3]
      field_simp
    rw [e1]
    exact isUnitIn_inv hw0U
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end MulSumPowIdealQuotients

section AdjoinWeightedQuotients

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def adjoinDivSpan (O : Subalgebra k K) (Jset : Set K) (j : K) : Subalgebra k K :=
  Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K))

def adjoinWeightedQuotients (O ξ : Subalgebra k K) (Jset : Set K) {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) : Subalgebra k K :=
  Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (Submodule.span O Jset : Set K) ∪
    Set.range (fun i => x i / j ^ (e + 2 * e)) ∪ (fun f => f / j ^ (2 * e)) '' (spanInterNonunits O ξ : Set K))

section
variable {O ξ : Subalgebra k K} {Jset : Set K} {r : ℕ} {x : Fin r → K} {j : K} {e : ℕ}

theorem le_adjoinDivSpan : O ≤ adjoinDivSpan O Jset j := fun _ hz => Algebra.subset_adjoin (Or.inl hz)

theorem adjoinDivSpan_le_adjoinWeightedQuotients : adjoinDivSpan O Jset j ≤ adjoinWeightedQuotients O ξ Jset x j e :=
  Algebra.adjoin_mono (fun _ hz => Or.inl (Or.inl hz))

theorem le_adjoinWeightedQuotients : O ≤ adjoinWeightedQuotients O ξ Jset x j e := le_adjoinDivSpan.trans adjoinDivSpan_le_adjoinWeightedQuotients

theorem div_mem_of_mem_spanIn {O C : Subalgebra k K} (hOC : O ≤ C) {S : Set K} {t : K} (hS : ∀ z ∈ S, z / t ∈ C) :
    ∀ z ∈ spanIn O S, z / t ∈ C := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_div]; exact C.zero_mem
  | add x y _ _ a b => rw [add_div]; exact C.add_mem a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact C.mul_mem (hOC r.2) hx

theorem div_pow_mem_adjoinDivSpan_of_mem_span_pow (n : ℕ) : ∀ z ∈ (Submodule.span O Jset ^ n : Submodule O K), z / j ^ n ∈ adjoinDivSpan O Jset j :=
  fun z hz => div_pow_mem_adjoin_of_mem_pow n z hz

theorem div_pow_mem_adjoinWeightedQuotients (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) (hj : j ∈ Jset) (hj0 : j ≠ 0) :
    ∀ h ∈ mulSumPowIdeal (fun _ => Jset) (fun _ => Set.range x) (closureIdeal ξ) e (2 * e) O,
      h / j ^ (e + 2 * e + 1) ∈ adjoinWeightedQuotients O ξ Jset x j e := by
  rw [mulSumPowIdeal_closureIdeal_eq]
  have hM : ∀ b ∈ weightedIdealSecondFactor O ξ Jset x e, b / j ^ (e + 2 * e) ∈ adjoinWeightedQuotients O ξ Jset x j e := by
    refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_)
    rcases hz with ⟨i, rfl⟩ | hz
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_) z hz
      rcases hz with hz | hz
      · refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_) z hz
        obtain ⟨a, ha, f, hf, rfl⟩ := hz
        have e1 : a * f / j ^ (e + 2 * e) = a / j ^ e * (f / j ^ (2 * e)) := by
          rw [pow_add, mul_div_mul_comm]
        rw [e1]
        refine Subalgebra.mul_mem _ (adjoinDivSpan_le_adjoinWeightedQuotients (div_pow_mem_adjoinDivSpan_of_mem_span_pow e a ha))
          (Algebra.subset_adjoin (Or.inr ⟨f, ?_, rfl⟩))
        exact (mem_spanInterNonunits_iff hξ hOξ).2 ⟨hf.1, hf.2 hOξ⟩
      · exact adjoinDivSpan_le_adjoinWeightedQuotients (div_pow_mem_adjoinDivSpan_of_mem_span_pow _ z hz)
  refine div_mem_of_mem_spanIn le_adjoinWeightedQuotients (fun z hz => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have e1 : a * b / j ^ (e + 2 * e + 1) = a / j * (b / j ^ (e + 2 * e)) := by
    rw [pow_succ]; ring
  rw [e1]
  exact Subalgebra.mul_mem _
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨a, Submodule.subset_span ha, rfl⟩))))
    (hM b hb)

theorem adjoinWeightedQuotients_le_of_div_mem {R' : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOR : O ≤ R') (hRξ : R' ≤ ξ) (hJ : ∀ f ∈ Jset, f / j ∈ R')
    (hx : ∀ i, x i / j ^ (e + 2 * e) ∈ R') (hI : ∀ f ∈ closureIdeal ξ O, f / j ^ (2 * e) ∈ R') :
    adjoinWeightedQuotients O ξ Jset x j e ≤ R' := by
  have hOξ := hOR.trans hRξ
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
  · exact hOR hz
  · exact div_mem_of_mem_spanIn hOR hJ f hf
  · exact hx i
  · have h := (mem_spanInterNonunits_iff hξ hOξ).1 hf
    exact hI f ⟨h.1, fun _ => h.2⟩
end

theorem eq_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpecProperties k) {O B R' : Subalgebra k K} {Js : Set K} {g : K} (hBl : IsLocalSubalgebra B)
    (hDom : Dominates R' B) (hR' : R' ∈ spec (normalizedBlowupChart O Js g)) (hBn : IsNormal B) (hOB : O ≤ B)
    (hsub : ∀ h ∈ Js, h / g ∈ B) : R' = B := by
  have hR'l := (hB.spec_iff.1 hR').1
  have hA : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / g) '' Js) ≤ B :=
    Algebra.adjoin_le (Set.union_subset (fun z hz => hOB hz)
      (by rintro _ ⟨h, hh, rfl⟩; exact hsub h hh))
  have hblc : normalizedBlowupChart O Js g ≤ B :=
    Algebra.adjoin_le (fun z hz => hBn z (isIntegral_mono hB hA hz))
  have hR'B : R' ∈ spec B := hB.mid hR' hblc hDom.1
  obtain ⟨R0, _, huniq⟩ := hB.centre hR'l hDom.1
  have h1 := huniq R' ⟨hR'B, le_refl _, subset_refl _⟩
  have h2 := huniq B ⟨hB.self hBl, hDom⟩
  rw [h1, h2]
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end AdjoinWeightedQuotients

section LocalizationAtUnits

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem map_mk_add {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a + b ∈ ξ) :
    ρ ⟨a + b, h⟩ = ρ ⟨a, ha⟩ + ρ ⟨b, hb⟩ := by rw [← map_add]; rfl

theorem map_mk_mul {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a * b ∈ ξ) :
    ρ ⟨a * b, h⟩ = ρ ⟨a, ha⟩ * ρ ⟨b, hb⟩ := by rw [← map_mul]; rfl

theorem map_mk_sub {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a - b ∈ ξ) :
    ρ ⟨a - b, h⟩ = ρ ⟨a, ha⟩ - ρ ⟨b, hb⟩ := by rw [← map_sub]; rfl

theorem map_mk_eq_of_sub_mem_nonUnitsIn (hρ : IsResidueMap ξ ρ) {a b : K} (ha : a ∈ ξ) (hb : b ∈ ξ) (h : a - b ∈ nonUnitsIn ξ) :
    ρ ⟨a, ha⟩ = ρ ⟨b, hb⟩ := by
  have := map_eq_zero_of_not_isUnitIn hρ (b := ⟨a - b, ξ.sub_mem ha hb⟩) h.2
  rw [map_mk_sub ha hb] at this
  exact sub_eq_zero.1 this

theorem isUnitIn_residueImage_map (hρ : IsResidueMap ξ ρ) {B : Subalgebra k K} (hBξ : B ≤ ξ) {w : ξ} (hw : IsUnitIn B (w : K)) :
    IsUnitIn (residueImage ρ B) (ρ w) := by
  refine ⟨mem_residueImage_iff.2 ⟨w, hw.1, rfl⟩, map_ne_zero_of_isUnitIn hρ (isUnitIn_mono hBξ hw), ?_⟩
  have hwi : (w : K)⁻¹ ∈ ξ := hBξ hw.2.2
  have h1 : ρ ⟨(w : K)⁻¹, hwi⟩ * ρ w = 1 := by
    rw [← map_mul, ← map_one ρ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hw.2.1)
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact mem_residueImage_iff.2 ⟨_, hw.2.2, rfl⟩

theorem isLocalSubalgebra_residueImage (hρ : IsResidueMap ξ ρ) {B : Subalgebra k K} (hBξ : B ≤ ξ) (hBl : IsLocalSubalgebra B) :
    IsLocalSubalgebra (residueImage ρ B) := by
  intro z hz
  obtain ⟨w, hwB, rfl⟩ := mem_residueImage_iff.1 hz
  rcases hBl w hwB with h | h
  · exact Or.inl (isUnitIn_residueImage_map hρ hBξ h)
  · right
    have h' : IsUnitIn B ((1 - w : ξ) : K) := by push_cast; exact h
    have := isUnitIn_residueImage_map hρ hBξ h'
    rwa [map_sub, map_one] at this
end

theorem map_mem_adjoin_of_mem_adjoinDivSpan {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ) {Jset : Set K}
    (hJO : Jset ⊆ O) {j : ξ} (hj : IsUnitIn ξ (j : K)) {s : ℕ} {φ : ξ} (hφ : IsUnitIn ξ (φ : K)) {ICL : Set K'}
    (hJ : ∀ f ∈ Jset, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL) (hO1ξ : adjoinDivSpan O Jset (j : K) ≤ ξ) :
    ∀ n ∈ adjoinDivSpan O Jset (j : K), ∀ hn : n ∈ ξ, ρ ⟨n, hn⟩ ∈
      Algebra.adjoin k ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' ICL) := by
  set D := Algebra.adjoin k ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' ICL)
  have hOD : ∀ z (hz : z ∈ O), ρ ⟨z, hOξ hz⟩ ∈ D := fun z hz =>
    Algebra.subset_adjoin (Or.inl (mem_residueImage_iff.2 ⟨_, hz, rfl⟩))
  have hspO : ((Submodule.span O Jset : Submodule O K) : Set K) ⊆ O := spanIn_subset_of_subset hJO
  have hdivξ : ∀ z ∈ O, z / j ∈ ξ := fun z hz => by
    rw [div_eq_mul_inv]; exact ξ.mul_mem (hOξ hz) hj.2.2
  have hρj := map_ne_zero_of_isUnitIn hρ hj
  have hρφ : ρ φ ^ s ≠ 0 := pow_ne_zero _ (map_ne_zero_of_isUnitIn hρ hφ)
  have hsp : ∀ f ∈ Submodule.span O Jset, ∀ h : f / j ∈ ξ, ρ ⟨f / j, h⟩ ∈ D := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      intro h
      have hfξ : f ∈ ξ := hOξ (hJO hf)
      have e1 := map_div_of_isResidueMap hρ (a := ⟨f, hfξ⟩) (b := j) (w := ⟨f / j, h⟩) hj rfl
      rw [e1]
      have e2 : ρ ⟨f, hfξ⟩ / ρ j = ρ φ ^ s * (ρ ⟨f, hfξ⟩ / ρ φ ^ s) / ρ j := by field_simp
      rw [e2]
      exact Algebra.subset_adjoin (Or.inr ⟨_, hJ f hf hfξ, rfl⟩)
    | zero =>
      intro h
      have : (⟨0 / (j : K), h⟩ : ξ) = 0 := Subtype.ext (zero_div _)
      rw [this, map_zero]
      exact D.zero_mem
    | add x y hx hy a b =>
      intro h
      have hx' := hdivξ x (hspO hx)
      have hy' := hdivξ y (hspO hy)
      have : (⟨(x + y) / j, h⟩ : ξ) = ⟨x / j, hx'⟩ + ⟨y / j, hy'⟩ := Subtype.ext (add_div _ _ _)
      rw [this, map_add]
      exact D.add_mem (a hx') (b hy')
    | smul r x hx a =>
      intro h
      have hx' := hdivξ x (hspO hx)
      have : (⟨(r • x) / j, h⟩ : ξ) = ⟨r, hOξ r.2⟩ * ⟨x / j, hx'⟩ :=
        Subtype.ext (by simp [Subalgebra.smul_def, mul_div_assoc])
      rw [this, map_mul]
      exact D.mul_mem (hOD r r.2) (a hx')
  intro n hn
  induction hn using Algebra.adjoin_induction with
  | mem x hx =>
    intro h
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact hOD x hx
    · exact hsp f hf h
  | algebraMap c =>
    intro h
    have : (⟨algebraMap k K c, h⟩ : ξ) = algebraMap k ξ c := rfl
    rw [this, AlgHom.commutes]
    exact D.algebraMap_mem c
  | add x y hx hy a b =>
    intro h
    rw [map_mk_add (hO1ξ hx) (hO1ξ hy)]
    exact D.add_mem (a _) (b _)
  | mul x y hx hy a b =>
    intro h
    rw [map_mk_mul (hO1ξ hx) (hO1ξ hy)]
    exact D.mul_mem (a _) (b _)

theorem isLocalizationOf_residueImage_adjoin {O ξ B : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ) (hBξ : B ≤ ξ)
    (hOB : O ≤ B) {Jset : Set K} (hJO : Jset ⊆ O) {j : ξ} (hj : IsUnitIn ξ (j : K)) {s : ℕ} {φ : ξ}
    (hφ : IsUnitIn ξ (φ : K)) {ICL : Set K'} (hJ : ∀ f ∈ Jset, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL)
    (hJ' : ∀ h ∈ ICL, ∃ f ∈ Jset, ∃ hf : f ∈ ξ, ρ ⟨f, hf⟩ = ρ φ ^ s * h)
    (hO1B : adjoinDivSpan O Jset (j : K) ≤ B)
    (hcl2 : ∀ z ∈ B, ∃ n ∈ adjoinDivSpan O Jset (j : K), ∃ s' ∈ adjoinDivSpan O Jset (j : K), IsUnitIn B s' ∧ z - n / s' ∈ closureIdeal ξ B) :
    IsLocalizationOf (Algebra.adjoin k ((residueImage ρ O : Set K') ∪ (fun h => ρ φ ^ s * h / ρ j) '' ICL)) (residueImage ρ B) := by
  have hO1ξ := hO1B.trans hBξ
  constructor
  · refine Algebra.adjoin_le (Set.union_subset (residueImage_mono hOB) ?_)
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨f, hfJ, hf, hfe⟩ := hJ' h hh
    have hfj : f / j ∈ adjoinDivSpan O Jset (j : K) :=
      Algebra.subset_adjoin (Or.inr ⟨f, Submodule.subset_span hfJ, rfl⟩)
    refine mem_residueImage_iff.2 ⟨⟨f / j, hO1ξ hfj⟩, hO1B hfj, ?_⟩
    rw [map_div_of_isResidueMap hρ (a := ⟨f, hf⟩) (b := j) hj rfl, hfe]
  · intro z hz
    obtain ⟨w, hwB, rfl⟩ := mem_residueImage_iff.1 hz
    obtain ⟨n, hn, s', hs', hsU, hcl⟩ := hcl2 w hwB
    have hsξ : IsUnitIn ξ s' := isUnitIn_mono hBξ hsU
    have hns : n / s' ∈ ξ := by
      rw [div_eq_mul_inv]; exact ξ.mul_mem (hO1ξ hn) hsξ.2.2
    refine ⟨ρ ⟨n, hO1ξ hn⟩, map_mem_adjoin_of_mem_adjoinDivSpan hρ hOξ hJO hj hφ hJ hO1ξ n hn _, ρ ⟨s', hO1ξ hs'⟩,
      map_mem_adjoin_of_mem_adjoinDivSpan hρ hOξ hJO hj hφ hJ hO1ξ s' hs' _, isUnitIn_residueImage_map hρ hBξ (w := ⟨s', hO1ξ hs'⟩) hsU, ?_⟩
    have e1 : ρ w = ρ ⟨n / s', hns⟩ := by
      have := map_mk_eq_of_sub_mem_nonUnitsIn hρ (ρ := ρ) w.2 hns ((mem_closureIdeal_iff hBξ).1 hcl).2
      exact this
    rw [e1, map_div_of_isResidueMap hρ (a := ⟨n, hO1ξ hn⟩) (b := ⟨s', hO1ξ hs'⟩) hsξ rfl]

theorem isUnitIn_one (B : Subalgebra k K) : IsUnitIn B 1 :=
  ⟨B.one_mem, one_ne_zero, by rw [inv_one]; exact B.one_mem⟩

def localizationAtUnitsOf (B A : Subalgebra k K) : Subalgebra k K where
  carrier := {z | ∃ n ∈ A, ∃ s ∈ A, IsUnitIn B s ∧ z = n / s}
  mul_mem' := by
    rintro _ _ ⟨n, hn, s, hs, hsU, rfl⟩ ⟨n', hn', s', hs', hsU', rfl⟩
    exact ⟨n * n', A.mul_mem hn hn', s * s', A.mul_mem hs hs', isUnitIn_mul hsU hsU', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨n, hn, s, hs, hsU, rfl⟩ ⟨n', hn', s', hs', hsU', rfl⟩
    exact ⟨n * s' + s * n', A.add_mem (A.mul_mem hn hs') (A.mul_mem hs hn'), s * s', A.mul_mem hs hs',
      isUnitIn_mul hsU hsU', by rw [div_add_div _ _ hsU.2.1 hsU'.2.1]⟩
  algebraMap_mem' c := ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem, isUnitIn_one B, by rw [div_one]⟩

theorem localizationAtUnitsOf_le {B A : Subalgebra k K} (h : A ≤ B) : localizationAtUnitsOf B A ≤ B := by
  rintro _ ⟨n, hn, s, hs, hsU, rfl⟩
  rw [div_eq_mul_inv]
  exact B.mul_mem (h hn) hsU.2.2

theorem le_localizationAtUnitsOf {B A : Subalgebra k K} : A ≤ localizationAtUnitsOf B A := fun z hz =>
  ⟨z, hz, 1, A.one_mem, isUnitIn_one B, by rw [div_one]⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end LocalizationAtUnits
