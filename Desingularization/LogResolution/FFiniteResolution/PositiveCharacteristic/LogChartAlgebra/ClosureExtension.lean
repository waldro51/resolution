module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety

@[expose] public section

section IdealExtensionFromOpen

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h; exact le_localizationAt A p

theorem spanIn_mono {B R : Subalgebra k K} (h : B ≤ R) (S : Set K) : spanIn B S ⊆ spanIn R S := by
  intro x hx
  have : x ∈ span R (spanIn B S) := subset_span hx
  rw [spanIn, span_span_of_le h S] at this; exact this

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem not_isUnitIn_localizationAt_of_mem {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {y : B} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt B q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt hq).1 hinv
  have hc0 := coe_ne_zero_of_notMem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

section
variable {V : BirationalSpace k K} {J : IdealSheaf k K}

theorem exists_isAffineChart_eq_spanIn (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) :
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ ∃ S : Set K, S ⊆ A ∧ ∀ R' ∈ spec A, J R' = spanIn R' S := by
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  exact ⟨A, hA, hRA, hAV, S, hSA, hS⟩

theorem mul_mem_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ R)
    (hf : f ∈ J R) : x * f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA] at hf ⊢
  exact (span R S).smul_mem ⟨x, hx⟩ hf

theorem add_mem_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) {x f : K} (hx : x ∈ J R)
    (hf : f ∈ J R) : x + f ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA] at hf hx ⊢
  exact (span R S).add_mem hx hf

theorem zero_mem_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) : (0 : K) ∈ J R := by
  obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA]; exact (span R S).zero_mem

theorem subset_of_isCoherentIdeal (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) : J R ⊆ R := by
  obtain ⟨A, -, hRA, -, S, hSA, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
  rw [hS R hRA]
  exact mem_of_mem_span_of_subset (fun x hx => le_of_mem_spec hRA (hSA hx))

theorem mul_mem_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} {x f : K} (hx : x ∈ R)
    (hf : f ∈ extendFromOpen V J R) : x * f ∈ extendFromOpen V J R :=
  ⟨mul_mem hx hf.1, fun R' hR' hle => mul_mem_of_isCoherentIdeal hVr hV hJ hR' (hle hx) (hf.2 R' hR' hle)⟩

theorem add_mem_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} {x f : K}
    (hx : x ∈ extendFromOpen V J R) (hf : f ∈ extendFromOpen V J R) : x + f ∈ extendFromOpen V J R :=
  ⟨add_mem hx.1 hf.1, fun R' hR' hle => add_mem_of_isCoherentIdeal hVr hV hJ hR' (hx.2 R' hR' hle) (hf.2 R' hR' hle)⟩

theorem zero_mem_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) (R : Subalgebra k K) : (0 : K) ∈ extendFromOpen V J R :=
  ⟨zero_mem _, fun R' hR' _ => zero_mem_of_isCoherentIdeal hVr hV hJ hR'⟩

theorem spanIn_extendFromOpen_subset (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) (R : Subalgebra k K) :
    spanIn R (extendFromOpen V J R) ⊆ extendFromOpen V J R := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hx
  | zero => exact zero_mem_extendFromOpen hVr hV hJ R
  | add x y _ _ a b => exact add_mem_extendFromOpen hVr hV hJ a b
  | smul r x _ a => exact mul_mem_extendFromOpen hVr hV hJ r.2 a

theorem extendFromOpen_mono {A R : Subalgebra k K} (h : A ≤ R) : extendFromOpen V J A ⊆ extendFromOpen V J R :=
  fun _ hf => ⟨h hf.1, fun R' hR' hle => hf.2 R' hR' (h.trans hle)⟩

theorem extendFromOpen_eq_spanIn (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {A R : Subalgebra k K} {S : Set K}
    (hAR : A ≤ R) (hS : S ⊆ extendFromOpen V J A) (hkey : extendFromOpen V J R ⊆ spanIn R (extendFromOpen V J A))
    (hI : extendFromOpen V J A ⊆ spanIn R S) : extendFromOpen V J R = spanIn R S := by
  apply le_antisymm
  · intro f hf
    have h1 := hkey hf
    have h2 : span R (extendFromOpen V J A) ≤ span R S := span_le.2 hI
    exact h2 h1
  · intro f hf
    apply spanIn_extendFromOpen_subset hVr hV hJ R
    exact (span_mono (hS.trans (extendFromOpen_mono hAR)) : span R S ≤ span R (extendFromOpen V J R)) hf
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal

end IdealExtensionFromOpen

section ExtensionFromOpenCover

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_common_multiplier_of_finite {ι : Type u} {s : Set ι} (hs : s.Finite) {A : Subalgebra k K} (Q : ι → K → Prop) (good : K → Prop)
    (hmul : ∀ i t u, u ∈ A → Q i t → Q i (u * t)) (h1 : good 1) (hg : ∀ t u, good t → good u → good (t * u))
    (h : ∀ i ∈ s, ∃ t ∈ A, good t ∧ Q i t) : ∃ t ∈ A, good t ∧ ∀ i ∈ s, Q i t := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, h1, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨t, htA, hgt, hQ⟩ := ih (fun i hi => h i (Set.mem_insert_of_mem _ hi))
    obtain ⟨u, huA, hgu, hQu⟩ := h a (Set.mem_insert _ _)
    refine ⟨u * t, mul_mem huA htA, hg u t hgu hgt, ?_⟩
    rintro i (rfl | hi)
    · rw [mul_comm]; exact hmul _ _ _ htA hQu
    · exact hmul _ _ _ huA (hQ i hi)

section
variable {V : BirationalSpace k K} {J : IdealSheaf k K}

theorem exists_finite_isAffineChart_cover (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) {A : Subalgebra k K} (hA : IsAffineChart A) :
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ B ∈ s, IsAffineChart B ∧ A ≤ B ∧ spec B ⊆ V) ∧
      ∀ R' ∈ V, A ≤ R' → ∃ B ∈ s, R' ∈ spec B := by
  have hU := (hVr.above hV hA.1).1
  have hne : ({R ∈ V | A ≤ R} : BirationalSpace k K).Nonempty := ⟨⊤, hVr.top hV, le_top⟩
  obtain ⟨⟨s, hs, -, hsc, hsU⟩, -⟩ := hVr.openVar K _ V hV hU hne
  refine ⟨s, hs, fun B hBs => ?_, fun R' hR' hAR' => ?_⟩
  · have hsub : spec B ⊆ {R ∈ V | A ≤ R} := by
      rw [hsU]; exact Set.subset_biUnion_of_mem (u := fun B => spec B) hBs
    exact ⟨hsc B hBs, fun x hx => hB.mem_local.2 fun R hR => (hsub hR).2 hx, fun R hR => (hsub hR).1⟩
  · have : R' ∈ ({R ∈ V | A ≤ R} : BirationalSpace k K) := ⟨hR', hAR'⟩
    rw [hsU] at this
    simpa using this

theorem exists_finite_isGradedSubalgebra_cover (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) {j} {G : TorusGrading k K j} (hGV : G.IsCoveredByGradedCharts V)
    {A : Subalgebra k K} (hA : IsAffineChart A) (hGA : G.IsGradedSubalgebra A) :
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ B ∈ s, IsAffineChart B ∧ G.IsGradedSubalgebra B ∧ A ≤ B ∧ spec B ⊆ V) ∧
      ∀ R' ∈ V, A ≤ R' → ∃ B ∈ s, R' ∈ spec B := by
  have hU := (hVr.above hV hA.1).1
  have hGU := (hVr.above hV hA.1).2 G hGV hGA
  have hne : ({R ∈ V | A ≤ R} : BirationalSpace k K).Nonempty := ⟨⊤, hVr.top hV, le_top⟩
  have hUv := hVr.openVar K _ V hV hU hne
  obtain ⟨s, hs, hsc, hsU⟩ := hVr.inv_cover hUv hGU
  refine ⟨s, hs, fun B hBs => ?_, fun R' hR' hAR' => ?_⟩
  · have hsub : spec B ⊆ {R ∈ V | A ≤ R} := by
      rw [hsU]; exact Set.subset_biUnion_of_mem (u := fun B => spec B) hBs
    exact ⟨(hsc B hBs).1, (hsc B hBs).2, fun x hx => hB.mem_local.2 fun R hR => (hsub hR).2 hx,
      fun R hR => (hsub hR).1⟩
  · have : R' ∈ ({R ∈ V | A ≤ R} : BirationalSpace k K) := ⟨hR', hAR'⟩
    rw [hsU] at this
    simpa using this

theorem exists_isUnitIn_mul_mem_spanIn (hB : SubalgebraSpecProperties k) {A B R : Subalgebra k K} {S : Set K}
    (hAB : A ≤ B) (hBV : spec B ⊆ V) (hS : ∀ R' ∈ spec B, J R' = spanIn R' S) (hAR : IsLocalizationOf A R) {f : K}
    (hf : ∀ R' ∈ V, R ≤ R' → f ∈ J R') : ∃ t ∈ A, IsUnitIn R t ∧ t * f ∈ spanIn B S := by
  by_contra hcon
  push Not at hcon
  let c : Ideal B :=
    { carrier := {x | (x : K) * f ∈ spanIn B S}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : B) : K) * f ∈ span B S
        rw [Subalgebra.coe_add, add_mul]; exact (span B S).add_mem ha hb
      zero_mem' := by
        show ((0 : B) : K) * f ∈ span B S
        rw [ZeroMemClass.coe_zero, zero_mul]; exact (span B S).zero_mem
      smul_mem' := fun c x hx => by
        show ((c * x : B) : K) * f ∈ span B S
        rw [Subalgebra.coe_mul, mul_assoc]; exact (span B S).smul_mem c hx }
  let M : Submonoid B :=
    { carrier := {x | (x : K) ∈ A ∧ IsUnitIn R x}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, isUnitIn_one R⟩ }
  have hdis : Disjoint (c : Set B) M := Set.disjoint_left.2 fun x hxc hxM => hcon x hxM.1 hxM.2 hxc
  obtain ⟨q, hq, hcq, hqM⟩ := Ideal.exists_le_prime_disjoint c M hdis
  have hR'' : localizationAt B q ∈ spec B := ⟨q, hq, rfl⟩
  have hle : R ≤ localizationAt B q := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hAR.2 x hx
    have hbq : (⟨b, hAB hb⟩ : B) ∉ q := fun h => Set.disjoint_left.1 hqM h ⟨hb, hbu⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt B q (hAB ha)) (isUnitIn_localizationAt hbq).2.2
  have hfJ := hf _ (hBV hR'') hle
  rw [hS _ hR''] at hfJ
  obtain ⟨y, hy, hyu, hyf⟩ := (hB.span_loc (hB.spec_iff.1 hR'').2).1 hfJ
  exact not_isUnitIn_localizationAt_of_mem hq (hcq (show (⟨y, hy⟩ : B) ∈ c from hyf)) hyu

theorem extendFromOpen_subset_spanIn_of_mem_spec (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {A R : Subalgebra k K}
    (hA : IsAffineChart A) (hR : R ∈ spec A) : extendFromOpen V J R ⊆ spanIn R (extendFromOpen V J A) := by
  intro f hf
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_isAffineChart_cover hB hVr hV hA
  have hAR := (hB.spec_iff.1 hR).2
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hAR.2 f hf.1
  obtain ⟨t, htA, htu, htQ⟩ := exists_common_multiplier_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ spec B, R' ∈ V → A ≤ R' → t * f ∈ J R') (fun t => IsUnitIn R t)
    (fun B t u hu hQ R' hR' hR'V hle => by
      rw [mul_assoc]; exact mul_mem_of_isCoherentIdeal hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    (isUnitIn_one R) (fun t u => isUnitIn_mul) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, -, hS⟩ := hJ B hBc hBV
      obtain ⟨t, htA, htu, htf⟩ := exists_isUnitIn_mul_mem_spanIn hB hAB hBV hS hAR hf.2
      exact ⟨t, htA, htu, fun R' hR' _ _ => by rw [hS R' hR']; exact spanIn_mono (le_of_mem_spec hR') S htf⟩)
  have hb0 : b ≠ 0 := hbu.2.1
  have e : b * t * f = t * a := by
    rw [hfab, div_eq_mul_inv, show b * t * (a * b⁻¹) = t * a * (b * b⁻¹) by ring, mul_inv_cancel₀ hb0, mul_one]
  have hg : b * t * f ∈ extendFromOpen V J A := by
    refine ⟨e ▸ mul_mem htA ha, fun R' hR' hle => ?_⟩
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    rw [mul_assoc]
    exact mul_mem_of_isCoherentIdeal hVr hV hJ hR' (hle hb) (htQ B hBs R' hR'B hR' hle)
  have hu := isUnitIn_mul hbu htu
  have e2 : f = (b * t)⁻¹ * (b * t * f) := by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [e2]
  exact (span R _).smul_mem ⟨_, hu.2.2⟩ (subset_span hg)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal

end ExtensionFromOpenCover

section ExtensionFromOpenCoherent

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [span_eq]

section
variable {V : BirationalSpace k K} {J : IdealSheaf k K}

theorem isCoherentIdeal_extendFromOpen (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) (W : BirationalSpace k K) :
    IsCoherentIdeal W (extendFromOpen V J) := by
  intro A hA _
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_isAffineChart_cover hB hVr hV hA
  obtain ⟨g0, hg0A, hg0ne, hg0Q⟩ := exists_common_multiplier_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ spec B, R' ∈ V → A ≤ R' → t ∈ J R') (fun t => t ≠ 0)
    (fun B t u hu hQ R' hR' hR'V hle => mul_mem_of_isCoherentIdeal hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    one_ne_zero (fun t u => mul_ne_zero) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, ⟨x, hxS, hx0⟩, hS⟩ := hJ B hBc hBV
      obtain ⟨a, ha, b, hb, hb0, hxab⟩ := hA.2.1 x
      have e : a = b * x := by
        rw [hxab, div_eq_mul_inv, mul_comm a b⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
      refine ⟨a, ha, e ▸ mul_ne_zero hb0 hx0, fun R' hR' _ _ => ?_⟩
      rw [hS R' hR', e]
      exact (span R' S).smul_mem ⟨b, le_of_mem_spec hR' (hAB hb)⟩ (subset_span hxS))
  have hg0I : g0 ∈ extendFromOpen V J A := ⟨hg0A, fun R' hR' hle => by
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    exact hg0Q B hBs R' hR'B hR' hle⟩
  obtain ⟨T, hTSubset, hTf, hTspan⟩ :=
    hB.fin_span (hB.chart hA).1 (fun x (hx : x ∈ extendFromOpen V J A) => hx.1)
  refine ⟨insert g0 T, hTf.insert g0, Set.insert_subset_iff.2 ⟨hg0A, fun x hx => (hTSubset hx).1⟩,
    ⟨g0, Set.mem_insert _ _, hg0ne⟩, fun R hR => ?_⟩
  refine extendFromOpen_eq_spanIn hVr hV hJ (le_of_mem_spec hR) (Set.insert_subset_iff.2 ⟨hg0I, hTSubset⟩)
    (extendFromOpen_subset_spanIn_of_mem_spec hB hVr hV hJ hA hR) (fun x hx => ?_)
  have h1 : x ∈ spanIn A T := by
    rw [hTspan]
    exact subset_span hx
  exact span_mono (Set.subset_insert _ _) (spanIn_mono (le_of_mem_spec hR) T h1)

theorem extendFromOpen_eq_of_mem (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R} (hR : R ∈ V) :
    extendFromOpen V J R = J R := by
  ext f
  constructor
  · exact fun hf => hf.2 R hR le_rfl
  · intro hf
    refine ⟨subset_of_isCoherentIdeal hVr hV hJ hR hf, fun R' hR' hle => ?_⟩
    obtain ⟨A, -, hRA, -, S, -, hS⟩ := exists_isAffineChart_eq_spanIn hVr hV hJ hR
    have hR'A := hB.trans hRA ((hVr.gen hV hR).2 ⟨hR', hle⟩)
    rw [hS R hRA] at hf
    rw [hS R' hR'A]
    exact spanIn_mono hle S hf

theorem exists_pow_mem_extendFromOpen (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {W : BirationalSpace k K} {π : IdealSheaf k K}
    (hcos : IsCosupportedIn V J (pullback W π)) {A : Subalgebra k K} (hA : IsAffineChart A) (hAW : spec A ⊆ W) {Sπ : Set K}
    (hSπ : ∀ R ∈ spec A, π R = spanIn R Sπ) {g : K} (hg : g ∈ Sπ) (hgA : g ∈ A) :
    ∃ N : ℕ, g ^ N ∈ extendFromOpen V J A := by
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_isAffineChart_cover hB hVr hV hA
  obtain ⟨t, -, ⟨N, rfl⟩, htQ⟩ := exists_common_multiplier_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ spec B, R' ∈ V → A ≤ R' → t ∈ J R') (fun t => ∃ n : ℕ, t = g ^ n)
    (fun B t u hu hQ R' hR' hR'V hle => mul_mem_of_isCoherentIdeal hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    ⟨0, (pow_zero g).symm⟩ (fun t u ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, by rw [hn, hm, pow_add]⟩) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, -, hS⟩ := hJ B hBc hBV
      have hgB : g ∈ B := hAB hgA
      let c : Ideal B :=
        { carrier := {x | ∃ n : ℕ, (x : K) * g ^ n ∈ spanIn B S}
          add_mem' := fun {a b} ⟨n, hn⟩ ⟨m, hm⟩ => by
            refine ⟨n + m, ?_⟩
            have e : ((a + b : B) : K) * g ^ (n + m) =
                g ^ m * ((a : K) * g ^ n) + g ^ n * ((b : K) * g ^ m) := by
              push_cast; ring
            rw [e]
            exact (span B S).add_mem ((span B S).smul_mem ⟨g ^ m, pow_mem hgB m⟩ hn)
              ((span B S).smul_mem ⟨g ^ n, pow_mem hgB n⟩ hm)
          zero_mem' := ⟨0, by
            show ((0 : B) : K) * g ^ 0 ∈ span B S
            rw [ZeroMemClass.coe_zero, zero_mul]
            exact (span B S).zero_mem⟩
          smul_mem' := fun c x ⟨n, hn⟩ => ⟨n, by
            show ((c * x : B) : K) * g ^ n ∈ span B S
            rw [Subalgebra.coe_mul, mul_assoc]
            exact (span B S).smul_mem c hn⟩ }
      have htop : c = ⊤ := by
        by_contra hne
        obtain ⟨q, hq, hcq⟩ := Ideal.exists_le_maximal c hne
        have hR'' : localizationAt B q ∈ spec B := ⟨q, hq.isPrime, rfl⟩
        have hloc := hB.spec_iff.1 hR''
        obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hB.centre hloc.1 (hAB.trans hloc.2.1)
        have hgp : g ∈ pullback W π (localizationAt B q) :=
          subset_span ⟨R0, hAW hR0, hdom, by rw [hSπ R0 hR0]; exact subset_span hg⟩
        obtain ⟨-, n, hn⟩ := hcos _ (hBV hR'') hgp
        rw [hS _ hR'', spanIn_spanIn] at hn
        obtain ⟨y, hy, hyu, hyn⟩ := (hB.span_loc hloc.2).1 hn
        have hyc : (⟨y, hy⟩ : B) ∈ c := ⟨n, hyn⟩
        exact not_isUnitIn_localizationAt_of_mem hq.isPrime (hcq hyc) hyu
      have h1 : (1 : B) ∈ c := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨n, hn⟩ := h1
      refine ⟨g ^ n, pow_mem hgA n, ⟨n, rfl⟩, fun R' hR' _ _ => ?_⟩
      rw [OneMemClass.coe_one, one_mul] at hn
      rw [hS R' hR']
      exact spanIn_mono (le_of_mem_spec hR') S hn)
  refine ⟨N, pow_mem hgA N, fun R' hR' hle => ?_⟩
  obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
  exact htQ B hBs R' hR'B hR' hle
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal

end ExtensionFromOpenCoherent

section ExtensionFromOpenHomogeneous

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {V : BirationalSpace k K} {J : IdealSheaf k K}

theorem mem_radicalIn_extendFromOpen (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} {Sπ : Set K}
    (hS : Sπ ⊆ R) (hg : ∀ g ∈ Sπ, ∃ N : ℕ, g ^ N ∈ extendFromOpen V J R) :
    ∀ h ∈ spanIn R Sπ, h ∈ radicalIn R (extendFromOpen V J R) := by
  let N : Ideal R :=
    { carrier := {x | (x : K) ∈ extendFromOpen V J R}
      add_mem' := fun {a b} ha hb => add_mem_extendFromOpen hVr hV hJ ha hb
      zero_mem' := zero_mem_extendFromOpen hVr hV hJ R
      smul_mem' := fun c x hx => by
        show ((c * x : R) : K) ∈ extendFromOpen V J R
        rw [Subalgebra.coe_mul]; exact mul_mem_extendFromOpen hVr hV hJ c.2 hx }
  have claim : ∀ h ∈ span R Sπ, ∃ hh : h ∈ R, (⟨h, hh⟩ : R) ∈ N.radical := by
    intro h hh
    induction hh using span_induction with
    | mem x hx =>
      obtain ⟨n, hn⟩ := hg x hx
      refine ⟨hS hx, n, ?_⟩
      show ((⟨x, hS hx⟩ ^ n : R) : K) ∈ extendFromOpen V J R
      rw [SubmonoidClass.coe_pow]; exact hn
    | zero => exact ⟨zero_mem _, N.radical.zero_mem⟩
    | add x y _ _ a b =>
      obtain ⟨hx, ax⟩ := a
      obtain ⟨hy, ay⟩ := b
      exact ⟨add_mem hx hy, N.radical.add_mem ax ay⟩
    | smul r x _ a =>
      obtain ⟨hx, ax⟩ := a
      exact ⟨mul_mem r.2 hx, N.radical.mul_mem_left r ax⟩
  intro h hh
  obtain ⟨hhR, n, hn⟩ := claim h hh
  refine ⟨hhR, n, subset_span ?_⟩
  have : ((⟨h, hhR⟩ ^ n : R) : K) ∈ extendFromOpen V J R := hn
  rwa [SubmonoidClass.coe_pow] at this

theorem isCosupportedIn_extendFromOpen (hB : SubalgebraSpecProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) {W : BirationalSpace k K} {π : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hπ : IsCoherentIdeal W π) (hcos : IsCosupportedIn V J (pullback W π)) : IsCosupportedIn W (extendFromOpen V J) π := by
  intro R hR h hh
  obtain ⟨A, hA, hRA, hAW⟩ := hVr.pt hW hR
  obtain ⟨Sπ, -, hSA, -, hSπ⟩ := hπ A hA hAW
  rw [hSπ R hRA] at hh
  refine mem_radicalIn_extendFromOpen hVr hV hJ (fun x hx => le_of_mem_spec hRA (hSA hx)) (fun g hg => ?_) h hh
  obtain ⟨N, hN⟩ := exists_pow_mem_extendFromOpen hB hVr hV hJ hcos hA hAW hSπ hg (hSA hg)
  exact ⟨N, extendFromOpen_mono (le_of_mem_spec hRA) hN⟩

theorem isHomogeneousIdeal_extendFromOpen (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hVr : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J) (W : BirationalSpace k K)
    {j} {G : TorusGrading k K j} (hGV : G.IsCoveredByGradedCharts V) (hGJ : G.IsHomogeneousIdeal V J) : G.IsHomogeneousIdeal W (extendFromOpen V J) := by
  intro A hA hGA _
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_isGradedSubalgebra_cover hB hVr hV hGV hA hGA
  refine ⟨{f | f ∈ extendFromOpen V J A ∧ IsHomogeneous G f}, fun f hf => hf.1.1, fun f hf => hf.2, fun R hR =>
    extendFromOpen_eq_spanIn hVr hV hJ (le_of_mem_spec hR) (fun f hf => hf.1) (extendFromOpen_subset_spanIn_of_mem_spec hB hVr hV hJ hA hR) (fun f hf => ?_)⟩
  obtain ⟨t, c, hc, hfe⟩ := hG.decomp hGA hf.1
  have hcl : ∀ l ∈ t, c l ∈ extendFromOpen V J A := by
    intro l hl
    refine ⟨(hc l).2, fun R' hR' hle => ?_⟩
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    obtain ⟨hBc, hGB, hAB, hBV⟩ := hsB B hBs
    obtain ⟨S, -, hShom, hS⟩ := hGJ B hBc hGB hBV
    have hsum : (∑ l ∈ t, c l) ∈ spanIn B S := hB.span_local.2 fun R'' hR'' => by
      rw [← hS R'' hR'', ← hfe]
      exact hf.2 R'' (hBV hR'') (hAB.trans (le_of_mem_spec hR''))
    have := hG.comp t c hGB hShom (fun l => (hc l).1) hsum l hl
    rw [hS R' hR'B]; exact spanIn_mono (le_of_mem_spec hR'B) S this
  rw [hfe]
  exact (span R _).sum_mem fun l hl => subset_span ⟨hcl l hl, l, (hc l).1⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal

end ExtensionFromOpenHomogeneous

section ClosureExtension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal
universe u
variable (k : Type u) [Field k]

theorem closureExtensionOfIdeal_of_gradedSubalgebraProperties (hB : SubalgebraSpecProperties k) (hG : GradedSubalgebraProperties k) (hVr : VarietyProperties k) : ClosureExtensionOfIdeal k := by
  intro K _ _ V W J hW hV hJ
  refine ⟨isCoherentIdeal_extendFromOpen hB hVr hV hJ W, ?_, ?_, ?_⟩
  · intro R hR
    exact extendFromOpen_eq_of_mem hB hVr hV hJ hR
  · intro π hπ hcos
    exact isCosupportedIn_extendFromOpen hB hVr hV hJ hW hπ hcos
  · intros
    first
      | (apply isHomogeneousIdeal_extendFromOpen hB hG hVr hV hJ W <;> assumption)
      | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ClosureExtensionOfIdeal.isHomogeneousIdeal_extendFromOpen hB hG hVr hV hJ W ‹_› ‹_›
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end ClosureExtension
