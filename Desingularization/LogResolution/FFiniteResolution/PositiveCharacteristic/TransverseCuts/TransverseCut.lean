module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.BoundaryComponentIdeals
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.NonnegOrthant
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section

section ClosureIdealStability

section StrataClosureIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_ideal_span_of_mem_spanIn {O : Subalgebra k K} {T : Set O} {y : O} (h : (y : K) ∈ spanIn O (Subtype.val '' T)) :
    y ∈ Ideal.span T := by
  have key : ∀ x ∈ Submodule.span O (Subtype.val '' T), ∃ hx : x ∈ O, (⟨x, hx⟩ : O) ∈ Ideal.span T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨t.2, Ideal.subset_span ht⟩
    | zero => exact ⟨O.zero_mem, (Ideal.span T).zero_mem⟩
    | add x x' _ _ h1 h2 =>
      obtain ⟨hx, h1⟩ := h1
      obtain ⟨hx', h2⟩ := h2
      exact ⟨O.add_mem hx hx', Ideal.add_mem _ h1 h2⟩
    | smul a x _ h1 =>
      obtain ⟨hx, h1⟩ := h1
      exact ⟨O.mul_mem a.2 hx, Ideal.mul_mem_left _ a h1⟩
  obtain ⟨_, h'⟩ := key _ h
  exact h'

def strataClosureIdeal (O : Subalgebra k K) (S : Finset (Subalgebra k K)) : Ideal O :=
  Ideal.span {a : O | ∃ ζ ∈ S, (a : K) ∈ nonUnitsIn ζ}

section
variable {k : Type u} [Field k]

theorem exists_eq_localizationAt_minimalPrimes_strataClosureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K}
    (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : IsStratumGenericPoint A φ ξ r) {O : Subalgebra k A.K} (hξO : ξ ∈ spec O) :
    ∃ S : Finset (Subalgebra k A.K), (∀ ζ ∈ S, IsStratumGenericPoint A φ ζ 1) ∧ ∃ p ∈ (strataClosureIdeal O S).minimalPrimes, ξ = localizationAt O p := by
  classical
  obtain ⟨hξX, h1, C, hsnc, hc, hr⟩ := hξ
  obtain ⟨Z, hZ, hcl, -, hZ1⟩ := exists_rank_one_strata_of_isSimpleNormalCrossings hB hV hI hS A hφ hsncφ hξX h1 C hsnc
  have hE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hOξ : O ≤ ξ := (hB.spec_iff.1 hξO).2.1
  have hξZ : ∀ i, ξ ≤ Z i := fun i => (hB.spec_iff.1 (hZ i)).2.1
  have heZ : ∀ i, (C.e i : A.K) ∈ nonUnitsIn (Z i) := fun i => by
    have : (C.e i : A.K) ∈ closureIdeal (Z i) ξ := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hξZ i)).1 this).2
  obtain ⟨p, hp, hpmem, hξeq, -⟩ := hB.atPrime hOξ hξO
  refine ⟨Finset.univ.image Z, fun ζ hζ => ?_, p, ⟨⟨hp, ?_⟩, ?_⟩, hξeq⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζ
    exact hZ1 i
  · refine Ideal.span_le.2 ?_
    rintro a ⟨ζ, hζS, hn⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζS
    exact (hpmem a).2 (mem_nonUnitsIn_of_le (hξZ i) (hOξ a.2) hn).2
  · rintro q ⟨hq, hIq⟩ hqp a ha
    have ha' : (a : A.K) ∈ nonUnitsIn ξ := ⟨hOξ a.2, (hpmem a).1 ha⟩
    rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hE hsnc hc] at ha'
    have hsub : Submodule.span ξ (Set.range fun i => (C.e i : A.K)) ≤
        Submodule.span ξ (Subtype.val '' {a : O | ∃ ζ ∈ Finset.univ.image Z, (a : A.K) ∈ nonUnitsIn ζ}) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact mem_spanIn_of_mem_nonUnitsIn hB hξO (hξZ i) (fun x hx hn => mem_spanIn_of_mem (show x ∈ Subtype.val '' {a : O | ∃ ζ ∈ Finset.univ.image Z, (a : A.K) ∈ nonUnitsIn ζ} from
        ⟨⟨x, hx⟩, ⟨Z i, Finset.mem_image_of_mem Z (Finset.mem_univ i), hn⟩, rfl⟩)) (baseUnits_mem hS C hE hsnc i) (heZ i)
    obtain ⟨b, hbO, hbu, hb⟩ := (hB.span_loc (hB.spec_iff.1 hξO).2).1 (hsub ha')
    have hmem : ((⟨b, hbO⟩ : O) * a) ∈ strataClosureIdeal O (Finset.univ.image Z) := mem_ideal_span_of_mem_spanIn hb
    rcases hq.mem_or_mem (hIq hmem) with h | h
    · exact absurd ((hpmem _).1 (hqp h)) (not_not.2 hbu)
    · exact h

theorem finite_isStratumGenericPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hK : KrullProperty k) (A : LocalizedFrame k)
    {φ : IdealSheaf k A.K} (hφ : IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R) :
    {ξ | ∃ r, IsStratumGenericPoint A φ ξ r}.Finite := by
  classical
  set T := (finite_isStratumGenericPoint_one hB hV hI hS hK A φ).toFinset
  obtain ⟨⟨s, hs, -, hsc, hXs⟩, -⟩ := A.F.var
  refine Set.Finite.subset (Set.Finite.biUnion hs fun O hO => Set.Finite.biUnion T.powerset.finite_toSet
    fun S _ => by
      have := (hB.chart (hsc O hO)).1
      exact (Ideal.finite_minimalPrimes_of_isNoetherianRing O (strataClosureIdeal O S)).image (fun p => localizationAt O p)) ?_
  rintro ξ ⟨r, hξ⟩
  have hξX' : ξ ∈ A.F.X := hξ.1
  rw [hXs] at hξX'
  obtain ⟨O, hO, hξO⟩ := Set.mem_iUnion₂.1 hξX'
  obtain ⟨S, hS1, p, hp, hξeq⟩ := exists_eq_localizationAt_minimalPrimes_strataClosureIdeal hB hV hI hS A hφ hsncφ hξ hξO
  refine Set.mem_biUnion hO (Set.mem_biUnion ?_ ⟨p, hp, hξeq.symm⟩)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun ζ hζ => (Set.Finite.mem_toFinset _).2 (hS1 ζ hζ))
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end StrataClosureIdeal

section StrataFiniteness

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

universe u

theorem strataFiniteness_of_strictlyStableIdealProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hK : KrullProperty k) (hS : RegularParameterProperties k) (hSt : StrictlyStableIdealProperties k) : StrataFiniteness k := by
  intro A φ hφ hsncφ
  have hφI : IsCoherentIdeal A.space φ := hφ.1.1
  refine ⟨exists_isBoundaryComponentIdeals hB hV hI hS hK hSt A φ hφ hsncφ, finite_isStratumGenericPoint hB hV hI hS hK A hφI hsncφ, ?_, ?_⟩
  · intro ξ r r' h h'
    exact rank_eq_of_isStratumGenericPoint hB hV hS A h h'
  · intro R hR h1 C hsnc
    exact exists_isStratumGenericPoint_numMonomials hB hV hI hS A hφI hsncφ hR h1 C hsnc

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StrataFiniteness

section BaseUnitsEquiv

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem exists_equiv_baseUnits_of_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (C : LogCoordinates R (A.F.π R)) (hsnc : IsSimpleNormalCrossings C) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space)
    (C2 : LogCoordinates ξ (A.F.π ξ)) (hsnc2 : IsSimpleNormalCrossings C2) (hc2 : C2.c = 0) (hRξ : R ≤ ξ) (s : Finset (Fin C.r))
    (hs : ∀ i, i ∈ s ↔ (C.e i : A.K) ∈ nonUnitsIn ξ) :
    ∃ f : Fin C2.r ≃ {i // i ∈ s},
      (∀ j, spanIn ξ {(C2.e j : A.K)} = spanIn ξ {(C.e (f j).1 : A.K)}) ∧
      closureIdeal ξ R = spanIn R ((fun i => (C.e i : A.K)) '' (s : Set (Fin C.r))) := by
  classical
  have hξR : ξ ∈ spec R := (hV.gen A.F.var hR).2 ⟨hξX, hRξ⟩
  have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.1 hξR).1
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hgn : ∀ i : {i // i ∈ s}, (C.e i.1 : A.K) ∈ nonUnitsIn ξ := fun i => (hs i.1).1 i.2
  obtain ⟨Z, hc1, -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C hRE hsnc hB hξR (fun i : {i // i ∈ s} => i.1) Subtype.val_injective hgn
  obtain ⟨Z2, hc2', -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have he2 : ∀ j, (C2.e j : A.K) ∈ ξ := fun j => ((hS.mem C2 hξE hsnc2).1 j).1
  have he : ∀ i, (C.e i : A.K) ∈ R := baseUnits_mem hS C hRE hsnc
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C.e i : A.K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C2.e j : A.K)) ∈ nonUnitsIn ζ) := by
    intro ζ hζ hξζ
    rw [prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hR hξR C hsnc hζ hξζ, prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX (hB.self hξl) C2 hsnc2 hζ hξζ]
  have h1 : ∀ j, ∃ i : {i // i ∈ s}, (C.e i.1 : A.K) ∈ nonUnitsIn (Z2 j) := by
    intro j
    have hp2 := prod_mem_nonUnitsIn (fun j' => (C2.e j' : A.K)) (fun j' => hc2'.le j (he2 j')) j (hc2'.non j)
    have hp1 := (hbnd _ (hc2'.loc j) (hc2'.le j)).2 hp2
    obtain ⟨i, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem _ (fun i => hc2'.le j (hRξ (he i))) hp1
    exact ⟨⟨i, (hs i).2 (mem_nonUnitsIn_of_le (hc2'.le j) (hRξ (he i)) hi)⟩, hi⟩
  have h2 : ∀ i : {i // i ∈ s}, ∃ j, (C2.e j : A.K) ∈ nonUnitsIn (Z i) := by
    intro i
    have hp1 := prod_mem_nonUnitsIn (fun i' => (C.e i' : A.K)) (fun i' => hc1.le i (hRξ (he i'))) i.1 (hc1.non i)
    have hp2 := (hbnd _ (hc1.loc i) (hc1.le i)).1 hp1
    exact exists_mem_nonUnitsIn_of_prod_mem _ (fun j => hc1.le i (he2 j)) hp2
  obtain ⟨f, hf⟩ := exists_equiv_spanIn_singleton_eq hB hc1 hc2' h1 h2
  refine ⟨f, hf, ?_⟩
  obtain ⟨ξs, hξs, hcls, -, -⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C hRE hsnc s
  have hRs : R ≤ ξs := (hB.spec_iff.1 hξs).2.1
  have hsl : IsLocalSubalgebra ξs := (hB.spec_iff.1 hξs).1
  have hle : ξ ≤ ξs := le_of_forall_mem_nonUnitsIn hB hξR hξs fun x hx hn => by
    have : x ∈ closureIdeal ξs R := (mem_closureIdeal_iff hRs).2 ⟨hx, hn⟩
    rw [hcls] at this
    refine spanIn_subset_nonUnitsIn hB hξl ?_ (spanIn_mono hRξ this)
    rintro _ ⟨i, hi, rfl⟩; exact (hs i).1 hi
  have hes : ∀ i ∈ s, (C.e i : A.K) ∈ nonUnitsIn ξs := fun i hi => by
    have : (C.e i : A.K) ∈ closureIdeal ξs R := by rw [hcls]; exact mem_spanIn_of_mem ⟨i, hi, rfl⟩
    exact ((mem_closureIdeal_iff hRs).1 this).2
  have hdom : Dominates ξs ξ := by
    refine ⟨hle, ?_⟩
    rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C2 hξE hsnc2 hc2]
    refine (spanIn_subset_nonUnitsIn_iff hB hsl hle).2 ?_
    rintro _ ⟨j, rfl⟩
    have : (C2.e j : A.K) ∈ spanIn ξ {(C.e (f j).1 : A.K)} := by rw [← hf j]; exact mem_spanIn_of_mem rfl
    exact mem_nonUnitsIn_of_mem_spanIn hB hsl hle this (hes _ (f j).2)
  have := eq_of_mem_spec_of_dominates hB hξl (hB.mid hξs hRξ hle) hdom
  rw [← this]; exact hcls
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end BaseUnitsEquiv

section StratumLogCoordinates

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x x' _ _ h1 h2 => exact R.add_mem h1 h2
  | smul a x _ h1 => exact R.mul_mem a.2 h1

theorem closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = nonUnitsIn ξ := by
  ext f; rw [mem_closureIdeal_iff le_rfl]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

section
variable {k : Type u} [Field k]

theorem exists_logCoordinates_of_isStratumGenericPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} {N : ℕ}
    {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) {ξ : Subalgebra k A.K} {r : ℕ} (hξ : IsStratumGenericPoint A φ ξ r) :
    ∃ (C : LogCoordinates ξ (A.F.π ξ)) (β : Fin C.r ↪ Fin N), IsSimpleNormalCrossings C ∧ C.c = 0 ∧ C.r = r ∧
      (∀ i, E (β i) ξ = spanIn ξ {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range β → (1 : A.K) ∈ E l ξ := by
  obtain ⟨hξX, h1, C', hsnc', hc', hr'⟩ := hξ
  obtain ⟨C, β, hsnc, hE, hE1⟩ := hP.loc ξ hξX h1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  have hξs : ξ ∈ spec ξ := hB.self hξl
  have hcl : closureIdeal ξ ξ = spanIn ξ ((fun i => (C'.e i : A.K)) '' ((Finset.univ : Finset (Fin C'.r)) : Set (Fin C'.r))) := by
    rw [closureIdeal_self, nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C' hξE hsnc' hc', Finset.coe_univ, Set.image_univ]
  have htr : ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
      Algebra.trdeg k A.K = ((Finset.univ : Finset (Fin C'.r)).card : ℕ) + Algebra.trdeg k K' := by
    intro K' _ _ ρ hρ
    have := trdeg_eq_numMonomials_add_numFreeParams_add_trdeg hS C' hξE hsnc' hB K' ρ hρ
    rw [hc', Nat.add_zero] at this
    simpa using this
  have hbnd : ∀ ζ, IsLocalSubalgebra ζ → ξ ≤ ζ → ((∏ i, (C'.e i : A.K)) ∈ nonUnitsIn ζ ↔ (∏ j, (C.e j : A.K)) ∈ nonUnitsIn ζ) := by
    intro ζ hζ hξζ
    rw [prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX hξs C' hsnc' hζ hξζ, prod_baseUnits_mem_nonUnitsIn_iff_boundaryIdeal_subset hB hV hI hS A hξX hξs C hsnc hζ hξζ]
  obtain ⟨hr, hc⟩ := numMonomials_eq_card_and_numFreeParams_eq_zero hB hS C' hξE hsnc' Finset.univ hξs hcl (fun i hi => absurd (Finset.mem_univ i) hi)
    htr C hsnc hbnd
  refine ⟨C, β, hsnc, hc, by rw [hr, Finset.card_univ, Fintype.card_fin, hr'], hE, hE1⟩

theorem ne_top_of_logCoordinates (hS : RegularParameterProperties k) (hV : VarietyProperties k) (A : LocalizedFrame k) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space)
    (C : LogCoordinates ξ (A.F.π ξ)) (hsnc : IsSimpleNormalCrossings C) (i : Fin C.r) : ξ ≠ ⊤ := by
  rintro rfl
  have := (hS.mem C (isEssentiallyFiniteType_of_mem_space hV A hξX) hsnc).1 i
  exact this.2 ⟨trivial, Units.ne_zero _, trivial⟩

theorem baseUnits_mem_monomials (hS : RegularParameterProperties k) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (C : LogCoordinates R (π R)) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C) (hπR : π R ⊆ R) (i : Fin C.r) :
    (C.e i : K) ∈ monomials π R := by
  classical
  refine ⟨baseUnits_mem hS C hR hsnc i, Units.ne_zero _, fun t ht => ?_⟩
  have : t ∈ radicalIn R (π R) := ⟨hπR ht, 1, by rw [pow_one]; exact mem_spanIn_of_mem ht⟩
  rw [(hS.mem C hR hsnc).2.2.2.2] at this
  obtain ⟨htR, n, hn⟩ := this
  refine ⟨htR, n, spanIn_singleton_subset ?_ hn⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (C.e j : K)) (Finset.mem_univ i), mul_comm]
  exact mem_spanIn_singleton.2 ⟨_, Subalgebra.prod_mem _ fun j _ => baseUnits_mem hS C hR hsnc j, rfl⟩

theorem isMonomialIdeal_closureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {ξ : Subalgebra k A.K}
    (hξX : ξ ∈ A.space) (C2 : LogCoordinates ξ (A.F.π ξ)) (hsnc2 : IsSimpleNormalCrossings C2) (hc2 : C2.c = 0) {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (hsR : IsSimpleNormalCrossingsAt A.F.π R) : IsMonomialIdeal A.F.π (closureIdeal ξ) R := by
  classical
  obtain ⟨C, hsnc⟩ := hsR
  have hπR := subset_of_isCoherentIdeal hV hI A A.F.idl hR
  unfold IsMonomialIdeal
  by_cases hRξ : R ≤ ξ
  · obtain ⟨-, -, hcl⟩ := exists_equiv_baseUnits_of_le hB hV hI hS A hR C hsnc hξX C2 hsnc2 hc2 hRξ
      (Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ)) (fun i => by simp)
    rw [hcl]
    apply Set.Subset.antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨mem_spanIn_of_mem ⟨i, hi, rfl⟩, baseUnits_mem_monomials hS C (isEssentiallyFiniteType_of_mem_space hV A hR) hsnc hπR i⟩
    · intro x hx
      have : Submodule.span R (spanIn R ((fun i => (C.e i : A.K)) ''
          ((Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ) : Finset (Fin C.r)) : Set (Fin C.r))) ∩
          monomials A.F.π R) ≤ _ := Submodule.span_le.2 (fun y hy => hy.1)
      exact this hx
  · have hcl : closureIdeal ξ R = (R : Set A.K) := by
      ext x; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hRξ⟩⟩
    rw [hcl]
    apply Set.Subset.antisymm
    · intro x hx
      have h1 : (1 : A.K) ∈ (R : Set A.K) ∩ monomials A.F.π R :=
        ⟨R.one_mem, R.one_mem, one_ne_zero, fun t ht => ⟨hπR ht, 1, by
          rw [pow_one]; exact mem_spanIn_singleton.2 ⟨t, hπR ht, (mul_one t).symm⟩⟩⟩
      have := mul_mem_spanIn hx (mem_spanIn_of_mem (R := R) h1)
      rwa [mul_one] at this
    · exact spanIn_subset fun y hy => hy.1
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end StratumLogCoordinates

section ClosureIdealStability

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k]

theorem isStrictlyStable_and_isStable_closureIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (hSt : StrictlyStableIdealProperties k) (A : LocalizedFrame k)
    {φ : IdealSheaf k A.K} {N : ℕ} {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : IsStratumGenericPoint A φ ξ r) (hr : 0 < r) : IsStrictlyStable A.c (closureIdeal ξ) ∧ A.IsStable (closureIdeal ξ) := by
  obtain ⟨C, β, hsnc, hc, hCr, hE, -⟩ := exists_logCoordinates_of_isStratumGenericPoint hB hV hI hS A hP hξ
  have hξX := hξ.1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  obtain ⟨-, s2, -, -, -, s6, -, s8, s9, -⟩ := hSt A
  have hJs : IsStrictlyStable A.c (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i)))) :=
    s6 C.r _ (fun i => (s2 _ (hP.st (β i))).2.2)
  have heN : ∀ i, (C.e i : A.K) ∈ nonUnitsIn ξ := (hS.mem C hξE hsnc).1
  have hU : (⋃ i, radicalIdeal (E (β i)) ξ) ⊆ nonUnitsIn ξ := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hxξ, n, hn⟩ := hi
    rw [hE i] at hn
    exact mem_nonUnitsIn_of_pow_mem hxξ (spanIn_subset_nonUnitsIn hB hξl (spanIn_subset_nonUnitsIn hB hξl (by rintro _ rfl; exact heN i)) hn)
  have hJξ : sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ ⊆ nonUnitsIn ξ := spanIn_subset_nonUnitsIn hB hξl hU
  have hrad : radicalIn ξ (sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ) = nonUnitsIn ξ := by
    ext x; constructor
    · rintro ⟨hx, n, hn⟩; exact mem_nonUnitsIn_of_pow_mem hx (spanIn_subset_nonUnitsIn hB hξl hJξ hn)
    · intro hx
      have hxξ := hx.1
      rw [nonUnitsIn_eq_spanIn_baseUnits_of_numFreeParams_eq_zero hS C hξE hsnc hc] at hx
      have hxs : x ∈ sumIdeal (fun i : Fin C.r => radicalIdeal (E (β i))) ξ := by
        refine (Submodule.span_mono ?_ : Submodule.span ξ _ ≤ Submodule.span ξ _) hx
        rintro _ ⟨i, rfl⟩
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        show (C.e i : A.K) ∈ radicalIn ξ (E (β i) ξ)
        rw [hE i]; exact ⟨(heN i).1, 1, by rw [pow_one]; exact mem_spanIn_of_mem (mem_spanIn_of_mem rfl)⟩
      exact ⟨hxξ, 1, by rw [pow_one]; exact mem_spanIn_of_mem hxs⟩
  have hsst := s8 ξ hξX _ hJs (fun x hx => (hJξ hx).1) hrad
  refine ⟨hsst, s9 ξ hξX hsst fun h1 => ?_⟩
  exact (boundaryIdeal_subset_nonUnitsIn hB hV hI hS A hξX C hsnc ⟨0, by omega⟩ h1).2 (isUnitIn_one ξ)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness

end ClosureIdealStability

end ClosureIdealStability

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) (T : Set K) : spanIn ξ (spanIn R T) = spanIn ξ T := by
  apply Set.Subset.antisymm
  · exact (Submodule.span_le.2 (spanIn_mono h) : Submodule.span ξ (spanIn R T) ≤ Submodule.span ξ T)
  · exact (Submodule.span_mono (fun x hx => mem_spanIn_of_mem hx) : Submodule.span ξ T ≤ Submodule.span ξ (spanIn R T))

section
variable {k : Type u} [Field k]

open Classical in
theorem exists_transverseCutWithBoundaryIdeals (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hS : RegularParameterProperties k) (A : LocalizedFrame k) {φ : IdealSheaf k A.K} {N : ℕ}
    {E : Fin N → IdealSheaf k A.K} (hP : IsBoundaryComponentIdeals A φ E) {ξ : Subalgebra k A.K} {r : ℕ} (hξ : IsStratumGenericPoint A φ ξ r) :
    ∃ α : Fin r → Fin N, ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R →
      (∀ ξ' r', r < r' → IsStratumGenericPoint A φ ξ' r' → ¬ R ≤ ξ') → TransverseCutWithBoundaryIdeals A.F.π ξ R (fun i => E (α i)) 0 := by
  obtain ⟨C2, β, hsnc2, hc2, hCr, hE, hE1⟩ := exists_logCoordinates_of_isStratumGenericPoint hB hV hI hS A hP hξ
  refine ⟨fun i => β (Fin.cast hCr.symm i), fun R hR hRξ h1 hdeep => ?_⟩
  have hξX := hξ.1
  have hξE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hξl := isLocalSubalgebra_of_isEssentiallyFiniteType hB hξE
  have hξR : ξ ∈ spec R := (hV.gen A.F.var hR).2 ⟨hξX, hRξ⟩
  have hφ : IsCoherentIdeal A.space φ := hP.phi.1.1
  have hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → IsSimpleNormalCrossingsAt A.F.π R := fun R hR h1 => by
    obtain ⟨C, -, hs, -⟩ := hP.loc R hR h1; exact ⟨C, hs⟩
  obtain ⟨C, γ, hsnc, hEγ, -⟩ := hP.loc R hR h1
  have hRE := isEssentiallyFiniteType_of_mem_space hV A hR
  obtain ⟨f, hf, hcl⟩ := exists_equiv_baseUnits_of_le hB hV hI hS A hR C hsnc hξX C2 hsnc2 hc2 hRξ
    (Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ)) (fun i => by simp)
  have hscard : (Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ)).card = r := by
    have := Fintype.card_congr f; rw [Fintype.card_fin, Fintype.card_coe] at this; omega
  have hsall : ∀ i, (C.e i : A.K) ∈ nonUnitsIn ξ := by
    intro i
    by_contra hi
    have his : i ∉ Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ) := fun h => hi (Finset.mem_filter.1 h).2
    obtain ⟨ξp, hξp, hclp, hup, htrp⟩ := exists_mem_spec_closureIdeal_eq_spanIn hS C hRE hsnc (insert i (Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ)))
    have hst := isStratumGenericPoint_of_closureIdeal_eq_spanIn hB hV hI hS A hφ hsncφ hR h1 C hsnc _ hξp hclp hup htrp
    rw [Finset.card_insert_of_notMem his, hscard] at hst
    exact hdeep ξp (r + 1) (Nat.lt_succ_self r) hst (hB.spec_iff.1 hξp).2.1
  have hsu : Finset.univ.filter (fun i => (C.e i : A.K) ∈ nonUnitsIn ξ) = Finset.univ := Finset.filter_true_of_mem fun i _ => hsall i
  let σ : Fin C2.r ≃ Fin C.r := f.trans (Equiv.subtypeUnivEquiv fun i => Finset.mem_filter.2 ⟨Finset.mem_univ i, hsall i⟩)
  have hσ : ∀ j, σ j = (f j).1 := fun j => rfl
  have hrr : C2.r = C.r := by simpa using Fintype.card_congr σ
  obtain ⟨Z2, hc2', -⟩ := exists_components_of_baseUnits_mem_nonUnitsIn hS C2 hξE hsnc2 hB (hB.self hξl) id Function.injective_id
    (fun j => (hS.mem C2 hξE hsnc2).1 j)
  have hβγ : ∀ j, β j = γ (σ j) := by
    intro j
    have hEξ : E (γ (σ j)) ξ = spanIn ξ {(C.e (σ j) : A.K)} := by
      rw [eq_spanIn_of_mem_spec hB hV hI A (hP.st _).1.1 hR hξR, hEγ, spanIn_spanIn_of_le (hB.spec_iff.1 hξR).2.1]
    have hnot1 : (1 : A.K) ∉ E (γ (σ j)) ξ := by
      rw [hEξ]; intro h
      exact (spanIn_subset_nonUnitsIn hB hξl (by rintro _ rfl; exact hsall _) h).2 (isUnitIn_one ξ)
    obtain ⟨j', hj'⟩ : γ (σ j) ∈ Set.range β := by
      by_contra h; exact hnot1 (hE1 _ h)
    have hsp : spanIn ξ {(C2.e j' : A.K)} = spanIn ξ {(C2.e j : A.K)} := by
      rw [← hE j', hj', hEξ, hσ, ← hf j]
    by_contra hne
    have hjj : j' ≠ j := fun h => hne (by subst h; exact hj')
    have : (C2.e j : A.K) ∈ spanIn ξ {(C2.e j' : A.K)} := by rw [hsp]; exact mem_spanIn_of_mem rfl
    exact (mem_nonUnitsIn_of_mem_spanIn hB (hc2'.loc j') (hc2'.le j') this (hc2'.non j')).2 (hc2'.unit j' j hjj.symm)
  have hmem := hS.mem C hRE hsnc
  have hrange : Set.range (fun j => (C.e (σ j) : A.K)) = Set.range (fun i => (C.e i : A.K)) :=
    σ.surjective.range_comp (fun i => (C.e i : A.K))
  obtain ⟨C', hsnc', h1', h2', he', -⟩ := exists_logCoordinates_isSimpleNormalCrossings (R := R) (πR := A.F.π R) (fun j => C.e (σ j)) C.y C.W
    (by rw [hmem.2.2.2.1, hrange]) C.res (by rw [hrr]; exact C.dim)
    (by rw [hmem.2.2.2.2]; congr 2; exact (Equiv.prod_comp σ (fun i => (C.e i : A.K))).symm)
  have hrC : r = C'.r := (h1'.trans hCr).symm
  refine ⟨C', (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin C'.c), hrC, hsnc', ?_, fun i => ?_⟩
  · rw [hcl, hsu, Finset.coe_univ, Set.image_univ]
    have hy : Set.range (fun l : Fin 0 => C'.y ((Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin C'.c) l)) = ∅ :=
      Set.range_eq_empty _
    rw [hy, Set.union_empty]
    congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast h1'.symm (σ.symm i), by show (C'.e _ : A.K) = _; rw [he']; simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ (Fin.cast h1' i), (he' i).symm⟩
  · show E (β (Fin.cast hCr.symm i)) R = _
    rw [hβγ, hEγ, he']
    congr 3
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrataFiniteness
