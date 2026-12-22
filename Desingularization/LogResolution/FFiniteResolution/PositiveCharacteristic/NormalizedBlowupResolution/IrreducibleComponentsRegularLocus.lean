module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.ReducedResolutionConditions

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
universe u
namespace IrreducibleComponents

variable {X : Scheme.{u}}

theorem eq_of_mem_irreducibleComponents_of_isRegularLocalRing {C D : Set X} (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (x : X) (hxC : x ∈ C) (hxD : x ∈ D) (hr : IsRegularLocalRing (X.presheaf.stalk x)) : C = D := by
  have : IsDomain (X.presheaf.stalk x) := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hS : IsIrreducible {y : X | y ⤳ x} := by
    rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.fromSpecStalk x).continuous.continuousOn
  have key : ∀ {E : Set X}, E ∈ irreducibleComponents X → x ∈ E → E = closure {y : X | y ⤳ x} := by
    intro E hE hxE
    have hEc : IsClosed E := isClosed_of_mem_irreducibleComponents E hE
    have hEi : IsIrreducible E := hE.1
    have hgen := IsIrreducible.closure_genericPoint hEi hEc
    have h1 : E ⊆ closure {y : X | y ⤳ x} := by
      have hη : hEi.genericPoint ⤳ x := by
        rw [specializes_iff_mem_closure, hgen]; exact hxE
      rw [← hgen]
      exact closure_mono (Set.singleton_subset_iff.mpr hη)
    exact le_antisymm h1 (hE.2 hS.closure h1)
  rw [key hC hxC, key hD hxD]

end IrreducibleComponents

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution

end
