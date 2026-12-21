import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction

section CompletionDescentProperties

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

noncomputable abbrev specMap (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

end CompletionDescentProperties

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem comap_maximalIdeal_localCompletion :
    (maximalIdeal (LocalCompletion A)).comap (algebraMap A (LocalCompletion A)) = maximalIdeal A := by
  refine (IsLocalRing.eq_maximalIdeal ?_)
  rw [AdicCompletion.maximalIdeal_eq_map]
  have hle : maximalIdeal A ≤ ((maximalIdeal A).map (algebraMap A (LocalCompletion A))).comap
      (algebraMap A (LocalCompletion A)) := Ideal.le_comap_map
  have hne : ((maximalIdeal A).map (algebraMap A (LocalCompletion A))).comap (algebraMap A (LocalCompletion A)) ≠ ⊤ := by
    rw [← AdicCompletion.maximalIdeal_eq_map]
    exact (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
  exact ((maximalIdeal.isMaximal A).eq_of_le hne hle) ▸ maximalIdeal.isMaximal A

instance instIsLocalHomAlgebraMapCompletion : IsLocalHom (algebraMap A (LocalCompletion A)) :=
  ((IsLocalRing.local_hom_TFAE (algebraMap A (LocalCompletion A))).out 0 4).mpr comap_maximalIdeal_localCompletion

theorem faithfullyFlat_localCompletion [Module.Flat A (LocalCompletion A)] : Module.FaithfullyFlat A (LocalCompletion A) :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

instance instFlatSpecMapCompletion [Module.Flat A (LocalCompletion A)] : Flat (specMap A (LocalCompletion A)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact (RingHom.flat_algebraMap_iff).mpr inferInstance

instance instSurjectiveSpecMapCompletion [Module.Flat A (LocalCompletion A)] : Surjective (specMap A (LocalCompletion A)) := by
  have := faithfullyFlat_localCompletion (A := A)
  exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := LocalCompletion A)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
