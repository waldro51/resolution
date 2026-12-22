module

public import Desingularization.LogResolution.SimpleNormalCrossings.StrictLogResolution

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels
open Desingularization.LogResolution.LocallyPrincipalBlowup

universe u

/-- An open chart on the source that maps isomorphically onto an open of the
target detects a stalk isomorphism for the original morphism. -/
theorem isIso_stalkMap_of_open_comp {U Y X : Scheme.{u}} (g : U ⟶ Y) (π : Y ⟶ X)
    [IsOpenImmersion g] [IsOpenImmersion (g ≫ π)] (y : U) : IsIso (π.stalkMap (g y)) := by
  have h : IsIso ((g ≫ π).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _ h

theorem isSimpleNormalCrossingsAt_of_isIso_restrict {X W : Scheme.{u}} (π : W ⟶ X) (D : Set X) (V : X.Opens)
    (hW : ∀ w, StrictLogResolution.IsSimpleNormalCrossingsAt W (π.base ⁻¹' D) w) [IsIso (π ∣_ V)] :
    ∀ x ∈ V, StrictLogResolution.IsSimpleNormalCrossingsAt X D x := by
  intro x hx
  let g := (π ⁻¹ᵁ V).ι
  have hcomp : g ≫ π = (π ∣_ V) ≫ V.ι := (morphismRestrict_ι π V).symm
  have hf : IsOpenImmersion (g ≫ π) := by rw [hcomp]; infer_instance
  have hiso := isIso_stalkMap_of_open_comp g π
  have hsurj : ∀ x ∈ V, ∃ y : (π ⁻¹ᵁ V).toScheme, π (g y) = x := by
    intro x hx
    obtain ⟨y, hy⟩ := (π ∣_ V).surjective ⟨x, hx⟩
    refine ⟨y, ?_⟩
    have := morphismRestrict_base_coe π V y
    rw [hy] at this
    exact this.symm
  have hgen : ∀ (y : (π ⁻¹ᵁ V).toScheme) (x' : X), x' ⤳ π (g y) →
      ∃ y' : (π ⁻¹ᵁ V).toScheme, π (g y') = x' ∧ y' ⤳ y := by
    intro y x' h
    have hr : x' ∈ Set.range (g ≫ π) :=
      h.mem_open (g ≫ π).isOpenEmbedding.isOpen_range ⟨y, rfl⟩
    obtain ⟨y', hy'⟩ := hr
    change π (g y') = x' at hy'
    refine ⟨y', hy', ?_⟩
    rw [← (g ≫ π).isOpenEmbedding.toIsInducing.specializes_iff]
    change π (g y') ⤳ π (g y)
    rw [hy']; exact h
  obtain ⟨y, rfl⟩ := hsurj x hx
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := hW (g y)
  have := hiso y
  let e : X.presheaf.stalk (π (g y)) ≃+* W.presheaf.stalk (g y) :=
    (asIso (π.stalkMap (g y))).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h2 : Ideal.map e.symm (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h2, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal _
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro x' h
    obtain ⟨y', rfl, hy'⟩ := hgen y x' h
    have hw : g y' ⤳ g y := hy'.map g.base.hom.continuous
    have := hiso y'
    let e' : X.presheaf.stalk (π (g y')) ≃+* W.presheaf.stalk (g y') :=
      (asIso (π.stalkMap (g y'))).commRingCatIsoToRingEquiv
    change π (g y') ∉ D ↔ _
    rw [show π (g y') ∉ D ↔ IsUnit (W.presheaf.stalkSpecializes hw (∏ i ∈ s, z i)) from hu (g y') hw]
    have key := π.stalkSpecializes_stalkMap_apply (g y') (g y) hw (∏ i ∈ s, e.symm (z i))
    have hprod : π.stalkMap (g y) (∏ i ∈ s, e.symm (z i)) = ∏ i ∈ s, z i := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => e.apply_symm_apply (z i)
    rw [hprod] at key
    rw [← key]
    exact isUnit_map_iff e' _

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

end
