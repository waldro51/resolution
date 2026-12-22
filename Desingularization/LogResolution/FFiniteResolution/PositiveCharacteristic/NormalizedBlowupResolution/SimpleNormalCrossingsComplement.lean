module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.ReducedResolutionConditions

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.ReducedSchemeResolution

def IsSimpleNormalCrossingsComplementAt (W : Scheme.{u}) (V : W.Opens) (w : W) : Prop :=
  ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w)
    (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (W.presheaf.stalk w) = m ∧
    ∀ (w' : W) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))

theorem isSimpleNormalCrossingsComplementAt_of_isOpenImmersion {W W' : Scheme.{u}} (j : W' ⟶ W) [IsOpenImmersion j] (V : W.Opens)
    (V' : W'.Opens) (hV : ∀ x, x ∈ V' ↔ j.base x ∈ V) (w : W') (h : IsSimpleNormalCrossingsComplementAt W' V' w) :
    IsSimpleNormalCrossingsComplementAt W V (j.base w) := by
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := h
  let e : W.presheaf.stalk (j.base w) ≃+* W'.presheaf.stalk w :=
    (asIso (j.stalkMap w)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, m, fun i => e.symm (z i), s, ?_, ?_, ?_⟩
  · have h1 : Ideal.map e.symm (Ideal.span (Set.range z)) =
        Ideal.span (Set.range fun i => e.symm (z i)) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hspan]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro w₁ h₁
    have hmem : w₁ ∈ j.opensRange := h₁.mem_open j.opensRange.isOpen ⟨w, rfl⟩
    obtain ⟨w₁', rfl⟩ := hmem
    have h' : w₁' ⤳ w := (j.isOpenEmbedding.toIsInducing.specializes_iff).1 h₁
    rw [← hV, hu w₁' h']
    have key := j.stalkSpecializes_stalkMap_apply w₁' w h' (∏ i ∈ s, e.symm (z i))
    have hprod : j.stalkMap w (∏ i ∈ s, e.symm (z i)) = ∏ i ∈ s, z i := by
      rw [map_prod]; exact Finset.prod_congr rfl fun i _ => e.apply_symm_apply (z i)
    rw [hprod] at key
    rw [← key]
    exact isUnit_map_iff (asIso (j.stalkMap w₁')).commRingCatIsoToRingEquiv _

theorem exists_ne_mem_of_mem_support_iInf_vanishingIdeal {X : Scheme.{u}} {m : ℕ} (Z : Fin m → Closeds X) (i : Fin m) (x : X)
    (hx : x ∈ (⨅ (k : Fin m) (_ : k ≠ i), Scheme.IdealSheafData.vanishingIdeal (Z k)).support) :
    ∃ k, k ≠ i ∧ x ∈ Z k := by
  let C : Closeds X := ⟨⋃ (k : Fin m) (_ : k ≠ i), (Z k : Set X),
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => (Z k).isClosed⟩
  have hle : Scheme.IdealSheafData.vanishingIdeal C ≤
      ⨅ (k : Fin m) (_ : k ≠ i), Scheme.IdealSheafData.vanishingIdeal (Z k) :=
    le_iInf₂ fun k hk => Scheme.IdealSheafData.vanishingIdeal_antimono
      (show (Z k : Set X) ⊆ C from fun z hz => Set.mem_iUnion₂.mpr ⟨k, hk, hz⟩)
  have h2 : x ∈ (Scheme.IdealSheafData.vanishingIdeal C).support :=
    Scheme.IdealSheafData.support_antitone hle hx
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  simpa [C] using h2

theorem isSimpleNormalCrossingsComplementAt_sigmaDesc {X : Scheme.{u}} {m : ℕ} (q : Fin m → X.IdealSheafData) (U : X.Opens)
    (W : Fin m → Scheme.{u}) (π : ∀ i, W i ⟶ (q i).subscheme)
    (hsnc : ∀ i w, IsSimpleNormalCrossingsComplementAt (W i) (π i ⁻¹ᵁ ((q i).subschemeι ⁻¹ᵁ U)) w) (w : (∐ W : Scheme.{u})) :
    IsSimpleNormalCrossingsComplementAt (∐ W : Scheme.{u}) ((Sigma.desc fun i => π i ≫ (q i).subschemeι) ⁻¹ᵁ U) w := by
  suffices key : ∀ (i : Fin m) (y : W i), IsSimpleNormalCrossingsComplementAt (∐ W : Scheme.{u})
      ((Sigma.desc fun i => π i ≫ (q i).subschemeι) ⁻¹ᵁ U) ((Sigma.ι W i).base y) by
    obtain ⟨y, hy⟩ := (sigmaOpenCover W).covers w
    rw [← hy]
    exact key _ y
  intro i y
  refine isSimpleNormalCrossingsComplementAt_of_isOpenImmersion (Sigma.ι W i) _ _ (fun x => ?_) y (hsnc i y)
  have hc : Sigma.ι W i ≫ (Sigma.desc fun i => π i ≫ (q i).subschemeι) = π i ≫ (q i).subschemeι :=
    Sigma.ι_desc _ _
  change (q i).subschemeι.base ((π i).base x) ∈ U ↔
    (Sigma.desc fun i => π i ≫ (q i).subschemeι).base ((Sigma.ι W i).base x) ∈ U
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc]

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.ReducedSchemeResolution

end
