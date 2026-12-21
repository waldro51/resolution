import Desingularization.Statements
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularLocalRingNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StalkIdealCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SimpleNormalCrossingsPreimage

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization

open LogResolution.ExistenceOfResolution
open LogResolution.ExistenceOfResolution.ComponentLogResolution
open LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace StrictNormalCrossings

private theorem mem_iff_forall_not_isUnit_germ {X : Scheme.{u}} (B : TopologicalSpace.Closeds X) (V : X.affineOpens) (y : X) (hy : y ∈ V.1) :
    y ∈ (B : Set X) ↔ ∀ b ∈ (Scheme.IdealSheafData.vanishingIdeal B).ideal V,
      ¬ IsUnit ((X.presheaf.germ V.1 y hy).hom b) := by
  have h0 : y ∈ (B : Set X) ↔ y ∈ (Scheme.IdealSheafData.vanishingIdeal B).support := by
    rw [← SetLike.mem_coe (p := (Scheme.IdealSheafData.vanishingIdeal B).support),
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [h0, Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hy, Scheme.mem_zeroLocus_iff]
  refine forall₂_congr fun b _ => ?_
  rw [Scheme.mem_basicOpen X b y hy]

theorem simple_iff_strict {X : Scheme.{u}} [IsLocallyNoetherian X] (B : TopologicalSpace.Closeds X) (x : X) :
    IsSimpleNormalCrossingsAt X (B : Set X) x ↔ IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x := by
  classical
  constructor
  · rintro ⟨hreg, m, z, S, hspan, hdim, hD⟩
    have := hreg
    refine AdmissibleModification.StrictNormalCrossingsCartier.isStrictNormalCrossingsDivisorAt_of_stalkIdeal_eq_span_prod
      (Scheme.IdealSheafData.vanishingIdeal B) x hreg m z S ⟨hspan, hdim.symm⟩ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let V' : X.affineOpens := ⟨V, hV⟩
    rw [LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ _ x V' hxV]
    have hI : ((Scheme.IdealSheafData.vanishingIdeal B).ideal V').radical =
        (Scheme.IdealSheafData.vanishingIdeal B).ideal V' := by
      have h1 : (Scheme.IdealSheafData.vanishingIdeal B).radical =
          Scheme.IdealSheafData.vanishingIdeal B := by
        have h2 : (Scheme.IdealSheafData.vanishingIdeal B).support = B :=
          SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal B)
        rw [← Scheme.IdealSheafData.vanishingIdeal_support, h2]
      conv_rhs => rw [← h1]
      rfl
    refine Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks.map_germ_eq_span_singleton_of_radical_eq hV hxV _ hI _ ?_
      (Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks.radical_span_prod_eq_of_span_eq_maximalIdeal z hspan hdim S)
    intro y h hy
    rw [← mem_iff_forall_not_isUnit_germ B V' y hy, ← not_iff_not, not_not]
    exact hD y h
  · rintro ⟨hreg, U, hx, n, f, J, hf, hD⟩
    refine ⟨hreg, n, _, J, hf.1, hf.2.symm, ?_⟩
    intro x' h
    have hx' : x' ∈ U.1 := h.mem_open U.1.2 hx
    have e1 : X.presheaf.stalkSpecializes h (∏ i ∈ J, X.presheaf.germ U.1 x hx (f i)) =
        X.presheaf.germ U.1 x' hx' (∏ i ∈ J, f i) := by
      rw [← map_prod]
      exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
    rw [e1, mem_iff_forall_not_isUnit_germ B U x' hx', hD]
    constructor
    · intro H
      by_contra hu
      refine H fun b hb hbu => hu ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      rw [map_mul] at hbu
      exact isUnit_of_mul_isUnit_right hbu
    · intro hu H
      exact H _ (Ideal.mem_span_singleton_self _) hu

theorem simple_preimage_iff_off_center {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (D : Set X) (w : X')
    (hw : f.base w ∉ C.support) : IsSimpleNormalCrossingsAt X' (f.base ⁻¹' D) w ↔ IsSimpleNormalCrossingsAt X D (f.base w) := by
  let V : X.Opens := C.support.compl
  have hI : IsIso (f ∣_ V) := Desingularization.Blowup.blowupIsIsoOffCenter X X' f C h
  let g := (f ⁻¹ᵁ V).ι
  have hcomp : g ≫ f = (f ∣_ V) ≫ V.ι := (morphismRestrict_ι f V).symm
  have hoi : IsOpenImmersion (g ≫ f) := by rw [hcomp]; infer_instance
  let u : (f ⁻¹ᵁ V).toScheme := ⟨w, hw⟩
  have h1 := ElkikReduction.SncOpenImmersionPreimage.isSimpleNormalCrossingsAt_preimage_iff g (f.base ⁻¹' D) u
  have h2 := ElkikReduction.SncOpenImmersionPreimage.isSimpleNormalCrossingsAt_preimage_iff (g ≫ f) D u
  exact h1.symm.trans h2

private theorem exists_isRegularParameterSystem (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ∃ (n : ℕ) (r : Fin n → A), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A n r := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : A), ?_, ?_⟩
  · have hr : Set.range (fun i => (s.equivFin.symm i : A)) = (s : Set A) := by
      ext a
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro ha
        exact ⟨s.equivFin ⟨a, ha⟩, by simp⟩
    rw [hr]
    exact hspan
  · rw [hs]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal

theorem simple_of_not_mem {X : Scheme.{u}} (B : TopologicalSpace.Closeds X) (x : X)
    (hx : x ∉ (B : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x)) :
    IsSimpleNormalCrossingsAt X (B : Set X) x := by
  haveI := hreg
  obtain ⟨n, z, hz⟩ := exists_isRegularParameterSystem (X.presheaf.stalk x)
  refine ⟨hreg, n, z, ∅, hz.1, hz.2.symm, ?_⟩
  intro t ht
  have htB : t ∉ (B : Set X) := ht.mem_open B.isClosed.isOpen_compl hx
  exact iff_of_true htB (by simp)

end StrictNormalCrossings

end Desingularization
