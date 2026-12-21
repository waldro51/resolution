import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Desingularization.Blowup
namespace Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

theorem ker_toImage_eq_bot {Z X : Scheme.{u}} (f : Z ⟶ X) [QuasiCompact f] :
    f.toImage.ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : X.affineOpens => (⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩ : f.image.affineOpens))
    ?_ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

theorem comap_ker_eq_ker_pullback_snd_of_flat {Z X Y : Scheme.{u}} (h : Z ⟶ X) [QuasiCompact h] (g : Y ⟶ X)
    [Flat g] : h.ker.comap g = (pullback.snd h g).ker := by
  let m : pullback h g ⟶ pullback g h.ker.subschemeι :=
    pullback.lift (pullback.snd h g) (pullback.fst h g ≫ h.toImage) (by
      rw [← pullback.condition]; exact (by simp [Category.assoc] : _ = _).symm)
  have hm : m ≫ pullback.fst g h.ker.subschemeι = pullback.snd h g := pullback.lift_fst _ _ _
  have big : IsPullback (m ≫ pullback.fst g h.ker.subschemeι) (pullback.fst h g) g
      (h.toImage ≫ h.imageι) := by
    rw [hm, h.toImage_imageι]; exact (IsPullback.of_hasPullback h g).flip
  have sq : IsPullback m (pullback.fst h g) (pullback.snd g h.ker.subschemeι) h.toImage :=
    IsPullback.of_right big (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have : IsSchemeTheoreticallyDominant h.toImage := ⟨ker_toImage_eq_bot h⟩
  have hd : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback sq.flip
  rw [← hm, Scheme.Hom.ker_comp, m.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  rfl

theorem comap_map_eq_of_flat_of_mono {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Mono g]
    [QuasiCompact g] (J : Y.IdealSheafData) : (J.map g).comap g = J := by
  rw [Scheme.IdealSheafData.map, comap_ker_eq_ker_pullback_snd_of_flat]
  have hsnd : pullback.snd (J.subschemeι ≫ g) g = pullback.fst _ _ ≫ J.subschemeι := by
    rw [← cancel_mono g, Category.assoc, ← pullback.condition]
  have : IsIso (pullback.fst (J.subschemeι ≫ g) g) := by
    refine ⟨⟨pullback.lift (𝟙 _) J.subschemeι (by simp), ?_, pullback.lift_fst _ _ _⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, hsnd]
  rw [hsnd, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

end Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange
