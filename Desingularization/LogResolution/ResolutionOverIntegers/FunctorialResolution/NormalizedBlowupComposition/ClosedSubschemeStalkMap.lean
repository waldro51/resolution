module

public import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
public import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
public import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange

@[expose] public section

section StalkIdeal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal

lemma germ_appLE_eq_stalkMap_germ {X Y : Scheme.{u}} (φ : X ⟶ Y) (O : Y.Opens) (V : X.Opens) (hle : V ≤ φ ⁻¹ᵁ O) (r : X)
    (hr : r ∈ V) (t : Γ(Y, O)) :
    X.presheaf.germ V r hr ((φ.appLE O V hle).hom t) =
      (φ.stalkMap r).hom (Y.presheaf.germ O (φ r) (show φ r ∈ O from hle hr) t) := by
  rw [Scheme.Hom.germ_stalkMap_apply φ O r (hle hr) t]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AffineStalkIdeal

end StalkIdeal

section StalkMapKernel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel

theorem ker_stalkMap_eq_map_germ_ker_appLE {Z X : Scheme.{u}} (φ : Z ⟶ X) (z : Z) (V : X.Opens) (hV : IsAffineOpen V)
    (W : Z.Opens) (hW : IsAffineOpen W) (hzW : z ∈ W) (hle : W ≤ φ ⁻¹ᵁ V)
    (hs : Function.Surjective (φ.appLE V W hle)) :
    RingHom.ker (φ.stalkMap z).hom =
      (RingHom.ker (φ.appLE V W hle).hom).map (X.presheaf.germ V (φ z) (hle hzW)).hom := by
  apply le_antisymm
  · intro a ha
    rw [RingHom.mem_ker] at ha
    let := X.presheaf.algebra_section_stalk ⟨φ z, hle hzW⟩
    have := hV.isLocalization_stalk ⟨φ z, hle hzW⟩
    let := Z.presheaf.algebra_section_stalk ⟨z, hzW⟩
    have := hW.isLocalization_stalk ⟨z, hzW⟩
    obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj
      (hV.primeIdealOf ⟨φ z, hle hzW⟩).asIdeal.primeCompl a
    have ht : IsUnit (X.presheaf.germ V (φ z) (hle hzW) (t : Γ(X, V))) :=
      IsLocalization.map_units (X.presheaf.stalk (φ z)) t
    have hst' : a * X.presheaf.germ V (φ z) (hle hzW) (t : Γ(X, V)) =
        X.presheaf.germ V (φ z) (hle hzW) s := hst
    have h0 : Z.presheaf.germ W z hzW ((φ.appLE V W hle).hom s) = 0 := by
      rw [AffineStalkIdeal.germ_appLE_eq_stalkMap_germ, ← hst', map_mul, ha, zero_mul]
    have h0' : algebraMap Γ(Z, W) (Z.presheaf.stalk z) ((φ.appLE V W hle).hom s) = 0 := h0
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal.primeCompl (Z.presheaf.stalk z) _).mp h0'
    obtain ⟨t', ht'⟩ := hs (m : Γ(Z, W))
    have hmu : IsUnit (Z.presheaf.germ W z hzW (m : Γ(Z, W))) :=
      IsLocalization.map_units (Z.presheaf.stalk z) m
    rw [← ht', AffineStalkIdeal.germ_appLE_eq_stalkMap_germ] at hmu
    have hu : IsUnit (X.presheaf.germ V (φ z) (hle hzW) t') := isUnit_of_map_unit _ _ hmu
    have hmem : t' * s ∈ RingHom.ker (φ.appLE V W hle).hom := by
      rw [RingHom.mem_ker, map_mul, ht']
      exact hm
    have h1 := Ideal.mem_map_of_mem (X.presheaf.germ V (φ z) (hle hzW)).hom hmem
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hu, ← hst'] at h1
    exact (Ideal.mul_unit_mem_iff_mem _ ht).mp h1
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs0
    rw [RingHom.mem_ker] at hs0
    rw [Ideal.mem_comap, RingHom.mem_ker, ← AffineStalkIdeal.germ_appLE_eq_stalkMap_germ φ V W hle z hzW, hs0, map_zero]

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel

end StalkMapKernel

section ClosedSubschemeStalkMap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel

theorem ker_subschemeι_stalkMap_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (z : I.subscheme)
    (V : X.affineOpens) (hz : I.subschemeι z ∈ (V : X.Opens)) :
    RingHom.ker (I.subschemeι.stalkMap z).hom =
      (I.ideal V).map (X.presheaf.germ V.1 (I.subschemeι z) hz).hom := by
  have hW : IsAffineOpen (I.subschemeι ⁻¹ᵁ V.1) := V.2.preimage I.subschemeι
  have hs : Function.Surjective (I.subschemeι.appLE V.1 (I.subschemeι ⁻¹ᵁ V.1) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact I.subschemeι_app_surjective V
  rw [ker_stalkMap_eq_map_germ_ker_appLE I.subschemeι z V.1 V.2 _ hW hz le_rfl hs, ← Scheme.Hom.app_eq_appLE,
    Scheme.IdealSheafData.ker_subschemeι_app]

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel

end ClosedSubschemeStalkMap
