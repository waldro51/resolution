import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm

theorem map_germ_ideal_eq_of_le {X : Scheme.{u}} (I : X.IdealSheafData) {U W : X.affineOpens} (h : W ≤ U) (x : X)
    (hx : x ∈ W.1) :
    (I.ideal U).map (X.presheaf.germ U.1 x (h hx)).hom = (I.ideal W).map (X.presheaf.germ W.1 x hx).hom := by
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  exact (X.presheaf.germ_res (homOfLE h) x hx).symm

theorem stalkIdeal_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  refine le_antisymm (iSup₂_le fun V hV => ?_) (le_iSup₂_of_le U hx le_rfl)
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hV⟩
  have h1 : X.affineBasicOpen g ≤ V := X.affineBasicOpen_le g
  have h2 : X.affineBasicOpen g ≤ U := by
    change X.basicOpen g ≤ U.1
    rw [← hfg]
    exact X.basicOpen_le f
  have hxg : x ∈ (X.affineBasicOpen g).1 := by
    change x ∈ X.basicOpen g
    rw [← hfg]
    exact hxf
  rw [map_germ_ideal_eq_of_le I h1 x hxg, map_germ_ideal_eq_of_le I h2 x hxg]

theorem exists_affineOpen_mem (X : Scheme.{u}) (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem stalkSpecializes_comp_germ {X : Scheme.{u}} {t x : X} (h : t ⤳ x) (U : X.Opens) (hx : x ∈ U) :
    (X.presheaf.stalkSpecializes h).hom.comp (X.presheaf.germ U x hx).hom =
      (X.presheaf.germ U t (h.mem_open U.isOpen hx)).hom := by
  rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.StalkIdealGerm

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem stalkIdealGeneralizationEqMap : StalkIdealGeneralizationEqMap.{u} := by
  intro X I t x h
  obtain ⟨U, hxU⟩ := StalkIdealGerm.exists_affineOpen_mem X x
  have htU : t ∈ U.1 := h.mem_open U.1.isOpen hxU
  rw [StalkIdealGerm.stalkIdeal_eq_map_germ I U t htU, StalkIdealGerm.stalkIdeal_eq_map_germ I U x hxU, Ideal.map_map,
    StalkIdealGerm.stalkSpecializes_comp_germ h U.1 hxU]

theorem stalkIsLocalizationOfGeneralization : StalkIsLocalizationOfGeneralization.{u} := by
  intro X t x h
  obtain ⟨U, hxU⟩ := StalkIdealGerm.exists_affineOpen_mem X x
  have htU : t ∈ U.1 := h.mem_open U.1.isOpen hxU
  let _ : Algebra (X.presheaf.stalk x) (X.presheaf.stalk t) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk t) := (X.presheaf.germ U.1 t htU).hom.toAlgebra
  have hlx := U.2.isLocalization_stalk ⟨x, hxU⟩
  have hlt := U.2.isLocalization_stalk ⟨t, htU⟩
  have : IsScalarTower Γ(X, U.1) (X.presheaf.stalk x) (X.presheaf.stalk t) :=
    IsScalarTower.of_algebraMap_eq' (StalkIdealGerm.stalkSpecializes_comp_germ h U.1 hxU).symm
  have hMN : (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl ≤
      (U.2.primeIdealOf ⟨t, htU⟩).asIdeal.primeCompl := by
    intro s hs
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ s] at hs
    rw [← IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk t) _ s,
      IsScalarTower.algebraMap_apply Γ(X, U.1) (X.presheaf.stalk x) (X.presheaf.stalk t)]
    exact hs.map _
  have h1 := IsLocalization.isLocalization_of_submonoid_le (X.presheaf.stalk x) (X.presheaf.stalk t)
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (U.2.primeIdealOf ⟨t, htU⟩).asIdeal.primeCompl hMN
  refine IsLocalization.isLocalization_of_is_exists_mul_mem (S := X.presheaf.stalk t)
    (M := (U.2.primeIdealOf ⟨t, htU⟩).asIdeal.primeCompl.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)))
    (N := ((maximalIdeal (X.presheaf.stalk t)).comap (X.presheaf.stalkSpecializes h).hom).primeCompl) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ hmem
    have hu := (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk t) _ s).2 hs
    rw [IsScalarTower.algebraMap_apply Γ(X, U.1) (X.presheaf.stalk x) (X.presheaf.stalk t)] at hu
    exact ((mem_maximalIdeal _).1 hmem) hu
  · rintro ⟨y, hy⟩
    obtain ⟨⟨r, w⟩, e⟩ := IsLocalization.surj (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl y
    refine ⟨algebraMap Γ(X, U.1) (X.presheaf.stalk x) (w : Γ(X, U.1)), ?_⟩
    have e' : algebraMap Γ(X, U.1) (X.presheaf.stalk x) (w : Γ(X, U.1)) * y =
        algebraMap Γ(X, U.1) (X.presheaf.stalk x) r := by
      rw [mul_comm]
      exact e
    have hy' : IsUnit (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk t) y) := by
      by_contra hc
      exact hy ((mem_maximalIdeal _).2 hc)
    have hw : IsUnit (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk t)
        (algebraMap Γ(X, U.1) (X.presheaf.stalk x) (w : Γ(X, U.1)))) :=
      (IsLocalization.map_units (X.presheaf.stalk x) w).map _
    have hr : IsUnit (algebraMap Γ(X, U.1) (X.presheaf.stalk t) r) := by
      rw [IsScalarTower.algebraMap_apply Γ(X, U.1) (X.presheaf.stalk x) (X.presheaf.stalk t), ← e',
        map_mul]
      exact hw.mul hy'
    rw [e']
    exact ⟨r, (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk t) _ r).1 hr, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
