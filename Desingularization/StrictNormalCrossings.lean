module

public import Desingularization.Statements
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.RegularLocalRingNormalCrossings
public import Desingularization.LocalEquations

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.StrictNormalCrossings

open LogResolution.LocallyPrincipalBlowup.StrictLogResolution LocalEquations

/-- Any one affine neighborhood computes the full stalk ideal. -/
theorem idealAt_eq_map_germ {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (hx : x ∈ U.1) :
    idealAt I x = Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) := by
  have res (V W : X.affineOpens) (h : W ≤ V) (hv : x ∈ V.1) (hw : x ∈ W.1) :
      Ideal.map (X.presheaf.germ V.1 x hv).hom (I.ideal V) =
      Ideal.map (X.presheaf.germ W.1 x hw).hom (I.ideal W) := by
    rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res' (homOfLE h).op x hw]
  unfold idealAt
  refine le_antisymm (iSup₂_le fun V hv => ?_) (le_iSup₂_of_le U hx le_rfl)
  obtain ⟨_, ⟨W, hW, rfl⟩, hw, hsub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hx hv) (U.1.isOpen.inter V.1.isOpen)
  exact ((res V ⟨W, hW⟩ (fun _ ht => (hsub ht).2) hv hw).trans
    (res U ⟨W, hW⟩ (fun _ ht => (hsub ht).1) hx hw).symm).le

private theorem strict_of_local_equation {Y : Scheme.{u}} [IsLocallyNoetherian Y] (D : Y.IdealSheafData) (y : Y)
    (hreg : IsRegularLocalRing (Y.presheaf.stalk y)) (n : ℕ) (x : Fin n → Y.presheaf.stalk y)
    (J : Finset (Fin n)) (hx : IsRegularSystemOfParameters (Y.presheaf.stalk y) n x)
    (hD : idealAt D y = Ideal.span {∏ i ∈ J, x i}) : IsStrictNormalCrossingsAt D y := by
  obtain ⟨U, hyU⟩ := Y.exists_affineOpens_mem y
  let := Y.presheaf.algebra_section_stalk ⟨y, hyU⟩
  have := U.2.isLocalization_stalk ⟨y, hyU⟩
  choose a u hau using fun i =>
    exists_eq_unit_mul_algebraMap (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (x i)
  have hxe : x = fun i => (u i : Y.presheaf.stalk y) * Y.presheaf.germ U.1 y hyU (a i) :=
    funext hau
  have hunit : IsUnit (∏ i ∈ J, (u i : Y.presheaf.stalk y)) := by
    rw [← Units.coe_prod]; exact Units.isUnit _
  have hprod : Ideal.span {∏ i ∈ J, x i} =
      Ideal.span {Y.presheaf.germ U.1 y hyU (∏ i ∈ J, a i)} := by
    rw [hxe, Finset.prod_mul_distrib, map_prod]
    exact Ideal.span_singleton_mul_left_unit hunit _
  have hmap : (D.ideal U).map (Y.presheaf.germ U.1 y hyU).hom =
      (Ideal.span {∏ i ∈ J, a i}).map (Y.presheaf.germ U.1 y hyU).hom := by
    rw [← idealAt_eq_map_germ D y U hyU, hD, hprod, Ideal.map_span, Set.image_singleton]
  obtain ⟨t, hyt, he⟩ := exists_basicOpen_eq_of_germ D U y hyU _ hmap
  refine ⟨hreg, Y.affineBasicOpen t, hyt, n,
    fun i => (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom (a i), J, ?_, ?_⟩
  · have hg : (fun i => Y.presheaf.germ (Y.affineBasicOpen t).1 y hyt
        ((Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom (a i))) =
        fun i => Y.presheaf.germ U.1 y hyU (a i) := by
      funext i; exact Y.presheaf.germ_res_apply _ y hyt (a i)
    rw [hg]
    refine ⟨?_, hx.2⟩
    rw [← hx.1, hxe, span_range_unit_mul]
  · rw [he, Ideal.map_span, Set.image_singleton, map_prod]
    rfl

private theorem mem_iff_forall_not_isUnit_germ {X : Scheme.{u}} (B : TopologicalSpace.Closeds X) (V : X.affineOpens) (y : X) (hy : y ∈ V.1) :
    y ∈ (B : Set X) ↔ ∀ b ∈ (Scheme.IdealSheafData.vanishingIdeal B).ideal V,
      ¬ IsUnit ((X.presheaf.germ V.1 y hy).hom b) := by
  have h0 : y ∈ (B : Set X) ↔ y ∈ (Scheme.IdealSheafData.vanishingIdeal B).support := by
    rw [← SetLike.mem_coe (p := (Scheme.IdealSheafData.vanishingIdeal B).support),
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [h0, Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hy, Scheme.mem_zeroLocus_iff]
  refine forall₂_congr fun b _ => ?_
  rw [Scheme.mem_basicOpen X b y hy]

/-- The reduced boundary has the product of the chosen parameters as its local
equation. This also supplies the principal ideal on the function field model. -/
theorem local_equation_of_simple {X : Scheme.{u}} (B : TopologicalSpace.Closeds X) (x : X)
    (hx : IsSimpleNormalCrossingsAt X (B : Set X) x) :
    ∃ (m : ℕ) (z : Fin m → X.presheaf.stalk x) (S : Finset (Fin m)),
      IsRegularSystemOfParameters (X.presheaf.stalk x) m z ∧
      idealAt (Scheme.IdealSheafData.vanishingIdeal B) x = Ideal.span {∏ i ∈ S, z i} := by
  obtain ⟨hreg, m, z, S, hspan, hdim, hD⟩ := hx
  refine ⟨m, z, S, ⟨hspan, hdim.symm⟩, ?_⟩
  obtain ⟨V', hxV⟩ := X.exists_affineOpens_mem x
  rw [idealAt_eq_map_germ _ x V' hxV]
  have hI : ((Scheme.IdealSheafData.vanishingIdeal B).ideal V').radical =
      (Scheme.IdealSheafData.vanishingIdeal B).ideal V' := by
    have h1 : (Scheme.IdealSheafData.vanishingIdeal B).radical =
        Scheme.IdealSheafData.vanishingIdeal B := by
      have h2 : (Scheme.IdealSheafData.vanishingIdeal B).support = B :=
        SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal B)
      rw [← Scheme.IdealSheafData.vanishingIdeal_support, h2]
    conv_rhs => rw [← h1]
    rfl
  refine Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks.map_germ_eq_span_singleton_of_radical_eq V'.2 hxV _ hI _ ?_
    (Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels.RegularLocalStalks.radical_span_prod_eq_of_span_eq_maximalIdeal z hspan hdim S)
  intro y h hy
  rw [← mem_iff_forall_not_isUnit_germ B V' y hy, ← not_iff_not, not_not]
  exact hD y h

theorem simple_iff_strict {X : Scheme.{u}} [IsLocallyNoetherian X] (B : TopologicalSpace.Closeds X) (x : X) :
    IsSimpleNormalCrossingsAt X (B : Set X) x ↔ IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x := by
  classical
  constructor
  · intro hx
    obtain ⟨m, z, S, hz, hD⟩ := local_equation_of_simple B x hx
    exact strict_of_local_equation _ x hx.1 m z S hz hD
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

end Desingularization.StrictNormalCrossings

end
