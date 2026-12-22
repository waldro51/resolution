module

public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SimpleNormalCrossingsIsoInvariance
public import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogResolutionOfRelativeResolution
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.EffectiveCartierPullbackSplit
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.BlowupOfSplitIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.ExtensionByZero
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IrreducibleComponentsRegularLocus
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.SimpleNormalCrossingsComplement

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

open Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution
open NormalizedBlowupResolution NormalizedBlowupResolution.ReducedSchemeResolution

variable {X : Scheme.{u}}

/-- Regular parameters pull back along a stalk isomorphism. At generalizations, locality
of the stalk maps suffices to test whether the product of parameters is a unit. -/
private theorem simple_preimage {Y : Scheme.{u}} (g : Y ⟶ X) (D : Set X) (y : Y)
    [IsIso (g.stalkMap y)] (hs : IsSimpleNormalCrossingsAt X D (g.base y)) :
    IsSimpleNormalCrossingsAt Y (g.base ⁻¹' D) y := by
  obtain ⟨hreg, m, z, s, hspan, hdim, hu⟩ := hs
  let e := (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e, m, fun i => e (z i), s, ?_, ?_, ?_⟩
  · rw [show (Set.range fun i => e (z i)) = e '' Set.range z from Set.range_comp e z,
      ← Ideal.map_span, hspan, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [← ringKrullDim_eq_of_ringEquiv e, hdim]
  · intro t ht
    have hmap := ht.map g.base.hom.continuous
    change g.base t ∉ D ↔ _
    rw [hu _ hmap]
    have key := g.stalkSpecializes_stalkMap_apply t y ht (∏ i ∈ s, z i)
    have hprod : g.stalkMap y (∏ i ∈ s, z i) = ∏ i ∈ s, e (z i) := by
      rw [map_prod]; rfl
    rw [hprod] at key
    rw [← key]
    exact (isUnit_map_iff (g.stalkMap t).hom _).symm

private theorem cartier_of_openImmersion {Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    (a : X.IdealSheafData) (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (a.comap g))
    (y : Y) : g.base y ∈ effectiveCartierLocus a := by
  obtain ⟨W, s, hy, hs, hWs⟩ := h y
  have hWa : IsAffineOpen (W : Y.Opens) := W.2
  have hV := hWa.image_of_isOpenImmersion g
  have e : W.1 ≤ g ⁻¹ᵁ (g ''ᵁ W.1) := (Scheme.Hom.preimage_image_eq g W.1).ge
  have : IsIso (g.appLE (g ''ᵁ W.1) W.1 e) := by rw [← Scheme.Hom.appIso_hom']; infer_instance
  have key := a.comap_ideal_eq_map_appLE g ⟨g ''ᵁ W.1, hV⟩ W e
  rw [hWs] at key
  exact ⟨⟨g ''ᵁ W.1, hV⟩, (inv (g.appLE (g ''ᵁ W.1) W.1 e)).hom s, ⟨y, hy, rfl⟩,
    Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (asIso (inv (g.appLE (g ''ᵁ W.1) W.1 e))) hs,
    Desingularization.Blowup.eq_span_inv_of_map_eq_span _ _ _ key.symm⟩

private theorem component_open [IsReduced X] (q : X.IdealSheafData) (V : X.Opens)
    (hV : (V : Set X) ⊆ q.support) : IsOpenImmersion ((q.subschemeι ⁻¹ᵁ V).ι ≫ q.subschemeι) := by
  have : Surjective (q.subschemeι ∣_ V) := by
    constructor
    intro x
    obtain ⟨t, ht⟩ : x.1 ∈ Set.range q.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hV x.2
    have htV : t ∈ q.subschemeι ⁻¹ᵁ V := by
      show q.subschemeι t ∈ V
      rw [ht]; exact x.2
    exact ⟨⟨t, htV⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans ht)⟩
  have := isIso_of_isClosedImmersion_of_surjective (q.subschemeι ∣_ V)
  rw [← morphismRestrict_ι]
  infer_instance

private theorem component_stalk [IsReduced X] (q : X.IdealSheafData) (V : X.Opens)
    (hV : (V : Set X) ⊆ q.support) (y : q.subscheme) (hy : q.subschemeι.base y ∈ V) :
    IsIso (q.subschemeι.stalkMap y) := by
  have := component_open q V hV
  exact isIso_stalkMap_of_open_comp (q.subschemeι ⁻¹ᵁ V).ι q.subschemeι ⟨y, hy⟩

/-- Off the other components, the reduced component maps isomorphically to the base.
There we can read both the SNC condition and the Cartier property on the component. -/
private theorem cartier_of_component [IsReduced X] (q a : X.IdealSheafData) (V : X.Opens)
    (hV : (V : Set X) ⊆ q.support) (B : Set X)
    (h : ∀ y, IsSimpleNormalCrossingsAt q.subscheme (q.subschemeι.base ⁻¹' B) y →
      y ∈ effectiveCartierLocus (a.comap q.subschemeι))
    (y : q.subscheme) (hy : q.subschemeι.base y ∈ V)
    (hs : IsSimpleNormalCrossingsAt X B (q.subschemeι.base y)) :
    q.subschemeι.base y ∈ effectiveCartierLocus a := by
  have ho := component_open q V hV
  have hyiso := component_stalk q V hV y hy
  have hy' := h y (simple_preimage q.subschemeι B y hs)
  let W := (q.subschemeι ⁻¹ᵁ V) ⊓ effectiveCartierLocus (a.comap q.subschemeι)
  have hW : W ≤ q.subschemeι ⁻¹ᵁ V := inf_le_left
  have : IsOpenImmersion (W.ι ≫ q.subschemeι) := by
    rw [← q.subscheme.homOfLE_ι hW, Category.assoc]
    infer_instance
  refine cartier_of_openImmersion (W.ι ≫ q.subschemeι) a ?_ ⟨y, hy, hy'⟩
  rw [Scheme.IdealSheafData.comap_comp]
  exact isLocallyGeneratedByNonZeroDivisor_comap_of_forall_point W.ι fun t => t.2.2

/-- Resolve the boundary directly on each irreducible component. Requiring the
component centers to contain the scheme-theoretic overlaps makes their extensions
by zero split the blowup as the coproduct of the component resolutions. -/
theorem reducedLogResolution (k : Type u) [Field k] (resolve : IntegralLogResolution k)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (B : TopologicalSpace.Closeds X) (hsing : Desingularization.singularLocus X ⊆ B) (hint : interior (B : Set X) = ∅) :
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧
      (a.support : Set X) ⊆ B ∧ (∀ w, IsSimpleNormalCrossingsAt W (π.base ⁻¹' (B : Set X)) w) ∧
      ∀ x, IsSimpleNormalCrossingsAt X (B : Set X) x → x ∈ effectiveCartierLocus a := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let m := Nat.card (irreducibleComponents X)
  let idx := (Finite.equivFin (irreducibleComponents X)).symm
  let Z : Fin m → Closeds X := fun i => ⟨(idx i).1, isClosed_of_mem_irreducibleComponents _ (idx i).2⟩
  have hZ : ∀ i, (Z i : Set X) ∈ irreducibleComponents X := fun i => (idx i).2
  have hinj : ∀ i j, (Z i : Set X) = Z j → i = j := fun i j h => idx.injective (Subtype.ext h)
  have hcov : ∀ x : X, ∃ i, x ∈ Z i := by
    intro x
    let c : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
    refine ⟨idx.symm c, ?_⟩
    show x ∈ (idx (idx.symm c)).1
    rw [Equiv.apply_symm_apply]
    exact mem_irreducibleComponent
  let q : Fin m → X.IdealSheafData := fun i => Scheme.IdealSheafData.vanishingIdeal (Z i)
  have hsupp : ∀ i, ((q i).support : Set X) = Z i := fun i =>
    Scheme.IdealSheafData.coe_support_vanishingIdeal (Z i)
  have hrange : ∀ i, Set.range (q i).subschemeι = Z i := fun i => by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
  have hIntegral : ∀ i, IsIntegral (q i).subscheme := by
    intro i
    have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal X (Z i)
    have hirr : IsIrreducible ((q i).support : Set X) := by rw [hsupp]; exact (hZ i).1
    have : IrreducibleSpace (q i).subscheme := Subtype.irreducibleSpace hirr
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have hbot : (⨅ i, q i) = ⊥ := by
    have htop : (⨆ i, Z i) = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨i, hi⟩ := hcov x
      exact SetLike.le_def.1 (le_iSup Z i) hi
    unfold q
    rw [← Scheme.IdealSheafData.vanishingIdeal_iSup, htop, Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.nilradical_eq_bot]
  let V : Fin m → X.Opens := fun i => ⟨(⋃ j, ⋃ (_ : j ≠ i), (Z j : Set X))ᶜ,
    isOpen_compl_iff.2 (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (Z j).isClosed)⟩
  have memV : ∀ i x, x ∈ V i ↔ ∀ j ≠ i, x ∉ Z j := fun i x => by
    show x ∈ (⋃ j, ⋃ (_ : j ≠ i), (Z j : Set X))ᶜ ↔ _
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact ⟨fun h j hj hx => h j hj hx, fun h j hj hx => h j hj hx⟩
  have hV : ∀ i, (V i : Set X) ⊆ Z i := by
    intro i x hx
    obtain ⟨j, hj⟩ := hcov x
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj ((memV i x).1 hx j hji)
  have hregV : ∀ i (y : (q i).subscheme), IsRegularLocalRing (X.presheaf.stalk ((q i).subschemeι y)) →
      (q i).subschemeι y ∈ V i := by
    intro i y hr
    have hy : (q i).subschemeι y ∈ Z i := (hrange i).subset ⟨y, rfl⟩
    exact (memV i _).2 fun j hj hm =>
      hj (hinj j i (IrreducibleComponents.eq_of_mem_irreducibleComponents_of_isRegularLocalRing
        (hZ j) (hZ i) _ hm hy hr))
  let e : ∀ i, (q i).subscheme.IdealSheafData := fun i =>
    (⨅ (j : Fin m) (_ : j ≠ i), q j).comap (q i).subschemeι
  have he : ∀ i, ((e i).support : Set (q i).subscheme) ⊆ (q i).subschemeι.base ⁻¹' (B : Set X) := by
    intro i y hy
    apply hsing
    intro hr
    change y ∈ ((⨅ (j : Fin m) (_ : j ≠ i), q j).comap (q i).subschemeι).support at hy
    rw [Scheme.IdealSheafData.support_comap] at hy
    obtain ⟨j, hj, hm⟩ := exists_ne_mem_of_mem_support_iInf_vanishingIdeal Z i _ hy
    exact (memV i _).1 (hregV i y hr) j hj hm
  have hsing' : ∀ i (y : (q i).subscheme), ¬ IsRegularLocalRing ((q i).subscheme.presheaf.stalk y) →
      (q i).subschemeι y ∈ (B : Set X) := by
    intro i y h
    apply hsing
    intro hr
    have hsub : (V i : Set X) ⊆ (q i).support := by rw [hsupp]; exact hV i
    have := component_stalk (q i) (V i) hsub y (hregV i y hr)
    exact h (IsRegularLocalRing.of_ringEquiv (asIso ((q i).subschemeι.stalkMap y)).commRingCatIsoToRingEquiv)
  have hne : ∀ i, (q i).subschemeι.base ⁻¹' (B : Set X) ≠ Set.univ := by
    intro i h
    have hi := (hZ i).1
    have hη : hi.genericPoint ∈ V i := by
      refine (memV i _).2 fun j hj hm => ?_
      have hsub : (Z i : Set X) ⊆ Z j := by
        rw [← hi.closure_genericPoint (Z i).isClosed]
        exact closure_minimal (Set.singleton_subset_iff.mpr hm) (Z j).isClosed
      exact hj (hinj j i (le_antisymm ((hZ i).2 (hZ j).1 hsub) hsub))
    have hsub : (V i : Set X) ⊆ B := by
      intro x hx
      obtain ⟨y, rfl⟩ : x ∈ Set.range (q i).subschemeι := by rw [hrange]; exact hV i hx
      exact show y ∈ (q i).subschemeι.base ⁻¹' (B : Set X) by rw [h]; trivial
    have := interior_maximal hsub (V i).isOpen hη
    rw [hint] at this
    exact this
  choose b W π hbl hle hs hbW hgood using fun i =>
    @resolve (q i).subscheme
      ((q i).subschemeι ≫ f) (hIntegral i) _ _ _ _ (B.isClosed.preimage (q i).subschemeι.continuous) (hne i) (hsing' i) (e i) (he i)
  obtain ⟨hcomap, hsplit⟩ := extensionByZeroOfComponentIdeals X m q b hle
  set a := ⨆ j, ((b j).map (q j).subschemeι ⊓ ⨅ (k : Fin m) (_ : k ≠ j), q k)
  have hB := blowupOfSplitIdealIsSigma_of_splitOfEffectiveCartierPullback splitOfEffectiveCartierPullback
    X m q a W π hbot hsplit (fun i => by rw [hcomap i]; exact hbl i)
  refine ⟨a, ∐ W, Sigma.desc fun i => π i ≫ (q i).subschemeι, hB, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨y, rfl⟩ : x ∈ Set.range (q i).subschemeι := by rw [hrange]; exact hi
    have hy : y ∈ (a.comap (q i).subschemeι).support := by
      rw [Scheme.IdealSheafData.support_comap]; exact hx
    rw [hcomap i] at hy
    exact hs i hy
  · let U : X.Opens := ⟨(B : Set X)ᶜ, B.isClosed.isOpen_compl⟩
    exact isSimpleNormalCrossingsComplementAt_sigmaDesc q U W π hbW
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨y, rfl⟩ : x ∈ Set.range (q i).subschemeι := by rw [hrange]; exact hi
    refine cartier_of_component (q i) a (V i) (by rw [hsupp]; exact hV i) B ?_ y (hregV i y hx.1) hx
    rw [hcomap i]
    exact hgood i

end Desingularization.LogResolution.FFiniteRings.PDegree.LogRegularModels

end
