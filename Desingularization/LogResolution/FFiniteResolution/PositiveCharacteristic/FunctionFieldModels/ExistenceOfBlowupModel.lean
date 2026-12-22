module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.DominatedByBlowupModel
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.PrincipalSpanInDomination

@[expose] public section

section IdealGermsOfAffineOpen

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace BlowupModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_image_eq_map_span (P : Subalgebra k K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Set A) :
    spanIn P ((fun a => (ρ a : K)) '' s) = (fun z : P => (z : K)) '' (Ideal.map ρ (Ideal.span s) : Set P) := by
  rw [Ideal.map_span]
  have e : (fun a => (ρ a : K)) '' s = (Algebra.linearMap P K) '' (ρ '' s) := by
    rw [Set.image_image]; rfl
  rw [spanIn, e, Submodule.span_image, Submodule.map_coe]
  rfl

theorem map_eq_span_singleton_of_spanIn_eq (P : Subalgebra k K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Ideal A) (j : P)
    (h : spanIn P ((fun a => (ρ a : K)) '' (s : Set A)) = spanIn P {(j : K)}) : Ideal.map ρ s = Ideal.span {j} := by
  have h1 := spanIn_image_eq_map_span P ρ (s : Set A)
  have h2 := spanIn_image_eq_map_span P (RingHom.id P) {j}
  rw [Ideal.span_eq] at h1
  rw [Set.image_singleton, Ideal.map_id] at h2
  have h3 : (fun z : P => (z : K)) '' (Ideal.map ρ s : Set P) =
      (fun z : P => (z : K)) '' (Ideal.span {j} : Set P) := by
    rw [← h1, ← h2, h]; rfl
  exact SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h3)
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def idealGermsOfAffineOpen (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) : Set K :=
  (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a))) '' (I.ideal U : Set Γ(S, (U : S.Opens)))

theorem idealGermsOfAffineOpen_subset (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) :
    idealGermsOfAffineOpen M I x U hx ⊆ M.stalkSubalgebra x := by
  rintro _ ⟨a, -, rfl⟩
  exact stalkToField_mem_stalkSubalgebra M x _

theorem idealGermsOfAffineOpen_subset_spanIn (I : S.IdealSheafData) (x : S) (U V : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (hxV : x ∈ (V : S.Opens)) : idealGermsOfAffineOpen M I x V hxV ⊆ spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨_, ⟨D, hD, rfl⟩, hxD, hDUV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((U : S.Opens) ⊓ (V : S.Opens) : S.Opens) from ⟨hx, hxV⟩) ((U : S.Opens) ⊓ (V : S.Opens)).isOpen
  let Da : S.affineOpens := ⟨D, hD⟩
  have hDU : Da ≤ U := fun y hy => (hDUV hy).1
  have hDV : Da ≤ V := fun y hy => (hDUV hy).2
  have hv' : (S.presheaf.map (homOfLE hDV).op).hom v ∈ I.ideal Da := by
    rw [← I.map_ideal hDV]; exact Ideal.mem_map_of_mem _ hv
  rw [← I.map_ideal hDU] at hv'
  have hres : ∀ (W1 W2 : S.Opens) (i : W1 ⟶ W2) (hx1 : x ∈ W1) (a : Γ(S, W2)),
      (S.presheaf.germ W1 x hx1).hom ((S.presheaf.map i.op).hom a) = (S.presheaf.germ W2 x (i.le hx1)).hom a :=
    fun W1 W2 i hx1 a => by rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
  let ρ : Γ(S, D) →+* M.stalkSubalgebra x := (VarietyCharts.stalkEquiv M x).toRingHom.comp (S.presheaf.germ D x hxD).hom
  have hm := Ideal.mem_map_of_mem ρ hv'
  rw [Ideal.map_map] at hm
  have hs := spanIn_image_eq_map_span (M.stalkSubalgebra x) (ρ.comp (S.presheaf.map (homOfLE hDU).op).hom) (SetLike.coe (I.ideal U))
  rw [Ideal.span_eq] at hs
  have e1 : (fun a => ((ρ.comp (S.presheaf.map (homOfLE hDU).op).hom) a : K)) =
      fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a)) := by
    funext a
    show VarietyCharts.stalkToField M x ((S.presheaf.germ D x hxD).hom ((S.presheaf.map (homOfLE hDU).op).hom a)) = _
    exact congrArg (VarietyCharts.stalkToField M x) (hres D U (homOfLE (show D ≤ (U : S.Opens) from hDU)) hxD a)
  rw [e1] at hs
  have e2 : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom v)) =
      (ρ ((S.presheaf.map (homOfLE hDV).op).hom v) : K) := by
    show _ = VarietyCharts.stalkToField M x ((S.presheaf.germ D x hxD).hom ((S.presheaf.map (homOfLE hDV).op).hom v))
    exact (congrArg (VarietyCharts.stalkToField M x) (hres D V (homOfLE (show D ≤ (V : S.Opens) from hDV)) hxD v)).symm
  show M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom v)) ∈ spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx)
  rw [e2, idealGermsOfAffineOpen, hs]
  exact ⟨_, hm, rfl⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (x : S) (U : S.affineOpens)
    (hx : x ∈ (U : S.Opens)) : M.idealOfSheaf I (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx) := by
  rw [NormalizedBlowupModels.idealOfSheaf_stalkSubalgebra_eq_spanIn M (fun a b h => NormalizedBlowupModels.eq_of_stalkSubalgebra_eq M hPL hDU h)]
  have h1 : NormalizedBlowupModels.idealGermsInField M I x ⊆ spanIn (M.stalkSubalgebra x) (idealGermsOfAffineOpen M I x U hx) := by
    intro z hz
    simp only [NormalizedBlowupModels.idealGermsInField, Set.mem_iUnion] at hz
    obtain ⟨V, hxV, hz⟩ := hz
    exact idealGermsOfAffineOpen_subset_spanIn M I x U V hx hxV hz
  have h2 : idealGermsOfAffineOpen M I x U hx ⊆ NormalizedBlowupModels.idealGermsInField M I x := fun z hz =>
    Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hx, hz⟩⟩
  apply le_antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h1)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono h2)

theorem isLocalSubalgebra_stalkSubalgebra (hPL : ModelPointIsLocal k) (x : S) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra (M.stalkSubalgebra x) :=
  (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 (hPL K S M x)).1

theorem not_mem_support_of_one_mem_idealOfSheaf (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (x : S)
    (h1 : (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x)) : x ∉ I.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen M hDU hPL I x ⟨U, hU⟩ hxU] at h1
  intro hs
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU] at hs
  have hsub : idealGermsOfAffineOpen M I x ⟨U, hU⟩ hxU ⊆ nonUnitsIn (M.stalkSubalgebra x) := by
    rintro _ ⟨a, ha, rfl⟩
    refine stalkToField_mem_nonUnitsIn M (a := (S.presheaf.germ U x hxU).hom a) fun hu => ?_
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp hs a ha ((S.mem_basicOpen a x hxU).mpr hu)
  have h1' : (1 : K) ∈ nonUnitsIn (M.stalkSubalgebra x) := by
    rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self (isLocalSubalgebra_stalkSubalgebra M hPL x)]
    exact Submodule.span_mono hsub h1
  exact h1'.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
end
end BlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end IdealGermsOfAffineOpen

section BlowupModelDominatesPrincipal

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace BlowupModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem dominates_blowupModel_stalkSubalgebra (x' : S') : Dominates ((blowupModel M f U0 hU0).stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  let β : S.presheaf.stalk (f.base x') →+* (blowupModel M f U0 hU0).stalkSubalgebra x' :=
    (VarietyCharts.stalkEquiv (blowupModel M f U0 hU0) x').toRingHom.comp (f.stalkMap x').hom
  have : IsLocalHom β := ⟨fun a ha => by
    have h2 : IsUnit ((f.stalkMap x').hom a) := by
      have := ha.map (VarietyCharts.stalkEquiv (blowupModel M f U0 hU0) x').symm.toRingHom
      simpa [β] using this
    exact IsLocalHom.map_nonunit _ h2⟩
  exact dominates_of_stalk_hom M β (fun a => isCompatible_blowupModel M f U0 hU0 x' a)

theorem germ_appLE_apply (V : S.Opens) (W : S'.Opens) (e : W ≤ f ⁻¹ᵁ V) (x' : S') (hx : x' ∈ W) (a : Γ(S, V)) :
    (S'.presheaf.germ W x' hx).hom ((f.appLE V W e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx)).hom a) := by
  have k : f.appLE V W e ≫ S'.presheaf.germ W x' hx =
      S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx) ≫ f.stalkMap x' := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res, Scheme.Hom.germ_stalkMap]
  exact ConcreteCategory.congr_hom k a

omit [IsIntegral S'] in
theorem germ_map_apply {X : Scheme.{u}} (W1 W2 : X.Opens) (i : W1 ⟶ W2) (x : X) (hx1 : x ∈ W1) (a : Γ(X, W2)) :
    (X.presheaf.germ W1 x hx1).hom ((X.presheaf.map i.op).hom a) = (X.presheaf.germ W2 x (i.le hx1)).hom a := by
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

theorem exists_spanIn_idealOfSheaf_eq_singleton (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x' : S') : ∃ t ∈ M.idealOfSheaf I (M.stalkSubalgebra (f.base x')), t ≠ 0 ∧
      spanIn ((blowupModel M f U0 hU0).stalkSubalgebra x') (M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) = spanIn ((blowupModel M f U0 hU0).stalkSubalgebra x') {t} := by
  obtain ⟨W, g, hxW, hg, hgen⟩ := hf.1 x'
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x')) isOpen_univ
  obtain ⟨_, ⟨W', hW', rfl⟩, hxW', hW'sub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (show x' ∈ ((W : S'.Opens) ⊓ f ⁻¹ᵁ V : S'.Opens) from ⟨hxW, hxV⟩) ((W : S'.Opens) ⊓ f ⁻¹ᵁ V).isOpen
  let Wa : S'.affineOpens := ⟨W', hW'⟩
  have hWW : Wa ≤ W := fun y hy => (hW'sub hy).1
  have e : W' ≤ f ⁻¹ᵁ V := fun y hy => (hW'sub hy).2
  set P := (blowupModel M f U0 hU0).stalkSubalgebra x'
  let ρ : Γ(S', W') →+* P := (VarietyCharts.stalkEquiv (blowupModel M f U0 hU0) x').toRingHom.comp (S'.presheaf.germ W' x' hxW').hom
  have h1 : (I.comap f).ideal Wa = Ideal.span {(S'.presheaf.map (homOfLE hWW).op).hom g} := by
    rw [← (I.comap f).map_ideal hWW, hgen, Ideal.map_span, Set.image_singleton]
  have h2 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨V, hV⟩ Wa e
  have h3 : Ideal.map (ρ.comp (f.appLE V W' e).hom) (I.ideal ⟨V, hV⟩) =
      Ideal.span {ρ ((S'.presheaf.map (homOfLE hWW).op).hom g)} := by
    rw [← Ideal.map_map, ← h2, h1, Ideal.map_span, Set.image_singleton]
  have hs := spanIn_image_eq_map_span P (ρ.comp (f.appLE V W' e).hom) (SetLike.coe (I.ideal ⟨V, hV⟩))
  rw [Ideal.span_eq, h3] at hs
  have hs2 := spanIn_image_eq_map_span P (RingHom.id P) {ρ ((S'.presheaf.map (homOfLE hWW).op).hom g)}
  rw [Set.image_singleton, Ideal.map_id, RingHom.id_apply] at hs2
  rw [← hs2] at hs
  have himg : (fun a => ((ρ.comp (f.appLE V W' e).hom) a : K)) '' SetLike.coe (I.ideal ⟨V, hV⟩) =
      idealGermsOfAffineOpen M I (f.base x') ⟨V, hV⟩ hxV := by
    apply Set.image_congr
    intro a _
    show VarietyCharts.stalkToField (blowupModel M f U0 hU0) x' ((S'.presheaf.germ W' x' hxW').hom ((f.appLE V W' e).hom a)) = _
    rw [germ_appLE_apply f V W' e x' hxW' a]
    exact isCompatible_blowupModel M f U0 hU0 x' _
  rw [himg] at hs
  have hγ : ((ρ ((S'.presheaf.map (homOfLE hWW).op).hom g) : P) : K) ≠ 0 := by
    intro h0
    have hg0 : g ≠ 0 := by
      intro hz
      have : Nontrivial Γ(S', (W : S'.Opens)) := by
        have : Nonempty (W : S'.Opens) := ⟨⟨x', hxW⟩⟩
        infer_instance
      exact (nonZeroDivisors.ne_zero hg) hz
    apply hg0
    have h0' : VarietyCharts.stalkToField (blowupModel M f U0 hU0) x' ((S'.presheaf.germ W x' hxW).hom g) = 0 := by
      rw [← h0]
      show _ = VarietyCharts.stalkToField (blowupModel M f U0 hU0) x' ((S'.presheaf.germ W' x' hxW').hom
        ((S'.presheaf.map (homOfLE hWW).op).hom g))
      exact congrArg _ (germ_map_apply W' W (homOfLE (show W' ≤ (W : S'.Opens) from hWW)) x' hxW' g).symm
    have h0'' := VarietyCharts.stalkToField_injective (blowupModel M f U0 hU0) x' (h0'.trans (map_zero _).symm)
    exact germ_injective_of_isIntegral S' x' hxW (h0''.trans (map_zero _).symm)
  have hidl := idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen M hDU hPL I (f.base x') ⟨V, hV⟩ hxV
  have hsub : M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) ⊆ P := by
    rw [hidl]; exact (NormalizedBlowupModels.spanIn_subset (idealGermsOfAffineOpen_subset M I _ _ hxV)).trans (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x').1
  have hspan : spanIn P (M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) = spanIn P {((ρ ((S'.presheaf.map (homOfLE hWW).op).hom g) : P) : K)} := by
    rw [hidl, NormalizedBlowupModels.spanIn_spanIn_of_le (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x').1, hs]
  obtain ⟨t, ht, ht0, hteq⟩ := exists_mem_spanIn_eq_singleton_of_principal (isLocalSubalgebra_stalkSubalgebra (blowupModel M f U0 hU0) hPL x') hsub hγ hspan
  exact ⟨t, ht, ht0, hteq⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem idealOfSheaf_subset_stalkSubalgebra (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (x : S) :
    M.idealOfSheaf I (M.stalkSubalgebra x) ⊆ M.stalkSubalgebra x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen M hDU hPL I x ⟨U, hU⟩ hxU]
  exact NormalizedBlowupModels.spanIn_subset (idealGermsOfAffineOpen_subset M I x _ hxU)

omit [IsIntegral S] in
theorem spanIn_eq_singleton_of_subset {L : Subalgebra k K} {J : Set K} {t : K} (hJ : J ⊆ spanIn L {t}) (ht : t ∈ J) :
    spanIn L J = spanIn L {t} := by
  apply le_antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hJ)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono (Set.singleton_subset_iff.mpr ht))

omit [IsIntegral S] in
theorem subset_spanIn_singleton_of_adjoin_le {L : Subalgebra k K} {R : Set K} {J : Set K} {t : K} (ht0 : t ≠ 0)
    (hT : Algebra.adjoin k (R ∪ (fun f => f / t) '' J) ≤ L) : J ⊆ spanIn L {t} := by
  intro z hz
  have hzt : z / t ∈ L := hT (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))
  have e : z = (⟨z / t, hzt⟩ : L) • t := by
    rw [Subalgebra.smul_def]; exact (div_mul_cancel₀ z ht0).symm
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem exists_dominates_blowupModel_of_spanIn_eq_singleton (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Dominates L (M.stalkSubalgebra x)) (t : K) (ht : t ∈ L) (ht0 : t ≠ 0)
    (hsp : spanIn L (M.idealOfSheaf I (M.stalkSubalgebra x)) = spanIn L {t}) :
    ∃ y' : S', f.base y' = x ∧ Dominates L ((blowupModel M f U0 hU0).stalkSubalgebra y') := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine exists_dominates_blowupModel_of_map_eq_span_singleton M f U0 hU0 I hf x L hd ⟨V, hV⟩ hxV ⟨t, ht⟩ ht0 (map_eq_span_singleton_of_spanIn_eq L _ _ _ ?_)
  show spanIn L (idealGermsOfAffineOpen M I x ⟨V, hV⟩ hxV) = _
  rw [← NormalizedBlowupModels.spanIn_spanIn_of_le hd.1, ← idealOfSheaf_eq_spanIn_idealGermsOfAffineOpen M hDU hPL I x ⟨V, hV⟩ hxV, hsp]
end
end BlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end BlowupModelDominatesPrincipal

section BlowupModelSpace

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace BlowupModels

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [IsProper f]

theorem blowupModel_space_subset_blowup (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    (blowupModel M f U0 hU0).space ⊆ blowup M.space (M.idealOfSheaf I) := by
  rintro _ ⟨x', rfl⟩
  obtain ⟨t, htJ, ht0, hteq⟩ := exists_spanIn_idealOfSheaf_eq_singleton M f U0 hU0 hDU hPL I hf x'
  have hJ : M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) ⊆ spanIn ((blowupModel M f U0 hU0).stalkSubalgebra x') {t} := fun z hz => by
    rw [← hteq]; exact Submodule.subset_span hz
  have hTR' := adjoin_div_le (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x').1 ht0 hJ
  have hlocR' := isLocalSubalgebra_stalkSubalgebra (blowupModel M f U0 hU0) hPL x'
  obtain ⟨R0, ⟨hR0, hdom0⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.existsUnique_mem_spec_dominates hlocR' hTR'
  have hStalkLeAdjoin : M.stalkSubalgebra (f.base x') ≤ Algebra.adjoin k ((M.stalkSubalgebra (f.base x') : Set K) ∪
      (fun g => g / t) '' M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hd0 : Dominates R0 (M.stalkSubalgebra (f.base x')) := dominates_of_mem_spec_of_dominates hStalkLeAdjoin hR0 hdom0 (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x')
  have : IsLocalRing R0 := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hR0).1
  have hJ0 : spanIn R0 (M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) = spanIn R0 {t} :=
    spanIn_eq_singleton_of_subset (subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hR0)) htJ
  have htR0 : t ∈ R0 := hd0.1 (idealOfSheaf_subset_stalkSubalgebra M hDU hPL I _ htJ)
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_blowupModel_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ R0 hd0 t htR0 ht0 hJ0
  have hxy : x' = y' := hDU K S' (blowupModel M f U0 hU0) ((blowupModel M f U0 hU0).stalkSubalgebra x') x' y'
    (hPL K S' (blowupModel M f U0 hU0) x') (NormalizedBlowupModels.dominates_refl _) (NormalizedBlowupModels.dominates_trans hdy hdom0)
  subst hxy
  have hR0eq : R0 = (blowupModel M f U0 hU0).stalkSubalgebra x' := le_antisymm hdom0.1 hdy.1
  exact ⟨M.stalkSubalgebra (f.base x'), ⟨f.base x', rfl⟩, t, htJ, ht0, hR0eq ▸ hR0, dominates_blowupModel_stalkSubalgebra M f U0 hU0 x'⟩

theorem blowup_subset_blowupModel_space (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) :
    blowup M.space (M.idealOfSheaf I) ⊆ (blowupModel M f U0 hU0).space := by
  rintro R' ⟨_, ⟨x, rfl⟩, t, htJ, ht0, hspec, hdR⟩
  have : IsLocalRing R' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hspec).1
  have hJR' := subset_spanIn_singleton_of_adjoin_le ht0 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hspec)
  have hsp := spanIn_eq_singleton_of_subset hJR' htJ
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_blowupModel_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf x R' hdR t
    (hdR.1 (idealOfSheaf_subset_stalkSubalgebra M hDU hPL I x htJ)) ht0 hsp
  subst hfy
  obtain ⟨t', ht'J, -, ht'eq⟩ := exists_spanIn_idealOfSheaf_eq_singleton M f U0 hU0 hDU hPL I hf y'
  have hJQ : M.idealOfSheaf I (M.stalkSubalgebra (f.base y')) ⊆ spanIn ((blowupModel M f U0 hU0).stalkSubalgebra y') {t'} := fun z hz => by
    rw [← ht'eq]; exact Submodule.subset_span hz
  have hQ := isLocalSubalgebra_stalkSubalgebra (blowupModel M f U0 hU0) hPL y'
  have hJQt := subset_spanIn_singleton_of_dominates hQ hdy ht'J htJ ht0 hJQ hJR'
  have hTQ := adjoin_div_le (dominates_blowupModel_stalkSubalgebra M f U0 hU0 y').1 ht0 hJQt
  exact ⟨y', (eq_of_mem_spec_of_le_of_dominates hspec hTQ hdy hQ).symm⟩

theorem blowupModel_stalkSubalgebra_eq_of_one_mem (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I) (x' : S')
    (h1 : (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra (f.base x'))) : (blowupModel M f U0 hU0).stalkSubalgebra x' = M.stalkSubalgebra (f.base x') := by
  have : IsLocalRing (M.stalkSubalgebra (f.base x')) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 (isLocalSubalgebra_stalkSubalgebra M hPL _)
  have hJ : M.idealOfSheaf I (M.stalkSubalgebra (f.base x')) ⊆ spanIn (M.stalkSubalgebra (f.base x')) {1} := by
    intro z hz
    have hz' := idealOfSheaf_subset_stalkSubalgebra M hDU hPL I _ hz
    have e : z = (⟨z, hz'⟩ : M.stalkSubalgebra (f.base x')) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨y', hfy, hdy⟩ := exists_dominates_blowupModel_of_spanIn_eq_singleton M f U0 hU0 hDU hPL I hf _ _ (NormalizedBlowupModels.dominates_refl _) 1 (one_mem _)
    one_ne_zero (spanIn_eq_singleton_of_subset hJ h1)
  have hxy : x' = y' := hDU K S' (blowupModel M f U0 hU0) ((blowupModel M f U0 hU0).stalkSubalgebra x') x' y'
    (hPL K S' (blowupModel M f U0 hU0) x') (NormalizedBlowupModels.dominates_refl _) (NormalizedBlowupModels.dominates_trans hdy (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x'))
  subst hxy
  exact le_antisymm hdy.1 (dominates_blowupModel_stalkSubalgebra M f U0 hU0 x').1

omit [IsIntegral S'] [IsIso (f ∣_ U0)] [IsProper f] in
theorem isIso_restrict_of_one_mem_idealOfSheaf (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) (I : S.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f I)
    (V : S.Opens) (hV : ∀ x ∈ V, (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x)) : IsIso (f ∣_ V) := by
  have h1 := hf.restrict V
  rw [Desingularization.Blowup.comap_eq_top_of_notMem_support V.ι I (fun x => by
    show x.1 ∉ I.support
    exact not_mem_support_of_one_mem_idealOfSheaf M hDU hPL I x.1 (hV x.1 x.2))] at h1
  exact h1.isIso_of_top
end
end BlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end BlowupModelSpace

section ExistenceOfBlowupModel

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem existsBlowupModel (k : Type u) [Field k] (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) : ExistsBlowupModel k := by
  intro K _ _ S _ M I hI
  have := M.ft
  have hN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian M.s
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj I
  have hprop : IsProper (Desingularization.Blowup.blowup.proj I) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp : (I.support : Set S) ≠ Set.univ := fun h =>
    BlowupModels.genericPoint_not_mem_support hI (by rw [← SetLike.mem_coe, h]; trivial)
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict S (Desingularization.Blowup.blowup I) (Desingularization.Blowup.blowup.proj I) I hf hsupp
  have := hint
  have := hiso
  refine ⟨Desingularization.Blowup.blowup I, hint, BlowupModels.blowupModel M (Desingularization.Blowup.blowup.proj I) U0 hU0,
    Desingularization.Blowup.blowup.proj I, hprop, BlowupModels.isCompatible_blowupModel M _ U0 hU0, ?_, BlowupModels.dominates_blowupModel_stalkSubalgebra M _ U0 hU0,
    fun x' => ?_, fun x' h1 => BlowupModels.blowupModel_stalkSubalgebra_eq_of_one_mem M _ U0 hU0 hDU hPL I hf x' h1,
    fun V hV => BlowupModels.isIso_restrict_of_one_mem_idealOfSheaf M _ hDU hPL I hf V hV⟩
  · exact Set.Subset.antisymm (BlowupModels.blowupModel_space_subset_blowup M _ U0 hU0 hDU hPL I hf)
      (BlowupModels.blowup_subset_blowupModel_space M _ U0 hU0 hDU hPL I hf)
  · obtain ⟨t, -, -, hteq⟩ := BlowupModels.exists_spanIn_idealOfSheaf_eq_singleton M _ U0 hU0 hDU hPL I hf x'
    refine ⟨t, ?_⟩
    rw [NormalizedBlowupModels.pullback_eq_spanIn_of_dominates M hDU (hPL K _ _ x') (BlowupModels.dominates_blowupModel_stalkSubalgebra M _ U0 hU0 x')]
    exact hteq
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end ExistenceOfBlowupModel

end
