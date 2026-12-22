module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ValuationRingDomination
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SeparatedValuativeCriterion
public import Desingularization.HironakaResolution.Schemes.IdealSheafData

@[expose] public section

section IdealSheafOfIdeal

section SectionsSubalgebra

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem genericPoint_mem_of_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) = (S.presheaf.germ U (genericPoint S) (genericPoint_mem_of_mem hx)).hom a := by
  rw [stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

noncomputable def sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) hη).hom

theorem stalkToField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem_of_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]; rw [stalkToFunctionField_germ]

theorem sectionsToField_injective (U : S.Opens) (hη : genericPoint S ∈ U) : Function.Injective (sectionsToField M U hη) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hη)

theorem sectionsToField_map {U V : S.Opens} (h : V ≤ U) (hη : genericPoint S ∈ V) (a : Γ(S, U)) :
    sectionsToField M V hη ((S.presheaf.map (homOfLE h).op).hom a) = sectionsToField M U (h hη) a := by
  simp only [sectionsToField, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) (c : k) :
    algebraMap k K c ∈ (sectionsToField M U hη).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  rw [sectionsToField_map M le_top hη]; rfl

noncomputable def sectionsSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U hη).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U hη }

theorem mem_sectionsSubalgebra {U : S.Opens} {hη : genericPoint S ∈ U} {y : K} : y ∈ sectionsSubalgebra M U hη ↔ ∃ a, sectionsToField M U hη a = y := Iff.rfl

theorem mem_stalkSubalgebra {x : S} {y : K} : y ∈ M.stalkSubalgebra x ↔ ∃ z, stalkToField M x z = y := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
    | algebraMap c =>
      rw [← M.kcomp c]
      exact ⟨(S.presheaf.germ ⊤ x (show x ∈ (⊤ : S.Opens) from trivial)).hom
        (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)),
        (stalkToField_germ M x ⊤ (show x ∈ (⊤ : S.Opens) from trivial) _).trans rfl⟩
    | add a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, map_add _ _ _⟩
    | mul a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z * w, map_mul _ _ _⟩
  · rintro ⟨z, rfl⟩; exact Algebra.subset_adjoin ⟨z, rfl⟩

theorem sectionsToField_mem_stalkSubalgebra {U : S.Opens} {x : S} (hx : x ∈ U) (a : Γ(S, U)) : sectionsToField M U (genericPoint_mem_of_mem hx) a ∈ M.stalkSubalgebra x :=
  (mem_stalkSubalgebra M).2 ⟨_, stalkToField_germ M x U hx a⟩

theorem sectionsSubalgebra_le_stalkSubalgebra {U : S.Opens} {x : S} (hx : x ∈ U) : sectionsSubalgebra M U (genericPoint_mem_of_mem hx) ≤ M.stalkSubalgebra x := by
  rintro y ⟨a, rfl⟩; exact sectionsToField_mem_stalkSubalgebra M hx a

end SectionSubalgebras

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem sectionsToField_ne_zero {U : S.Opens} (hη : genericPoint S ∈ U) {b : Γ(S, U)} (hb : b ≠ 0) : sectionsToField M U hη b ≠ 0 :=
  fun h => hb (sectionsToField_injective M U hη (h.trans (map_zero _).symm))

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem fromSpec_mem (y : PrimeSpectrum Γ(S, U)) : hU.fromSpec y ∈ U :=
  hU.range_fromSpec.subset ⟨y, rfl⟩

theorem exists_mul_eq_of_mem_stalkSubalgebra_fromSpec (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {r : K}
    (hr : r ∈ M.stalkSubalgebra (hU.fromSpec y)) :
    ∃ a b, b ∉ y.asIdeal ∧ r * sectionsToField M U (genericPoint_mem_of_mem hy) b = sectionsToField M U (genericPoint_mem_of_mem hy) a := by
  obtain ⟨z, rfl⟩ := (mem_stalkSubalgebra M).1 hr
  have hL := hU.isLocalization_stalk' y hy
  obtain ⟨⟨a, b⟩, e⟩ := hL.toIsLocalizationMap.surj z
  have e' : z * (S.presheaf.germ U _ hy).hom b = (S.presheaf.germ U _ hy).hom a := e
  refine ⟨a, b, b.2, ?_⟩
  rw [← stalkToField_germ M _ U hy, ← stalkToField_germ M _ U hy, ← map_mul, e']

theorem inv_sectionsToField_mem_stalkSubalgebra (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {b : Γ(S, U)} (hb : b ∉ y.asIdeal) :
    (sectionsToField M U (genericPoint_mem_of_mem hy) b)⁻¹ ∈ M.stalkSubalgebra (hU.fromSpec y) := by
  have hL := hU.isLocalization_stalk' y hy
  have hu : IsUnit ((S.presheaf.germ U _ hy).hom b) := hL.toIsLocalizationMap.map_units ⟨b, hb⟩
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine (mem_stalkSubalgebra M).2 ⟨w, ?_⟩
  have := congrArg (stalkToField M _) hw
  rw [map_mul, map_one, stalkToField_germ] at this
  exact (inv_eq_of_mul_eq_one_right this).symm

theorem mem_span_sectionsSubalgebra_of_forall_mem_spanIn (hη : genericPoint S ∈ U) {T : Set K} {r : K}
    (h : ∀ x (hx : x ∈ U), r ∈ spanIn (M.stalkSubalgebra x) T) : r ∈ Submodule.span (sectionsSubalgebra M U hη) T := by
  set N := Submodule.span (sectionsSubalgebra M U hη) T
  let c : Ideal Γ(S, U) :=
    { carrier := {b | sectionsToField M U hη b * r ∈ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, add_mul] at *; exact N.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] at *
        exact N.smul_mem (⟨sectionsToField M U hη a, ⟨a, rfl⟩⟩ : sectionsSubalgebra M U hη) hb }
  by_contra hr
  have hc : c ≠ ⊤ := fun e => hr (by
    have h1 : (1 : Γ(S, U)) ∈ c := e ▸ Submodule.mem_top
    simpa [c] using h1)
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  let y : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := fromSpec_mem hU y
  have h1m : (1 : Γ(S, U)) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ w ∈ Submodule.span (M.stalkSubalgebra (hU.fromSpec y)) T, ∃ b ∉ m, sectionsToField M U hη b * w ∈ N := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht => exact ⟨1, h1m, by simpa using Submodule.subset_span ht⟩
    | zero => exact ⟨1, h1m, by simp⟩
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁, e₁⟩ := ih₁; obtain ⟨b₂, hb₂, e₂⟩ := ih₂
      refine ⟨b₁ * b₂, fun h => (hm.isPrime.mem_or_mem h).elim hb₁ hb₂, ?_⟩
      have : sectionsToField M U hη (b₁ * b₂) * (w₁ + w₂) =
          sectionsToField M U hη b₂ * (sectionsToField M U hη b₁ * w₁) + sectionsToField M U hη b₁ * (sectionsToField M U hη b₂ * w₂) := by rw [map_mul]; ring
      rw [this]
      exact N.add_mem (N.smul_mem (⟨_, ⟨b₂, rfl⟩⟩ : sectionsSubalgebra M U hη) e₁) (N.smul_mem (⟨_, ⟨b₁, rfl⟩⟩ : sectionsSubalgebra M U hη) e₂)
    | smul s w _ ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨a', b', hb', e'⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy s.2
      refine ⟨b' * b, fun h => (hm.isPrime.mem_or_mem h).elim hb' hb, ?_⟩
      have : sectionsToField M U hη (b' * b) * (s • w) = sectionsToField M U hη a' * (sectionsToField M U hη b * w) := by
        rw [map_mul, ← e', Subalgebra.smul_def]; ring
      rw [this]
      exact N.smul_mem (⟨_, ⟨a', rfl⟩⟩ : sectionsSubalgebra M U hη) e
  obtain ⟨b, hb, hbr⟩ := key r (h _ hy)
  exact hb (hcm hbr)

end
end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end SectionsSubalgebra

section StalkSubalgebraLocalization

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def sectionsEquivSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) ≃+* sectionsSubalgebra M U hη :=
  RingEquiv.ofBijective ((sectionsToField M U hη).codRestrict (sectionsSubalgebra M U hη) (fun a => ⟨a, rfl⟩))
    ⟨fun a b h => sectionsToField_injective M U hη (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_sectionsEquivSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) (a : Γ(S, U)) :
    ((sectionsEquivSubalgebra M U hη a : sectionsSubalgebra M U hη) : K) = sectionsToField M U hη a := rfl

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem stalkSubalgebra_eq_localizationAt (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) :
    M.stalkSubalgebra (hU.fromSpec y) = localizationAt (sectionsSubalgebra M U (genericPoint_mem_of_mem hy)) (y.asIdeal.comap (sectionsEquivSubalgebra M U (genericPoint_mem_of_mem hy)).symm) := by
  ext r
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt (Ideal.comap_isPrime _ _)]
  constructor
  · intro hr
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy hr
    refine ⟨sectionsEquivSubalgebra M U _ a, sectionsEquivSubalgebra M U _ b, by simpa [Ideal.mem_comap] using hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ y.asIdeal.zero_mem)
    rw [coe_sectionsEquivSubalgebra, coe_sectionsEquivSubalgebra, ← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb0)]
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : (sectionsEquivSubalgebra M U (genericPoint_mem_of_mem hy)).symm b ∉ y.asIdeal := hb
    have h1 : ((b : sectionsSubalgebra M U (genericPoint_mem_of_mem hy)) : K) = sectionsToField M U (genericPoint_mem_of_mem hy) ((sectionsEquivSubalgebra M U (genericPoint_mem_of_mem hy)).symm b) := by
      rw [← coe_sectionsEquivSubalgebra, RingEquiv.apply_symm_apply]
    rw [div_eq_mul_inv, h1]
    exact mul_mem (sectionsSubalgebra_le_stalkSubalgebra M (fromSpec_mem hU y) a.2) (inv_sectionsToField_mem_stalkSubalgebra M hU y hy hb')

theorem stalkSubalgebra_mem_spec {x : S} (hx : x ∈ U) : M.stalkSubalgebra x ∈ spec (sectionsSubalgebra M U (genericPoint_mem_of_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.stalkSubalgebra z ∈ spec (sectionsSubalgebra M U (genericPoint_mem_of_mem hz)) →
      M.stalkSubalgebra x ∈ spec (sectionsSubalgebra M U (genericPoint_mem_of_mem hx)) := by rintro z hz rfl h; exact h
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, stalkSubalgebra_eq_localizationAt M hU _ hy⟩

theorem exists_stalkSubalgebra_eq_of_mem_spec (hη : genericPoint S ∈ U) {R : Subalgebra k K} (hR : R ∈ spec (sectionsSubalgebra M U hη)) :
    ∃ x ∈ U, M.stalkSubalgebra x = R := by
  obtain ⟨P, hP, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨P.comap (sectionsEquivSubalgebra M U hη), Ideal.comap_isPrime _ _⟩
  refine ⟨hU.fromSpec y, fromSpec_mem hU y, ?_⟩
  rw [stalkSubalgebra_eq_localizationAt M hU y (fromSpec_mem hU y)]
  have : y.asIdeal.comap (sectionsEquivSubalgebra M U hη).symm = P := by
    ext b
    show (sectionsEquivSubalgebra M U hη).symm b ∈ P.comap (sectionsEquivSubalgebra M U hη) ↔ b ∈ P
    rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  exact congrArg _ this

theorem exists_mul_eq_of_mem_stalkSubalgebra {x : S} (hx : x ∈ U) {r : K} (hr : r ∈ M.stalkSubalgebra x) :
    ∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem_of_mem hx) b = sectionsToField M U (genericPoint_mem_of_mem hx) a := by
  have key : ∀ z (hz : z ∈ U), z = x → r ∈ M.stalkSubalgebra z →
      (∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem_of_mem hz) b = sectionsToField M U (genericPoint_mem_of_mem hz) a) →
      ∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem_of_mem hx) b = sectionsToField M U (genericPoint_mem_of_mem hx) a := by rintro z hz rfl _ h; exact h
  have e := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  have hr' : r ∈ M.stalkSubalgebra (hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩)) := by rw [e]; exact hr
  refine key _ hy e hr' ?_
  obtain ⟨a, b, hb, e'⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU _ hy hr'
  exact ⟨a, b, fun h => hb (h ▸ Ideal.zero_mem _), e'⟩

end
end SectionSubalgebras

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem functionFieldHom_mem_stalkSubalgebra_genericPoint (w : S.functionField) : M.φ w ∈ M.stalkSubalgebra (genericPoint S) := by
  have h : stalkToFunctionField (genericPoint S) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  refine (mem_stalkSubalgebra M).2 ⟨w, ?_⟩
  simp only [stalkToField, RingHom.comp_apply, h]; rfl

theorem le_preimage_structureMorphism_top (U : S.Opens) : U ≤ M.s ⁻¹ᵁ ⊤ := fun _ _ => trivial

theorem sectionsToField_structureMorphism_appLE (U : S.Opens) (hη : genericPoint S ∈ U) (c : k) :
    sectionsToField M U hη ((M.s.appLE ⊤ U (le_preimage_structureMorphism_top M U)).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      algebraMap k K c := by
  rw [← M.kcomp c, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, sectionsToField_map]
  rfl

theorem isIntegral_mono {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top

theorem isAffineChart_sectionsSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    (hN : ∀ x : S, ∀ z : K, IsIntegral (M.stalkSubalgebra x) z → z ∈ M.stalkSubalgebra x) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (sectionsSubalgebra M U hη) := by
  refine ⟨?_, ?_, ?_⟩
  · have hft : (M.s.appLE ⊤ U (le_preimage_structureMorphism_top M U)).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (le_preimage_structureMorphism_top M U)
    let ι : k →+* Γ(S, U) := (M.s.appLE ⊤ U (le_preimage_structureMorphism_top M U)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun t =>
      ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom t, by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl⟩
    have hι : ι.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ hsurj)
    letI : Algebra k Γ(S, U) := ι.toAlgebra
    haveI : Algebra.FiniteType k Γ(S, U) := hι
    let f : Γ(S, U) →ₐ[k] K := { sectionsToField M U hη with commutes' := fun c => sectionsToField_structureMorphism_appLE M U hη c }
    have hA : sectionsSubalgebra M U hη = f.range := by ext z; exact Iff.rfl
    rw [hA, ← Algebra.map_top]
    exact (Algebra.FiniteType.out).map f
  · intro z
    obtain ⟨w, rfl⟩ := M.bij.2 z
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra M hU hη (functionFieldHom_mem_stalkSubalgebra_genericPoint M w)
    exact ⟨sectionsToField M U hη a, ⟨a, rfl⟩, sectionsToField M U hη b, ⟨b, rfl⟩, sectionsToField_ne_zero M _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb)]⟩
  · intro z hz
    have h1 : ∀ x (hx : x ∈ U), z ∈ spanIn (M.stalkSubalgebra x) {1} := fun x hx => by
      have hzx : z ∈ M.stalkSubalgebra x := hN x z (isIntegral_mono (sectionsSubalgebra_le_stalkSubalgebra M hx) hz)
      exact Submodule.mem_span_singleton.2 ⟨⟨z, hzx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_span_sectionsSubalgebra_of_forall_mem_spanIn M hU hη h1)
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2

end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end StalkSubalgebraLocalization

section SectionIdeal

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem mem_stalkSubalgebra_of_isIntegral (hV : IsNormalSeparatedVariety M.space) (x : S) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) : z ∈ M.stalkSubalgebra x := by
  obtain ⟨⟨s, -, -, hs, hW⟩, -⟩ := hV
  have hx : M.stalkSubalgebra x ∈ M.space := ⟨x, rfl⟩
  rw [hW] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨B, hB, P, hP, e⟩ := hx
  rw [e] at hz ⊢
  exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt_of_isIntegral hP (hs B hB).2.2 z hz

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨V, hV, hxV⟩

theorem exists_finite_generators_sectionsSubalgebra (J : IdealSheaf k K) (hV : IsNormalSeparatedVariety M.space) (hJ : IsCoherentIdeal M.space J) {U : S.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint S ∈ U) : ∃ T : Set K, T.Finite ∧ T ⊆ sectionsSubalgebra M U hη ∧ (∃ f ∈ T, f ≠ 0) ∧
      ∀ x ∈ U, J (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T := by
  obtain ⟨T, hTf, hTA, hT0, hTSpansJ⟩ := hJ (sectionsSubalgebra M U hη) (isAffineChart_sectionsSubalgebra M hU hη (mem_stalkSubalgebra_of_isIntegral M hV))
    (fun R hR => by
      obtain ⟨x, -, e⟩ := exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
      exact ⟨x, e⟩)
  exact ⟨T, hTf, hTA, hT0, fun x hx => hTSpansJ _ (stalkSubalgebra_mem_spec M hU hx)⟩

theorem mem_span_preimage_of_mem_span {U : S.Opens} (hη : genericPoint S ∈ U) {T : Set K} (hT : T ⊆ sectionsSubalgebra M U hη) {a : Γ(S, U)}
    (h : sectionsToField M U hη a ∈ Submodule.span (sectionsSubalgebra M U hη) T) : a ∈ Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  have key : ∀ w ∈ Submodule.span (sectionsSubalgebra M U hη) T, ∃ b ∈ Ideal.span (sectionsToField M U hη ⁻¹' T), sectionsToField M U hη b = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨b, hb⟩ := hT ht
      exact ⟨b, Ideal.subset_span (show sectionsToField M U hη b ∈ T from hb ▸ ht), hb⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add w₁ w₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, m₁, e₁⟩ := h₁
      obtain ⟨b₂, m₂, e₂⟩ := h₂
      exact ⟨b₁ + b₂, add_mem m₁ m₂, by rw [map_add, e₁, e₂]⟩
    | smul r w _ ih =>
      obtain ⟨b, m, e⟩ := ih
      obtain ⟨c, hc⟩ := r.2
      exact ⟨c * b, Ideal.mul_mem_left _ _ m, by rw [map_mul, hc, e, Subalgebra.smul_def, smul_eq_mul]⟩
  obtain ⟨b, hb, e⟩ := key _ h
  rwa [sectionsToField_injective M U hη e] at hb

variable (J : IdealSheaf k K)

def IsSpanAtEveryPoint : Prop := ∀ x : S, ∃ T : Set K, J (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T

theorem mul_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) {r w : K} (hr : r ∈ M.stalkSubalgebra x) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r * w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hw ⊢
  have h := (Submodule.span (M.stalkSubalgebra x) T).smul_mem (⟨r, hr⟩ : M.stalkSubalgebra x) hw
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem add_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) {r w : K} (hr : r ∈ J (M.stalkSubalgebra x)) (hw : w ∈ J (M.stalkSubalgebra x)) :
    r + w ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT] at hr hw ⊢
  exact (Submodule.span (M.stalkSubalgebra x) T).add_mem hr hw

theorem zero_mem_of_isSpanAtEveryPoint {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (x : S) : (0 : K) ∈ J (M.stalkSubalgebra x) := by
  obtain ⟨T, hT⟩ := hJ x
  rw [hT]
  exact (Submodule.span (M.stalkSubalgebra x) T).zero_mem

def sectionIdeal {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) (U : S.Opens) : Ideal Γ(S, U) where
  carrier := {a | ∀ x (hx : x ∈ U), stalkToField M x ((S.presheaf.germ U x hx).hom a) ∈ J (M.stalkSubalgebra x)}
  add_mem' := fun {a b} ha hb x hx => by rw [map_add, map_add]; exact add_mem_of_isSpanAtEveryPoint M hJ x (ha x hx) (hb x hx)
  zero_mem' := fun x hx => by rw [map_zero, map_zero]; exact zero_mem_of_isSpanAtEveryPoint M hJ x
  smul_mem' := fun a b hb x hx => by
    rw [smul_eq_mul, map_mul, map_mul]
    exact mul_mem_of_isSpanAtEveryPoint M hJ x ((mem_stalkSubalgebra M).2 ⟨_, rfl⟩) (hb x hx)

theorem sectionIdeal_eq_span {J : IdealSheaf k K} (hJ : IsSpanAtEveryPoint M J) {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    {T : Set K} (hT : T ⊆ sectionsSubalgebra M U hη) (hTSpansJ : ∀ x ∈ U, J (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) T) :
    sectionIdeal M hJ U = Ideal.span (sectionsToField M U hη ⁻¹' T) := by
  apply le_antisymm
  · intro a ha
    apply mem_span_preimage_of_mem_span M hη hT
    apply mem_span_sectionsSubalgebra_of_forall_mem_spanIn M hU hη
    intro x hx
    have h := ha x hx
    rwa [stalkToField_germ, hTSpansJ x hx] at h
  · rw [Ideal.span_le]
    intro a ha x hx
    show stalkToField M x _ ∈ _
    rw [stalkToField_germ, hTSpansJ x hx]
    exact Submodule.subset_span ha

end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end SectionIdeal

section IdealSheafOfIdeal

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def idealGenerators (I : S.IdealSheafData) (y : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_idealOfSheaf (I : S.IdealSheafData) (R : Subalgebra k K) (f : K) :
    f ∈ M.idealOfSheaf I R ↔ ∃ y, M.stalkSubalgebra y = R ∧ f ∈ spanIn R (idealGenerators M I y) := Iff.rfl

theorem mem_idealGenerators (I : S.IdealSheafData) (y : S) (z : K) :
    z ∈ idealGenerators M I y ↔ ∃ U : S.affineOpens, ∃ h : y ∈ (U : S.Opens), ∃ a ∈ I.ideal U,
      stalkToField M y ((S.presheaf.germ (U : S.Opens) y h).hom a) = z := by
  simp only [idealGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]; rfl

theorem isSpanAtEveryPoint_of_isCoherentIdeal (J : IdealSheaf k K) (hV : IsNormalSeparatedVariety M.space) (hJ : IsCoherentIdeal M.space J) : IsSpanAtEveryPoint M J := fun x => by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  obtain ⟨T, -, -, -, hT⟩ := exists_finite_generators_sectionsSubalgebra M J hV hJ hU (genericPoint_mem_of_mem hx)
  exact ⟨T, hT x hx⟩

variable {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety M.space) (hJ : IsCoherentIdeal M.space J)

theorem sectionIdeal_map_basicOpen (U : S.affineOpens) (f : Γ(S, U)) :
    (sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U).map (S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom =
      sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) (S.affineBasicOpen f) := by
  by_cases hη : genericPoint S ∈ S.basicOpen f
  · have hηU : genericPoint S ∈ (U : S.Opens) := S.basicOpen_le f hη
    obtain ⟨T, -, hTA, -, hTJ⟩ := exists_finite_generators_sectionsSubalgebra M J hV hJ U.2 hηU
    have hV' : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
    have hTA' : T ⊆ sectionsSubalgebra M (S.basicOpen f) hη := fun t ht => by
      obtain ⟨a, rfl⟩ := hTA ht
      exact ⟨_, sectionsToField_map M (S.basicOpen_le f) hη a⟩
    rw [sectionIdeal_eq_span M _ U.2 hηU hTA hTJ, Ideal.map_span]
    show _ = sectionIdeal M _ (S.basicOpen f)
    rw [sectionIdeal_eq_span M _ hV' hη hTA' (fun x hx => hTJ x (S.basicOpen_le f hx))]
    congr 1
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      show sectionsToField M _ hη _ ∈ T
      rw [sectionsToField_map M (S.basicOpen_le f) hη a]; exact ha
    · intro hb
      obtain ⟨a, ha⟩ := hTA hb
      refine ⟨a, show sectionsToField M _ hηU a ∈ T from ha ▸ hb, sectionsToField_injective M _ hη ?_⟩
      rw [sectionsToField_map M (S.basicOpen_le f) hη a]; exact ha
  · have hb : S.basicOpen f = ⊥ := eq_bot_iff.2 fun x hx => (hη (genericPoint_mem_of_mem hx)).elim
    have hf : f = 0 := (basicOpen_eq_bot_iff f).1 hb
    have h0 : f ∈ sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U := hf ▸ zero_mem _
    have hu : IsUnit ((S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom f) :=
      S.toRingedSpace.isUnit_res_basicOpen f
    show _ = sectionIdeal M _ (S.basicOpen f)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h0) hu]
    exact (eq_top_iff.2 fun a _ x hx => (hη (genericPoint_mem_of_mem hx)).elim).symm

def idealSheaf : S.IdealSheafData where
  ideal U := sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U
  map_ideal_basicOpen U f := sectionIdeal_map_basicOpen M hV hJ U f

end SectionSubalgebras

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end IdealSheafOfIdeal

end IdealSheafOfIdeal

section CompatibleMorphismDomination

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) := Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuativeSeparatedness.stalkToField_injective M x

theorem isUnitIn_stalkToField_iff (x : S) (s : S.presheaf.stalk x) : IsUnitIn (M.stalkSubalgebra x) (stalkToField M x s) ↔ IsUnit s := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨t, ht⟩ := (mem_stalkSubalgebra M).1 hinv
    have h : s * t = 1 := stalkToField_injective M x (by rw [map_mul, map_one, ht, mul_inv_cancel₀ h0])
    exact ⟨⟨s, t, h, by rw [mul_comm]; exact h⟩, rfl⟩
  · intro hs
    obtain ⟨t, hst⟩ := hs.exists_right_inv
    have h1 : stalkToField M x s * stalkToField M x t = 1 := by rw [← map_mul, hst, map_one]
    refine ⟨(mem_stalkSubalgebra M).2 ⟨s, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact (mem_stalkSubalgebra M).2 ⟨t, rfl⟩

theorem spanIn_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') {T : Set K} : spanIn R T ⊆ spanIn R' T := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span ht
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have := Submodule.smul_mem _ (⟨r, h r.2⟩ : R') ha
    rwa [Subalgebra.smul_def] at this ⊢

theorem dominates_trans {O R R' : Subalgebra k K} (h1 : Dominates O R) (h2 : Dominates R R') : Dominates O R' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end

section
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K)
  (f : S' ⟶ S)

theorem stalkToField_stalkMap_of_isCompatible (hC : IsCompatible M M' f) (x' : S') (a : S.presheaf.stalk (f.base x')) :
    stalkToField M' x' ((f.stalkMap x').hom a) = stalkToField M (f.base x') a := hC x' a

theorem dominates_of_isCompatible (hC : IsCompatible M M' f) (x' : S') : Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f.base x')) := by
  constructor
  · intro r hr
    obtain ⟨s, rfl⟩ := (mem_stalkSubalgebra M).1 hr
    exact (mem_stalkSubalgebra M').2 ⟨_, stalkToField_stalkMap_of_isCompatible M M' f hC x' s⟩
  · rintro r ⟨hr, hnu⟩
    obtain ⟨s, rfl⟩ := (mem_stalkSubalgebra M).1 hr
    rw [isUnitIn_stalkToField_iff] at hnu
    rw [← stalkToField_stalkMap_of_isCompatible M M' f hC x' s]
    refine ⟨(mem_stalkSubalgebra M').2 ⟨_, rfl⟩, ?_⟩
    rw [isUnitIn_stalkToField_iff]
    exact fun hu => hnu ((isUnit_map_iff (f.stalkMap x').hom s).1 hu)

theorem eq_base_of_dominates (y : S) (x' : S') (hC : IsCompatible M M' f) (h : Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra y)) : y = f.base x' := by
  obtain ⟨O, hO, hd⟩ := ValuativeSeparatedness.exists_valuationSubalgebra_dominates_stalkSubalgebra M' x'
  exact eq_of_valuationRing_dominates k K S M y (f.base x') O hO (dominates_trans hd h) (dominates_trans hd (dominates_of_isCompatible M M' f hC x'))

theorem germ_appLE_eq_stalkMap_germ {V : S.Opens} {U' : S'.Opens} (e : U' ≤ f ⁻¹ᵁ V) {x' : S'} (hx' : x' ∈ U') (a : Γ(S, V)) :
    (S'.presheaf.germ U' x' hx').hom ((f.appLE V U' e).hom a) =
      (f.stalkMap x').hom ((S.presheaf.germ V (f.base x') (show f.base x' ∈ V from e hx')).hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
    ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

end
end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end CompatibleMorphismDomination

section PullbackIdealSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace SectionSubalgebras

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K)
  (f : S' ⟶ S)

theorem stalkToField_germ_mem_span_of_mem_map (hC : IsCompatible M M' f) (I : S.IdealSheafData) (y' : S') {V : S.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hyW : y' ∈ W) {b : Γ(S', W)}
    (hb : b ∈ (I.ideal ⟨V, hV⟩).map (f.appLE V W hWV).hom) :
    stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom b) ∈ Submodule.span (M'.stalkSubalgebra y') (idealGenerators M I (f.base y')) := by
  induction hb using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, ha, rfl⟩ := ht
    rw [germ_appLE_eq_stalkMap_germ, stalkToField_stalkMap_of_isCompatible M M' f hC]
    exact Submodule.subset_span ((mem_idealGenerators M I _ _).2 ⟨⟨V, hV⟩, hWV hyW, a, ha, rfl⟩)
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb
  | smul c b _ hb =>
    rw [smul_eq_mul, map_mul, map_mul]
    have h := Submodule.smul_mem _ (⟨stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom c),
      (mem_stalkSubalgebra M').2 ⟨_, rfl⟩⟩ : M'.stalkSubalgebra y') hb
    rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem spanIn_idealGenerators_comap (hC : IsCompatible M M' f) (I : S.IdealSheafData) (y' : S') :
    spanIn (M'.stalkSubalgebra y') (idealGenerators M' (I.comap f) y') = spanIn (M'.stalkSubalgebra y') (idealGenerators M I (f.base y')) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨U', hyU', a', ha', rfl⟩ := (mem_idealGenerators M' _ y' g).1 hg
    obtain ⟨V, hV, hyV⟩ := exists_isAffineOpen_mem (f.base y')
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWsub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
      (show y' ∈ (((U' : S'.Opens) ⊓ f ⁻¹ᵁ V : S'.Opens) : Set S') from ⟨hyU', hyV⟩)
      ((U' : S'.Opens) ⊓ f ⁻¹ᵁ V).isOpen
    have hWU : (⟨W, hW⟩ : S'.affineOpens) ≤ U' := fun z hz => (hWsub hz).1
    have hWV : W ≤ f ⁻¹ᵁ V := fun z hz => (hWsub hz).2
    have hres := Scheme.IdealSheafData.ideal_le_comap_ideal (I.comap f) hWU ha'
    rw [Ideal.mem_comap, Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨V, hV⟩ ⟨W, hW⟩ hWV] at hres
    have hg : stalkToField M' y' ((S'.presheaf.germ U' y' hyU').hom a') =
        stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom ((S'.presheaf.map (homOfLE hWU).op).hom a')) := by
      congr 1
      exact (TopCat.Presheaf.germ_res_apply S'.presheaf (homOfLE hWU) y' hyW a').symm
    rw [SetLike.mem_coe, hg]
    exact stalkToField_germ_mem_span_of_mem_map M M' f hC I y' hV hWV hyW hres
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨⟨V, hV⟩, hyV, a, ha, rfl⟩ := (mem_idealGenerators M I _ g).1 hg
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWsub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
      (show y' ∈ ((f ⁻¹ᵁ V : S'.Opens) : Set S') from hyV) (f ⁻¹ᵁ V).isOpen
    have hWV : W ≤ f ⁻¹ᵁ V := fun z hz => hWsub hz
    refine Submodule.subset_span ((mem_idealGenerators M' _ y' _).2 ⟨⟨W, hW⟩, hyW, (f.appLE V W hWV).hom a,
      Scheme.IdealSheafData.map_appLE_le_comap_ideal I f ⟨V, hV⟩ ⟨W, hW⟩ hWV (Ideal.mem_map_of_mem _ ha), ?_⟩)
    rw [germ_appLE_eq_stalkMap_germ, stalkToField_stalkMap_of_isCompatible M M' f hC]

theorem mem_stalkSubalgebra_genericPoint {T : Scheme.{u}} [IsIntegral T] (N : FunctionFieldModel T k K) (r : K) : r ∈ N.stalkSubalgebra (genericPoint T) := by
  obtain ⟨w, rfl⟩ := N.bij.2 r
  exact functionFieldHom_mem_stalkSubalgebra_genericPoint N w

theorem dominates_genericPoint : Dominates (M'.stalkSubalgebra (genericPoint S')) (M.stalkSubalgebra (genericPoint S)) := by
  refine ⟨fun r _ => mem_stalkSubalgebra_genericPoint M' r, ?_⟩
  rintro r ⟨hr, hnu⟩
  exact ⟨mem_stalkSubalgebra_genericPoint M' r, fun ⟨_, h0, _⟩ => hnu ⟨hr, h0, mem_stalkSubalgebra_genericPoint M _⟩⟩

end SectionSubalgebras

theorem existsPullbackIdealSheaf (k : Type u) [Field k] : ExistsPullbackIdealSheaf k := by
  intro K _ _ S S' _ _ M M' f I hI hC
  refine ⟨I.comap f, ?_, fun x' => ?_⟩
  · intro h
    have h1 : genericPoint S' ∈ (I.comap f).support := by
      rw [h, Scheme.IdealSheafData.support_bot]
      trivial
    rw [Scheme.IdealSheafData.support_comap] at h1
    have h2 : f.base (genericPoint S') ∈ I.support := h1
    rw [← SectionSubalgebras.eq_base_of_dominates M M' f (genericPoint S) (genericPoint S') hC (SectionSubalgebras.dominates_genericPoint M M')] at h2
    have h3 : I.support = ⊤ := by
      ext z
      simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
      exact ((genericPoint_spec S).specializes (Set.mem_univ z)).mem_closed I.support.isClosed h2
    exact hI (Scheme.IdealSheafData.support_eq_top_iff.1 h3)
  · have key : M'.idealOfSheaf (I.comap f) (M'.stalkSubalgebra x') = spanIn (M'.stalkSubalgebra x') (SectionSubalgebras.idealGenerators M I (f.base x')) := by
      ext g
      rw [SectionSubalgebras.mem_idealOfSheaf]
      constructor
      · rintro ⟨y', e, hg⟩
        rw [stalkSubalgebra_injective M' e] at hg
        rwa [SectionSubalgebras.spanIn_idealGenerators_comap M M' f hC] at hg
      · intro hg
        exact ⟨x', rfl, by rw [SectionSubalgebras.spanIn_idealGenerators_comap M M' f hC]; exact hg⟩
    have key2 : pullback M.space (M.idealOfSheaf I) (M'.stalkSubalgebra x') = spanIn (M'.stalkSubalgebra x') (SectionSubalgebras.idealGenerators M I (f.base x')) := by
      unfold pullback spanIn
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro g ⟨R, -, hD, hg⟩
        obtain ⟨y, rfl, hg⟩ := (SectionSubalgebras.mem_idealOfSheaf M I R g).1 hg
        have he := SectionSubalgebras.eq_base_of_dominates M M' f y x' hC hD
        subst he
        exact SectionSubalgebras.spanIn_mono_subalgebra (SectionSubalgebras.dominates_of_isCompatible M M' f hC x').1 hg
      · apply Submodule.span_mono
        intro g hg
        exact ⟨M.stalkSubalgebra (f.base x'), ⟨_, rfl⟩, SectionSubalgebras.dominates_of_isCompatible M M' f hC x',
          (SectionSubalgebras.mem_idealOfSheaf M I _ g).2 ⟨f.base x', rfl, Submodule.subset_span hg⟩⟩
    rw [key, key2]

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end PullbackIdealSheaf
