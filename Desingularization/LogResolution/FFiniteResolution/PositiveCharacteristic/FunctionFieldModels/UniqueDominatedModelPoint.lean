module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ModelPointProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ValuationRingDomination
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraRegularity
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SeparatedValuativeCriterion

@[expose] public section

section ModelPointLocality

section DominationLocalRings

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace StalkSubalgebras

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spec_self_of_isLocalRing (A : Subalgebra k K) [IsLocalRing A] : A ∈ spec A := by
  refine ⟨IsLocalRing.maximalIdeal A, inferInstance, le_antisymm ?_ ?_⟩
  · intro a ha
    exact Algebra.subset_adjoin (Or.inl ha)
  · refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hz
    · have hu : IsUnit b := by
        by_contra h
        exact hb ((IsLocalRing.mem_maximalIdeal b).mpr h)
      obtain ⟨u, rfl⟩ := hu
      have h1 : ((u : A) : K) * ((↑u⁻¹ : A) : K) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [inv_eq_of_mul_eq_one_right h1]
      exact (↑u⁻¹ : A).2

theorem isLocalRing_of_mem_spec (O : Subalgebra k K) (h : O ∈ spec O) : IsLocalRing O := by
  obtain ⟨p, hp, hO⟩ := h
  have hunit : ∀ b : O, b ∉ p → IsUnit b := by
    intro b hb
    have hb0 : (b : K) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]; exact p.zero_mem
    have hinv : (b : K)⁻¹ ∈ O := by
      have : (b : K)⁻¹ ∈ localizationAt O p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      exact (SetLike.ext_iff.mp hO _).mpr this
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : O) ?_
    apply Subtype.ext
    simp [hb0]
  have hsub : ∀ a : O, ¬ IsUnit a → a ∈ p := fun a ha => by
    by_contra h'
    exact ha (hunit a h')
  refine IsLocalRing.of_nonunits_add ?_
  · intro a b ha hb
    have hab : a + b ∈ p := p.add_mem (hsub a ha) (hsub b hb)
    intro hu
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hab hu)

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) :
    Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (A : Subalgebra k K) : Dominates A A := ⟨le_rfl, subset_rfl⟩

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2
end

end StalkSubalgebras

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end DominationLocalRings

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace StalkSubalgebras

theorem one_not_mem_spanIn_of_subset_maximalIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K)
    [IsLocalRing R] (T : Set K)
    (hT : ∀ f ∈ T, ∃ hf : f ∈ R, (⟨f, hf⟩ : R) ∈ IsLocalRing.maximalIdeal R) : (1 : K) ∉ spanIn R T := by
  intro h1
  let N : Submodule R K := Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R)
  have hle : Submodule.span R T ≤ N := by
    rw [Submodule.span_le]
    intro f hf
    obtain ⟨hfR, hm⟩ := hT f hf
    exact ⟨⟨f, hfR⟩, hm, rfl⟩
  obtain ⟨m, hm, hm1⟩ := hle h1
  have hm1' : m = 1 := Subtype.ext hm1
  rw [hm1'] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hm)

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

instance instIsLocalRingStalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) :=
  IsLocalRing.of_surjective' (VarietyCharts.stalkEquiv M x).toRingHom (VarietyCharts.stalkEquiv M x).surjective

end StalkSubalgebras

open Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.StalkSubalgebras

theorem modelPointIsLocal (k : Type u) [Field k] : ModelPointIsLocal k := by
  intro K _ _ S _ M x
  exact mem_spec_self_of_isLocalRing (M.stalkSubalgebra x)

theorem modelPointDominatedUnique_of_eqOfValuationRingDominates (k : Type u) [Field k] (hSep : EqOfValuationRingDominates k) : ModelPointDominatedUnique k := by
  intro K _ _ S _ M O x y hO hx hy
  have := isLocalRing_of_mem_spec O hO
  obtain ⟨V, hV, hVDominatesO⟩ := exists_valuationSubalgebra_dominates O
  exact hSep K S M x y V hV (dominates_trans hVDominatesO hx) (dominates_trans hVDominatesO hy)

theorem StalkSubalgebras.stalkSubalgebra_injective (k : Type u) [Field k] (hSep : EqOfValuationRingDominates k) {K : Type u} [Field K] [Algebra k K]
    {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  exact modelPointDominatedUnique_of_eqOfValuationRingDominates k hSep K S M (M.stalkSubalgebra x) x y (modelPointIsLocal k K S M x) (dominates_refl _)
    (h ▸ dominates_refl _)

theorem notMemSupportOfOneMemIdeal_of_eqOfValuationRingDominates (k : Type u) [Field k] (hSep : EqOfValuationRingDominates k) : NotMemSupportOfOneMemIdeal k := by
  intro K _ _ S _ M I x h1 hx
  obtain ⟨x', hx', h1⟩ := h1
  obtain rfl := StalkSubalgebras.stalkSubalgebra_injective k hSep M hx'
  refine one_not_mem_spanIn_of_subset_maximalIdeal (M.stalkSubalgebra x') _ ?_ h1
  intro f hf
  simp only [Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hxU, a, ha, rfl⟩ := hf
  refine ⟨(VarietyCharts.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a)).2, ?_⟩
  show VarietyCharts.stalkEquiv M x' ((S.presheaf.germ (U : S.Opens) x' hxU).hom a) ∈ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, ← Scheme.mem_basicOpen]
  exact (Scheme.mem_zeroLocus_iff _ _ x').mp ((Scheme.IdealSheafData.mem_support_iff.mp hx) U) a ha

theorem isCompatibleComp (k : Type u) [Field k] : IsCompatibleComp k := by
  intro K _ _ S S' S'' _ _ _ M M' M'' f g hf hg x'' a
  have h1 := hg x'' ((f.stalkMap (g.base x'')).hom a)
  have h2 := hf (g.base x'') a
  rw [Scheme.Hom.stalkMap_comp]
  exact h1.trans h2

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

end ModelPointLocality

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

theorem modelPointDominatedUnique (k : Type u) [Field k] : ModelPointDominatedUnique k :=
  modelPointDominatedUnique_of_eqOfValuationRingDominates k (eq_of_valuationRing_dominates k)

theorem notMemSupportOfOneMemIdeal (k : Type u) [Field k] : NotMemSupportOfOneMemIdeal k :=
  notMemSupportOfOneMemIdeal_of_eqOfValuationRingDominates k (eq_of_valuationRing_dominates k)

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
