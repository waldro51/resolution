module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.SncWhereRadiusIsUnit

@[expose] public section

section ChartDomination

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace ChartsNearGaussPointWithSupport
variable {k : Type u} [Field k]

theorem exists_rel_of_mem_right_of_forall₂ {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨a', ha', h'⟩ := exists_rel_of_mem_right_of_forall₂ t x hx
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem exists_rel_of_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, List.Forall₂.nil, _, hb => by simp at hb
  | a :: _, b :: _, List.Forall₂.cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨b', hb', h'⟩ := exists_rel_of_mem_left_of_forall₂ t x hx
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

section
variable {K : Type u} [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isLocalSubalgebra_of_mem (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hA).1

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (h : Dominates S R) {f : K} (hf : f ∈ R) (hu : IsUnitIn S f) : IsUnitIn R f := by
  by_contra hn
  have hmem : f ∈ nonUnitsIn R := ⟨hf, hn⟩
  exact (h.2 hmem).2 hu

theorem pullback_eq_of_mem (hI : BirationalSubalgebras.IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : pullback X J R = J R := hI.pull_self hX hJ hR
end
end ChartsNearGaussPointWithSupport
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_one_eq (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simpa [Subalgebra.smul_def] using a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem isPrincipalAt_unitIdeal (R : Subalgebra k K) : IsPrincipalAt BirationalSubalgebras.unitIdeal R := ⟨1, (spanIn_one_eq R).symm⟩

theorem mem_of_mem_normalizedBlowup_unitIdeal (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    (h1 : IsCoherentIdeal X BirationalSubalgebras.unitIdeal) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup X BirationalSubalgebras.unitIdeal) : R ∈ X := by
  have hW := (hN.var hX h1).1
  have hR' := hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR'
  have h0 : R₀ ∈ normalizedBlowup X BirationalSubalgebras.unitIdeal := (hN.of_princ hX h1 hR₀).2 (isPrincipalAt_unitIdeal R₀)
  have heq := hV.dom_eq hW h0 hR (isLocalSubalgebra_of_mem hB hV hW hR) hd (dominates_refl R)
  exact heq ▸ hR₀
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport

end ChartDomination

section SncWhereRadiusIsUnitOfLocalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport
universe u

theorem sncWhereRadiusIsUnitPreserved_of_existsLocalization {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k)
    (hI : BirationalSubalgebras.IdealSheafProperties k) (hLE : BallAppending.ExistsLocalization k) : SncWhereRadiusIsUnitPreserved k := by
  refine ⟨?_, ?_⟩
  · intro A I I' F' c' pp hIst hloc hover hsnc R hR m' hm' q hq hu
    obtain ⟨m, hm, hmm⟩ := exists_rel_of_mem_right_of_forall₂ hloc.lifts m' hm'
    have hq' : q ∈ m.presentationsAt R := hmm R hR ▸ hq
    have hX : IsNormalSeparatedVariety A.space := A.F.var
    have hRn : R ∈ normalizedBlowup A.space I' := hloc.op.1 hR
    obtain ⟨R1, hR1, hdom⟩ := hover R hRn
    have hR1' := hR1
    obtain ⟨R₀', hR₀', -, -, -, -, -, -, hd1⟩ := hR1'
    obtain ⟨i, rfl, R₀, hR₀, hd0⟩ := hq'
    have hR₀X : R₀ ∈ A.space := (m.chart i).2.1 hR₀
    have hlocR := isLocalSubalgebra_of_mem hB hV F'.var hR
    have he : R₀ = R₀' := hV.dom_eq hX hR₀X hR₀' hlocR hd0 (dominates_trans hdom hd1)
    subst he
    have hT0 : (m.p i).T ∈ R₀ := (hB.spec_iff.1 hR₀).2.1 (m.chart i).2.2.1.1
    have hU1 : IsUnitIn R1 (m.p i).T := isUnitIn_of_dominates hdom (hd1.1 hT0) hu
    have hvar := hN.var hX hIst.1.1
    obtain ⟨F1, c1, hX1, hloc1, pp1⟩ := hLE A I (normalizedBlowup A.space I) hIst (isOpenIn_self hV hvar.1) ⟨R1, hR1⟩
      (hvar.2.2.2 A.F.G A.F.inv hIst.1.2.1)
    obtain ⟨m1, hm1, hmm1⟩ := exists_rel_of_mem_left_of_forall₂ hloc1.lifts m hm
    have hR1F : R1 ∈ F1.X := hX1 ▸ hR1
    have hq1 : m.p i ∈ m1.presentationsAt R1 := by
      rw [hmm1 R1 hR1F]; exact ⟨i, rfl, R₀, hR₀, hd1⟩
    obtain ⟨C, -⟩ := c1.unit m1 hm1 R1 hR1F _ hq1 hU1
    have e : pullback F1.X F1.π R1 = A.boundaryIdeal R1 := by
      rw [pullback_eq_of_mem hI F1.var F1.idl hR1F, hloc1.π_eq R1 hR1F]
    have hgood : IsLogRegular A.boundaryIdeal R1 := ⟨e ▸ C⟩
    have hS := hsnc R hRn R1 hR1 hdom hgood
    show IsSimpleNormalCrossingsAt F'.π R
    unfold IsSimpleNormalCrossingsAt at hS ⊢
    rw [hloc.π_eq R hR]
    exact hS
  · intro A F' c' pp hU hloc R hR m' hm' q hq hu
    obtain ⟨m, hm, hmm⟩ := exists_rel_of_mem_right_of_forall₂ hloc.lifts m' hm'
    have hq' : q ∈ m.presentationsAt R := hmm R hR ▸ hq
    have hX : IsNormalSeparatedVariety A.space := A.F.var
    have h1 : IsCoherentIdeal A.space BirationalSubalgebras.unitIdeal := (hI.ops A.F.idl A.F.idl).2.2.2.2
    have hRX : R ∈ A.space := mem_of_mem_normalizedBlowup_unitIdeal hB hV hN hX h1 (hloc.op.1 hR)
    have hS := hU R hRX m hm q hq' hu
    show IsSimpleNormalCrossingsAt F'.π R
    unfold IsSimpleNormalCrossingsAt at hS ⊢
    rw [hloc.π_eq R hR, pullback_eq_of_mem hI hX A.F.idl hRX]
    exact hS
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end SncWhereRadiusIsUnitOfLocalization
