module

public import Desingularization.LocalEquations

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution

universe u

theorem exists_affineOpen_ideal_eq_span_singleton_of_stalk {W : Scheme.{u}} [IsLocallyNoetherian W] (J : W.IdealSheafData) (w : W)
    (V : W.affineOpens) (hw : w ∈ V.1) (g : W.presheaf.stalk w)
    (h : Ideal.span ((W.presheaf.germ V.1 w hw).hom '' (J.ideal V : Set Γ(W, V.1))) = Ideal.span {g}) :
    ∃ (U : W.affineOpens) (hU : w ∈ U.1) (f : Γ(W, U.1)),
      J.ideal U = Ideal.span {f} ∧ Ideal.span {(W.presheaf.germ U.1 w hU).hom f} = Ideal.span {g} := by
  let := W.presheaf.algebra_section_stalk ⟨w, hw⟩
  have := V.2.isLocalization_stalk ⟨w, hw⟩
  obtain ⟨a, u, hu⟩ := LocalEquations.exists_eq_unit_mul_algebraMap
    (V.2.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl g
  have heq : Ideal.span {(W.presheaf.germ V.1 w hw).hom a} = Ideal.span {g} := by
    rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]
    rfl
  have hm : (J.ideal V).map (W.presheaf.germ V.1 w hw).hom =
      (Ideal.span {a}).map (W.presheaf.germ V.1 w hw).hom := by
    rw [Ideal.map_span, Set.image_singleton, heq]
    exact h
  obtain ⟨t, ht, he⟩ := LocalEquations.exists_basicOpen_eq_of_germ J V w hw _ hm
  refine ⟨W.affineBasicOpen t, ht, W.presheaf.map (homOfLE (W.basicOpen_le t)).op a, ?_, ?_⟩
  · rw [he, Ideal.map_span, Set.image_singleton]
    rfl
  · convert heq using 3
    exact W.presheaf.germ_res_apply _ w ht a

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
