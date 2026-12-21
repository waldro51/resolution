import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.CompatibleValue
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift

section

variable {T : Scheme.{u}}

theorem exists_ideal_eq_span_nonZeroDivisor_basicOpen (I : T.IdealSheafData) (V₀ : T.affineOpens) {f : Γ(T, V₀.1)}
    (hf : f ∈ nonZeroDivisors Γ(T, V₀.1)) (hI : I.ideal V₀ = Ideal.span {f}) (r : Γ(T, V₀.1))
    (W : T.affineOpens) (hW : W.1 = T.basicOpen r) :
    ∃ f' : Γ(T, W.1), f' ∈ nonZeroDivisors Γ(T, W.1) ∧ I.ideal W = Ideal.span {f'} := by
  obtain ⟨W, hWa⟩ := W
  obtain rfl : W = T.basicOpen r := hW
  have inst := V₀.2.isLocalization_basicOpen r
  refine ⟨algebraMap Γ(T, V₀.1) Γ(T, T.basicOpen r) f, algebraMap_mem_nonZeroDivisors_of_away r f (fun y hy => ?_), ?_⟩
  · rw [(mem_nonZeroDivisors_iff_left.mp hf) y hy, mul_zero]
  · have := I.map_ideal_basicOpen V₀ r
    rw [hI, Ideal.map_span, Set.image_singleton] at this
    exact this.symm

theorem isLocallyPrincipalNonZeroDivisor_mul {I J : T.IdealSheafData} (hI : IsLocallyPrincipalNonZeroDivisor I) (hJ : IsLocallyPrincipalNonZeroDivisor J) :
    IsLocallyPrincipalNonZeroDivisor (I * J) := by
  intro x
  obtain ⟨U₁, f₁, hx₁, hf₁, hI₁⟩ := hI x
  obtain ⟨U₂, f₂, hx₂, hf₂, hJ₂⟩ := hJ x
  obtain ⟨r₁, r₂, hr, hxr⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 x ⟨hx₁, hx₂⟩
  obtain ⟨g₁, hg₁, hIg⟩ := exists_ideal_eq_span_nonZeroDivisor_basicOpen I U₁ hf₁ hI₁ r₁ (T.affineBasicOpen r₁) rfl
  obtain ⟨g₂, hg₂, hJg⟩ := exists_ideal_eq_span_nonZeroDivisor_basicOpen J U₂ hf₂ hJ₂ r₂ (T.affineBasicOpen r₁) hr
  refine ⟨T.affineBasicOpen r₁, g₁ * g₂, hxr, Submonoid.mul_mem _ hg₁ hg₂, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIg, hJg, Ideal.span_singleton_mul_span_singleton]

theorem isLocallyPrincipalNonZeroDivisor_right_of_mul {I J : T.IdealSheafData} (h : IsLocallyPrincipalNonZeroDivisor (I * J)) :
    IsLocallyPrincipalNonZeroDivisor J := by
  intro x
  obtain ⟨U, f, hx, hf, hMulEqSpan⟩ := h x
  obtain ⟨u, a, hu, haJ, hJa, hann⟩ :=
    exists_local_generator_of_mul_eq_span_singleton (T.presheaf.germ U.1 x hx).hom (I.ideal U) (J.ideal U) hf hMulEqSpan
  have hxu : x ∈ T.basicOpen u := (T.mem_basicOpen u x hx).mpr hu
  have inst := U.2.isLocalization_basicOpen u
  have hnz : algebraMap Γ(T, U.1) Γ(T, T.basicOpen u) a ∈ nonZeroDivisors Γ(T, T.basicOpen u) :=
    algebraMap_mem_nonZeroDivisors_of_away u a hann
  refine ⟨T.affineBasicOpen u, algebraMap Γ(T, U.1) Γ(T, T.basicOpen u) a, hxu, hnz, ?_⟩
  rw [← J.map_ideal_basicOpen U u]
  exact map_eq_span_singleton_of_away u (J.ideal U) a haJ hJa

end

section

variable {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (a : S.IdealSheafData)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift
