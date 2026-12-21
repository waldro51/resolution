import Desingularization.LogResolution.HahnFieldEmbeddings.LetterOfFamily
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleExtension
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.IsPresentedFunction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

noncomputable def integerMapOfLE {K L : IntermediateField k Ω} (h : K ≤ L) :
    (Desingularization.restrict (normValuation Ω) K).integer →+* (Desingularization.restrict (normValuation Ω) L).integer :=
  (((inclusion h : K →ₐ[k] L) : K →+* L).comp (Desingularization.restrict (normValuation Ω) K).integer.subtype).codRestrict _
    (fun r => r.2)

theorem coe_integerMapOfLE {K L : IntermediateField k Ω} (h : K ≤ L) (r : (Desingularization.restrict (normValuation Ω) K).integer) :
    (((integerMapOfLE h r : (Desingularization.restrict (normValuation Ω) L).integer) : L) : Ω) = ((r : K) : Ω) := rfl

theorem maximalIdealMvPolynomial_le_comap_map {K L : IntermediateField k Ω} (h : K ≤ L) (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e ≤
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e).comap (MvPolynomial.map (integerMapOfLE h)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  change (MvPolynomial.map (integerMapOfLE h) (C r : MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer)) ∈
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e
  rw [map_C]
  exact Ideal.subset_span ⟨integerMapOfLE h r, hr, rfl⟩

theorem isPresentedFunctionWithResidue_map_integerMapOfLE [CompleteSpace Ω] {K L : IntermediateField k Ω} (h : K ≤ L) {e : ℕ}
    (hL : IsFFiniteSubfield (groundComapSubfield κg L) ∧ ∀ c ∈ κg, ‖c‖ ≤ 1) {g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer →+* Ω) → Ω}
    {c : MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer}
    (hg : IsPresentedFunctionWithResidue (PushedBall.groundPolynomial (PushedBall.groundComapSubfield κg K) (Desingularization.restrict (normValuation Ω) K).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e) g c) :
    IsPresentedFunctionWithResidue (PushedBall.groundPolynomial (PushedBall.groundComapSubfield κg L) (Desingularization.restrict (normValuation Ω) L).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e)
      (fun π => g (π.comp (MvPolynomial.map (integerMapOfLE h)))) (MvPolynomial.map (integerMapOfLE h) c) := by
  refine comp_ringHom (MvPolynomial.map (integerMapOfLE h)) (fun b hb => maximalIdealMvPolynomial_le_comap_map h e hb) (fun _ => ⟨?_, ?_⟩) hg
  · exact (isGround_groundPolynomial_iff (γ := groundComapSubfield κg L) (R := (Desingularization.restrict (normValuation Ω) L).integer) (fun c hc => show ‖(c : Ω)‖₊ ≤ 1 from hL.2 _ hc) e).2 hL.1
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨integerMapOfLE h r, hr, (map_C _ _).symm⟩

theorem isPresentedFunctionWithResidue_sum {A : Type u} [CommRing A] {gA : Subring A} {F : Type u} [NormedField F] {I : Ideal A} {ι : Type*}
    (s : Finset ι) (f : ι → (A →+* F) → F) (a : ι → A) (h : ∀ i ∈ s, IsPresentedFunctionWithResidue gA I (f i) (a i)) :
    IsPresentedFunctionWithResidue gA I (fun π => ∑ i ∈ s, f i π) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const (0 : A)) fun π _ => by simp
  | insert i s hi ih =>
    have := add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    exact Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr this fun π _ => by simp only [Finset.sum_insert hi]

end Desingularization.LogResolution.AdditiveWords.GaussExtension
