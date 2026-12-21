import Desingularization.LogResolution.HahnFieldEmbeddings.LetterOfFamily
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleExtension

section IntegerMapPresentedFunction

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

end IntegerMapPresentedFunction

section NormCloseAction

open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.IsPresentedFunction

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def IsNormClose {K : IntermediateField k Ω} {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e) : Prop :=
  ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖ℓ.act P s f - P f‖ < ‖P f‖

theorem exists_act_eq_mul_of_isNormClose [CompleteSpace Ω] {K : IntermediateField k Ω} {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (hgr : ℓ.gr = groundComapSubfield κg K) (f : K) :
    ∃ c : (Desingularization.restrict (normValuation Ω) K).integer, ‖((c : K) : Ω) - 1‖ < 1 ∧
      ∃ g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) K).integer →+* Ω) → Ω,
      IsPresentedFunctionWithResidue (PushedBall.groundPolynomial (PushedBall.groundComapSubfield κg K) (Desingularization.restrict (normValuation Ω) K).integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (Desingularization.restrict (normValuation Ω) K).integer e) g (C c) ∧
      ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P → (∀ i, ‖s i‖ ≤ 1) →
        ℓ.act P s f = P f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) s) := by
  by_cases hf : f = 0
  · refine ⟨1, by simp, fun _ => 1, Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (const (C 1)) fun π _ => by simp, fun P s _ _ => ?_⟩
    rw [hf, map_zero, map_zero, zero_mul]
  obtain ⟨c, -, g, hg, hv⟩ := ℓ.hf f hf
  refine ⟨c, ?_, g, hgr ▸ hg, hv⟩
  have hiso : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) K.val := fun x => rfl
  have hs0 : ∀ i, ‖(0 : Fin e → Ω) i‖ ≤ 1 := fun i => by simp
  have hπ := isAdmissible_evalPoint hiso hs0
  have hb := (norm_sub_lt_one_and_norm_le_one hg _ hπ).1
  rw [evalPoint_C] at hb
  have h1 := hℓ K.val 0 (fun x => rfl) hs0 f hf
  rw [hv K.val 0 hiso hs0] at h1
  have hf0 : ‖K.val f‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h; exact hf (Subtype.ext h)
  have h2 : ‖g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - 1‖ < 1 := by
    have e1 : K.val f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - K.val f =
        K.val f * (g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - 1) := by ring
    rw [e1, norm_mul] at h1
    have hpos : 0 < ‖K.val f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf0)
    nlinarith
  have e2 : ((c : K) : Ω) - 1 = -(g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - restrictPoint K.val _ c) +
      (g (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (Desingularization.restrict (normValuation Ω) K).integer) 0) - 1) := by
    simp [restrictPoint]
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h2)
  rw [norm_neg]; exact hb

end Desingularization.LogResolution.AdditiveWords.GaussExtension

end NormCloseAction

section ExtendAlongGauss

open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem mem_adjoinTuple (K : IntermediateField k Ω) (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_extension_of_isGaussTuple (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω)
    (h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1) :
    ∃ ψ : adjoinTuple K a →ₐ[k] Ω, (∀ x : K, ψ (inclusion le_sup_left x) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s x) ∧
      (∀ i, ψ ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩) ∧ ∀ x, ‖ψ x‖ = ‖(x : Ω)‖ := by
  set PK := P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))
  have hPK : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) PK := fun x => h.1 (inclusion le_sup_left x)
  have hsg : Desingularization.AbsorbingWords.SameGraded PK (ℓ.act PK s) := fun f hf => hℓ PK s hPK h.2 f hf
  have hφ : ∀ x, ‖ℓ.act PK s x‖ = ‖(x : Ω)‖ := fun x => (hsg.norm_eq x).trans (norm_apply_of_isIsometricPoint hPK x)
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) hG P (norm_apply_of_isIsometricPoint h.1)
  have hGφ := isGaussTuple_of_sameGraded hsg hGP
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl
    (fun _ => one_pos) hG hφ hGφ
  exact ⟨ψ, h1, h2, h3⟩

open Classical in
noncomputable def extendAlongGauss (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω) : adjoinTuple K a →ₐ[k] Ω :=
  if h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1 then
    Classical.choose (exists_extension_of_isGaussTuple hG ℓ hℓ P s h) else P

theorem extendAlongGauss_spec (hG : IsGaussTuple (normValuation Ω) K.val a 1) {e : ℕ} (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hℓ : IsNormClose ℓ) (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω)
    (h : IsIsometricPoint (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) P ∧ ∀ i, ‖s i‖ ≤ 1) :
    (∀ x : K, extendAlongGauss hG ℓ hℓ P s (inclusion le_sup_left x) =
        ℓ.act (P.comp (inclusion (le_sup_left : K ≤ adjoinTuple K a))) s x) ∧
      (∀ i, extendAlongGauss hG ℓ hℓ P s ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩) ∧
      ∀ x, ‖extendAlongGauss hG ℓ hℓ P s x‖ = ‖(x : Ω)‖ := by
  rw [extendAlongGauss, dif_pos h]
  exact Classical.choose_spec (exists_extension_of_isGaussTuple hG ℓ hℓ P s h)

end Desingularization.LogResolution.AdditiveWords.GaussExtension

end ExtendAlongGauss
