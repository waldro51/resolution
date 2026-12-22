module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.AdicCompletionRepresentative
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Algebra.BigOperators.Field
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselPullbackClosure

@[expose] public section

section IdentityPrinciple

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem identityPrinciple_of_existsAdicCompletionRepresentative {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A]
    {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (I : Ideal A)
    (hHat : ExistsAdicCompletionRepresentative κ I (F := F)) : IdentityPrinciple κ I (F := F) := by
  intro hN f hf π₀ π₀' h₀ hext₀ hinj hf0 π hπ
  obtain ⟨â, hâ⟩ := hHat hN f hf
  have h1 : π₀' â = π₀' 0 := by rw [← hâ π₀ h₀ π₀' hext₀, hf0, map_zero]
  have hz : â = 0 := hinj h1
  obtain ⟨π', hπ', -⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.ExtensionToCompletion.existsUnique_isCompletionExtension I π hπ
  rw [hâ π hπ π' hπ', hz, map_zero]

theorem identityPrinciple_forall_of_existsAdicCompletionRepresentative (κ : Type u) [Field κ]
    (hHat : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsAdicCompletionRepresentative κ I (F := F))) :
    ForallCompleteAlgClosed κ (fun _ _ _ F _ I => IdentityPrinciple κ I (F := F)) := by
  intro A _ _ F _ _ _ _ I
  exact identityPrinciple_of_existsAdicCompletionRepresentative I (hHat A F I)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

end IdentityPrinciple

section CharpolyRingHom

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CharpolyRingHom

open Polynomial TensorProduct

theorem exists_ringHom_eq_of_isRoot_charpoly {A E F : Type*} [CommRing A] [CommRing E] [Algebra A E]
    [Module.Free A E] [Module.Finite A E] [Field F] [IsAlgClosed F]
    (π₀ : A →+* F) (Δ : E) (μ : F)
    (hμ : ((Algebra.lmul A E Δ : E →ₗ[A] E).charpoly.map π₀).IsRoot μ) :
    ∃ χ : E →+* F, χ.comp (algebraMap A E) = π₀ ∧ χ Δ = μ := by
  let _ : Algebra A F := π₀.toAlgebra
  set f : E →ₗ[A] E := Algebra.lmul A E Δ
  have hroot : (f.baseChange F).charpoly.IsRoot μ := by
    rw [LinearMap.charpoly_baseChange]; exact hμ
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
  obtain ⟨w, hw⟩ := hroot.exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  have hmul : ∀ z : F ⊗[A] E, f.baseChange F z = ((1 : F) ⊗ₜ[A] Δ) * z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a e => simp [f, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  set x : F ⊗[A] E := (1 : F) ⊗ₜ[A] Δ - algebraMap F (F ⊗[A] E) μ with hxdef
  have hxw : x * w = 0 := by
    have := hw.apply_eq_smul
    rw [hmul] at this
    rw [hxdef, sub_mul, this, Algebra.smul_def, sub_self]
  have hnu : ¬ IsUnit x := fun hu => hw0 (hu.mul_right_eq_zero.mp hxw)
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let _ : Field (F ⊗[A] E ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite F (F ⊗[A] E ⧸ m) := inferInstance
  have : Algebra.IsAlgebraic F (F ⊗[A] E ⧸ m) := inferInstance
  let g : F ⊗[A] E →ₐ[F] F :=
    (IsAlgClosed.lift : (F ⊗[A] E ⧸ m) →ₐ[F] F).comp (Ideal.Quotient.mkₐ F m)
  have hgx : g x = 0 := by
    have : x ∈ m := hxm (Ideal.subset_span rfl)
    simp [g, Ideal.Quotient.eq_zero_iff_mem.mpr this]
  refine ⟨g.toRingHom.comp
    (Algebra.TensorProduct.includeRight : E →ₐ[A] F ⊗[A] E).toRingHom, ?_, ?_⟩
  · ext a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A F (F ⊗[A] E), AlgHom.commutes]
    rfl
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply]
    rw [hxdef, map_sub, AlgHom.commutes, sub_eq_zero] at hgx
    exact hgx

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CharpolyRingHom

end CharpolyRingHom

section FiniteFreeMonicEquation

open Polynomial TensorProduct AdicCompletion

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.FiniteAlgebraCompletion

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_le_one_of_monic_of_isRoot (p : F[X]) (hp : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) (x : F)
    (hx : p.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set n := p.natDegree
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hlt.le
  have hsplit := hp.as_sum
  rw [hsplit, eval_add, eval_pow, eval_X, eval_finsetSum] at hx
  have hS : ‖∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x‖ < ‖x‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [h0]
    have hb : ‖∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x‖ / ‖x‖ ^ (n - 1) ≤ 1 := by
      have hxn : (0 : ℝ) < ‖x‖ ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hx1) _
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hlt; linarith
      have := norm_sum_le_one (Finset.range n)
        (fun i => (C (p.coeff i) * X ^ i).eval x / x ^ (n - 1)) (fun i hi => by
          simp only [eval_mul, eval_C, eval_pow, eval_X, norm_div, norm_mul, norm_pow]
          rw [div_le_one hxn]
          have hi' : i ≤ n - 1 := by simp at hi; omega
          calc ‖p.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
                mul_le_mul (hc i) (pow_le_pow_right₀ hx1 hi') (by positivity) zero_le_one
            _ = ‖x‖ ^ (n - 1) := one_mul _)
      rwa [← Finset.sum_div, norm_div, norm_pow] at this
    have hxn : (0 : ℝ) < ‖x‖ ^ (n - 1) := pow_pos (lt_of_lt_of_le one_pos hx1) _
    rw [div_le_one hxn] at hb
    calc _ ≤ ‖x‖ ^ (n - 1) := hb
      _ < ‖x‖ ^ (n - 1) * ‖x‖ := lt_mul_of_one_lt_right hxn hlt
      _ = ‖x‖ ^ n := by rw [← pow_succ]; congr 1; omega
  have : x ^ n = -∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x :=
    eq_neg_of_add_eq_zero_left hx
  have h2 : ‖x‖ ^ n = ‖∑ i ∈ Finset.range n, (C (p.coeff i) * X ^ i).eval x‖ := by
    rw [← norm_pow, this, norm_neg]
  linarith

lemma isAdmissible_map_of_finite {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] [Module.Finite A E]
    (I : Ideal A) (π : A →+* F) (hπ : IsAdmissible I π) (χ : E →+* F) (hχ : χ.comp (algebraMap A E) = π) :
    IsAdmissible (I.map (algebraMap A E)) χ := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · obtain ⟨p, hp, hpe⟩ := (Algebra.IsIntegral.isIntegral (R := A) e)
    refine norm_le_one_of_monic_of_isRoot (p.map π) (hp.map π)
      (fun i => by rw [coeff_map]; exact hπ.1 _) _ ?_
    rw [eval_map, ← hχ, ← hom_eval₂, hpe, _root_.map_zero]
  · induction he using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← RingHom.comp_apply, hχ]; exact hπ.2 a ha
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖χ c‖ * ‖χ x‖ ≤ 1 * ‖χ x‖ := mul_le_mul_of_nonneg_right (by
            obtain ⟨p, hp, hpe⟩ := (Algebra.IsIntegral.isIntegral (R := A) c)
            refine norm_le_one_of_monic_of_isRoot (p.map π) (hp.map π)
              (fun i => by rw [coeff_map]; exact hπ.1 _) _ ?_
            rw [eval_map, ← hχ, ← hom_eval₂, hpe, _root_.map_zero]) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hx
end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.FiniteAlgebraCompletion

end FiniteFreeMonicEquation

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem existsUniqueSolution_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsUniqueSolution κ I (F := F)) :=
  forallCompleteAlgClosed_existsUniqueSolution κ

theorem existsAdicCompletionRepresentative_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsAdicCompletionRepresentative κ I (F := F)) :=
  forallCompleteAlgClosed_existsAdicCompletionRepresentative κ

theorem identityPrinciple_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => IdentityPrinciple κ I (F := F)) :=
  identityPrinciple_forall_of_existsAdicCompletionRepresentative κ (forallCompleteAlgClosed_existsAdicCompletionRepresentative κ)

theorem closedUnderRingOperations_forall (κ : Type u) [Field κ] : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ClosedUnderRingOperations κ I (F := F)) :=
  RingOperations.forall_closedUnderRingOperations_of_existsUnique κ (forallCompleteAlgClosed_existsUniqueSolution κ)

theorem henselPullbackClosed_forall (κ : Type u) [Field κ] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum κ p e) :
    ForallCompleteAlgClosed κ (fun _ _ _ F _ I => HenselPullbackClosed κ I t (F := F)) :=
  PullbackClosure.forallCompleteAlgClosed_henselPullbackClosed t (forallCompleteAlgClosed_existsUniqueSolution κ)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
