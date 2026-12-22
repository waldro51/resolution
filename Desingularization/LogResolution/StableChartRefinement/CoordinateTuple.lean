module

public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOverNormIdentity

@[expose] public section

section IsometryEvaluation

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem apply_comp_eq_of_isometry [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue gA I f a₀) (j : Ω →+* Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) : f (j.comp π) = j (f π) :=
  IsPresentedFunction.comp_isometry hf j hj π hπ

theorem norm_apply_eq_of_isGaussTuple {L : IntermediateField k Ω} {m : ℕ} {b b' : Fin m → Ω} {ρ : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b ρ) (χ : adjoinTuple L b →ₐ[k] Ω)
    (hχL : ∀ x : L, ‖χ (IntermediateField.inclusion le_sup_left x)‖ = ‖(x : Ω)‖)
    (hχb : ∀ i, χ ⟨b i, mem_adjoinTuple L b i⟩ = b' i)
    (hG' : IsGaussTuple (normValuation Ω) (χ.comp (IntermediateField.inclusion le_sup_left)) b' ρ) :
    ∀ x, ‖χ x‖ = ‖(x : Ω)‖ := by
  have hpoly : ∀ p, ‖χ (evalTupleHom le_sup_left (mem_adjoinTuple L b) p)‖ =
      ‖((evalTupleHom le_sup_left (mem_adjoinTuple L b) p : adjoinTuple L b) : Ω)‖ := by
    intro p
    rw [map_evalTupleHom, coe_evalTupleHom]
    simp only [hχb]
    apply le_antisymm
    · exact norm_eval₂_le_of_isGaussTuple (norm_eq_and_le_of_isGaussTuple hG').1 hG (fun c => hχL c) p
    · exact norm_eval₂_le_of_isGaussTuple (norm_eq_and_le_of_isGaussTuple hG).1 hG' (fun c => (hχL c).symm) p
  intro x
  obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinTuple L b) le_rfl x
  rw [map_div₀, norm_div, hpoly, hpoly, IntermediateField.coe_div, norm_div]

theorem norm_sub_le_of_mem_closure {j : Ω →+* Ω} (hj : ∀ z, ‖j z‖ = ‖z‖) {θ : ℝ} {S : Set Ω}
    (hS : ∀ x ∈ S, ‖j x - x‖ ≤ θ * ‖x‖) : ∀ x ∈ closure S, ‖j x - x‖ ≤ θ * ‖x‖ := by
  have hc : Continuous j := AddMonoidHomClass.continuous_of_bound j 1 fun x => by rw [hj, one_mul]
  have hcl : IsClosed {x | ‖j x - x‖ ≤ θ * ‖x‖} :=
    isClosed_le ((hc.sub continuous_id).norm) (continuous_const.mul continuous_norm)
  intro x hx
  exact closure_minimal (fun _ hy => hS _ hy) hcl hx

end PushedPoint
end Desingularization.LogResolution.PushedBall

end IsometryEvaluation

section CoordinateTuple

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

noncomputable def coordinateTuple (D : PushedPointData X L) : Fin (1 + X.e) → Ω := Fin.append ![D.Y.u] D.Y.s'

theorem append_gaussRadius_one_pos (D : PushedPointData X L) : ∀ i, 0 < (Fin.append ![D.Y.ru] 1 : Fin (1 + X.e) → ℝ≥0) i := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    fin_cases i
    simpa using D.Y.ru_pos
  · rw [Fin.append_right]
    simp

theorem isGaussTuple_coordinateTuple (D : PushedPointData X L) : IsGaussTuple (normValuation Ω) K.val (coordinateTuple D) (Fin.append ![D.Y.ru] 1) := by
  have h : 1 + X.e ≤ 1 + (X.e + X.e) := by omega
  have h1 := isGaussTuple_comp_of_injective D.hgauss (Fin.castLE_injective h)
  have e1 : (Fin.append ![D.Y.u] (Fin.append D.Y.s' D.Y.c)) ∘ Fin.castLE h = coordinateTuple D := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have : Fin.castLE h (Fin.castAdd X.e i) = Fin.castAdd (X.e + X.e) i := Fin.ext (by simp)
      simp [coordinateTuple, this]
    · have : Fin.castLE h (Fin.natAdd 1 i) = Fin.natAdd 1 (Fin.castAdd X.e i) := Fin.ext (by simp)
      simp [coordinateTuple, this]
  have e2 : (Fin.append ![D.Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) ∘ Fin.castLE h =
      (Fin.append ![D.Y.ru] 1 : Fin (1 + X.e) → ℝ≥0) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have : Fin.castLE h (Fin.castAdd X.e i) = Fin.castAdd (X.e + X.e) i := Fin.ext (by simp)
      simp [this]
    · have : Fin.castLE h (Fin.natAdd 1 i) = Fin.natAdd 1 (Fin.castAdd X.e i) := Fin.ext (by simp)
      simp [this]
  rw [e1, e2] at h1
  exact isGaussTuple_mono (le_of_pushedPointData D) h1

theorem isSmall (X : ChartTower p K a FF ℓA) : IsSmall K := X.vff.1.2

theorem exists_isometric_algEquiv_extending [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (D : PushedPointData X L) (P₀ : K →ₐ[k] Ω) (hO : PreservesValuation (normValuation Ω) P₀)
    (s'' : Fin X.e → Ω)
    (hG : IsGaussTuple (normValuation Ω) P₀.fieldRange.val (Fin.append ![D.Y.u] s'') (Fin.append ![D.Y.ru] 1)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ x : K, j x = P₀ x) ∧ j D.Y.u = D.Y.u ∧
      ∀ i, j (D.Y.s' i) = s'' i := by
  have hP : ∀ x : K, ‖P₀ x‖ = ‖(x : Ω)‖ := fun x => by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) (hO x)
    simpa [normValuation_apply] using this
  obtain ⟨χ, hχK, hχb⟩ := exists_extend_algHom_adjoinTuple_of_injective P₀ (eval₂Hom_injective_of_isGaussTuple (isGaussTuple_coordinateTuple D) (append_gaussRadius_one_pos D))
    (eval₂Hom_injective_of_isGaussTuple_fieldRange P₀ hG (append_gaussRadius_one_pos D))
  have hc : χ.comp (IntermediateField.inclusion le_sup_left) = P₀ := AlgHom.ext hχK
  have hG' : IsGaussTuple (normValuation Ω) (χ.comp (IntermediateField.inclusion le_sup_left))
      (Fin.append ![D.Y.u] s'') (Fin.append ![D.Y.ru] 1) := by
    rw [hc]
    exact isGaussTuple_of_forall_mem (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩) hG
  have hiso := norm_apply_eq_of_isGaussTuple (isGaussTuple_coordinateTuple D) χ (fun x => by rw [hχK]; exact hP x) hχb hG'
  have htr : IsSmall (adjoinTuple K (coordinateTuple D)) :=
    isSmall_sup_of_fg K _ (isSmall X) (fg_adjoin_of_finite (finite_range _))
  obtain ⟨j, hj, hjχ⟩ := hB.ext (adjoinTuple K (coordinateTuple D)) htr χ hiso
  refine ⟨j, hj, fun x => ?_, ?_, fun i => ?_⟩
  · rw [← hχK x]
    exact hjχ (IntermediateField.inclusion le_sup_left x)
  · have := (hjχ ⟨coordinateTuple D (Fin.castAdd X.e 0), mem_adjoinTuple K (coordinateTuple D) _⟩).trans (hχb _)
    simpa [coordinateTuple] using this
  · have := (hjχ ⟨coordinateTuple D (Fin.natAdd 1 i), mem_adjoinTuple K (coordinateTuple D) _⟩).trans (hχb _)
    simpa [coordinateTuple] using this

end PushedPoint
end Desingularization.LogResolution.PushedBall

end CoordinateTuple
