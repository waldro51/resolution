module

public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
public import Desingularization.LogResolution.StableChartRefinement.SpecializationProperties

@[expose] public section

open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def secondChartInclusion (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) : centerSubring X.C₂ →+* S :=
  { toFun := fun b => ⟨((b : K) : Ω), hC2S b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
    map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem coe_secondChartInclusion (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (b : centerSubring X.C₂) :
    ((secondChartInclusion X S hC2S b : S) : Ω) = ((b : K) : Ω) := rfl

noncomputable def evalSecondChart (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S) :
    MvPolynomial (Fin X.e) (centerSubring X.C₂) →+* S :=
  eval₂Hom (secondChartInclusion X S hC2S) t

theorem norm_centerSubring_le_one (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₂) : ‖((b : K) : Ω)‖ ≤ 1 := by
  have h := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₂ b.2
  rw [← coe_nnnorm]
  exact_mod_cast h

theorem coe_evalSecondChart (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (q : MvPolynomial (Fin X.e) (centerSubring X.C₂)) :
    ((evalSecondChart X S hC2S t q : S) : Ω) = eval₂ ((S.val : S →+* Ω).comp (secondChartInclusion X S hC2S)) (fun i => (t i : Ω)) q :=
  MvPolynomial.eval₂_comp_left (S.val : S →+* Ω) (secondChartInclusion X S hC2S) t q

theorem isAdmissible_evalSecondChart (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (ht : ∀ i, ‖(t i : Ω)‖ < 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e) ((S.val : S →+* Ω).comp (evalSecondChart X S hC2S t)) := by
  have hle : ∀ q, ‖(S.val : S →+* Ω) (evalSecondChart X S hC2S t q)‖ ≤ 1 := by
    intro q
    show ‖((evalSecondChart X S hC2S t q : S) : Ω)‖ ≤ 1
    rw [coe_evalSecondChart, MvPolynomial.eval₂_eq']
    refine norm_sum_le_one _ _ fun d _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (norm_centerSubring_le_one X _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ht i).le
  refine ⟨hle, fun q hq => ?_⟩
  refine Submodule.span_induction (p := fun q _ => ‖((S.val : S →+* Ω).comp (evalSecondChart X S hC2S t)) q‖ < 1)
    ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨r, hr, rfl⟩
    show ‖((evalSecondChart X S hC2S t (MvPolynomial.C r) : S) : Ω)‖ < 1
    rw [coe_evalSecondChart, eval₂_C]
    show ‖(((secondChartInclusion X S hC2S) r : S) : Ω)‖ < 1
    rw [coe_secondChartInclusion]
    have h1 : ‖(((r : centerSubring X.C₂) : K) : Ω)‖₊ < 1 := hr
    have h2 := NNReal.coe_lt_coe.mpr h1
    simpa using h2
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · intro x y _ hy
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hle x)).trans_lt hy

theorem val_comp_evalSecondChart_eq_evalPoint (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S) :
    (S.val : S →+* Ω).comp (evalSecondChart X S hC2S t) =
      Desingularization.HenselianFunctions.evalPoint ((S.val : S →+* Ω).comp (secondChartInclusion X S hC2S)) (fun i => (t i : Ω)) := by
  ext q
  · simp [evalSecondChart, Desingularization.HenselianFunctions.evalPoint, secondChartInclusion]
  · simp [evalSecondChart, Desingularization.HenselianFunctions.evalPoint]

theorem algHom_comp_evalSecondChart_eq_evalPoint (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S) (t : Fin X.e → S)
    (π : S →ₐ[k] Ω) (π₂ : centerSubring X.C₂ →+* Ω) (h1 : ∀ b, π₂ b = π (secondChartInclusion X S hC2S b)) (v : Fin X.e → Ω)
    (hv : ∀ i, π (t i) = v i) : (π : S →+* Ω).comp (evalSecondChart X S hC2S t) = Desingularization.HenselianFunctions.evalPoint π₂ v := by
  ext q
  · simp [evalSecondChart, Desingularization.HenselianFunctions.evalPoint, h1]
  · simp [evalSecondChart, Desingularization.HenselianFunctions.evalPoint, hv]

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
