module

public import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBalls
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleExtensionBounds
public import Desingularization.LogResolution.StableChartRefinement.LogNormalizer

@[expose] public section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace ChartRingPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - f‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthScale_mul_scaledParams_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  have h := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ (MvPolynomial.C ⟨b, hb4⟩) = ((b : K) : Ω) := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [e] at h
  rw [Y.Q_eq b f hf, hf]
  exact h

theorem mem_adjoinTuple_gaussVariable_of_mem_secondChart (Y : PushedValuationWithFamilies X) {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ adjoinTuple K ![Y.u] :=
  (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (MonomialElements.mem_of_mem_centerRing X.C₂ hf)

theorem mem_thirdChart_of_mem_secondChart {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ X.C₃.R := (X.h₃ true).le.1.1 hf

noncomputable def pointOnChartRing (Y : PushedValuationWithFamilies X) : X.C₂.R →ₐ[k] Ω where
  toFun f := Y.Q ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩
  map_one' := map_one Y.Q
  map_mul' x y := map_mul Y.Q ⟨x, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y y.2⟩
  map_zero' := map_zero Y.Q
  map_add' x y := map_add Y.Q ⟨x, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y y.2⟩
  commutes' c := Y.Q.commutes c

theorem pointOnChartRing_apply (Y : PushedValuationWithFamilies X) (f : X.C₂.R) : pointOnChartRing Y f = Y.Q ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩ := rfl

theorem norm_pointOnChartRing_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (f : X.C₂.R) : ‖pointOnChartRing Y f - f‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₂ f.2⟩, mem_thirdChart_of_mem_secondChart f.2⟩ ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩ rfl

theorem norm_pointOnChartRing_monomialCoords [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (i : Fin X.C₂.r) (f : X.C₂.R) (hf : (f : Ω) = X.C₂.x i) :
    ‖pointOnChartRing Y f‖ = ‖X.C₂.x i‖ := by
  have hm : X.C₃.IsMonomial (X.C₂.x i) := MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoords X.C₂ i)
  rw [← hf] at hm ⊢
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₂ f.2⟩, mem_thirdChart_of_mem_secondChart f.2⟩ hm ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩ rfl

end ChartRingPoint
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
