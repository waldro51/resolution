module

public import Desingularization.LogResolution.HahnFieldEmbeddings.PullbackIdentityPrinciple
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HahnSeriesTranslationFamily
public import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GaussTuple
public import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios

@[expose] public section

section GaussTupleScaledParameters

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.AdditiveWords.IdentityPrinciple
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_left_of_isGaussTuple_append (Z : GaussExtension Y) (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 := by
  have h := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective hG (Fin.castAdd_injective N X.e)
  have e1 : (Fin.append a Y.c ∘ Fin.castAdd X.e) = a := by
    funext i
    simp
  have e2 : ((1 : Fin (N + X.e) → ℝ≥0) ∘ Fin.castAdd X.e) = 1 := by
    funext i
    simp
  rw [e1, e2] at h
  exact h

theorem isGaussTuple_append_scaledParams (Z : GaussExtension Y) (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.s') 1 := by
  have ha := isGaussTuple_left_of_isGaussTuple_append Z hG
  have hK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono ((le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left) ha
  have hF := gaussTuplesOfAdjunctions (X := X) (Y := Y) Z hK
  have hle : (adjoinTuple (adjoinTuple K ![Y.u]) Z.b ⊔ IntermediateField.adjoin k (Set.range a)) ≤
      adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hs := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono hle hF.2.2.2.1
  have h := Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies.isGaussTuple_append hF.1 hs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e] at h
  exact h

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end GaussTupleScaledParameters

section ArrowParameterValues

open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.AdditiveWords.IdentityPrinciple
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem constantsAtRatio_mem_adjoinTuple (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    constantsAtRatio Z j c i ∈ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubalgebra := by
  have hu0 : Y.u ∈ adjoinTuple K ![Y.u] :=
    (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
  have hu : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) hu0
  have hb : Z.b j ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    (le_sup_right : adjoin _ _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin _ _ ⟨j, rfl⟩)
  have hd : Z.b j / Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := div_mem hb hu
  exact Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.aeval_mem _ hd (c i)

theorem isGaussTuple_arrowParameterValues (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (arrowParameterValues Y (constantsAtRatio Z j c)) 1 := by
  set L := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  let t : Fin (N + X.e) → L := Fin.append (fun _ => 0) fun i => -⟨constantsAtRatio Z j c i, constantsAtRatio_mem_adjoinTuple Z j c i⟩
  have h := Desingularization.LogResolution.PushedBall.GaussTupleTranslation.isGaussTuple_add_of_norm_le (isGaussTuple_append_scaledParams Z hG) t (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [t]
    · simp only [t, Fin.append_right, Pi.one_apply, NNReal.coe_one, IntermediateField.coe_neg, norm_neg]
      exact norm_constantsAtRatio_le_one hB.triv Z hj c j)
  have e : arrowParameterValues Y (constantsAtRatio Z j c) = fun i => Fin.append a Y.s' i + (t i : Ω) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [arrowParameterValues, t]
    · simp [arrowParameterValues, t, sub_eq_add_neg]
  rw [e]
  exact h

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end ArrowParameterValues

section TopologicalClosureAdjoin

open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  L.toSubfield.topologicalClosure.toIntermediateField fun c => subset_closure (L.algebraMap_mem c)

theorem mem_topologicalClosure_iff {L : IntermediateField k Ω} {x : Ω} : x ∈ topologicalClosure L ↔ x ∈ closure (L : Set Ω) := Iff.rfl

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end TopologicalClosureAdjoin
