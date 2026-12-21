module

public import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting

@[expose] public section

section IsometriesPermuteFibers

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

def IsometriesPermuteFibers (S : TangentModelData p ι t j) (hj : j ≤ n) : Prop :=
  (∀ (g : P ≃ₐ[k] P) (a : Fin n → P), (∀ x, ‖g x‖ = ‖x‖) → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → (∀ h : S.M, g (ι h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) →
    (∀ b : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → ∃ b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' ∧ ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) ∧
    ∀ b b' c c' : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' →
      (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h)) → (∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (S.Φ h)) →
      ((∀ m, b (Fin.castLE hj m) = c (Fin.castLE hj m)) ↔ ∀ m, b' (Fin.castLE hj m) = c' (Fin.castLE hj m)) ∧
      ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → S.M),
        blockNorm S hj (fun m => b' (Fin.castLE hj m)) (fun s => g (x s)) h =
          blockNorm S hj (fun m => b (Fin.castLE hj m)) x h) ∧
  (∀ b c : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → (∀ h : S.M, Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ h)) → b = c) ∧
  ∀ Q : S.M →ₐ[k] P, Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => ι h) Q → ∃ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)
end

variable (k : Type u) [Field k] (p : ℕ)

def IsometriesPermuteFibersOfSeparatingBasis : Prop := ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ _} _ η => ∀ (n : ℕ) (t : Fin n → K) (j : ℕ) (hj : j ≤ n)
  (S : TangentModelData p η t j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → IsSeparatingBasis k t → IsometriesPermuteFibers S hj

end Desingularization.LogResolution.AnalyticFrames

end IsometriesPermuteFibers

section TaylorLevelProperties

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable (k : Type u) [Field k] (p : ℕ)

def TaylorProperties (κ : QuotientKind) : Prop := ForallDescentLevel k p κ fun {_ P _ _ _ _ _ _ _ η n _ j _} _ _ Y =>
  (∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h) ∧ (∀ h : Y.S.M, η h ∈ Y.KKj) ∧
  ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x)

def WholeLevelProperties : Prop := ForallDescentLevel k p .top fun _ _ Y => Y.Kj = Y.T.K' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w₀ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w

end Desingularization.LogResolution.AnalyticFrames

end TaylorLevelProperties
