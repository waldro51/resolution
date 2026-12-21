module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems

@[expose] public section

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] {σ : Type}

def FiberSystemCloseToConstant {n : ℕ} (t : Fin n → K) (j s e' : ℕ) (η : K → Q) (Ψ : K → MvPowerSeries σ Q) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ m : Fin n, max j s ≤ (m : ℕ) → (m : ℕ) < s + e' → Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (t m) - C (η (t m))) ≤ ρ

end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

section
variable {k} {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure IsUniversalPolydiscMap (η : K →ₐ[k] P) (M : IntermediateField k K) {l m : ℕ} (tb : Fin l → M) (Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    Prop where
  const : ∀ h : M, constantCoeff (Ψ h) = η h
  contr : ∀ (h : M) I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖
  base : ∀ h : M, h ∈ IntermediateField.adjoin k (Set.range tb) → Ψ h = C (η h)
  et : ∃ y : Fin m → M, Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun l => Ψ (y l)) ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)
  max : ∀ (E : BigIsometricExtension k P) (m' : ℕ) (Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q), (∀ h : M, constantCoeff (Ψ' h) = E.i (η h)) →
    (∀ (h : M) I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) →
    (∀ h : M, h ∈ IntermediateField.adjoin k (Set.range tb) → Ψ' h = C (E.i (η h))) →
    ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m' E.Q, (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ l) ∧ constantCoeff (τ l) = 0) ∧
      ∀ h, Ψ' h = subst τ (map (E.i : P →+* E.Q) (Ψ h))

end

def FiberSystemCloseToConstantAtFlowStart : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j _hj} _ Y => ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y)
  (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
  (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q) (s e' : ℕ) (kst : Subfield K) (al : kst →+* Y.T.K') (ρ0 ρ₃ : ℝ),
  ρ0 < 1 → ρ₃ < 1 → (∀ c : kst, ‖η c - ((al c : Y.T.K') : P)‖ ≤ ρ0) →
  (∀ (c : kst) (m : ℕ), 0 < m → ‖PowerSeries.coeff m (W.ψ (al c))‖ ≤ ρ₃) →
  (∀ m : Fin n, max j s ≤ (m : ℕ) → (m : ℕ) < s + e' → (m : ℕ) ≠ j → ∃ q : ℕ, t m ^ p ^ q ∈ kst) →
  (max j s ≤ j → j < s + e' → ‖((W.lam : Y.T.K') : P)‖ < 1) →
  Desingularization.LogResolution.ArtinSchreierFlows.IsGoodFiberSystem W y Ψ → Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l →
  FiberSystemCloseToConstant t j s e' (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
