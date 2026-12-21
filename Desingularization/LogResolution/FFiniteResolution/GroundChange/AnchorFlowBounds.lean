module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolydiscHull
public import Desingularization.LogResolution.OrthonormalFrames.RestrictionToFiber
public import Desingularization.LogResolution.AdditivePolynomials.BoundedCoefficients

@[expose] public section

section FiberSubConstant

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstant
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ThickLocalUniformization

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma charP_mvPowerSeries (p : ℕ) [CharP P p] : CharP (MvPowerSeries σ P) p :=
  charP_of_injective_algebraMap (algebraMap P (MvPowerSeries σ P)).injective p

lemma pow_char_pow_sub_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP P p] (F G : MvPowerSeries σ P) (d : ℕ) :
    F ^ p ^ d - G ^ p ^ d = (F - G) ^ p ^ d := by
  have := charP_mvPowerSeries (σ := σ) (P := P) p
  rw [sub_pow_char_pow]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma norm_coeff_restrictToFiber_le (F : MvPowerSeries (Fin n) P) {B : ℝ} (hF : ∀ I, ‖coeff I F‖ ≤ B) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (restrictToFiber (j := j) F)‖ ≤ B := hF _

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

noncomputable def fiberSubConstant (S : TangentModelData p ι t j) (h : S.M) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P :=
  restrictToFiber (j := j) (S.Φ h) - C (ι h)

lemma hasBoundedCoeffs_fiberSubConstant (S : TangentModelData p ι t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberSubConstant S h) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖ι h‖, fun I => norm_coeff_restrictToFiber_le _ (fun I' => S.vc.contr h I') I⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)

end

lemma algHom_sub_C_pow_char_pow {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p m : ℕ} [Fact p.Prime] [CharP P p] (η : K →ₐ[k] P) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (h : K) (d : ℕ) :
    Ψ (h ^ p ^ d) - C (η (h ^ p ^ d)) = (Ψ h - C (η h)) ^ p ^ d := by
  rw [map_pow, map_pow, map_pow, pow_char_pow_sub_pow_char_pow p]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberCloseToConstant

end FiberSubConstant

section AnchorFlowBounds

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ThickLocalUniformization

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def FiberSystemCloseToConstantAtFlowStartOfWound : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j _hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
  ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y) (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q),
    Desingularization.LogResolution.ArtinSchreierFlows.IsGoodFiberSystem W y Ψ → Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l →
    FiberSystemCloseToConstant t j Y.sF Y.eF (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))

def FiberCloseToConstantOfRelativePBasis : Prop := Desingularization.LogResolution.DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
  (hj : j ≤ n) (S : TangentModelData p η t j) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
  Desingularization.LogResolution.AlgClosedValuedFields.ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  Desingularization.LogResolution.FiberSystems.IsRelativePBasis (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y → Desingularization.LogResolution.FiberSystems.IsFiberSystem (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y η Ψ → FiberSystemCloseToConstant t j s e' η Ψ →
  Desingularization.LogResolution.AlgClosedValuedFields.HasFiberCloseToConstant k p S s e'

def ExistsLeafAnchor : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Δ.IsWound → ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y) (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W),
  ∃ an : Desingularization.LogResolution.DeckTransformations.GroundFieldApproximation p (Z.E.i.comp η).toRingHom Z.κ.fieldRange, an.kst = Y.T.an.kst ∧
    (∀ (c : K) (hc : c ∈ an.kst) (hc' : c ∈ Y.T.an.kst),
      ((an.al ⟨c, hc⟩ : Z.κ.fieldRange) : Z.E.Q) = Z.κ (Y.T.an.al ⟨c, hc'⟩)) ∧
    ∀ i, ∃ m : Fin n, (m : ℕ) < j ∧ (an.s0 i : K) = t m

def FlowMovesApproxHomBounded : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y,
    ∃ ρ₃ : ℝ, ρ₃ < 1 ∧ ∀ (c : Y.T.an.kst) (m : ℕ), 0 < m → ‖PowerSeries.coeff m (W.ψ (Y.T.an.al c))‖ ≤ ρ₃

def NormSlopeLtOneOfRemovedCoord : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y,
    max j Y.sF ≤ j → j < Y.sF + Y.eF → ‖((W.lam : Y.T.K') : P)‖ < 1

def LastCoordMemExactBasis : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  Y.sF ≤ j → j < Y.sF + Y.eF → ∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj

def FiberSystemEqSubstRestrictToFiber : Prop := Desingularization.LogResolution.DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
  (hj : j ≤ n) (S : TangentModelData p η t j) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
  Desingularization.LogResolution.AlgClosedValuedFields.ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  Desingularization.LogResolution.FiberSystems.IsRelativePBasis (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y → Desingularization.LogResolution.FiberSystems.IsFiberSystem (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y η Ψ →
  ∃ c : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P, (∀ l, CoeffNormLeOne (c l) ∧ constantCoeff (c l) = 0) ∧
    (∀ f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst c f) = Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
    ∀ h : S.M, Ψ (h : K) = subst c (restrictToFiber (j := j) (S.Φ h))

def FlatLevelOrthonormalOverUnitBall : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y => Y.T.toUltrametricSetting.OrthonormalOverUnitBall

def FlowMovingBasisUniformlyBounded : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y,
    (∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj) → ∀ b, ∃ r : ℝ, r < 1 ∧ ∀ m : ℕ, 0 < m →
      ‖PowerSeries.coeff m (W.ψ (Y.T.an.al (Y.T.an.ss b)))‖ ≤ r

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

end AnchorFlowBounds
