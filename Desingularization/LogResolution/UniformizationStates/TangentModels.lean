module

public import Desingularization.LogResolution.UniformizationStates.ValuedPBasisFrames
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Desingularization.CompleteValuedFields.AffineLineFibrationDefs

@[expose] public section

section UniformizationStates

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

noncomputable def restrictToFiber {n j : ℕ} {P : Type u} [CommRing P] (f : MvPowerSeries (Fin n) P) :
    MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P := fun I => coeff (Finsupp.mapDomain Subtype.val I) f

structure UniformizationState (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    {n : ℕ} (t : Fin n → K) (j : ℕ) where
  P : Type u
  [nf : NormedField P]
  [um : IsUltrametricDist P]
  [alg : Algebra k P]
  big : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P
  ι : K →ₐ[k] P
  iso : ∀ g, ‖ι g‖ = v g
  F : IntermediateField k P
  y : Fin n → F
  e : Fin n → ℕ
  root : ∀ m, (y m : P) ^ p ^ e m = ι (t m)
  e_anti : ∀ m m' : Fin n, m ≤ m' → e m' ≤ e m
  e_base : ∀ m m' : Fin n, (m : ℕ) < j → (m' : ℕ) < j → e m = e m'
  F_eq : F = ι.fieldRange ⊔ IntermediateField.adjoin k (Set.range fun m => (y m : P))
  Φ : F →ₐ[k] MvPowerSeries (Fin n) P
  vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p F.val Φ
  base : ∀ m : Fin n, (m : ℕ) < j → Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ (y m))
  hv : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P
  hv_mem : ∀ l, hv l ∈ Submodule.span P (Set.range fun h : F => restrictToFiber (j := j) (Φ h))
  hv_zero : ∀ l, constantCoeff (hv l) = 0
  hv_le : ∀ l I, ‖coeff I (hv l)‖ ≤ 1
  hv_jac : ‖Matrix.det (Matrix.of fun l m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => coeff (Finsupp.single m 1) (hv l))‖ = 1
  ex : F →ₐ[k] MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P
  ex_restr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)
  ex_eq : ∀ h, subst hv (ex h) = restrictToFiber (j := j) (Φ h)
  cls : ∀ h : F, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖(h : P)‖

end Desingularization.LogResolution.AlgClosedValuedFields

end UniformizationStates

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

def CoeffNormLeOne {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

def ConstantCoeffDominates {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) : Prop :=
  constantCoeff f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure TangentModelData (p : ℕ) (ι : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) where
  M : IntermediateField k K
  a : ℕ
  pow_mem : ∀ g : K, g ^ p ^ a ∈ M
  base_mem : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M
  Φ : M →ₐ[k] MvPowerSeries (Fin n) P
  vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (ι.comp M.val) Φ
  base : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ ⟨t m.1, base_mem m⟩)

namespace TangentModelData
variable {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (S : TangentModelData p ι t j)

def HasNormDetectingFibers : Prop :=
  ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P,
    (∀ l, y l ∈ Submodule.span P (Set.range fun h : S.M => restrictToFiber (j := j) (S.Φ h)) ∧ CoeffNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

end TangentModelData
end

variable (k : Type u) [Field k] (p : ℕ)

def HasFiberCloseToConstant {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n : ℕ}
    {t : Fin n → K} {j : ℕ} (S : TangentModelData p ι t j) (s e' : ℕ) : Prop :=
  ∃ ρ : ℝ, ρ < 1 ∧ ∀ (b : ℕ) (hb : s + b < n), b < e' → j ≤ s + b →
    Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (S.Φ ⟨t ⟨s + b, hb⟩ ^ p ^ S.a, S.pow_mem _⟩) - C (ι (t ⟨s + b, hb⟩ ^ p ^ S.a))) ≤ ρ

def ExistsTangentModelState {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K) (j s e' : ℕ) :
    Prop :=
  ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P ∧ (∀ g, ‖ι g‖ = v g) ∧
    (Cardinal.mk (Set.range ι) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∧
    ∃ S : TangentModelData p ι t j, S.HasNormDetectingFibers ∧ HasFiberCloseToConstant k p S s e'

def ThickOfPowMem : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), HasFinitePBasis K → HasBoundedDerivations k v →
    ∀ (M : IntermediateField k K) (a : ℕ), (∀ g : K, g ^ p ^ a ∈ M) →
      HasBoundedDerivations k (v.comap (algebraMap M K))

def ExistsPthRootChart : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ P) (i : σ), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      coeff (Finsupp.single i 1) f ≠ 0 →
      (∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖) →
      ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
        (∀ m, CoeffNormLeOne (c m) ∧ constantCoeff (c m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧
        g ^ p = subst (fun m => if m = i then (X m : MvPowerSeries σ P) ^ p else X m) (subst c f) ∧
        coeff (Finsupp.single i 1) g ≠ 0

def IsFlow {σ : Type} [DecidableEq σ] {P : Type u} [NormedField P] (β : σ → MvPowerSeries σ P) (i : σ)
    (lam : P) (φ : σ → MvPowerSeries (Option σ) P) : Prop :=
  (∀ m, CoeffNormLeOne (φ m) ∧ constantCoeff (φ m) = 0) ∧
  (∀ m (I : σ →₀ ℕ), coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries σ P)) ∧
  ∀ m, subst φ (β m) = subst (fun m' => (X (some m') : MvPowerSeries (Option σ) P)) (β m) +
    if m = i then C lam * X none else 0

noncomputable def taylorShift {P : Type u} [NormedField P] (e₀ : P) (H : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m => ∑' l : ℕ, ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * e₀ ^ l

def ArtinSchreierSplitsOn {P : Type u} [NormedField P] (π : P) (H : PowerSeries P) (e₀ : P) (r : ℝ) : Prop :=
  ∃ y : PowerSeries P, y ^ p - PowerSeries.C (π ^ (p - 1)) * y = taylorShift e₀ H ∧
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) Filter.atTop (nhds 0)

end Desingularization.LogResolution.AlgClosedValuedFields
