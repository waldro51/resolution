module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalUniformizationThick
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
public import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
public import Mathlib.RingTheory.PowerSeries.Basic
public import Desingularization.HahnEmbedding.RealHahnSeries

@[expose] public section

section LogCoordinateSystem

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure LogCoordinateSystem (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) K B ∧ (R : Set Ω) = centerLocalization (normValuation Ω) B
  x_mem : ∀ i, x i ∈ R ∧ x i ≠ 0 ∧ ‖x i‖ < 1
  y_mem : ∀ j, y j ∈ R ∧ ‖y j‖ < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, ‖f‖ < 1 → MemIdealSpan R (Sum.elim x y) f
  res_pb : ∀ f ∈ R, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    ‖f - ∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1
  res_pind : ∀ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) →
    ‖∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω‖ < 1 → ∀ I, ‖g I‖ < 1
  pb : ∀ f ∈ K, ∃! a : (Fin r ⊕ Fin c ⊕ Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
    f = ∑ I, (∏ j, (Sum.elim x (Sum.elim y W) j) ^ (I j : ℕ)) * a I ^ ringExpChar Ω

variable {K : IntermediateField k Ω}
abbrev LogCoordinateSystem.CoordinateIndex (σ : LogCoordinateSystem K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def LogCoordinateSystem.coordinateFamily (σ : LogCoordinateSystem K) : σ.CoordinateIndex → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def LogCoordinateSystem.translationFactor (σ : LogCoordinateSystem K) : σ.CoordinateIndex → Ω := Sum.elim σ.x fun _ => 1

structure CoordinateTranslation (K : IntermediateField k Ω) where
  σ : LogCoordinateSystem K
  l : σ.CoordinateIndex
  τ : K →ₐ[(⊥ : Subfield k)] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  apply_coordinate : ∀ i (f n : K), (f : Ω) = σ.coordinateFamily i → (n : Ω) = σ.translationFactor i →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end LogCoordinateSystem

open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def IsIsometricEmbedding (η : SeminormPoint k K) (P : K →ₐ[k] Ω) : Prop := η.R = ⊤ ∧ ∀ f, ‖P f‖ = η.v f

def MaximalIdealNormBounded (η : SeminormPoint k K) (R : Subalgebra k K) : Prop := ∃ c < 1, ∀ f ∈ nonUnitsIn R, η.v f ≤ c

def IsImageField (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) : Prop := ∀ z, z ∈ L ↔ ∃ f, P f = z

noncomputable def inverseMove (p : LocalPresentation k K) (f : K) : MvPowerSeries (Fin p.N) K :=
  subst (fun i => if p.ε i then -X i * (1 + C p.T * X i)⁻¹ else -X i) (p.τ f)
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def PointIsValuation : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : SeminormPoint k K), η.R = ⊤ →
  ∃ v : Valuation K ℝ≥0, (∀ f, (v f : ℝ) = η.v f) ∧ ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1

def EssFiniteTypeOfIntermediateField : Prop := ∀ {K : Type u} [Field K] [Algebra k K], Algebra.EssFiniteType k K →
  ∀ K₀ : IntermediateField k K, Algebra.EssFiniteType k K₀

def IsometricEmbeddingExtendsToGauss : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {Ω : Type u} [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {s : ℕ} (η : SeminormPoint k K) (η' : SeminormPoint k K') (i : K →ₐ[k] K') (v : Fin s → K')
  (c : Fin s → ℝ) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (u : Fin s → Ω), IsIsometricEmbedding η P → IsImageField P L → IsPureTranscendentalBy i v → IsGaussExtension i v c η η' → (∀ a, 0 < c a) →
  IsGaussTuple (normValuation Ω) L.val u (fun a => (c a).toNNReal) →
  ∃ P' : K' →ₐ[k] Ω, IsIsometricEmbedding η' P' ∧ IsImageField P' (adjoinTuple L u) ∧ (∀ f, P' (i f) = P f) ∧ ∀ a, P' (v a) = u a

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
