module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModel

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def StalkRegularNormalIffSubalgebra : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.stalkSubalgebra x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkSubalgebra x))

def NormalizedBlowupEqNormalizationBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : BirationalSpace k K) (J : IdealSheaf k K),
  (∀ R ∈ W, R ∈ spec R) → (∀ R ∈ W, ∃ T ⊆ (R : Set K), J R = spanIn R T) → normalizedBlowup W J = normalization (blowup W J)

def IsVarietyOfIntegrallyClosedStalks : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K),
  (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsNormalSeparatedVariety M.space

def IdealSheafIsCoherentIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData), I ≠ ⊥ → IsNormalSeparatedVariety M.space → IsCoherentIdeal M.space (M.idealOfSheaf I)

def GoodOfRegularOfOneMem [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : BirationalSpace k K) (π : IdealSheaf k K),
  IsNormalSeparatedVariety W → ∀ R ∈ W, IsRegularLocalRing R → (1 : K) ∈ π R → IsLogRegular π R

def IntegrallyClosedOfRegularModelPoint [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), IsRegularLocalRing (M.stalkSubalgebra x) → IsIntegrallyClosed (M.stalkSubalgebra x)

def ExistsInitialFrameOfNormalModel [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (π : IdealSheaf k K), (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) → IsCoherentIdeal M.space π →
  (∀ x, IsPrincipalAt π (M.stalkSubalgebra x)) → (∀ x, (1 : K) ∈ π (M.stalkSubalgebra x) → IsRegularLocalRing (M.stalkSubalgebra x)) →
  ∃ F : TorusVarietyWithBoundary k K 0, F.X = M.space ∧ F.π = π ∧ CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
