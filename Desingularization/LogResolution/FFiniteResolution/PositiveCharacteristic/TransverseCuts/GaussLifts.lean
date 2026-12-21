module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure IsGaussLift (η : SeminormPoint k K) (P : List (LocalPresentation k K)) (Am : Subalgebra k K) (C : LogRegularLocalRing η) (h H : K) (i : K →ₐ[k] K') (u : K')
    (m : ℝ) (η₁ : SeminormPoint k K) (η' η₁' : SeminormPoint k K') (R' : Subalgebra k K') (ψ : LocalPresentation k K') : Prop where
  vars : IsPureTranscendentalBy i ![u]
  m_pos : 0 < m
  m_lt : m < 1
  xval : ∀ l, η₁'.v (i (C.x l)) = η.v (C.x l)
  gext : IsGaussExtension i ![u] ![m] η η'
  gext₁ : IsGaussExtension i ![u] ![m] η₁ η₁'
  top : η₁.R = ⊤ ∧ η'.R = ⊤ ∧ η₁'.R = ⊤
  fixes_presentations : ∀ p ∈ P, IsInvariantUnderUnitPolydisc η₁ p.τ
  H_pow : ∃ N : ℕ, H = h ^ N
  pt : IsPoint R'
  cen : η'.HasCenterOn R'
  cen₁ : η₁'.HasCenterOn R'
  loc : R' ∈ spec (Algebra.adjoin k (i '' (Am : Set K) ∪ {u / i H}))
  dom : Dominates R' (C.R.map i)
  u_mem : u / i H ∈ nonUnitsIn R'
  fam : IsFamily η₁' R' (Algebra.adjoin k (i '' (Am : Set K) ∪ {u / i H})) ψ
  scales : IsUnitMultiple R' ψ.τ (i h * (u / i H))
  gauss : ∀ R'' : Subalgebra k K', η'.HasCenterOn R'' → IsNoetherianRing R'' → Preserves ψ.τ R'' →
    ∀ f ∈ R'', η₁'.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η' (ψ.τ f)
  ball : IsInvariantUnderEtaleBall η₁'
end
variable (k : Type u) [Field k]

variable [Desingularization.LogResolution.FFiniteCharPos k]
def StableModelOfPreservedChart : Prop := ∀ (A : LocalizedFrame k) (s : IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (p : A.K)
  (C : LogRegularLocalRing η), A.IsStable s → η.R = ⊤ → IsCenterOnBlowup A.F s η R → A.c.IsPresentationWordAt R l → A.boundaryIdeal R = spanIn R {p} → C.HasMonomialDenominators R → C.IsMonomial p →
  p / ∏ i, C.x i ∈ C.R → (∀ q ∈ l, C.PreservesRingAndMonomials q.τ) →
  ∃ I, A.IsStable I ∧ ∃ ξ, IsCenterOnBlowup A.F I η ξ ∧ IsLogRegular A.boundaryIdeal ξ ∧ Dominates ξ R
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
