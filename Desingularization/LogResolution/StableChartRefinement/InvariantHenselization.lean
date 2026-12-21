module

public import Desingularization.LogResolution.StableChartRefinement.ExtendedSecondChartPoint
public import Desingularization.LogResolution.StableChartRefinement.PointMapIsometryInvariance
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
public import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround

@[expose] public section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def IsCompatibleAutomorphism (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) : Prop := (∀ y, ‖g y‖ = ‖y‖) ∧
  (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
  MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g

structure InvariantHenselization (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) where
  S : Subalgebra k Ω
  hS : (S : Set Ω) = localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c))
  C : ValuationChart (normValuation Ω) (adjoinTuple Z.Qb.fieldRange (Fin.append a Y.c))
  hC : C.R = centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)
  TS : centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) ≤ S
  adjoin_le : centerSubalgebraSupAdjoin Z.R₁ a ≤ S
  le1 : ∀ f ∈ S, ‖f‖ ≤ 1
  inv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S
  gS : ∀ f ∈ S, g f ∈ S
  gS' : ∀ f ∈ S, g.symm f ∈ S
  G : C.IsCenterOfFiniteType Y.pushedGround
  full : IsFull (normValuation Ω) (adjoinTuple Z.Qb.fieldRange (Fin.append a Y.c))

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem familyParams_mem_centerSubalgebraAdjoin_append (Z : GaussExtension Y) (i : Fin X.e) : Y.c i ∈ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := by
  have := apply_mem_centerSubalgebraAdjoin (a := Fin.append a Y.c) Z.R₁ (Fin.natAdd N i)
  simpa using this

def InvariantHenselization.parameter (E : InvariantHenselization Z g) (i : Fin X.e) : E.S := ⟨Y.c i, E.TS (familyParams_mem_centerSubalgebraAdjoin_append Z i)⟩

def InvariantHenselization.restrictToAdjoin (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω := σ.comp (Subalgebra.inclusion E.adjoin_le)

def InvariantHenselization.restrictAlgHom (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) : E.S →ₐ[k] E.S :=
  AlgHom.codRestrict ((h : Ω →ₐ[k] Ω).comp E.S.val) E.S (fun f => hh _ f.2)

def InvariantHenselization.compAutomorphism (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[k] Ω) : E.S →ₐ[k] Ω :=
  σ.comp (E.restrictAlgHom h hh)

@[simp] theorem InvariantHenselization.compAutomorphism_apply (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[k] Ω)
    (f : E.S) : E.compAutomorphism h hh σ f = σ ⟨h f, hh _ f.2⟩ := rfl

@[simp] theorem InvariantHenselization.restrictToAdjoin_apply (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) (f : centerSubalgebraSupAdjoin Z.R₁ a) :
    E.restrictToAdjoin σ f = σ ⟨f, E.adjoin_le f.2⟩ := rfl

def InvariantHenselization.IsPoint (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) : Prop := IsCentredPoint E.S ![] σ

def InvariantHenselization.MovesBoundaryByUnits (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) : Prop := ∀ i, ∃ w ∈ E.S, ‖w‖ = 1 ∧ h (Z.R₁.x i) = Z.R₁.x i * w

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
