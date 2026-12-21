module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.GroupTheory.Index

@[expose] public section

open scoped BigOperators
namespace Desingularization.CommutativeAlgebraAndCones.RationalCones

def IsImageLattice {C C' : Type} [Fintype C] (Λ : AddSubgroup (C → ℤ)) (Φ : C' → C → ℚ) (Λ' : AddSubgroup (C' → ℤ)) :
    Prop :=
  ∀ μ : C' → ℤ, μ ∈ Λ' ↔ ∃ l ∈ Λ, ∀ ξ, (μ ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ)

def IsStarSubdivisionCone {C C' : Type} [Fintype C] [DecidableEq C] (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) :
    Prop :=
  Φ o = v ∧ (∀ ξ, ξ ≠ o → Φ ξ = Pi.single (g ξ) 1) ∧ (∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') ∧
  (∀ j, 0 ≤ v j)

def StarSubdivisionFiniteIndexIff : Prop := ∀ (C C' : Type) [Fintype C] [DecidableEq C] [Fintype C'] (Λ : AddSubgroup (C → ℤ))
    (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C') (Λ₀ : AddSubgroup ({ξ // ξ ≠ o} → ℤ))
    (g : C' → C) (v : C → ℚ),
  IsImageLattice Λ Φ Λ' → IsStarSubdivisionCone Φ o g v → IsImageLattice Λ (fun ξ => Φ ξ.1) Λ₀ →
  (∃ l ∈ Λ, (∀ ξ, ξ ≠ o → l (g ξ) = 0) ∧ ∑ j, v j * (l j : ℚ) ≠ 0) →
  (Λ'.FiniteIndex ↔ Λ₀.FiniteIndex)

end Desingularization.CommutativeAlgebraAndCones.RationalCones
