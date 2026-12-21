module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

def IsLocallyPrincipalNonZeroDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowupAlong {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsLocallyPrincipalNonZeroDivisor (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsLocallyPrincipalNonZeroDivisor (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure Variety (k : Type u) [Field k] where
  X : Scheme.{u}
  s : X ⟶ Spec (CommRingCat.of k)
  reduced : IsReduced X
  separated : IsSeparated s
  lft : LocallyOfFiniteType s
  qc : QuasiCompact s

structure TowerOfBlowups (X : Scheme.{u}) where
  Y : ℕ → Scheme.{u}
  p : ∀ i, Y i ⟶ X
  π : ∀ i, Y (i + 1) ⟶ Y i
  c : ∀ i, (Y i).IdealSheafData
  p_zero : IsIso (p 0)
  π_p : ∀ i, π i ≫ p i = p (i + 1)
  blowup : ∀ i, IsBlowupAlong (π i) (c i)

structure ColoredTower (X : Scheme.{u}) extends TowerOfBlowups X where
  B : ∀ i, ℕ → Set (Y i)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
