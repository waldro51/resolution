module

public import Desingularization.HironakaResolution.BlowupUniversalProperty

@[expose] public section

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace Desingularization.LogResolution.CharZeroEmbeddedResolution

structure SequenceOfBlowups (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  tower : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : tower.obj (op 0) ≅ X
  center : ∀ i : ℕ, (tower.obj (op i)).IdealSheafData
  isBlowup : ∀ i : ℕ, i < length →
    Desingularization.Blowup.IsBlowupAlongIdealSheaf (tower.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace SequenceOfBlowups

variable {X : Scheme.{u}}

end SequenceOfBlowups

def IsRegularParameterSystem (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

abbrev specMapAlgebraMap (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev baseChange {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (specMapAlgebraMap k K)

end Desingularization.LogResolution.CharZeroEmbeddedResolution

end

end
