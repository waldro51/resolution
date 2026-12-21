module

public import Desingularization.HahnEmbedding.RealHahnSeries

@[expose] public section

open Set

namespace Desingularization.AbsorbingWords
universe u v w x

def HahnSeriesSphericallyComplete : Prop := ∀ (κ : Type u) [Field κ], SphericallyComplete (RealHahnSeries κ)

def HahnSeriesIsAlgClosed : Prop := ∀ (κ : Type u) [Field κ] [IsAlgClosed κ], IsAlgClosed (RealHahnSeries κ)

def ExistsAutMovingCoeffNotMem : Prop :=
  ∀ (k : Type u) (κ : Type v) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
    (A : IntermediateField k κ) [IsAlgClosed A] (b b' : RealHahnSeries κ) (γ : ℝ),
    b.coeff γ ∉ A → (∀ δ < γ, b.coeff δ ∈ A) → (∀ δ ≤ γ, b'.coeff δ = b.coeff δ) →
    ∃ ρ ∈ grTrivialAut k (RealHahnSeries κ), ρ b = b' ∧ ∀ c : RealHahnSeries κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c

end Desingularization.AbsorbingWords
