module

public import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap

@[expose] public section

open Set
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u v w x

def IsBalancedWord {I : Type*} {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool)) : Prop :=
  (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).Perm sh

def ExistsBalancedAdditiveWord : Prop :=
  ∀ (k : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n), ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ →
    (∀ i, S.MovesCompose i) → S.ConnectedNilpotent → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀),
    ∃ (M : ℕ) (sh : List (((I × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh ∧
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        (∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) ∧
        (∃ s, S.evalShape R sh α s y ≠ y) ∧
        (∀ β s t, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) β →
          S.evalShape R sh α s (S.evalShape R sh β t y) = S.evalShape R sh β t (S.evalShape R sh α s y)) ∧
        ∀ i b s, S.MovePreservesIndex i → S.IsLegal y b →
          S.evalShape R sh α s (S.mv (i, true) b y) = S.mv (i, true) b (S.evalShape R sh α s y)) ∧
      ∀ (i : I) (y : Y) (c : Fin N → κ) (B : Set κ), S.IsLegal y c →
        (AlgebraicIndependent.matroid k κ).IsRkFinite B → (S.L (S.xi y) : Set κ) ⊆ B →
        range c ⊆ B →
        (∀ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α → ∃ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' ∧ ∀ s y', S.xi y' = S.xi y →
          S.evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (S.evalShape R sh α' s y')) ∧
        (∀ α', Desingularization.AbsorbingWords.IsGenericFamilyOver k B α' → ∃ α, Desingularization.AbsorbingWords.IsGenericFamilyOver k B α ∧ ∀ s y', S.xi y' = S.xi y →
          S.evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (S.evalShape R sh α' s y'))

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

end

end Desingularization.LogResolution.AdditiveWords
