module

public import Desingularization.LogResolution.HahnFieldEmbeddings.MovesOnPointsOver

@[expose] public section

section ValueWordFold

open Set

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

theorem apply_eq_of_index_eq (hExt : ExtendsToOpenParameters S R sh u h) {y₀ y₁ : Y} (hxi : S.xi y₀ = S.xi y₁)
    {α : Fin (M * N) → κ} (hα : MvPolynomial.aeval α (u y₀) ≠ 0) (s : κ) (z : Y)
    (hz0 : S.xi z = S.xi y₀) (hz1 : S.xi z = S.xi y₁) :
    ((h y₁ α s).1 ⟨z, hz1⟩).1 = ((h y₀ α s).1 ⟨z, hz0⟩).1 := by
  obtain ⟨g, hg, hgy⟩ := S.Gp_trans y₀ y₁ hxi
  subst hgy
  have hres : S.res g = 1 := S.Gp_res g hg
  set w : S.Fiber y₀ := ⟨g⁻¹ • z, by rw [S.xi_smul, S.Gp_xi _ (inv_mem hg), hz0]⟩ with hw
  have h1 := hExt.smul g y₀ α s w ⟨z, hz1⟩ hα (by simp [w])
  simp only [hres, AlgEquiv.one_apply] at h1
  have h2 := (h y₀ α s).2.1 g hg w ⟨z, hz0⟩ (by simp [w])
  rw [h1, h2]

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding

end ValueWordFold

open Set
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem norm_add_le_one {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

section
variable [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
  (ℓ : Fin e → ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)

theorem foldr_act_mem_pointsOver (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (l : List (Fin e)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : l.foldr (fun i Q => (ℓ i).act Q ![s i]) P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := by
  induction l with
  | nil => exact hP
  | cons j l ih =>
    exact act_mem_pointsOver (ℓ j) ih fun i => by fin_cases i; exact hs j

theorem foldr_act_apply_eq (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ s' : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) :
    l.foldr (fun i Q => (ℓ i).act Q ![s i]) P f = P f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [hf j _ (foldr_act_mem_pointsOver ℓ s hs l hP) _ (fun i => by fin_cases i; exact hs j), ih]

theorem foldl_act_apply_eq (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) (f : K)
    (hf : ∀ j, ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ s' : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s' i‖ ≤ 1) → (ℓ j).act P s' f = P f)
    (l : List (Fin e)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) :
    l.foldl (fun Q i => (ℓ i).act Q ![s i]) P f = P f := by
  induction l generalizing P with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    have h1 : ∀ i, ‖(![s j] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) i‖ ≤ 1 := fun i => by fin_cases i; exact hs j
    rw [ih (act_mem_pointsOver (ℓ j) hP h1), hf j _ hP _ h1]

end

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
