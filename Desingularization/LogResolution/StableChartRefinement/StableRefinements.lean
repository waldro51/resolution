module

public import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
public import Desingularization.LogResolution.ValuationCharts.ProductCharts

@[expose] public section

section ChartHenselizationDescent

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k : Type u) [Field k] (Ω : Type u) [NormedField Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ChartHenselizationClosed : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg →
  (∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg w C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, w f ≤ 1) ∧ ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S) ∧
  (∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization κg w C.R → localHenselization κg w B ⊆ localHenselization κg w C.R) ∧
  ∀ (lam : κg →+* Ω), (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κg, ‖lam c - c‖ ≤ ρ) → (∀ c, lam c ∈ localHenselization κg w C.R) →
    ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ localHenselization κg w C.R → localHenselization lam.fieldRange w B ⊆ localHenselization κg w C.R

def ChartDescendsAlongEmbedding : Prop := ∀ κg : Subfield Ω, ∀ (K : IntermediateField k Ω) (A₁ A₂ : Subalgebra k Ω) (C₂ : ValuationChart w K) (ϑ : K →ₐ[k] Ω)
  (C' : ValuationChart w ϑ.fieldRange),
  (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : K, (c : Ω) ∈ κg → ‖ϑ c - c‖ ≤ ρ) → IsFull w K → IsFull w ϑ.fieldRange → 0 < C'.r → C'.IsCenterOfFiniteType (movedGround κg ϑ) →
  IsAffineModel κg w K A₁ → IsAffineModel κg w K A₂ → (C₂.R : Set Ω) = centerLocalization w A₂ →
  (∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization κg w C₂.R) →
  (∀ f ∈ A₂, f ∈ localHenselization (movedGround κg ϑ) w C'.R) → (∀ f ∈ C₂.R, w f < 1 → f / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) w C'.R) →
  C'.HasMonomialDenominators ((A₁.comap K.val).map ϑ) →
  (∀ i, ∃ a : Fin C'.r → ℤ, C₂.x i / ∏ l, C'.x l ^ a l ∈ localHenselization (movedGround κg ϑ) w C'.R ∧ w (C₂.x i / ∏ l, C'.x l ^ a l) = 1) →
  ∃ C₀ : ValuationChart w K, C₀.IsCenterOfFiniteType κg ∧ C₀.HasMonomialDenominators A₂ ∧ C₂.IsDominatedBy C₀ ∧ localHenselization κg w C₀.R = localHenselization (movedGround κg ϑ) w C'.R ∧
    ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization κg w C₀.R ∧ w (C'.x i / C₀.x (Fin.cast hr i)) = 1

end Desingularization.LogResolution.PushedBall

end ChartHenselizationDescent

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def IsInUnitBall (w : Valuation Ω ℝ≥0) (S : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (π : S →ₐ[k] Ω) : Prop :=
  (∃ θ : ℝ≥0, θ < 1 ∧ ∀ f : S, w (π f - f) ≤ θ) ∧ ∀ i (f : S), (f : Ω) = x i → w (π f - f) < w (x i)

def IsToricRefinement (C C' : ValuationChart w K) : Prop :=
  C.IsDominatedBy C' ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧ C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧
    C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x))

end
section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def IsStableAt (κg : Subfield Ω) (C : ValuationChart w K) {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a)) = localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a))
end

variable (k : Type u) [Field k] (Ω : Type u) [NormedField Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def ExistsStableRefinementOfFull : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg → IsFull w K → ∀ (A : Subalgebra k Ω) (N : ℕ) (a : Fin N → Ω)
  (S : Subalgebra k Ω) (n : ℕ) (g : Fin n → Ω ≃ₐ[k] Ω), IsGaussTuple w K.val a 1 → C.HasMonomialDenominators A →
  (S : Set Ω) = localHenselization κg w (C.R ⊔ Algebra.adjoin k (Set.range a)) →
  (∀ t, (∀ z, w (g t z) = w z) ∧ (∀ i, g t (a i) = a i) ∧ IsUniformlyNearId κg (g t)) →
  (∀ t, ∀ h ∈ ({g t, (g t).symm} : Set (Ω ≃ₐ[k] Ω)), (∀ f ∈ A, h f ∈ S) ∧
    ∀ π, IsInUnitBall w S C.x π → ∀ m ∈ A, ∀ μ ∈ A, C.IsMonomial μ → m / μ ∈ C.R → ∀ m' μ' : S,
      (m' : Ω) = h m → (μ' : Ω) = h μ → w (π μ') = w μ ∧ w (π m') ≤ w μ) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ C'' : ValuationChart w K, (C'' = C' ∨ IsToricRefinement C' C'') → ∀ t, IsStableAt κg C'' a (g t)

def ExistsStableRefinementOfCorankZero : Prop := ∀ (κg : Subfield Ω) (K : IntermediateField k Ω) (C : ValuationChart w K), C.IsCenterOfFiniteType κg → (∃ x ∈ K, x ≠ 0 ∧ ‖x‖ < 1) → ∀ (N : ℕ) (a : Fin N → Ω) (n : ℕ)
  (g : Fin n → Ω ≃ₐ[k] Ω), C.c = 0 → IsGaussTuple w K.val a 1 →
  (∀ t, (∀ z, w (g t z) = w z) ∧ (∀ i, g t (a i) = a i) ∧ IsUniformlyNearId κg (g t) ∧
    g t '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg w (K ⊔ adjoin k (Set.range a)) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg w (K ⊔ adjoin k (Set.range a))) →
  ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ t, IsStableAt κg C' a (g t)

end Desingularization.LogResolution.PushedBall
