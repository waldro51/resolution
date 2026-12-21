module

public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
public import Mathlib.RingTheory.Ideal.Height

@[expose] public section

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

def monomialSubalgebra {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Subalgebra k K :=
  Algebra.adjoin k ({f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W)

def MonomialsLinearIndependent {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    Prop :=
  LinearIndependent k (fun t : Q × ((Fin c ⊕ Fin d) →₀ ℕ) =>
    laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n)

def IsEtaleOver (P A : Subalgebra k K) (h : P ≤ A) : Prop :=
  @Algebra.Etale P A _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def IsEtaleLogChart (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) : Prop :=
  Desingularization.LogRegularModels.IsAffineChart A ∧ Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ ∧
  (∃ h : monomialSubalgebra e Q y W ≤ A, IsEtaleOver (monomialSubalgebra e Q y W) A h) ∧ MonomialsLinearIndependent (k := k) e Q y W ∧
  a₀ ∈ Q ∧ (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}

def IsTaylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : K)
    (τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧
  (∀ i, τ (e i) = C (e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (y i) = C (y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (W i) = C (W i) + C T * X (Sum.inr (Sum.inr i)))

def IsReparametrization (R : Subalgebra k K) {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    (c : σ → MvPowerSeries σ' K) : Prop :=
  (∀ i, CoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : σ' ≃ σ,
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l : σ => coeff (Finsupp.single (h.symm l) 1) (c i)))
end

section
variable (k : Type u) [Field k]

def DimensionFormula : Prop := ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ),
  Algebra.trdeg k (FractionRing A) = n → ∀ q : Ideal A, q.IsPrime →
  ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg k (FractionRing (A ⧸ q)) = d ∧ h + d = n

def DimensionFormulaAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R] (n : ℕ),
  IsPoint R → Algebra.trdeg k K = n →
  ∃ h d : ℕ, ringKrullDim R = h ∧ Algebra.trdeg k (IsLocalRing.ResidueField R) = d ∧ h + d = n

def SncIffFreeMonoid : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R),
  (Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R ↔ ∃ f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ), ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i)

def ReparametrizationGaussNorm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra k K) (w : Desingularization.LogRegularModels.SeminormPoint k K), w.HasCenter R →
  ∀ {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (cc : σ → MvPowerSeries σ' K) (F : MvPowerSeries σ K),
  (∀ i, CoeffsIn R (cc i) ∧ constantCoeff (cc i) = 0) → CoeffsIn R F →
  Desingularization.LogResolution.BallPresentations.gaussNorm w (subst cc F) ≤ Desingularization.LogResolution.BallPresentations.gaussNorm w F ∧ (∀ d, coeff d (subst cc F) ∈ Desingularization.LogRegularModels.spanIn R (Set.range fun d' => coeff d' F)) ∧
  (IsReparametrization R cc → ∃ cc' : σ' → MvPowerSeries σ K, IsReparametrization R cc' ∧ ∀ G : MvPowerSeries σ K, CoeffsIn R G →
    subst cc' (subst cc G) = G)
end
