module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
public import Mathlib.RingTheory.MvPowerSeries.Substitution

@[expose] public section

section PresentationFamilies

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasCoeffsIn {σ : Type} (S : Set K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ S

structure LocalPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] where
  N : ℕ
  τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K
  id0 : ∀ f, constantCoeff (τ f) = f
  T : K
  ε : Fin N → Bool
  apply_radius : τ T = C T

noncomputable def compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))

def LocalPresentation.IsGroupLaw (p : LocalPresentation k K) : Prop := ∀ f, compExpansion p.τ p.τ f =
  subst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) (p.τ f)

def IsRationalModulo {σ : Type} (S : Set K) (t : K) (F : MvPowerSeries σ K) : Prop :=
  ∃ (h P : MvPolynomial σ K) (G : MvPowerSeries σ K), (∀ d, h.coeff d ∈ S) ∧ (∀ d, P.coeff d ∈ S) ∧ h.coeff 0 = 1 ∧
    HasCoeffsIn S G ∧ (h : MvPowerSeries σ K) * F - (P : MvPowerSeries σ K) = C t * G

def LocalPresentation.IsAdaptedToChart (p : LocalPresentation k K) (A : Subalgebra k K) : Prop :=
  p.T ∈ A ∧ (∀ f ∈ A, HasCoeffsIn A (p.τ f)) ∧ (∀ f ∈ A, ∀ n : ℕ, IsRationalModulo A (p.T ^ n) (p.τ f)) ∧
    ∀ c : k, ∃ G, HasCoeffsIn A G ∧ p.τ (algebraMap k K c) - C (algebraMap k K c) = C p.T * G

def IsReparametrization (R : Subalgebra k K) {N N' : ℕ} (c : Fin N → MvPowerSeries (Fin N') K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : N' = N,
    IsUnitIn R (Matrix.det (Matrix.of fun i l : Fin N => coeff (Finsupp.single (Fin.cast h.symm l) 1) (c i)))

structure PresentationFamily (V : BirationalSpace k K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  p : ι → LocalPresentation k K
  chart : ∀ i, IsAffineChart (A i) ∧ spec (A i) ⊆ V ∧ (p i).IsAdaptedToChart (A i) ∧ (p i).IsGroupLaw
  cover : ∀ R ∈ V, ∃ i, R ∈ spec (A i)
  compat : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), (p i).T = (p l).T ∧
    ∃ c, IsReparametrization R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f)

def PresentationFamily.presentationsAt {V : BirationalSpace k K} (M : PresentationFamily V) (R : Subalgebra k K) : Set (LocalPresentation k K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ spec (M.A i), Dominates R R₀}

def PresentationFamily.StabilizesIdeal {V : BirationalSpace k K} (M : PresentationFamily V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (integralClosureIdeal R (J R)) (p.τ f)

def PresentationFamily.StrictlyStabilizesIdeal {V : BirationalSpace k K} (M : PresentationFamily V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (J R) (p.τ f)

def PresentationsCommute (R : Subalgebra k K) (p q : LocalPresentation k K) : Prop :=
  ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
    (∀ i, HasCoeffsIn R (g i) ∧ ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => compExpansion q.τ p.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion p.τ q.τ f)

def IsTorusPresentation {j} (G : TorusGrading k K j) (p : LocalPresentation k K) : Prop :=
  p.T = 1 ∧ (∀ i, p.ε i = true) ∧ ∃ h : p.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
    p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat

def IsLogTaylorTranslation {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (T : K)
    (τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) : Prop :=
  (∀ i, τ (c.e i) = C (c.e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (c.y i) = C (c.y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (c.W i) = C (c.W i) + C T * X (Sum.inr (Sum.inr i)))

structure SeriesExpansion (K : Type u) [Field K] where
  σ : Type
  fin : Finite σ
  τ : K → MvPowerSeries σ K

noncomputable def wordExpansion : List (LocalPresentation k K) → SeriesExpansion K
  | [] => ⟨Empty, inferInstance, fun f => C f⟩
  | p :: l => ⟨Fin p.N ⊕ (wordExpansion l).σ, by have := (wordExpansion l).fin; infer_instance, compExpansion p.τ (wordExpansion l).τ⟩

def AbsorbsBySubstitution (l : List (LocalPresentation k K)) (p : LocalPresentation k K) : Prop :=
  (∃ φ : (wordExpansion l).σ → MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) K,
      (∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0) ∧
      ∀ f, compExpansion (wordExpansion l).τ p.τ f = subst φ ((wordExpansion l).τ f)) ∧
  (∃ φ' : (wordExpansion l).σ → MvPowerSeries (Fin p.N ⊕ (wordExpansion l).σ) K,
      (∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, compExpansion p.τ (wordExpansion l).τ f = subst φ' ((wordExpansion l).τ f))

def IsAdmissibleWord (R : Subalgebra k K) (b : ℕ) (l : List (LocalPresentation k K)) : Prop :=
  (l.drop (b + 1)).Pairwise (PresentationsCommute R) ∧ (∀ p ∈ l.take (b + 1), ∀ q ∈ l.drop (b + 1), PresentationsCommute R p q) ∧
    (0 < b → ∀ p ∈ l.take (b + 1), AbsorbsBySubstitution (l.take (b + 1)) p)

def IsLogSubmersive (π : IdealSheaf k K) (R : Subalgebra k K) (s : SeriesExpansion K) : Prop :=
  ∃ (c : LogCoordinates R (π R)) (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))

def IsRationalAt {σ : Type} (π : IdealSheaf k K) (R : Subalgebra k K) (τ : K → MvPowerSeries σ K) : Prop :=
  IsPGenerating R {f | f ∈ R ∧ IsRationalModulo R 0 (τ f)} ∧ ∀ m ∈ monomials π R, ∃ m', IsUnitIn R (m / m') ∧ IsRationalModulo R 0 (C m'⁻¹ * τ m')

def IsMonomialLocalizationOver (π : IdealSheaf k K) (R₀ R : Subalgebra k K) : Prop :=
  (∀ f ∈ R, ∃ a ∈ Algebra.adjoin k ((R₀ : Set K) ∪ {x | x ∈ R ∧ ∃ n ∈ monomials π R₀, ∃ n' ∈ monomials π R₀, x = n / n'}),
    ∃ b ∈ Algebra.adjoin k ((R₀ : Set K) ∪ {x | x ∈ R ∧ ∃ n ∈ monomials π R₀, ∃ n' ∈ monomials π R₀, x = n / n'}),
      b⁻¹ ∈ R ∧ f = a / b) ∧
  ∀ m ∈ monomials π R, ∃ n ∈ monomials π R₀, ∃ n' ∈ monomials π R₀, IsUnitIn R (m / (n / n'))

structure PresentationChain {j} (F : TorusVarietyWithBoundary k K j) (V : BirationalSpace k K) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  M : List (PresentationFamily V)
  πst : ∀ m ∈ M, m.StabilizesIdeal V (pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ spec (m.A i), (m.p i).T ∈ monomials (pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, PresentationsCommute R tor q
  blk : ℕ := 0
  blk_le : blk ≤ M.length := by simp
  comm : (M.drop blk).Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q
  commB : ∀ m ∈ M.take blk, ∀ m' ∈ M.drop blk, ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q := by
    intro m hm; simp at hm
  abs : 0 < blk → ∀ R ∈ V, ∀ l', List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) (M.take blk) l' →
    ∀ p ∈ tor :: l', AbsorbsBySubstitution (tor :: l') p := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T →
    IsLogSubmersive (pullback F.X F.π) R (wordExpansion [tor, q])
  rat : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T → IsRationalAt (pullback F.X F.π) R q.τ

def PresentationChain.IsPresentationWordAt {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K)
    (l : List (LocalPresentation k K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M l'

def PresentationChain.IsStableIdeal {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.StabilizesIdeal W J

noncomputable def gaussNorm {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) : ℝ := ⨆ d, w.v (coeff d F)

def PresentationChain.IsGaussPoint {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (w η : SeminormPoint k K) : Prop :=
  ∃ R ∈ V, w.HasCenterOn R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∀ f ∈ R, η.v f = gaussNorm w ((wordExpansion l).τ f)

def LeadingCoeffsAlgIndependent {σ : Type} (w : SeminormPoint k K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ w.R ∧ w.v (q.coeff α) ≤ 1) →
    (∃ α, w.v (q.coeff α) = 1) → (∀ i, q.degreeOf i ≤ D) →
    gaussNorm w (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) = 1

def PresentationChain.HasUnitRadiusAt {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K) : Prop :=
  ∃ m ∈ c.M, ∃ p ∈ m.presentationsAt R, IsUnitIn R p.T

def PresentationChain.HasCodimLE {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (W : BirationalSpace k K) (w : SeminormPoint k K) (m : ℕ) : Prop :=
  (∃ R ∈ W, w.HasCenterOn R ∧ c.HasUnitRadiusAt R) ∨
  ∃ R ∈ W, w.HasCenterOn R ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∃ η, c.IsGaussPoint w η ∧ ∃ ξ ∈ W, η.HasCenterOn ξ ∧
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ R ∧ d i ∈ R ∧ n i ∈ monomials (pullback F.X F.π) ξ ∧ d i ∈ monomials (pullback F.X F.π) ξ ∧
        IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * (wordExpansion l).τ (n i)) (fun i => C (b i)⁻¹ * (wordExpansion l).τ (d i))

end Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

end PresentationFamilies

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
def mulIdeal (I J : IdealSheaf k K) : IdealSheaf k K := fun R => spanIn R {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}
def powIdeal (I : IdealSheaf k K) (n : ℕ) : IdealSheaf k K := fun R => ((Submodule.span R (I R)) ^ n : Submodule R K)
def IsPrincipalAt (J : IdealSheaf k K) (R : Subalgebra k K) : Prop := ∃ g, J R = spanIn R {g}
def HasTaylorFamily (π : IdealSheaf k K) (R : Subalgebra k K) (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : Prop :=
  ∃ (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation c 1 τ ∧ P _ τ
def IsTaylorCoeffIdeal (π I MI : IdealSheaf k K) (R : Subalgebra k K) : Prop :=
  HasTaylorFamily π R fun _ τ => MI R = spanIn R {g | ∃ f ∈ I R, ∃ d, g = coeff d (τ f)}
def IsLogBlowup (π : IdealSheaf k K) (V V' : BirationalSpace k K) : Prop :=
  ∃ m, IsCoherentIdeal V m ∧ (∀ R ∈ V, IsMonomialIdeal π m R) ∧ V' = normalizedBlowup V m
end

def NormalizedBlowupIsVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (W : BirationalSpace k K) J,
  IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsCoherentIdeal W J → F.G.IsHomogeneousIdeal W J →
  IsNormalSeparatedVariety (normalizedBlowup W J) ∧ F.G.IsCoveredByGradedCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : SeminormPoint k K, (∃ R ∈ W, w.HasCenterOn R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.HasCenterOn R'
def ValuationLocusCompact : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j),
  @IsCompact _ F.normTopology F.normalizedTube ∧ (∀ w ∈ F.normalizedTube, ∀ w' ∈ F.normalizedTube, @Inseparable _ F.normTopology w w' → w = w') ∧
  ∀ W V, F.IsNormalizedBlowup W → IsOpenIn V W →
    @IsClosed _ (F.normTopology.induced (Subtype.val : F.normalizedTube → SeminormPoint k K)) (Subtype.val ⁻¹' F.tube V)
def IntegralClosureEqOfNormEq : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W A I J,
  F.IsNormalizedBlowup W → IsOpenIn A W → IsCoherentIdeal A I → IsCoherentIdeal A J →
  (∀ w ∈ F.tube A, idealNorm A I w = idealNorm A J w) → (∀ R ∈ A, integralClosureIdeal R (I R) = integralClosureIdeal R (J R)) ∧ normalizedBlowup A I = normalizedBlowup A J
def BlowupCompExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf k K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X J w ^ d * idealNorm (normalizedBlowup F.X J) J' w
def CloseUpExtendsIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V J,
  F.IsNormalizedBlowup W → IsOpenIn V W → V.Nonempty → F.G.IsCoveredByGradedCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (extendFromOpen V J) ∧ ∀ R ∈ V, extendFromOpen V J R = J R
def GoodLocusIsOpen : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W,
  F.IsNormalizedBlowup W → IsOpenIn {R ∈ W | IsLogRegular (pullback F.X F.π) R} W ∧ F.G.IsCoveredByGradedCharts {R ∈ W | IsLogRegular (pullback F.X F.π) R} ∧
    IsOpenIn {R ∈ W | IsSimpleNormalCrossingsAt (pullback F.X F.π) R} W
def TaylorCoeffIdealMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V I,
  F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R) → F.IsAdmissibleIdeal V I →
  ∃ MI, F.IsAdmissibleIdeal V MI ∧ (∀ R ∈ V, IsTaylorCoeffIdeal (pullback F.X F.π) I MI R ∧ IsMonomialIdeal (pullback F.X F.π) MI R) ∧
    ∀ V', IsLogBlowup (pullback F.X F.π) V V' → ∀ R ∈ V', IsLogRegular (pullback F.X F.π) R ∧
      IsTaylorCoeffIdeal (pullback F.X F.π) (pullback V I) (pullback V MI) R
def ToricResolution : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V,
  F.IsNormalizedBlowup W → IsOpenIn V W → (∀ R ∈ V, IsLogRegular (pullback F.X F.π) R) →
  ∃ V', IsLogBlowup (pullback F.X F.π) V V' ∧ (∀ R ∈ V', IsSimpleNormalCrossingsAt (pullback F.X F.π) R) ∧
    ∀ R ∈ V, IsSimpleNormalCrossingsAt (pullback F.X F.π) R → R ∈ V'
def StableIdealClosureProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  (∀ J, c.IsStableIdeal V J → c.IsStableIdeal V (fun R => integralClosureIdeal R (J R)) ∧
    ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V (fun R => integralClosureIdeal R (J R))) ∧
  (∀ V' J, IsOpenIn V' V → V'.Nonempty → F.G.IsCoveredByGradedCharts V' → F.IsAdmissibleIdeal V' J →
    (∀ m ∈ c.M, m.StrictlyStabilizesIdeal V' J) → ∀ m ∈ c.M, m.StrictlyStabilizesIdeal V (extendFromOpen V' J)) ∧
  (∀ J, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) → ∃ Jst, c.IsStableIdeal V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
    ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V Jst w = idealNorm V J η) ∧
  (∀ J, F.IsAdmissibleIdeal V J → (c.IsStableIdeal V J ↔ ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → idealNorm V J w = idealNorm V J η))
def ChainLiftsToBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V) J, F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → c.IsStableIdeal V J →
  ∃ c' : PresentationChain F (normalizedBlowup V J), c'.tor = c.tor ∧
    List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily (normalizedBlowup V J)) =>
      ∀ R ∈ normalizedBlowup V J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M
def GaussPointExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  (∃! η, c.IsGaussPoint w η) ∧ ∀ η, c.IsGaussPoint w η → η ∈ F.tube V ∧ idealNorm F.X F.π η = idealNorm F.X F.π w ∧
    ∀ ξ ∈ V, η.HasCenterOn ξ → ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt ξ) → ∀ f ∈ ξ, gaussNorm η (p.τ f) = η.v f
def GaussPointSeparation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V →
  ∀ w ∈ F.normalizedTube ∩ F.tube V, ∀ η, c.IsGaussPoint w η →
    (∀ w' ∈ F.normalizedTube ∩ F.tube V, c.IsGaussPoint w' η ↔ ∀ J, c.IsStableIdeal V J → idealNorm V J w' = idealNorm V J w) ∧
    ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ → z ≤ ξ ∧
      (IsLogRegular (pullback F.X F.π) ξ → IsLogRegular (pullback F.X F.π) z) ∧ (IsSimpleNormalCrossingsAt (pullback F.X F.π) ξ → IsSimpleNormalCrossingsAt (pullback F.X F.π) z)
def CodimLEPreservedByStableBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  (∀ J m, c.IsStableIdeal V J → c.HasCodimLE V w m → c.HasCodimLE (normalizedBlowup V J) w m) ∧
  (∀ z ∈ V, w.HasCenterOn z → IsLogRegular (pullback F.X F.π) z → c.HasCodimLE V w 0 → ∀ I MI, c.IsStableIdeal V I →
    IsTaylorCoeffIdeal (pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z) ∧
  (∀ z ∈ V, w.HasCenterOn z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, IsUnitIn z p.T) → c.HasCodimLE V w 0 ∧
    ∀ I, c.IsStableIdeal V I → IsMonomialIdeal (pullback F.X F.π) (fun R => integralClosureIdeal R (I R)) z)
def ResidueGradingTrdeg : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : ℕ)
    (F : TorusVarietyWithBoundary k K j) (G' : TorusGrading k K' j) (R : Subalgebra k K) (ρ : R →ₐ[k] K'), R ∈ F.X →
  Function.Surjective ρ → (∀ l, ∀ x ∈ G'.pc l, ∃ f : R, (f : K) ∈ F.G.pc l ∧ ρ f = x) →
  G'.effectiveDimension ≤ F.G.effectiveDimension ∧ Algebra.trdeg k K' = G'.effectiveDimension + G'.rank
end Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
