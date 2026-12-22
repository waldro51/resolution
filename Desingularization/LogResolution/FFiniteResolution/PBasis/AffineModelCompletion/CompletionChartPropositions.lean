module

public import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
public import Desingularization.LogResolution.FFiniteResolution.PBasis.GroundFieldChangeReductions

@[expose] public section

section AffineModel

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def IsAffineModel (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (A : Subalgebra k Ω) : Prop :=
  A.FG ∧ (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

theorem IsAffineModel.le_toSubalgebra {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel w K A) :
    A ≤ K.toSubalgebra :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

open IntermediateField Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions in
theorem exists_isAffineModel {w : Valuation Ω ℝ≥0} (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (K : IntermediateField k Ω) (hK : Algebra.EssFiniteType k K) (s : Finset Ω) (hs : ∀ z ∈ s, z ∈ K ∧ w z ≤ 1) :
    ∃ A, IsAffineModel w K A ∧ ∀ z ∈ s, z ∈ A := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.1 hK
  let g' : Ω → Ω := fun z => if w z ≤ 1 then z else z⁻¹
  have hg' : ∀ z, w (g' z) ≤ 1 := by
    intro z; by_cases hz : w z ≤ 1
    · simp only [g', if_pos hz]; exact hz
    · simp only [g', if_neg hz, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz))
  refine ⟨Algebra.adjoin k ((t.image g' ∪ s : Finset Ω) : Set Ω),
    ⟨Subalgebra.fg_adjoin_finset _, valuation_le_one_of_mem_adjoin hw ?_, forall_mem_iff_exists_div_iff_adjoin_eq.2 ?_⟩,
    fun z hz => Algebra.subset_adjoin (by simp [hz])⟩
  · intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨y, _, rfl⟩ | hz
    · exact hg' y
    · exact (hs z hz).2
  rw [intermediateField_adjoin_algebra_adjoin]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨y, hy, rfl⟩ | hz
    · have hyK : y ∈ K := ht ▸ IntermediateField.subset_adjoin k _ hy
      show g' y ∈ K
      by_cases hy1 : w y ≤ 1
      · simp only [g', if_pos hy1]; exact hyK
      · simp only [g', if_neg hy1]; exact K.inv_mem hyK
    · exact (hs z hz).1
  · rw [← ht, IntermediateField.adjoin_le_iff]
    intro y hy
    have hmem : g' y ∈ IntermediateField.adjoin k ((t.image g' ∪ s : Finset Ω) : Set Ω) :=
      IntermediateField.subset_adjoin k _ (by simp only [Finset.coe_union, Finset.coe_image,
        Set.mem_union, Set.mem_image, Finset.mem_coe]; exact Or.inl ⟨y, hy, rfl⟩)
    by_cases hy1 : w y ≤ 1
    · simp only [g', if_pos hy1] at hmem; exact hmem
    · simp only [g', if_neg hy1] at hmem; simpa using inv_mem hmem

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end AffineModel

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

def valuationClosure {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (X : Set Ω) : Set Ω :=
  {a | ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ X, w (a - x) < ε}

def PBasisOfClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → L), IsPBasis p t →
      (∀ a : (ι → Fin p) → Ω, (∀ I, a I ∈ valuationClosure w (L : Set Ω)) →
        ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p = 0 → ∀ I, a I = 0) ∧
      (∀ f ∈ valuationClosure w (L : Set Ω), ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ valuationClosure w (L : Set Ω)) ∧
        f = ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p)

def ExistsAffineModelAdicApproximationWithUnitFactors : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      (∀ i, (τ₁ i : Ω) ∈ A₁) → (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ ∈ A₂, 0 < w ζ → w ζ < 1 → ∀ Ψ : Finset Ω, (∀ a ∈ Ψ, a ∈ A₁ ∧ a ≠ 0) →
    ∃ A₂' : Subalgebra κ₂ Ω, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂' ∧ A₂ ≤ A₂' ∧
      (∀ a ∈ A₁, ∀ n : ℕ, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂', ∃ d ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂'), a = c + ζ ^ n * d) ∧
      ∀ a ∈ Ψ, ∃ a' ∈ A₂', ∃ g ∈ valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂'), w g = 1 ∧ a = a' * g

def ChartCompletionIsRegular : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
    ∀ (R : Subalgebra κ L) {m : ℕ} (z : Fin m → R), Desingularization.IsRegularLocalModel (Desingularization.restrict w L) R z →
    ∀ (k₀ : Subfield Ω), (∀ a : k₀, (a : Ω) ∈ valuationClosure w ((R.map L.val : Subalgebra κ Ω) : Set Ω)) →
    ∃ (S : Subalgebra k₀ Ω) (Z : Fin m → S) (e : ℕ) (W : Fin e → S),
      (S : Set Ω) = valuationClosure w ((R.map L.val : Subalgebra κ Ω) : Set Ω) ∧
      (∀ i, (Z i : Ω) = ((z i : L) : Ω)) ∧
      ∃ _ : IsRegularLocalRing S, ringKrullDim S = m ∧ Ideal.span (Set.range Z) = maximalIdeal S ∧
      IsAdicComplete (maximalIdeal S) S ∧
      (∀ s : S, w (s : Ω) ≤ 1) ∧ (∀ s : S, s ∈ maximalIdeal S ↔ w (s : Ω) < 1) ∧
      (∀ s : S, ∃ r : R, w ((s : Ω) - ((r : L) : Ω)) < 1) ∧
      IsPBasis p (residue S ∘ W) ∧ IsPBasis p (Fin.append Z W) ∧ ∀ i, Prime (Z i)

def RatRankEqAndResTrdeg : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    Desingularization.IsRankOneFunctionFieldValuation κ₁ (Desingularization.restrict w L₁) → Desingularization.IsRankOneFunctionFieldValuation κ₂ (Desingularization.restrict w L₂) → InValuationClosure w L₁ L₂ → InValuationClosure w L₂ L₁ →
    Desingularization.rationalRank (Desingularization.restrict w L₁) = Desingularization.rationalRank (Desingularization.restrict w L₂) ∧
    ∀ (R : Subalgebra κ₁ L₁) (W₂ : Fin (Desingularization.residueTrdeg κ₂ (Desingularization.restrict w L₂)) → L₂),
      Desingularization.AlgebraicIndependentResidues κ₂ (Desingularization.restrict w L₂) (fun i => W₂ i) → (∀ r : R, Desingularization.restrict w L₁ r ≤ 1) →
      (∀ i, ∃ r : R, w (((r : L₁) : Ω) - ((W₂ i : L₂) : Ω)) < 1) →
      (∀ a : κ₂, ∃ r : R, w (((r : L₁) : Ω) - (a : Ω)) < 1) →
      ∃ W : Fin (Desingularization.residueTrdeg κ₁ (Desingularization.restrict w L₁)) → R, Desingularization.AlgebraicIndependentResidues κ₁ (Desingularization.restrict w L₁) (fun i => (W i : L₁))

def IsUnitMulLaurentMonomial {Ω : Type u} [Field Ω] (S : Set Ω) {r : ℕ} (x : Fin r → Ω) (b : Ω) : Prop :=
  ∃ g ∈ S, g ≠ 0 ∧ g⁻¹ ∈ S ∧ ∃ a : Fin r → ℤ, b = g * ∏ i, x i ^ a i

def ExistsRegularChartInCompletion : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₁ : Subfield Ω), IsFFinite κ₁ p →
    ∀ (S : Subalgebra κ₁ Ω) {d e : ℕ} (u : Fin d → S) (W : Fin e → S),
      ∀ (_ : IsRegularLocalRing S), ringKrullDim S = d → Ideal.span (Set.range u) = maximalIdeal S →
      (∀ s : S, w (s : Ω) ≤ 1) → (∀ s : S, s ∈ maximalIdeal S ↔ w (s : Ω) < 1) →
      IsPIndependent p (residue S ∘ W) → IsPBasis p (Fin.append u W) →
    ∀ (A₀ : Subalgebra κ₁ Ω), A₀.FG → A₀ ≤ S → (∀ i, ((Fin.append u W i : S) : Ω) ∈ A₀) →
      (∀ s : S, ∃ a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀, w ((s : Ω) - a) < 1) →
    ∀ β ∈ A₀, β ≠ 0 →
      (∀ a ∈ A₀, ∃ c : (Fin (d + e) → Fin p) → Ω, (∀ I, c I ∈ A₀) ∧
        β ^ p * a = ∑ I, pMonomial p (fun i => ((Fin.append u W i : S) : Ω)) I * c I ^ p) →
    ∃ A' : Subalgebra κ₁ Ω, A'.FG ∧ A₀ ≤ A' ∧ A' ≤ S ∧ (∀ f ∈ A', ∃ n : ℕ, β ^ n * f ∈ A₀) ∧
      ∃ R : Subalgebra κ₁ Ω, (R : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w A' ∧ R ≤ S ∧
        ∃ _ : IsRegularLocalRing R, ringKrullDim R = d ∧
        (∀ f : R, f ∈ maximalIdeal R ↔ w (f : Ω) < 1) ∧
        (∀ f : R, f ∈ maximalIdeal R ↔ ∃ c : Fin d → R, (f : Ω) = ∑ i, (c i : Ω) * ((u i : S) : Ω)) ∧
        (∀ f : Ω, f ∈ R ↔ f ∈ IntermediateField.adjoin κ₁ (A' : Set Ω) ∧ f ∈ S)

def ExistsMonomialDenominator : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω), IsFFinite κ₁ p → Desingularization.IsRankOneFunctionFieldValuation κ₁ (Desingularization.restrict w L₁) → IsThick p (Desingularization.restrict w L₁) →
    ∀ (S : Subalgebra κ₁ Ω) {n r : ℕ} (t τ : Fin n → L₁) (x : Fin r → Ω),
      (∀ i, ((t i : L₁) : Ω) ∈ S ∧ ((τ i : L₁) : Ω) ∈ S) → (∀ i, x i ∈ S) → (∀ i, x i ≠ 0) → IsPBasis p τ →
      (∀ f ∈ S, ∃! a : (Fin n → Fin p) → Ω, (∀ I, a I ∈ S) ∧ f = ∑ I, pMonomial p (fun i => ((t i : L₁) : Ω)) I * a I ^ p) →
    ∀ (A₀ : Subalgebra κ₁ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₀ → (A₀ : Set Ω) ⊆ S →
      (∀ i, ((t i : L₁) : Ω) ∈ A₀ ∧ ((τ i : L₁) : Ω) ∈ A₀) →
    ∀ j ∈ A₀, j ≠ 0 → IsUnitMulLaurentMonomial (S : Set Ω) x j →
      (∀ a ∈ A₀, ∃ c : (Fin n → Fin p) → Ω, (∀ I, c I ∈ A₀) ∧
        j ^ p * a = ∑ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I * c I ^ p) →
      (∀ C : Matrix (Fin n → Fin p) (Fin n → Fin p) Ω, (∀ I J, C I J ∈ S) →
        (∀ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I = ∑ J, pMonomial p (fun i => ((t i : L₁) : Ω)) J * C I J ^ p) →
        IsUnitMulLaurentMonomial (S : Set Ω) x C.det) →
    ∃ β ∈ A₀, β ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) x β ∧ ∀ a ∈ A₀, ∃ c : (Fin n → Fin p) → Ω, (∀ I, c I ∈ A₀) ∧
      β ^ p * a = ∑ I, pMonomial p (fun i => ((t i : L₁) : Ω)) I * c I ^ p

def DetIsUnitMulMonomial : Prop :=
  ∀ (T : Type u) [CommRing T] [IsDomain T] [CharP T p] {r n : ℕ} (x : Fin r → T) (t τ : Fin n → T) (h : T),
    (∀ i, Prime (x i)) → IsPBasis p t → (∃ g : T, IsUnit g ∧ ∃ a : Fin r → ℕ, h = g * ∏ i, x i ^ a i) →
    (∀ a : T, ∃ c : (Fin n → Fin p) → T, h ^ p * a = ∑ I, pMonomial p τ I * c I ^ p) →
    ∀ C : Matrix (Fin n → Fin p) (Fin n → Fin p) T, (∀ I, pMonomial p τ I = ∑ J, pMonomial p t J * C I J ^ p) →
      ∃ g : T, IsUnit g ∧ ∃ a : Fin r → ℕ, C.det = g * ∏ i, x i ^ a i

def HasFullSupport : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) {r : ℕ} (x z : Fin r → Ω) (g : Fin r → Ω) (a : Fin r → Fin r → ℤ),
    Desingularization.MultiplicativelyIndependentValues w x → Desingularization.MultiplicativelyIndependentValues w z → (∀ j, w (g j) = 1) → (∀ j, z j = g j * ∏ i, x i ^ a j i) → ∀ i, ∃ j, a j i ≠ 0

def ExistsChartOfCompletionData : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
  ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω), IsFFinite κ₁ p → Desingularization.IsRankOneFunctionFieldValuation κ₁ (Desingularization.restrict w L₁) → IsThick p (Desingularization.restrict w L₁) →
  ∀ (S : Subalgebra κ₁ Ω) {r c e : ℕ} (x : Fin r → S) (y : Fin c → S) (W : Fin e → S),
    r = Desingularization.rationalRank (Desingularization.restrict w L₁) → Desingularization.MultiplicativelyIndependentValues w (fun i => ((x i : S) : Ω)) → (∀ i, Prime (x i)) →
    ∀ (_ : IsRegularLocalRing S), ringKrullDim S = (r + c : ℕ) →
    Ideal.span (Set.range (Fin.append x y)) = maximalIdeal S →
    (∀ s : S, w (s : Ω) ≤ 1) → (∀ s : S, s ∈ maximalIdeal S ↔ w (s : Ω) < 1) →
    IsPBasis p (residue S ∘ W) → IsPBasis p (Fin.append (Fin.append x y) W) →
    (S : Set Ω) ⊆ valuationClosure w (L₁ : Set Ω) →
    (∀ R : Subalgebra κ₁ L₁, (∀ f : R, Desingularization.restrict w L₁ f ≤ 1) →
      (∀ s : S, ∃ f : R, w ((s : Ω) - ((f : L₁) : Ω)) < 1) →
      ∃ W₁ : Fin (Desingularization.residueTrdeg κ₁ (Desingularization.restrict w L₁)) → R, Desingularization.AlgebraicIndependentResidues κ₁ (Desingularization.restrict w L₁) (fun i => (W₁ i : L₁))) →
  ∀ (A : Subalgebra κ₁ L₁), A.FG → IsFractionRing A L₁ → (∀ f ∈ A, Desingularization.restrict w L₁ f ≤ 1) →
  ∀ Ψ : Finset L₁, 0 ∉ Ψ →
  ∀ (A₀ : Subalgebra κ₁ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₀ → A.map L₁.val ≤ A₀ → (A₀ : Set Ω) ⊆ S →
    (∀ f ∈ A₀, ∃ b ∈ A.map L₁.val, b ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) b ∧
      f * b ∈ A.map L₁.val) →
    (∀ s : S, ∃ a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀, w ((s : Ω) - a) < 1) →
  ∀ ζ ∈ S, w ζ < 1 → (∀ i, ζ / ((x i : S) : Ω) ∈ S) →
  ∀ (x₀ : Fin r → Ω) (y₀ : Fin c → Ω) (W₀ : Fin e → Ω), (∀ i, x₀ i ∈ A₀) → (∀ i, y₀ i ∈ A₀) →
    (∀ l, W₀ l ∈ A₀) →
    (∀ i, ∃ z ∈ S, x₀ i = ((x i : S) : Ω) + ζ ^ 2 * z) → (∀ i, ∃ z ∈ S, y₀ i = ((y i : S) : Ω) + ζ ^ 2 * z) →
    (∀ l, w (W₀ l - ((W l : S) : Ω)) < 1) →
  ∀ {N : ℕ} (τ : Fin N → L₁), IsPBasis p τ → (∀ i, ((τ i : L₁) : Ω) ∈ A₀) →
  ∀ j ∈ A₀, j ≠ 0 → IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) j →
    (∀ a ∈ A₀, ∃ c' : (Fin N → Fin p) → Ω, (∀ I, c' I ∈ A₀) ∧
      j ^ p * a = ∑ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I * c' I ^ p) →
  ∀ h ∈ S, (∃ g ∈ S, w g = 1 ∧ ∃ a : Fin r → ℕ, h = g * ∏ i, ((x i : S) : Ω) ^ a i) →
    (∀ s ∈ S, ∃ c' : (Fin N → Fin p) → Ω, (∀ I, c' I ∈ S) ∧
      h ^ p * s = ∑ I, pMonomial p (fun i => ((τ i : L₁) : Ω)) I * c' I ^ p) →
  (∀ ψ ∈ Ψ, IsUnitMulLaurentMonomial (S : Set Ω) (fun i => ((x i : S) : Ω)) (ψ : Ω) ∧ (Desingularization.restrict w L₁ ψ ≤ 1 → (ψ : Ω) ∈ A₀)) →
  ∃ (R : Subalgebra κ₁ L₁) (x' : Fin (Desingularization.rationalRank (Desingularization.restrict w L₁)) → R),
    Desingularization.IsValuationChart (Desingularization.restrict w L₁) R x' ∧ A ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w L₁) A R x' ∧
      ∀ ψ ∈ Ψ, Desingularization.IsUnitTimesMonomial R x' ψ ∧ (Desingularization.restrict w L₁ ψ ≤ 1 → ψ ∈ R)

def ComparisonOfApproxAndCompletion : Prop :=
  ExistsAffineModelAdicApproximationWithUnitFactors.{u} p → ChartCompletionIsRegular.{u} p → ExistsConductorPBasisLocalization.{u} p → ExistsChartOfCompletionData.{u} p → MonomialChartUniformizationDescendsOfThickGroundChange.{u} p

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
