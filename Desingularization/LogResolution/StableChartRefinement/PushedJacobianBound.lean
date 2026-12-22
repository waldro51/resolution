module

public import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
public import Desingularization.LogResolution.ValuationCharts.DualDerivations
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.DualDerivations
public import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
public import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
public import Desingularization.LogResolution.StableChartRefinement.AppendExponents
public import Desingularization.HenselianFunctions.DeterminantNormBound

@[expose] public section

section JacobianDerivations

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def JacobianDerivationsExist (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ} (a : Fin N → Ω) (FF : Fin n → AutomorphismFamily κg K a)
    (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) : Prop :=
  ∀ (X : ChartTower p K a FF ℓA) (Y : PushedValuation X) (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0),
  (∀ i, 0 < r i ∧ r i < 1) → IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r →
  ∀ (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω), (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) →
  (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) →
  IsFull (normValuation Ω) K →
  ∃ θ₀ : ℝ≥0, θ₀ < 1 ∧ ∀ C'' : ValuationChart (normValuation Ω) K, X.C₁.IsDominatedBy C'' → θ₀ < C''.infLogJacobianNorm →
    ∃ D : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Derivation k Qb.fieldRange Ω,
      (∀ i (f : Qb.fieldRange), ‖D i f‖₊ * C''.infLogJacobianNorm ^ 2 ≤ ‖(f : Ω)‖₊) ∧
      ∀ τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange,
      (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coords i → (τ (Sum.inl i) : Ω) = Qb f) →
      (∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f) →
      (∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
        (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) →
      X.C₁.infLogJacobianNorm ≤ ‖Matrix.det (Matrix.of fun i j => D i (τ j) / (ν j : Ω))‖₊
end

def JacobianDerivationsAmbient : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  IsValuedFunctionFieldOverGround κg K → HasLocalMonomialization κg (normValuation _) K → ∀ (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1),
  JacobianDerivationsExist p K a FF ℓA

end Desingularization.LogResolution.PushedBall

end JacobianDerivations

section DerivationTransport

open IntermediateField
universe u
namespace Desingularization.LogResolution.PushedBall
namespace DerivationTransport

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_derivation_dual_pBasis_mem [Desingularization.LogResolution.IsPerfectPrimeField k] [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : IntermediateField k Ω} {z : ι → Ω} (hzE : ∀ j, z j ∈ E)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) fun j => (⟨z j, hzE j⟩ : E)) (i : ι) (c : Ω) (hc : c ∈ E) :
    ∃ D : Derivation k E Ω, (∀ j (h : z j ∈ E), D ⟨z j, h⟩ = if j = i then c else 0) ∧ ∀ x, D x ∈ E := by
  haveI : CharP E (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap E Ω) _).2 inferInstance
  obtain ⟨d₀, hd₀⟩ := Desingularization.LogResolution.ThickLocalUniformization.DualDerivations.existsDualDerivations (p := ringExpChar Ω) E _ hpb
  have : CharP k (ringExpChar Ω) := RingHom.charP (algebraMap k Ω) (algebraMap k Ω).injective _
  have h0 : ∀ c : k, d₀ i (algebraMap k E c) = 0 := fun c => by
    obtain ⟨c', rfl⟩ := surjective_frobenius k (ringExpChar Ω) c
    rw [frobenius_def, map_pow, Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.derivation_pow_char_eq_zero]
  refine ⟨Derivation.mk'
    { toFun := fun f => c * (d₀ i f : Ω)
      map_add' := fun a b => by rw [map_add]; push_cast; ring
      map_smul' := fun c' a => by
        rw [Algebra.smul_def, Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
        have e : ((algebraMap k E c' : E) : Ω) = algebraMap k Ω c' := rfl
        rw [show ((algebraMap k E c' * d₀ i a : E) : Ω) = (algebraMap k E c' : E) * (d₀ i a : Ω) from rfl, e]; ring }
    fun a b => ?_, fun j h => ?_, fun x => mul_mem hc (d₀ i x).2⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    push_cast; ring
  · show c * (d₀ i ⟨z j, h⟩ : Ω) = _
    rw [hd₀ i j]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]

variable {E : IntermediateField k Ω}

theorem apply_equivFieldRange_symm (Q : E →ₐ[k] Ω) (y : Q.fieldRange) :
    Q ((AlgHom.equivFieldRange Q).symm y) = y := by
  conv_rhs => rw [← (AlgHom.equivFieldRange Q).apply_symm_apply y]
  rfl

theorem equivFieldRange_symm_mk (Q : E →ₐ[k] Ω) (x : E) :
    (AlgHom.equivFieldRange Q).symm ⟨Q x, x, rfl⟩ = x := by
  rw [AlgEquiv.symm_apply_eq]
  rfl

noncomputable def transportDerivation (Q : E →ₐ[k] Ω) (D : Derivation k E Ω) (hD : ∀ x, D x ∈ E) :
    Derivation k Q.fieldRange Ω :=
  Derivation.mk'
    { toFun := fun y => Q ⟨D ((AlgHom.equivFieldRange Q).symm y), hD _⟩
      map_add' := fun y₁ y₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; simp [map_add]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; simp [map_smul] }
    (fun y₁ y₂ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      have h1 := apply_equivFieldRange_symm Q y₁
      have h2 := apply_equivFieldRange_symm Q y₂
      set x₁ := (AlgHom.equivFieldRange Q).symm y₁
      set x₂ := (AlgHom.equivFieldRange Q).symm y₂
      have e : (⟨D (x₁ * x₂), hD _⟩ : E) = x₁ * ⟨D x₂, hD _⟩ + x₂ * ⟨D x₁, hD _⟩ := by
        apply Subtype.ext
        show D (x₁ * x₂) = _
        rw [D.leibniz]
        simp [Algebra.smul_def]
      rw [e, map_add, map_mul, map_mul, h1, h2]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      rfl)

theorem transportDerivation_apply (Q : E →ₐ[k] Ω) (D : Derivation k E Ω) (hD : ∀ x, D x ∈ E) (x : E)
    (y : Q.fieldRange) (hy : (y : Ω) = Q x) : transportDerivation Q D hD y = Q ⟨D x, hD x⟩ := by
  have : y = ⟨Q x, x, rfl⟩ := Subtype.ext hy
  subst this
  show Q ⟨D ((AlgHom.equivFieldRange Q).symm ⟨Q x, x, rfl⟩), hD _⟩ = _
  rw [equivFieldRange_symm_mk]

end DerivationTransport
end Desingularization.LogResolution.PushedBall

end DerivationTransport

section PBasisOfGaussTuple

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace JacobianBound

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

section
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem isPBasis_coords_gaussVariable_append [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (X : ChartTower p K a FF ℓA) (Y : PushedValuation X) {m : ℕ}
    (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (z : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → adjoinTuple (adjoinTuple K ![Y.u]) b)
    (hz : ∀ i, (z i : Ω) = Sum.elim X.C₁.coords (Fin.cons Y.u b : Fin (m + 1) → Ω) i) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) z := by
  classical
  have hL₀ : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    refine le_sup_right (a := adjoinTuple K a) (subset_adjoin k _ ⟨Fin.castAdd _ 0, ?_⟩)
    simp
  have hu : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := by
    have h1 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective (isGaussTuple_of_le le_sup_left Y.gauss) (Fin.castAdd_injective 1 (X.e + X.e))
    convert h1 using 1 <;> funext i <;> simp
  have hG := isGaussTuple_of_isGaussTuple_of_pos (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; fin_cases j; simpa using Y.ru_pos
      · rw [Fin.append_right]; exact (hr j).1) (PushedFamilies.isGaussTuple_append hu (isGaussTuple_of_le hL₀ hb))
  have hrange : Set.range (Fin.append ![Y.u] b) = Set.range ![Y.u] ∪ Set.range b := by
    ext x; constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun j => Or.inl ⟨j, by simp⟩) (fun j => Or.inr ⟨j, by simp⟩) i
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd m j, by simp⟩
      · exact ⟨Fin.natAdd 1 j, by simp⟩
  have hE : adjoinTuple (adjoinTuple K ![Y.u]) b = K ⊔ adjoin k (Set.range (Fin.append ![Y.u] b)) := by
    rw [hrange, adjoin_union, adjoinTuple, adjoinTuple, sup_assoc]
  refine (LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasisIn_iff_isPBasis _ z).1 (LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasisIn_sup_adjoin_of_isGaussTuple X.C₁ hG hE _ (fun j => (z j).2) (by simp; omega) fun F hF => ⟨fun i => ?_, fun i => ?_⟩)
  · have := hF (Sum.inl i); rwa [hz] at this
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have := hF (Sum.inr 0); rw [hz] at this; fin_cases j; simpa using this
    · have := hF (Sum.inr j.succ); rw [hz] at this; simpa using this

omit [IsUltrametricDist Ω] in
theorem isPBasis_fieldRange_of_isPBasis {q : ℕ} {E : IntermediateField k Ω} (Q : E →ₐ[k] Ω) {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → E}
    (hz : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis q z) (τ : ι → Q.fieldRange) (hτ : ∀ i, (τ i : Ω) = Q (z i)) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis q τ := by
  let e := AlgHom.equivFieldRange Q
  have he : ∀ i, τ i = e (z i) := fun i => Subtype.ext (hτ i)
  intro f
  obtain ⟨c, hc, hu⟩ := hz (e.symm f)
  refine ⟨fun I => e (c I), ?_, fun c' hc' => ?_⟩
  · have := congrArg e hc
    simpa [he] using this
  · have := hu (fun I => e.symm (c' I)) (by
      apply e.injective; rw [e.apply_symm_apply, hc']; simp [he])
    funext I; rw [← this]; simp

theorem card_sum_fin_eq_card_coordinateIndex [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (X : ChartTower p K a FF ℓA) {m : ℕ}
    {L : IntermediateField k Ω} (τ : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → L) (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) τ)
    (R₁ : ValuationChart (normValuation Ω) L) : Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) = Fintype.card R₁.CoordinateIndex := by
  haveI : CharP L (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap L Ω) _).2 inferInstance
  obtain ⟨b, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := ringExpChar Ω) L τ hτ
  obtain ⟨b', -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := ringExpChar Ω) L _ (LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.isPBasis_coordInField R₁)
  rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b']

end
end JacobianBound
end Desingularization.LogResolution.PushedBall

end PBasisOfGaussTuple

section JacobianDeterminantMonomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian
namespace DerivationTransport

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem jacobian_det_mem_centerRing_and_isMonomial [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω))
    (X : ChartTower p K a FF ℓA) (Y : PushedValuation X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0)
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hQb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i)
    (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange)
    (h3 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) b, (f : Ω) ∈ X.C₃.R → Qb f ∈ R₁.R ∧ (X.C₃.IsMonomial f → R₁.IsMonomial (Qb f)))
    (hMu : R₁.IsMonomial Y.u) (hMb : ∀ i, R₁.IsMonomial (b i))
    (A₁ : Subalgebra k Ω) (hC1 : (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A₁)
    (hDen : R₁.HasMonomialDenominators (((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb))
    (e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex) (d : R₁.CoordinateIndex → Derivation k Qb.fieldRange Ω)
    (τ ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange) (hd : R₁.IsDualDerivations d)
    (hτ : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coords i → (τ (Sum.inl i) : Ω) = Qb f)
    (hν : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f)
    (hj : ∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
      (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j) :
    Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) ∈ R₁.R ∧
      R₁.IsMonomial (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))) := by
  classical
  have hDF := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.dualDerivationsExistUnique_of_isTrivialOn hw
  have hChartMonomialProperties := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn hw
  obtain ⟨_, _⟩ := LogNormalizer.ringExpChar_prime_and_charP k Ω
  have hKE : K ≤ (adjoinTuple (adjoinTuple K ![Y.u]) b) := le_trans le_sup_left le_sup_left
  have huK : Y.u ∈ adjoinTuple K ![Y.u] := le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩)
  have huE : Y.u ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := le_sup_left (b := adjoin k (Set.range b)) huK
  have hbE : ∀ i, b i ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := fun i => le_sup_right (a := adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨i, rfl⟩)
  have hle13 : X.C₁.IsDominatedBy X.C₃ := ((X.h₂ true).le).trans (X.h₃ true).le
  set z : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := Sum.elim X.C₁.coords (Fin.cons Y.u b : Fin (m + 1) → Ω) with hz
  set nz : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := Sum.elim X.C₁.logNormalizer (Fin.cons Y.u b : Fin (m + 1) → Ω) with hnz
  have hconsE : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simpa using huE
    · simpa using hbE i
  have hcons : ∀ j, Qb ⟨_, hconsE j⟩ = (Fin.cons Y.u b : Fin (m + 1) → Ω) j := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · rw [hQ ⟨Y.u, huK⟩ _ (by simp), Y.Q_u _ rfl]; simp
    · rw [hQb i _ (by simp)]; simp
  have hnuR : ∀ i, X.C₁.logNormalizer i ∈ X.C₁.R := by
    rintro (i | i)
    · exact (X.C₁.x_mem i).1
    · exact X.C₁.R.one_mem
  have hzE : ∀ i, z i ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := by
    rintro (i | j)
    · exact hKE (X.C₁.mem_of_mem_centerRing (X.C₁.coords_mem i))
    · exact hconsE j
  have hnE : ∀ i, nz i ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := by
    rintro (i | j)
    · exact hKE (X.C₁.mem_of_mem_centerRing (hnuR i))
    · exact hconsE j
  have hpb := JacobianBound.isPBasis_coords_gaussVariable_append X Y b r hr hb (fun i => ⟨z i, hzE i⟩) fun _ => rfl
  choose D hDz hDE using fun j => exists_derivation_dual_pBasis_mem hzE hpb j (nz j) (hnE j)
  have hDval : ∀ j (x : (adjoinTuple (adjoinTuple K ![Y.u]) b)) i, (x : Ω) = z i → D j x = if i = j then nz j else 0 := by
    intro j x i hx
    have : x = ⟨z i, hzE i⟩ := Subtype.ext hx
    subst this
    exact hDz j i _
  set D' : (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) → Derivation k Qb.fieldRange Ω := fun j => transportDerivation Qb (D j) (hDE j) with hD'
  have hQcongr : ∀ (x c : Ω) (hx : x ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b)) (hc : c ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b)), x = c →
      Qb ⟨x, hx⟩ = Qb ⟨c, hc⟩ := by
    rintro x c hx hc rfl; rfl
  have hτz : ∀ i, (τ i : Ω) = Qb ⟨z i, hzE i⟩ := by
    rintro (i | j)
    · exact hτ i _ rfl
    · rw [(hj j).1]; exact (hcons j).symm
  have hνz : ∀ i, (ν i : Ω) = Qb ⟨nz i, hnE i⟩ := by
    rintro (i | j)
    · exact hν i _ rfl
    · rw [(hj j).2]; exact (hcons j).symm
  have hD'τ : ∀ j i, D' j (τ i) = if i = j then (ν i : Ω) else 0 := by
    intro j i
    have hc : (if i = j then nz j else 0) ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := by
      split_ifs
      · exact hnE j
      · exact zero_mem _
    rw [hD', transportDerivation_apply Qb (D j) (hDE j) ⟨z i, hzE i⟩ (τ i) (hτz i), hQcongr _ _ _ hc (hDz j i (hzE i))]
    split_ifs with h
    · subst h; rw [hνz]
    · show Qb 0 = 0
      exact map_zero Qb
  have hν0 : ∀ i, (ν i : Ω) ≠ 0 := by
    rintro (i | j)
    · rw [hνz]
      exact (map_ne_zero Qb).2 fun h => logNormalizer_ne_zero X.C₁ i (congrArg Subtype.val h)
    · rw [(hj j).2]
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using hMu.ne_zero
      · simpa using (hMb l).ne_zero
  have hR1 := (hDF Qb.fieldRange R₁).2 d hd
  have hcase : ∀ i, ((τ i : Ω) = ν i ∧ R₁.IsMonomial (τ i : Ω)) ∨ ((ν i : Ω) = 1 ∧ (τ i : Ω) ∈ R₁.R) := by
    rintro ((i | i) | j)
    · left
      have hx : X.C₁.x i ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := hKE (X.C₁.mem_of_mem_centerRing (X.C₁.x_mem i).1)
      have e1 : (τ (Sum.inl (Sum.inl i)) : Ω) = Qb ⟨X.C₁.x i, hx⟩ := hτ _ _ rfl
      have e2 : (ν (Sum.inl (Sum.inl i)) : Ω) = Qb ⟨X.C₁.x i, hx⟩ := hν _ _ rfl
      refine ⟨e1.trans e2.symm, ?_⟩
      rw [e1]
      exact (h3 ⟨X.C₁.x i, hx⟩ (hle13.centerRing_le (X.C₁.x_mem i).1)).2 (hle13.isMonomial (X.C₁.isMonomial_monomialCoords i))
    · right
      have ht' : X.C₁.coords (Sum.inr i) ∈ (adjoinTuple (adjoinTuple K ![Y.u]) b) := hKE (X.C₁.mem_of_mem_centerRing (X.C₁.coords_mem _))
      refine ⟨?_, ?_⟩
      · rw [hν (Sum.inr i) 1 (by simp [ValuationChart.logNormalizer])]; exact map_one Qb
      · rw [hτ (Sum.inr i) ⟨_, ht'⟩ rfl]
        exact (h3 ⟨_, ht'⟩ (hle13.centerRing_le (X.C₁.coords_mem (Sum.inr i)))).1
    · left
      refine ⟨(hj j).1.trans (hj j).2.symm, ?_⟩
      rw [(hj j).1]
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using hMu
      · simpa using hMb l
  have hA : ∀ i l, d l (τ i) / (ν i : Ω) ∈ R₁.R := by
    intro i l
    rcases hcase i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1]; exact logDeriv_mem_centerRing_of_isMonomial hDF R₁ hd l (τ i) h2
    · rw [h1, div_one]; exact hR1.1 l (τ i) h2
  set τ₁ : R₁.CoordinateIndex → Qb.fieldRange := fun l => ⟨R₁.coords l, R₁.mem_of_mem_centerRing (R₁.coords_mem l)⟩ with hτ₁
  have hid : ∀ i j, ∑ l, d l (τ i) / (ν i : Ω) * (D' j (τ₁ l) / R₁.logNormalizer l) = if i = j then 1 else 0 := by
    intro i j
    have h := hR1.2.2.2.2 (D' j) τ₁ (fun _ => rfl) (τ i)
    rw [hD'τ j i] at h
    have : ∑ l, d l (τ i) / (ν i : Ω) * (D' j (τ₁ l) / R₁.logNormalizer l) =
        (∑ l, D' j (τ₁ l) / R₁.logNormalizer l * d l (τ i)) / ν i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    rw [this, ← h]
    split_ifs
    · exact div_self (hν0 i)
    · exact zero_div _
  set M : Matrix (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) Ω :=
    Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω) with hM
  set Nm : Matrix (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) Ω :=
    Matrix.of fun j l => D' j (τ₁ (e l)) / R₁.logNormalizer (e l) with hNm
  have hMN : M * Nm.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Nm, Matrix.of_apply, Matrix.one_apply]
    exact (Equiv.sum_comp e (fun l => d l (τ i) / (ν i : Ω) * (D' j (τ₁ l) / R₁.logNormalizer l))).trans (hid i j)
  have hdet : M.det * Nm.det = 1 := by
    rw [← Matrix.det_transpose Nm, ← Matrix.det_mul, hMN, Matrix.det_one]
  set T := Algebra.adjoin k ((X.C₁.R : Set Ω) ∪ insert Y.u (Set.range b)) with hT
  have hTLeAdjoin : T ≤ (adjoinTuple (adjoinTuple K ![Y.u]) b).toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | rfl | ⟨i, rfl⟩)
    · exact hKE (X.C₁.mem_of_mem_centerRing hx)
    · exact huE
    · exact hbE i
  have hC1T : ∀ x ∈ X.C₁.R, x ∈ T := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huR : Y.u ∈ R₁.R := by
    refine hDen.1 (Subalgebra.mem_map.2 ⟨⟨Y.u, huE⟩, (Subalgebra.mem_comap _ _ _).2 ?_, ?_⟩)
    · exact le_sup_right (a := A₁) (Algebra.subset_adjoin (Set.mem_insert _ _))
    · exact (hcons 0).trans (by simp)
  have hbR : ∀ i, b i ∈ R₁.R := by
    intro i
    refine hDen.1 (Subalgebra.mem_map.2 ⟨⟨b i, hbE i⟩, (Subalgebra.mem_comap _ _ _).2 ?_, hQb i _ rfl⟩)
    exact le_sup_right (a := A₁) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hQbMemChart : ∀ x (hx : x ∈ T), Qb ⟨x, hTLeAdjoin hx⟩ ∈ R₁.R := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | rfl | ⟨i, rfl⟩
      · exact (h3 _ (hle13.centerRing_le hx)).1
      · have : Qb ⟨Y.u, hTLeAdjoin (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))⟩ = Y.u :=
          (hcons 0).trans (by simp)
        rw [this]; exact huR
      · rw [hQb i _ rfl]; exact hbR i
    | algebraMap r =>
      show Qb (algebraMap k (adjoinTuple (adjoinTuple K ![Y.u]) b) r) ∈ R₁.R
      rw [Qb.commutes]; exact R₁.R.algebraMap_mem r
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hTLeAdjoin (add_mem hx hy)⟩ : adjoinTuple (adjoinTuple K ![Y.u]) b) = ⟨x, hTLeAdjoin hx⟩ + ⟨y, hTLeAdjoin hy⟩ := rfl
      rw [this, map_add]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hTLeAdjoin (mul_mem hx hy)⟩ : adjoinTuple (adjoinTuple K ![Y.u]) b) = ⟨x, hTLeAdjoin hx⟩ * ⟨y, hTLeAdjoin hy⟩ := rfl
      rw [this, map_mul]; exact mul_mem ihx ihy
  have hnT : ∀ j, nz j ∈ T := by
    rintro (i | j)
    · exact hC1T _ (hnuR i)
    · refine Fin.cases ?_ (fun l => ?_) j
      · rw [hnz]; simp only [Sum.elim_inr, Fin.cons_zero]
        exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      · rw [hnz]; simp only [Sum.elim_inr, Fin.cons_succ]
        exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ ⟨l, rfl⟩))
  obtain ⟨dC, hdC⟩ := (hDF K X.C₁).1
  have hC1d := (hDF K X.C₁).2 dC hdC
  have hDK : ∀ j (s : Ω) (hs : s ∈ X.C₁.R), D j ⟨s, hKE (X.C₁.mem_of_mem_centerRing hs)⟩ ∈ X.C₁.R := by
    intro j s hs
    have h := hC1d.2.2.2.2 (derivationRestrict hKE (D j)) (coordInField X.C₁) (fun _ => rfl) ⟨s, X.C₁.mem_of_mem_centerRing hs⟩
    rw [derivationRestrict_apply] at h
    rw [show (⟨s, hKE (X.C₁.mem_of_mem_centerRing hs)⟩ : adjoinTuple (adjoinTuple K ![Y.u]) b) =
      IntermediateField.inclusion hKE ⟨s, X.C₁.mem_of_mem_centerRing hs⟩ from rfl, h]
    refine sum_mem fun i _ => mul_mem ?_ (hC1d.1 i _ hs)
    rw [derivationRestrict_apply, hDval j _ (Sum.inl i) rfl]
    split_ifs with h'
    · subst h'
      show X.C₁.logNormalizer i / X.C₁.logNormalizer i ∈ _
      rw [div_self (logNormalizer_ne_zero X.C₁ i)]; exact X.C₁.R.one_mem
    · rw [zero_div]; exact X.C₁.R.zero_mem
  have hDT : ∀ j x (hx : x ∈ T), D j ⟨x, hTLeAdjoin hx⟩ ∈ T := by
    intro j
    refine Desingularization.LogResolution.LocalUniformizationCharts.DualDerivations.derivation_mem_of_generators_mem (D j) T hTLeAdjoin le_rfl ?_
    rintro s (hs | rfl | ⟨i, rfl⟩)
    · exact hC1T _ (hDK j s hs)
    · rw [hDval j _ (Sum.inr 0) (by simp [z])]
      split_ifs
      · exact hnT j
      · exact zero_mem _
    · rw [hDval j _ (Sum.inr i.succ) (by simp [z])]
      split_ifs
      · exact hnT j
      · exact zero_mem _
  have hST : A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range b)) ≤ T := by
    refine sup_le ?_ (Algebra.adjoin_mono Set.subset_union_right)
    intro x hx
    refine hC1T x ?_
    have : x ∈ (X.C₁.R : Set Ω) := by
      rw [hC1]; exact ⟨x, hx, 1, A₁.one_mem, map_one _, (div_one x).symm⟩
    exact this
  have hDA : ∀ j (y : Qb.fieldRange), (y : Ω) ∈ ((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) b).val).map Qb → D' j y ∈ R₁.R := by
    intro j y hy
    obtain ⟨g, hg, hgy⟩ := Subalgebra.mem_map.1 hy
    have hgS : (g : Ω) ∈ T := hST ((Subalgebra.mem_comap _ _ _).1 hg)
    rw [hD', transportDerivation_apply Qb (D j) (hDE j) g y hgy.symm]
    exact hQbMemChart _ (hDT j _ hgS)
  choose β hβA hβM hβt using fun l => hDen.2 _ (R₁.coords_mem l)
  have hBent : ∀ j l, β l * R₁.logNormalizer l * (D' j (τ₁ l) / R₁.logNormalizer l) ∈ R₁.R := by
    intro j l
    have hβ0 : β l ≠ 0 := (hβM l).ne_zero
    have hβF : β l ∈ Qb.fieldRange := R₁.mem_of_mem_centerRing (hDen.1 (hβA l))
    have htβF : R₁.coords l * β l ∈ Qb.fieldRange := R₁.mem_of_mem_centerRing (hDen.1 (hβt l))
    have hq : τ₁ l = (⟨R₁.coords l * β l, htβF⟩ : Qb.fieldRange) / ⟨β l, hβF⟩ := by
      apply Subtype.ext
      show R₁.coords l = R₁.coords l * β l / β l
      field_simp
    have e1 := Desingularization.LogResolution.LocalUniformizationCharts.DualDerivations.derivation_apply_div (D' j) ⟨R₁.coords l * β l, htβF⟩ ⟨β l, hβF⟩ hβ0
    rw [← hq] at e1
    have hτv : ((τ₁ l : Qb.fieldRange) : Ω) = R₁.coords l := rfl
    have hnu0 := logNormalizer_ne_zero R₁ l
    have : β l * R₁.logNormalizer l * (D' j (τ₁ l) / R₁.logNormalizer l) =
        D' j ⟨R₁.coords l * β l, htβF⟩ - R₁.coords l * D' j ⟨β l, hβF⟩ := by
      rw [e1, hτv]; field_simp
    rw [this]
    exact sub_mem (hDA j _ (hβt l)) (mul_mem (R₁.coords_mem l) (hDA j _ (hβA l)))
  have hNβ : (∏ j, β (e j) * R₁.logNormalizer (e j)) * Nm.det ∈ R₁.R := by
    rw [← Matrix.det_mul_row]
    exact Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.det_mem_subalgebra _ _ fun i j => hBent i (e j)
  have hβprod : R₁.IsMonomial (∏ j, β (e j) * R₁.logNormalizer (e j)) :=
    ValuationChart.IsMonomial.prod _ fun j _ => (hβM _).mul (isMonomial_logNormalizer R₁ _)
  have hMmem : M.det ∈ R₁.R := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.det_mem_subalgebra _ _ fun i j => hA i (e j)
  have hMono : R₁.IsMonomial (M.det * ((∏ j, β (e j) * R₁.logNormalizer (e j)) * Nm.det)) := by
    rw [mul_left_comm, hdet, mul_one]; exact hβprod
  exact ⟨hMmem, (hChartMonomialProperties Qb.fieldRange R₁).2.1 _ hMmem _ hNβ hMono⟩

end DerivationTransport
end Desingularization.LogResolution.PushedBall

end JacobianDeterminantMonomial

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace JacobianBound

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem nnnorm_div_le_inv_of_mul_le {x y n : Ω} {δ : ℝ≥0} (hδ : 0 < δ) (h : ‖x‖₊ * δ ≤ ‖y‖₊) (hy : ‖y‖₊ ≤ ‖n‖₊) :
    ‖x / n‖₊ ≤ δ⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 < ‖n‖₊ := nnnorm_pos.2 hn
  rw [nnnorm_div, div_le_iff₀ hn']
  have h1 : ‖x‖₊ ≤ ‖y‖₊ * δ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hδ]; exact h
  calc ‖x‖₊ ≤ ‖y‖₊ * δ⁻¹ := h1
    _ ≤ ‖n‖₊ * δ⁻¹ := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = δ⁻¹ * ‖n‖₊ := mul_comm _ _

theorem le_of_forall_mul_pow_le {x y : ℝ≥0} (N : ℕ) (θ₀ : ℝ≥0) (hθ₀ : θ₀ < 1)
    (h : ∀ θ : ℝ≥0, θ₀ < θ → θ < 1 → x * θ ^ N ≤ y) : x ≤ y := by
  refine NNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨θ, h1, h2⟩ := exists_between hθ₀
    have := h θ h1 h2
    rw [pow_zero, mul_one] at this
    calc a * x ≤ 1 * x := mul_le_mul_of_nonneg_right ha.le (by positivity)
      _ = x := one_mul x
      _ ≤ y := this
  · set c : ℝ≥0 := a ^ ((N : ℝ)⁻¹) with hc
    have hc1 : c < 1 := NNReal.rpow_lt_one ha (by positivity)
    have hcN : c ^ N = a := NNReal.rpow_inv_natCast_pow a hN.ne'
    obtain ⟨θ, h1, h2⟩ := exists_between (max_lt hθ₀ hc1)
    have hθ := h θ (lt_of_le_of_lt (le_max_left _ _) h1) h2
    have hcθ : c ≤ θ := (le_max_right _ _).trans h1.le
    calc a * x = x * c ^ N := by rw [hcN, mul_comm]
      _ ≤ x * θ ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hcθ N) bot_le
      _ ≤ y := hθ

theorem coords_mem_centerRing {F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) F) (i : C.CoordinateIndex) : C.coords i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem nnnorm_coords_le_logNormalizer {F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) F) (i : C.CoordinateIndex) : ‖C.coords i‖₊ ≤ ‖C.logNormalizer i‖₊ := by
  rcases i with i | i
  · simp [ValuationChart.coords, ValuationChart.logNormalizer]
  · have := LogNormalizer.nnnorm_le_one_of_mem_centerRing C _ (coords_mem_centerRing C (Sum.inr i))
    simpa [ValuationChart.logNormalizer] using this

theorem nnnorm_det_le_of_chain_rule {F : IntermediateField k Ω} (R₁ : ValuationChart (normValuation Ω) F) (d : R₁.CoordinateIndex → Derivation k F Ω)
    (hdf : ∀ (D : Derivation k F Ω) (τ : R₁.CoordinateIndex → F), (∀ i, (τ i : Ω) = R₁.coords i) →
      ∀ f, D f = ∑ i, D (τ i) / R₁.logNormalizer i * d i f)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ R₁.CoordinateIndex) (D : I → Derivation k F Ω) (δ : ℝ≥0) (hδ : 0 < δ)
    (hD : ∀ i (f : F), ‖D i f‖₊ * δ ≤ ‖(f : Ω)‖₊) (τ ν : I → F) :
    ‖Matrix.det (Matrix.of fun i j => D i (τ j) / (ν j : Ω))‖₊ ≤
      δ⁻¹ ^ Fintype.card I * ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊ := by
  let τ' : R₁.CoordinateIndex → F := fun l => ⟨R₁.coords l, LogNormalizer.mem_of_mem_centerRing R₁ _ (coords_mem_centerRing R₁ l)⟩
  let A : Matrix I R₁.CoordinateIndex Ω := Matrix.of fun i l => D i (τ' l) / R₁.logNormalizer l
  let B : Matrix R₁.CoordinateIndex I Ω := Matrix.of fun l j => d l (τ j) / (ν j : Ω)
  have hP : (Matrix.of fun i j => D i (τ j) / (ν j : Ω)) = A * B := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, hdf (D i) τ' (fun _ => rfl) (τ j), Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [A, B, Matrix.of_apply]
    ring
  have hAB : A * B = A.submatrix id e * B.submatrix e id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hBt : B.submatrix e id = (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)).transpose := by
    ext i j; rfl
  rw [hP, hAB, hBt, Matrix.det_mul, Matrix.det_transpose, nnnorm_mul]
  refine mul_le_mul_of_nonneg_right (Desingularization.HenselianFunctions.DeterminantNorm.nnnorm_det_le _ δ⁻¹ fun i j => ?_) (by positivity)
  exact nnnorm_div_le_inv_of_mul_le hδ (hD i (τ' (e j))) (nnnorm_coords_le_logNormalizer R₁ (e j))

section
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem pushedJacobianBoundAt_of_jacobianDerivationsExist [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : Henselization.IsTrivialOn k Ω (normValuation Ω)) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hD : JacobianDerivationsExist p K a FF ℓA) :
    PushedJacobianBoundAt p K a FF ℓA := by
  intro X Y m b r hr hb Qb hQ hQb R₁ h3 hMu hMb A₁ _ hC1 hDen
  have hKE : ∀ f ∈ K, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun f hf => le_sup_left (b := adjoin k (Set.range b))
    (le_sup_left (b := adjoin k (Set.range ![Y.u])) hf)
  have huE : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := le_sup_left (b := adjoin k (Set.range b))
    (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
  have hbE : ∀ i, b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun i => le_sup_right (a := adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨i, rfl⟩)
  have huK : Y.u ∈ adjoinTuple K ![Y.u] := le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩)
  have hQu : Qb ⟨Y.u, huE⟩ = Y.u := by
    rw [hQ ⟨Y.u, huK⟩ ⟨Y.u, huE⟩ rfl]; exact Y.Q_u _ rfl
  have hcons : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ Qb.fieldRange := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨⟨Y.u, huE⟩, hQu⟩
    · exact ⟨⟨b i, hbE i⟩, hQb i _ rfl⟩
  have htK : ∀ i, X.C₁.coords i ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun i => hKE _ (LogNormalizer.mem_of_mem_centerRing X.C₁ _ (coords_mem_centerRing X.C₁ i))
  have hnK : ∀ i, X.C₁.logNormalizer i ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := by
    intro i
    rcases i with i | i
    · exact htK (Sum.inl i)
    · exact (adjoinTuple (adjoinTuple K ![Y.u]) b).one_mem
  let τ : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange :=
    Sum.elim (fun i => ⟨Qb ⟨X.C₁.coords i, htK i⟩, _, rfl⟩) (fun j => ⟨_, hcons j⟩)
  let ν : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange :=
    Sum.elim (fun i => ⟨Qb ⟨X.C₁.logNormalizer i, hnK i⟩, _, rfl⟩) (fun j => ⟨_, hcons j⟩)
  have hτ : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.coords i → (τ (Sum.inl i) : Ω) = Qb f := by
    intro i f hf
    show Qb ⟨X.C₁.coords i, htK i⟩ = Qb f
    congr 1; exact Subtype.ext hf.symm
  have hν : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = X.C₁.logNormalizer i → (ν (Sum.inl i) : Ω) = Qb f := by
    intro i f hf
    show Qb ⟨X.C₁.logNormalizer i, hnK i⟩ = Qb f
    congr 1; exact Subtype.ext hf.symm
  have hj : ∀ j, (τ (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∧
      (ν (Sum.inr j) : Ω) = (Fin.cons Y.u b : Fin (m + 1) → Ω) j := fun j => ⟨rfl, rfl⟩
  obtain ⟨_, _⟩ := LogNormalizer.ringExpChar_prime_and_charP k Ω
  have hcE : ∀ j, (Fin.cons Y.u b : Fin (m + 1) → Ω) j ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun j =>
    Fin.cases (by simpa using huE) (fun i => by simpa using hbE i) j
  have hpbτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) τ :=
    isPBasis_fieldRange_of_isPBasis Qb (isPBasis_coords_gaussVariable_append X Y b r hr hb (Sum.elim (fun i => ⟨_, htK i⟩) fun j => ⟨_, hcE j⟩)
      (by rintro (i | j) <;> rfl)) τ (by
        rintro (i | j)
        · rfl
        · refine Fin.cases ?_ (fun i => ?_) j
          · exact hQu.symm
          · exact (hQb i _ rfl).symm)
  have hDF := (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.dualDerivationsExistUnique_of_isTrivialOn hw) Qb.fieldRange R₁
  obtain ⟨d, hd⟩ := hDF.1
  have hdf := ((hDF.2 d hd).2.2.2.2)
  let e : X.C₁.CoordinateIndex ⊕ Fin (m + 1) ≃ R₁.CoordinateIndex := Fintype.equivOfCardEq (card_sum_fin_eq_card_coordinateIndex X τ hpbτ R₁)
  refine ⟨e, d, τ, ν, hd, hτ, hν, hj, ?_,
    DerivationTransport.jacobian_det_mem_centerRing_and_isMonomial hw X Y b r hr hb Qb hQ hQb R₁ h3 hMu hMb A₁ hC1 hDen e d τ ν hd hτ hν hj⟩
  have hF := X.full
  obtain ⟨θ₀, hθ₀, hJacobianDerivs⟩ := hD X Y m b r hr hb Qb hQ hQb hF
  refine le_of_forall_mul_pow_le (2 * Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1))) θ₀ hθ₀ fun θ h1 h2 => ?_
  obtain ⟨C'', hLE, hC''⟩ := ((Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw) κg K hE X.C₁ X.G₁).2.2.2 hF θ h2
  have hθC : θ₀ < C''.infLogJacobianNorm := h1.trans hC''
  obtain ⟨D, hDb, hDdet⟩ := hJacobianDerivs C'' hLE hθC
  have hδ : 0 < C''.infLogJacobianNorm ^ 2 := pow_pos (lt_of_le_of_lt bot_le hθC) 2
  have hlow := hDdet τ ν hτ hν hj
  have hch := nnnorm_det_le_of_chain_rule R₁ d hdf e D (C''.infLogJacobianNorm ^ 2) hδ hDb τ ν
  set M := ‖Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω))‖₊
  set c := Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1))
  have h3 : X.C₁.infLogJacobianNorm ≤ ((C''.infLogJacobianNorm ^ 2)⁻¹) ^ c * M := hlow.trans hch
  have h4 : θ ^ (2 * c) ≤ (C''.infLogJacobianNorm ^ 2) ^ c := by
    rw [pow_mul]; exact pow_le_pow_left₀ bot_le (pow_le_pow_left₀ bot_le hC''.le 2) c
  calc X.C₁.infLogJacobianNorm * θ ^ (2 * c) ≤ (((C''.infLogJacobianNorm ^ 2)⁻¹) ^ c * M) * (C''.infLogJacobianNorm ^ 2) ^ c :=
        mul_le_mul h3 h4 bot_le bot_le
    _ = M := by
        rw [inv_pow, mul_comm _ M, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hδ.ne'), mul_one]
end

theorem pushedJacobianBound_of_jacobianDerivationsAmbient (hD : JacobianDerivationsAmbient.{u}) : PushedJacobianBound.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K hvff hE N a ha n FF nA ℓA
  have hB := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk).1
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact pushedJacobianBoundAt_of_jacobianDerivationsExist (LogNormalizer.isTrivialOn_of_isLargeHahnField hB) hE (hD k κ p hrk κg K hvff hE N a ha n FF nA ℓA)

end JacobianBound
end Desingularization.LogResolution.PushedBall
