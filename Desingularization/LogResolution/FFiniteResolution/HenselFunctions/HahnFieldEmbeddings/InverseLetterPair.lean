module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PointClassDefinitionField
public import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
public import Desingularization.LogResolution.HahnFieldEmbeddings.SemiInvariants
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
public import Desingularization.LogResolution.ThickLocalUniformization.FiniteNearbyPoints
public import Desingularization.LogResolution.AdjoinedVariables.ResidueRationalFunctions
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.MoveComposition
public import Desingularization.LogResolution.HahnFieldEmbeddings.WordActionFold
public import Desingularization.LogResolution.AdjoinedVariables.CommutingAdditiveActions
public import Desingularization.LogResolution.AdjoinedVariables.LetterPairsAndTowers
public import Desingularization.LogResolution.HahnFieldEmbeddings.CoefficientLift
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.EquivariantLipschitzLetters

@[expose] public section

section GroundResidueMap

open Set Cardinal
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} [Algebra k κg]

noncomputable def groundResidueMap (hkg : ∀ c : k, ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c)
    (hn : ∀ c ∈ κg, ‖c‖ ≤ 1) : κg →ₐ[k] κ where
  toFun c := (c : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0
  map_one' := Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_one
  map_mul' x y := Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (hn _ x.2) (hn _ y.2)
  map_zero' := Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero 0
  map_add' x y := Desingularization.AbsorbingWords.RealHahnSeries.coeff_add _ _ _
  commutes' c := by
    show ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 = algebraMap k κ c
    rw [hkg, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} [Algebra κg K]

theorem hasResidueMap_val (hkg : ∀ c : k, ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c)
    (hn : ∀ c ∈ κg, ‖c‖ ≤ 1) (hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c) :
    HasResidueMap (groundResidueMap hkg hn) (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) := fun c => by
  refine ⟨?_, ?_⟩
  · change ‖((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ 1
    rw [hgK]
    exact hn _ c.2
  · change ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 = _
    rw [hgK]
    rfl

theorem essFiniteType_of_affine [IsScalarTower k κg K] (hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c)
    {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hA : Desingularization.LogResolution.LocalMonomialization.IsAffineModel κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K A) : Algebra.EssFiniteType κg K := by
  classical
  obtain ⟨⟨-, -, S, hS⟩, -, hK⟩ := hA
  have hAK : ∀ x ∈ A, x ∈ K := fun x hx => (hK x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have hSK : ∀ s ∈ S, s ∈ K := fun s hs => hAK s (by rw [hS]; exact Algebra.subset_adjoin (Or.inr hs))
  let σ : Finset K := S.attach.image fun s => ⟨s.1, hSK s.1 s.2⟩
  have key : ∀ x ∈ A, ∃ y ∈ Algebra.adjoin κg (σ : Set K), (y : Desingularization.AbsorbingWords.RealHahnSeries κ) = x := by
    intro x hx
    rw [hS] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨algebraMap κg K ⟨x, hx⟩, Subalgebra.algebraMap_mem _ _, hgK _⟩
      · refine ⟨⟨x, hSK x hx⟩, Algebra.subset_adjoin ?_, rfl⟩
        exact Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    | algebraMap r =>
      refine ⟨algebraMap κg K (algebraMap k κg r), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' * y', mul_mem hx' hy', rfl⟩
  refine (Algebra.essFiniteType_iff κg K).2 ⟨σ, fun f => ?_⟩
  obtain ⟨a, ha, b, hb, e⟩ := (hK f).1 f.2
  obtain ⟨a', ha', ea⟩ := key a ha
  obtain ⟨b', hb', eb⟩ := key b hb
  by_cases h0 : b = 0
  · refine ⟨1, one_mem _, isUnit_one, ?_⟩
    have : f = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [this, zero_mul]
    exact zero_mem _
  · have hb0 : b' ≠ 0 := fun h => h0 (by rw [← eb, h]; rfl)
    refine ⟨b', hb', isUnit_iff_ne_zero.2 hb0, ?_⟩
    have : f * b' = a' := Subtype.ext (by
      change (f : Desingularization.AbsorbingWords.RealHahnSeries κ) * b' = a'
      rw [ea, eb, e, div_mul_cancel₀ _ h0])
    rw [this]
    exact ha'

theorem frobenius_finite_of_affine (p : ℕ) [Fact p.Prime] [CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p] [CharP κg p] {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hA : Desingularization.LogResolution.LocalMonomialization.IsAffineModel κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K A) : (frobenius κg p).Finite := by
  obtain ⟨⟨-, ⟨_, hf⟩, -⟩, -⟩ := hA
  have e : ringExpChar (Desingularization.AbsorbingWords.RealHahnSeries κ) = p := ringExpChar.eq (Desingularization.AbsorbingWords.RealHahnSeries κ) p
  revert hf
  generalize ringExpChar (Desingularization.AbsorbingWords.RealHahnSeries κ) = q at *
  subst e
  exact id

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem max_card_lt_card_of_isSmall {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hs : IsSmall K) : max (#K) ℵ₀ < #κ := by
  have := hs
  unfold IsSmall at this
  rwa [LargeResidueField.mk_residueField_valuationSubring_eq] at this

theorem exists_isometricAut_eq_of_mem_pointsOver (hB : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hs : IsSmall K) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : ∃ j : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ f : K, (j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) f = Q f := by
  obtain ⟨j, hj1, hj2⟩ := hB.ext K hs Q fun z => hQ z
  exact ⟨⟨j, hj1⟩, hj2⟩

theorem exists_isometric_algEquiv_extend_of_dense (hB : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {L E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hL : IsSmall L) (hLE : L ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ L, ‖x - c‖ < ε) (σ : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hσ : ∀ z, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) :
    ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z := by
  obtain ⟨j, hj1, hj2⟩ := hB.ext L hL (σ.comp (IntermediateField.inclusion hLE)) fun z => hσ _
  refine ⟨j, hj1, fun z => ?_⟩
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
  obtain ⟨c, hc, hzc⟩ := hd z z.2 ε hε
  have e1 : j c = σ ⟨c, hLE hc⟩ := hj2 ⟨c, hc⟩
  have e2 : j (z : Desingularization.AbsorbingWords.RealHahnSeries κ) - σ z = j ((z : Desingularization.AbsorbingWords.RealHahnSeries κ) - c) + (σ ⟨c, hLE hc⟩ - σ z) := by
    rw [map_sub, e1]; ring
  have e3 : σ ⟨c, hLE hc⟩ - σ z = σ (⟨c, hLE hc⟩ - z) := (map_sub _ _ _).symm
  rw [zero_add, e2, e3]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [hj1]
    exact hzc
  · rw [hσ]
    change ‖c - (z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ < ε
    rw [norm_sub_rev]
    exact hzc

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem coe_henselianField_eq : ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) =
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := Set.ext fun _ => Iff.rfl

theorem exists_mem_adjoin_norm_sub_lt : ∀ x ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a), ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε := by
  intro x hx ε hε
  have := RelativeHenselization.mem_closure_of_mem_henselizationOver (RelativeHenselization.mem_sharpClosureIntermediateField_iff.1 hx)
  obtain ⟨c, hc, hxc⟩ := Metric.mem_closure_iff.1 this ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hxc⟩

variable [Algebra κg K] (hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c)
include hgK

theorem exists_lt_one_norm_aut_sub_le (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (Φ : AutomorphismFamily κg K a) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ c : κg,
      ‖(familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).Φ
          ((familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).ι (algebraMap κg K c)) -
        (familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).ι (algebraMap κg K c)‖ ≤ θ := by
  obtain ⟨ρ, hρ, hl⟩ := Φ.linked
  refine ⟨ρ, hρ, fun c => ?_⟩
  have e := familyOnHenselization_aut_embedding_apply (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ true (algebraMap κg K c)
  simp only [if_true] at e
  change ‖((((familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).Φ
      ((familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).ι (algebraMap κg K c)) : _) : Desingularization.AbsorbingWords.RealHahnSeries κ) -
      ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ))‖ ≤ ρ
  rw [e, hgK]
  exact hl c c.2

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding

end GroundResidueMap

section RationalFunctionEmbedding

open Set Polynomial
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  [Algebra k g] [Algebra g K] [IsScalarTower k g K] {ι₀ : g →ₐ[k] κ} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) I N n}

theorem exists_index_pointClass_eq (hC : IsAttachedSystem T S) (x : GradedClassOver K (normAbsoluteValue K) ι₀) :
    ∃ Q hQ gQ, S.xi (pointClass (normAbsoluteValue K) Q hQ gQ) = x := by
  obtain ⟨Q, hQ, e, gQ⟩ := x.2
  exact ⟨Q, hQ, gQ, Subtype.ext (by rw [hC.1, ← e])⟩

theorem residue_mem_defField (hC : IsAttachedSystem T S) {ω : K} (hω : normAbsoluteValue K ω ≤ 1) (x : GradedClassOver K (normAbsoluteValue K) ι₀) :
    residueAt ω x.1 ∈ S.L x := by
  obtain ⟨Q, hQ, gQ, e⟩ := exists_index_pointClass_eq hC x
  show residueAt ω x.1 ∈ (S.L x : Set κ)
  rw [← e, hC.2.1 Q hQ gQ, hC.1, residueAt_mk hω Q hQ]
  exact ⟨ω, by rw [hQ ω]; exact hω, rfl⟩

theorem residueAut_residue_eq (hC : IsAttachedSystem T S) {ω : K} (hω : normAbsoluteValue K ω ≤ 1) (σ : isometriesFixingResidue k κ ι₀.fieldRange)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) : S.res σ (residueAt ω x.1) = residueAt ω (σ • x).1 := by
  set Q := (Quotient.out x.1).1
  have hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := (Quotient.out x.1).2
  have hQω : ‖Q ω‖ ≤ 1 := by rw [hQ ω]; exact hω
  have e : x.1 = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ (normAbsoluteValue K)) ⟨Q, hQ⟩ := (Quotient.out_eq x.1).symm
  have hgQ : (((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
    fun f => (Desingularization.AbsorbingWords.isometricAut.norm_apply _ (Q f)).trans (hQ f)
  have e2 : (σ • x).1 = Quotient.mk (Desingularization.AbsorbingWords.sameGradedSetoid k κ (normAbsoluteValue K))
      ⟨(((σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q, hgQ⟩ := by
    rw [GradedClassOver.coe_smul]
    conv_lhs => rw [e]
    rfl
  rw [e2, residueAt_mk hω _ hgQ]
  unfold residueAt
  rw [hC.2.2.2.1 σ _ hQω]
  rfl

theorem normAbsoluteValue_le_one_of_forall_aeval_eq_one {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1) : normAbsoluteValue K ω ≤ 1 := by
  have := hT X X_ne_zero
  rw [aeval_X] at this
  exact this.le

noncomputable def polynomialEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) : k[X] →+* S.L x :=
  (eval₂RingHom (algebraMap k κ) (residueAt ω x.1)).codRestrict (S.L x).toSubfield fun p => by
    change eval₂ (algebraMap k κ) (residueAt ω x.1) p ∈ S.L x
    induction p using Polynomial.induction_on with
    | C a =>
      rw [eval₂_C]
      have : algebraMap k κ a = algebraMap ι₀.fieldRange κ (algebraMap k ι₀.fieldRange a) := rfl
      rw [this]; exact (S.L x).algebraMap_mem _
    | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
    | monomial m a _ =>
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      have : algebraMap k κ a = algebraMap ι₀.fieldRange κ (algebraMap k ι₀.fieldRange a) := rfl
      rw [this]
      exact mul_mem ((S.L x).algebraMap_mem _) (pow_mem (residue_mem_defField hC (normAbsoluteValue_le_one_of_forall_aeval_eq_one hT) x) _)

theorem coe_polynomialEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) (p : k[X]) : ((polynomialEmbedding hC hT x p : S.L x) : κ) = aeval (residueAt ω x.1) p := rfl

noncomputable def ratFuncEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) : RatFunc k →+* S.L x :=
  RatFunc.liftRingHom (polynomialEmbedding hC hT x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (by
      rw [injective_iff_map_eq_zero]
      intro p hp
      by_contra hne
      apply aeval_residueAt_ne_zero hT x.1 hne
      have := congrArg (fun z : S.L x => (z : κ)) hp
      simpa [coe_polynomialEmbedding] using this))

theorem coe_ratFuncEmbeddingOfGraded (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (x : GradedClassOver K (normAbsoluteValue K) ι₀) (c : RatFunc k) :
    ((ratFuncEmbedding hC hT x c : S.L x) : κ) = aeval (residueAt ω x.1) c.num / aeval (residueAt ω x.1) c.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom c]
  unfold ratFuncEmbedding
  rw [RatFunc.liftRingHom_apply_div, IntermediateField.coe_div, coe_polynomialEmbedding, coe_polynomialEmbedding]

noncomputable def ratFuncEmbeddingClass (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (y : PointClassOver K (normAbsoluteValue K) ι₀) : RatFunc k →+* S.L (S.xi y) := ratFuncEmbedding hC hT (S.xi y)

theorem ratFuncEmbedding_congr (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (y y' : PointClassOver K (normAbsoluteValue K) ι₀) (c : RatFunc k) (h : S.xi y = S.xi y') :
    ((ratFuncEmbeddingClass hC hT y c : S.L (S.xi y)) : κ) = ratFuncEmbeddingClass hC hT y' c := by
  unfold ratFuncEmbeddingClass
  rw [coe_ratFuncEmbeddingOfGraded, coe_ratFuncEmbeddingOfGraded, h]

theorem residueAut_ratFuncEmbedding (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (σ : isometriesFixingResidue k κ ι₀.fieldRange) (y : PointClassOver K (normAbsoluteValue K) ι₀) (c : RatFunc k) :
    S.res σ ((ratFuncEmbeddingClass hC hT y c : S.L (S.xi y)) : κ) = ratFuncEmbeddingClass hC hT (σ • y) c := by
  unfold ratFuncEmbeddingClass
  rw [coe_ratFuncEmbeddingOfGraded, coe_ratFuncEmbeddingOfGraded, map_div₀, S.xi_smul, ← residueAut_residue_eq hC (normAbsoluteValue_le_one_of_forall_aeval_eq_one hT) σ (S.xi y)]
  congr 1 <;> exact (aeval_algHom_apply ((S.res σ).toAlgHom.restrictScalars k) _ _).symm

theorem norm_le_one_and_coeff_zero_ratFunc (hC : IsAttachedSystem T S) {ω : K} (hT : ∀ p : k[X], p ≠ 0 → normAbsoluteValue K (aeval ω p) = 1)
    (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (c : RatFunc k) :
    ‖P (ratFuncAlgHom hT c)‖ ≤ 1 ∧ (P (ratFuncAlgHom hT c)).coeff 0 = ((ratFuncEmbeddingClass hC hT (pointClass (normAbsoluteValue K) P hP gP) c : S.L _) : κ) := by
  have hω := normAbsoluteValue_le_one_of_forall_aeval_eq_one hT
  have hPω : ‖P ω‖ ≤ 1 := by rw [hP ω]; exact hω
  have e : P (ratFuncAlgHom hT c) = aeval (P ω) c.num / aeval (P ω) c.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    unfold ratFuncAlgHom
    rw [RatFunc.liftAlgHom_apply_div, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
  have hd : ‖aeval (P ω) c.denom‖ = 1 := by
    rw [aeval_algHom_apply, hP]; exact hT _ (RatFunc.denom_ne_zero c)
  have hdiv := norm_div_le_one_and_coeff_zero (norm_aeval_le_one_and_coeff_zero hPω c.num).1 hd
  refine ⟨by rw [e]; exact hdiv.1, ?_⟩
  unfold ratFuncEmbeddingClass
  rw [e, hdiv.2, (norm_aeval_le_one_and_coeff_zero hPω _).2, (norm_aeval_le_one_and_coeff_zero hPω _).2, coe_ratFuncEmbeddingOfGraded, hC.1, residueAt_mk hω P hP]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding

end RationalFunctionEmbedding

section WordAction

open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
universe u

section
variable {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  [Algebra k g] [Algebra g K] [IsScalarTower k g K] {ι₀ : g →ₐ[k] κ} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) I N n}
variable [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : PointClassOver K (normAbsoluteValue K) ι₀, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : PointClassOver K (normAbsoluteValue K) ι₀, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : ExtendsToOpenParameters S R sh u h)
  {e : ℕ} (A : GradedClassOver K (normAbsoluteValue K) ι₀ → Fin e → Fin (M * N) → κ)
  (hα : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → PointClassOver K (normAbsoluteValue K) ι₀ → PointClassOver K (normAbsoluteValue K) ι₀)
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 = ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1)
  (ℓ : Fin e → ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
  (hstep : ∀ j P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
    ((h (pointClass (normAbsoluteValue K) P hP gP) (A (S.xi (pointClass (normAbsoluteValue K) P hP gP)) j) (s.coeff 0)).1
      ⟨pointClass (normAbsoluteValue K) P hP gP, rfl⟩).1 = pointClass (normAbsoluteValue K) ((ℓ j).act P ![s]) hQ gQ)
include hExt hα hΘ hstep

theorem pointClass_foldr_act_eq {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ gQ,
    pointClass (normAbsoluteValue K) ((List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P) hQ gQ =
      Θb (fun i => (s i).coeff 0) (pointClass (normAbsoluteValue K) P hP gP) := by
  -- All letters act in the fiber of the starting class.
  let y₀ := pointClass (normAbsoluteValue K) P hP gP
  let step (j : Fin e) := h y₀ (A (S.xi y₀) j) ((s j).coeff 0)
  have single (j : Fin e) (y : S.Fiber y₀) :
      ((h y.1 (A (S.xi y.1) j) ((s j).coeff 0)).1 ⟨y.1, rfl⟩).1 = ((step j).1 y).1 := by
    rw [show A (S.xi y.1) j = A (S.xi y₀) j from congrArg (fun i => A i j) y.2]
    exact apply_eq_of_index_eq hExt y.2.symm (hα y₀ j) ((s j).coeff 0) y.1 y.2 rfl
  -- Track both the admissible point and its class in a single induction.
  have lift : ∀ l : List (Fin e), ∃ hQ gQ,
      pointClass (normAbsoluteValue K) (l.foldr (fun i Q => (ℓ i).act Q ![s i]) P) hQ gQ =
        (((l.map step).prod).1 ⟨y₀, rfl⟩).1 := by
    intro l
    induction l with
    | nil => exact ⟨hP, gP, rfl⟩
    | cons j l ih =>
      obtain ⟨hQ, gQ, eq⟩ := ih
      obtain ⟨hR, gR, eR⟩ := hstep j _ hQ gQ (s j) (hs j)
      refine ⟨hR, gR, eR.symm.trans ?_⟩
      rw [eq, List.map_cons, List.prod_cons]
      exact single j (((l.map step).prod).1 ⟨y₀, rfl⟩)
  rw [hΘ y₀ (fun i => (s i).coeff 0) ⟨y₀, rfl⟩]
  unfold Desingularization.AbsorbingWords.valueWord
  simp only [zpow_one, List.ofFn_eq_map]
  exact lift (List.finRange e)

variable (Θ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
  (hfold : ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
    Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P)
include hfold

theorem pointClass_act_eq {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ gQ,
    pointClass (normAbsoluteValue K) (Θ.act P s) hQ gQ = Θb (fun i => (s i).coeff 0) (pointClass (normAbsoluteValue K) P hP gP) := by
  rw [hfold P s (isIsometricPoint_of_mem_pointsOver hP) hs]
  exact pointClass_foldr_act_eq hExt A hα Θb hΘ ℓ hstep hP gP s hs

theorem isNear_act_act_add (hadd : ∀ s t y, Θb (s + t) y = Θb s (Θb t y)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (s c : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) : Desingularization.LogResolution.PushedBall.IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c)) := by
  obtain ⟨h1, g1, e1⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP gP s hs
  obtain ⟨h2, g2, e2⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold h1 g1 c hc
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i => norm_add_le_one (hs i) (hc i)
  obtain ⟨h3, g3, e3⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP gP (s + c) hsc
  refine isNear_iff_isNear.2 (isNear_of_pointClass_eq (hP := h2) (hQ := h3) (gP := g2) (gQ := g3) ?_)
  rw [e2, e1, e3, ← hadd]
  congr 1
  funext i
  exact (add_comm ((c i).coeff 0) ((s i).coeff 0)).trans
    (Desingularization.AbsorbingWords.RealHahnSeries.coeff_add (s i) (c i) 0).symm

theorem exists_not_isNear_act (hne : ∀ y, ∃ s, Θb s y ≠ y) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gP : HasResidueMap ι₀ P) : ∃ s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ Desingularization.LogResolution.PushedBall.IsNear P (Θ.act P s) := by
  obtain ⟨sb, hsb⟩ := hne (pointClass (normAbsoluteValue K) P hP gP)
  refine ⟨fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (sb i), fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _, fun hn => hsb ?_⟩
  obtain ⟨h1, g1, e1⟩ :=
    pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP gP _ fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (sb i)
  have e2 : (fun i => (Desingularization.AbsorbingWords.RealHahnSeries.C (sb i)).coeff 0) = sb := funext fun i => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  rw [e2] at e1
  rw [← e1]
  exact (pointClass_eq_of_isNear hP h1 gP g1 (isNear_iff_isNear.1 hn)).symm

theorem isNear_act_of_pointClass_move_commute (hC : IsAttachedSystem T S)
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (t : I) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q)
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {s s' : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1)
    (hcm : Θb (fun i => (s i).coeff 0) (S.mv (t, true) (fun j => (a' j).coeff 0) (pointClass (normAbsoluteValue K) Q hQ gQ)) =
      S.mv (t, true) (fun j => (a' j).coeff 0) (Θb (fun i => (s' i).coeff 0) (pointClass (normAbsoluteValue K) Q hQ gQ)))
    {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : (T t).IsTransformedEmbedding true a' Q Q₁)
    (h2 : (T t).IsTransformedEmbedding true a' (Θ.act Q s') Q₂) : Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1
  have gQ₁ : HasResidueMap ι₀ Q₁ := hasResidueMap_of_isTransformedEmbedding (hlink t) h1 gQ
  obtain ⟨hΘQ, gΘQ, eΘQ⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ gQ s' hs'
  obtain ⟨hΘQ₁, gΘQ₁, eΘQ₁⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ₁ gQ₁ s hs
  have gQ₂ : HasResidueMap ι₀ Q₂ := hasResidueMap_of_isTransformedEmbedding (hlink t) h2 gΘQ
  have m1 := move_pointClass hC hQ gQ gQ₁ h1
  have m2 := move_pointClass hC hΘQ gΘQ gQ₂ h2
  refine isNear_iff_isNear.2 (isNear_of_pointClass_eq (hP := hΘQ₁) (hQ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h2) (gP := gΘQ₁) (gQ := gQ₂) ?_)
  rw [eΘQ₁, ← m1, hcm, ← eΘQ, m2]

theorem isNear_act_of_movePreservesIndex (hC : IsAttachedSystem T S)
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (t : I) (hgt : S.MovePreservesIndex t)
    (hcomm : ∀ i b s y, S.MovePreservesIndex i → S.IsLegal y b →
      Θb s (S.mv (i, true) b y) = S.mv (i, true) b (Θb s y))
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q) {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    {s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ i, ‖s i‖ ≤ 1) {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : (T t).IsTransformedEmbedding true a' Q Q₁)
    (h2 : (T t).IsTransformedEmbedding true a' (Θ.act Q s) Q₂) : Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ s) Q₂ := by
  -- Index-preserving moves give the same commutation square with s' = s.
  exact isNear_act_of_pointClass_move_commute hExt A hα Θb hΘ ℓ hstep Θ hfold hC hlink t hQ gQ
    (s := s) (s' := s) hs hs
    (hcomm t _ _ _ hgt (isLegal_of_isTransformedEmbedding hC hQ gQ h1)) h1 h2

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding

end WordAction

section PointLetters

open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.AdditiveActions Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction
universe u

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {ι₀ : g →ₐ[k] κ}

def HasPointLettersWithGround {I : Type*} {v : AbsoluteValue K ℝ} (v' : Valuation K ℝ≥0) {N n : ℕ} {E : I → Type*}
    [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (i₀ : I)
    (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N n) (M : ℕ)
    (u : ∀ y₀ : PointClassOver K v ι₀, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀)))
    (h : ∀ y₀ : PointClassOver K v ι₀, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀) (ω : K) (γ : Subfield K) : Prop :=
  ∀ α : Fin (M * N) → K, (∀ i, α i ∈ IntermediateField.adjoin k ({ω} : Set K)) →
    (∀ i, v' (α i) ≤ 1) →
    (∀ P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gP : HasResidueMap ι₀ P),
      MvPolynomial.aeval (fun i => (P (α i)).coeff 0) (u (pointClass v P hP gP)) ≠ 0) →
    ∃ ℓ ℓi : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, PreservesResidueClass ℓ ∧ PreservesResidueClass ℓi ∧ IsInversePointMap ℓ ℓi ∧ (ℓ.gr = γ ∧ ℓi.gr = γ) ∧
      (∀ P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
        ((h (pointClass v P hP gP) (fun i => (P (α i)).coeff 0) (s.coeff 0)).1 ⟨pointClass v P hP gP, rfl⟩).1 =
          pointClass v (ℓ.act P ![s]) hQ gQ) ∧
      ∀ f : K, (∀ i, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q',
          (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a') → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ s, (∀ i, ‖s i‖ ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem ratFuncAlgHom_mem_adjoin {K : Type u} [Field K] [Algebra k K] {v : AbsoluteValue K ℝ} {ω : K}
    (hT : ∀ g : Polynomial k, g ≠ 0 → v (Polynomial.aeval ω g) = 1) (c : RatFunc k) :
    ResidueRationalFunction.ratFuncAlgHom hT c ∈ IntermediateField.adjoin k ({ω} : Set K) := by
  have hP : ∀ g : Polynomial k, Polynomial.aeval ω g ∈ IntermediateField.adjoin k ({ω} : Set K) :=
    fun g => by
      have e := Polynomial.aeval_algHom_apply (IntermediateField.adjoin k ({ω} : Set K)).val
        (⟨ω, IntermediateField.mem_adjoin_simple_self k ω⟩ : IntermediateField.adjoin k ({ω} : Set K)) g
      have e2 : ((IntermediateField.adjoin k ({ω} : Set K)).val
        (⟨ω, IntermediateField.mem_adjoin_simple_self k ω⟩ : IntermediateField.adjoin k ({ω} : Set K))) = ω := rfl
      rw [e2] at e
      rw [e]
      exact SetLike.coe_mem _
  have e : ResidueRationalFunction.ratFuncAlgHom hT c = Polynomial.aeval ω c.num / Polynomial.aeval ω c.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    unfold ResidueRationalFunction.ratFuncAlgHom
    rw [RatFunc.liftAlgHom_apply_div]
  rw [e]
  exact div_mem (hP _) (hP _)

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}

theorem isNear_act_of_lipschitz [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
    (hlip : ∀ (θ : ℝ) P Q s s', 0 ≤ θ → θ < 1 → IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P →
      (∀ f, ‖Q f - P f‖ ≤ θ * ‖P f‖) → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖s' i - s i‖ ≤ θ) →
      ∀ f, ‖ℓ.act Q s' f - ℓ.act P s f‖ ≤ θ * ‖P f‖)
    {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {s s' : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hn : Desingularization.LogResolution.PushedBall.IsNear P Q)
    (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i - s i‖ < 1) : Desingularization.LogResolution.PushedBall.IsNear (ℓ.act P s) (ℓ.act Q s') := by
  obtain ⟨θ, hθ, hθf⟩ := hn
  set θs : ℝ := ((Finset.univ.sup fun i => ‖s' i - s i‖₊ : ℝ≥0) : ℝ) with hθsd
  have hθs : θs < 1 := by
    have : (Finset.univ.sup fun i => ‖s' i - s i‖₊) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun i _ => by
        have := hs' i; rw [← coe_nnnorm] at this; exact_mod_cast this
    exact_mod_cast this
  have hle : ∀ i, ‖s' i - s i‖ ≤ θs := fun i => by
    rw [← coe_nnnorm, hθsd, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i => ‖s' i - s i‖₊) (Finset.mem_univ i)
  set θ' := max (max θ θs) 0
  have hθ'1 : θ' < 1 := max_lt (max_lt hθ hθs) one_pos
  refine ⟨θ', hθ'1, fun f => ?_⟩
  have h1 := hlip θ' P Q s s' (le_max_right _ _) hθ'1 (isIsometricPoint_of_mem_pointsOver hP)
    (fun f => (hθf f).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_left _ _)) (norm_nonneg _))) hs
    (fun i => (hle i).trans (le_max_of_le_left (le_max_right _ _))) f
  have h2 : ‖ℓ.act P s f‖ = ‖P f‖ := by rw [act_mem_pointsOver ℓ hP hs f, hP f]
  rw [h2]; exact h1

theorem isNear_comp_iff (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hJ : ∀ z, ‖J z‖ = ‖z‖) {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} :
    Desingularization.LogResolution.PushedBall.IsNear ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) ↔ Desingularization.LogResolution.PushedBall.IsNear P Q := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun f => ?_⟩
    have := h f
    change ‖J (Q f) - J (P f)‖ ≤ θ * ‖J (P f)‖ at this
    rwa [← map_sub, hJ, hJ] at this
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun f => ?_⟩
    change ‖J (Q f) - J (P f)‖ ≤ θ * ‖J (P f)‖
    rw [← map_sub, hJ, hJ]; exact h f

theorem movesTo_comp_isometry {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Φ : AutomorphismFamily κg K a} {b : Bool}
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : Φ.MovesTo b a' Q Q') (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hJ : ∀ z, ‖J z‖ = ‖z‖) :
    Φ.MovesTo b (fun i => J (a' i)) ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q') := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h
  refine ⟨j.trans J, fun z => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · rw [AlgEquiv.trans_apply, hJ, hj1]
  · rw [AlgEquiv.trans_apply, hj2]; rfl
  · rw [AlgEquiv.trans_apply, hj3]
  · rw [AlgEquiv.trans_apply, ← hj4]; rfl

theorem act_comp_eq_comp_act_symm {e : ℕ} (Θ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
    (hEq : ∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) → ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P →
      (∀ i, ‖s i‖ ≤ 1) → Θ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
        (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P s))
    (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hJ : ∀ z, ‖J z‖ = ‖z‖) (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hP₀ : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P₀) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1) :
    Θ.act ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P₀) s =
      (J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P₀ fun i => J.symm (s i)) := by
  have hs' : ∀ i, ‖J.symm (s i)‖ ≤ 1 := fun i => by rw [← hJ, J.apply_symm_apply]; exact hs i
  have := hEq J hJ P₀ (fun i => J.symm (s i)) hP₀ hs'
  simpa only [AlgEquiv.apply_symm_apply] using this

theorem norm_algEquiv_symm_apply (J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hJ : ∀ z, ‖J z‖ = ‖z‖) (z : Desingularization.AbsorbingWords.RealHahnSeries κ) : ‖J.symm z‖ = ‖z‖ := by
  rw [← hJ, J.apply_symm_apply]

theorem preservesResidueClass_of_isInversePointMap [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    {ℓ ℓi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e} (hg : PreservesResidueClass ℓ) (hi : IsInversePointMap ℓ ℓi) : PreservesResidueClass ℓi :=
  fun P s hP hs => by
    have hP' : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (ℓi.act P s) :=
      isIsometricPoint_of_mem_pointsOver (act_mem_pointsOver ℓi (mem_pointsOver_of_isIsometricPoint hP) hs)
    have := hg _ s hP' hs
    rw [(hi P s hP hs).2] at this
    exact this.symm

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding

end PointLetters

open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.AbsorbingWords.NormalizedCharacterSystem Desingularization.LogResolution.AdditiveActions Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueRationalFunction
universe u

theorem exists_inverse_letter_pair_of_isAttachedSystem (hCommutingAction : ExistsAdditiveActionCommutingWithMoves.{u, u, 0}) (hL : LettersEquivariantLipschitzComposable.{u})
    {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP k p]
    [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hBig : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hsmK : IsSmall K)
    {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1)
    {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a) (hGrp : ∀ t, (FF t).HasGroupLaw) (t₀ : Fin n) (j₀ : Fin N)
    (sd : EntireAdditiveFamilyData (FF t₀) j₀) (ω : K)
    (hωT : ∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1)
    [Algebra k κg] [Algebra κg K] [IsScalarTower k κg K] {ι₀ : κg →ₐ[k] κ}
    (gK : HasResidueMap ι₀ (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) (hγ : IsFFiniteSubfield (groundComapSubfield κg K))
    (hγ1 : ∀ c ∈ groundComapSubfield κg K, Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K c ≤ 1)
    (hroom : max (Cardinal.mk K) Cardinal.aleph0 < Cardinal.mk κ)
    {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] (T : Fin n → Desingularization.AbsorbingWords.GaussFamily k E (normAbsoluteValue K) N)
    (hTA : ∀ t {b a' Q Q'}, (T t).IsTransformedEmbedding b a' Q Q' → (FF t).MovesTo b a' Q Q')
    (hAT : ∀ t {b a' Q Q'}, (FF t).MovesTo b a' Q Q' → (T t).IsTransformedEmbedding b a' Q Q')
    (hχT : ∀ f : K, ∀ t, (FF t).IsSemiInvariant (f : Desingularization.AbsorbingWords.RealHahnSeries κ) → ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K),
      ∀ a' Q', (T t).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a')
    (hΦT : ∀ f : K, (FF t₀).g f = f → (T t₀).Φ ((T t₀).ι f) = (T t₀).ι f)
    (hlink : ∀ t (c : κg), ‖(T t).Φ ((T t).ι (algebraMap κg K c)) - (T t).ι (algebraMap κg K c)‖ < 1)
    {nS : ℕ} (S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) (Fin n) N nS)
    (hC : IsAttachedSystem T S) (hNil : S.ConnectedNilpotent)
    (hX : ∀ (R : S.AdditiveFamily t₀ j₀) (M : ℕ) (sh : List (((Fin n × Bool) × Fin M) ⊕ Bool)), IsBalancedWord sh →
      (∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
        (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
        ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y)) →
      ∃ u h, ExtendsToOpenParameters S R sh u h ∧ HasPointLettersWithGround (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) T t₀ S M u h ω (groundComapSubfield κg K)) :
    ∃ (e : ℕ) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e), 1 ≤ e ∧
      (Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K) ∧
      PreservesResidueClass Θ ∧ PreservesResidueClass Θi ∧ IsInversePointMap Θ Θi ∧
      (∀ (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ z, ‖g z‖ = ‖z‖) →
        ∀ P s, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) →
        Θ.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act P s) ∧
        Θi.act ((g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp P) (fun i => g (s i)) =
          (g : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θi.act P s)) ∧
      (∀ P Q s s', PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → Desingularization.LogResolution.PushedBall.IsNear P Q → (∀ i, ‖s i‖ ≤ 1) →
        (∀ i, ‖s' i - s i‖ < 1) →
        Desingularization.LogResolution.PushedBall.IsNear (Θ.act P s) (Θ.act Q s') ∧ Desingularization.LogResolution.PushedBall.IsNear (Θi.act P s) (Θi.act Q s')) ∧
      (∀ P s c, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖c i‖ ≤ 1) →
        Desingularization.LogResolution.PushedBall.IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c))) ∧
      (∀ P, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → ∃ s, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ Desingularization.LogResolution.PushedBall.IsNear P (Θ.act P s)) ∧
      (∀ t, (FF t).IsResiduallyTrivial → ∀ Q a' s Q₁ Q₂, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) Q → (∀ i, ‖s i‖ ≤ 1) →
        (FF t).MovesTo true a' Q Q₁ → (FF t).MovesTo true a' (Θ.act Q s) Q₂ → Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ s) Q₂) ∧
      (∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f →
        ∀ P s, PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P → (∀ i, ‖s i‖ ≤ 1) → Θ.act P s f = P f ∧ Θi.act P s f = P f) ∧
      ∃ D : ℕ, ∀ t, ∃ ψ : Fin e → Fin e ⊕ Fin e → Polynomial (Desingularization.AbsorbingWords.RealHahnSeries κ),
          (∀ l j i, (ψ l j).coeff i ∈ adjoinTuple K a ∧ ‖(ψ l j).coeff i‖ ≤ 1) ∧
          (∀ l j, (ψ l j).natDegree ≤ D) ∧
          (∀ l j, (ψ l (Sum.inr j)).coeff D = if l = j then 1 else 0) ∧
          ‖(Matrix.of fun l j => (ψ l (Sum.inl j)).coeff D).det‖ = 1 ∧
          ∀ z : Fin e ⊕ Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖z i‖ ≤ 1) → (∀ l, ‖Desingularization.AbsorbingWords.characterEval p (ψ l) z‖ < 1) →
            ∀ Q₁ Q₂, (FF t).MovesTo true a K.val Q₁ →
              (FF t).MovesTo true a (Θ.act K.val fun j => z (Sum.inr j)) Q₂ →
              Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ fun j => z (Sum.inl j)) Q₂ := by
  haveI : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have hT' : ∀ g : Polynomial k, g ≠ 0 → normAbsoluteValue K (Polynomial.aeval ω g) = 1 :=
    fun g hg => by rw [normAbsoluteValue_apply]; exact hωT g hg
  have htrK : ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∃ g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ f : K, (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) f = Q f :=
    fun Q hQ => exists_isometricAut_eq_of_mem_pointsOver hBig hsmK Q hQ
  have hGrpS : ∀ t, S.MovesCompose t := fun t => movesCompose_of_hasGroupLaw hC t (FF t) (hGrp t) (hTA t) (fun Q hQ _ => htrK Q hQ)
  have hact : ∀ {b a' Q Q'}, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → (T t₀).IsTransformedEmbedding b a' Q Q' →
      Q' = (if b then sd.ℓ else sd.ℓi).act Q ![a' j₀] :=
    fun hQ h => sd.act_eq _ _ _ _ (preservesValuation_of_mem_pointsOver hQ) (hTA t₀ h)
  have hgrT := movePreservesIndex_of_preservesResidueClass hC t₀ j₀ sd.ℓ sd.ℓi hact sd.gr
  have hinf := not_isRkFinite_matroid_fieldRange_of_max_mk_lt (K := K) ι₀ hroom
  obtain ⟨R⟩ := nonemptyAdditiveFamilyOfResiduallyTrivial ι₀.fieldRange κ _ _ _ (Fin n) N nS S hinf t₀ j₀ hgrT
    (move_move_eq_move_of_eq_add hC t₀ j₀ sd.ℓ sd.ℓi hact sd.add) (exists_isLegal_move_ne_of_not_isNear hC t₀ j₀ sd.ℓ sd.ℓi hact hG gK sd.ne)
  haveI : Nonempty (PointClassOver K (normAbsoluteValue K) ι₀) := ⟨pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK⟩
  obtain ⟨M, sh, u, h, hExt, e, α, Θb, hX', he1, hα, hΘ, hadd, hne, hcomm, hψ⟩ :=
    hCommutingAction ι₀.fieldRange κ _ _ _ (Fin n) p N nS S (RatFunc k) (fun y => ratFuncEmbeddingClass hC hT' y)
      (fun y y' c hyy => ratFuncEmbedding_congr hC hT' y y' c hyy) (fun σ y c => residueAut_ratFuncEmbedding hC hT' σ y c)
      hinf hGrpS hNil t₀ j₀ R
      (fun M sh u h => HasPointLettersWithGround (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) T t₀ S M u h ω (groundComapSubfield κg K))
      (fun M sh hBal hgen => hX R M sh hBal hgen)
  set A : GradedClassOver K (normAbsoluteValue K) ι₀ → Fin e → Fin (M * N) → κ :=
    fun ξ j i => ((ratFuncEmbedding hC hT' ξ (α j i) : S.L ξ) : κ) with hAdef
  have hres : ∀ j P (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P),
      (fun i => (P (ratFuncAlgHom hT' (α j i))).coeff 0) = A (S.xi (pointClass (normAbsoluteValue K) P hP gP)) j :=
    fun j P hP gP => funext fun i => (norm_le_one_and_coeff_zero_ratFunc hC hT' P hP gP (α j i)).2
  have hαW : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0 := fun y₀ j => hα y₀ j
  have hΘW : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 =
      ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1 := fun y₀ s y => hΘ y₀ s y
  have hXj : ∀ j, _ := fun j => hX' (fun i => ratFuncAlgHom hT' (α j i)) (fun i => ratFuncAlgHom_mem_adjoin hT' (α j i))
    (fun i => by
      have h1 : ((Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K (ratFuncAlgHom hT' (α j i)) : ℝ≥0) : ℝ) ≤ 1 :=
        (norm_le_one_and_coeff_zero_ratFunc hC hT' K.val val_mem_pointsOver gK (α j i)).1
      exact_mod_cast h1)
    (fun P hP gP => by rw [hres j P hP gP]; exact hα (pointClass (normAbsoluteValue K) P hP gP) j)
  choose ℓ ℓi hgl hgli hinvl hgrl hstep0 hsemi using hXj
  have hstep : ∀ j P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
      ((h (pointClass (normAbsoluteValue K) P hP gP) (A (S.xi (pointClass (normAbsoluteValue K) P hP gP)) j) (s.coeff 0)).1
        ⟨pointClass (normAbsoluteValue K) P hP gP, rfl⟩).1 = pointClass (normAbsoluteValue K) ((ℓ j).act P ![s]) hQ gQ := fun j P hP gP s hs => by
    have := hstep0 j P hP gP s hs
    rw [hres j P hP gP] at this
    exact this
  obtain ⟨hEL, hcompL⟩ := hL k K κ (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K)
  obtain ⟨Θ, Θi, hgΘ, hgΘi, hinvΘ, hgrΘ, hgrΘi, hfoldΘ⟩ :=
    hcompL (groundComapSubfield κg K) hγ hγ1 e ℓ ℓi hgrl (fun i => ⟨hgl i, hgli i, hinvl i⟩)
  have hfold : ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P :=
    fun P s hP hs => (hfoldΘ P s hP hs).1
  have hEq := (hEL e Θ).1
  have hconj : ∀ P, P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) → ∃ J : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖J z‖ = ‖z‖) ∧
      (J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) = P := fun P hP => by
    obtain ⟨j, hj⟩ := htrK P hP
    exact ⟨j, fun z => Desingularization.AbsorbingWords.isometricAut.norm_apply j z, AlgHom.ext hj⟩
  have hK0 : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) := isIsometricPoint_of_mem_pointsOver val_mem_pointsOver
  refine ⟨e, Θ, Θi, he1, ⟨hgrΘ, hgrΘi⟩, hgΘ, hgΘi, hinvΘ, fun g hg P s hP hs =>
    ⟨(hEL e Θ).1 g hg P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs,
      (hEL e Θi).1 g hg P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs⟩,
    fun P Q s s' hP hn hs hs' => ⟨isNear_act_of_lipschitz Θ (hEL e Θ).2 (mem_pointsOver_of_preservesValuation hP) hn hs hs',
      isNear_act_of_lipschitz Θi (hEL e Θi).2 (mem_pointsOver_of_preservesValuation hP) hn hs hs'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro P s c hP hs hc
    obtain ⟨J, hJ, rfl⟩ := hconj P (mem_pointsOver_of_preservesValuation hP)
    have hs0 : ∀ i, ‖J.symm (s i)‖ ≤ 1 := fun i => by rw [norm_algEquiv_symm_apply J hJ]; exact hs i
    have hc0 : ∀ i, ‖J.symm (c i)‖ ≤ 1 := fun i => by rw [norm_algEquiv_symm_apply J hJ]; exact hc i
    have key := isNear_act_act_add hExt A hαW Θb hΘW ℓ hstep Θ hfold hadd val_mem_pointsOver gK
      (fun i => J.symm (s i)) (fun i => J.symm (c i)) hs0 hc0
    rw [← isNear_comp_iff J hJ] at key
    rw [act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 s hs, act_comp_eq_comp_act_symm Θ hEq J hJ _ (isIsometricPoint_of_mem_pointsOver (act_mem_pointsOver Θ val_mem_pointsOver hs0)) c hc,
      act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 (s + c) (fun i => norm_add_le_one (hs i) (hc i))]
    have e2 : (fun i => J.symm ((s + c) i)) = (fun i => J.symm (s i)) + (fun i => J.symm (c i)) :=
      funext fun i => by simp only [Pi.add_apply, map_add]
    rw [e2]
    exact key
  · intro P hP
    obtain ⟨J, hJ, rfl⟩ := hconj P (mem_pointsOver_of_preservesValuation hP)
    obtain ⟨s₀, hs₀, hn₀⟩ := exists_not_isNear_act hExt A hαW Θb hΘW ℓ hstep Θ hfold hne val_mem_pointsOver gK
    refine ⟨fun i => J (s₀ i), fun i => by rw [hJ]; exact hs₀ i, fun hn => hn₀ ?_⟩
    rw [act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 _ (fun i => by rw [hJ]; exact hs₀ i)] at hn
    simp only [AlgEquiv.symm_apply_apply] at hn
    exact (isNear_comp_iff J hJ).1 hn
  · intro t hgt Q a' s Q₁ Q₂ hQ hs h1 h2
    obtain ⟨J, hJ, rfl⟩ := hconj Q (mem_pointsOver_of_preservesValuation hQ)
    have hQ₁ : Q₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding (hAT t h1)
    obtain ⟨J₁, hJ₁, hJ₁e⟩ := hconj Q₁ hQ₁
    have hJs : (J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)) =
        K.val := AlgHom.ext fun f => J.symm_apply_apply _
    have hs0 : ∀ i, ‖J.symm (s i)‖ ≤ 1 := fun i => by rw [norm_algEquiv_symm_apply J hJ]; exact hs i
    have h1' := movesTo_comp_isometry h1 J.symm (norm_algEquiv_symm_apply J hJ)
    have h2' := movesTo_comp_isometry h2 J.symm (norm_algEquiv_symm_apply J hJ)
    rw [hJs] at h1'
    rw [act_comp_eq_comp_act_symm Θ hEq J hJ _ hK0 s hs] at h2'
    have hJs2 : (J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp ((J : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp
        (Θ.act (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) fun i => J.symm (s i))) =
        Θ.act (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) fun i => J.symm (s i) := AlgHom.ext fun f => J.symm_apply_apply _
    rw [hJs2] at h2'
    have key := isNear_act_of_movePreservesIndex hExt A hαW Θb hΘW ℓ hstep Θ hfold hC hlink t
      (movePreservesIndex_of_isResiduallyTrivial hC t (FF t) hgt (hTA t)) hcomm val_mem_pointsOver gK hs0 (hAT t h1') (hAT t h2')
    have hQ₁' : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) ((J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q₁) :=
      isIsometricPoint_of_mem_pointsOver fun f => by
        change ‖J.symm (Q₁ f)‖ = _
        rw [norm_algEquiv_symm_apply J hJ]; exact hQ₁ f
    have e3 : Θ.act ((J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q₁) (fun i => J.symm (s i)) =
        (J.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp (Θ.act Q₁ s) := hEq J.symm (norm_algEquiv_symm_apply J hJ) Q₁ s
          (isIsometricPoint_of_mem_pointsOver hQ₁) hs
    rw [e3] at key
    exact (isNear_comp_iff J.symm (norm_algEquiv_symm_apply J hJ)).1 key
  · intro f hsm hfix P s hP hs
    have hχ : ∀ t, ∃ χ : (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K), ∀ a' Q',
        (T t).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ a' := fun t => hχT f t (hsm t)
    have hΦ := hΦT f hfix
    refine ⟨?_, ?_⟩
    · rw [hfold P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs]
      exact foldr_act_apply_eq ℓ s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').1) _
        (mem_pointsOver_of_preservesValuation hP)
    · rw [(hfoldΘ P s (isIsometricPoint_of_mem_pointsOver (mem_pointsOver_of_preservesValuation hP)) hs).2]
      exact foldl_act_apply_eq ℓi s hs f (fun j P' hP' s' hs' => (hsemi j f hχ hΦ P' hP' s' hs').2) _
        (mem_pointsOver_of_preservesValuation hP)
  · have hLeg : S.IsLegal (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) (fun j => (a j).coeff 0) :=
      isLegal_of_isGaussPoint hC val_mem_pointsOver gK (isGaussPoint_of_isGaussTuple hG)
    choose ψb Dv a₁ a₂ Cg hCoef hu1 hu2 hdeg hlead hconn hzC hcC using
      fun t => hψ t (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) _ hLeg
    refine ⟨Finset.univ.sup fun t => Finset.univ.sup (Dv t), fun t => ?_⟩
    have hD : ∀ l, Dv t l ≤ Finset.univ.sup fun t => Finset.univ.sup (Dv t) := fun l =>
      (Finset.le_sup (f := Dv t) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun t => Finset.univ.sup (Dv t)) (Finset.mem_univ t))
    have hk₁ : ∀ c : ι₀.fieldRange, algebraMap ι₀.fieldRange κ c ∈ (residueFieldOfAdjoin K a).toSubfield := fun c =>
      residueIntermediateField_le_residueFieldOfAdjoin a (defField_index_pointClass_subset_residueField hC K.val val_mem_pointsOver gK ((S.L _).algebraMap_mem c))
    have hle : (S.L (S.xi (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK)) ⊔
        IntermediateField.adjoin ι₀.fieldRange (range fun j => (a j).coeff 0) :
          IntermediateField ι₀.fieldRange κ) ≤ (residueFieldOfAdjoin K a).toSubfield.toIntermediateField hk₁ :=
      sup_le (fun x hx => by
          have h1 : x ∈ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Set κ) := defField_index_pointClass_subset_residueField hC K.val val_mem_pointsOver gK hx
          have h2 : x ∈ residueFieldOfAdjoin K a := residueIntermediateField_le_residueFieldOfAdjoin a h1
          exact h2)
        (IntermediateField.adjoin_le_iff.2 (by
          rintro _ ⟨i, rfl⟩
          have h3 : (a i).coeff 0 ∈ residueFieldOfAdjoin K a := coeff_zero_mem_residueFieldOfAdjoin (K := K) (isGaussPoint_of_isGaussTuple hG).1 i
          exact h3))
    obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := exists_lift_of_coeffsMem p
      ((S.L (S.xi (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK)) ⊔
        IntermediateField.adjoin ι₀.fieldRange (range fun j => (a j).coeff 0)).restrictScalars k)
      (fun x hx => hle hx) (ψb t) (Dv t) (a₁ t) (a₂ t) (hCoef t) (hu1 t) (hu2 t) (hdeg t) (hlead t) _ hD
    refine ⟨ψ, hψ1, hψ2, hψ3, hψ4, fun z hz hlt Q₁ Q₂ h1 h2 => ?_⟩
    have hmem := (hzC t _).1 (hψ5 z hz hlt)
    have hcm := hcC t _ (pointClass (normAbsoluteValue K) K.val val_mem_pointsOver gK) hmem rfl
    exact isNear_act_of_pointClass_move_commute hExt A hαW Θb hΘW ℓ hstep Θ hfold hC hlink t val_mem_pointsOver gK
      (s := fun j => z (Sum.inl j)) (s' := fun j => z (Sum.inr j)) (fun j => hz _) (fun j => hz _)
      hcm (hAT t h1) (hAT t h2)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
