module

public import Desingularization.LogResolution.PushedValuations.GenericParamGaussPoint
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleExtensionBounds

@[expose] public section

section ScaledCoeffTables

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
variable {κg : Subfield Ω}

theorem norm_additiveSystemEval_le_one (p D : ℕ) {e : ℕ} (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ 1) (l : Fin e) : ‖additiveSystemEval p D A x l‖ ≤ 1 :=
  norm_sum_le_of_forall_le _ _ zero_le_one fun j _ => norm_sum_le_of_forall_le _ _ zero_le_one fun i _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hA l j i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hx j))

theorem norm_le_one_of_additiveSystemEval_add_eq_zero (p D : ℕ) (hp : 2 ≤ p) {e : ℕ} (A B : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hB : ∀ l j i, ‖B l j i‖ ≤ 1) (hdet : ‖(Matrix.of fun l j => B l j D).det‖ = 1) (x y : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ 1) (h0 : ∀ l, additiveSystemEval p D A x l + additiveSystemEval p D B y l = 0) : ∀ j, ‖y j‖ ≤ 1 := by
  intro j
  by_contra h
  push Not at h
  have hq : p ^ D ≠ 0 := pow_ne_zero _ (by omega)
  have := norm_lt_of_additiveSystemEval_lt p D hp B hB hdet h y (fun l => by
    have e1 : additiveSystemEval p D B y l = -additiveSystemEval p D A x l := eq_neg_of_add_eq_zero_right (h0 l)
    rw [e1, norm_neg]
    exact lt_of_le_of_lt (norm_additiveSystemEval_le_one p D A hA x hx l) (one_lt_pow₀ h hq)) j
  exact lt_irrefl _ this

end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

noncomputable def leadingCoeffMatrix (X : ChartTower p K a FF ℓA) (t : Fin n) : Matrix (Fin X.e) (Fin X.e) Ω :=
  Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D

theorem norm_coeff_additiveSystem_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    ‖(X.ψ t l j).coeff i‖ ≤ 1 := Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK _ (X.ψ_mem t l j i).1

theorem coeff_additiveSystem_mem_adjoinedField (Z : GaussExtension Y) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ FamilyEquivariance.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ FamilyEquivariance.adjoinedField Z) (mem_adjoinTuple_of_mem_centerSubalgebraAdjoin X.C₂ _ (X.ψ_mem t l j i).1)

noncomputable def scaledSourceCoeffTable (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => sourceCoeffTable X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

noncomputable def scaledTargetCoeffTable (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => targetCoeffTable X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

theorem norm_gaussVariable_lt_one : ‖Y.u‖ < 1 := by
  rw [norm_gaussVariable]; exact_mod_cast Y.ru_lt

theorem norm_scaledSourceCoeffTable_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖scaledSourceCoeffTable X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold scaledSourceCoeffTable sourceCoeffTable
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) norm_gaussVariable_lt_one.le)

theorem norm_scaledTargetCoeffTable_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖scaledTargetCoeffTable X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold scaledTargetCoeffTable targetCoeffTable
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) norm_gaussVariable_lt_one.le)

theorem scaledSourceCoeffTable_leading (t : Fin n) : (Matrix.of fun l j => scaledSourceCoeffTable X Y t l j X.D) = leadingCoeffMatrix X t := by
  ext l j; simp [scaledSourceCoeffTable, sourceCoeffTable, leadingCoeffMatrix]

theorem scaledTargetCoeffTable_leading (t : Fin n) : (Matrix.of fun l j => scaledTargetCoeffTable X Y t l j X.D) = 1 := by
  ext l j; simp [scaledTargetCoeffTable, targetCoeffTable, (X.ψ_lead t).1 l j, Matrix.one_apply]

theorem norm_det_leadingCoeffMatrix (t : Fin n) : ‖(leadingCoeffMatrix X t).det‖ = 1 := (X.ψ_lead t).2

theorem additiveSystemEval_scaled_eq_zero (hp : 0 < p) (t : Fin n) (s τ : Fin X.e → Ω) (hsys : ∀ l, additiveSystemValue p (X.ψ t l) id s τ = 0) :
    ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) (fun j => s j * Y.u) l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) (fun j => τ j * Y.u) l = 0 := by
  intro l
  have h := congrArg (fun z => Y.u ^ p ^ X.D * z) (hsys l)
  rw [additiveSystemValue_eq_add_additiveSystemEval (X := X) t id rfl s τ l, mul_add, pow_mul_additiveSystemEval p X.D hp, pow_mul_additiveSystemEval p X.D hp, mul_zero] at h
  exact h

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end ScaledCoeffTables

section LeadingCoeffMatrixDet

open IntermediateField MvPolynomial
open scoped NNReal Matrix
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem exists_frobenius_relation_of_additiveSystemEval (hp : 1 < p) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (σ θ : Fin X.e → Ω)
    (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0) (hσ : ∀ j, ‖σ j‖ ≤ 1)
    (hθ : ∀ j, ‖θ j‖ ≤ 1) : ∃ ε : Fin X.e → Ω, (∀ l, ‖ε l‖ < 1) ∧
      ∀ l, θ l ^ p ^ X.D = ∑ j, (-leadingCoeffMatrix X t) l j * σ j ^ p ^ X.D + ε l := by
  classical
  refine ⟨fun l => -((∑ j, ∑ i ∈ Finset.range X.D, scaledSourceCoeffTable X Y t l j i * σ j ^ p ^ i) +
    ∑ j, ∑ i ∈ Finset.range X.D, scaledTargetCoeffTable X Y t l j i * θ j ^ p ^ i), fun l => ?_, fun l => ?_⟩
  · rw [norm_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (norm_sum_lowerDegree_lt_one p X.D hp (sourceCoeffTable X t id) (fun l j i => norm_coeff_additiveSystem_le_one hGK t l _ i) Y.u norm_gaussVariable_lt_one σ hσ l)
        (norm_sum_lowerDegree_lt_one p X.D hp (targetCoeffTable X t id) (fun l j i => norm_coeff_additiveSystem_le_one hGK t l _ i) Y.u norm_gaussVariable_lt_one θ hθ l))
  · have h := h0 l
    rw [additiveSystemEval_eq_leading_add_lower, additiveSystemEval_eq_leading_add_lower] at h
    have hA : ∀ j, scaledSourceCoeffTable X Y t l j X.D = leadingCoeffMatrix X t l j := fun j => by simp [scaledSourceCoeffTable, sourceCoeffTable, leadingCoeffMatrix]
    have hB : ∀ j, scaledTargetCoeffTable X Y t l j X.D = if l = j then 1 else 0 := fun j => by
      simp [scaledTargetCoeffTable, targetCoeffTable, (X.ψ_lead t).1 l j]
    simp only [hA, hB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination h

theorem isUnit_det_leadingCoeffMatrix (t : Fin n) : IsUnit (leadingCoeffMatrix X t).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := norm_det_leadingCoeffMatrix (X := X) t
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem leadingCoeffMatrix_entries_mem_and_norm_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n) :
    ∀ i j, leadingCoeffMatrix X t i j ∈ (FamilyEquivariance.adjoinedField Z).toSubfield ∧ ‖leadingCoeffMatrix X t i j‖ ≤ 1 := fun i j =>
  ⟨coeff_additiveSystem_mem_adjoinedField Z t i _ _, norm_coeff_additiveSystem_le_one hGK t i _ _⟩

theorem isGaussPointRadiusOne_target_of_source [hp : Fact p.Prime] [CharP Ω p] (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) σ) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) θ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_entries_mem_and_norm_le_one hGK Z t
  have hMi := inv_entries_mem_and_norm_le_one _ _ hM (norm_det_leadingCoeffMatrix t)
  exact isGaussPointRadiusOne_of_frobenius_relation (p := p) X.D (FamilyEquivariance.adjoinedField Z).toSubfield (-leadingCoeffMatrix X t) (-(leadingCoeffMatrix X t)⁻¹)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_det_leadingCoeffMatrix t)]) σ θ ε hσ hε hrel hG

theorem isGaussPointRadiusOne_source_of_target [hp : Fact p.Prime] [CharP Ω p] (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) (t : Fin n)
    (σ θ : Fin X.e → Ω) (h0 : ∀ l, additiveSystemEval p X.D (scaledSourceCoeffTable X Y t) σ l + additiveSystemEval p X.D (scaledTargetCoeffTable X Y t) θ l = 0)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (hθ : ∀ j, ‖θ j‖ ≤ 1) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) θ) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) σ := by
  obtain ⟨ε, hε, hrel⟩ := exists_frobenius_relation_of_additiveSystemEval hp.out.one_lt hGK t σ θ h0 hσ hθ
  have hM := leadingCoeffMatrix_entries_mem_and_norm_le_one hGK Z t
  have hMi := inv_entries_mem_and_norm_le_one _ _ hM (norm_det_leadingCoeffMatrix t)
  set M := leadingCoeffMatrix X t
  have hw : (fun l => θ l ^ p ^ X.D) = (-M) *ᵥ (fun j => σ j ^ p ^ X.D) + ε := funext fun l => by
    rw [hrel l]; simp [Matrix.mulVec, dotProduct]
  have hv : (fun j => σ j ^ p ^ X.D) = (-M⁻¹) *ᵥ (fun l => θ l ^ p ^ X.D) + M⁻¹ *ᵥ ε := by
    rw [hw, Matrix.mulVec_add, Matrix.mulVec_mulVec, neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t),
      Matrix.one_mulVec, Matrix.neg_mulVec]
    abel
  refine isGaussPointRadiusOne_of_frobenius_relation (p := p) X.D (FamilyEquivariance.adjoinedField Z).toSubfield (-M⁻¹) (-M)
    (fun i j => ⟨neg_mem (hMi i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hMi i j).2⟩)
    (fun i j => ⟨neg_mem (hM i j).1, by rw [Matrix.neg_apply, norm_neg]; exact (hM i j).2⟩)
    (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_det_leadingCoeffMatrix t)]) θ σ (M⁻¹ *ᵥ ε) hθ (fun l => ?_)
    (fun l => ?_) hG
  · show ‖∑ j, M⁻¹ l j * ε j‖ < 1
    exact norm_sum_lt_of_forall_lt _ _ zero_lt_one fun j _ => by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hMi l j).2) (hε j)
  · have := congrFun hv l
    simp only [Pi.add_apply] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

end LeadingCoeffMatrixDet

section SolutionsPreserveGeneric

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
open Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

theorem solutionsPreserveGeneric : SolutionsPreserveGeneric (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t _ht g hG s τ hsys
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)),
      (FF t).apply_param_eq]
  have hiS : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hi, AlgEquiv.apply_symm_apply]
  have hself : ∀ f ∈ K, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf =>
    mem_henselizationOver ((le_sup_left : K ≤ adjoinTuple K a) hf)
  have hKg : ∀ f ∈ K, g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [hg f ((le_sup_left : K ≤ adjoinTuple K a) hf)]
    exact toAlgEquiv_mem_henselizationOver (FF t) (hself f hf)
  have hKgs : ∀ f ∈ K, g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [symm_eq_automorphismFamily_symm (FF t) g hi hg f hf]
    exact symm_toAlgEquiv_mem_henselizationOver (FF t) (hself f hf)
  have gsa : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).2 (ga i).symm
  have gsu : g.symm Y.u = Y.u := (AlgEquiv.symm_apply_eq _).2 hu.symm
  have gsb : ∀ i, g.symm (Z.b i) = Z.b i := fun i => (AlgEquiv.symm_apply_eq _).2 (hb i).symm
  have clg := map_mem_closure_adjoinedField Z g hKg ga hu hb
  have clgs := map_mem_closure_adjoinedField Z g.symm hKgs gsa gsu gsb
  have h0 : (0 : Ω) ∈ (FamilyEquivariance.adjoinedField Z : Set Ω) := (FamilyEquivariance.adjoinedField Z).zero_mem
  have hsys' := additiveSystemEval_scaled_eq_zero (X := X) (Y := Y) hp.pos t s τ hsys
  have eσ : ∀ i, g.symm (s i) * Y.u = g.symm (s i * Y.u) := fun i => by rw [map_mul, gsu]
  constructor
  · intro hgs
    have h1 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      have := isGenericParam_map_aut Z g.symm hiS _ s hgs
      rwa [mapByAut_symm_mapByAut] at this
    obtain ⟨hG1, hb1⟩ := isGaussPointRadiusOne_of_isGenericParam Z _ h1
    have hσ : ∀ i, ‖s i * Y.u‖ ≤ 1 := fun i => by
      have := hb1 i
      rwa [eσ, hiS] at this
    have hG1' : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => g.symm (s i * Y.u)) := by
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e] at hG1
      exact hG1
    have hG2 : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => s i * Y.u) := by
      have := isGaussPointRadiusOne_map_isometry h0 (fun i => by rw [hiS]; exact hσ i) hG1' g hi clgs
      simpa using this
    have hθ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledSourceCoeffTable X Y t) (scaledTargetCoeffTable X Y t) (norm_scaledSourceCoeffTable_le_one hGK t) (norm_scaledTargetCoeffTable_le_one hGK t)
      (by rw [scaledTargetCoeffTable_leading, Matrix.det_one, norm_one]) _ _ hσ hsys'
    exact isGenericParam_of_isGaussPointRadiusOne Z τ (isGaussPointRadiusOne_target_of_source hGK Z t _ _ hsys' hσ hθ hG2) hθ
  · intro hτ
    obtain ⟨hG1, hθ⟩ := isGaussPointRadiusOne_of_isGenericParam Z τ hτ
    have hσ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledTargetCoeffTable X Y t) (scaledSourceCoeffTable X Y t) (norm_scaledTargetCoeffTable_le_one hGK t) (norm_scaledSourceCoeffTable_le_one hGK t)
      (by rw [scaledSourceCoeffTable_leading]; exact norm_det_leadingCoeffMatrix t) _ _ hθ (fun l => by rw [add_comm]; exact hsys' l)
    have hG2 := isGaussPointRadiusOne_source_of_target hGK Z t _ _ hsys' hσ hθ hG1
    have hG3 := isGaussPointRadiusOne_map_isometry h0 hσ hG2 g.symm hiS (fun z hz ε hε => by simpa using clg z hz ε hε)
    have h4 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      refine isGenericParam_of_isGaussPointRadiusOne Z _ ?_ (fun i => by rw [eσ, hiS]; exact hσ i)
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e]
      exact hG3
    have := isGenericParam_map_aut Z g hi _ _ h4
    have e : (fun i => g (g.symm (s i))) = s := funext fun i => by simp
    rwa [e] at this

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems

end SolutionsPreserveGeneric
