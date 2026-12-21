module

public import Desingularization.LogResolution.StableChartRefinement.LevelSetOfChartBall

@[expose] public section

section CoefficientBoundsOnClosure

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace ChartDynamics.GaussStableDynamics.ValueField
noncomputable section

section
variable {Ω : Type u} [NormedField Ω]

theorem norm_coeff_le_norm_eval_of_mem_closure {e : ℕ} (R0 : Subring Ω) (x : Fin e → Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (p : MvPolynomial (Fin e) Ω) (hp : ∀ d, p.coeff d ∈ Subfield.closure (R0 : Set Ω)) (d : Fin e →₀ ℕ) :
    ‖p.coeff d‖ ≤ ‖eval x p‖ := by
  classical
  have hz : ∀ d, ∃ z ∈ R0, z ≠ 0 ∧ z * p.coeff d ∈ R0 := by
    intro d
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hp d)
    rw [Subring.closure_eq] at hy hz
    by_cases h0 : z = 0
    · refine ⟨1, R0.one_mem, one_ne_zero, ?_⟩
      rw [← hyz, h0, div_zero, mul_zero]; exact R0.zero_mem
    · refine ⟨z, hz, h0, ?_⟩
      rw [← hyz, mul_div_cancel₀ _ h0]; exact hy
  choose z hzR hz0 hzm using hz
  have hD0 : (∏ d ∈ p.support, z d) ≠ 0 := Finset.prod_ne_zero_iff.2 fun d _ => hz0 d
  have hDm : ∀ d, (∏ d ∈ p.support, z d) * p.coeff d ∈ R0 := by
    intro d
    by_cases hd : d ∈ p.support
    · rw [← Finset.mul_prod_erase _ _ hd, mul_comm (z d), mul_assoc]
      exact R0.mul_mem (R0.prod_mem fun i _ => hzR i) (hzm d)
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero]; exact R0.zero_mem
  have := h (C (∏ d ∈ p.support, z d) * p) (fun d => by rw [coeff_C_mul]; exact hDm d) d
  rw [coeff_C_mul, map_mul, eval_C, norm_mul, norm_mul] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 hD0)

theorem norm_coeff_le_norm_eval_of_mem_range {e : ℕ} {A : Type*} [CommRing A] (φ : A →+* Ω) (x : Fin e → Ω)
    (h : ∀ (q : MvPolynomial (Fin e) A) d, ‖φ (q.coeff d)‖ ≤ ‖eval₂ φ x q‖) :
    ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ φ.range) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖ := by
  intro q hq d
  obtain ⟨q', rfl⟩ : q ∈ Set.range (map φ) := by
    refine mem_range_map_iff_coeffs_subset.2 ?_
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact hq n
  rw [coeff_map, eval_map]; exact h q' d

theorem norm_eq_one_of_norm_coeff_le {e : ℕ} (R0 : Subring Ω) (x : Fin e → Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (hle : ∀ i, ‖x i‖ ≤ 1) (i : Fin e) : ‖x i‖ = 1 := by
  classical
  refine le_antisymm (hle i) ?_
  have := h (X i) (fun d => by
    rw [coeff_X]; split_ifs
    · exact R0.one_mem
    · exact R0.zero_mem) (Finsupp.single i 1)
  rwa [coeff_X, if_pos rfl, eval_X, norm_one] at this
end

end
end ChartDynamics.GaussStableDynamics.ValueField
end Desingularization.LogResolution.PushedBall

end CoefficientBoundsOnClosure

section ValueFieldOfPoint

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics.GaussStableDynamics.ValueField
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isGaussTuple_of_norm_coeff_le {L : IntermediateField k Ω} (σ : L →ₐ[k] Ω) {e : ℕ} (x : Fin e → Ω) (R0 : Subring Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (hle : ∀ i, ‖x i‖ ≤ 1) (hσ : ∀ f : L, σ f ∈ Subfield.closure (R0 : Set Ω)) :
    IsGaussTuple (normValuation Ω) σ x 1 := by
  refine ⟨fun i => ?_, fun p d => ?_⟩
  · rw [normValuation_apply]; ext; simp [norm_eq_one_of_norm_coeff_le R0 x h hle i]
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, normValuation_apply]
    rw [eval₂_eq_eval_map]
    have hc := norm_coeff_le_norm_eval_of_mem_closure R0 x h (map (σ : L →+* Ω) p) (fun d => by rw [coeff_map]; exact hσ _) d
    rw [coeff_map] at hc
    exact_mod_cast hc

theorem mem_of_le_map_comap {M : IntermediateField k Ω} (ψ : M →ₐ[k] Ω) (E : IntermediateField k Ω)
    (hM : M ≤ (E.comap ψ).map M.val) (f : M) : ψ f ∈ E := by
  obtain ⟨y, hy, hyf⟩ := hM f.2
  have hyf' : y = f := Subtype.ext hyf
  subst hyf'
  exact hy

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

abbrev valueRing (Z : GaussExtension Y) (P : Point Z) : Subring Ω := (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2).range

theorem point_fst_mem_closure_valueRing (Z : GaussExtension Y) (P : Point Z) (f : centerSubalgebraSupAdjoin X.C₁ a) : P.1 f ∈ Subfield.closure (valueRing Z P : Set Ω) :=
  Subfield.subset_closure ⟨C f, by simp⟩

theorem point_snd_mem_closure_valueRing (Z : GaussExtension Y) (P : Point Z) (i : Fin (Z.m + 1)) : P.2 i ∈ Subfield.closure (valueRing Z P : Set Ω) :=
  Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩

def valueField (Z : GaussExtension Y) (P : Point Z) : IntermediateField k Ω :=
  (Subfield.closure (valueRing Z P : Set Ω)).toIntermediateField fun r => by
    have := point_fst_mem_closure_valueRing Z P (algebraMap k (centerSubalgebraSupAdjoin X.C₁ a) r)
    rwa [AlgHom.commutes] at this

theorem norm_coeff_le_norm_eval_mul (Z : GaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) (hgen : IsGenericParam Z P s) :
    ∀ q : MvPolynomial (Fin X.e) Ω, (∀ d, q.coeff d ∈ valueRing Z P) → ∀ d,
      ‖q.coeff d‖ ≤ ‖eval (fun i => s i * P.2 0) q‖ :=
  norm_coeff_le_norm_eval_of_mem_range _ _ fun q d => hgen.2.2 q d

theorem mem_centerRing_firstChart_of_mem_affineModel (Z : GaussExtension Y) {g : Ω} (hg : g ∈ Z.A₁) : g ∈ X.C₁.R := by
  show g ∈ (X.C₁.R : Set Ω)
  rw [Z.hA₁.2]
  exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩

theorem le_of_affineModel_subset (Z : GaussExtension Y) {T : IntermediateField k Ω} (hA : ∀ g ∈ Z.A₁, g ∈ T) : K ≤ T := by
  intro z hz
  obtain ⟨g, hg, h, hh, rfl⟩ := (Z.hA₁.1.2.2 z).1 hz
  exact div_mem (hA g hg) (hA h hh)

end
end ChartDynamics.GaussStableDynamics.ValueField
end Desingularization.LogResolution.PushedBall

end ValueFieldOfPoint

section ValueFieldMembership

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics.GaussStableDynamics.ValueField
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_valueField_of_isConjugateOfIdentity (Z : GaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω)
    (hP1 : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (allGaussVars Z i)) :
    ∀ f : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b, j f ∈ valueField Z P := by
  have hle : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b ≤ (valueField Z P).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine le_of_affineModel_subset Z fun g hg => ?_
      show j g ∈ valueField Z P
      rw [← hP1 ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X (mem_centerRing_firstChart_of_mem_affineModel Z hg)⟩]
      exact point_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ valueField Z P
      rw [← hP1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩]
      exact point_fst_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (![Y.u] i) ∈ valueField Z P
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero, ← variables_zero Z, ← hP2]
      exact point_snd_mem_closure_valueRing Z P _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (Z.b i) ∈ valueField Z P
      rw [← variables_succ Z, ← hP2]
      exact point_snd_mem_closure_valueRing Z P _
  exact fun f => hle f.2

theorem mem_valueField_of_liesOver (Z : GaussExtension Y) (Q : Point Z) (j : Ω ≃ₐ[k] Ω)
    (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) Q) :
    ∀ f : adjoinTuple Z.Qb.fieldRange a, j f ∈ valueField Z Q := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun f hf => centerRing_chart_le_centerSubalgebraAdjoin Z (Z.den.1 ⟨f, hf, rfl⟩)
  have hM : F ≤ ((valueField Z Q).comap ((j : Ω →ₐ[k] Ω).comp Z.Qb)).map F.val := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine le_of_affineModel_subset Z fun g hg => ⟨⟨g, le_adjoinTuple_gaussVariable_gaussVars Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩, ?_, rfl⟩
      have hC := mem_centerRing_firstChart_of_mem_affineModel Z hg
      have e := ho.1.1 ⟨g, le_adjoinTuple_gaussVariable_gaussVars Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩
        ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      show j (Z.Qb _) ∈ valueField Z Q
      rw [show j (Z.Qb ⟨g, le_adjoinTuple_gaussVariable_gaussVars Z (IsAffineModel.le_toSubalgebra Z.hA₁.1 hg)⟩) = Q.1 ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩ from e.symm]
      exact point_fst_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
      refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ valueField Z Q
      have e := ho.2 0 ⟨allGaussVars Z 0, variables_mem_centerSubalgebraAdjoin Z 0⟩ rfl
      rw [extendedPoint_gaussVariable, ← variables_zero Z, show j (allGaussVars Z 0) = Q.2 0 from e]
      exact point_snd_mem_closure_valueRing Z Q _
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩, ?_, rfl⟩
      show j (Z.Qb _) ∈ valueField Z Q
      have e := ho.2 i.succ ⟨allGaussVars Z i.succ, variables_mem_centerSubalgebraAdjoin Z i.succ⟩ rfl
      rw [Z.Qb_b i _ rfl, ← variables_succ Z, show j (allGaussVars Z i.succ) = Q.2 i.succ from e]
      exact point_snd_mem_closure_valueRing Z Q _
  have hQ : ∀ f : F, j (Z.Qb f) ∈ valueField Z Q := mem_of_le_map_comap ((j : Ω →ₐ[k] Ω).comp Z.Qb) _ hM
  have hle : adjoinTuple Z.Qb.fieldRange a ≤ (valueField Z Q).comap (j : Ω →ₐ[k] Ω) := by
    refine sup_le ?_ ?_
    · intro z hz
      obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact hQ f
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      show j (a i) ∈ valueField Z Q
      have e := ho.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl
      rw [show j (a i) = Q.1 ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ from e.symm]
      exact point_fst_mem_closure_valueRing Z Q _
  exact fun f => hle f.2

end
end ChartDynamics.GaussStableDynamics.ValueField
end Desingularization.LogResolution.PushedBall

end ValueFieldMembership

section GaussTupleOfConjugate

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_of_isConjugateOverChartPoint (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (Q : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hja : ∀ i, j (a i) = a i) (ho : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) Q) (c : Fin X.e → Ω)
    (hgen : IsGenericParam Z Q c) :
    IsGaussTuple (normValuation Ω) ((j : Ω →ₐ[k] Ω).comp (adjoinTuple Z.Qb.fieldRange a).val) (fun i => c i * Q.2 0) 1 :=
  ValueField.isGaussTuple_of_norm_coeff_le _ _ (ValueField.valueRing Z Q) (ValueField.norm_coeff_le_norm_eval_mul Z Q c hgen) hgen.2.1 (ValueField.mem_valueField_of_liesOver Z Q j ho)

theorem isGaussTuple_of_isConjugateOfIdentity (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (P : Point Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hja : ∀ i, j (a i) = a i) (hP1 : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, P.1 f = j f) (hP2 : ∀ i, P.2 i = j (allGaussVars Z i))
    (s : Fin X.e → Ω) (hgen : IsGenericParam Z P s) :
    IsGaussTuple (normValuation Ω) ((j : Ω →ₐ[k] Ω).comp (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val) (fun i => s i * P.2 0) 1 :=
  ValueField.isGaussTuple_of_norm_coeff_le _ _ (ValueField.valueRing Z P) (ValueField.norm_coeff_le_norm_eval_mul Z P s hgen) hgen.2.1 (ValueField.mem_valueField_of_isConjugateOfIdentity Z P j hP1 hP2)

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end GaussTupleOfConjugate
