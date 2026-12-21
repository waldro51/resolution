module

public import Desingularization.LogResolution.StableChartRefinement.GaussBoundMatrix
public import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
public import Desingularization.LogResolution.StableChartRefinement.DerivationExtensionClosure
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussVariableAdjoin
public import Desingularization.LogResolution.StableChartRefinement.TorusActionEqualizer

@[expose] public section

section AdditiveSystemClosure

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

variable [CompleteSpace Ω]

theorem mem_closure_of_mem_henselizationOver {L : IntermediateField k Ω} {z : Ω} (hz : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) :
    z ∈ closure (L : Set Ω) := LocalHenselization.henselizationOver_subset_closure _ L hz

theorem toAlgEquiv_mem_closure_adjoinTuple (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ adjoinTuple K a) : Φ.g f ∈ closure ((adjoinTuple K a : IntermediateField k Ω) : Set Ω) := by
  refine mem_closure_of_mem_henselizationOver (κg := κg) ?_
  have h : Φ.g f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := ⟨f, StableToricRefinement.mem_henselizationOver_of_mem _ f hf, rfl⟩
  rwa [Φ.hens_eq] at h

theorem toAlgEquiv_symm_mem_closure_adjoinTuple (Φ : AutomorphismFamily κg K a) {f : Ω} (hf : f ∈ adjoinTuple K a) :
    Φ.g.symm f ∈ closure ((adjoinTuple K a : IntermediateField k Ω) : Set Ω) := by
  refine mem_closure_of_mem_henselizationOver (κg := κg) ?_
  have h : f ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [Φ.hens_eq]; exact StableToricRefinement.mem_henselizationOver_of_mem _ f hf
  obtain ⟨w, hw, rfl⟩ := h
  rwa [AlgEquiv.symm_apply_apply]

omit [CompleteSpace Ω] in
theorem coeff_additiveSystem_mem_adjoinTuple (X : ChartTower p K a FF ℓA) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ adjoinTuple K a :=
  PushedFamilies.centerSubalgebraAdjoin_le_adjoinTuple X ((X.ψ_mem t l j i).1)

omit [CompleteSpace Ω] in
theorem norm_coeff_additiveSystem_le_one (hB : IsLargeHahnField k Ω) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (X : ChartTower p K a FF ℓA) (t : Fin n)
    (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) : ‖(X.ψ t l j).coeff i‖ ≤ 1 := by
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have := (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hga).1 i
    rw [this]; simp
  exact norm_le_one_of_mem_centerSubalgebraAdjoin hB ha X.C₂ _ ((X.ψ_mem t l j i).1)

theorem isGaussTuple_normalizedParameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (normalizedParameter Y) (fun _ => Y.ru⁻¹) := by
  have h1 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_of_append Y.gauss
  have h2 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective h1 (Fin.castAdd_injective X.e X.e)
  have hu : Y.u ∈ adjoinTuple K a ⊔ adjoin k (Set.range ![Y.u]) :=
    (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
  have h3 := PushedPoint.isGaussTuple_mul h2 (fun _ => (⟨Y.u, hu⟩ : (adjoinTuple K a ⊔ adjoin k (Set.range ![Y.u]) :
    IntermediateField k Ω))⁻¹)
  have h4 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono le_sup_left h3
  have hu' := (nnnorm_gaussVariable_scaledParams_familyParams Y).1
  convert h4 using 1
  · funext i; simp [normalizedParameter, div_eq_mul_inv]
  · funext i; simp [hu']

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound

end AdditiveSystemClosure

section GaussBoundOfClosure

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem gaussBound_normalizedParameter_topologicalClosure [CompleteSpace Ω] (Y : PushedValuation X) (P : MvPolynomial (Fin X.e) (DerivationExtension.topologicalClosure (adjoinTuple K a)))
    (d : Fin X.e →₀ ℕ) :
    ‖((DerivationExtension.topologicalClosure (adjoinTuple K a)).val : DerivationExtension.topologicalClosure (adjoinTuple K a) →+* Ω) (P.coeff d)‖ * ∏ i, ((Y.ru⁻¹ : ℝ≥0) : ℝ) ^ d i ≤
      ‖eval₂ ((DerivationExtension.topologicalClosure (adjoinTuple K a)).val : DerivationExtension.topologicalClosure (adjoinTuple K a) →+* Ω) (normalizedParameter Y) P‖ := by
  have hG := isGaussTuple_normalizedParameter Y
  have h := Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution.norm_coeff_mul_prod_pow_le_norm_eval_of_mem_closure hG (fun _ => inv_pos.2 Y.ru_pos)
    (map ((DerivationExtension.topologicalClosure (adjoinTuple K a)).val : DerivationExtension.topologicalClosure (adjoinTuple K a) →+* Ω) P) (fun d => by rw [coeff_map]; exact (P.coeff d).2) d
  rw [coeff_map, eval_map] at h
  have hn : ∀ i, ‖normalizedParameter Y i‖ = ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by rw [← coe_nnnorm, nnnorm_normalizedParameter_eq]
  rw [norm_prod] at h
  simpa [norm_pow, hn] using h

theorem isGaussTuple_of_gaussBound {L E : IntermediateField k Ω} (ρ : L →ₐ[k] Ω) (hρ : ∀ x, ρ x ∈ E) {e : ℕ}
    {s : Fin e → Ω} {R : ℝ≥0} (hs : ∀ i, ‖s i‖ ≤ R)
    (hG : ∀ (P : MvPolynomial (Fin e) E) d,
      ‖(E.val : E →+* Ω) (P.coeff d)‖ * ∏ i, (R : ℝ) ^ d i ≤ ‖eval₂ (E.val : E →+* Ω) s P‖) :
    IsGaussTuple (normValuation Ω) ρ s (fun _ => R) := by
  have hsn : ∀ i, ‖s i‖ = R := fun i => by
    refine le_antisymm (hs i) ?_
    have h := hG (X i) (Finsupp.single i 1)
    have e1 : ∏ j, (R : ℝ) ^ (Finsupp.single i 1 : Fin e →₀ ℕ) j = R := by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj])
        (by simp)]
      simp
    rw [e1, coeff_X, if_pos rfl, eval₂_X, map_one, norm_one, one_mul] at h
    exact h
  refine Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.isGaussTuple_of_norm hsn fun P d => ?_
  obtain ⟨P', hP'⟩ := PushedPoint.exists_map_eq_of_coeff_mem (K := E) (map (ρ : L →+* Ω) P) (fun d => by rw [coeff_map]; exact hρ _)
  have h := hG P' d
  have e1 : (E.val : E →+* Ω) (P'.coeff d) = ρ (P.coeff d) := by
    have := congrArg (coeff d) hP'; rw [coeff_map, coeff_map] at this; exact this
  have e2 : eval₂ (E.val : E →+* Ω) s P' = eval₂ (ρ : L →+* Ω) s P := by
    rw [← eval_map, hP', eval_map]
  rw [e1, e2] at h
  rw [norm_prod]
  simpa [norm_pow, hsn] using h

theorem additiveSystemValue_eq_leading_add_lower (p D : ℕ) {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (hdeg : ∀ j, (ψ j).natDegree ≤ D)
    (c : Ω → Ω) (hc0 : c 0 = 0) (s s' : Fin e → Ω) :
    additiveSystemValue p ψ c s s' = ∑ j, c ((ψ (Sum.inl j)).coeff D) * s j ^ p ^ D +
      ∑ j, c ((ψ (Sum.inr j)).coeff D) * s' j ^ p ^ D +
      ∑ j, ∑ i ∈ Finset.range D, c ((ψ j).coeff i) * Sum.elim s s' j ^ p ^ i := by
  unfold additiveSystemValue
  have h : ∀ j, (ψ j).sum (fun i z => c z * Sum.elim s s' j ^ p ^ i) =
      ∑ i ∈ Finset.range (D + 1), c ((ψ j).coeff i) * Sum.elim s s' j ^ p ^ i := fun j =>
    Polynomial.sum_over_range' _ (fun n => by simp [hc0]) (D + 1) (Nat.lt_succ_of_le (hdeg j))
  simp_rw [h, Finset.sum_range_succ, Finset.sum_add_distrib, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem norm_sum_range_lower_terms_lt_pow {p D e : ℕ} (hp : 1 < p) {R : ℝ} (hR : 1 < R) (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c : Ω → Ω)
    (hc : ∀ j i, ‖c ((ψ j).coeff i)‖ ≤ 1) (x : Fin e ⊕ Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ R) :
    ‖∑ j, ∑ i ∈ Finset.range D, c ((ψ j).coeff i) * x j ^ p ^ i‖ < R ^ p ^ D := by
  have hpos : 0 < R ^ p ^ D := pow_pos (by linarith) _
  refine norm_sum_lt_of_forall_norm_lt _ _ hpos fun j _ => norm_sum_lt_of_forall_norm_lt _ _ hpos fun i hi => ?_
  rw [norm_mul, norm_pow]
  have h1 : ‖x j‖ ^ p ^ i ≤ R ^ p ^ i := pow_le_pow_left₀ (norm_nonneg _) (hx j) _
  have h2 : R ^ p ^ i < R ^ p ^ D :=
    pow_lt_pow_right₀ hR (Nat.pow_lt_pow_right hp (Finset.mem_range.1 hi))
  calc ‖c ((ψ j).coeff i)‖ * ‖x j‖ ^ p ^ i ≤ 1 * R ^ p ^ i :=
        mul_le_mul (hc j i) h1 (by positivity) zero_le_one
    _ < R ^ p ^ D := by rw [one_mul]; exact h2

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound

end GaussBoundOfClosure

section GenericSolution

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem solutionIsGeneric_of_isLargeHahnField [CompleteSpace Ω] [Fact p.Prime] [CharP k p] (hB : IsLargeHahnField k Ω)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedValuation X) : SolutionIsGeneric Y := by
  intro t s hs hsR
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hsR' : ∀ i, ‖s i‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by
    rw [← coe_nnnorm]; exact_mod_cast hsR i
  set E := DerivationExtension.topologicalClosure (adjoinTuple K a) with hE
  set ι : E →+* Ω := (E.val : E →+* Ω) with hι
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hR : 1 < R := by
    rw [hRdef, NNReal.coe_inv]
    exact (one_lt_inv₀ (by exact_mod_cast Y.ru_pos)).2 (by exact_mod_cast Y.ru_lt)
  have hR0 : 0 < R := by linarith
  have hq0 : p ^ X.D ≠ 0 := pow_ne_zero _ (by omega)
  have hGy := gaussBound_pow_of_gaussBound ι hq0 (gaussBound_normalizedParameter_topologicalClosure Y)
  have hyn : ∀ i, ‖normalizedParameter Y i ^ p ^ X.D‖ = R ^ p ^ X.D := fun i => by
    rw [norm_pow, ← coe_nnnorm, nnnorm_normalizedParameter_eq]
  have hmem : ∀ l j, (X.ψ t l (Sum.inl j)).coeff X.D ∈ E := fun l j =>
    subset_closure (coeff_additiveSystem_mem_adjoinTuple X t l _ X.D)
  let A : Matrix (Fin X.e) (Fin X.e) E := fun l j => ⟨_, hmem l j⟩
  have hA : ∀ l j, ι (A l j) = (X.ψ t l (Sum.inl j)).coeff X.D := fun l j => rfl
  have hdet : ι A.det = (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D).det := by
    rw [RingHom.map_det]; rfl
  have hdet0 : A.det ≠ 0 := by
    intro h0
    have := (X.ψ_lead t).2
    rw [← hdet, h0, map_zero, norm_zero] at this
    exact zero_ne_one this
  have hNegInvMulNeg : (-A⁻¹) * (-A) = 1 := by
    rw [neg_mul_neg]; exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0)
  have hM : ∀ l j, ‖ι ((-A) l j)‖ ≤ 1 := fun l j => by
    rw [Matrix.neg_apply, map_neg, norm_neg, hA]; exact norm_coeff_additiveSystem_le_one hB hga X t l _ X.D
  have hz : ∀ l, ∑ j, ι ((-A) l j) * s j ^ p ^ X.D = normalizedParameter Y l ^ p ^ X.D +
      ∑ j, ∑ i ∈ Finset.range X.D, id ((X.ψ t l j).coeff i) * Sum.elim s (normalizedParameter Y) j ^ p ^ i :=
    fun l => by
    have h := hs l
    rw [additiveSystemValue_eq_leading_add_lower p X.D (X.ψ t l) (X.ψ_deg t l) id rfl s (normalizedParameter Y)] at h
    have h2 : ∑ j, id ((X.ψ t l (Sum.inr j)).coeff X.D) * normalizedParameter Y j ^ p ^ X.D
        = normalizedParameter Y l ^ p ^ X.D := by
      simp only [id, (X.ψ_lead t).1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [h2] at h
    simp only [Matrix.neg_apply, map_neg, hA, neg_mul, Finset.sum_neg_distrib, id] at h ⊢
    linear_combination -h
  have hδ : ∀ l, ‖∑ j, ∑ i ∈ Finset.range X.D,
      id ((X.ψ t l j).coeff i) * Sum.elim s (normalizedParameter Y) j ^ p ^ i‖ < R ^ p ^ X.D := fun l =>
    norm_sum_range_lower_terms_lt_pow hp hR (X.ψ t l) id (fun j i => norm_coeff_additiveSystem_le_one hB hga X t l j i) (Sum.elim s (normalizedParameter Y))
      (fun j => by
        cases j with
        | inl j => exact hsR' j
        | inr j => rw [Sum.elim_inr, ← coe_nnnorm, nnnorm_normalizedParameter_eq])
  have hGz := gaussBound_of_matrix_mul_eq_add ι (y := fun i => normalizedParameter Y i ^ p ^ X.D) (z := fun j => s j ^ p ^ X.D)
    (δ := fun l => ∑ j, ∑ i ∈ Finset.range X.D,
      id ((X.ψ t l j).coeff i) * Sum.elim s (normalizedParameter Y) j ^ p ^ i)
    (pow_pos hR0 _) hyn hδ hGy (-A) (-A⁻¹) hNegInvMulNeg hM hz
  have hGs := gaussBound_of_gaussBound_pow ι hq0 hR0.le (iterateFrobenius E p X.D) (iterateFrobenius Ω p X.D)
    (fun x => by simp [iterateFrobenius_def]) (fun c => by simp [iterateFrobenius_def]) hGz
  exact isGaussTuple_of_gaussBound (((FF t).g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val)
    (fun x => toAlgEquiv_mem_closure_adjoinTuple (FF t) x.2) hsR' hGs

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end GenericSolution

section GenericInverseSolution

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.GaussBound

theorem GaussBound.norm_inv_apply_le_one {F : Type u} [NormedField F] [IsUltrametricDist F] {R : Type*} [Field R] (ι : R →+* F)
    {e : ℕ} (A : Matrix (Fin e) (Fin e) R) (hA : ∀ i j, ‖ι (A i j)‖ ≤ 1) (hd : ‖ι A.det‖ = 1) (i j : Fin e) :
    ‖ι (A⁻¹ i j)‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv, map_inv₀, norm_mul,
    norm_inv, hd, inv_one, one_mul]
  have h : ι (A.adjugate i j) = (ι.mapMatrix A).adjugate i j := by rw [← RingHom.map_adjugate]; rfl
  rw [h]
  exact norm_adjugate_le_one _ (fun a b => hA a b) i j

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem inverseSolutionIsGeneric_of_isLargeHahnField [CompleteSpace Ω] [Fact p.Prime] [CharP k p] (hB : IsLargeHahnField k Ω)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Y : PushedValuation X) : InverseSolutionIsGeneric Y := by
  intro t σ hs hsR
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hsR' : ∀ i, ‖σ i‖ ≤ ((Y.ru⁻¹ : ℝ≥0) : ℝ) := fun i => by rw [← coe_nnnorm]; exact_mod_cast hsR i
  have hgs : ∀ z, ‖(FF t).g.symm z‖ = ‖z‖ := fun z => by
    rw [← (FF t).iso, AlgEquiv.apply_symm_apply]
  set E := DerivationExtension.topologicalClosure (adjoinTuple K a) with hE
  set ι : E →+* Ω := (E.val : E →+* Ω) with hι
  set R : ℝ := ((Y.ru⁻¹ : ℝ≥0) : ℝ) with hRdef
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hR : 1 < R := by
    rw [hRdef, NNReal.coe_inv]
    exact (one_lt_inv₀ (by exact_mod_cast Y.ru_pos)).2 (by exact_mod_cast Y.ru_lt)
  have hR0 : 0 < R := by linarith
  have hq0 : p ^ X.D ≠ 0 := pow_ne_zero _ (by omega)
  have hGy := gaussBound_pow_of_gaussBound ι hq0 (gaussBound_normalizedParameter_topologicalClosure Y)
  have hyn : ∀ i, ‖normalizedParameter Y i ^ p ^ X.D‖ = R ^ p ^ X.D := fun i => by
    rw [norm_pow, ← coe_nnnorm, nnnorm_normalizedParameter_eq]
  have hmem : ∀ l j, (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff X.D) ∈ E := fun l j =>
    toAlgEquiv_symm_mem_closure_adjoinTuple (FF t) (coeff_additiveSystem_mem_adjoinTuple X t l _ X.D)
  let A : Matrix (Fin X.e) (Fin X.e) E := fun l j => ⟨_, hmem l j⟩
  have hA : ∀ l j, ι (A l j) = (FF t).g.symm ((X.ψ t l (Sum.inl j)).coeff X.D) := fun l j => rfl
  have hAn : ∀ l j, ‖ι (A l j)‖ ≤ 1 := fun l j => by
    rw [hA, hgs]; exact norm_coeff_additiveSystem_le_one hB hga X t l _ X.D
  have hdet : ι A.det = (FF t).g.symm (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D).det := by
    rw [RingHom.map_det]
    exact (RingHom.map_det ((FF t).g.symm : Ω →+* Ω) (Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D)).symm
  have hdn : ‖ι A.det‖ = 1 := by rw [hdet, hgs]; exact (X.ψ_lead t).2
  have hdet0 : A.det ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hdn; exact zero_ne_one hdn
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0)
  have hNegMulNegInv : (-A) * (-A⁻¹) = 1 := by
    rw [neg_mul_neg]; exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet0)
  have hM : ∀ l j, ‖ι ((-A⁻¹) l j)‖ ≤ 1 := fun l j => by
    rw [Matrix.neg_apply, map_neg, norm_neg]; exact GaussBound.norm_inv_apply_le_one ι A hAn hdn l j
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin X.e → Ω, lam = fun l => ∑ j, ∑ i ∈ Finset.range X.D,
      (fun z => (FF t).g.symm z) ((X.ψ t l j).coeff i) * Sum.elim (normalizedParameter Y) σ j ^ p ^ i := ⟨_, rfl⟩
  have hzj : ∀ l, σ l ^ p ^ X.D = -(∑ m, ι (A l m) * normalizedParameter Y m ^ p ^ X.D) - lam l := fun l => by
    have h := hs l
    rw [additiveSystemValue_eq_leading_add_lower p X.D (X.ψ t l) (X.ψ_deg t l) (fun z => (FF t).g.symm z) (map_zero _) (normalizedParameter Y) σ] at h
    have hc1 : ∀ j, (FF t).g.symm ((X.ψ t l (Sum.inr j)).coeff X.D) = if l = j then 1 else 0 := fun j => by
      rw [(X.ψ_lead t).1]; split_ifs <;> simp
    have h2 : ∑ j, (fun z => (FF t).g.symm z) ((X.ψ t l (Sum.inr j)).coeff X.D) * σ j ^ p ^ X.D =
        σ l ^ p ^ X.D := by
      simp only [hc1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h3 : lam l = ∑ j, ∑ i ∈ Finset.range X.D,
        (fun z => (FF t).g.symm z) ((X.ψ t l j).coeff i) * Sum.elim (normalizedParameter Y) σ j ^ p ^ i := by rw [hlam]
    rw [h2, ← h3] at h
    simp only [hA]
    linear_combination h
  have hz : ∀ l, ∑ j, ι ((-A⁻¹) l j) * σ j ^ p ^ X.D = normalizedParameter Y l ^ p ^ X.D + ∑ j, ι (A⁻¹ l j) * lam j := fun l => by
    have key : ∑ j, ι (A⁻¹ l j) * ∑ m, ι (A j m) * normalizedParameter Y m ^ p ^ X.D = normalizedParameter Y l ^ p ^ X.D :=
      congrFun (sum_mul_sum_mul_eq_self_of_mul_eq_one ι A A⁻¹ hinv (fun m => normalizedParameter Y m ^ p ^ X.D)) l
    rw [← key, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hzj j, Matrix.neg_apply, map_neg]
    ring
  have hlamn : ∀ l, ‖lam l‖ < R ^ p ^ X.D := fun l => by
    rw [hlam]
    exact norm_sum_range_lower_terms_lt_pow hp hR (X.ψ t l) (fun z => (FF t).g.symm z) (fun j i => by rw [hgs]; exact norm_coeff_additiveSystem_le_one hB hga X t l j i)
      (Sum.elim (normalizedParameter Y) σ) (fun j => by
        cases j with
        | inl j => rw [Sum.elim_inl, ← coe_nnnorm, nnnorm_normalizedParameter_eq]
        | inr j => exact hsR' j)
  have hδ : ∀ l, ‖∑ j, ι (A⁻¹ l j) * lam j‖ < R ^ p ^ X.D := fun l =>
    norm_sum_lt_of_forall_norm_lt _ _ (pow_pos hR0 _) fun j _ => by
      rw [norm_mul]
      calc ‖ι (A⁻¹ l j)‖ * ‖lam j‖ ≤ 1 * ‖lam j‖ :=
            mul_le_mul_of_nonneg_right (GaussBound.norm_inv_apply_le_one ι A hAn hdn l j) (norm_nonneg _)
        _ < R ^ p ^ X.D := by rw [one_mul]; exact hlamn j
  have hGz := gaussBound_of_matrix_mul_eq_add ι (y := fun i => normalizedParameter Y i ^ p ^ X.D) (z := fun j => σ j ^ p ^ X.D)
    (δ := fun l => ∑ j, ι (A⁻¹ l j) * lam j) (pow_pos hR0 _) hyn hδ hGy (-A⁻¹) (-A) hNegMulNegInv hM hz
  have hGs := gaussBound_of_gaussBound_pow ι hq0 hR0.le (iterateFrobenius E p X.D) (iterateFrobenius Ω p X.D)
    (fun x => by simp [iterateFrobenius_def]) (fun c => by simp [iterateFrobenius_def]) hGz
  exact isGaussTuple_of_gaussBound (((FF t).g.symm : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val) (fun x => toAlgEquiv_symm_mem_closure_adjoinTuple (FF t) x.2) hsR' hGs

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions

end GenericInverseSolution
