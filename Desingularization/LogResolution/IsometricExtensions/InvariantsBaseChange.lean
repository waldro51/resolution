module

public import Desingularization.LogResolution.IsometricExtensions.LinearPartMatrix
public import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierPolynomial
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section OrderAndAgreement

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma hasOrderAtLeast_mono {n m : ℕ} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) (hm : m ≤ n) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast m g :=
  fun J hJ => h J (lt_of_lt_of_le hJ hm)

def HasOrderAndAgrees (n k : ℕ) (x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Prop :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k x ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k y ∧ (k = 0 → x = y) ∧ (1 ≤ k → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (n + k - 1) (x - y))

lemma hasOrderAndAgrees_one (n : ℕ) : HasOrderAndAgrees n 0 (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) 1 :=
  ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, fun _ => rfl, fun h => absurd h (by omega)⟩

lemma HasOrderAndAgrees.mul {n k l : ℕ} {x y x' y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : HasOrderAndAgrees n k x y) (h' : HasOrderAndAgrees n l x' y') :
    HasOrderAndAgrees n (k + l) (x * x') (y * y') := by
  refine ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, fun hk => ?_, fun hk => ?_⟩
  · rw [h.2.2.1 (by omega), h'.2.2.1 (by omega)]
  · have e : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
    rw [e]
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      rw [h.2.2.1 rfl, sub_self, zero_mul, add_zero]
      exact hasOrderAtLeast_mono (h.2.1.mul (h'.2.2.2 (by omega))) (by omega)
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0
      rw [h'.2.2.1 rfl, sub_self, mul_zero, zero_add]
      exact hasOrderAtLeast_mono ((h.2.2.2 hk0).mul h'.2.1) (by omega)
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add (hasOrderAtLeast_mono (h.1.mul (h'.2.2.2 hl0)) (by omega))
        (hasOrderAtLeast_mono ((h.2.2.2 hk0).mul h'.2.1) (by omega))

lemma HasOrderAndAgrees.pow {n k : ℕ} {x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : HasOrderAndAgrees n k x y) (e : ℕ) :
    HasOrderAndAgrees n (k * e) (x ^ e) (y ^ e) := by
  induction e with
  | zero => simpa using hasOrderAndAgrees_one (j := j) (E := E) n
  | succ e ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul h

lemma hasOrderAndAgrees_prod {n : ℕ} {ι : Type*} (s : Finset ι) (k : ι → ℕ) (x y : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (h : ∀ i ∈ s, HasOrderAndAgrees n (k i) (x i) (y i)) :
    HasOrderAndAgrees n (∑ i ∈ s, k i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAndAgrees_one (j := j) (E := E) n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma hasOrderAndAgrees_monomialSubst {n : ℕ} {u u' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hu : ∀ m, constantCoeff (u m) = 0)
    (hu' : ∀ m, constantCoeff (u' m) = 0) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (u m - u' m)) (I : Fin j →₀ ℕ) :
    HasOrderAndAgrees n I.degree (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst u I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst u' I) := by
  have h1 : ∀ m, HasOrderAndAgrees n 1 (u m) (u' m) := fun m =>
    ⟨hasOrderAtLeast_one_of_constantCoeff_eq_zero (hu m), hasOrderAtLeast_one_of_constantCoeff_eq_zero (hu' m), fun h => absurd h one_ne_zero,
      fun _ => by simpa using hd m⟩
  have := hasOrderAndAgrees_prod I.support (fun m => 1 * I m) (fun m => u m ^ I m) (fun m => u' m ^ I m)
    fun m _ => (h1 m).pow (I m)
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  rw [Finsupp.degree_apply]
  simpa using this

end

section
variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma summable_coeff_mul_coeff_monomialSubst {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h0 : ∀ m, constantCoeff (τ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (J : Fin j →₀ ℕ) : Summable fun I => coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  apply summable_of_hasFiniteSupport
  apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).subset
  intro I hI
  simp only [Function.mem_support, Set.mem_setOf_eq] at hI ⊢
  by_contra hlt
  exact hI (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I J (by omega), mul_zero])

theorem eq_of_subst_eq_of_det_ne_zero {u u' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hu : ∀ m, constantCoeff (u m) = 0)
    (hu' : ∀ m, constantCoeff (u' m) = 0) (hdet : (DerivativeDefect.linearPartMatrix w).det ≠ 0)
    (h : ∀ m, subst u (w m) = subst u' (w m)) : u = u' := by
  classical
  have key : ∀ n, ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (u m - u' m) := by
    intro n
    induction n with
    | zero => intro m J hJ; exact absurd hJ (Nat.not_lt_zero _)
    | succ n ih =>
      intro m J hJ
      by_cases hJn : J.degree < n
      · exact ih m J hJn
      have hJe : J.degree = n := by omega
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have : J = 0 := by rw [← Finsupp.degree_eq_zero_iff]; omega
        rw [this, coeff_zero_eq_constantCoeff_apply, map_sub, hu, hu', sub_zero]
      have hv : (DerivativeDefect.linearPartMatrix w).mulVec (fun b => coeff J (u b - u' b)) = 0 := by
        funext m'
        have e := congrArg (coeff J) (h m')
        rw [DerivativeDefect.coeff_subst_eq_tsum hu, DerivativeDefect.coeff_subst_eq_tsum hu'] at e
        have e2 := (summable_coeff_mul_coeff_monomialSubst hu (w m') J).tsum_sub (summable_coeff_mul_coeff_monomialSubst hu' (w m') J)
        rw [e, sub_self] at e2
        set S : Finset (Fin j →₀ ℕ) := Finset.univ.image fun b => Finsupp.single b 1 with hS
        rw [tsum_eq_sum (s := S)] at e2
        · rw [hS, Finset.sum_image (fun a _ b _ hab => Finsupp.single_left_injective one_ne_zero hab)] at e2
          simp only [Matrix.mulVec, dotProduct, DerivativeDefect.linearPartMatrix, Matrix.of_apply, Pi.zero_apply]
          rw [← e2]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [DerivativeDefect.monomialSubst_single, DerivativeDefect.monomialSubst_single, map_sub, mul_sub]
        · intro I hI
          rw [← mul_sub, ← map_sub]
          by_cases hI0 : I = 0
          · rw [hI0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, sub_self, map_zero, mul_zero]
          have hdeg : 2 ≤ I.degree := by
            by_contra hc
            rcases DerivativeDefect.eq_zero_or_eq_single_of_degree_le_one (j := j) (by omega : I.degree ≤ 1) with h' | ⟨b, hb⟩
            · exact hI0 h'
            · exact hI (by rw [hS, hb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b))
          have hg := (hasOrderAndAgrees_monomialSubst hu hu' ih I).2.2.2 (by omega)
          rw [hg J (by omega), mul_zero]
      have := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
      exact congrFun this m
  funext m
  ext J
  have := key (J.degree + 1) m J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate

end OrderAndAgreement

section TranslateSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma formalPartialDeriv_add_C (c : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (f + C x) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c f := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_add, coeff_C, if_neg, add_zero]
  intro h
  have := congrArg (fun I : Fin j →₀ ℕ => I c) h
  simp at this

lemma formalPartialDeriv_translateSubst (b : Fin j → P) (c n : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (X n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, add_comm, formalPartialDeriv_add_C]

lemma jacobian_translateSubst (b : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) = 1 := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X (j := j) (P := P)]
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; congr 1; exact Matrix.ext fun a c => formalPartialDeriv_translateSubst b c a

lemma jacobian_add_C (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => f m + C (x m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; congr 1; exact Matrix.ext fun a c => formalPartialDeriv_add_C c (f a) (x a)

lemma comp_translateSubst_apply {ρ : ℝ} {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (b : Fin j → P) (n : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = C (b n) + v n := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hv hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X n), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

theorem polydiscAutomorphism_eq_of_evalTsum_eq {w δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m)) (hw0 : ∀ m, constantCoeff (w m) = 0)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hwδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m)
    (hwδ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (w m) = w m) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (he : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m)) : δ = δ' := by
  obtain ⟨ρ1, h10, h11, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ'
  obtain ⟨ρ3, h30, hRho3LtOne, hr3⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  set ρ := max ρ1 (max ρ2 ρ3) with hρdef
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 (max_lt h21 hRho3LtOne)
  have hAδ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left _ _)
  have hAδ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 ((le_max_left _ _).trans (le_max_right _ _))
  have har : ∀ m, ‖a m‖ ≤ ρ := fun m => (hr3 m).trans ((le_max_right _ _).trans (le_max_right _ _))
  set b : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) with hb
  have hbr : ∀ m, ‖b m‖ ≤ ρ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hAδ hρ0 hρ1.le har
  have hbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := fun m => (hbr m).trans_lt hρ1
  have hTa : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le har
  have hTb : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hbr
  have hAw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨hwI m, by rw [hw0, norm_zero]; exact hρ0⟩
  have hc : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := fun f hf => by
    rw [QuotientPolydiscHomogeneity.constantCoeff_comp hTa hρ0 hρ1 hf]; congr 1; funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  have hint : ∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) := fun f hf =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hTa hρ0 hρ1.le zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.2 hf))
  set u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ m) - C (b m) with hu
  set u' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ' m) - C (b m) with hu'
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => by
    simp only [hu, map_sub, constantCoeff_C, hc _ (hδ.1 m).1.hasBoundedCoeffs, hb, sub_self]
  have hu0' : ∀ m, constantCoeff (u' m) = 0 := fun m => by
    simp only [hu', map_sub, constantCoeff_C, hc _ (hδ'.1 m).1.hasBoundedCoeffs, hb, he m, sub_self]
  have hAu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ u := fun m =>
    ⟨hasIntegralCoeffs_sub (hint _ (hδ.1 m).1) (hasIntegralCoeffs_C ((hbr m).trans hρ1.le)), by rw [hu0, norm_zero]; exact hρ0⟩
  have hAu' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ u' := fun m =>
    ⟨hasIntegralCoeffs_sub (hint _ (hδ'.1 m).1) (hasIntegralCoeffs_C ((hbr m).trans hρ1.le)), by rw [hu0', norm_zero]; exact hρ0⟩
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (w m) + C (-Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)) with hW
  have key : ∀ v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ v → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ d → (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp d (w m) = w m) →
      (∀ n, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (d n)) →
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (W m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (w m) + C (-Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)) := by
    intro v d hv hd hdw hvT m
    rw [hW, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hv hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hTb hρ0 hρ1.le (hwI m).hasBoundedCoeffs) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hv hTb hρ0 hρ1 (hwI m).hasBoundedCoeffs, funext hvT, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hTa hd hρ0 hρ1 (hwI m).hasBoundedCoeffs, hdw]
  have hvT : ∀ (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ v →
      (∀ n, v n = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (d n) - C (b n)) → ∀ n, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (d n) := by
    intro v d hv hvd n
    rw [comp_translateSubst_apply hv hρ0 hρ1, hvd]; ring
  have hUU : ∀ m, subst u (W m) = subst u' (W m) := fun m => by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hu0', key u δ hAu hAδ hwδ (hvT u δ hAu fun n => rfl),
      key u' δ' hAu' hAδ' hwδ' (hvT u' δ' hAu' fun n => rfl)]
  have hdet : (DerivativeDefect.linearPartMatrix W).det ≠ 0 := by
    rw [← DerivativeDefect.jacobianAtOrigin_eq_det, ← DerivativeDefect.constantCoeff_jacobian, hW,
      jacobian_add_C (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b) (w m)) (fun m => -Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hTb hAw hρ0 hρ1,
      jacobian_translateSubst, mul_one, QuotientPolydiscHomogeneity.constantCoeff_comp hTb hρ0 hρ1 (QuotientPolydiscHomogeneity.hasBoundedCoeffs_jacobian fun m => (hwI m).hasBoundedCoeffs)]
    have e : (fun m => constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst b m)) = b := by funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
    rw [e, ← norm_ne_zero_iff, QuotientPolydiscHomogeneity.norm_evalTsum_of_hasConstantNorm hJ hbD, norm_ne_zero_iff]
    exact hJ.1
  have huu := eq_of_subst_eq_of_det_ne_zero hu0 hu0' hdet hUU
  funext m
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ' m) := by
    have := congrFun huu m
    simpa [hu, hu'] using this
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ.1 m).1.hasBoundedCoeffs, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ'.1 m).1.hasBoundedCoeffs]

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate

end TranslateSubst

section TranslateCoord

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
variable {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma comp_sum_of_isAdmissibleSubst (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ι : Type*} (s : Finset ι)
    (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, F i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (hF b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hF i), ih]

lemma comp_pow_of_isAdmissibleSubst (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f ^ n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f ^ n := by
  induction n with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | succ n ih => rw [pow_succ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma comp_sub_of_isAdmissibleSubst (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

noncomputable def translateCoord (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (Pi.single a π)

lemma isAdmissibleSubst_translateCoord (a : Fin j) {π : P} (hπ : ‖π‖ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (translateCoord a π) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hπ.le fun m => by
    by_cases h : m = a
    · subst h; simp
    · simp [h]

lemma comp_translateCoord_X (a : Fin j) (π : P) (n : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (X n) = if n = a then C π + X a else X n := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, translateCoord, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  by_cases h : n = a
  · subst h; simp
  · simp [h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma comp_translateCoord_artinSchreierSubst (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (n : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (artinSchreierSubst p a π n) = artinSchreierSubst p a π n := by
  have hT := isAdmissibleSubst_translateCoord a hπ
  have h0 := norm_nonneg π
  by_cases h : n = a
  · subst h
    have := charP_polydiscSeries (j := j) (P := P) p
    rw [artinSchreierSubst_self, comp_sub_of_isAdmissibleSubst hT h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      comp_pow_of_isAdmissibleSubst hT h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, comp_translateCoord_X n π n, if_pos rfl, add_pow_char,
      ← map_pow, ← pow_sub_one_mul hp.out.ne_zero π, map_mul]
    ring
  · rw [artinSchreierSubst_of_ne p π h, comp_translateCoord_X a π n, if_neg h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma C_add_X_pow_eq_sum_choose (a : Fin j) (π : P) {m : ℕ} (hm : m < p) :
    (C π + X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m =
      ∑ k : Fin p, C (((m.choose k : ℕ) : P) * π ^ (m - k)) * X a ^ (k : ℕ) := by
  rw [add_comm, add_pow,
    Fin.sum_univ_eq_sum_range (fun k => C (((m.choose k : ℕ) : P) * π ^ (m - k)) * X a ^ k) p]
  have hsub : Finset.range (m + 1) ⊆ Finset.range p := fun k hk => by
    simp only [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_natCast]; ring
  · intro k _ hk'
    simp only [Finset.mem_range, not_lt] at hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, map_zero, zero_mul]

lemma comp_translateCoord_sumCompMulXPow (a : Fin j) {π : P} (hπ : ‖π‖ < 1) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (sumCompMulXPow p a (artinSchreierSubst p a π) G) = sumCompMulXPow p a (artinSchreierSubst p a π) fun k =>
      ∑ m : Fin p, C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) * G m := by
  have hT := isAdmissibleSubst_translateCoord a hπ
  have h0 := norm_nonneg π
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (artinSchreierSubst p a π) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA h0
  have hc : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g := fun g hg => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hT hA' h0 hπ hg]; congr 1; funext n; exact comp_translateCoord_artinSchreierSubst a hπ n
  have hbS : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g) := fun g hg =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hg
  unfold sumCompMulXPow
  rw [comp_sum_of_isAdmissibleSubst hT h0 hπ _ _ (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hbS _ (hG m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _))]
  have e1 : ∀ m : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G m) * X a ^ (m : ℕ)) =
      ∑ k : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G m) * (C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) *
        X a ^ (k : ℕ)) := fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hT h0 hπ (hbS _ (hG _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _), hc _ (hG _),
      comp_pow_of_isAdmissibleSubst hT h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), comp_translateCoord_X a π a, if_pos rfl, C_add_X_pow_eq_sum_choose a π m.2, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun m _ => e1 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_sum hA _ _ (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hG m)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul]; ring

lemma eq_zero_of_C_mul_eq_zero {c : P} (hc : c ≠ 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : C c * g = 0) : g = 0 := by
  ext J
  have := congrArg (coeff J) h
  rw [coeff_C_mul, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.1 this).resolve_left hc

theorem exists_eq_comp_artinSchreierSubst_of_comp_translateCoord (a : Fin j) {π : P} (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hinv : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) f = f) : ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g := by
  obtain ⟨G, hG, hTG⟩ := exists_sumCompMulXPow_eq (p := p) (a := a) hπ hf
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  set H : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun k =>
    ∑ m : Fin p, C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) * G m with hH
  have hHb : ∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H k) := fun k => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hG m)
  have heq : ∀ k, H k = G k := by
    have e : sumCompMulXPow p a (artinSchreierSubst p a π) (H - G) = 0 := by
      rw [sumCompMulXPow_sub hA hHb hG, hH, ← comp_translateCoord_sumCompMulXPow a hπ hG, hTG, hinv, sub_self]
    intro k
    have := supNorm_le_supNorm_sumCompMulXPow (a := a) hπ (G := H - G) (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hHb m) (hG m)) k
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hHb k) (hG k)) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
    exact sub_eq_zero.1 h2
  have hstep : ∀ k : Fin p, 1 ≤ (k : ℕ) → (∀ m : Fin p, k < m → G m = 0) → G k = 0 := by
    intro k hk hgt
    set k1 : Fin p := ⟨(k : ℕ) - 1, by omega⟩ with hk1
    have hne : k1 ≠ k := by intro h; rw [Fin.ext_iff] at h; simp only [hk1] at h; omega
    have e := heq k1
    rw [hH] at e
    simp only at e
    rw [Fintype.sum_eq_add k1 k hne] at e
    · have c1 : ((k1 : ℕ).choose (k1 : ℕ)) = 1 := Nat.choose_self _
      have c2 : ((k : ℕ).choose (k1 : ℕ)) = k := by
        simp only [hk1]; rw [Nat.choose_symm_of_eq_add]; · exact Nat.choose_one_right _
        omega
      have c3 : (k : ℕ) - (k1 : ℕ) = 1 := by simp only [hk1]; omega
      rw [c1, c2, c3, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul, map_one, one_mul,
        add_eq_left] at e
      refine eq_zero_of_C_mul_eq_zero ?_ e
      refine mul_ne_zero ?_ hπ0
      intro hk0
      rw [CharP.cast_eq_zero_iff P p] at hk0
      exact absurd (Nat.le_of_dvd (by omega) hk0) (by omega)
    · intro m ⟨hm1, hm2⟩
      by_cases hlt : (m : ℕ) < (k1 : ℕ)
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, map_zero, zero_mul]
      · have : k < m := by
          rw [Fin.lt_iff_val_lt_val]
          have h1 : (m : ℕ) ≠ k1 := fun h => hm1 (Fin.ext h)
          have h2 : (m : ℕ) ≠ k := fun h => hm2 (Fin.ext h)
          simp only [hk1] at hlt h1; omega
        rw [hgt m this, mul_zero]
  have hall : ∀ d : ℕ, ∀ k : Fin p, p ≤ (k : ℕ) + 1 + d → 1 ≤ (k : ℕ) → G k = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk h1
      exact hstep k h1 fun m hm => absurd m.2 (by rw [Fin.lt_iff_val_lt_val] at hm; omega)
    | succ d ih =>
      intro k hk h1
      exact hstep k h1 fun m hm => ih m (by rw [Fin.lt_iff_val_lt_val] at hm; omega)
          (by rw [Fin.lt_iff_val_lt_val] at hm; omega)
  refine ⟨G ⟨0, hp.out.pos⟩, hG _, ?_⟩
  rw [← hTG, sumCompMulXPow, Finset.sum_eq_single ⟨0, hp.out.pos⟩]
  · simp
  · intro m _ hm
    have : 1 ≤ (m : ℕ) := by
      rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
      · exact absurd (Fin.ext h) hm
      · exact h
    rw [hall p m (by omega) this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, zero_mul]
  · simp

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate

end TranslateCoord

section InfiniteResidueField

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma infinite_residueField_ringOfIntegers [IsAlgClosed Q] : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))
  set q := Fintype.card (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) with hq
  have hq2 : 1 < q := Fintype.one_lt_card
  set F : Polynomial Q := Polynomial.X ^ q - (Polynomial.X + Polynomial.C 1) with hF
  have hdeg : F.natDegree = q := by
    rw [hF, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
      rw [Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_add_C]; exact hq2
  have hF0 : F.degree ≠ 0 := by
    intro h
    have h' : F.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h)
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hF0
  have hx' : x ^ q = x + 1 := by
    have := hx; simp only [hF, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  have hx1 : ‖x‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖x ^ q‖ ≤ ‖x‖ := by
      rw [hx']
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_one]; exact hlt.le
    rw [norm_pow] at h1
    have : ‖x‖ ^ 1 < ‖x‖ ^ q := pow_lt_pow_right₀ hlt hq2
    rw [pow_one] at this
    linarith
  set y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1⟩
  have hy : y ^ q = y + 1 := Subtype.ext (by simpa using hx')
  have hr := congrArg (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) hy
  rw [map_pow, map_add, map_one, FiniteField.pow_card] at hr
  have h2 := congrArg (· - IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) y) hr
  simp at h2

end

end Desingularization.LogResolution.FiberSystems.TranslateCoordinate

end InfiniteResidueField

section ArtinSchreierTowerPoints

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {p : ℕ}
  [hp : Fact p.Prime] [CharP Q p]

lemma exists_evalPoint_eq_of_isArtinSchreierTower (hT : TowerProperties.{u} p) (hQ : IsMaximalValuedField Q) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hw : IsArtinSchreierTower p r w) {z : Fin j → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ∃ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x ∧ evalPoint w x = z := by
  have h := (hT j Q hQ r w hw).2.2.2 Q (RingHom.id Q) (fun x => rfl)
  have h2 := h.2.2 hQ.ac z hz
  have hne : Set.Nonempty {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (RingHom.id Q) (w m)) = z m} := by
    rw [← Set.encard_pos, h2]
    exact_mod_cast pow_pos hp.out.pos r
  obtain ⟨x, hx, hx2⟩ := hne
  refine ⟨x, hx, funext fun m => ?_⟩
  simpa [map_id, evalPoint] using hx2 m

lemma inOpenUnitPolydisc_single_add (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {b : Fin j → Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => (Pi.single a π : Fin j → Q) m + b m := fun m => by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hb m))
  by_cases h : m = a
  · subst h; simpa using hπ
  · simp [h]

lemma evalPoint_artinSchreierSubst_single_add (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {b : Fin j → Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    evalPoint (artinSchreierSubst p a π) (fun m => (Pi.single a π : Fin j → Q) m + b m) = evalPoint (artinSchreierSubst p a π) b := by
  rw [evalPoint_artinSchreierSubst a π (inOpenUnitPolydisc_single_add a hπ hb), evalPoint_artinSchreierSubst a π hb]
  funext m
  by_cases h : m = a
  · subst h
    simp only [if_pos, Pi.single_eq_same]
    rw [add_pow_char]
    have := pow_sub_one_mul hp.out.ne_zero π
    linear_combination (-1 : Q) * this
  · simp [h]

theorem exists_eq_comp_of_isArtinSchreierTower (hT : TowerProperties.{u} p) (hQ : IsMaximalValuedField Q) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hw : IsArtinSchreierTower p r w) : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      (∀ x y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → evalPoint w x = evalPoint w y → Desingularization.NonarchimedeanAnalysis.evalTsum x f = Desingularization.NonarchimedeanAnalysis.evalTsum y f) →
      ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := by
  haveI : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) := by
    haveI := hQ.ac; exact infinite_residueField_ringOfIntegers
  induction hw with
  | base v hv =>
    intro f hf _
    obtain ⟨u, hu, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu le_rfl zero_lt_one hf, funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro f hf hfib
    have hwA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := isAdmissibleSubst_of_isArtinSchreierTower hw
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have hvA := isAdmissibleSubst_of_isAutFixingOrigin hv
    have hsA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA hvA
    have hw' : (fun m => subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)) =
        fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
      funext m; rw [subst_eq_comp hA, subst_eq_comp hwA]
    rw [hw'] at hfib ⊢
    have hev : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m))) x =
        evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) (evalPoint w x) := fun x hx => evalPoint_comp hwA hsA hx
    obtain ⟨f₁, hf₁, rfl⟩ := ih f hf fun x y hx hy hxy =>
      hfib x y hx hy (by rw [hev x hx, hev y hy, hxy])
    have hf1 : ∀ b b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) b =
        evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) b' → Desingularization.NonarchimedeanAnalysis.evalTsum b f₁ = Desingularization.NonarchimedeanAnalysis.evalTsum b' f₁ := by
      intro b b' hb hb' hbb
      obtain ⟨x, hx, rfl⟩ := exists_evalPoint_eq_of_isArtinSchreierTower hT hQ hw hb
      obtain ⟨y, hy, rfl⟩ := exists_evalPoint_eq_of_isArtinSchreierTower hT hQ hw hb'
      rw [← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.evalTsum_comp hwA hx hf₁, ← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.evalTsum_comp hwA hy hf₁]
      exact hfib x y hx hy (by rw [hev x hx, hev y hy, hbb])
    have hcD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Pi.single a π : Fin j → Q) := fun m => by
      by_cases h : m = a
      · subst h; simpa using hπ1
      · simp [h]
    have htr : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) f₁ = f₁ := by
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) f₁ - f₁) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hcD hf₁) hf₁
      refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_surjective_norm hQ.onto hb fun b hb' => ?_)
      show Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (Pi.single a π)) f₁ - f₁) = 0
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hcD hf₁) hf₁, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hcD hb' hf₁, sub_eq_zero]
      refine hf1 _ b (inOpenUnitPolydisc_single_add a hπ1 hb') hb' ?_
      rw [evalPoint_comp hA hvA (inOpenUnitPolydisc_single_add a hπ1 hb'), evalPoint_comp hA hvA hb', evalPoint_artinSchreierSubst_single_add a hπ1 hb']
    obtain ⟨f₂, hf₂, rfl⟩ := exists_eq_comp_artinSchreierSubst_of_comp_translateCoord a hπ0 hπ1 hf₁ htr
    obtain ⟨u, hu, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hbu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf₂
    refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂, hbu, ?_⟩
    have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m))) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) =
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂)) :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hwA hsA le_rfl zero_lt_one hbu).symm
    have e2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂)) :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA hvA le_rfl zero_lt_one hbu).symm
    have e3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) = f₂ := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hvA hu le_rfl zero_lt_one hf₂, funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    rw [e1, e2, e3]

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate

end ArtinSchreierTowerPoints

section PolydiscAutomorphismEvaluation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma evalTsum_comp_of_isPolydiscAutomorphism {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint δ a) f := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ1 ρ2) δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left _ _)
  have hr' : ∀ m, ‖a m‖ ≤ max ρ1 ρ2 := fun m => (hr m).trans (le_max_right _ _)
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA' (le_max_of_le_left h10) (max_lt h11 h21) hr' hf

lemma inOpenUnitPolydisc_evalPoint {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalPoint δ a) := by
  obtain ⟨ρ1, h10, h11, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ1 ρ2) δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA (le_max_left _ _)
  have hr' : ∀ m, ‖a m‖ ≤ max ρ1 ρ2 := fun m => (hr m).trans (le_max_right _ _)
  exact fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA' (le_max_of_le_left h10) (max_lt h11 h21).le hr' m).trans_lt
    (max_lt h11 h21)

theorem evalTsum_eq_iff_exists_evalPoint_eq {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m)) (hw0 : ∀ m, constantCoeff (w m) = 0)
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) {D : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)}
    (hD : ∀ δ ∈ D, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m) {N : ℕ} (hN : D.encard = N)
    (hfib : ∀ z : Fin j → Q, {x | InOpenUnitPolydisc x ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (w m) = z m}.encard ≤ N)
    {a a' : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (w m)) ↔ ∃ δ ∈ D, a' = evalPoint δ a := by
  constructor
  · intro h
    set F := {x : Fin j → Q | InOpenUnitPolydisc x ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (w m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)} with hF
    set O := (fun δ => evalPoint δ a) '' D with hO
    have hOF : O ⊆ F := by
      rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨inOpenUnitPolydisc_evalPoint (hD δ hδ).1 ha, fun m => ?_⟩
      rw [← evalTsum_comp_of_isPolydiscAutomorphism (hD δ hδ).1 ha (hwI m).hasBoundedCoeffs, (hD δ hδ).2 m]
    have hinj : Set.InjOn (fun δ => evalPoint δ a) D := fun δ hδ δ' hδ' he =>
      polydiscAutomorphism_eq_of_evalTsum_eq hwI hw0 hJ (hD δ hδ).1 (hD δ' hδ').1 (hD δ hδ).2 (hD δ' hδ').2 ha
        (fun m => congrFun he m)
    have hOenc : O.encard = N := by rw [hO, hinj.encard_image, hN]
    have hFle : F.encard ≤ N := hfib _
    have hOfin : O.Finite := Set.finite_of_encard_eq_coe hOenc
    have hFO : O = F := hOfin.eq_of_subset_of_encard_le hOF (by rw [hOenc]; exact hFle)
    have hmem : a' ∈ F := ⟨ha', fun m => (h m).symm⟩
    rw [← hFO] at hmem
    obtain ⟨δ, hδ, e⟩ := hmem
    exact ⟨δ, hδ, e.symm⟩
  · rintro ⟨δ, hδ, rfl⟩ m
    rw [← evalTsum_comp_of_isPolydiscAutomorphism (hD δ hδ).1 ha (hwI m).hasBoundedCoeffs, (hD δ hδ).2 m]

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate

end PolydiscAutomorphismEvaluation

section InvariantsBaseChange

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ArtinSchreierTower Desingularization.LogResolution.FiberSystems.TranslateCoordinate

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem invariantsBaseChange_of_towerProperties {p : ℕ} [Fact p.Prime] (hT : TowerProperties.{u} p) : InvariantsBaseChange.{u} p := by
  intro j P _ _ _ hP Δ ρ r w hρ hΔ hw hcard hinv Q _ _ i hQ hi
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  have hwA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := isAdmissibleSubst_of_isArtinSchreierTower hw
  have hwδ : ∀ δ ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (w m) = w m := fun δ hδ m =>
    ((hinv (w m) (hwA m).1.hasBoundedCoeffs).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, by rw [subst_eq_comp hwA, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]⟩) δ hδ
  have hTP := hT j P hP r w hw
  have hw' : IsArtinSchreierTower p r (fun m => map i (w m)) := (hTP.2.2.2 Q i hi).1
  have hfibQ := (hTP.2.2.2 Q i hi).2.1
  have hTQ := hT j Q hQ r _ hw'
  have hD : ∀ δ' ∈ (fun δ m => map i (δ m)) '' Δ,
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (map i (w m)) = map i (w m) := by
    rintro _ ⟨δ, hδ, rfl⟩
    have hA := (hΔ.aut δ hδ).1
    obtain ⟨ρ1, h10, h11, hAd⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
    refine ⟨QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map i hi hA, fun m => ?_⟩
    rw [← QuotientPolydiscHomogeneity.map_comp i hi hAd h10 h11 (hwA m).1.hasBoundedCoeffs, hwδ δ hδ m]
  have hinj : Set.InjOn (fun δ (m : Fin j) => map i (δ m)) Δ := by
    intro δ _ δ' _ h
    funext m
    ext I
    have := congrArg (coeff I) (congrFun h m)
    simp only [coeff_map] at this
    exact i.injective this
  have hDenc : ((fun δ (m : Fin j) => map i (δ m)) '' Δ).encard = ((p ^ r : ℕ) : ℕ∞) := by
    rw [hinj.encard_image, hcard]
  have hF := fun a a' (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') =>
    evalTsum_eq_iff_exists_evalPoint_eq (fun m => (hTQ.1.1 m).1) (fun m => (hTQ.1.1 m).2) hTQ.1.2.1 hD hDenc hfibQ ha ha'
  refine ⟨fun f hf => ⟨fun hinvf => ?_, ?_⟩, fun a a' ha ha' => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := exists_eq_comp_of_isArtinSchreierTower hT hQ hw' f hf fun x y hx hy hxy => by
      obtain ⟨δ, hδ, rfl⟩ := (hF x y hx hy).1 (fun m => congrFun hxy m)
      rw [← evalTsum_comp_of_isPolydiscAutomorphism (hD δ hδ).1 hx hf, hinvf δ hδ]
    exact ⟨g, hg, (subst_eq_comp (isAdmissibleSubst_of_isArtinSchreierTower hw') g).symm⟩
  · rintro ⟨g, hg, rfl⟩ δ hδ
    rw [subst_eq_comp (isAdmissibleSubst_of_isArtinSchreierTower hw')]
    obtain ⟨ρ1, h10, h11, hAd⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism (hD δ hδ).1
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le (isAdmissibleSubst_of_isArtinSchreierTower hw') h10) h10 h11 hg]
    congr 1
    funext m
    exact (hD δ hδ).2 m
  · rw [hF a a' ha ha']
    constructor
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, e⟩
      exact ⟨δ, hδ, fun m => congrFun e m⟩
    · rintro ⟨δ, hδ, e⟩
      exact ⟨_, ⟨δ, hδ, rfl⟩, funext e⟩

end Desingularization.LogResolution.FiberSystems

end InvariantsBaseChange
