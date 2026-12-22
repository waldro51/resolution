module

public import Desingularization.CompleteValuedFields.NewtonConvergence
public import Desingularization.CompleteValuedFields.NormIntegralElements
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

section SmoothZerosSeparable

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPolynomial

section
variable {E C : Type*} [CommRing E] [CommRing C] [Algebra E C] {j : ℕ}

theorem aeval_add_of_mul_eq_zero (y x : Fin j → C) (hx : ∀ m m', x m * x m' = 0)
    (q : MvPolynomial (Fin j) E) :
    aeval (y + x) q = aeval y q + ∑ m, aeval y (pderiv m q) * x m := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X, Pi.add_apply, Derivation.leibniz, pderiv_X, smul_eq_mul,
      map_add, Pi.single_apply]
    have h1 : (∑ m, aeval y (pderiv m p) * x m) * x n = 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun m _ => by rw [mul_assoc, hx, mul_zero]
    have h2 : ∑ m, (aeval y p * aeval y (if n = m then (1 : MvPolynomial (Fin j) E) else 0) +
        y n * aeval y (pderiv m p)) * x m =
        aeval y p * x n + y n * ∑ m, aeval y (pderiv m p) * x m := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · exact Finset.sum_congr rfl fun m _ => by ring
    rw [h2]
    linear_combination h1

end

section
universe u
variable {E : Type u} [Field E] {j : ℕ} (g : Fin j → MvPolynomial (Fin j) E)

noncomputable def jacobianDet : MvPolynomial (Fin j) E := (Matrix.of fun i m => pderiv m (g i)).det

abbrev PolyQuotient := MvPolynomial (Fin j) E ⧸ Ideal.span (Set.range g)

abbrev LocalizedPolyQuotient := Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) (jacobianDet g))

noncomputable def toLocalizedQuotient : MvPolynomial (Fin j) E →ₐ[E] LocalizedPolyQuotient g :=
  (IsScalarTower.toAlgHom E (PolyQuotient g) (LocalizedPolyQuotient g)).comp (Ideal.Quotient.mkₐ E _)

theorem toLocalizedQuotient_eq_zero (i : Fin j) : toLocalizedQuotient g (g i) = 0 := by
  simp only [toLocalizedQuotient, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)), map_zero]

theorem isUnit_toLocalizedQuotient_jacobianDet : IsUnit (toLocalizedQuotient g (jacobianDet g)) := by
  show IsUnit (algebraMap (PolyQuotient g) (LocalizedPolyQuotient g) (Ideal.Quotient.mk _ (jacobianDet g)))
  exact IsLocalization.Away.algebraMap_isUnit _

theorem algHom_toLocalizedQuotient_eq_aeval {C : Type*} [CommRing C] [Algebra E C] (φ : LocalizedPolyQuotient g →ₐ[E] C)
    (q : MvPolynomial (Fin j) E) : φ (toLocalizedQuotient g q) = aeval (fun m => φ (toLocalizedQuotient g (X m))) q := by
  rw [← AlgHom.comp_apply, MvPolynomial.aeval_unique (φ.comp (toLocalizedQuotient g))]; rfl

theorem localizedPolyQuotient_algHom_ext {C : Type*} [CommRing C] [Algebra E C] {φ₁ φ₂ : LocalizedPolyQuotient g →ₐ[E] C}
    (h : ∀ m, φ₁ (toLocalizedQuotient g (X m)) = φ₂ (toLocalizedQuotient g (X m))) : φ₁ = φ₂ := by
  have h1 : φ₁.comp (toLocalizedQuotient g) = φ₂.comp (toLocalizedQuotient g) := MvPolynomial.algHom_ext h
  have h2 : φ₁.comp (IsScalarTower.toAlgHom E (PolyQuotient g) (LocalizedPolyQuotient g)) =
      φ₂.comp (IsScalarTower.toAlgHom E (PolyQuotient g) (LocalizedPolyQuotient g)) := by
    apply Ideal.Quotient.algHom_ext
    exact h1
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span (Set.range g)) (jacobianDet g)))
  exact congrArg AlgHom.toRingHom h2

theorem formallyUnramified_localizedPolyQuotient : Algebra.FormallyUnramified E (LocalizedPolyQuotient g) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI φ₁ φ₂ e
  apply localizedPolyQuotient_algHom_ext
  intro m0
  let y : Fin j → C := fun m => φ₂ (toLocalizedQuotient g (X m))
  let x : Fin j → C := fun m => φ₁ (toLocalizedQuotient g (X m)) - φ₂ (toLocalizedQuotient g (X m))
  have hxI : ∀ m, x m ∈ I := by
    intro m
    have := congrArg (fun φ => φ (toLocalizedQuotient g (X m))) e
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.1 this
  have hxx : ∀ m m', x m * x m' = 0 := by
    intro m m'
    have : x m * x m' ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul (hxI m) (hxI m')
    rw [hI] at this; exact this
  have hsum : ∀ i, ∑ m, aeval y (pderiv m (g i)) * x m = 0 := by
    intro i
    have := aeval_add_of_mul_eq_zero y x hxx (g i)
    have e1 : aeval (y + x) (g i) = φ₁ (toLocalizedQuotient g (g i)) := by
      have hyx : y + x = fun m => φ₁ (toLocalizedQuotient g (X m)) := by funext m; simp [y, x]
      rw [algHom_toLocalizedQuotient_eq_aeval g φ₁, hyx]
    have e2 : aeval y (g i) = φ₂ (toLocalizedQuotient g (g i)) := (algHom_toLocalizedQuotient_eq_aeval g φ₂ _).symm
    rw [e1, e2, toLocalizedQuotient_eq_zero, map_zero, map_zero, zero_add] at this
    exact this.symm
  set M : Matrix (Fin j) (Fin j) C := Matrix.of fun i m => aeval y (pderiv m (g i)) with hM
  have hdet : IsUnit M.det := by
    have : M.det = φ₂ (toLocalizedQuotient g (jacobianDet g)) := by
      rw [algHom_toLocalizedQuotient_eq_aeval g φ₂]; unfold jacobianDet; rw [AlgHom.map_det]; rfl
    rw [this]; exact (isUnit_toLocalizedQuotient_jacobianDet g).map φ₂
  have hMx : M.mulVec x = 0 := funext fun i => hsum i
  have hx0 : ∀ m, x m = 0 := by
    have := congrArg (fun v => M.adjugate.mulVec v) hMx
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    intro m
    have h := congrFun this m
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    exact (hdet.mul_right_eq_zero).1 h
  have := hx0 m0
  simp only [x, sub_eq_zero] at this
  exact this

noncomputable def evalAtSmoothZero {P : Type*} [Field P] [Algebra E P] (a : Fin j → P)
    (ha : ∀ i, aeval a (g i) = 0)
    (hJ : (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0) : LocalizedPolyQuotient g →ₐ[E] P :=
  IsLocalization.liftAlgHom (M := Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span (Set.range g)) (jacobianDet g)))
    (f := Ideal.Quotient.liftₐ (Ideal.span (Set.range g)) (aeval a) (fun q hq => by
      have : Ideal.span (Set.range g) ≤ RingHom.ker (aeval a : MvPolynomial (Fin j) E →ₐ[E] P) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact (RingHom.mem_ker).2 (ha i)
      exact (RingHom.mem_ker).1 (this hq)))
    (by
      rintro ⟨_, n, rfl⟩
      show IsUnit ((Ideal.Quotient.liftₐ _ _ _) ((Ideal.Quotient.mk _ (jacobianDet g)) ^ n))
      rw [map_pow]
      apply IsUnit.pow
      simp only [Ideal.Quotient.liftₐ_apply]
      rw [isUnit_iff_ne_zero]
      erw [Ideal.Quotient.lift_mk]
      unfold jacobianDet
      change (aeval a) (Matrix.of fun i m => pderiv m (g i)).det ≠ 0
      rw [AlgHom.map_det]
      exact hJ)

theorem evalAtSmoothZero_X {P : Type*} [Field P] [Algebra E P] (a : Fin j → P) (ha hJ) (m : Fin j) :
    evalAtSmoothZero g a ha hJ (toLocalizedQuotient g (X m)) = a m := by
  simp [evalAtSmoothZero, toLocalizedQuotient, IsLocalization.lift_eq]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem setOf_smooth_zeros_finite_and_isSeparable {P : Type*} [Field P] [Algebra E P] :
    {a : Fin j → P | (∀ i, aeval a (g i) = 0) ∧
      (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0}.Finite ∧
    ∀ a : Fin j → P, (∀ i, aeval a (g i) = 0) →
      (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0 → ∀ m, IsSeparable E (a m) := by
  haveI := formallyUnramified_localizedPolyQuotient g
  haveI : Module.Finite E (LocalizedPolyQuotient g) := Algebra.FormallyUnramified.finite_of_free E (LocalizedPolyQuotient g)
  haveI : Algebra.FormallyEtale E (LocalizedPolyQuotient g) := Algebra.FormallyEtale.of_formallyUnramified_of_field E _
  refine ⟨?_, ?_⟩
  · let F : {a : Fin j → P | (∀ i, aeval a (g i) = 0) ∧
        (Matrix.of fun i m => aeval a (pderiv m (g i))).det ≠ 0} → (LocalizedPolyQuotient g →ₐ[E] P) :=
      fun a => evalAtSmoothZero g a.1 a.2.1 a.2.2
    have hF : Function.Injective F := by
      intro a b hab
      apply Subtype.ext; funext m
      have := congrArg (fun φ => φ (toLocalizedQuotient g (X m))) hab
      simp only [F, evalAtSmoothZero_X] at this
      exact this
    haveI := Finite.of_injective F hF
    exact Set.toFinite _
  · intro a ha hJ m
    let φ := evalAtSmoothZero g a ha hJ
    haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have h1 : a m = Ideal.kerLiftAlg φ (Ideal.Quotient.mk _ (toLocalizedQuotient g (X m))) := by
      rw [Ideal.kerLiftAlg_mk, evalAtSmoothZero_X]
    rw [h1]
    exact (isSeparable_map_iff _ (Ideal.kerLiftAlg_injective φ)).2
      (Algebra.IsSeparable.isSeparable E _)

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

end SmoothZerosSeparable

namespace Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros

open MvPowerSeries

section
variable {E P : Type*} [Field E] [NormedField P] [IsUltrametricDist P] [Algebra E P] {j : ℕ}

theorem evalTsum_map_coe_eq_aeval (g : MvPolynomial (Fin j) E) (a : Fin j → P) :
    evalTsum a (MvPowerSeries.map (algebraMap E P) (g : MvPowerSeries (Fin j) E)) =
      MvPolynomial.aeval a g := by
  rw [evalTsum_eq_tsum, tsum_eq_sum (s := g.support)]
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [coeff_map, MvPolynomial.coeff_coe]
    rfl
  · intro I hI
    rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, map_zero,
      zero_mul]

theorem formalPartialDeriv_coe (g : MvPolynomial (Fin j) E) (m : Fin j) :
    formalPartialDeriv m (g : MvPowerSeries (Fin j) E) = ((MvPolynomial.pderiv m g : MvPolynomial (Fin j) E) :
      MvPowerSeries (Fin j) E) := by
  ext I
  rw [coeff_formalPartialDeriv, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_pderiv]
  push_cast; ring

end

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {j : ℕ}

theorem exists_mvPolynomial_coeff_approx (f : MvPowerSeries (Fin j) E) (hf : IsRestricted f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : MvPolynomial (Fin j) E, ∀ I, ‖AddMonoidAlgebra.coeff g I‖ ≤ ‖coeff I f‖ ∧
      ‖coeff I f - AddMonoidAlgebra.coeff g I‖ < ε := by
  classical
  let S := (hf ε hε).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I f), fun I => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' S I]
  split_ifs with h
  · exact ⟨le_rfl, by rw [sub_self, norm_zero]; exact hε⟩
  · have h' : ‖coeff I f‖ < ε := by
      by_contra hh
      exact h ((Set.Finite.mem_toFinset _).2 (not_lt.1 hh))
    exact ⟨by rw [norm_zero]; exact norm_nonneg _, by rwa [sub_zero]⟩

end

section
variable {P : Type*} [NormedField P] [IsUltrametricDist P]

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → P) {M δ : ℝ} (hM : 1 ≤ M)
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ δ * M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i := by ring
    rw [e]
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hpy : ‖∏ i ∈ s, y i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖y i‖ ≤ ∏ _i ∈ s, M := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun i _ => hy i
        _ = M ^ s.card := Finset.prod_const _
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x a‖ * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ M * (δ * M ^ s.card) :=
            mul_le_mul (hx a) ih (norm_nonneg _) hM0
        _ = δ * M ^ (s.card + 1) := by ring
    · rw [norm_mul]
      calc ‖x a - y a‖ * ‖∏ i ∈ s, y i‖ ≤ δ * M ^ s.card :=
            mul_le_mul (hxy a) hpy (norm_nonneg _) hδ
        _ ≤ δ * M ^ (s.card + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hM (Nat.le_succ _)) hδ

theorem norm_det_sub_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n P) {M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hA : ∀ i k, ‖A i k‖ ≤ M) (hB : ∀ i k, ‖B i k‖ ≤ M)
    (hAB : ∀ i k, ‖A i k - B i k‖ ≤ δ) : ‖A.det - B.det‖ ≤ δ * M ^ Fintype.card n := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro σ _
  rw [← smul_sub]
  have hp := norm_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) hM hδ
    (fun i => hA _ _) (fun i => hB _ _) (fun i => hAB _ _)
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul]; exact hp
  · rw [Units.neg_smul, one_smul, norm_neg]; exact hp

end

end Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros
