module

public import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
public import Desingularization.LogResolution.UniformizationStates.PolynomialActions
public import Desingularization.CompleteValuedFields.FormalPartialDeriv
public import Desingularization.ReductionOrder.TaylorExpansion
public import Desingularization.LogResolution.IsometricExtensions.DerivativeDefect
public import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation

@[expose] public section

section PIndependentExpansion

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion
open MvPowerSeries

section
variable {n : ℕ} {P : Type u} [NormedField P]

abbrev MvSeries (n : ℕ) (P : Type u) [NormedField P] := MvPowerSeries (Fin n) P

lemma eval_map_C (β : Fin n → MvSeries n P) (q : MvPolynomial (Fin n) P) :
    MvPolynomial.eval β (MvPolynomial.map (C : P →+* MvSeries n P) q) = MvPolynomial.aeval β q := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; rfl

lemma pderiv_eval (β : Fin n → MvSeries n P) (G : MvPolynomial (Fin n) (MvSeries n P))
    (hG : ∀ I l, pderiv (R := P) l (G.coeff I) = 0) (l : Fin n) :
    pderiv (R := P) l (MvPolynomial.eval β G) =
      ∑ a, MvPolynomial.eval β (MvPolynomial.pderiv a G) * pderiv (R := P) l (β a) := by
  classical
  have mono : ∀ (I : Fin n →₀ ℕ) (c : MvSeries n P), pderiv (R := P) l c = 0 →
      pderiv (R := P) l (MvPolynomial.eval β (MvPolynomial.monomial I c)) =
        ∑ a, MvPolynomial.eval β (MvPolynomial.pderiv a (MvPolynomial.monomial I c)) *
          pderiv (R := P) l (β a) := by
    intro I c hc
    have e : MvPolynomial.monomial I c =
        MvPolynomial.C c * MvPolynomial.map (C : P →+* MvSeries n P) (MvPolynomial.monomial I 1) := by
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
    have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.pderiv_aeval β (MvPolynomial.monomial I 1) l
    rw [e, map_mul, MvPolynomial.eval_C, eval_map_C, Derivation.leibniz, hc, smul_zero, add_zero,
      smul_eq_mul, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_map, map_mul, MvPolynomial.eval_C,
      eval_map_C, mul_assoc]
  conv_lhs => rw [MvPolynomial.as_sum G]
  conv_rhs => enter [2, a]; rw [MvPolynomial.as_sum G]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ => mono I _ (hG I l)

end
section
variable {n : ℕ} {P : Type u} [NormedField P]

lemma eq_zero_of_sum_mul_eq_zero_of_isUnit_det (M : Matrix (Fin n) (Fin n) (MvSeries n P)) (hM : IsUnit M.det) (v : Fin n → MvSeries n P)
    (h : ∀ l, ∑ a, v a * M a l = 0) : v = 0 := by
  have h0 : Matrix.vecMul v M = 0 := funext fun l => h l
  have : v = Matrix.vecMul (Matrix.vecMul v M) M⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hM, Matrix.vecMul_one]
  rw [this, h0, Matrix.zero_vecMul]

lemma eq_zero_of_mul_natCast_eq_zero (p : ℕ) [CharP P p] {m : ℕ} (h0 : 0 < m) (hm : m < p) (c : MvSeries n P)
    (h : c * (m : MvSeries n P) = 0) : c = 0 := by
  have hm' : (m : P) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff P p]; exact fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)
  have e : (m : MvSeries n P) = C (m : P) := by simp
  have := congrArg (· * C ((m : P)⁻¹)) h
  simp only [e, mul_assoc, ← map_mul, mul_inv_cancel₀ hm', map_one, mul_one, zero_mul] at this
  exact this

theorem eq_zero_of_eval_eq_zero_of_isUnit_det (p : ℕ) [CharP P p] (β : Fin n → MvSeries n P)
    (hdet : IsUnit (Matrix.of fun a l => pderiv (R := P) l (β a)).det) :
    ∀ (N : ℕ) (G : MvPolynomial (Fin n) (MvSeries n P)), (∀ I l, pderiv (R := P) l (G.coeff I) = 0) →
      (∀ I ∈ G.support, ∀ a, I a < p) → (∀ I ∈ G.support, I.degree < N) →
      MvPolynomial.eval β G = 0 → G = 0 := by
  classical
  intro N
  induction N with
  | zero =>
    intro G _ _ hN _
    refine MvPolynomial.ext _ _ fun I => ?_
    rw [MvPolynomial.coeff_zero, Finsupp.zero_apply]; by_contra h
    exact absurd (hN I (MvPolynomial.mem_support_iff.2 h)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro G hG hp hN h0
    have hv : ∀ a, MvPolynomial.eval β (MvPolynomial.pderiv a G) = 0 := by
      have := eq_zero_of_sum_mul_eq_zero_of_isUnit_det _ hdet (fun a => MvPolynomial.eval β (MvPolynomial.pderiv a G)) fun l => by
        simp only [Matrix.of_apply]; rw [← pderiv_eval β G hG l, h0, map_zero]
      exact fun a => congrFun this a
    have hd : ∀ a, MvPolynomial.pderiv a G = 0 := by
      intro a
      refine ih _ (fun I l => ?_) (fun I hI b => ?_) (fun I hI => ?_) (hv a)
      · rw [MvPolynomial.coeff_pderiv, Derivation.leibniz, hG, smul_zero, add_zero]
        have : (I a + 1 : MvSeries n P) = ((I a + 1 : ℕ) : MvSeries n P) := by push_cast; rfl
        rw [this, Derivation.map_natCast, smul_zero]
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hI
        have hs := left_ne_zero_of_mul hI
        have := hp _ (MvPolynomial.mem_support_iff.2 hs) b
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        omega
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hI
        have hs := left_ne_zero_of_mul hI
        have := hN _ (MvPolynomial.mem_support_iff.2 hs)
        rw [map_add, Finsupp.degree_single] at this
        omega
    have hsupp : ∀ I ∈ G.support, I = 0 := by
      intro I hI
      by_contra hne
      obtain ⟨a, ha⟩ : ∃ a, I a ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
      have hle : Finsupp.single a 1 ≤ I := by
        intro b; by_cases hb : b = a
        · subst hb; simp; omega
        · simp [Ne.symm hb]
      have hc := MvPolynomial.coeff_pderiv (i := a) G (I - Finsupp.single a 1)
      rw [hd a, MvPolynomial.coeff_zero, Finsupp.zero_apply, tsub_add_cancel_of_le hle] at hc
      have hIa : (I - Finsupp.single a 1 : Fin n →₀ ℕ) a + 1 = I a := by
        simp; omega
      have hc' : G.coeff I * ((I a : ℕ) : MvSeries n P) = 0 := by
        rw [← hIa]; push_cast; exact hc.symm
      exact MvPolynomial.mem_support_iff.1 hI
        (eq_zero_of_mul_natCast_eq_zero p (Nat.pos_of_ne_zero ha) (hp I hI a) _ hc')
    have hC : G = MvPolynomial.C (G.coeff 0) := by
      refine MvPolynomial.ext _ _ fun I => ?_
      rw [MvPolynomial.coeff_C]
      by_cases hI : I = 0
      · subst hI; simp
      · rw [if_neg (Ne.symm hI)]
        by_contra h; exact hI (hsupp I (MvPolynomial.mem_support_iff.2 h))
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]

end
section
variable {n : ℕ} {P : Type u} [NormedField P] {F : Type u} [Field F]

theorem eq_zero_of_sum_evalMonomial_mul_pow_eq_zero (p : ℕ) [Fact p.Prime] [CharP P p] (T : F →+* MvSeries n P) (ι : F →+* P)
    (hT : ∀ x, constantCoeff (T x) = ι x) (tt : Fin n → F)
    (hdet : IsUnit (Matrix.of fun a l => pderiv (R := P) l (T (tt a))).det)
    (a : (Fin n → Fin p) → F) (h : ∑ I, Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial tt I * a I ^ p = 0) : a = 0 := by
  classical
  let e : (Fin n → Fin p) → (Fin n →₀ ℕ) := fun I => Finsupp.equivFunOnFinite.symm fun i => (I i : ℕ)
  have he_app : ∀ I i, e I i = (I i : ℕ) := fun I i => by simp [e]
  have he : Function.Injective e := by
    intro I J hImageEq; funext i; apply Fin.ext
    have := congrArg (fun f => f i) hImageEq; simpa [he_app] using this
  let G : MvPolynomial (Fin n) (MvSeries n P) := ∑ I, MvPolynomial.monomial (e I) (T (a I) ^ p)
  have hcoeff : ∀ J, G.coeff J = ∑ I, if e I = J then T (a I) ^ p else 0 := by
    intro J; simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hcI : ∀ I, G.coeff (e I) = T (a I) ^ p := by
    intro I
    rw [hcoeff, Finset.sum_eq_single I (fun J _ hJ => if_neg (fun h' => hJ (he h')))
      (by simp), if_pos rfl]
  have hsupp : ∀ J ∈ G.support, ∃ I, e I = J := by
    intro J hJ
    by_contra hne; push Not at hne
    apply MvPolynomial.mem_support_iff.1 hJ
    rw [hcoeff]; exact Finset.sum_eq_zero fun I _ => if_neg (hne I)
  have hev : MvPolynomial.eval (fun i => T (tt i)) G = 0 := by
    have h' := congrArg T h
    rw [map_zero, map_sum] at h'
    rw [← h']
    simp only [G, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial, map_prod, mul_comm]
    simp only [he_app, map_pow]
  have hG0 : G = 0 := by
    refine eq_zero_of_eval_eq_zero_of_isUnit_det p (fun i => T (tt i)) hdet
      ((Finset.univ.sup fun I => (e I).degree) + 1) G ?_ ?_ ?_ hev
    · intro J l; rw [hcoeff, map_sum]; refine Finset.sum_eq_zero fun I _ => ?_
      split_ifs
      · rw [Derivation.leibniz_pow, nsmul_eq_mul, ← map_natCast (C : P →+* MvSeries n P), CharP.cast_eq_zero,
          map_zero, zero_mul]
      · exact map_zero _
    · intro J hJ b
      obtain ⟨I, rfl⟩ := hsupp J hJ
      rw [he_app]; exact (I b).2
    · intro J hJ
      obtain ⟨I, rfl⟩ := hsupp J hJ
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun I => (e I).degree) (Finset.mem_univ I))
  funext I
  have h1 := hcI I
  rw [hG0, MvPolynomial.coeff_zero, Finsupp.zero_apply] at h1
  have h2 := congrArg constantCoeff h1
  rw [map_zero, map_pow, hT] at h2
  exact (map_eq_zero ι).1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h2.symm)

end
section
variable {n : ℕ} {F : Type u} [Field F]

theorem exists_eq_sum_evalMonomial_mul_pow_of_pIndependent (p : ℕ) [Fact p.Prime] [CharP F p] (u tt : Fin n → F)
    (hu : ∀ x : F, ∃ a : (Fin n → Fin p) → F, x = ∑ I, Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial u I * a I ^ p)
    (hind : ∀ a : (Fin n → Fin p) → F, ∑ I, Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial tt I * a I ^ p = 0 → a = 0) :
    ∀ x : F, ∃ c : (Fin n → Fin p) → F, x = ∑ I, Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial tt I * c I ^ p := by
  classical
  let K0 : Subfield F := (frobenius F p).fieldRange
  have hK0 : ∀ c : K0, ∃ y : F, (c : F) = y ^ p := fun c => by
    obtain ⟨y, hy⟩ := c.2; exact ⟨y, hy.symm⟩
  have hpow : ∀ y : F, y ^ p ∈ K0 := fun y => ⟨y, rfl⟩
  let bt : (Fin n → Fin p) → F := fun I => Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial tt I
  let bu : (Fin n → Fin p) → F := fun I => Desingularization.LogResolution.AlgClosedValuedFields.evalMonomial u I
  have hli : LinearIndependent K0 bt := by
    rw [Fintype.linearIndependent_iff]
    intro g hg I
    choose y hy using fun I => hK0 (g I)
    have : y = 0 := hind y (by
      rw [← hg]; refine Finset.sum_congr rfl fun J _ => ?_
      rw [Subfield.smul_def, hy, smul_eq_mul, mul_comm])
    apply Subtype.ext
    rw [hy, this, Pi.zero_apply, zero_pow (Fact.out : p.Prime).ne_zero]; rfl
  have hspan : Submodule.span K0 (Set.range bu) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, ha⟩ := hu x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun I => ⟨a I ^ p, hpow _⟩, ?_⟩
    rw [ha]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]
  have : Module.Finite K0 F := ⟨⟨Finset.univ.image bu, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan⟩⟩
  have hcard : Fintype.card (Fin n → Fin p) = Module.finrank K0 F := by
    refine le_antisymm hli.fintype_card_le_finrank ?_
    have := finrank_range_le_card (R := K0) bu
    unfold Set.finrank at this; rwa [hspan, finrank_top] at this
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  intro x
  have hx : x ∈ Submodule.span K0 (Set.range bt) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K0).1 hx
  choose y hy using fun I => hK0 (c I)
  refine ⟨y, ?_⟩
  rw [← hc]; refine Finset.sum_congr rfl fun J _ => ?_
  rw [Subfield.smul_def, hy, smul_eq_mul, mul_comm]

end
end Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion

end PIndependentExpansion

section BaseCoordinateImage

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma coord_mem_baseField (Y : DescentLevel p η t (j + 1) hj .flat) (m : Fin (j + 1)) : t (Fin.castLE hj m) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, show ((Fin.castLE hj m : Fin n) : ℕ) < j + 1
    from m.2, rfl⟩

noncomputable def baseCoordImage (Y : DescentLevel p η t (j + 1) hj .flat) (m : Fin (j + 1)) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj m)), Y.T.B₀_le _ (coord_mem_baseField Y m)⟩

lemma coe_baseCoordImage (Y : DescentLevel p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    ((baseCoordImage Y m : Y.T.K') : P) = η (t (Fin.castLE hj m)) := rfl

theorem exists_eq_sum_evalMonomial_baseCoordImage_mul_pow [Fact p.Prime] [CharP P p] (Y : DescentLevel p η t (j + 1) hj .flat)
    (hβ : ∀ m, Y.tay' (baseCoordImage Y m) = Y.β' m) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β')) :
    ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial (baseCoordImage Y) I * c I ^ p := by
  have : CharP Y.T.K' p := Subfield.charP Y.T.K' p
  have hdet : IsUnit (Matrix.of fun a l => pderiv (R := P) l (Y.tay' (baseCoordImage Y a))).det := by
    have e : (Matrix.of fun a l => pderiv (R := P) l (Y.tay' (baseCoordImage Y a))).det = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β' := by
      simp only [hβ, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
    rw [e, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact hJ.1
  exact exists_eq_sum_evalMonomial_mul_pow_of_pIndependent p Y.T.u (baseCoordImage Y) Y.T.opb.1 fun a ha =>
    eq_zero_of_sum_evalMonomial_mul_pow_eq_zero p Y.tay' Y.T.K'.subtype Y.tay'_c (baseCoordImage Y) hdet a ha

end
end Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion

end BaseCoordinateImage

section HasseExpansion

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.NilpotentDerivations.TaylorFlow

section
variable {n : ℕ} {R : Type u} [NormedField R]

noncomputable def hasseExpansion : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R →+* MvPowerSeries (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) :=
  (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (σ := Fin n) (τ := Fin n) (R := R)).toRingHom.comp (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (σ := Fin n) (R := R)).toRingHom

lemma coeff_hasseExpansion (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) (I : Fin n →₀ ℕ) : coeff I (hasseExpansion f) = hasseDeriv I f := by
  ext J
  show coeff J (coeff I (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion f))) = _
  rw [Desingularization.NilpotentDerivations.TaylorFlow.coeff_coeff_curryRingEquiv, Desingularization.NilpotentDerivations.TaylorFlow.coeff_taylorExpansion]
  rfl

lemma hasseDeriv_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) : hasseDeriv 0 f = f := by
  ext J
  show (∏ s, ((J s + (0 : Fin n →₀ ℕ) s).choose ((0 : Fin n →₀ ℕ) s) : R)) * coeff (J + 0) f = coeff J f
  simp

lemma hasseExpansion_X (i : Fin n) : hasseExpansion (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) = C (X i) + X i := by
  classical
  ext I J
  show coeff J (coeff I (Desingularization.NilpotentDerivations.TaylorFlow.curryRingEquiv (Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R)))) = _
  rw [Desingularization.NilpotentDerivations.TaylorFlow.coeff_coeff_curryRingEquiv, Desingularization.NilpotentDerivations.TaylorFlow.taylorExpansion_X, map_add, map_add, map_add, coeff_X, coeff_X, coeff_C, coeff_X,
    Desingularization.NilpotentDerivations.TaylorFlow.single_inl_eq_sumExponentEquiv_symm, Desingularization.NilpotentDerivations.TaylorFlow.single_inr_eq_sumExponentEquiv_symm]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have hs : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
  by_cases hI : I = 0 <;> by_cases hJ : J = Finsupp.single i 1 <;> by_cases hJ0 : J = 0 <;>
    by_cases hIs : I = Finsupp.single i 1 <;> simp_all [coeff_X, coeff_one, eq_comm]

lemma norm_coeff_hasseDeriv_le [IsUltrametricDist R] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R) (I J : Fin n →₀ ℕ) :
    ‖coeff J (hasseDeriv I f)‖ ≤ ‖coeff (J + I) f‖ := by
  show ‖(∏ s, ((J s + I s).choose (I s) : R)) * coeff (J + I) f‖ ≤ _
  rw [norm_mul, norm_prod]
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun s _ => IsUltrametricDist.norm_natCast_le_one R _) (norm_nonneg _)).trans (by rw [one_mul])

lemma hasBoundedCoeffs_hasseDeriv [IsUltrametricDist R] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n R} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Fin n →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I f) := by
  obtain ⟨C', hC⟩ := hf
  exact ⟨C', fun J => (norm_coeff_hasseDeriv_le f I J).trans (hC _)⟩

end
section
variable {n : ℕ} {P₀ P : Type u} [NormedField P₀] [IsUltrametricDist P₀] [NormedField P]

theorem coeff_taylor_eq_hasseDeriv (p : ℕ) [Fact p.Prime] [CharP P₀ p] [PerfectRing P₀ p] [CharP P p]
    (O : Subalgebra P₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)) (O_eq : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ξ : O →+* P)
    (L : Subfield P) (O_le : ∀ f, ξ f ∈ L) (τ : L →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (τ_c : ∀ x, constantCoeff (τ x) = x)
    (τ_X : ∀ (i : Fin n) (f : O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) = X i → τ ⟨ξ f, O_le f⟩ = C (ξ f) + X i)
    (f : O) (I : Fin n →₀ ℕ) :
    coeff I (τ ⟨ξ f, O_le f⟩) = ξ ⟨hasseDeriv I f, (O_eq _).2 (hasBoundedCoeffs_hasseDeriv ((O_eq _).1 f.2) I)⟩ := by
  classical
  have hmem : ∀ (f : O) I, hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) ∈ O :=
    fun f I => (O_eq _).2 (hasBoundedCoeffs_hasseDeriv ((O_eq _).1 f.2) I)
  let Ψ : MvPowerSeries (Fin n) O →+* MvPowerSeries (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) :=
    MvPowerSeries.map O.val.toRingHom
  have hΨ : Function.Injective Ψ := fun a b h => by
    ext I : 1
    have := congrArg (coeff I) h
    simp only [Ψ, coeff_map] at this
    exact Subtype.ext this
  let e : O → MvPowerSeries (Fin n) O := fun f I => ⟨hasseDeriv I f, hmem f I⟩
  have he : ∀ f, Ψ (e f) = hasseExpansion (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) := fun f => by
    ext I : 1
    rw [coeff_map, coeff_hasseExpansion]; rfl
  let E' : O →+* MvPowerSeries (Fin n) O :=
    { toFun := e
      map_one' := hΨ (by rw [he, map_one, Subalgebra.coe_one, map_one])
      map_mul' := fun a b => hΨ (by rw [map_mul, he, he, he, Subalgebra.coe_mul, map_mul])
      map_zero' := hΨ (by rw [he, map_zero, Subalgebra.coe_zero, map_zero])
      map_add' := fun a b => hΨ (by rw [map_add, he, he, he, Subalgebra.coe_add, map_add]) }
  let G : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := (MvPowerSeries.map ξ).comp E'
  let F : O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := τ.comp (ξ.codRestrict L O_le)
  let u : Fin n → O := fun i => ⟨X i, (O_eq _).2 ⟨1, fun J => by
    rw [coeff_X]; split_ifs <;> simp⟩⟩
  have hdec : ∀ x : O, ∃ a : (Fin n → Fin p) → O, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p := by
    intro x
    obtain ⟨g, hg, heq⟩ := DerivativeDefect.exists_eq_sum_X_pow_mul_pow_char (j := n) (p := p) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀) ((O_eq _).1 x.2)
    refine ⟨fun I => ⟨g I, (O_eq _).2 (hg I)⟩, Subtype.ext ?_⟩
    rw [heq]
    push_cast
    rfl
  have hu : ∀ i, F (u i) = G (u i) := by
    intro i
    have h1 : E' (u i) = C (u i) + X i :=
      hΨ (by rw [show E' (u i) = e (u i) from rfl, he, map_add, map_X]; simp [Ψ, u, hasseExpansion_X])
    show τ ⟨ξ (u i), O_le _⟩ = MvPowerSeries.map ξ (E' (u i))
    rw [τ_X i (u i) rfl, h1, map_add, map_C, map_X]
  have hc : ∀ x, constantCoeff (F x) = constantCoeff (G x) := by
    intro x
    show constantCoeff (τ ⟨ξ x, O_le x⟩) = constantCoeff (MvPowerSeries.map ξ (e x))
    rw [τ_c, constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply]
    show ξ x = ξ (⟨hasseDeriv 0 (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀), hmem x 0⟩ : O)
    congr 1
    exact Subtype.ext (hasseDeriv_zero (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P₀)).symm
  have key := Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis (τ := Fin n) (R := P) p u hdec F G hu hc
  exact congrArg (fun Φ => coeff I (Φ f)) key

end
end Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion

end HasseExpansion

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

lemma constantCoeff_subst_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ]
    {a : σ → MvPowerSeries τ R} (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero ha0), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, ha0 i, zero_pow hi]), smul_zero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

def baseCoord (Y : DescentLevel p η t (j + 1) hj .flat) (m : Fin (j + 1)) : Y.S.M :=
  ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩

theorem exists_taylorCompleted_eq_seriesMap [Fact p.Prime] [CharP k p] (Y : DescentLevel p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    ∃ x : Y.KKj, (x : P) = η (t (Fin.castLE hj m)) ∧ Y.tayj x = Y.S.Φ (baseCoord Y m) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : IsAlgClosed Y.P₀ := Y.big₀.ac
  let h₀ : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h₀) := ⟨_, fun I => Y.S₀.vc.contr h₀ I⟩
  let f : Y.O := ⟨Y.S₀.Φ h₀, (Y.O_eq _).2 hb⟩
  have hf : Y.ξ f = η (t (Fin.castLE hj m)) := Y.ξ_L h₀ f rfl
  refine ⟨⟨Y.ξ f, Y.O_le f⟩, hf, ?_⟩
  ext I
  rw [coeff_taylor_eq_hasseDeriv p Y.O Y.O_eq Y.ξ Y.KKj Y.O_le Y.tayj Y.tayj_c ?_ f I]
  · exact (Y.Φ_eq h₀ (baseCoord Y m) I _ rfl rfl).symm
  · intro i g hg
    have he : (⟨Y.ξ g, Y.O_le g⟩ : Y.KKj) = Y.εj i := Subtype.ext (Y.εj_eq i g hg).symm
    rw [he, Y.tayj_ε, ← Y.εj_eq i g hg]

end
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

theorem taylorImmediate_baseCoordImage [Fact p.Prime] [CharP k p] (Y : DescentLevel p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    Y.tay' (baseCoordImage Y m) = Y.β' m := by
  obtain ⟨x, hx, htx⟩ := exists_taylorCompleted_eq_seriesMap Y m
  have hxKK : (x : P) ∈ Y.T.KK := by rw [hx]; exact Y.T.L_le _
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hX : HasSubst (fun i : Fin (j + 1) => (X (Fin.castLE hj i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  have hw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun i => (Y.st.quot.1 i).2
  have hw' : HasSubst (fun i => subst (fun i : Fin (j + 1) => (X (Fin.castLE hj i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (Y.w i)) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun i => constantCoeff_X _)]; exact (Y.st.quot.1 i).2
  have hst : HasSubst Y.T.st := hasSubst_of_constantCoeff_zero fun i => by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]
  have h2 : Y.S.Φ (baseCoord Y m) = baseToAll hj (baseMap Y.S hj m) := by
    rw [BaseChangeConjugation.baseToAll_eq_rename, baseMap, BaseChangeConjugation.fiberCoeff_zero,
      BaseChangeConjugation.rename_killCompl_of_varsSubset hj (Y.S.base ⟨Fin.castLE hj m, m.2⟩)]
    rfl
  have h4 : subst Y.c (baseToAll hj (subst Y.w (Y.β' m))) = subst Y.T.st (Y.β' m) := by
    unfold baseToAll
    rw [subst_comp_subst_apply hw hX, subst_comp_subst_apply hw' hc]
    congr 1
    funext i
    rw [Y.w_eq]; rfl
  have heq : subst Y.T.st (Y.tay' (baseCoordImage Y m)) = subst Y.T.st (Y.β' m) := by
    rw [← Y.tay'_eq, ← h4, ← (Y.st.fac m).2, ← h2, ← htx, ← Y.taylor_eq_subst_coordSeries_taylorCompleted x hxKK]
    congr 1
    exact Subtype.ext hx.symm
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tay' (baseCoordImage Y m) - Y.β' m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, Y.tay'_le _⟩ (Y.st.fac m).1
  have hd : subst Y.T.st (Y.tay' (baseCoordImage Y m) - Y.β' m) = 0 := by rw [subst_sub hst, heq, sub_self]
  have hs := Y.T.st_iso _ hb
  rw [hd, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hs
  rw [← sub_eq_zero]
  ext I
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I
  rw [← hs] at this
  rw [map_zero]
  exact norm_le_zero_iff.1 this

end
end Desingularization.LogResolution.ArtinSchreierFlows.HasseExpansion
