module

public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section TsumEvaluation

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : HasBoundedCoeffs f := by
  classical
  have hfin := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hfin.toFinset, ‖coeff I f‖, fun I => ?_⟩
  have h0 := Finset.sum_nonneg (s := hfin.toFinset) (fun I _ => norm_nonneg (coeff I f))
  by_cases hI : 1 ≤ ‖coeff I f‖
  · have hm : I ∈ hfin.toFinset := by simpa using hI
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hm
    linarith
  · push Not at hI
    linarith

variable [CompleteSpace P]

lemma summable_coeff_mul_monomialEval {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Summable fun I => coeff I f * monomialEval a I := by
  apply summable_of_finite_setOf_le_norm
  intro ε hε
  apply (hf ε hε).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 : ‖monomialEval a I‖ ≤ 1 := by simpa using norm_monomialEval_le_pow_degree zero_le_one ha I
  calc ε ≤ ‖coeff I f * monomialEval a I‖ := hI
    _ ≤ ‖coeff I f‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma norm_evalTsum_sub_sum_le {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (S : Finset (σ →₀ ℕ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ I, I ∉ S → ‖coeff I f‖ ≤ ε) :
    ‖evalTsum a f - ∑ I ∈ S, coeff I f * monomialEval a I‖ ≤ ε := by
  rw [evalTsum_eq, ← (summable_coeff_mul_monomialEval ha hf).sum_add_tsum_compl (s := S), add_sub_cancel_left]
  refine norm_tsum_le_of_forall_norm_le hε fun I => ?_
  have hI : (I : σ →₀ ℕ) ∉ S := I.2
  have h1 : ‖monomialEval a I‖ ≤ 1 := by simpa using norm_monomialEval_le_pow_degree zero_le_one ha (I : σ →₀ ℕ)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hS _ hI)

end

section
variable {σ : Type} {P : Type u} [NormedField P]

lemma aeval_X_eq_coe (G : MvPolynomial σ P) :
    MvPolynomial.aeval (fun l => (X l : MvPowerSeries σ P)) G = (G : MvPowerSeries σ P) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C]; rfl
  | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p n hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.coe_mul, MvPolynomial.coe_X]

noncomputable def toMvPolynomialOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) : MvPolynomial σ P :=
  ∑ I ∈ S, MvPolynomial.monomial I (coeff I f)

open Classical in
lemma coeff_toMvPolynomialOn (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) (J : σ →₀ ℕ) :
    coeff J (toMvPolynomialOn S f : MvPowerSeries σ P) = if J ∈ S then coeff J f else 0 := by
  classical
  rw [MvPolynomial.coeff_coe, toMvPolynomialOn, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

lemma eval_toMvPolynomialOn (a : σ → P) (S : Finset (σ →₀ ℕ)) (f : MvPowerSeries σ P) :
    MvPolynomial.eval a (toMvPolynomialOn S f) = ∑ I ∈ S, coeff I f * monomialEval a I := by
  rw [toMvPolynomialOn, map_sum]
  simp only [MvPolynomial.eval_monomial]
  rfl

end
end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end TsumEvaluation

section EvalTsumApproximation

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k M P : Type u} [Field k] [Field M] [Algebra k M] [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [Algebra k P] {m : ℕ}

lemma eq_of_forall_norm_sub_le {x y : P} (h : ∀ ε : ℝ, 0 < ε → ‖x - y‖ ≤ ε) : x = y := by
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hle := h (‖x - y‖ / 2) (by linarith)
  linarith

theorem exists_eq_evalTsum_of_norm_sum_le_supNorm (ex : M →ₐ[k] MvPowerSeries (Fin m) P) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
    (hc : ∀ l, (X l : MvPowerSeries (Fin m) P) ∈ Submodule.span P (Set.range ex))
    (Q : M →* P)
    (hQ : ∀ (s : Finset M) (c : M → P), ‖∑ h ∈ s, c h * Q h‖ ≤ supNorm (∑ h ∈ s, c h • ex h)) :
    ∃ ζ : Fin m → P, (∀ l, ‖ζ l‖ ≤ 1) ∧ ∀ h, Q h = evalTsum ζ (ex h) := by
  classical
  let exM : M →* MvPowerSeries (Fin m) P := (ex : M →+* MvPowerSeries (Fin m) P).toMonoidHom
  let EX : MonoidAlgebra P M →ₐ[P] MvPowerSeries (Fin m) P := MonoidAlgebra.lift P _ M exM
  let LQ : MonoidAlgebra P M →ₐ[P] P := MonoidAlgebra.lift P P M Q
  have hEXs : ∀ h, EX (MonoidAlgebra.single h 1) = ex h := fun h => by
    simp [EX, exM, MonoidAlgebra.lift_single]
  have hLQs : ∀ h, LQ (MonoidAlgebra.single h 1) = Q h := fun h => by
    simp [LQ, MonoidAlgebra.lift_single]
  have hbd : ∀ w : MonoidAlgebra P M, ‖LQ w‖ ≤ supNorm (EX w) := fun w => by
    have e1 : LQ w = ∑ h ∈ w.coeff.support, w.coeff h * Q h := by
      simp [LQ, MonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]
    have e2 : EX w = ∑ h ∈ w.coeff.support, w.coeff h • ex h := by
      simp [EX, exM, MonoidAlgebra.lift_apply, Finsupp.sum]
    rw [e1, e2]
    exact hQ _ _
  have hspan : Submodule.span P (Set.range ex) ≤ LinearMap.range EX.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    exact ⟨MonoidAlgebra.single h 1, hEXs h⟩
  have hw : ∀ l, ∃ w : MonoidAlgebra P M, EX w = X l := fun l => by
    obtain ⟨w, hw⟩ := hspan (hc l)
    exact ⟨w, hw⟩
  choose w hw using hw
  have hζ : ∀ l, ‖LQ (w l)‖ ≤ 1 := fun l => by
    have := hbd (w l)
    rwa [hw, supNorm_X] at this
  refine ⟨fun l => LQ (w l), hζ, fun h => ?_⟩
  apply eq_of_forall_norm_sub_le
  intro ε hε
  set f := ex h with hf_def
  have hfin := hr h ε hε
  set S := hfin.toFinset with hS
  have hSc : ∀ I, I ∉ S → ‖coeff I f‖ ≤ ε := fun I hI => by
    rw [hS, Set.Finite.mem_toFinset] at hI
    simp only [Set.mem_ofPred_eq, not_le] at hI
    exact hI.le
  set G := toMvPolynomialOn S f
  have hEG : EX (MvPolynomial.aeval w G) = (G : MvPowerSeries (Fin m) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [hw]
    exact aeval_X_eq_coe G
  have hLG : LQ (MvPolynomial.aeval w G) = ∑ I ∈ S, coeff I f * monomialEval (fun l => LQ (w l)) I := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact eval_toMvPolynomialOn _ S f
  have h1 : ‖Q h - ∑ I ∈ S, coeff I f * monomialEval (fun l => LQ (w l)) I‖ ≤ ε := by
    rw [← hLQs h, ← hLG, ← map_sub]
    refine (hbd _).trans ?_
    rw [map_sub, hEXs, hEG]
    refine supNorm_le hε.le fun I => ?_
    rw [map_sub, coeff_toMvPolynomialOn]
    split_ifs with hI
    · rw [hf_def, sub_self, norm_zero]
      exact hε.le
    · rw [sub_zero]
      exact hSc I hI
  have h2 := norm_evalTsum_sub_sum_le (a := fun l => LQ (w l)) hζ (hr h) S hε.le hSc
  have hsplit : Q h - evalTsum (fun l => LQ (w l)) f =
      (Q h - ∑ I ∈ S, coeff I f * monomialEval (fun l => LQ (w l)) I) -
        (evalTsum (fun l => LQ (w l)) f - ∑ I ∈ S, coeff I f * monomialEval (fun l => LQ (w l)) I) := by
    ring
  rw [hsplit]
  have hm := IsUltrametricDist.norm_add_le_max
    (Q h - ∑ I ∈ S, coeff I f * monomialEval (fun l => LQ (w l)) I)
    (-(evalTsum (fun l => LQ (w l)) f - ∑ I ∈ S, coeff I f * monomialEval (fun l => LQ (w l)) I))
  rw [norm_neg, ← sub_eq_add_neg] at hm
  exact hm.trans (max_le h1 h2)

end
end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end EvalTsumApproximation

section MonomialEvaluation

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} {P : Type u} [NormedField P]

lemma monomialEval_eq_zero {a : σ → P} {K : σ →₀ ℕ} {s : σ} (hs : s ∈ K.support) (ha : a s = 0) :
    monomialEval a K = 0 := by
  rw [monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero hs (by rw [ha]; exact zero_pow (Finsupp.mem_support_iff.1 hs))

lemma monomialEval_mapDomain {ι : τ → σ} (a : σ → P) (J : τ →₀ ℕ) :
    monomialEval a (Finsupp.mapDomain ι J) = monomialEval (a ∘ ι) J := by
  classical
  rw [monomialEval, monomialEval, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma monomialEval_zero (K : σ →₀ ℕ) (hK : K ≠ 0) : monomialEval (0 : σ → P) K = 0 := by
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hK
  exact monomialEval_eq_zero (s := s) (Finsupp.mem_support_iff.2 (by simpa using hs)) rfl

lemma evalTsum_zero (f : MvPowerSeries σ P) : evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [evalTsum_eq, tsum_eq_single 0 (fun K hK => by rw [monomialEval_zero K hK, mul_zero]), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma evalTsum_eq_evalTsum_comp_of_injective {ι : τ → σ} (hι : Function.Injective ι) (a : σ → P)
    (ha : ∀ s, s ∉ Set.range ι → a s = 0) (f : MvPowerSeries σ P) :
    evalTsum a f = evalTsum (a ∘ ι) (show MvPowerSeries τ P from fun J => coeff (Finsupp.mapDomain ι J) f) := by
  classical
  rw [evalTsum_eq, evalTsum_eq]
  have hsupp : Function.support (fun K => coeff K f * monomialEval a K) ⊆
      Set.range (Finsupp.mapDomain ι) := by
    intro K hK
    by_contra hn
    apply hK
    have : ¬ (K.support : Set σ) ⊆ Set.range ι := fun hsub =>
      hn ⟨Finsupp.comapDomain ι K hι.injOn, Finsupp.mapDomain_comapDomain ι hι K hsub⟩
    obtain ⟨s, hs, hsr⟩ := Set.not_subset.1 this
    simp only [monomialEval_eq_zero hs (ha s hsr), mul_zero]
  rw [← (Finsupp.mapDomain_injective hι).tsum_eq hsupp]
  refine tsum_congr fun J => ?_
  rw [monomialEval_mapDomain]
  rfl

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := by
  intro ε hε
  apply ((hf ε hε).union (hg ε hε)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_union, map_add] at hI ⊢
  by_contra hn
  push Not at hn
  have := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  exact absurd (hI.trans this) (not_le.2 (max_lt hn.1 hn.2))

lemma isRestricted_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · convert Set.finite_empty using 1
    ext I; simp [hc, hε]
  apply (hf (ε / ‖c‖) (div_pos hε (norm_pos_iff.2 hc))).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul] at hI ⊢
  rw [div_le_iff₀' (norm_pos_iff.2 hc)]; exact hI

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ P) := by
  intro ε hε; convert Set.finite_empty using 1; ext I; simp [hε]

lemma isRestricted_sum_smul {ι : Type*} (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P)
    (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, c i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (isRestricted_smul _ (hf a (Finset.mem_insert_self _ _)))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end
section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → P) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx a)).trans ih
    · rw [norm_mul, norm_prod]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hy i)).trans (hxy a)

lemma norm_pow_sub_pow_le {x y : P} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ δ) : ‖x ^ n - y ^ n‖ ≤ δ := by
  have := norm_prod_sub_prod_le (Finset.range n) (fun _ => x) (fun _ => y) hδ (fun _ => hx) (fun _ => hy)
    (fun _ => hxy)
  simpa using this

lemma norm_monomialEval_sub_le {a b : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hab : ∀ m, ‖a m - b m‖ ≤ δ) (I : σ →₀ ℕ) : ‖monomialEval a I - monomialEval b I‖ ≤ δ := by
  rw [monomialEval, monomialEval, Finsupp.prod, Finsupp.prod]
  exact norm_prod_sub_prod_le _ _ _ hδ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i))
    (fun i => norm_pow_sub_pow_le _ hδ (ha i) (hb i) (hab i))

variable [CompleteSpace P]

lemma evalTsum_sum_smul {ι : Type*} (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P)
    {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    evalTsum a (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * evalTsum a (f i) := by
  have hs : ∀ i ∈ s, Summable fun I => c i * coeff I (f i) * monomialEval a I := fun i hi => by
    simpa only [mul_assoc] using (summable_coeff_mul_monomialEval ha (hf i hi)).mul_left (c i)
  simp only [evalTsum_eq, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]; simp only [mul_assoc]

lemma norm_evalTsum_sub_evalTsum_le {a b : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hab : ∀ m, ‖a m - b m‖ ≤ δ) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ‖evalTsum a f - evalTsum b f‖ ≤ supNorm f * δ := by
  rw [evalTsum_eq, evalTsum_eq, ← (summable_coeff_mul_monomialEval ha hf).tsum_sub (summable_coeff_mul_monomialEval hb hf)]
  refine norm_tsum_le_of_forall_norm_le (mul_nonneg (supNorm_nonneg _) hδ) fun I => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I) (norm_monomialEval_sub_le ha hb hδ hab I) (norm_nonneg _)
    (supNorm_nonneg _)

end
end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end MonomialEvaluation
