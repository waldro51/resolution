module

public import Desingularization.LogResolution.IsometricExtensions.TateAlgebra

@[expose] public section

section TateAlgebraEvaluation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma eq_zero_of_forall_norm_le_mul {x : P} {B : ℝ} (h : ∀ ε : ℝ, 0 < ε → ‖x‖ ≤ ε * B) : x = 0 := by
  rw [← norm_le_zero_iff]
  by_contra hpos
  push Not at hpos
  rcases le_or_gt B 0 with hB | hB
  · have := h 1 one_pos; nlinarith
  · have := h (‖x‖ / (2 * B)) (by positivity)
    have e : ‖x‖ / (2 * B) * B = ‖x‖ / 2 := by field_simp
    linarith

lemma coeffNormLeOne_mul {f g : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro I; simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries σ P) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma coeffNormLeOne_pow {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) (n : ℕ) : CoeffNormLeOne (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffNormLeOne_mul ih hf

lemma coeffNormLeOne_prod {ι : Type*} (s : Finset ι) (g : ι → MvPowerSeries σ P) (hg : ∀ x, CoeffNormLeOne (g x)) :
    CoeffNormLeOne (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact coeffNormLeOne_one
  | insert x s hx ih => rw [Finset.prod_insert hx]; exact coeffNormLeOne_mul (hg x) ih

lemma supNorm_le_of_forall_lt {f : MvPowerSeries σ P} {ε : ℝ} (hε : 0 < ε) (h : ∀ I, ‖coeff I f‖ < ε) :
    Desingularization.NonarchimedeanAnalysis.supNorm f ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (h I).le

theorem map_mul_of_map_mul_mvPolynomial (Φ : MvPowerSeries σ P → MvPowerSeries τ P)
    (hadd : ∀ f g, Desingularization.NonarchimedeanAnalysis.IsRestricted f → Desingularization.NonarchimedeanAnalysis.IsRestricted g → Φ (f + g) = Φ f + Φ g)
    (hpoly : ∀ p q : MvPolynomial σ P, Φ ((p : MvPowerSeries σ P) * q) = Φ p * Φ q)
    (hbd : ∀ f, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∀ J, ‖coeff J (Φ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f)
    {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Φ (f * g) = Φ f * Φ g := by
  classical
  ext J
  rw [← sub_eq_zero, ← map_sub]
  refine eq_zero_of_forall_norm_le_mul (B := 4 * (Desingularization.NonarchimedeanAnalysis.supNorm g + Desingularization.NonarchimedeanAnalysis.supNorm f)) fun ε hε => ?_
  obtain ⟨p₀, hp, hp'⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf hε
  obtain ⟨q₀, hq, -⟩ := exists_mvPolynomial_norm_coeff_sub_lt hg hε
  have hpr := isRestricted_coe (σ := σ) p₀
  have hqr := isRestricted_coe (σ := σ) q₀
  have hpq := hpoly p₀ q₀
  set p : MvPowerSeries σ P := (p₀ : MvPowerSeries σ P)
  set q : MvPowerSeries σ P := (q₀ : MvPowerSeries σ P)
  have hfp : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - p) := isRestricted_sub hf hpr
  have hgq : Desingularization.NonarchimedeanAnalysis.IsRestricted (g - q) := isRestricted_sub hg hqr
  have e1 : f * g = (f - p) * g + (p * (g - q) + p * q) := by ring
  have h1 : Φ (f * g) = Φ ((f - p) * g) + (Φ (p * (g - q)) + Φ p * Φ q) := by
    rw [e1, hadd _ _ (isRestricted_mul hfp hg) (isRestricted_add (isRestricted_mul hpr hgq) (isRestricted_mul hpr hqr)),
      hadd _ _ (isRestricted_mul hpr hgq) (isRestricted_mul hpr hqr), hpq]
  have e2 : Φ f = Φ (f - p) + Φ p := by rw [← hadd _ _ hfp hpr, sub_add_cancel]
  have e3 : Φ g = Φ (g - q) + Φ q := by rw [← hadd _ _ hgq hqr, sub_add_cancel]
  have E : Φ (f * g) - Φ f * Φ g =
      Φ ((f - p) * g) + Φ (p * (g - q)) - Φ (f - p) * Φ g - Φ p * Φ (g - q) := by
    rw [h1, e2, e3]; ring
  rw [E]
  have hfB := IsRestricted.hasBoundedCoeffs hf
  have hgB := IsRestricted.hasBoundedCoeffs hg
  have sfp : Desingularization.NonarchimedeanAnalysis.supNorm (f - p) ≤ ε := supNorm_le_of_forall_lt hε hp
  have sgq : Desingularization.NonarchimedeanAnalysis.supNorm (g - q) ≤ ε := supNorm_le_of_forall_lt hε hq
  have sp : Desingularization.NonarchimedeanAnalysis.supNorm p ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => (hp' I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hfB I)
  have n0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have n1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g
  have t1 : ‖coeff J (Φ ((f - p) * g))‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm g :=
    (hbd _ (isRestricted_mul hfp hg) J).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (IsRestricted.hasBoundedCoeffs hfp) hgB).trans
      (mul_le_mul_of_nonneg_right sfp n1))
  have t2 : ‖coeff J (Φ (p * (g - q)))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ε :=
    (hbd _ (isRestricted_mul hpr hgq) J).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (IsRestricted.hasBoundedCoeffs hpr) (IsRestricted.hasBoundedCoeffs hgq)).trans
      (mul_le_mul sp sgq (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) n0))
  have t3 : ‖coeff J (Φ (f - p) * Φ g)‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm g :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hε.le n1 (fun I => (hbd _ hfp I).trans sfp) (fun I => hbd _ hg I) J
  have t4 : ‖coeff J (Φ p * Φ (g - q))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ε :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le n0 hε.le (fun I => (hbd _ hpr I).trans sp) (fun I => (hbd _ hgq I).trans sgq) J
  simp only [map_sub, map_add]
  have := norm_sub_le (coeff J (Φ ((f - p) * g)) + coeff J (Φ (p * (g - q))) - coeff J (Φ (f - p) * Φ g))
    (coeff J (Φ p * Φ (g - q)))
  have := norm_sub_le (coeff J (Φ ((f - p) * g)) + coeff J (Φ (p * (g - q)))) (coeff J (Φ (f - p) * Φ g))
  have := norm_add_le (coeff J (Φ ((f - p) * g))) (coeff J (Φ (p * (g - q))))
  nlinarith

theorem eq_of_eq_on_mvPolynomial (Φ Φ' : MvPowerSeries σ P → MvPowerSeries τ P)
    (hadd : ∀ f g, Desingularization.NonarchimedeanAnalysis.IsRestricted f → Desingularization.NonarchimedeanAnalysis.IsRestricted g → Φ (f + g) = Φ f + Φ g)
    (hadd' : ∀ f g, Desingularization.NonarchimedeanAnalysis.IsRestricted f → Desingularization.NonarchimedeanAnalysis.IsRestricted g → Φ' (f + g) = Φ' f + Φ' g)
    (hpoly : ∀ p : MvPolynomial σ P, Φ p = Φ' p)
    (hbd : ∀ f, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∀ J, ‖coeff J (Φ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f)
    (hbd' : ∀ f, Desingularization.NonarchimedeanAnalysis.IsRestricted f → ∀ J, ‖coeff J (Φ' f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Φ f = Φ' f := by
  ext J
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_norm_le_mul (B := 2) fun ε hε => ?_
  obtain ⟨p₀, hp, -⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf hε
  have hpr := isRestricted_coe (σ := σ) p₀
  have hp0 := hpoly p₀
  set p : MvPowerSeries σ P := (p₀ : MvPowerSeries σ P)
  have hfp : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - p) := isRestricted_sub hf hpr
  have h1 := hadd _ _ hfp hpr
  have h2 := hadd' _ _ hfp hpr
  rw [sub_add_cancel] at h1 h2
  rw [h1, h2, hp0, map_add, map_add, add_sub_add_right_eq_sub]
  have sfp : Desingularization.NonarchimedeanAnalysis.supNorm (f - p) ≤ ε := supNorm_le_of_forall_lt hε hp
  have := norm_sub_le (coeff J (Φ (f - p))) (coeff J (Φ' (f - p)))
  linarith [hbd _ hfp J, hbd' _ hfp J]

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_monomialEval_le_one {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ 1 := by
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hb I

lemma norm_evalTsum_le {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hb I)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)

lemma evalTsum_coe (b : Fin m → P) (p : MvPolynomial (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (p : MvPowerSeries (Fin m) P) = MvPolynomial.eval b p := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe]; rfl

variable [CompleteSpace P]

lemma summable_coeff_mul_monomialEval {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Summable fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hf ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [norm_mul] at hI
    exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hb I))

lemma evalTsum_add {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f g : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.evalTsum b (f + g) = Desingularization.NonarchimedeanAnalysis.evalTsum b f + Desingularization.NonarchimedeanAnalysis.evalTsum b g := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_add, add_mul]
  exact (summable_coeff_mul_monomialEval hb hf).tsum_add (summable_coeff_mul_monomialEval hb hg)

lemma evalTsum_mul {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f g : MvPowerSeries (Fin m) P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.evalTsum b (f * g) = Desingularization.NonarchimedeanAnalysis.evalTsum b f * Desingularization.NonarchimedeanAnalysis.evalTsum b g := by
  have := map_mul_of_map_mul_mvPolynomial (σ := Fin m) (τ := Fin m) (fun f => C (Desingularization.NonarchimedeanAnalysis.evalTsum b f))
    (fun f g hf hg => by rw [evalTsum_add hb hf hg, map_add])
    (fun p q => by rw [← MvPolynomial.coe_mul, evalTsum_coe, evalTsum_coe, evalTsum_coe, map_mul, map_mul])
    (fun f hf J => by
      rw [coeff_C]; split_ifs
      · exact norm_evalTsum_le hb (IsRestricted.hasBoundedCoeffs hf)
      · rw [norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hf hg
  rw [← map_mul] at this
  exact C_injective this

noncomputable def evalTateRingHom (b : Fin m → P) (hb : ∀ l, ‖b l‖ ≤ 1) : tateAlgebra (Fin m) P →+* P where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum b (f : MvPowerSeries (Fin m) P)
  map_one' := by
    change Desingularization.NonarchimedeanAnalysis.evalTsum b (1 : MvPowerSeries (Fin m) P) = 1
    rw [← MvPolynomial.coe_one, evalTsum_coe, map_one]
  map_mul' f g := evalTsum_mul hb f.2 g.2
  map_zero' := by
    change Desingularization.NonarchimedeanAnalysis.evalTsum b (0 : MvPowerSeries (Fin m) P) = 0
    rw [← MvPolynomial.coe_zero, evalTsum_coe, map_zero]
  map_add' f g := evalTsum_add hb f.2 g.2

lemma evalTateRingHom_apply (b : Fin m → P) (hb : ∀ l, ‖b l‖ ≤ 1) (f : tateAlgebra (Fin m) P) :
    evalTateRingHom b hb f = Desingularization.NonarchimedeanAnalysis.evalTsum b (f : MvPowerSeries (Fin m) P) := rfl

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

end TateAlgebraEvaluation

section RestrictedSeriesTranslation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_monomialSubst {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) (I : Fin m →₀ ℕ) :
    CoeffNormLeOne (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := coeffNormLeOne_prod _ _ (fun x => coeffNormLeOne_pow (hτ x) _)

lemma norm_coeff_comp_le {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin m →₀ ℕ) : ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeffNormLeOne_monomialSubst hτ I J)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)

lemma supNorm_comp_le {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_coeff_comp_le hτ hf)

lemma comp_zero (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ 0 = 0 := by
  ext J; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]

lemma isRestricted_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    (p : MvPolynomial (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval τ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact (tateAlgebra (Fin m) P).algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact isRestricted_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact isRestricted_mul hp (hτR l)

lemma constantCoeff_monomialSubst (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (I : Fin m →₀ ℕ) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => constantCoeff (τ l)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod; rw [map_prod]; simp [map_pow]

lemma constantCoeff_comp (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (τ l)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_monomialSubst]

variable [CompleteSpace P]

lemma summable_coeff_mul_coeff_monomialSubst {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (J : Fin m →₀ ℕ) : Summable fun I => coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hf ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [norm_mul] at hI
    exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (coeffNormLeOne_monomialSubst hτ I J))

lemma comp_add {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f + g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  ext J
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, map_add, add_mul]
  exact (summable_coeff_mul_coeff_monomialSubst hτ hf J).tsum_add (summable_coeff_mul_coeff_monomialSubst hτ hg J)

lemma isRestricted_comp {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  intro ε hε
  obtain ⟨p₀, hp, -⟩ := exists_mvPolynomial_norm_coeff_sub_lt hf (half_pos hε)
  have hpr := isRestricted_coe (σ := Fin m) p₀
  have hc := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe τ p₀
  set p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := (p₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  have hfp : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - p) := isRestricted_sub hf hpr
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - p) + MvPolynomial.aeval τ p₀ := by
    rw [← hc, ← comp_add hτ hfp hpr, sub_add_cancel]
  refine (isRestricted_aeval hτR p₀ ε hε).subset fun J hJ => ?_
  simp only [Set.mem_ofPred_eq] at hJ ⊢
  rw [e, map_add] at hJ
  have h1 : ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - p))‖ ≤ ε / 2 :=
    (norm_coeff_comp_le hτ (IsRestricted.hasBoundedCoeffs hfp) J).trans (supNorm_le_of_forall_lt (half_pos hε) hp)
  have h2 := IsUltrametricDist.norm_add_le_max (coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - p)))
    (coeff J (MvPolynomial.aeval τ p₀))
  by_contra h
  push Not at h
  have := lt_of_le_of_lt h2 (max_lt (by linarith) h)
  linarith

lemma comp_mul {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffNormLeOne (τ l)) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f * g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f * Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g :=
  map_mul_of_map_mul_mvPolynomial (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ) (fun f g hf hg => comp_add hτ hf hg)
    (fun p q => by rw [← MvPolynomial.coe_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, map_mul])
    (fun f hf J => norm_coeff_comp_le hτ (IsRestricted.hasBoundedCoeffs hf) J) hf hg

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def translate (b : Fin m → P) : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun l => C (b l) + X l

lemma coeffNormLeOne_translate {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (l : Fin m) : CoeffNormLeOne (translate b l) := by
  classical
  intro I
  simp only [translate, map_add, coeff_C, coeff_X]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (Finsupp.single_ne_zero.2 one_ne_zero).symm
  · simpa using hb l
  · simp
  · simp

lemma isRestricted_translate (b : Fin m → P) (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (translate b l) :=
  isRestricted_add (isRestricted_C _) (isRestricted_X _)

lemma constantCoeff_translate (b : Fin m → P) : (fun l => constantCoeff (translate b l)) = b := by
  funext l; simp [translate]

lemma constantCoeff_comp_translate (b : Fin m → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f) = Desingularization.NonarchimedeanAnalysis.evalTsum b f := by
  rw [constantCoeff_comp, constantCoeff_translate]

lemma constantCoeff_aeval_translate (b : Fin m → P) (p : MvPolynomial (Fin m) P) :
    constantCoeff (MvPolynomial.aeval (translate b) p) = MvPolynomial.eval b p := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, constantCoeff_comp_translate, evalTsum_coe]

lemma coeff_single_one_aeval_translate (b : Fin m → P) (k : Fin m) (p : MvPolynomial (Fin m) P) :
    coeff (Finsupp.single k 1) (MvPolynomial.aeval (translate b) p) =
      MvPolynomial.eval b (MvPolynomial.pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero),
      MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p l hp =>
    rw [map_mul (MvPolynomial.aeval (translate b)) p (MvPolynomial.X l), MvPolynomial.aeval_X,
      Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add,
      map_mul (MvPolynomial.eval b), map_mul (MvPolynomial.eval b), MvPolynomial.eval_X, ← hp]
    simp only [translate, mul_add, map_add, coeff_mul_C]
    rw [show (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = monomial (Finsupp.single l 1) 1 from rfl, coeff_mul_monomial]
    by_cases hl : l = k
    · subst hl
      rw [if_pos le_rfl, tsub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_translate,
        Pi.single_eq_same, map_one]
      ring
    · rw [if_neg, Pi.single_eq_of_ne hl, map_zero]
      · ring
      · intro h; have := h l; simp [Finsupp.single_apply, hl] at this

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

end RestrictedSeriesTranslation
