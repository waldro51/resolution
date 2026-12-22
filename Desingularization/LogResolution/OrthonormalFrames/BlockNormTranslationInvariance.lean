module

public import Desingularization.LogResolution.AdditivePolynomials.FiberEvaluation
public import Desingularization.LogResolution.AdditivePolynomials.FiberRestrictionOfBaseSeries
public import Desingularization.LogResolution.ContractionFlows.BoundedCoefficientSubstitution
public import Desingularization.LogResolution.ContractionFlows.BaseMapJacobian
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound
public import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness

@[expose] public section

section AppendPoint

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientComposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

noncomputable def appendPoint (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) : Fin n → P := fun m =>
  if h : (m : ℕ) < j then a ⟨m, h⟩ else x ⟨m, not_lt.1 h⟩

lemma appendPoint_castLE (hj : j ≤ n) (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Fin j) :
    appendPoint a x (Fin.castLE hj m) = a m := by
  simp [appendPoint, m.2]

lemma appendPoint_val (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : appendPoint a x m.1 = x m := by
  have : ¬ ((m.1 : ℕ) < j) := not_lt.2 m.2
  simp [appendPoint, this]

lemma monomialEval_mapDomain {σ τ : Type} (f : τ → P) (φ : σ → τ) (d : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval f (Finsupp.mapDomain φ d) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (f ∘ φ) d := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma monomialEval_appendPoint (hj : j ≤ n) (a : Fin j → P) (x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (d : Fin j →₀ ℕ) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (appendPoint a x) (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) =
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a d * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x e := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, monomialEval_mapDomain, monomialEval_mapDomain]
  congr 2
  · funext m; exact appendPoint_castLE hj a x m
  · funext m; exact appendPoint_val a x m

noncomputable def exponentSplitEquiv (hj : j ≤ n) : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ) ≃ (Fin n →₀ ℕ) where
  toFun q := Finsupp.mapDomain (Fin.castLE hj) q.2 + Finsupp.mapDomain Subtype.val q.1
  invFun K := (AnalyticFrames.PointwiseOrthonormalFrame.restrictFiber K, AnalyticFrames.PointwiseOrthonormalFrame.restrictBase hj K)
  left_inv q := by
    obtain ⟨e, d⟩ := q
    refine Prod.ext ?_ ?_
    · ext y
      simp only [AnalyticFrames.PointwiseOrthonormalFrame.restrictFiber_apply, Finsupp.add_apply, AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_castLE_apply_frameIndex,
        AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_subtypeVal_apply_frameIndex, zero_add]
    · ext m
      simp only [AnalyticFrames.PointwiseOrthonormalFrame.restrictBase_apply, Finsupp.add_apply, AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_castLE_apply_castLE,
        AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_subtypeVal_apply_castLE, add_zero]
  right_inv K := AnalyticFrames.PointwiseOrthonormalFrame.mapDomain_restrictBase_add_mapDomain_restrictFiber hj K

variable [IsUltrametricDist P] [CompleteSpace P]

theorem evalTsum_fiberAt (hj : j ≤ n) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P} (hx : ∀ m, ‖x m‖ < 1)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.evalTsum x (restrictToFiberAt hj a F) = Desingularization.NonarchimedeanAnalysis.evalTsum (appendPoint a x) F := by
  have hpt : ∀ m, ‖appendPoint a x m‖ < 1 := fun m => by
    unfold appendPoint; split_ifs
    · exact ha _
    · exact hx _
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hpt hF
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq (appendPoint a x), ← (exponentSplitEquiv hj).tsum_eq]
  have hs' := (exponentSplitEquiv hj).summable_iff.2 hs
  rw [show (∑' c : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ), coeff (exponentSplitEquiv hj c) F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (appendPoint a x) (exponentSplitEquiv hj c))
      = ∑' c, ((fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (appendPoint a x) I) ∘ (exponentSplitEquiv hj)) c from rfl,
    Summable.tsum_prod hs']
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  apply tsum_congr; intro e
  simp only [Function.comp_apply, exponentSplitEquiv, Equiv.coe_fn_mk]
  simp_rw [monomialEval_appendPoint hj a x, ← mul_assoc]
  rw [tsum_mul_right]
  congr 1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {σ : Type}
  [LinearOrder σ] [Finite σ]

lemma monomialEval_const_mul (c : P) (u : σ → P) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => c * u m) I = c ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma exists_supNorm_sub_lt_norm_evalTsum (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] {g : MvPowerSeries σ P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {ε : ℝ}
    (hε : 0 < ε) : ∃ x : σ → P, (∀ m, ‖x m‖ < 1) ∧ Desingularization.NonarchimedeanAnalysis.supNorm g - ε < ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g‖ := by
  classical
  by_cases hs : Desingularization.NonarchimedeanAnalysis.supNorm g - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (norm_nonneg _)⟩
  push Not at hs
  set s := Desingularization.NonarchimedeanAnalysis.supNorm g with hsdef
  have hs0 : 0 < s := by linarith
  obtain ⟨I0, hI0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hg (c := s - ε / 2) (by linarith)
  have hne : g ≠ 0 := by
    rintro rfl; rw [map_zero, norm_zero] at hI0; linarith
  obtain ⟨r, hr0, hr1, hr⟩ := AnalyticFrames.PointwiseOrthonormalFrame.exists_pos_lt_one_lt_mul_pow (a := s - ε) (c := ‖coeff I0 g‖) (by linarith)
    I0.degree
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  obtain ⟨I1, hw1, hmax, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_max_weightedCoeffNorm hg hne hr0 hr1
  set M := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I1 with hM
  have hM0 : s - ε < M := hr.trans_le (hmax I0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hw1 hs0) hr1
  have hsN : s * r ^ N < M := by
    have := mul_lt_mul_of_pos_left hN hs0; rwa [mul_div_cancel₀ _ hs0.ne'] at this
  have hwt : ∀ I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I ≤ s * r ^ I.degree := fun I =>
    mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg I) (pow_nonneg hr0.le _)
  have hdeg : ∀ I : σ →₀ ℕ, N < I.degree → s * r ^ I.degree ≤ s * r ^ N := fun I hI =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hI.le) hs0.le
  obtain ⟨mu, hmu⟩ := honto M hw1.le
  have hmu0 : mu ≠ 0 := by rintro rfl; rw [norm_zero] at hmu; linarith
  let F : Finset (σ →₀ ℕ) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := σ) N).toFinset
  have hF : ∀ I, I ∈ F ↔ I.degree ≤ N := fun I => by simp [F]
  let a : (σ →₀ ℕ) → P := fun I => coeff I g * lam ^ I.degree / mu
  let Q : MvPolynomial σ P := ∑ I ∈ F, MvPolynomial.monomial I (a I)
  have hQc : ∀ I, Q.coeff I = if I ∈ F then a I else 0 := fun I => by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hna : ∀ I, ‖a I‖ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I / M := fun I => by
    simp only [a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm, norm_div, norm_mul, norm_pow, hlam, hmu]
  have hI1F : I1 ∈ F := by
    rw [hF]; by_contra h; push Not at h
    have := (hwt I1).trans (hdeg I1 h); linarith
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := fun I => by
    rw [hQc]; split_ifs
    · rw [hna, div_le_one hw1]; exact hmax I
    · simp
  have hQI1 : ‖Q.coeff I1‖ = 1 := by rw [hQc, if_pos hI1F, hna, div_self hw1.ne']
  obtain ⟨u, hu1, hQu⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_norm_eval_eq_one Q hQ1 hQI1
  set x : σ → P := fun m => lam * u m with hx
  have hxr : ∀ m, ‖x m‖ ≤ r := fun m => by
    rw [hx, norm_mul, hlam]; exact mul_le_of_le_one_right hr0.le (hu1 m)
  have hxD : ∀ m, ‖x m‖ < 1 := fun m => (hxr m).trans_lt hr1
  refine ⟨x, hxD, ?_⟩
  have hsum := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hxD hg
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_compl (s := F)]
  have hfin : ∑ I ∈ F, coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I = mu * MvPolynomial.eval u Q := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I _
    rw [hx, monomialEval_const_mul]; simp only [a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; field_simp
  have hA : ‖mu * MvPolynomial.eval u Q‖ = M := by rw [norm_mul, hmu, hQu, mul_one]
  have hB : ‖∑' I : ↑((F : Set (σ →₀ ℕ))ᶜ), coeff (I : σ →₀ ℕ) g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I‖ ≤ s * r ^ N := by
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hs0.le (pow_nonneg hr0.le _))
    intro I
    have hI : N < (I : σ →₀ ℕ).degree := by
      have := I.2; simp only [Set.mem_compl_iff, Finset.mem_coe, hF, not_le] at this; exact this
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_monomialEval_le hr0.le hxr hg _).trans ((hdeg _ hI))
  rw [hfin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hA]; linarith), hA]
  exact hM0.trans_le (le_max_left _ _)

lemma supNorm_le_of_forall_exists_norm_evalTsum_le (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] {τ : Type} [LinearOrder τ] [Finite τ]
    {A : MvPowerSeries σ P} {B : MvPowerSeries τ P} (hA : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A) (hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B)
    (h : ∀ x : σ → P, (∀ m, ‖x m‖ < 1) → ∃ x' : τ → P, (∀ m, ‖x' m‖ < 1) ∧
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum x A‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum x' B‖) : Desingularization.NonarchimedeanAnalysis.supNorm A ≤ Desingularization.NonarchimedeanAnalysis.supNorm B := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨x, hx, hgt⟩ := exists_supNorm_sub_lt_norm_evalTsum honto hA hε
  obtain ⟨x', hx', hle⟩ := h x hx
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx' m).le) B hB
  linarith

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_subst_le {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffNormLeOne (a s)) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  intro e
  obtain ⟨d, hd⟩ := ArtinSchreierFlows.FiberSystem.exists_norm_coeff_subst_le ha0 ha f e
  exact hd.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d)

end

section
variable {P : Type u} [NormedField P] {n : ℕ}

lemma varsSubset_comp {S : Set (Fin n)} {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hτ : ∀ m ∈ S, Desingularization.NonarchimedeanAnalysis.VarsSubset S (τ m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  classical
  intro J hJ m hm
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp] at hJ
  obtain ⟨I, hI⟩ : ∃ I, coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hJ (by simp [hc])
  have hI1 : coeff I f ≠ 0 := left_ne_zero_of_mul hI
  have hI2 : coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) ≠ 0 := right_ne_zero_of_mul hI
  have hmon : Desingularization.NonarchimedeanAnalysis.VarsSubset S (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
    unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
    apply AnalyticFrames.RootComponentDecomposition.varsSubset_prod
    intro i hi
    exact AnalyticFrames.RootComponentDecomposition.varsSubset_pow S (hτ i (hf I hI1 i hi)) _
  exact hmon J hI2 m hm

end
end Desingularization.LogResolution.DeckTransformations.CoefficientComposition

end AppendPoint

section CompMapCoeffs

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientComposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P] {σ : Type}

noncomputable def compMapCoeffs (g : P ≃ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ P where
  toRingHom := (MvPowerSeries.map (g : P →+* P)).comp Φ.toRingHom
  commutes' c := by
    show MvPowerSeries.map (g : P →+* P) (Φ (algebraMap k L c)) = algebraMap k (MvPowerSeries σ P) c
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C]
    congr 1
    exact g.commutes c

lemma compMapCoeffs_apply (g : P ≃ₐ[k] P) (Φ : L →ₐ[k] MvPowerSeries σ P) (h : L) :
    compMapCoeffs g Φ h = MvPowerSeries.map (g : P →+* P) (Φ h) := rfl

lemma map_algEquiv_smul (g : P ≃ₐ[k] P) (c : P) (F : MvPowerSeries σ P) :
    MvPowerSeries.map (g : P →+* P) (c • F) = g c • MvPowerSeries.map (g : P →+* P) F := by
  ext I; simp

lemma isVirtualCoordinates_compMapCoeffs {p : ℕ} (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) {η : L →ₐ[k] P}
    {Φ : L →ₐ[k] MvPowerSeries σ P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ((g : P →ₐ[k] P).comp η) (compMapCoeffs g Φ) where
  const h := by
    rw [compMapCoeffs_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hΦ.const]; rfl
  contr h I := by
    rw [compMapCoeffs_apply, coeff_map]
    show ‖g (coeff I (Φ h))‖ ≤ ‖g (η h)‖
    rw [hg, hg]; exact hΦ.contr h I
  gen N m c hc := by
    obtain ⟨r, h, a, ha, hI⟩ := hΦ.gen N m c hc
    refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI' => ?_⟩
    · show ‖g (a s)‖ * ‖g (η (h s))‖ ≤ c
      rw [hg, hg]; exact ha s
    · have h1 : (∑ s, g (a s) • compMapCoeffs g Φ (h s)) = MvPowerSeries.map (g : P →+* P) (∑ s, a s • Φ (h s)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_algEquiv_smul, compMapCoeffs_apply]
      classical
      rw [h1, coeff_map, hI I hI', coeff_X]
      split_ifs <;> simp

lemma varsSubset_map (g : P ≃ₐ[k] P) {S : Set σ} {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (MvPowerSeries.map (g : P →+* P) f) := by
  intro I hI m hm
  refine hf I (fun h0 => hI ?_) m hm
  rw [coeff_map, h0, map_zero]

variable [IsUltrametricDist P]

lemma supNorm_map_of_isometry (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (F : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map (g : P →+* P) F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I; rw [coeff_map]; exact hg _

lemma map_algHom_id (F : MvPowerSeries σ P) : MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) F = F := by
  ext I; simp [coeff_map]

end

section
variable {P : Type u} [NormedField P] {σ : Type}

lemma evalTsum_smul (x : σ → P) (c : P) (F : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum x (c • F) = c * Desingularization.NonarchimedeanAnalysis.evalTsum x F := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

variable [IsUltrametricDist P] [CompleteSpace P] [LinearOrder σ] [Finite σ]

lemma evalTsum_sum_smul {x : σ → P} (hx : ∀ m, ‖x m‖ < 1) {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P)
    (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F s)) : Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ s, c s • F s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum x (F s) := by
  classical
  have key : ∀ T : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum x (∑ s ∈ T, c s • F s) = ∑ s ∈ T, c s * Desingularization.NonarchimedeanAnalysis.evalTsum x (F s) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
    | insert i T hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF i))
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum T _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hF s)), ih, evalTsum_smul]
  exact key Finset.univ

end

lemma subst_sum_smul {P : Type u} [CommRing P] {σ τ : Type} {a : σ → MvPowerSeries τ P} (ha : HasSubst a)
    {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  rw [← coe_substAlgHom ha, map_sum]
  simp only [map_smul]

end Desingularization.LogResolution.DeckTransformations.CoefficientComposition

end CompMapCoeffs

section BlockNormSmallResidueField

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientComposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem blockNorm_eq_blockNorm_zero_of_cardLtResidueField (hVC : VirtualCoordinatesIsFiberSystem k p) (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (hj : j ≤ n) (S : TangentModelData p η t j) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hy : IsRelativePBasis (⊥ : IntermediateField k S.M) (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y))
    (a : Fin n → P) (g : P ≃ₐ[k] P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) (r : ℕ) (c : Fin r → P) (h : Fin r → S.M)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    blockNorm S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) h = blockNorm S hj 0 c h := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hP
  have hsm0 : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) := by
    have hsub : Set.range (η.comp S.M.val) ⊆ Set.range η := by
      rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt hsm.1, hsm.2⟩
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]; exact isRelativePBasis_comp_equiv hy _
  obtain ⟨l0, τ0, hτ0, hτ0T⟩ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.exists_isPBasis_of_isRelativePBasis_bot p hR
  have hF : IsFiberSystem (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ :=
    Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isFiberSystem_of_isVirtualCoordinates_of_isPBasis p S.vc (modelBasis S y) τ0 hτ0 hτ0T
  obtain ⟨g', τ, Ψa, -, hg'η, -, -, -, hΨa, hΨaF⟩ := (hFH S.M P n ⊥ (modelBasis S y) _ S.Φ hP hR hF hsm0).2 a ha
  set Q1 : S.M →ₐ[k] P := (g : P →ₐ[k] P).comp (η.comp S.M.val) with hQ1
  have hQ : (g' : P →ₐ[k] P).comp (η.comp S.M.val) = Q1 := by
    ext x
    have e1 := hg'η x
    have e2 := hga x
    simp only [AlgHom.comp_apply] at e1
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Q1]
    exact e1.trans e2.symm
  rw [hQ] at hΨaF
  have hsmQ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range Q1) := Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_range_comp_algEquiv _ g hsm0
  have hΦg : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p Q1 (compMapCoeffs g S.Φ) := isVirtualCoordinates_compMapCoeffs g hg S.vc
  have hΨaVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p Q1 Ψa := (hVol S.M P n ⊥ (modelBasis S y) Q1 Ψa hP hR hΨaF hsmQ).2.2.2 rfl _ hΦg
  set b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → S.M := fun m => ⟨t m.1, S.base_mem m⟩ with hb
  have hS : ∀ m ∈ {m' : Fin n | (m' : ℕ) < j},
      Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} ((fun l => C (a l) + X l : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) m) := by
    intro m hm
    exact AnalyticFrames.RootComponentDecomposition.varsSubset_add _ (AnalyticFrames.RootComponentDecomposition.varsSubset_C _ _) (AnalyticFrames.RootComponentDecomposition.varsSubset_X _ hm)
  obtain ⟨Ψ1, hΨ1, hΨ1F⟩ := (hVC S.M P n Q1 Ψa hΨaVC hsmQ).2 j b y hy (fun m => by
    rw [hΨa]; exact varsSubset_comp hS (S.base m))
  obtain ⟨Ψ2, hΨ2, hΨ2F⟩ := (hVC S.M P n Q1 (compMapCoeffs g S.Φ) hΦg hsmQ).2 j b y hy (fun m => by
    rw [compMapCoeffs_apply]; exact varsSubset_map g (S.base m))
  have hiso : IsIsometric (AlgHom.id k P) := fun x => rfl
  obtain ⟨τ1, hτ1, hτ1e⟩ := hΨ1F.univ P (AlgHom.id k P) hiso (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Ψ2
    (by rw [AlgHom.id_comp]; exact hΨ2F.ctr)
  obtain ⟨τ2, hτ2, hτ2e⟩ := hΨ2F.univ P (AlgHom.id k P) hiso (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Ψ1
    (by rw [AlgHom.id_comp]; exact hΨ1F.ctr)
  have hbd1 : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ1 (h s)) := fun s => ⟨_, hΨ1F.ctr.contr (h s)⟩
  have hbd2 : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ2 (h s)) := fun s => ⟨_, hΨ2F.ctr.contr (h s)⟩
  set B1 := ∑ s, g (c s) • Ψ1 (h s) with hB1d
  set B2 := ∑ s, g (c s) • Ψ2 (h s) with hB2d
  have hB1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hbd1 s)
  have hB2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hbd2 s)
  have e12 : B2 = subst τ1 B1 := by
    rw [hB1d, subst_sum_smul (hasSubst_of_constantCoeff_zero fun m => (hτ1 m).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ1e, map_algHom_id]
  have e21 : B1 = subst τ2 B2 := by
    rw [hB2d, subst_sum_smul (hasSubst_of_constantCoeff_zero fun m => (hτ2 m).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ2e, map_algHom_id]
  have l12 : Desingularization.NonarchimedeanAnalysis.supNorm B2 ≤ Desingularization.NonarchimedeanAnalysis.supNorm B1 := by
    rw [e12]; exact supNorm_subst_le (fun m => (hτ1 m).2) (fun m => (hτ1 m).1) hB1
  have hSupNormLe : Desingularization.NonarchimedeanAnalysis.supNorm B1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm B2 := by
    rw [e21]; exact supNorm_subst_le (fun m => (hτ2 m).2) (fun m => (hτ2 m).1) hB2
  have eR : B2 = MvPowerSeries.map (g : P →+* P) (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) := by
    rw [hB2d, map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_algEquiv_smul, hΨ2, compMapCoeffs_apply, AnalyticFrames.RootComponentDecomposition.restrictToFiber_map]
  set ab : Fin j → P := fun m => a (Fin.castLE hj m) with hab_def
  have hab : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc ab := fun m => ha _
  have hbdΦ : ∀ x : S.M, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ x) := fun x => ⟨_, S.vc.contr x⟩
  set A := ∑ s, g (c s) • restrictToFiberAt hj ab (S.Φ (h s)) with hAd
  have hbdA : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj ab (S.Φ (h s))) := fun s => AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_fiberAt hj hab (hbdΦ _)
  have hA : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hbdA s)
  have evA : ∀ x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ m, ‖x m‖ < 1) →
      Desingularization.NonarchimedeanAnalysis.evalTsum x A = ∑ s, g (c s) * Desingularization.NonarchimedeanAnalysis.evalTsum (appendPoint ab x) (S.Φ (h s)) := by
    intro x hx
    rw [hAd, evalTsum_sum_smul hx _ _ hbdA]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [evalTsum_fiberAt hj hab hx (hbdΦ _)]
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have evB : ∀ x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ m, ‖x m‖ < 1) →
      Desingularization.NonarchimedeanAnalysis.evalTsum x B1 = ∑ s, g (c s) * Desingularization.NonarchimedeanAnalysis.evalTsum (appendPoint ab (fun v => a v.1 + x v)) (S.Φ (h s)) := by
    intro x hx
    rw [hB1d, evalTsum_sum_smul hx _ _ hbd1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hpt0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (appendPoint (0 : Fin j → P) x) := fun m => by
      unfold appendPoint; split_ifs
      · simp
      · exact hx _
    rw [hΨ1, ← AnalyticFrames.RootComponentDecomposition.fiberAt_zero hj, evalTsum_fiberAt hj h0 hx ⟨_, hΨaVC.contr (h s)⟩, hΨa,
      show (fun l => C (a l) + X l : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a from rfl,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hpt0 (hbdΦ _)]
    congr 2
    funext m
    unfold appendPoint
    split_ifs with hm
    · simp [hab_def]
    · rfl
  have hsub : ∀ u w : P, ‖u‖ < 1 → ‖w‖ < 1 → ‖u - w‖ < 1 := fun u w hu hw => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu (by rwa [norm_neg]))
  have hadd : ∀ u w : P, ‖u‖ < 1 → ‖w‖ < 1 → ‖u + w‖ < 1 := fun u w hu hw =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hw)
  have lAB : Desingularization.NonarchimedeanAnalysis.supNorm A ≤ Desingularization.NonarchimedeanAnalysis.supNorm B1 := by
    refine supNorm_le_of_forall_exists_norm_evalTsum_le hP.onto hA hB1 fun x hx => ⟨fun v => x v - a v.1, fun m => hsub _ _ (hx m) (ha _), ?_⟩
    rw [evA x hx, evB _ fun m => hsub _ _ (hx m) (ha _)]
    simp only [add_sub_cancel, le_refl]
  have lBA : Desingularization.NonarchimedeanAnalysis.supNorm B1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm A := by
    refine supNorm_le_of_forall_exists_norm_evalTsum_le hP.onto hB1 hA fun x hx => ⟨fun v => a v.1 + x v, fun m => hadd _ _ (ha _) (hx m), ?_⟩
    rw [evA _ fun m => hadd _ _ (ha _) (hx m), evB x hx]
  calc blockNorm S hj ab (fun s => g (c s)) h = Desingularization.NonarchimedeanAnalysis.supNorm A := rfl
    _ = Desingularization.NonarchimedeanAnalysis.supNorm B1 := le_antisymm lAB lBA
    _ = Desingularization.NonarchimedeanAnalysis.supNorm B2 := le_antisymm hSupNormLe l12
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) := by rw [eR, supNorm_map_of_isometry g hg]
    _ = blockNorm S hj 0 c h := by
      unfold blockNorm
      simp_rw [AnalyticFrames.RootComponentDecomposition.fiberAt_zero hj]

end Desingularization.LogResolution.DeckTransformations.CoefficientComposition

end BlockNormSmallResidueField

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem blockNormTranslationInvariant_of_relativePBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : Desingularization.LogResolution.FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hVol : Desingularization.LogResolution.FiberSystems.FiberSystemBaseChangeAndVolume k p)
    (hFH : Desingularization.LogResolution.FiberSystems.FiberSystemHomogeneous k) : BlockNormTranslationInvariant k p := by
  intro K P _ _ _ _ _ v G η hvff _ _ hsm n t j hj S hP ht a g ha hg hga r c h
  obtain ⟨-, y, hy, -⟩ := hSep K n j S.a t S.M (fun m => S.base_mem m) ht S.pow_mem
  exact CoefficientComposition.blockNorm_eq_blockNorm_zero_of_cardLtResidueField hVC hVol hFH hj S hP y hy a g ha hg hga r c h hsm

end Desingularization.LogResolution.DeckTransformations
