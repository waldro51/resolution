import Desingularization.LogResolution.AdditivePolynomials.BaseInclusion

section DeckDisplacement

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n}

lemma hasBoundedCoeffs_of_hasIntegralCoeffs {σ : ℕ} {Q : Type u} [NormedField Q] {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨1, hf⟩

lemma hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hδ.1 m).1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

lemma norm_apply_eq_supNorm_sub_X (Y : DescentLevel p η t j hj .top) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    {a : Fin j → P} (ha : IsDeckDisplacementValue Y δ₀ a) (m : Fin j) : ‖a m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  have hd := hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (δ₀ m - X m)) := hasBoundedCoeffs_baseToAll hj hd
  let f : Y.O := ⟨baseToAll hj (δ₀ m - X m), (Y.O_eq _).2 hb⟩
  rw [ha m f rfl, Y.ξ_iso f]
  exact supNorm_baseToAll hj hd

lemma norm_eq_displacement_of_isDeckDisplacementValue (Y : DescentLevel p η t j hj .top) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    {a : Fin j → P} (ha : IsDeckDisplacementValue Y δ₀ a) : ‖a‖ = displacement δ₀ := by
  have h0 : 0 ≤ displacement δ₀ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun m => ?_
    rw [norm_apply_eq_supNorm_sub_X Y hδ ha m]
    exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Set.finite_range _).bddAbove m
  · show (⨆ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) ≤ _
    refine Real.iSup_le (fun m => ?_) (norm_nonneg _)
    rw [← norm_apply_eq_supNorm_sub_X Y hδ ha m]
    exact norm_le_pi_norm a m

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end DeckDisplacement

section EvaluationRingHom

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

def extendByZero (_hj : j ≤ n) (a : Fin j → P) : Fin n → P := fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else 0

lemma extendByZero_castLE (hj : j ≤ n) (a : Fin j → P) (m : Fin j) : extendByZero hj a (Fin.castLE hj m) = a m := by
  simp [extendByZero, m.2]

lemma norm_extendByZero_le (hj : j ≤ n) {a : Fin j → P} {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : ∀ m, ‖a m‖ ≤ ρ) (i : Fin n) :
    ‖extendByZero hj a i‖ ≤ ρ := by
  unfold extendByZero
  split_ifs
  · exact ha _
  · simpa using hρ

lemma monomialEval_mapDomain_castLE (hj : j ≤ n) (A : Fin n → P) (d : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval A (Finsupp.mapDomain (Fin.castLE hj) d) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => A (Fin.castLE hj m)) d := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma evalTsum_baseToAll (hj : j ≤ n) (A : Fin n → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum A (baseToAll hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => A (Fin.castLE hj m)) f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq]
  · congr 1
    funext d
    rw [coeff_mapDomain_castLE_baseToAll, monomialEval_mapDomain_castLE]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases hr : IsSupportedBelow j I
    · exact ⟨restrictBase hj I, mapDomain_castLE_restrictBase hj hr⟩
    · exfalso
      apply hI
      rw [coeff_baseToAll, if_neg hr, zero_mul]

lemma evalTsum_zero {σ : Type} (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

variable [CompleteSpace P] {σ : Type} [LinearOrder σ] [Finite σ]

lemma norm_evalTsum_sub_constantCoeff_le {A : σ → P} {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : ∀ m, ‖A m‖ ≤ ρ)
    (hC : 0 ≤ C) {f : MvPowerSeries σ P} (hf : ∀ I, ‖coeff I f‖ ≤ C) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum A f - constantCoeff f‖ ≤ ρ * C := by
  classical
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (fun m => (hA m).trans_lt hρ1) (⟨C, hf⟩ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, hs.tsum_eq_add_tsum_ite 0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, mul_one, coeff_zero_eq_constantCoeff_apply,
    add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hC) fun I => ?_
  split_ifs with hI
  · simpa using mul_nonneg hρ0 hC
  · rw [norm_mul, mul_comm ρ C]
    refine mul_le_mul (hf I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hA I).trans ?_) (norm_nonneg _) hC
    have hd : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
    simpa using pow_le_pow_of_le_one hρ0 hρ1.le hd

noncomputable def evalRingHom {R : Type*} [Ring R] (T : R →+* MvPowerSeries σ P) (hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x))
    (A : σ → P) (hA : ∀ m, ‖A m‖ < 1) : R →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum A (T x)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hA (hT x) (hT y)]
  map_zero' := by rw [map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by rw [map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hA (hT x) (hT y)]

lemma evalRingHom_apply {R : Type*} [Ring R] (T : R →+* MvPowerSeries σ P) (hT : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T x))
    (A : σ → P) (hA : ∀ m, ‖A m‖ < 1) (x : R) : evalRingHom T hT A hA x = Desingularization.NonarchimedeanAnalysis.evalTsum A (T x) := rfl

end

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end EvaluationRingHom
