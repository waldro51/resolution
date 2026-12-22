module

public import Desingularization.LogResolution.AdditivePolynomials.VanishingConstantCoeffs
public import Desingularization.BoundedPowerSeries.IsometryMap
public import Desingularization.LogResolution.AdditivePolynomials.BaseSupportedSeries
public import Desingularization.LogResolution.PurelyInseparableApproximation.GroundFieldApproximation
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame

@[expose] public section

section FiberCoefficients

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma fiberCoeff_baseToAll_mul (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (baseToAll hj f * G) I = f * fiberCoeff hj G I := by
  classical
  ext J
  rw [coeff_fiberCoeff, coeff_mul, coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => (Finsupp.mapDomain (Fin.castLE hj) x.1,
    Finsupp.mapDomain (Fin.castLE hj) x.2 + Finsupp.mapDomain Subtype.val I)) ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ hde _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hde ⊢
    simp only
    rw [← add_assoc, ← Finsupp.mapDomain_add, hde]
  · rintro ⟨d, e⟩ _ _ ⟨d', e'⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Finsupp.mapDomain_injective (castLE_injective hj) heq.1
    have h2 := Finsupp.mapDomain_injective (castLE_injective hj) (add_right_cancel heq.2)
    rw [h1, h2]
  · rintro ⟨x, y⟩ hxy hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    simp only at hxy hne
    have hx : coeff x (baseToAll hj f) ≠ 0 := left_ne_zero_of_mul hne
    rw [coeff_baseToAll] at hx
    have hR : SupportInBase j x := by
      by_contra h; rw [if_neg h] at hx; exact hx rfl
    have hx0 : ∀ m : Fin n, j ≤ (m : ℕ) → x m = 0 := fun m hm => by
      by_contra h
      have := hR m (Finsupp.mem_support_iff.2 h)
      omega
    have hy : Finsupp.mapDomain (Fin.castLE hj) (restrictBase hj y) + Finsupp.mapDomain Subtype.val I = y := by
      ext m
      have e := DFunLike.congr_fun hxy m
      rw [Finsupp.add_apply, Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_subtypeVal_apply] at e
      rw [Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_subtypeVal_apply]
      by_cases hm : (m : ℕ) < j
      · rw [dif_pos hm, dif_neg (by omega), add_zero, restrictBase_apply]; rfl
      · rw [dif_neg hm, dif_pos (by omega), zero_add]
        rw [dif_neg hm, dif_pos (by omega), zero_add, hx0 m (by omega), zero_add] at e
        exact e.symm
    have hJ : restrictBase hj x + restrictBase hj y = J := by
      ext m
      have e := DFunLike.congr_fun hxy (Fin.castLE hj m)
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (castLE_injective hj), mapDomain_subtypeVal_apply,
        dif_neg (by simp)] at e
      rw [Finsupp.add_apply, restrictBase_apply, restrictBase_apply, e, add_zero]
    refine ⟨(restrictBase hj x, restrictBase hj y), ?_, ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; exact hJ
    · simp only
      rw [coeff_fiberCoeff, hy]
      rw [coeff_baseToAll, if_pos hR] at hne
      exact hne
    · simp only [Prod.mk.injEq]
      exact ⟨mapDomain_castLE_restrictBase hj hR, hy⟩
  · rintro ⟨d, e⟩ _ _
    simp only
    rw [coeff_mapDomain_baseToAll, coeff_fiberCoeff]

lemma fiberCoeff_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff hj (∑ i ∈ s, F i) I = ∑ i ∈ s, fiberCoeff hj (F i) I := by
  ext J; simp only [coeff_fiberCoeff, map_sum]

lemma hasBoundedCoeffs_fiberCoeff (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj F I) := by
  obtain ⟨C, hC⟩ := hF
  exact ⟨C, fun _ => hC _⟩

lemma supNorm_fiberCoeff_le (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj F I) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF _

variable [IsUltrametricDist P] [CompleteSpace P]

lemma evalTsum_sum {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

end

section

theorem tensorNorm_eq_iSup_blockNorm {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
    (S : TangentModelData p ι t j) (hj : j ≤ n) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h : Fin r → S.M) (hΦ : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ (h s))) :
    tensorNorm S hj c h = ⨆ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  set F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := ∑ s, baseToAll hj (c s) * S.Φ (h s) with hFdef
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_baseToAll hj (hc s)) (hΦ s)
  have hw : tensorNorm S hj c h = Desingularization.NonarchimedeanAnalysis.supNorm F := rfl
  have hfib : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ I,
      ‖coeff I (∑ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (c s) • restrictToFiberAt hj a (S.Φ (h s)))‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj F I)‖ := by
    intro a ha I
    congr 1
    rw [map_sum, hFdef, fiberCoeff_sum, evalTsum_sum ha _ _
      (fun s => hasBoundedCoeffs_fiberCoeff hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_baseToAll hj (hc s)) (hΦ s)) I)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [fiberCoeff_baseToAll_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hc s) (hasBoundedCoeffs_fiberCoeff hj (hΦ s) I), coeff_smul]
    rfl
  have hbdd : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ I, ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (fiberCoeff hj F I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun a ha I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hasBoundedCoeffs_fiberCoeff hj hF I)).trans (supNorm_fiberCoeff_le hj hF I)
  have hfb : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (c s) • restrictToFiberAt hj a (S.Φ (h s))) :=
    fun a ha => ⟨Desingularization.NonarchimedeanAnalysis.supNorm F, fun I => by rw [hfib a ha I]; exact hbdd a ha I⟩
  have hblk : ∀ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
    intro a
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by rw [hfib a.1 a.2 I]; exact hbdd a.1 a.2 I
  have hB : BddAbove (Set.range fun a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} =>
      blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm F, by rintro _ ⟨a, rfl⟩; exact hblk a⟩
  have hne : Nonempty {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} := ⟨⟨0, fun m => by simp⟩⟩
  rw [hw]
  apply le_antisymm
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Real.iSup_nonneg fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => ?_
    have e : ‖coeff K F‖ = ‖coeff (restrictBase hj K) (fiberCoeff hj F (restrictFiber (j := j) K))‖ := by
      rw [coeff_fiberCoeff, mapDomain_restrictBase_add_mapDomain_restrictFiber hj K]
    rw [e]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberCoeff hj hF _) _).trans ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField hP (hasBoundedCoeffs_fiberCoeff hj hF _)]
    refine ciSup_le fun a => le_ciSup_of_le hB a ?_
    rw [← hfib a.1 a.2]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hfb a.1 a.2) _
  · exact ciSup_le hblk

end

end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end FiberCoefficients

section TupleEvaluation

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
open MvPowerSeries

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def evalTuple (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (z : Fin j → P) : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (σ m)

lemma comp_comp [CompleteSpace P] {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)) f := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha2 (le_max_right ρ1 ρ2))
    (le_max_of_le_left h10) (max_lt h11 h21) hf

lemma evalTsum_comp [CompleteSpace P] {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum z (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalTuple σ z) f := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (ha2 m).trans (le_max_right _ _)) hf

lemma evalTuple_inOpenUnitPolydisc [CompleteSpace P] {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple σ z) := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  intro m
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun m => (ha2 m).trans (le_max_right _ _)) m) (max_lt h11 h21)

lemma evalTuple_evalTuple_eq_self_of_comp_eq_X [CompleteSpace P] {σ τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (τ m)) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : evalTuple τ (evalTuple σ z) = z := by
  funext m
  show Desingularization.NonarchimedeanAnalysis.evalTsum (evalTuple σ z) (τ m) = z m
  rw [← evalTsum_comp hσ hz (hτ m), h m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalTsum_map_eq_of_isometry [CompleteSpace P] (g gi : P →+* P) (hgi : ∀ x, gi (g x) = x)
    (hgs : ∀ x, ‖gi x‖ = ‖x‖) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : Fin j → P}
    (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (map gi F) = gi (Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a i)) F) := by
  have hc : Continuous gi := (AddMonoidHomClass.isometry_of_norm gi hgs).continuous
  have hga : ∀ m, ‖(fun i => g (a i)) m‖ < 1 := fun m => by simpa [hg] using ha m
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [show (∑' I, coeff I F * I.prod fun m e => (fun i => g (a i)) m ^ e) =
    ∑' I, coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun i => g (a i)) I from rfl, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hga hF).map_tsum gi hc]
  congr 1; funext I
  simp [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow, hgi]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

theorem isDeckTransformation_conj
    (S : TangentModelData p ι t j) (hj : j ≤ n) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (τ τinv : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτinv : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τinv) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (τinv m) = X m) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τinv (τ m) = X m)
    (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap S hj m) = map (g : P →+* P) (baseMap S hj m))
    (hB : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M),
        blockNorm S hj (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τ m)) (fun s => g (c s)) h = blockNorm S hj a₀ c h)
    (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hδ : IsDeckTransformation S hj δ₁)
    (hsame : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → SameBlock S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ₁ m))
    (hW1 : ∀ (r : ℕ) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) → ∀ h : Fin r → S.M,
        tensorNorm S hj c h = ⨆ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) h) :
    IsDeckTransformation S hj (fun m => map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (τinv m)))) := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg (g.symm x), AlgEquiv.apply_symm_apply]
  set T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (τinv m)) with hT
  have hTa : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism T := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hτ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hδ.1 hτinv)
  have hTb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T m) := fun m => (hTa.1 m).1.hasBoundedCoeffs
  set δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => map (g.symm : P →+* P) (T m) with hδ'
  have hδa : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ' := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_map (g.symm : P →+* P) hgs hTa
  have hbd : ∀ {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ → ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ m) := fun h m => (h.1 m).1.hasBoundedCoeffs
  have hpt : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → evalTuple δ' a = fun m => g.symm (evalTuple τinv (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) m) := by
    intro a ha
    have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g (a i)) := fun m => by rw [hg]; exact ha m
    funext m
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (map (g.symm : P →+* P) (T m)) = _
    rw [evalTsum_map_eq_of_isometry (g : P →+* P) (g.symm : P →+* P) (fun x => by simp) hgs hg ha (hTb m)]
    show g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a i)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (τinv m)))) = _
    rw [evalTsum_comp hτ hga ((Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hδ.1 hτinv).1 m).1.hasBoundedCoeffs, evalTsum_comp hδ.1 (evalTuple_inOpenUnitPolydisc hτ hga) (hbd hτinv m)]
    rfl
  have hβpart : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (baseMap S hj m) = baseMap S hj m := by
    intro m
    obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδa
    have hmg : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (g : P →+* P) (map (g.symm : P →+* P) F) = F := fun F => by
      ext I; simp [coeff_map]
    have e1 : map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (baseMap S hj m)) = map (g : P →+* P) (baseMap S hj m) := by
      rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.map_comp (g : P →+* P) hg hadm hρ0 hρ1 (hβb m)]
      have hTT : (fun l => map (g : P →+* P) (δ' l)) = T := funext fun l => hmg (T l)
      rw [hTT, ← hβ m, comp_comp hTa hτ (hβb m)]
      have hD : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp T (τ l) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ₁ l) := by
        intro l
        have hTeq : T = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ₁ l)) (τinv m) :=
          funext fun m => comp_comp hτ hδ.1 (hbd hτinv m)
        rw [hTeq, ← comp_comp (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.isPolydiscAutomorphism_comp hτ hδ.1) hτinv (hbd hτ l), h2 l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
      rw [show (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp T (τ l)) = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ₁ l) from funext hD,
        ← comp_comp hτ hδ.1 (hβb m), hδ.2.1 m]
    ext I
    have := congrArg (coeff I) e1
    simp only [coeff_map] at this
    exact g.injective this
  have hkey : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ (r : ℕ) (x : Fin r → P) (h : Fin r → S.M),
      blockNorm S hj a x h = blockNorm S hj (evalTuple δ' a) x h := by
    intro a ha r x h
    have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g (a i)) := fun m => by rw [hg]; exact ha m
    have hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple τ (fun i => g (a i))) := evalTuple_inOpenUnitPolydisc hτ hga
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) := evalTuple_inOpenUnitPolydisc hδ.1 hb
    have hga' : (fun i => g (evalTuple δ' a i)) = evalTuple τinv (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) := by
      rw [hpt a ha]; funext i; simp
    have hb' : evalTuple τ (fun i => g (evalTuple δ' a i)) = evalTuple δ₁ (evalTuple τ (fun i => g (a i))) := by
      rw [hga', evalTuple_evalTuple_eq_self_of_comp_eq_X hτinv h2 (hbd hτ) hw]
    have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple δ' a) := evalTuple_inOpenUnitPolydisc hδa ha
    calc blockNorm S hj a x h = blockNorm S hj (evalTuple τ (fun i => g (a i))) (fun s => g (x s)) h :=
          (hB a ha r x h).symm
      _ = blockNorm S hj (evalTuple δ₁ (evalTuple τ (fun i => g (a i)))) (fun s => g (x s)) h :=
          (hsame _ hb).2 r _ h
      _ = blockNorm S hj (evalTuple τ (fun i => g (evalTuple δ' a i))) (fun s => g (x s)) h := by rw [hb']
      _ = blockNorm S hj (evalTuple δ' a) x h := hB _ ha' r x h
  have hsurj : Function.Surjective (fun a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} =>
      (⟨evalTuple δ' a.1, evalTuple_inOpenUnitPolydisc hδa a.2⟩ : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a})) := by
    rintro ⟨b₀, hb₀⟩
    obtain ⟨ε, hε, hε1, hε2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
    have hgb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g (b₀ i)) := fun m => by rw [hg]; exact hb₀ m
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple τ (fun i => g (b₀ i))) := evalTuple_inOpenUnitPolydisc hτ hgb
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) := evalTuple_inOpenUnitPolydisc hε hy
    have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i))))) := evalTuple_inOpenUnitPolydisc hτinv hw
    have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => g.symm (evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) i)) := fun m => by
      rw [hgs]; exact hu m
    refine ⟨⟨_, ha⟩, Subtype.ext ?_⟩
    show evalTuple δ' _ = b₀
    rw [hpt _ ha]
    have e1 : (fun i => g (g.symm (evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) i))) =
        evalTuple τinv (evalTuple ε (evalTuple τ (fun i => g (b₀ i)))) := by funext i; simp
    rw [e1, evalTuple_evalTuple_eq_self_of_comp_eq_X hτinv h2 (hbd hτ) hw, evalTuple_evalTuple_eq_self_of_comp_eq_X hε hε2 (hbd hδ.1) hy, evalTuple_evalTuple_eq_self_of_comp_eq_X hτ h1 (hbd hτinv) hgb]
    funext m; simp
  refine ⟨hδa, hβpart, ?_⟩
  intro r c h hc
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδa
  have hc' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s)) := fun s => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le (hc s)
  rw [hW1 r _ hc' h, hW1 r c hc h]
  have hL : ∀ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a},
      blockNorm S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s))) h =
      (fun b : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} => blockNorm S hj b.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum b.1 (c s)) h)
        ⟨evalTuple δ' a.1, evalTuple_inOpenUnitPolydisc hδa a.2⟩ := by
    intro a
    have e : (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.evalTsum (evalTuple δ' a.1) (c s) :=
      funext fun s => evalTsum_comp hδa a.2 (hc s)
    rw [e, hkey a.1 a.2]
  rw [iSup_congr hL]
  exact congrArg sSup (hsurj.range_comp (fun b : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a} =>
    blockNorm S hj b.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum b.1 (c s)) h))

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end TupleEvaluation

section IsometricExtensionCommuting

section BaseMapTaylor

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

lemma constantCoeff_jacobian {j : ℕ} {P : Type u} [NormedField P] (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ) = Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) := by
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F)

lemma subst_map_mem_boundedSeries {h : P ≃ₐ[k] P} (hh : ∀ x, ‖h x‖ = ‖x‖) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0) (f : U.O) :
    subst σ (map (h : P →+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ U.O := by
  have := completeSpace_of_framedSeriesSetting U
  obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0]
  exact (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha h0 h1.le (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map (h : P →+* P) hh (hasBoundedCoeffs_boundedSeries U f)))

lemma comp_map_taylor_eq_self {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : U.IsInducedAction h H σ)
    (hh : ∀ x, ‖h x‖ = ‖x‖) (x : U.K') (g : K) (hx : (x : P) = η g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (h : P →+* P) ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = ((U.taylor x : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hH.2.2.2.1]
  set c' : U.O := ⟨_, subst_map_mem_boundedSeries hh hH.2.2.1 hH.2.2.2.1 (U.taylor x)⟩
  have h1 : H (U.jO (U.taylor x)) = U.jO c' := hH.2.2.2.2 (U.taylor x) c' rfl
  have hk : toAffinoid U x = ⟨η g, U.hL g⟩ := Subtype.ext hx
  have h2 : H (U.jO (U.taylor x)) = U.jO (U.taylor x) := by
    rw [← U.compat x]; show H (U.jA (toAffinoid U x)) = U.jA (toAffinoid U x)
    rw [hk]; exact hH.2.1 g
  have := eq_of_ofBoundedSeries_eq (h2.symm.trans h1)
  exact congrArg Subtype.val this.symm

variable (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)

omit hKj hw hOnly hΦ hηK in
include Fr in
lemma map_coord_mem_coeffField (m : Fin j) : η (t (Fin.castLE hj m)) ∈ U.K' := by
  rw [Fr.K']
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩

include Fr hKj hw hOnly hΦ hηK in
lemma baseMap_eq_comp_coordChange_taylor (m : Fin j) : baseMap Y.S hj m =
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w ((U.taylor ⟨η (t (Fin.castLE hj m)), map_coord_mem_coeffField Y Fr m⟩ : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  set h : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have e := hΦ h ⟨η h, hηK h⟩ rfl
  show fiberCoeff hj (Y.S.Φ h) 0 = _
  rw [← e]
  exact fiberCoeff_taylorCompleted_eq_comp_taylor Y Fr hw hKj hOnly _ _ rfl

omit hKj hw hOnly hΦ hηK in
lemma hasBoundedCoeffs_seriesMap (h : Y.S.M) (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S.Φ h) := by
  rw [← hΦ h ⟨η h, hηK h⟩ rfl]; exact ⟨_, Y.tayj_le _⟩

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end BaseMapTaylor

section IsometryAutomorphism

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

def mkAut {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := ⟨τ, hτ⟩

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F)
  (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)
  {h : P ≃ₐ[k] P} (hh : IsIsometryFixing (η.fieldRange : Set P) h) {H : U.OO ≃+* U.OO}
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : U.IsInducedAction h H σ)
  {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
  (hτβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap Y.S hj m) = map (h : P →+* P) (baseMap Y.S hj m))
  (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)))

lemma norm_apply_of_isIsometryFixing (hh : IsIsometryFixing (η.fieldRange : Set P) h) : ∀ x, ‖h.toRingEquiv x‖ = ‖x‖ := hh.1
lemma norm_symm_apply_of_isIsometryFixing (hh : IsIsometryFixing (η.fieldRange : Set P) h) : ∀ x, ‖h.toRingEquiv.symm x‖ = ‖x‖ := fun x => by
  have := hh.1 (h.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm

include Fr hKj hw hOnly hΦ hηK hh hH hτA hτ0 hτβ hjac in
theorem mkAut_mul_conj_coordChange_eq_one : mkAut τ hτA * (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry h.toRingEquiv (norm_apply_of_isIsometryFixing hh) (mkAut Y.w hw)⁻¹ *
    mkAut σ hH.2.2.1 * mkAut Y.w hw) = 1 := by
  set W : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut Y.w hw
  set Sg : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut σ hH.2.2.1
  set T : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut τ hτA
  set g := h.toRingEquiv
  have hg := norm_apply_of_isIsometryFixing hh
  set sh := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W
  have hZW : ConstantCoeffsZero W := constantCoeff_coordChange Y
  have hZ : ConstantCoeffsZero (T * sh) :=
    constantCoeffsZero_mul hτ0 (constantCoeffsZero_mul (constantCoeffsZero_mul (constantCoeffsZero_mapAutOfIsometry g hg (constantCoeffsZero_inv hZW)) hH.2.2.2.1) hZW)
  have hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (baseMap Y.S hj a)).det ≠ 0 := by
    rw [← constantCoeff_jacobian]; exact hjac.1
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m) := fun m => by
    rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK m]
    obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha h0 h1.le (hasBoundedCoeffs_taylor U _)
  have hfix : ∀ l, subst (T * sh).1 (baseMap Y.S hj l) = baseMap Y.S hj l := by
    intro l
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hZ, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul T sh (hβb l)]
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp sh.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (baseMap Y.S hj l)) = _
    rw [hτβ l]
    conv_lhs => rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK l]
    conv_rhs => rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK l]
    set bu := ((U.taylor ⟨η (t (Fin.castLE hj l)), map_coord_mem_coeffField Y Fr l⟩ : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    have hbu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs bu := hasBoundedCoeffs_taylor U _
    obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
    have e1 : map (h : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Y.w bu) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W).1 (map (h : P →+* P) bu) :=
      Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.map_comp (h : P →+* P) hh.1 ha h0 h1 hbu
    rw [e1, ← Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ _ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hbu)]
    have e2 : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W * sh = Sg * W := by
      simp only [sh, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [e2, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ _ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hbu)]
    congr 1
    exact comp_map_taylor_eq_self hH hh.1 _ _ rfl
  have hk := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.eq_X_of_subst_eq_self hZ hdet hfix
  exact Subtype.ext (by rw [hk]; rfl)

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end IsometryAutomorphism

section ContinuityOfIsometries

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

lemma eq_of_continuous_of_eqOn_generators (φ₁ φ₂ : U.OO →+* U.OO) (h1 : Continuous φ₁) (h2 : Continuous φ₂)
    (hO : ∀ f, φ₁ (U.jO f) = φ₂ (U.jO f)) (hA : ∀ g, φ₁ (U.jA ⟨η g, U.hL g⟩) = φ₂ (U.jA ⟨η g, U.hL g⟩))
    (x : U.OO) : φ₁ x = φ₂ x := by
  set S : Set U.OO := {y | ∃ (s : ℕ) (c : Fin s → U.O) (g : Fin s → K),
    y = ∑ i, U.jO (c i) * U.jA ⟨η (g i), U.hL (g i)⟩}
  have hS : S ⊆ {y | φ₁ y = φ₂ y} := by
    rintro _ ⟨s, c, g, rfl⟩
    simp only [Set.mem_setOf_eq, map_sum, map_mul, hO, hA]
  have hx : x ∈ closure S := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨s, c, g, hlt⟩ := U.dense x ε hε
    exact ⟨_, ⟨s, c, g, rfl⟩, by rw [dist_eq_norm]; exact hlt⟩
  exact ((isClosed_eq h1 h2).closure_subset_iff.2 hS) hx

lemma continuous_of_norm_map_eq (φ : U.OO →+* U.OO) (h : ∀ x, ‖φ x‖ = ‖x‖) : Continuous φ :=
  (AddMonoidHomClass.isometry_of_norm φ h).continuous

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end ContinuityOfIsometries

section IsometricExtensionCommuting

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames Desingularization.PolydiscAutomorphisms Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p]
  {η : K →ₐ[k] P} {j n : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j} {F : OrthonormalFlagFrame Y.T.toUltrametricSetting}
  (Fr : U.BuiltFrom Y.T.toUltrametricSetting F) (D : DeckGroupAction U)
  (hKj : Y.Kj = Y.T.K') (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism Y.w)
  (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hΦ : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hηK : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hDC : IsDeckCorrespondence Y U D) (hDF : DeckTransformProperties Y.S hj) (hB : IsometriesTransitiveOnBlocks Y.S hj) (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)))
  {h : P ≃ₐ[k] P} (hh : IsIsometryFixing (η.fieldRange : Set P) h) {H : U.OO ≃+* U.OO}
  {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : U.IsInducedAction h H σ)

include Fr hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH in
theorem exists_le_displacement_isIsometricExtension_comm {δ : U.AA ≃+* U.AA} (hδ : δ ∈ D.Γ) :
    ∃ δ' ∈ D.Γ, D.d δ' ≤ D.d δ ∧ ∃ Δ Δ' : U.OO ≃+* U.OO, U.IsIsometricExtension δ Δ ∧ U.IsIsometricExtension δ' Δ' ∧
      ∀ f, Δ (H f) = H (Δ' f) := by
  obtain ⟨δ₁, hdeck, hcorr, -⟩ := hDC.1 δ hδ
  have hcond : ∀ h' : Y.S.M, h (η h') = Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ : Fin n => (0 : P)) (Y.S.Φ h') := by
    intro h'
    rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.evalTsum_zero, Y.S.vc.const h']
    exact hh.2 _ ⟨h', rfl⟩
  obtain ⟨τ, hτA, hτ0', hτβ, hτB⟩ := hB h (fun _ => 0) hh.1 (fun m => by simp) hcond
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => hτ0' m
  set g := h.toRingEquiv
  have hg := norm_apply_of_isIsometryFixing hh
  have hg' := norm_symm_apply_of_isIsometryFixing hh
  set W : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut Y.w hw
  set Sg : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut σ hH.2.2.1
  set T : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut τ hτA
  set D1 : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := mkAut δ₁ hdeck.1
  have r2 := mkAut_mul_conj_coordChange_eq_one Y Fr hKj hw hOnly hΦ hηK hh hH hτA hτ0 hτβ hjac
  have hC1 := comp_coordChange_substSeries_eq_comp Y Fr D hKj hw hOnly hδ hdeck.1 hcorr
  have hgamB : ∀ (d' : ℝ) (δ₀ : U.AA ≃+* U.AA) (h₀ : IsBoundedMove U d' δ₀) m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (substSeries h₀ m) :=
    fun _ _ h₀ m => (hasIntegralCoeffs_substSeries h₀ m).hasBoundedCoeffs
  have hGm : (W * D1 * W⁻¹).1 = substSeries (isBoundedMove_displacement D hδ) := by
    funext m
    calc (W * D1 * W⁻¹).1 m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (Y.w m)) := rfl
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W.1 (substSeries (isBoundedMove_displacement D hδ) m)) := by rw [← hC1 m]; rfl
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * W⁻¹).1 (substSeries (isBoundedMove_displacement D hδ) m) := (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul W W⁻¹ (hgamB _ _ _ m)).symm
      _ = substSeries (isBoundedMove_displacement D hδ) m := by rw [mul_inv_cancel]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m) := fun m => by
    rw [baseMap_eq_comp_coordChange_taylor Y Fr hKj hw hOnly hΦ hηK m]
    obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hw
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp ha h0 h1.le (hasBoundedCoeffs_taylor U _)
  have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ ((T⁻¹).1 m) = X m := fun m => by
    have := congrArg (fun a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P => a.1 m) (inv_mul_cancel T); exact this
  have h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T⁻¹).1 (τ m) = X m := fun m => by
    have := congrArg (fun a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P => a.1 m) (mul_inv_cancel T); exact this
  have hW1 : ∀ (r : ℕ) (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) → ∀ hs : Fin r → Y.S.M,
      tensorNorm Y.S hj c hs = ⨆ a : {a : Fin j → P // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a}, blockNorm Y.S hj a.1 (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (c s)) hs :=
    fun r c hc hs => tensorNorm_eq_iSup_blockNorm Y.S hj U.big c hc hs (fun s => hasBoundedCoeffs_seriesMap Y (hs s) hΦ hηK)
  set D1' : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (T⁻¹ * D1 * T)
  have hdeck' : IsDeckTransformation Y.S hj D1'.1 :=
    isDeckTransformation_conj Y.S hj U.big h hh.1 τ (T⁻¹).1 hτA (T⁻¹).2 hτ0 h1 h2 hβb hτβ hτB δ₁ hdeck
      (hDF.same δ₁ hdeck) hW1
  obtain ⟨δ', hδ', hcorr', -⟩ := hDC.2 D1'.1 hdeck'
  set G' : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (Sg * (W * D1 * W⁻¹) * Sg⁻¹)
  have hconj : G' * W = W * D1' := mapAutOfIsometry_symm_conj_mul_eq g hg hg' W Sg T D1 r2
  have hC1' := comp_coordChange_substSeries_eq_comp Y Fr D hKj hw hOnly hδ' hdeck'.1 hcorr'
  have hgam' : substSeries (isBoundedMove_displacement D hδ') = G'.1 := by
    funext m
    calc substSeries (isBoundedMove_displacement D hδ') m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * W⁻¹).1 (substSeries (isBoundedMove_displacement D hδ') m) := by
          rw [mul_inv_cancel]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W.1 (substSeries (isBoundedMove_displacement D hδ') m)) := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul W W⁻¹ (hgamB _ _ _ m)
      _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D1'.1 (W.1 m)) := by
          change _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D1'.1 (Y.w m)); rw [← hC1' m]; rfl
      _ = ((W * D1') * W⁻¹).1 m := rfl
      _ = ((G' * W) * W⁻¹).1 m := by rw [hconj]
      _ = G'.1 m := by rw [mul_inv_cancel_right]
  have hd0 := (D.d_lt δ hδ).1
  have hdd : D.d δ' ≤ D.d δ := by
    refine (D.d_eq δ' hδ' _ hd0).2 fun i y hy => ?_
    have hy' : y = toAffinoid U (U.u i) := Subtype.ext hy
    have hc : constantCoeff (substSeries (isBoundedMove_displacement D hδ') i) = (δ' y : P) - y := by
      rw [substSeries, map_sub, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor, coeff_zero_eq_constantCoeff_apply, constantCoeff_C,
        coe_restrictSubfield, hy']; rfl
    rw [← hc, hgam']
    have hSZ : ConstantCoeffsZero Sg⁻¹ := constantCoeffsZero_inv hH.2.2.2.1
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (D.d δ) σ := fun m => ⟨(hH.2.2.1.1 m).1, by rw [hH.2.2.2.1 m, norm_zero]; exact hd0⟩
    have hgA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (D.d δ) (substSeries (isBoundedMove_displacement D hδ)) := isAdmissibleSubst_substSeries (isBoundedMove_displacement D hδ)
    calc ‖constantCoeff (G'.1 i)‖
        = ‖constantCoeff ((Sg * (W * D1 * W⁻¹) * Sg⁻¹).1 i)‖ := by
          show ‖constantCoeff (map (g.symm : P →+* P) _)‖ = _
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
          exact hg' _
      _ = ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries (isBoundedMove_displacement D hδ)) (σ i))‖ := by
          have e1 : (Sg * (W * D1 * W⁻¹) * Sg⁻¹).1 i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Sg⁻¹.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * D1 * W⁻¹).1 (σ i)) := rfl
          have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (W * D1 * W⁻¹).1 (σ i)) :=
            (show Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((Sg * (W * D1 * W⁻¹)).1 i) from ((Sg * (W * D1 * W⁻¹)).2.1 i).1.hasBoundedCoeffs)
          rw [e1, constantCoeff_comp_of_constantCoeffsZero _ hSZ hb, hGm]
      _ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (substSeries (isBoundedMove_displacement D hδ) m)) (σ i)‖ := by
          rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.constantCoeff_comp hgA hd0 (D.d_lt δ hδ).2 (hH.2.2.1.1 i).1.hasBoundedCoeffs]
      _ ≤ D.d δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA hd0 (D.d_lt δ hδ).2.le (fun m => (hgA m).2) i
  obtain ⟨Δ, hΔ, hΔO, hΔc⟩ := exists_isIsometricExtension_of_mem_group D hδ
  obtain ⟨Δ₂, hΔ₂, hΔ₂O, hΔ₂c⟩ := exists_isIsometricExtension_of_mem_group D hδ'
  have hHc : Continuous H := continuous_of_norm_map_eq (H : U.OO →+* U.OO) hH.1
  have hHs : ∀ x, ‖H.symm x‖ = ‖x‖ := fun x => by
    have := hH.1 (H.symm x); rw [RingEquiv.apply_symm_apply] at this; exact this.symm
  have hHsc : Continuous H.symm := continuous_of_norm_map_eq (H.symm : U.OO →+* U.OO) hHs
  set Δ' : U.OO ≃+* U.OO := H.trans (Δ.trans H.symm)
  have hΔ'c : Continuous (Δ' : U.OO →+* U.OO) := hHsc.comp (hΔc.comp hHc)
  have hN2 : ∀ f : U.O, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (h : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G'.1 f)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries (isBoundedMove_displacement D hδ)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (h : P →+* P) f)) := by
    intro f
    have hf := hasBoundedCoeffs_boundedSeries U f
    obtain ⟨ρ, h0, h1', ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism G'.2
    rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.map_comp (h : P →+* P) hh.1 ha h0 h1' hf]
    have e : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg G' = Sg * (W * D1 * W⁻¹) * Sg⁻¹ := Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry_symm_apply g.symm hg' hg _
    change Desingularization.NonarchimedeanAnalysis.Polydisc.comp Sg.1 (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg G').1 (map (h : P →+* P) f)) = _
    rw [e, ← Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ Sg (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hf), inv_mul_cancel_right,
      Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.comp_unitPolydiscAut_mul _ _ (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.hasBoundedCoeffs_map _ hh.1 hf), hGm]
    rfl
  have heq : ∀ x, (Δ' : U.OO →+* U.OO) x = (Δ₂ : U.OO →+* U.OO) x := by
    refine eq_of_continuous_of_eqOn_generators (Δ' : U.OO →+* U.OO) Δ₂ hΔ'c hΔ₂c (fun f => ?_) (fun g' => ?_)
    · set f₁ : U.O := ⟨_, subst_map_mem_boundedSeries hh.1 hH.2.2.1 hH.2.2.2.1 f⟩
      have e1 : H (U.jO f) = U.jO f₁ := hH.2.2.2.2 f f₁ rfl
      set f₂ : U.O := boundedSeriesRingHom (isBoundedMove_displacement D hδ') f
      set f₃ : U.O := ⟨_, subst_map_mem_boundedSeries hh.1 hH.2.2.1 hH.2.2.2.1 f₂⟩
      have e2 : H (U.jO f₂) = U.jO f₃ := hH.2.2.2.2 f₂ f₃ rfl
      have e3 : boundedSeriesRingHom (isBoundedMove_displacement D hδ) f₁ = f₃ := by
        apply Subtype.ext
        rw [coe_boundedSeriesRingHom]
        show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries (isBoundedMove_displacement D hδ)) (subst σ (map (h : P →+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
          subst σ (map (h : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (substSeries (isBoundedMove_displacement D hδ')) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hH.2.2.2.1, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hH.2.2.2.1, hgam']
        exact (hN2 f).symm
      show H.symm (Δ (H (U.jO f))) = Δ₂ (U.jO f)
      rw [e1, hΔO, e3, ← e2, RingEquiv.symm_apply_apply, hΔ₂O]
    · show H.symm (Δ (H (U.jA ⟨η g', U.hL g'⟩))) = Δ₂ (U.jA ⟨η g', U.hL g'⟩)
      rw [hH.2.1 g', hΔ.2.1, D.fixes_embedding δ hδ g', hΔ₂.2.1, D.fixes_embedding δ' hδ' g']
      exact (RingEquiv.symm_apply_eq H).2 (hH.2.1 g').symm
  have hE : Δ' = Δ₂ := RingEquiv.ext heq
  refine ⟨δ', hδ', hdd, Δ, Δ', hΔ, by rw [hE]; exact hΔ₂, fun f => ?_⟩
  show Δ (H f) = H (H.symm (Δ (H f)))
  rw [RingEquiv.apply_symm_apply]

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup

end IsometricExtensionCommuting

end IsometricExtensionCommuting

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BallSubgroup Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism

theorem nonemptyOfDeckGroup_of_wholeLevelProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) (hTay : TaylorProperties k p .top) (hTop : WholeLevelProperties k p) : NonemptyOfDeckGroup k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hFr hsj Y hsF heF hkap _ _ hDF F U ⟨Fr⟩ D hDC hG
  haveI : CompleteSpace P := completeSpace_of_framedSeriesSetting U
  obtain ⟨hKj, -, hw⟩ := hTop K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hΦ, hηK, hOnly⟩ := hTay K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hB, hjac, -⟩ := hFiberNormHomogeneity K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S U.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  refine ⟨{
    Γ := D.Γ
    E := ballSubgroup D
    grp := hG
    inf := D.inf
    fin := finite_ballSubgroup D
    mono := ballSubgroup_mono D
    le := ballSubgroup_le_group D
    cover := exists_mem_ballSubgroup D
    normal := fun n γ hγ δ hδ => conj_mem_ballSubgroup D n γ hγ δ hδ
    act := ?_ }⟩
  intro h hh
  let E : BigIsometricExtension k P := { Q := P, big := U.big, i := AlgHom.id k P, iso := fun _ => rfl }
  obtain ⟨τY, σ, hτY, hdet, hσA, hσ0, hL, hst⟩ :=
    Y.T.act E h ⟨hh.1, fun x ⟨h', hx⟩ => hh.2 x ⟨h', hx⟩⟩
  obtain ⟨H, hH, -⟩ := Fr.act h τY σ hh hτY hdet hσA hσ0 (fun h' => by simpa [E] using hL h')
    (fun i => by simpa [E] using hst i)
  refine ⟨H, σ, hH, fun m δ hδ => ?_⟩
  obtain ⟨δ', hδ', hdd, Δ, Δ', h1, h2, h3⟩ :=
    exists_le_displacement_isIsometricExtension_comm Y Fr D hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH hδ.1
  exact ⟨δ', ⟨hδ', hdd.trans hδ.2⟩, Δ, Δ', h1, h2, h3⟩

end Desingularization.LogResolution.AnalyticFrames
