module

public import Desingularization.LogResolution.AdditivePolynomials.ClosedOrthonormalPBasis
public import Desingularization.BoundedPowerSeries.PowerSeriesPBasisExt
public import Desingularization.BoundedPowerSeries.EvalTsumAdd
public import Mathlib.Algebra.CharP.IntermediateField
public import Desingularization.LogResolution.AdditivePolynomials.TaylorSeries

@[expose] public section

section FiberCoeffTaylor

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

theorem evalTsum_fiberCoeff_eq_evalTsum_taylor_coeff {H P : Type u} [NormedField H] [IsUltrametricDist H] [NormedField P]
    [IsUltrametricDist P] [CompleteSpace P] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) {n j : ℕ}
    (hj : j ≤ n) (T : H →+* MvPowerSeries (Fin n) H) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
    {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (x : H) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (fiberCoeff hj (map ι (T x)) I) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T (coeff (Finsupp.mapDomain Subtype.val I) (T x)))) := by
  rw [evalTsum_extendBaseByZero hj a₀]
  congr 1
  ext K₀
  set J : Fin n →₀ ℕ := Finsupp.mapDomain Subtype.val I with hJ
  set K : Fin n →₀ ℕ := Finsupp.mapDomain (Fin.castLE hj) K₀ with hK
  show coeff (K + J) (map ι (T x)) =
    coeff (K + Finsupp.mapDomain Subtype.val (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ)) (map ι (T (coeff J (T x))))
  rw [Finsupp.mapDomain_zero, add_zero, coeff_map, coeff_map, hiter]
  have hb : ∀ s, ((J s + K s).choose (K s) : H) = 1 := by
    intro s
    by_cases hs : (s : ℕ) < j
    · have hJs : J s = 0 := by
        rw [hJ]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, rfl⟩
        exact absurd y.2 (not_le.2 hs)
      rw [hJs, zero_add, Nat.choose_self, Nat.cast_one]
    · have hKs : K s = 0 := by
        rw [hK]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, rfl⟩
        exact hs y.2
      rw [hKs, Nat.choose_zero_right, Nat.cast_one]
  rw [Finset.prod_eq_one fun s _ => hb s, one_mul, add_comm]

end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end FiberCoeffTaylor

section TaylorPointHom

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {H P : Type u} [NormedField H] [IsUltrametricDist H] [NormedField P]
  [IsUltrametricDist P] [CompleteSpace P] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) {n : ℕ}
  (T : H →+* MvPowerSeries (Fin n) H) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
include hι hle

lemma hasBoundedCoeffs_map_apply (x : H) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (T x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hι]; exact hle x I⟩

lemma norm_evalTsum_map_sub_le (hc : ∀ x, constantCoeff (T x) = x) {a : Fin n → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ i, ‖a i‖ ≤ ρ) (x : H) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (T x)) - ι x‖ ≤ ρ * ‖x‖ := by
  have ha' : ∀ i, ‖a i‖ < 1 := fun i => (ha i).trans_lt hρ1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C a (ι x), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha' (hasBoundedCoeffs_map_apply ι hι T hle x) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 (norm_nonneg _)) fun K => ?_
  by_cases hK : K = 0
  · subst hK
    rw [map_sub, coeff_map, coeff_zero_eq_constantCoeff_apply, hc, coeff_C, if_pos rfl, sub_self,
      zero_mul, norm_zero]
    exact mul_nonneg hρ0 (norm_nonneg _)
  · rw [map_sub, coeff_map, coeff_C, if_neg hK, sub_zero, norm_mul, hι]
    have hm : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K‖ ≤ ρ := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha K).trans ?_
      have hd : 1 ≤ K.degree := by
        by_contra h; push Not at h
        exact hK ((Finsupp.degree_eq_zero_iff K).1 (by omega))
      calc ρ ^ K.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hd
        _ = ρ := pow_one ρ
    calc ‖coeff K (T x)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a K‖ ≤ ‖x‖ * ρ :=
          mul_le_mul (hle x K) hm (norm_nonneg _) (norm_nonneg _)
      _ = ρ * ‖x‖ := mul_comm _ _

noncomputable def taylorPointHom {a : Fin n → P} (ha : ∀ i, ‖a i‖ < 1) : H →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (T x))
  map_one' := by rw [map_one, map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    rw [map_mul, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hasBoundedCoeffs_map_apply ι hι T hle x) (hasBoundedCoeffs_map_apply ι hι T hle y)]
  map_zero' := by rw [map_zero, map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    rw [map_add, map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hasBoundedCoeffs_map_apply ι hι T hle x) (hasBoundedCoeffs_map_apply ι hι T hle y)]

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] [CharP P p]
  {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

theorem exists_isTaylorMap_restrict_taylorCompleted (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (H : IntermediateField Y.KKj P)
    (hOrthonormalPBasis : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m => algebraMap Y.KKj H (Y.εj m)) :
    ∃ T : H →+* MvPowerSeries (Fin n) H, FiberSystems.IsTaylorMap (fun m => algebraMap Y.KKj H (Y.εj m)) T ∧
      ∀ x : Y.KKj, map (H.val : H →+* P) (T (algebraMap Y.KKj H x)) = Y.tayj x := by
  obtain ⟨T, hT, -⟩ := hExistsUniqueTaylorMap H (Fin n) _ hOrthonormalPBasis
  refine ⟨T, hT, fun x => ?_⟩
  have key := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.ringHom_eq_of_pBasis (p := p) (E := Y.KKj) (R := P) Y.εj Y.opbKj.1 Y.tayj
    ((MvPowerSeries.map (H.val : H →+* P)).comp (T.comp (algebraMap Y.KKj H)))
    (fun x => by
      rw [Y.tayj_c, RingHom.comp_apply, RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply,
        coeff_map, coeff_zero_eq_constantCoeff_apply, hT.const]
      rfl)
    (fun m => by
      rw [Y.tayj_ε, RingHom.comp_apply, RingHom.comp_apply, hT.gen m, map_add, map_C, map_X]
      rfl)
  exact (congrArg (fun φ => φ x) key).symm

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end TaylorPointHom

section DeckConstruction

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (a'H : Fin j → H)

noncomputable def deck : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => X m + fiberCoeff hj (map ι (T (a'H m))) 0

def paddedPoint : Fin n → H := fun i => if h : (i : ℕ) < j then a'H ⟨i, h⟩ else 0

include hι hle

lemma hasBoundedCoeffs_fiberCoeff_zero (x : H) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fiberCoeff hj (map ι (T x)) 0) :=
  ⟨‖x‖, fun J => by
    show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T x))‖ ≤ _
    rw [coeff_map, hι]; exact hle x _⟩

lemma evalTsum_deck {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m) = a₀ m + Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T (a'H m))) := by
  rw [deck, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (hasBoundedCoeffs_fiberCoeff_zero hj ι hι T hle (a'H m)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, evalTsum_extendBaseByZero]

include hc in
lemma constantCoeff_deck (m : Fin j) : constantCoeff (deck hj ι T a'H m) = ι (a'H m) := by
  rw [deck, map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply]
  show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m))) = _
  simp only [Finsupp.mapDomain_zero, add_zero]
  rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hc]

lemma supNorm_deck_sub_X_le (m : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (deck hj ι T a'H m - X m) ≤ ‖a'H m‖ := by
  rw [deck, add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun J => ?_
  show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m)))‖ ≤ _
  rw [coeff_map, hι]; exact hle _ _

include hc in
lemma isPolydiscAutomorphism_deck (ha : ∀ m, ‖a'H m‖ < 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (deck hj ι T a'H) := by
  classical
  have hco : ∀ m J, ‖coeff J (fiberCoeff hj (map ι (T (a'H m))) 0)‖ ≤ ‖a'H m‖ := fun m J => by
    show ‖coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0) (map ι (T (a'H m)))‖ ≤ _
    rw [coeff_map, hι]; exact hle _ _
  refine ⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩
  · rw [deck, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hco m I).trans (ha m).le))
    rw [coeff_X]; split_ifs <;> simp
  · rw [constantCoeff_deck hj ι hι T hle hc, hι]; exact ha m
  · unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    rw [RingHom.map_det]
    have e : (constantCoeff : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* P).mapMatrix (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (deck hj ι T a'H a)) =
        1 + Matrix.of fun a b => coeff (Finsupp.single b 1) (fiberCoeff hj (map ι (T (a'H a))) 0) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.one_apply]
      rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add, deck, map_add, coeff_X]
      simp only [zero_add, Nat.cast_one, one_mul, Finsupp.coe_zero, Pi.zero_apply]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hab]
    rw [e]
    exact FiberAtZero.norm_det_one_add_eq_one _ fun a b => (hco a _).trans_lt (ha a)

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end DeckConstruction

section PaddedPoint

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}
  (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1)
include hι hle ha

lemma norm_paddedPoint_lt_one (i : Fin n) : ‖paddedPoint (n := n) a'H i‖ < 1 := by
  unfold paddedPoint
  split_ifs
  · exact ha _
  · simp

lemma map_evalTsum_paddedPoint (y : H) : ι (Desingularization.NonarchimedeanAnalysis.evalTsum (paddedPoint (n := n) a'H) (T y)) =
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj fun m => ι (a'H m)) (map ι (T y)) := by
  have key := PointwiseOrthonormalFrame.evalTsum_map ι hι (x := paddedPoint (n := n) a'H)
    (norm_paddedPoint_lt_one ι hι T hle a'H ha) (f := T y) ⟨‖y‖, hle y⟩
  rw [← key]
  congr 1
  funext i
  unfold paddedPoint extendBaseByZero
  split_ifs <;> simp

include hc hiter in
lemma evalTsum_taylor_evalTsum_paddedPoint {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (x : H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T (Desingularization.NonarchimedeanAnalysis.evalTsum (paddedPoint (n := n) a'H) (T x)))) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m)) (map ι (T x)) := by
  rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_map_evalTsum_eq_evalTsum_add ι hι T hle hc hiter (norm_extendBaseByZero_lt_one hj ha₀) (norm_paddedPoint_lt_one ι hι T hle a'H ha) x]
  congr 1
  funext i
  unfold paddedPoint extendBaseByZero
  split_ifs with h
  · show _ = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H ⟨i, h⟩)
    rw [evalTsum_deck hj ι hι T hle a'H ha₀]
    rfl
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end PaddedPoint

section DeckOfIsometricTaylor

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma supNorm_sum_smul_map_isometry {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} (ρ : P ≃+* P)
    (hρ : ∀ x, ‖ρ x‖ = ‖x‖) {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (ρ : P →+* P) (F s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, ρ.symm (c s) • F s) := by
  have : ∑ s, c s • map (ρ : P →+* P) (F s) = map (ρ : P →+* P) (∑ s, ρ.symm (c s) • F s) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I; simp [coeff_map, map_mul]
  rw [this, PointwiseOrthonormalFrame.supNorm_map (ρ : P →+* P) hρ]

lemma extendBaseByZero_zero {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) :
    extendBaseByZero hj (0 : Fin j → P) = 0 := by
  funext i; unfold extendBaseByZero; split_ifs <;> rfl

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : TangentModelData p η t j) (hj : j ≤ n) {H : Type u} [NormedField H] [IsUltrametricDist H]
  [CompleteSpace H] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : H →+* MvPowerSeries (Fin n) H)
  (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (hc : ∀ x, constantCoeff (T x) = x)
  (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
  (hΦ : ∀ h : S.M, ∃ x : H, ι x = η h ∧ map ι (T x) = S.Φ h)
  (a'H : Fin j → H) (ha : ∀ m, ‖a'H m‖ < 1) (hsb : SameBlock S hj 0 fun m => ι (a'H m))
include hι hle hc hiter hΦ ha hsb

lemma baseMap_evalTsum_deck {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H i)) (baseMap S hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (baseMap S hj m) := by
  obtain ⟨b, -, hbΦ⟩ := hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have hβ : ∀ a, Desingularization.NonarchimedeanAnalysis.evalTsum a (baseMap S hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a) (map ι (T b)) := fun a => by
    rw [evalTsum_extendBaseByZero]; unfold baseMap; rw [hbΦ]
  have hfix : Desingularization.NonarchimedeanAnalysis.evalTsum (paddedPoint (n := n) a'H) (T b) = b := by
    apply ι.injective
    rw [map_evalTsum_paddedPoint hj ι hι T hle a'H ha, ← hβ, ← hsb.1.2.2 m, hβ, extendBaseByZero_zero, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc]
  rw [hβ, hβ, ← evalTsum_taylor_evalTsum_paddedPoint hj ι hι T hle hc hiter a'H ha ha₀, hfix]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

lemma comp_deck_baseMap (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deck hj ι T a'H) (baseMap S hj m) = baseMap S hj m := by
  have hδ := isPolydiscAutomorphism_deck hj ι hι T hle hc a'H ha
  have hβb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := hasBoundedCoeffs_fiberCoeff_seriesMap S hj _ 0
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deck hj ι T a'H) (baseMap S hj m) - baseMap S hj m) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hδ hβb) hβb
  have hzero : ∀ x : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x →
      Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deck hj ι T a'H) (baseMap S hj m) - baseMap S hj m) = 0 := fun x hx => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (PointwiseOrthonormalFrame.hasBoundedCoeffs_comp hδ hβb) hβb, PointwiseOrthonormalFrame.evalTsum_comp hδ hx hβb,
      baseMap_evalTsum_deck S hj ι hι T hle hc hiter hΦ a'H ha hsb hx, sub_self]
  by_contra hne
  have hpos := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hFb (sub_ne_zero.2 hne)
  obtain ⟨x, hx, hgt⟩ := PointwiseOrthonormalFrame.exists_supNorm_sub_lt_norm_evalTsum honto hFb (half_pos hpos)
  rw [hzero x hx, norm_zero] at hgt
  linarith

lemma sameBlock_evalTsum_deck (hρ : ∀ a₀ : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T y)))
    {a₀ : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) : SameBlock S hj a₀ fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m) := by
  have hδ := isPolydiscAutomorphism_deck hj ι hι T hle hc a'H ha
  set δa : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (deck hj ι T a'H m) with hδa
  have hδaD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc δa := PointwiseOrthonormalFrame.inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hδ ha₀
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => ι (a'H m) := fun m => by rw [hι]; exact ha m
  obtain ⟨ρ, hρiso, hρι⟩ := hρ a₀ ha₀
  have hfib1 : ∀ h : S.M, restrictToFiberAt hj δa (S.Φ h) =
      map (ρ : P →+* P) (restrictToFiberAt hj (fun m => ι (a'H m)) (S.Φ h)) := fun h => by
    obtain ⟨x, -, hxΦ⟩ := hΦ h
    ext I
    rw [coeff_map]
    show Desingularization.NonarchimedeanAnalysis.evalTsum δa (fiberCoeff hj (S.Φ h) I) = ρ (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => ι (a'H m)) (fiberCoeff hj (S.Φ h) I))
    rw [← hxΦ, evalTsum_fiberCoeff_eq_evalTsum_taylor_coeff ι hι hj T hle hiter hδaD, evalTsum_fiberCoeff_eq_evalTsum_taylor_coeff ι hι hj T hle hiter ha',
      ← map_evalTsum_paddedPoint hj ι hι T hle a'H ha, hρι, evalTsum_taylor_evalTsum_paddedPoint hj ι hι T hle hc hiter a'H ha ha₀]
  have hfib0 : ∀ h : S.M, restrictToFiberAt hj a₀ (S.Φ h) = map (ρ : P →+* P) (restrictToFiberAt hj 0 (S.Φ h)) := fun h => by
    obtain ⟨x, -, hxΦ⟩ := hΦ h
    ext I
    rw [coeff_map]
    show Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (fiberCoeff hj (S.Φ h) I) = ρ (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (fiberCoeff hj (S.Φ h) I))
    rw [← hxΦ, evalTsum_fiberCoeff_eq_evalTsum_taylor_coeff ι hι hj T hle hiter ha₀, evalTsum_fiberCoeff_eq_evalTsum_taylor_coeff ι hι hj T hle hiter (fun m => by simp),
      extendBaseByZero_zero, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hc, hρι]
  refine ⟨⟨ha₀, hδaD, fun m => (baseMap_evalTsum_deck S hj ι hι T hle hc hiter hΦ a'H ha hsb ha₀ m).symm⟩,
    fun r c h => ?_⟩
  unfold blockNorm
  simp only [hfib1, hfib0]
  rw [supNorm_sum_smul_map_isometry ρ hρiso, supNorm_sum_smul_map_isometry ρ hρiso]
  have := hsb.2 r (fun s => ρ.symm (c s)) h
  unfold blockNorm at this
  exact this

theorem exists_deck_of_isometric_taylor (hρ : ∀ a₀ : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T y))) :
    ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧
      (∀ m, constantCoeff (δ m) = ι (a'H m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ‖fun m => ι (a'H m)‖) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap S hj m) = baseMap S hj m) ∧
      ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → SameBlock S hj a fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) := by
  refine ⟨deck hj ι T a'H, isPolydiscAutomorphism_deck hj ι hι T hle hc a'H ha, fun m => ⟨constantCoeff_deck hj ι hι T hle hc a'H m,
    ?_⟩, comp_deck_baseMap S hj ι hι T hle hc hiter hΦ a'H ha hsb honto,
    fun a ha₀ => sameBlock_evalTsum_deck S hj ι hι T hle hc hiter hΦ a'H ha hsb honto hρ ha₀⟩
  refine (supNorm_deck_sub_X_le hj ι hι T hle a'H m).trans ?_
  rw [← hι]
  exact norm_le_pi_norm (fun m => ι (a'H m)) m

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end DeckOfIsometricTaylor

section DeckExistence

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.DeckExistence Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

lemma DeckExistence.norm_apply_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] (ρ : P ≃+* P)
    (h : ∀ x : P, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) (x : P) : ‖ρ x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 := h x hx
  have : ρ x = x + (ρ x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h1)]
  exact max_eq_left h1.le

theorem existsDeckOfSameBlockGeneric_of_wholeLevelProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFibersPermutedByIsometries : IsometriesPermuteFibersOfSeparatingBasis k p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p)
    (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    (hST : TaylorProperties k p .top) (hFullLevel : WholeLevelProperties k p) : ExistsDeckOfSameBlockGeneric k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hFr hsj Y hsF heF hkap a' hsb
  have hbig := Y.T.big
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hbig.ac
  obtain ⟨hT1, hT2, hT3⟩ := hST K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hKj, -, -⟩ := hFullLevel K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  have hontoKj : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hx'⟩ := Y.T.P₀_onto r hr
    exact ⟨x, by rw [hKj]; exact Y.T.le₁ hx, hx'⟩
  have hHP' : IsometriesPermuteFibers Y.S hj := hFibersPermutedByIsometries K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S hbig
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  obtain ⟨-, hJ, -, -⟩ := hFiberNormHomogeneity K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S hbig
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  obtain ⟨H, hHc, ha'H, hOrthonormalPBasis⟩ := exists_closed_intermediateField_isOrthonormalPBasis Y hT1 hT2 hT3 hFB hUE hFZ hHP' hJ hontoKj hsb
  obtain ⟨T, hT, hext⟩ := exists_isTaylorMap_restrict_taylorCompleted Y hExistsUniqueTaylorMap H hOrthonormalPBasis
  have : CompleteSpace H := hHc.completeSpace_coe
  set ι : H →+* P := (H.val : H →+* P) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := fun x => rfl
  have hiter := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.coeff_coeff_eq_prod_choose_mul_coeff_add _ hOrthonormalPBasis.1 T hT.const hT.gen
  have hΦ : ∀ h : Y.S.M, ∃ x : H, ι x = η h ∧ map ι (T x) = Y.S.Φ h := fun h =>
    ⟨algebraMap Y.KKj H ⟨η h, hT2 h⟩, rfl, by rw [hext]; exact hT1 h _ rfl⟩
  set a'H : Fin j → H := fun m => ⟨a' m, ha'H m⟩ with ha'Hdef
  have ha : ∀ m, ‖a'H m‖ < 1 := fun m => hsb.1.2.1 m
  have hinf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hρ : ∀ a₀ : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T y)) := by
    intro a₀ ha₀
    set σ := taylorPointHom ι hι T hT.le (norm_extendBaseByZero_lt_one hj ha₀)
    obtain ⟨r, hr0, hr1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (norm_extendBaseByZero_lt_one hj ha₀)
    let σL : H.toSubfield →+* P := σ
    have hσL : ∀ x : H.toSubfield, x ≠ 0 → ‖σL x - x‖ < ‖(x : P)‖ := fun x hx => by
      have h1 := norm_evalTsum_map_sub_le ι hι T hT.le hT.const hr0 hr1 hr (x : H)
      have hpos : 0 < ‖(x : P)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
      calc ‖σL x - x‖ ≤ r * ‖(x : P)‖ := h1
        _ < ‖(x : P)‖ := by nlinarith
    obtain ⟨ρ, hρnear, hρσ⟩ := hSmallEmbeddingExtends P hbig.sph H.toSubfield σL hσL
    exact ⟨ρ, norm_apply_eq_of_norm_sub_lt ρ hρnear, fun y => hρσ y⟩
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ := exists_deck_of_isometric_taylor Y.S hj ι hι T hT.le hT.const hiter hΦ a'H ha hsb
    hbig.onto hρ
  exact ⟨δ, hδ1, hδ2, hδ3, hδ4⟩

end Desingularization.LogResolution.AnalyticFrames

end DeckExistence
