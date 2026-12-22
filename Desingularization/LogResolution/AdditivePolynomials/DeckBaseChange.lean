module

public import Desingularization.LogResolution.AdditivePolynomials.TensorNormComp
public import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness

@[expose] public section

section RescaleMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma map_rescale {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ} (i : P →+* Q) (lam : P)
    (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map i (rescale lam g) = rescale (i lam) (map i g) := by
  ext I
  rw [coeff_map, coeff_rescale, coeff_rescale, coeff_map, map_mul, map_pow]

theorem exists_map_eq_of_evalTsum_map_eq {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (hac : IsAlgClosed P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {j : ℕ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {z : Fin j → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    (hzβ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (β m)) = i (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β m))) : ∀ m, ∃ y : P, i y = z m := by
  classical
  letI alg : Algebra P Q := i.toAlgebra
  letI : NormedAlgebra P Q := { alg with
    norm_smul_le := fun r x => by
      rw [Algebra.smul_def, norm_mul]
      exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hi]) }
  have halg : algebraMap P Q = i := rfl
  set s : NNReal := Finset.univ.sup fun m => ‖z m‖₊ with hs
  have hs1 : (s : ℝ) < 1 := by
    have : s < 1 := (Finset.sup_lt_iff (by simp)).2 fun m _ => by
      have := hz m
      rw [← coe_nnnorm] at this
      exact_mod_cast this
    exact_mod_cast this
  have hzs : ∀ m, ‖z m‖ ≤ s := fun m => by
    rw [← coe_nnnorm]
    exact_mod_cast Finset.le_sup (f := fun m => ‖z m‖₊) (Finset.mem_univ m)
  set r : ℝ := max (s : ℝ) (1 / 2) with hrdef
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt hs1 (by norm_num)
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlam
    linarith
  have hilam : ‖i lam‖ = r := by rw [hi, hlam]
  have hilam0 : i lam ≠ 0 := (map_ne_zero i).2 hlam0
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => rescale lam (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l))) with hf
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l))) := fun l =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβb l) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have hrestr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (f l) := by
    intro l ε hε
    set M := Desingularization.NonarchimedeanAnalysis.supNorm (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l)))
    have hM := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β l - C (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (β l)))
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < M + 1)) hr1
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).subset
    intro I hI
    simp only [Set.mem_setOf_eq] at hI ⊢
    by_contra hdeg
    push_neg at hdeg
    have h1 : ‖coeff I (f l)‖ ≤ M * r ^ I.degree := by
      rw [hf, coeff_rescale, norm_mul, norm_pow, hlam]
      exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbd l) I) (pow_nonneg hr0.le _)
    have h2 : M * r ^ I.degree ≤ (M + 1) * r ^ N :=
      mul_le_mul (by linarith) (pow_le_pow_of_le_one hr0.le hr1.le hdeg.le)
        (pow_nonneg hr0.le _) (by linarith)
    have h3 : (M + 1) * r ^ N < ε := by
      have := mul_lt_mul_of_pos_left hN (by linarith : (0:ℝ) < M + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (M + 1) ≠ 0)] at this
    linarith
  have hc : 0 < r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ :=
    mul_pos (pow_pos hr0 _) (norm_pos_iff.2 hJ.1)
  have hβQ : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β l)) := fun l => hasBoundedCoeffs_map i hi (hβb l)
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → r ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≤
      ‖Matrix.det (Matrix.of fun l m =>
        Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f l))))‖ := by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => i lam * a m := fun m => by
      rw [norm_mul, hilam]
      exact (mul_le_of_le_one_right hr0.le (ha m)).trans_lt hr1
    have e : (Matrix.of fun l m => Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map (algebraMap P Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f l)))) =
        i lam • Matrix.of fun l m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i lam * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i (β l))) := by
      ext l m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, halg, hf, formalPartialDeriv_rescale, formalPartialDeriv_sub_C,
        map_mul, map_C, map_rescale, evalTsum_C_mul, evalTsum_rescale, formalPartialDeriv_map]
    rw [e, Matrix.det_smul, det_formalPartialDeriv_eq_evalTsum_jacobian hβQ hy, norm_mul, norm_pow, hilam, Fintype.card_fin,
      jacobian_map, norm_evalTsum_of_hasConstantNorm (hasConstantNorm_map i hi hJ) hy, constantCoeff_map, hi]
  have hFZ2 := (hFZ P Q j f _ hc hrestr hjac).2
  set w : Fin j → Q := fun m => z m / i lam with hw
  have hzw : (fun m => i lam * w m) = z := funext fun m => by
    rw [hw]
    field_simp
  have hw1 : ∀ m, ‖w m‖ ≤ 1 := fun m => by
    rw [hw]
    simp only
    rw [norm_div, hilam, div_le_one hr0]
    exact (hzs m).trans (le_max_left _ _)
  have hw0 : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map (algebraMap P Q) (f l)) = 0 := fun l => by
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := hz
    rw [halg, hf]
    simp only
    rw [map_rescale, evalTsum_rescale, hzw, map_sub, map_C,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (hβQ l) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hzβ l, sub_self]
  intro m
  have hsep := hFZ2 w hw1 hw0 m
  haveI := hac
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible P (minpoly.irreducible hsep.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one P (w m) hdeg
  refine ⟨lam * y, ?_⟩
  rw [map_mul, show i y = w m from hy, ← congr_fun hzw m]

end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end RescaleMap

section DeckTransformationMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j : ℕ} {i : P →+* Q}

lemma evalTsum_zero_map [CompleteSpace P] [CompleteSpace Q] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum 0 f) := by
  rw [evalTsum_zero_eq_constantCoeff, evalTsum_zero_eq_constantCoeff, constantCoeff_map]

lemma norm_pi_map (hi : ∀ x, ‖i x‖ = ‖x‖) (y : Fin j → P) : ‖fun m => i (y m)‖ = ‖y‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
      rw [hi]; exact norm_le_pi_norm y m
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
      rw [← hi]; exact norm_le_pi_norm (fun m => i (y m)) m

end

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
include hi hM hΦ honto hsph hontoQ

theorem isDeckTransformation_map (hA : HasAnalyticFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) :
    IsDeckTransformation S' hj fun m => map i (δ m) := by
  refine ⟨isPolydiscAutomorphism_map i hi hδ.1, fun m => ?_, fun r c h' hc => ?_⟩
  · rw [baseMap_eq_map hΦ, comp_map i hi hδ.1 (hasBoundedCoeffs_baseMap m), hδ.2.1 m]
  · have eh : h' = fun l => castModel hM (castModelSymm hM (h' l)) :=
      funext fun l => (castModel_castModelSymm hM (h' l)).symm
    rw [eh]
    obtain ⟨σ, hσ, h1, h2⟩ := exists_inverse_isDeckTransformation hδ
    refine le_antisymm (tensorNorm_comp_map_le hi hM hΦ honto hsph hontoQ hA hδ c hc _) ?_
    have hDA := isPolydiscAutomorphism_map i hi hδ.1
    have hSA := isPolydiscAutomorphism_map i hi hσ.1
    have e : ∀ l, c l = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (σ m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ m)) (c l)) := fun l => by
      rw [comp_comp_of_hasBoundedCoeffs hSA hDA (hc l)]
      have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (σ m)) (map i (δ m))) = fun m => X m := funext fun m => by
        rw [comp_map i hi hσ.1 (hδ.1.1 m).1.hasBoundedCoeffs, h2, map_X]
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    calc tensorNorm S' hj c _ = tensorNorm S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (σ m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ m)) (c l))) _ := by
          congr 1; exact funext e
      _ ≤ _ := tensorNorm_comp_map_le hi hM hΦ honto hsph hontoQ hA hσ _ (fun l => hasBoundedCoeffs_comp hDA (hc l)) _

lemma exists_sameBlock_zero_of_sameBlock_map (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {z : Fin j → Q} (hz : SameBlock S' hj 0 z) :
    ∃ y : Fin j → P, z = (fun m => i (y m)) ∧ SameBlock S hj 0 y := by
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := hz.1.2.1
  have hzβ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (baseMap S hj m)) = i (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m)) := fun m => by
    have := hz.1.2.2 m
    rw [baseMap_eq_map hΦ, evalTsum_zero_map] at this; exact this.symm
  have hr := exists_map_eq_of_evalTsum_map_eq hac honto hFZ i hi (fun m => hasBoundedCoeffs_baseMap m) hJ hzD hzβ
  choose y hy using hr
  have hzy : z = fun m => i (y m) := funext fun m => (hy m).symm
  refine ⟨y, hzy, sameBlock_of_sameBlock_map hi hM hΦ ?_⟩
  have e0 : (fun m => i ((0 : Fin j → P) m)) = (0 : Fin j → Q) := funext fun m => by simp
  rw [← hzy, e0]; exact hz

lemma existsDeckAtOrigin_map (hA : HasAnalyticFrames S hj) (hA' : HasPointwiseOrthonormalFrames S' hj) (hE : ExistsDeckAtOrigin S hj) (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) : ExistsDeckAtOrigin S' hj := by
  intro z hz
  obtain ⟨y, rfl, hy⟩ := exists_sameBlock_zero_of_sameBlock_map hi hM hΦ honto hsph hontoQ hac hFZ hJ hz
  obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE y hy
  have hd := isDeckTransformation_of_sameBlock honto hδ₀ hβ hs
  have hd' := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hd
  refine ⟨fun m => map i (δ₀ m), hd'.1, fun m => ⟨?_, ?_⟩, hd'.2.1,
    fun x hx => sameBlock_of_isDeckTransformation hontoQ hA' hd' hx⟩
  · rw [constantCoeff_map, (hc m).1]
  · rw [norm_pi_map hi, ← map_X i m, ← map_sub, supNorm_map i hi]; exact (hc m).2

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckTransformationMap

section DeckBaseChange

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]

include hi hM hΦ honto hsph in
omit [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))] in
lemma hasPointwiseOrthonormalFrames_baseChange (hA : HasAnalyticFrames S hj) : HasPointwiseOrthonormalFrames S' hj := by
  intro r h'
  obtain ⟨r', A, B, hF⟩ := exists_isPointwiseOrthonormalFrame hA (fun l => castModelSymm hM (h' l))
  have := isPointwiseOrthonormalFrame_map hi hM hΦ honto hsph hF
  have eh : h' = fun l => castModel hM (castModelSymm hM (h' l)) :=
    funext fun l => (castModel_castModelSymm hM (h' l)).symm
  rw [eh]
  exact ⟨r', _, _, this⟩

include hi hΦ in
lemma hasConstantNorm_jacobian_baseChange (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S' hj)) := by
  rw [show baseMap S' hj = fun m => map i (baseMap S hj m) from funext (baseMap_eq_map hΦ), jacobian_map]
  exact hasConstantNorm_map i hi hJ

include hi hM hΦ honto hsph hontoQ

theorem isDeckTransformation_map_iff_and_sameBlock_iff (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) (hHom' : IsometriesTransitiveOnBlocks S' hj) (hG' : PolydiscPointsGeneric S') :
    (∀ δ', IsDeckTransformation S' hj δ' ↔ ∃ δ, IsDeckTransformation S hj δ ∧ δ' = fun m => map i (δ m)) ∧
    ∀ a a', SameBlock S' hj a a' ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∃ δ', IsDeckTransformation S' hj δ' ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m) := by
  have hA' := hasPointwiseOrthonormalFrames_baseChange hi hM hΦ honto hsph hA
  have hJ' := hasConstantNorm_jacobian_baseChange hi hΦ hJ
  have hE' := existsDeckAtOrigin_map hi hM hΦ honto hsph hontoQ hA hA' hE hac hFZ hJ
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → Q) := fun m => by simp
  refine ⟨fun δ' => ⟨fun hδ' => ?_, ?_⟩,
    fun a a' => ⟨fun hs => ⟨hs.1.1, exists_isDeckTransformation_of_sameBlock hontoQ hHom' hG' hE' hs⟩, ?_⟩⟩
  · obtain ⟨y, hzy, hy⟩ := exists_sameBlock_zero_of_sameBlock_map hi hM hΦ honto hsph hontoQ hac hFZ hJ
      (sameBlock_of_isDeckTransformation hontoQ hA' hδ' h0D)
    obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE y hy
    have hd := isDeckTransformation_of_sameBlock honto hδ₀ hβ hs
    have hd' := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hd
    refine ⟨δ₀, hd, eq_of_evalTsum_eq_of_comp_eq (fun m => hasBoundedCoeffs_baseMap m) hJ' hδ'.1 hd'.1
      (fun m => by rw [hδ'.2.1, hd'.2.1]) h0D fun m => ?_⟩
    have := congr_fun hzy m
    rw [this, evalTsum_zero_map, evalTsum_zero_eq_constantCoeff, (hc m).1]
  · rintro ⟨δ, hδ, rfl⟩
    exact isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hδ
  · rintro ⟨ha, δ', hδ', rfl⟩
    exact sameBlock_of_isDeckTransformation hontoQ hA' hδ' ha

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end DeckBaseChange
