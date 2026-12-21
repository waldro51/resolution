module

public import Desingularization.LogResolution.AdditivePolynomials.TensorNormComp
public import Desingularization.LogResolution.AdditivePolynomials.RescaleMap

@[expose] public section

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
