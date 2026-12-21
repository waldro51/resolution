import Desingularization.LogResolution.AdditivePolynomials.BaseFiberRestriction

section IsometricOnCombinations

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

abbrev rangeSubring (η : K →ₐ[k] P) : Subring P := (η : K →+* P).range

lemma isIsometricOnCombinations_of_norm_sum_eq {S : TangentModelData p η t j} {K' : Subfield P} (dd : K' →+* K')
    (h3 : ∀ (r : ℕ) (c : Fin r → K') (h : Fin r → S.M),
      ‖∑ s, (dd (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖) :
    IsIsometricOnCombinations (L := rangeSubring η) dd := by
  intro ι _ c g
  classical
  have hg : ∀ i, ∃ h : K, η h = (g i : P) := fun i => by
    obtain ⟨h, hh⟩ := (g i).2
    exact ⟨h, hh⟩
  choose h hh using hg
  have hq : p ^ S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set e := (Fintype.equivFin ι).symm
  have hpow : ∀ (c' : ι → K'), (∑ i, (c' i : P) * g i) ^ p ^ S.a =
      ∑ s : Fin (Fintype.card ι), (((c' (e s)) ^ p ^ S.a : K') : P) * η (h (e s)) ^ p ^ S.a := by
    intro c'
    rw [sum_pow_char_pow, ← e.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← hh]
    push_cast
    rfl
  have e1 := congrArg norm (hpow (fun i => dd (c i)))
  have e2 := congrArg norm (hpow c)
  rw [norm_pow] at e1 e2
  have h3' := h3 _ (fun s => c (e s) ^ p ^ S.a) (fun s => ⟨h (e s) ^ p ^ S.a, S.pow_mem _⟩)
  simp only [map_pow] at h3'
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq, e1, e2]
  exact h3'

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end IsometricOnCombinations

section BoundedSeriesTransport

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j)

lemma boundedEval_mem_coeffField_of_eq_baseToAll (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (f : Y.O) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) : Y.ξ f ∈ Y.Kj := by
  rw [Y.Kj_eq]
  exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure ⟨f, g, hf, rfl⟩)

lemma mem_adjoinRangeClosure_of_mem_coeffField {x : P} (hx : x ∈ U.K') : x ∈ U.AA := U.aff.2.2.1 hx

lemma hasBoundedCoeffs_of_coe_eq_baseToAll {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} {f : Y.O} (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨C, hC⟩ := (Y.O_eq f).1 f.2
  exact ⟨C, fun d => by rw [← coeff_mapDomain_baseToAll hj g d, ← hf]; exact hC _⟩

noncomputable def ofBoundedBaseSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Y.O := ⟨baseToAll hj g, (Y.O_eq _).2 (hasBoundedCoeffs_baseToAll hj hg)⟩

lemma coe_ofBoundedBaseSeries {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : (ofBoundedBaseSeries Y hg : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g := rfl

lemma eq_of_boundedEval_eq {f f' : Y.O} (h : Y.ξ f = Y.ξ f') : f = f' := by
  have h1 := Y.ξ_iso (f - f')
  rw [map_sub, h, sub_self, norm_zero] at h1
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((f - f' : Y.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) := (Y.O_eq _).1 (f - f').2
  exact sub_eq_zero.1 (Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h1.symm))

lemma combinationClosure_eq_adjoinRangeClosure (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (hUF : U.BuiltFrom Y.T.toUltrametricSetting F) : combinationClosure U.K' (rangeSubring η) = U.AA := by
  apply SetLike.coe_injective
  rw [hUF.AA]
  show closure (combinationSubring U.K' (rangeSubring η) : Set P) = _
  rw [combinationSubring_eq_closure, hUF.K']
  unfold UltrametricSetting.adjoinRangeClosure
  congr 3

lemma coeffField_eq_of_builtFrom (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (hUF : U.BuiltFrom Y.T.toUltrametricSetting F) (hTop : Y.Kj = Y.T.K') :
    Y.Kj = U.K' := by rw [hTop, hUF.K']

variable {Y U}

def transportEquiv (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) : U.K' ≃+* U.K' :=
  ((RingEquiv.subfieldCongr hK).symm.trans d).trans (RingEquiv.subfieldCongr hK)

lemma transportEquiv_apply (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) (x : U.K') (x' : Y.Kj) (hx : (x' : P) = x) :
    (transportEquiv hK d x : P) = d x' := by
  have : (RingEquiv.subfieldCongr hK).symm x = x' := Subtype.ext hx.symm
  simp only [transportEquiv, RingEquiv.trans_apply, this]; rfl

lemma transportEquiv_symm_apply (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj) (x : U.K') (x' : Y.Kj)
    (hx : (x' : P) = x) : ((transportEquiv hK d).symm x : P) = d.symm x' := by
  have : (RingEquiv.subfieldCongr hK).symm x = x' := Subtype.ext hx.symm
  simp only [transportEquiv, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, this]; rfl

lemma isIsometricOnCombinations_transportEquiv_and_symm (hK : Y.Kj = U.K') (d : Y.Kj ≃+* Y.Kj)
    (h3 : ∀ (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M),
      ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖) :
    IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K') ∧ IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K') := by
  constructor
  · refine isIsometricOnCombinations_of_norm_sum_eq (S := Y.S) _ fun r c h => ?_
    have := h3 r (fun s => (RingEquiv.subfieldCongr hK).symm (c s)) h
    have e1 : ∀ s, (transportEquiv hK d (c s) : P) = d ((RingEquiv.subfieldCongr hK).symm (c s)) :=
      fun s => transportEquiv_apply hK d (c s) _ rfl
    simp only [RingEquiv.coe_toRingHom, e1]; exact this
  · refine isIsometricOnCombinations_of_norm_sum_eq (S := Y.S) _ fun r c h => ?_
    have := h3 r (fun s => d.symm ((RingEquiv.subfieldCongr hK).symm (c s))) h
    simp only [RingEquiv.apply_symm_apply] at this
    have e1 : ∀ s, ((transportEquiv hK d).symm (c s) : P) = d.symm ((RingEquiv.subfieldCongr hK).symm (c s)) :=
      fun s => transportEquiv_symm_apply hK d (c s) _ rfl
    simp only [RingEquiv.coe_toRingHom, e1]; exact this.symm

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end BoundedSeriesTransport

section DeckTransformationInverse

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] Q} {t : Fin n → K}

lemma comp_comp_of_isPolydiscAutomorphism {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m)) f := by
  obtain ⟨ρ1, h01, h11, a1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h02, h12, a2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a1 (le_max_left ρ1 ρ2)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a2 (le_max_right ρ1 ρ2))
    (le_trans h01 (le_max_left _ _)) (max_lt h11 h12) hf

lemma hasBoundedCoeffs_comp_of_isPolydiscAutomorphism {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, a⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp a h0 h1.le hf

lemma comp_comp_eq_self_of_comp_eq_X {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hinv : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f) = f := by
  rw [comp_comp_of_isPolydiscAutomorphism hτ hσ hf]
  simp only [hinv]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f

lemma hasBoundedCoeffs_baseMap (S : TangentModelData p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := by
  refine ⟨‖ι (t (Fin.castLE hj m))‖, fun J => ?_⟩
  unfold baseMap
  rw [coeff_eq_coeff_mapDomain_add_mapDomain]
  exact S.vc.contr _ _

lemma isDeckTransformation_X (S : TangentModelData p ι t j) (hj : j ≤ n) : IsDeckTransformation S hj (fun m => X m) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩, fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _, fun r c h _ => ?_⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

lemma isDeckTransformation_of_inverse (S : TangentModelData p ι t j) (hj : j ≤ n) {δ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : IsDeckTransformation S hj δ)
    (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (σ m) = X m) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ m) = X m) :
    IsDeckTransformation S hj σ := by
  refine ⟨hσ, fun m => ?_, fun r c h hc => ?_⟩
  · conv_rhs => rw [← comp_comp_eq_self_of_comp_eq_X hσ hδ.1 h2 (hasBoundedCoeffs_baseMap S hj m)]
    rw [hδ.2.1 m]
  · have hb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (c s)) := fun s => hasBoundedCoeffs_comp_of_isPolydiscAutomorphism hσ (hc s)
    have := hδ.2.2 r (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (c s)) h hb
    simp only [comp_comp_eq_self_of_comp_eq_X hδ.1 hσ h1 (hc _)] at this
    exact this.symm

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end DeckTransformationInverse
