module

public import Desingularization.LogResolution.AdditivePolynomials.BaseFiberRestriction

@[expose] public section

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

section AdmissibleAutomorphism

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n}

noncomputable def autOfSubfieldEquiv {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j} [CompleteSpace P]
    (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (d : Y.Kj ≃+* Y.Kj) (hd : IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K'))
    (hd' : IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K')) : U.AA ≃+* U.AA :=
  ((RingEquiv.subringCongr hA).symm.trans (closureExtensionEquiv (transportEquiv hK d) hd hd')).trans
    (RingEquiv.subringCongr hA)

section
variable {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j} [CompleteSpace P] (hK : Y.Kj = U.K')
  (hA : combinationClosure U.K' (rangeSubring η) = U.AA) (d : Y.Kj ≃+* Y.Kj)
  (hd : IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K'))
  (hd' : IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K'))

lemma autOfSubfieldEquiv_apply_eq_closureExtensionHom (y : U.AA) :
    (autOfSubfieldEquiv hK hA d hd hd' y : P) = (closureExtensionHom hd ((RingEquiv.subringCongr hA).symm y) : P) := rfl

lemma norm_autOfSubfieldEquiv_apply (y : U.AA) : ‖(autOfSubfieldEquiv hK hA d hd hd' y : P)‖ = ‖(y : P)‖ := by
  rw [autOfSubfieldEquiv_apply_eq_closureExtensionHom]; exact norm_closureExtensionHom hd _

lemma autOfSubfieldEquiv_apply_of_eq (y : U.AA) (x : Y.Kj) (hx : (y : P) = x) : (autOfSubfieldEquiv hK hA d hd hd' y : P) = d x := by
  rw [autOfSubfieldEquiv_apply_eq_closureExtensionHom, closureExtensionHom_of_eq_scalar hd _ (RingEquiv.subfieldCongr hK x) hx]
  exact transportEquiv_apply hK d _ x rfl

lemma autOfSubfieldEquiv_apply_map (g : K) : autOfSubfieldEquiv hK hA d hd hd' ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩ :=
  Subtype.ext (by rw [autOfSubfieldEquiv_apply_eq_closureExtensionHom]; exact closureExtensionHom_of_eq_invariant hd _ ⟨η g, g, rfl⟩ rfl)
end

variable (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j)

def IsInducedByDeck (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (δ : U.AA ≃+* U.AA) : Prop :=
  ∀ (y : U.AA) (f f' : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g →
    (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) → (y : P) = Y.ξ f → (δ y : P) = Y.ξ f'

structure IsAdmissibleAut (δ : U.AA ≃+* U.AA) : Prop where
  iso : ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  fixes_range : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  stab : ∀ y : U.AA, (y : P) ∈ U.K' ↔ (δ y : P) ∈ U.K'
  near : ∃ c : ℝ, c < 1 ∧ ∀ y : U.AA, (y : P) ∈ U.K' → ‖(δ y : P) - y‖ ≤ c * ‖(y : P)‖
  deck : ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsInducedByDeck Y U δ₀ δ

variable {Y U}

lemma isAdmissibleAut_one : IsAdmissibleAut Y U 1 := by
  have : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  refine ⟨fun y => rfl, fun g => rfl, fun y => Iff.rfl, ⟨0, by norm_num, fun y _ => by simp⟩,
    ⟨fun m => X m, isDeckTransformation_X _ _, fun y f f' g hf hf' hy => ?_⟩⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, ← hf] at hf'
  have : f' = f := Subtype.ext hf'
  rw [this, ← hy]; rfl

lemma isAdmissibleAut_mul (hD0 : DeckTransformProperties Y.S₀ hj) {δ δ' : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (h' : IsAdmissibleAut Y U δ') :
    IsAdmissibleAut Y U (δ * δ') := by
  have : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  obtain ⟨c, hc1, hc⟩ := h.near
  obtain ⟨c', hc1', hc'⟩ := h'.near
  obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
  obtain ⟨δ₀', hδ₀', hi'⟩ := h'.deck
  refine ⟨fun y => ?_, fun g => ?_, fun y => ?_, ⟨max c c', max_lt hc1 hc1', fun y hy => ?_⟩,
    ⟨fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (δ₀' m), hD0.mul _ _ hδ₀ hδ₀', fun y f f' g hf hf' hy => ?_⟩⟩
  · show ‖(δ (δ' y) : P)‖ = _; rw [h.iso, h'.iso]
  · show δ (δ' _) = _; rw [h'.fixes_range, h.fixes_range]
  · show _ ↔ (δ (δ' y) : P) ∈ U.K'; rw [← h.stab, ← h'.stab]
  · show ‖(δ (δ' y) : P) - y‖ ≤ _
    have hy' := (h'.stab y).1 hy
    have e : (δ (δ' y) : P) - y = ((δ (δ' y) : P) - δ' y) + ((δ' y : P) - y) := by ring
    rw [e]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (hc _ hy').trans ?_
      rw [h'.iso]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · exact (hc' _ hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · show (δ (δ' y) : P) = _
    have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_coe_eq_baseToAll Y hf
    have hg1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀' g) := hasBoundedCoeffs_comp_of_isPolydiscAutomorphism hδ₀'.1 hg
    have e1 := hi' y f (ofBoundedBaseSeries Y hg1) g hf rfl hy
    have e2 := hi (δ' y) (ofBoundedBaseSeries Y hg1) (ofBoundedBaseSeries Y (hasBoundedCoeffs_comp_of_isPolydiscAutomorphism hδ₀.1 hg1)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀' g) rfl rfl e1
    rw [e2]; congr 1; apply Subtype.ext
    rw [coe_ofBoundedBaseSeries, hf', comp_comp_of_isPolydiscAutomorphism hδ₀.1 hδ₀'.1 hg]

lemma isAdmissibleAut_inv (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : IsAdmissibleAut Y U δ⁻¹ := by
  have : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  obtain ⟨c, hc1, hc⟩ := h.near
  obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ₀.1
  have hinv : ∀ y, δ⁻¹ y = δ.symm y := fun y => rfl
  refine ⟨fun y => ?_, fun g => ?_, fun y => ?_, ⟨c, hc1, fun y hy => ?_⟩,
    ⟨σ, isDeckTransformation_of_inverse _ _ hδ₀ hσ h1 h2, fun y f f' g hf hf' hy => ?_⟩⟩
  · rw [hinv, ← h.iso, RingEquiv.apply_symm_apply]
  · rw [hinv, RingEquiv.symm_apply_eq, h.fixes_range]
  · have := h.stab (δ.symm y); rw [RingEquiv.apply_symm_apply] at this; rw [hinv]; exact this.symm
  · rw [hinv]
    have e : ((δ (δ.symm y - y) : U.AA) : P) = (y : P) - δ y := by
      rw [map_sub, RingEquiv.apply_symm_apply]; rfl
    have e2 : ‖(δ.symm y : P) - y‖ = ‖((δ.symm y - y : U.AA) : P)‖ := rfl
    rw [e2, ← h.iso, e, norm_sub_rev]
    exact hc y hy
  · rw [hinv]
    have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_coe_eq_baseToAll Y hf
    have hmem : Y.ξ f' ∈ U.K' := by
      rw [← hK]; exact boundedEval_mem_coeffField_of_eq_baseToAll Y _ f' hf'
    have hz := hi ⟨Y.ξ f', mem_adjoinRangeClosure_of_mem_coeffField U hmem⟩ f' f (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ g) hf'
      (by rw [hf, comp_comp_eq_self_of_comp_eq_X hδ₀.1 hσ h1 hg]) rfl
    have : δ ⟨Y.ξ f', mem_adjoinRangeClosure_of_mem_coeffField U hmem⟩ = y := Subtype.ext (by rw [hz, hy])
    rw [← this, RingEquiv.symm_apply_apply]

lemma isAdmissibleAut_autOfSubfieldEquiv [CompleteSpace P] (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (d : Y.Kj ≃+* Y.Kj) (hd : IsIsometricOnCombinations (L := rangeSubring η) (transportEquiv hK d : U.K' →+* U.K'))
    (hd' : IsIsometricOnCombinations (L := rangeSubring η) ((transportEquiv hK d).symm : U.K' →+* U.K')) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : displacement δ₀ < 1) (hE : IsIsometricExtensionOfDeck Y δ₀ d) :
    IsAdmissibleAut Y U (autOfSubfieldEquiv hK hA d hd hd') := by
  have mK : ∀ {x : P}, x ∈ Y.Kj ↔ x ∈ U.K' := fun {x} => by rw [hK]
  refine ⟨norm_autOfSubfieldEquiv_apply hK hA d hd hd', autOfSubfieldEquiv_apply_map hK hA d hd hd', fun y => ⟨fun hy => ?_, fun hy => ?_⟩,
    ⟨displacement δ₀, hdisp, fun y hy => ?_⟩, ⟨δ₀, hδ₀, fun y f f' g hf hf' hy => ?_⟩⟩
  · rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨y, mK.2 hy⟩ rfl]; exact mK.1 (d _).2
  · set w : Y.Kj := d.symm ⟨_, mK.2 hy⟩
    have hz : autOfSubfieldEquiv hK hA d hd hd' ⟨w, mem_adjoinRangeClosure_of_mem_coeffField U (mK.1 w.2)⟩ = autOfSubfieldEquiv hK hA d hd hd' y :=
      Subtype.ext (by rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' _ w rfl, RingEquiv.apply_symm_apply])
    rw [← (autOfSubfieldEquiv hK hA d hd hd').injective hz]; exact mK.1 w.2
  · rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨y, mK.2 hy⟩ rfl]
    exact hE.2.1 _
  · have hm : Y.ξ f ∈ Y.Kj := boundedEval_mem_coeffField_of_eq_baseToAll Y g f hf
    rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨_, hm⟩ hy]
    exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

def admissibleAutSubgroup (hD0 : DeckTransformProperties Y.S₀ hj) (hK : Y.Kj = U.K') : Subgroup (U.AA ≃+* U.AA) where
  carrier := {δ | IsAdmissibleAut Y U δ}
  one_mem' := isAdmissibleAut_one
  mul_mem' := isAdmissibleAut_mul hD0
  inv_mem' := isAdmissibleAut_inv hK

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end AdmissibleAutomorphism

section SubfieldCoordinates

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma isOrthonormalPBasis_congr {P : Type u} [NormedField P] {p j : ℕ} {A B : Subfield P} (h : A = B) (u : Fin j → A)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => (⟨u i, h ▸ (u i).2⟩ : B)) := by
  subst h
  exact hu

lemma X_castLE_eq_baseToAll_X {P : Type u} [NormedField P] {n j : ℕ} (hj : j ≤ n) (m : Fin j) :
    (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (X m) := by
  unfold baseToAll
  rw [subst_X (hasSubst_X_castLE hj)]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

def restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : U.K' →+* U.K' where
  toFun x := ⟨δ ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩, (h.stab _).1 x.2⟩
  map_one' := Subtype.ext (by
    have : (⟨((1 : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (1 : U.K').2⟩ : U.AA) = 1 := rfl
    simp only [this, map_one]; rfl)
  map_mul' x y := Subtype.ext (by
    have : (⟨((x * y : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (x * y).2⟩ : U.AA) =
      ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ * ⟨y, mem_adjoinRangeClosure_of_mem_coeffField U y.2⟩ := rfl
    simp only [this, map_mul]; rfl)
  map_zero' := Subtype.ext (by
    have : (⟨((0 : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (0 : U.K').2⟩ : U.AA) = 0 := rfl
    simp only [this, map_zero]; rfl)
  map_add' x y := Subtype.ext (by
    have : (⟨((x + y : U.K') : P), mem_adjoinRangeClosure_of_mem_coeffField U (x + y).2⟩ : U.AA) =
      ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ + ⟨y, mem_adjoinRangeClosure_of_mem_coeffField U y.2⟩ := rfl
    simp only [this, map_add]; rfl)

lemma coe_restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (x : U.K') :
    ((restrictSubfield h x : U.K') : P) = δ ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ := rfl

lemma exists_lt_one_norm_restrictSubfield_sub_le {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    ∃ c : ℝ, c < 1 ∧ ∀ x : U.K', ‖restrictSubfield h x - x‖ ≤ c * ‖x‖ := by
  obtain ⟨c, hc1, hc⟩ := h.near
  exact ⟨c, hc1, fun x => hc ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩ x.2⟩

lemma norm_restrictSubfield {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (x : U.K') : ‖restrictSubfield h x‖ = ‖x‖ :=
  h.iso ⟨x, mem_adjoinRangeClosure_of_mem_coeffField U x.2⟩

def coordInSubfield (hK : Y.Kj = U.K') (i : Fin j) : U.K' := ⟨Y.uj i, hK ▸ (Y.uj i).2⟩

lemma isOrthonormalPBasis_coordInSubfield (hK : Y.Kj = U.K') : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (coordInSubfield (Y := Y) (U := U) hK) :=
  isOrthonormalPBasis_congr hK _ Y.opbj

lemma apply_coeffCoords_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    (δ ⟨Y.uj i, mem_adjoinRangeClosure_of_mem_coeffField U (coordInSubfield hK i).2⟩ : P) = Y.ξ (ofBoundedBaseSeries Y (hδ₀.1.1 i).1.hasBoundedCoeffs) := by
  refine hi _ (ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)) _ (X i) rfl ?_ ?_
  · rw [coe_ofBoundedBaseSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  · exact Y.uj_eq i _ (by rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X])

lemma coeffCoords_eq_boundedEval_X (i : Fin j) : (Y.uj i : P) = Y.ξ (ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) :=
  Y.uj_eq i _ (by rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X])

lemma norm_apply_coeffCoords_sub_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    ‖(δ ⟨Y.uj i, mem_adjoinRangeClosure_of_mem_coeffField U (coordInSubfield hK i).2⟩ : P) - Y.uj i‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ i - X i) := by
  rw [apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi, coeffCoords_eq_boundedEval_X, ← map_sub, Y.ξ_iso]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ i) := (hδ₀.1.1 i).1.hasBoundedCoeffs
  show Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj (δ₀ i) - baseToAll hj (X i)) = _
  rw [← baseToAll_sub, supNorm_baseToAll hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i))]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end SubfieldCoordinates

section AutomorphismDisplacement

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

def coordInClosure (U : FramedSeriesSetting k p η j) (i : Fin j) : U.AA := ⟨U.u i, mem_adjoinRangeClosure_of_mem_coeffField U (U.u i).2⟩

noncomputable def displacement (U : FramedSeriesSetting k p η j) (δ : U.AA ≃+* U.AA) : ℝ := ⨆ i, ‖(δ (coordInClosure U i) : P) - U.u i‖

lemma displacement_nonneg (δ : U.AA ≃+* U.AA) : 0 ≤ displacement U δ := Real.iSup_nonneg fun _ => norm_nonneg _

lemma displacement_eq_iSup_restrictSubfield_baseCoords {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (U.u i) - U.u i‖ := rfl

lemma displacement_lt_one {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) : displacement U δ < 1 := by
  obtain ⟨c, hc1, hc⟩ := h.near
  have hc0 : 0 ≤ max c 0 := le_max_right _ _
  refine lt_of_le_of_lt (Real.iSup_le (fun i => (hc _ (U.u i).2).trans ?_) hc0) (max_lt hc1 (by norm_num))
  have := norm_le_one_of_isOrthonormalPBasis U.opb i
  calc c * ‖((coordInClosure U i : U.AA) : P)‖ ≤ max c 0 * ‖((coordInClosure U i : U.AA) : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max c 0 * 1 := mul_le_mul_of_nonneg_left this hc0
    _ = max c 0 := mul_one _

variable (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p)
include hU hT

lemma norm_apply_sub_le_displacement_mul {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) (y : U.AA) (hy : (y : P) ∈ U.K') :
    ‖(δ y : P) - y‖ ≤ displacement U δ * ‖(y : P)‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have := norm_sub_le_iSup_mul_norm hU hT U.u U.opb (restrictSubfield h) hc1 hc ⟨y, hy⟩
  rw [← displacement_eq_iSup_restrictSubfield_baseCoords] at this
  exact this

lemma displacement_eq_iSup_restrictSubfield_coordInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) :
    displacement U δ = ⨆ i, ‖restrictSubfield h (coordInSubfield hK i) - coordInSubfield hK i‖ := by
  have : CompleteSpace U.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.sph
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  rw [displacement_eq_iSup_restrictSubfield_baseCoords h]
  exact le_antisymm (iSup_displacement_le_of_isOrthonormalPBasis hU hT (coordInSubfield hK) U.u (isOrthonormalPBasis_coordInSubfield hK) U.opb (restrictSubfield h) hc1 hc)
    (iSup_displacement_le_of_isOrthonormalPBasis hU hT U.u (coordInSubfield hK) U.opb (isOrthonormalPBasis_coordInSubfield hK) (restrictSubfield h) hc1 hc)

lemma displacement_eq_displacement_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) : displacement U δ = Desingularization.LogResolution.DeckTransformations.displacement δ₀ := by
  rw [displacement_eq_iSup_restrictSubfield_coordInSubfield hU hT hK h, Desingularization.LogResolution.DeckTransformations.displacement]
  congr 1; ext i
  exact norm_apply_coeffCoords_sub_of_isInducedByDeck hK hδ₀ hi i

lemma isAdmissibleAut_eq_of_isInducedByDeck (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA) {δ δ' : U.AA ≃+* U.AA}
    (h : IsAdmissibleAut Y U δ) (h' : IsAdmissibleAut Y U δ') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hi : IsInducedByDeck Y U δ₀ δ) (hi' : IsInducedByDeck Y U δ₀ δ') : δ = δ' := by
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  obtain ⟨c', hc1', hc'⟩ := exists_lt_one_norm_restrictSubfield_sub_le h'
  have hres : restrictSubfield h = restrictSubfield h' := by
    refine (hU U.K' (Fin j) (coordInSubfield hK) (isOrthonormalPBasis_coordInSubfield hK) U.K' (restrictSubfield h') (fun x => (norm_restrictSubfield h' x).le)).1
      (restrictSubfield h) (max c c') (max_lt hc1 hc1') (fun x => ?_) (fun i => ?_)
    · have e : restrictSubfield h x - restrictSubfield h' x = (restrictSubfield h x - x) - (restrictSubfield h' x - x) := by ring
      rw [e]
      exact (norm_sub_le_max _ _).trans (max_le
        ((hc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((hc' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · apply Subtype.ext
      rw [coe_restrictSubfield, coe_restrictSubfield]
      exact (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi i).trans (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi' i).symm
  have hAA : (U.AA : Set P) = closure (combinationSubring U.K' (rangeSubring η) : Set P) := by rw [← hA]; rfl
  have := ringHom_ext_of_isometry U.AA hAA δ.toRingHom δ'.toRingHom h.iso h'.iso (fun y hy => ?_) (fun y hy => ?_)
  · exact RingEquiv.ext fun y => congrArg (fun φ : U.AA →+* U.AA => φ y) this
  · have := congrArg (fun φ : U.K' →+* U.K' => ((φ ⟨y, hy⟩ : U.K') : P)) hres
    exact Subtype.ext this
  · obtain ⟨g, hg⟩ := hy
    have : y = ⟨η g, U.hL g⟩ := Subtype.ext hg.symm
    rw [this]; show δ _ = δ' _; rw [h.fixes_range, h'.fixes_range]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end AutomorphismDisplacement

section EvaluationDifferenceNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {ε : ℝ}

lemma norm_mul_sub_mul_le {x x' y y' : P} (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h1 : ‖x - x'‖ ≤ ε)
    (h2 : ‖y - y'‖ ≤ ε) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul h1 hy (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (by simp)
  · exact (mul_le_mul hx' h2 (norm_nonneg _) zero_le_one).trans (by simp)

lemma norm_pow_sub_pow_le {x x' : P} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hε : 0 ≤ ε) (h : ‖x - x'‖ ≤ ε) :
    ∀ e : ℕ, ‖x ^ e - x' ^ e‖ ≤ ε
  | 0 => by simpa using hε
  | e + 1 => by
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx') hx
      (norm_pow_sub_pow_le hx hx' hε h e) h

lemma norm_monomialEval_sub_le {z b : Fin j → P} (hε : 0 ≤ ε) (hz : ∀ m, ‖z m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) (I : Fin j →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I‖ ≤ ε := by
  classical
  have hp : ∀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I = ∏ m, a m ^ I m := fun a =>
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  rw [hp, hp]
  have hle : ∀ (a : Fin j → P), (∀ m, ‖a m‖ ≤ 1) → ∀ s : Finset (Fin j), ‖∏ m ∈ s, a m ^ I m‖ ≤ 1 :=
    fun a ha s => by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha m)
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simpa using hε
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact norm_mul_sub_mul_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb a)) (hle z hz s)
      (norm_pow_sub_pow_le (hz a) (hb a) hε (hzb a) _) ih

lemma norm_evalTsum_sub_evalTsum_le [CompleteSpace P] {z b : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (hε : 0 ≤ ε)
    (hzb : ∀ m, ‖z m - b m‖ ≤ ε) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - Desingularization.NonarchimedeanAnalysis.evalTsum b f‖ ≤ ε * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz hf).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb hf)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  exact mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (norm_monomialEval_sub_le hε (fun m => (hz m).le) (fun m => (hb m).le) hzb I)
    (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end EvaluationDifferenceNorm

section TaylorBase

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) {U : FramedSeriesSetting k p η j}

noncomputable def taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fiberCoeff hj (Y.tayj x) 0

lemma coeff_taylorBase (x : Y.KKj) (J : Fin j →₀ ℕ) :
    coeff J (taylorBase Y x) = coeff (Finsupp.mapDomain (Fin.castLE hj) J) (Y.tayj x) := by
  rw [taylorBase, coeff_eq_coeff_mapDomain_add_mapDomain, Finsupp.mapDomain_zero, add_zero]

lemma constantCoeff_taylorBase (x : Y.KKj) : constantCoeff (taylorBase Y x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorBase, Finsupp.mapDomain_zero,
    coeff_zero_eq_constantCoeff_apply, Y.tayj_c]

lemma norm_coeff_taylorBase_le (x : Y.KKj) (J : Fin j →₀ ℕ) : ‖coeff J (taylorBase Y x)‖ ≤ ‖(x : P)‖ := by
  rw [coeff_taylorBase]
  exact Y.tayj_le x _

lemma hasBoundedCoeffs_taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorBase Y x) := ⟨_, norm_coeff_taylorBase_le Y x⟩

lemma supNorm_taylorBase (x : Y.KKj) : Desingularization.NonarchimedeanAnalysis.supNorm (taylorBase Y x) = ‖(x : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorBase_le Y x))
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_taylorBase Y x) 0
  rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorBase] at h

lemma taylorBase_add (x y : Y.KKj) : taylorBase Y (x + y) = taylorBase Y x + taylorBase Y y := by
  rw [taylorBase, map_add, fiberCoeff_add]
  rfl

lemma taylorBase_one : taylorBase Y 1 = 1 := by
  rw [taylorBase, map_one, ← map_one (C (σ := Fin n) (R := P)), fiberCoeff_C_zero, map_one]

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hSt

lemma baseToAll_taylorBase (x : Y.KKj) (hx : (x : P) ∈ Y.Kj) : baseToAll hj (taylorBase Y x) = Y.tayj x :=
  baseToAll_fiberCoeff_zero_of_varsSubset hj (hSt x hx)

lemma taylorBase_mul (x y : Y.KKj) (hx : (x : P) ∈ Y.Kj) (hy : (y : P) ∈ Y.Kj) :
    taylorBase Y (x * y) = taylorBase Y x * taylorBase Y y := by
  apply eq_of_baseToAll_eq hj
  rw [baseToAll_mul, baseToAll_taylorBase Y hSt _ (Y.Kj.mul_mem hx hy), baseToAll_taylorBase Y hSt _ hx, baseToAll_taylorBase Y hSt _ hy, map_mul]

variable {Y}

omit hSt in
lemma coe_mem_coeffField (hK : Y.Kj = U.K') (x : U.K') : (x : P) ∈ Y.Kj := by
  rw [hK]
  exact x.2

noncomputable def taylorSubfieldHom (hK : Y.Kj = U.K') : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun x := taylorBase Y ⟨x, Y.Kj_le (coe_mem_coeffField hK x)⟩
  map_one' := taylorBase_one Y
  map_mul' x y := taylorBase_mul Y hSt ⟨x, _⟩ ⟨y, _⟩ (coe_mem_coeffField hK x) (coe_mem_coeffField hK y)
  map_zero' := by
    have := taylorBase_add Y 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  map_add' x y := taylorBase_add Y ⟨x, _⟩ ⟨y, _⟩

lemma taylorSubfieldHom_apply (hK : Y.Kj = U.K') (x : U.K') (x' : Y.KKj) (hx : (x' : P) = x) :
    taylorSubfieldHom hSt hK x = taylorBase Y x' := by
  have h : x' = ⟨x, Y.Kj_le (coe_mem_coeffField hK x)⟩ := Subtype.ext hx
  rw [h]
  rfl

lemma taylorBase_coeffCoords (i : Fin j) : taylorBase Y ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ = C (Y.uj i : P) + X i := by
  have h1 : (⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ : Y.KKj) = Y.εj (Fin.castLE hj i) := by
    apply Subtype.ext
    have hf : ((ofBoundedBaseSeries Y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X (σ := Fin j) (E := Y.P₀) i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) =
        X (Fin.castLE hj i) := by
      rw [coe_ofBoundedBaseSeries, ← X_castLE_eq_baseToAll_X]
    rw [Y.εj_eq _ _ hf]
    exact Y.uj_eq i _ hf
  have hv : ((Y.εj (Fin.castLE hj i) : Y.KKj) : P) = Y.uj i := (congrArg Subtype.val h1).symm
  rw [h1, taylorBase, Y.tayj_ε, fiberCoeff_add, fiberCoeff_C_zero, fiberCoeff_X_castLE_zero, hv]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end TaylorBase

section DeckSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma hasBoundedCoeffs_sub_X_of_isDeckTransformation {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ₀.1.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)

noncomputable def deckShiftSubfield (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    U.K' := ⟨Y.ξ (ofBoundedBaseSeries Y (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)), by rw [← hK]; exact boundedEval_mem_coeffField_of_eq_baseToAll Y _ _ (coe_ofBoundedBaseSeries Y _)⟩

lemma norm_deckShiftSubfield (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckShiftSubfield hK hδ₀ m‖ = Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m) := by
  show ‖Y.ξ _‖ = _
  rw [Y.ξ_iso, coe_ofBoundedBaseSeries, supNorm_baseToAll hj (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)]

lemma norm_deckShiftSubfield_le (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (m : Fin j) :
    ‖deckShiftSubfield hK hδ₀ m‖ ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := by
  rw [norm_deckShiftSubfield]
  exact (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ₀ m - X m)) (Finite.bddAbove_range _) m).trans
    (le_max_left _ _)

lemma restrictSubfield_coordInSubfield (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (i : Fin j) :
    restrictSubfield h (coordInSubfield hK i) = coordInSubfield hK i + deckShiftSubfield hK hδ₀ i := by
  apply Subtype.ext
  rw [coe_restrictSubfield]
  show (δ ⟨Y.uj i, _⟩ : P) = Y.uj i + Y.ξ _
  rw [apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi, coeffCoords_eq_boundedEval_X, ← map_add]
  congr 1
  apply Subtype.ext
  show baseToAll hj (δ₀ i) = baseToAll hj (X i) + baseToAll hj (δ₀ i - X i)
  rw [← baseToAll_add]
  congr 1
  ring

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def deckSubstitution (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) :
    Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)

lemma norm_coeff_taylorSubfieldHom_le (hK : Y.Kj = U.K') (x : U.K') (J : Fin j →₀ ℕ) :
    ‖coeff J (taylorSubfieldHom hSt hK x)‖ ≤ ‖x‖ :=
  norm_coeff_taylorBase_le Y _ J

lemma hasBoundedCoeffs_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubfieldHom hSt hK x) :=
  ⟨_, norm_coeff_taylorSubfieldHom_le hSt hK x⟩

lemma supNorm_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (taylorSubfieldHom hSt hK x) = ‖x‖ := supNorm_taylorBase Y _

lemma constantCoeff_taylorSubfieldHom (hK : Y.Kj = U.K') (x : U.K') : constantCoeff (taylorSubfieldHom hSt hK x) = x := constantCoeff_taylorBase Y _

lemma isAdmissibleSubst_deckSubstitution (hK : Y.Kj = U.K') {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀)
    (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) (deckSubstitution hSt hK hδ₀) := by
  intro m
  have ha := norm_deckShiftSubfield_le hK hδ₀ m
  have h1 : max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 ≤ 1 := (max_lt hd (by norm_num)).le
  refine ⟨fun I => ?_, ?_⟩
  · rw [deckSubstitution, map_add]
    refine (norm_add_le_max _ _).trans (max_le ?_ ((norm_coeff_taylorSubfieldHom_le hSt hK _ I).trans (ha.trans h1)))
    rw [coeff_X]
    split_ifs <;> simp
  · rw [deckSubstitution, map_add, constantCoeff_X, zero_add, constantCoeff_taylorSubfieldHom]
    exact ha

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end DeckSubstitution

section TaylorEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}
  (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))

noncomputable def evalTaylorHom [CompleteSpace P] (hK : Y.Kj = U.K') (z : Fin j → P) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    U.K' →+* P where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSubfieldHom hSt hK x)
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one z
  map_mul' x y := by simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hasBoundedCoeffs_taylorSubfieldHom hSt hK _) (hasBoundedCoeffs_taylorSubfieldHom hSt hK _)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero z
  map_add' x y := by simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hasBoundedCoeffs_taylorSubfieldHom hSt hK _) (hasBoundedCoeffs_taylorSubfieldHom hSt hK _)

theorem comp_deckSubstitution_taylorSubfieldHom (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    (x : U.K') : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x) = taylorSubfieldHom hSt hK (restrictSubfield h x) := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hra0 : 0 ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := le_max_right _ _
  have hra1 : max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 < 1 := max_lt hd (by norm_num)
  have hadm := isAdmissibleSubst_deckSubstitution hSt hK hδ₀ hd
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_norm_restrictSubfield_sub_le h
  have hbT : ∀ y, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubfieldHom hSt hK y) := hasBoundedCoeffs_taylorSubfieldHom hSt hK
  have key : ∀ b : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b →
      Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x)) = Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h x)) := by
    intro b hb
    obtain ⟨ρb, hρb0, hρb1, hρb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρb (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0)) (deckSubstitution hSt hK hδ₀) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_right _ _)
    have hτb : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) = b m + Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)) :=
      fun m => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum b (X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m)) = _
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (hbT _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hτb_le : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) - b m‖ ≤ max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0 := fun m => by
      rw [hτb, add_sub_cancel_left]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans
        (by rw [supNorm_taylorSubfieldHom]; exact norm_deckShiftSubfield_le hK hδ₀ m)
    have hτbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) := fun m => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)‖ < 1
      have e : Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) = (Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m) - b m) + b m := by ring
      rw [e]
      exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ((hτb_le m).trans_lt hra1) (hb m))
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm' (le_max_of_le_left hρb0) (max_lt hρb1 hra1)
      (fun m => (hρb m).trans (le_max_left _ _)) (hbT x)]
    have hφn : ∀ y, ‖((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) y‖ ≤ ‖y‖ := fun y => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))‖ ≤ _
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans (by rw [supNorm_taylorSubfieldHom, norm_restrictSubfield])
    have hclose : ∀ y, ‖evalTaylorHom hSt hK _ hτbD y - ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) y‖ ≤
        max (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) c * ‖y‖ := fun y => by
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) -
        Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))‖ ≤ _
      have e : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) -
          Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y)) =
          (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK y) - Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK y)) +
          (Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK y) - Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h y))) := by ring
      rw [e]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (norm_evalTsum_sub_evalTsum_le hτbD hb hra0 hτb_le (hbT y)).trans ?_
        rw [supNorm_taylorSubfieldHom]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbT _) (hbT _), ← map_sub]
        refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hb m).le) _ (hbT _)).trans ?_
        rw [supNorm_taylorSubfieldHom, norm_sub_rev]
        exact (hc y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hagree : ∀ i, evalTaylorHom hSt hK _ hτbD (coordInSubfield hK i) =
        ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) (coordInSubfield hK i) := by
      intro i
      show Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (deckSubstitution hSt hK hδ₀ m)) (taylorSubfieldHom hSt hK (coordInSubfield hK i)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum b (taylorSubfieldHom hSt hK (restrictSubfield h (coordInSubfield hK i)))
      have hT : taylorSubfieldHom hSt hK (coordInSubfield hK i) = C (Y.uj i : P) + X i := by
        rw [taylorSubfieldHom_apply hSt hK _ ⟨Y.uj i, Y.Kj_le (Y.uj i).2⟩ rfl, taylorBase_coeffCoords hSt i]
      rw [restrictSubfield_coordInSubfield hK h hδ₀ hi, map_add, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hτbD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)) (hbT _),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, hτb]
      ring
    have := (hU U.K' (Fin j) (coordInSubfield hK) (isOrthonormalPBasis_coordInSubfield hK) P ((evalTaylorHom hSt hK b hb).comp (restrictSubfield h)) hφn).1
      (evalTaylorHom hSt hK _ hτbD) _ (max_lt hra1 hc1) hclose hagree
    exact congrArg (fun φ : U.K' →+* P => φ x) this
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorSubfieldHom hSt hK x)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hra0 hra1.le (hbT x)
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField Y.T.big (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 (hbT _)) fun b hb => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb hb1 (hbT _), key b hb, sub_self])

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end TaylorEvaluation
