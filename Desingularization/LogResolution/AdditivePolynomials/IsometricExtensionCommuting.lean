module

public import Desingularization.LogResolution.AdditivePolynomials.VanishingConstantCoeffs
public import Desingularization.LogResolution.AdditivePolynomials.FiberCoefficients
public import Desingularization.LogResolution.AdditivePolynomials.TupleEvaluation

@[expose] public section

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
