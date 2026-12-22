module

public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
public import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
public import Desingularization.LogResolution.IsometricExtensions.AdmissibleTupleGroup
public import Desingularization.LogResolution.IsometricExtensions.PullbackOrthonormalBasis
public import Desingularization.SeparableResidueExtensions.SeparableRootTower

@[expose] public section

section QuotientPolydiscSubstitution

section PolydiscSubstitutionPullback

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

structure FixesByConjugation (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  iso : ∀ x, ‖g x‖ = ‖x‖
  aut : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ
  conj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m) = map (g : P →+* P) (β m)

noncomputable def pullback (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f)

lemma norm_symm_apply_of_isometry {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
  conv_rhs => rw [← g.apply_symm_apply x]
  rw [hg]

lemma map_map_symm (g : P ≃+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp

lemma map_symm_map (g : P ≃+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

lemma exists_isAdmissibleSubst_of_isAdmissible {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : AdmissibleSeriesGroup.IsAdmissible τ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (a := fun m => constantCoeff (τ m)) fun m => (h m).2
  exact ⟨ρ, h0, h1, fun m => ⟨(h m).1, hρ m⟩⟩

lemma map_comp_of_isometry {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : AdmissibleSeriesGroup.IsAdmissible τ)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) := by
  obtain ⟨ρ, h0, h1, hA⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ
  exact QuotientPolydiscHomogeneity.map_comp i hi hA h0 h1 hf

lemma isAdmissible_map_of_isometry {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : AdmissibleSeriesGroup.IsAdmissible τ) :
    AdmissibleSeriesGroup.IsAdmissible fun m => map i (τ m) := fun m =>
  ⟨QuotientPolydiscHomogeneity.hasIntegralCoeffs_map i hi (hτ m).1, by rw [constantCoeff_map, hi]; exact (hτ m).2⟩

lemma hasBoundedCoeffs_pullback {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : AdmissibleSeriesGroup.IsAdmissible τ)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pullback g τ f) :=
  QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ (norm_symm_apply_of_isometry hg) (AdmissibleSeriesGroup.hasBoundedCoeffs_comp hτ hf)

lemma evalTsum_map_of_isometry {i : P →+* P} (hi : ∀ x, ‖i x‖ = ‖x‖) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (a m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Eq.trans ?_ h.tsum_eq
  congr 1; funext I
  simp [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma isPolydiscAutomorphism_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (AdmissibleSeriesGroup.comp δ δ') := by
  refine ⟨AdmissibleSeriesGroup.isAdmissible_comp (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ) (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ'), ?_⟩
  obtain ⟨ρ, h0, h1, hA, hA', -⟩ := AdmissibleSeriesGroup.exists_isAdmissibleSubst_of_isAdmissible (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ)
    (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ') (AdmissibleSeriesGroup.inOpenUnitPolydisc_zero (P := P))
  have hj : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (AdmissibleSeriesGroup.comp δ δ') = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA hA' h0 h1
  rw [hj, map_mul, norm_mul, AdmissibleSeriesGroup.constantCoeff_comp (AdmissibleSeriesGroup.isAdmissible_of_isPolydiscAutomorphism hδ)
    (ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ')),
    QuotientPolydiscHomogeneity.norm_evalTsum_of_hasConstantNorm (ArtinSchreierTower.hasConstantNorm_jacobian_of_isPolydiscAutomorphism hδ') (fun m => (hδ.1 m).2), hδ'.2, hδ.2,
    one_mul]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

lemma comp_comp_cancel {σ' τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : IsAdmissible σ') (hτ : IsAdmissible τ) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (τ m) = X m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = f := by
  rw [Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hσ hτ hf, show Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp σ' τ = fun m => X m from funext h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

theorem FixesByConjugation.exists_symm {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ)
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) :
    ∃ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ' ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' m) = X m) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (τ m) = X m) ∧
      FixesByConjugation β g.symm (fun m => map (g.symm : P →+* P) (σ' m)) ∧
      (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) (pullback g τ f) = f) ∧
      (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → pullback g τ (pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) f) = f) := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism h.aut
  have hg' := norm_symm_apply_of_isometry h.iso
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hS := isAdmissible_of_isPolydiscAutomorphism hσ
  refine ⟨σ', hσ, h1, h2, ⟨hg', QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hg' hσ, fun m => ?_⟩, fun f hf => ?_, fun f hf => ?_⟩
  · have e : β m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (map (g : P →+* P) (β m)) := by
      rw [← h.conj m, comp_comp_cancel hS hA h2 (hβ m)]
    conv_rhs => rw [e, map_comp_of_isometry hg' hS (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ h.iso (hβ m)), map_symm_map]
  · simp only [pullback, RingEquiv.symm_symm]
    rw [← map_comp_of_isometry hg' hS (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hA hf), map_map_symm, comp_comp_cancel hS hA h2 hf]
  · simp only [pullback, RingEquiv.symm_symm]
    rw [map_comp_of_isometry h.iso (isAdmissible_map_of_isometry hg' hS) hf]
    simp only [map_map_symm]
    rw [comp_comp_cancel hA hS h1 (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ h.iso hf), map_symm_map]

theorem FixesByConjugation.exists_comp_pullback {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {g₀ g₁ : P ≃+* P}
    {τ₀ τ₁ σ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h₀ : FixesByConjugation β g₀ τ₀) (h₁ : FixesByConjugation β g₁ τ₁) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ₀)
    (hσ2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ₀ (τ₀ m) = X m) (hσ1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₀ (σ₀ m) = X m) :
    ∃ (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), FixesByConjugation β g τ ∧
      (∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → pullback g τ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ₀ (map (g₀ : P →+* P) (pullback g₁ τ₁ f))) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (constantCoeff (τ₀ l))) (τ m) = constantCoeff (τ₁ m) := by
  set g : P ≃+* P := g₀.symm.trans g₁ with hgdef
  have hg : ∀ x, ‖g x‖ = ‖x‖ := fun x => by
    simp only [hgdef, RingEquiv.trans_apply, h₁.iso, norm_symm_apply_of_isometry h₀.iso]
  have hg' := norm_symm_apply_of_isometry hg
  set A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => map (g : P →+* P) (σ₀ l) with hAdef
  have hSA := isAdmissible_of_isPolydiscAutomorphism hσ
  have hA : IsAdmissible A := isAdmissible_map_of_isometry hg hSA
  have h1A := isAdmissible_of_isPolydiscAutomorphism h₁.aut
  have h0A := isAdmissible_of_isPolydiscAutomorphism h₀.aut
  have hmg : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (g.symm : P →+* P) F = map (g₀ : P →+* P) (map (g₁.symm : P →+* P) F) := by
    intro F; ext I; simp [hgdef, coeff_map]
  have hAinv : (fun l => map (g.symm : P →+* P) (A l)) = σ₀ := by
    funext l; simp only [hAdef, map_symm_map]
  refine ⟨g, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp A τ₁, ⟨hg, isPolydiscAutomorphism_comp (QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hg hσ) h₁.aut, fun m => ?_⟩,
    fun f hf => ?_, fun m => ?_⟩
  · rw [← Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hA h1A (hβ m), h₁.conj m]
    have e : map (g₁ : P →+* P) (β m) = map (g : P →+* P) (map (g₀ : P →+* P) (β m)) := by
      ext I; simp [hgdef, coeff_map]
    have hb0 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g₀ : P →+* P) (β m)) := QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ h₀.iso (hβ m)
    rw [e, ← map_comp_of_isometry hg hSA hb0, ← h₀.conj m, comp_comp_cancel hSA h0A hσ2 (hβ m)]
  · simp only [pullback]
    rw [← Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hA h1A hf, map_comp_of_isometry hg' hA (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp h1A hf), hAinv, hmg]
  · have ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => constantCoeff (τ₀ l) := fun l => (h₀.aut.1 l).2
    have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (constantCoeff (τ₀ l)) := fun l => by rw [hg]; exact ha₀ l
    have hpt : evalPoint A (fun l => g (constantCoeff (τ₀ l))) = 0 := by
      funext l
      simp only [evalPoint, hAdef]
      have := evalTsum_map_of_isometry (i := (g : P →+* P)) (fun x => hg x) ha₀ (hasBoundedCoeffs_of_hasIntegralCoeffs (hSA l).1)
      simp only [RingEquiv.coe_toRingHom] at this
      rw [this]
      have e0 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (τ₀ l)) (σ₀ l) = 0 := by
        rw [← evalPoint_zero, ← Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp h0A inOpenUnitPolydisc_zero (hasBoundedCoeffs_of_hasIntegralCoeffs (hSA l).1), hσ1 l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        rfl
      rw [e0, map_zero]; rfl
    show Desingularization.NonarchimedeanAnalysis.evalTsum _ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (τ₁ m)) = _
    rw [Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hA hga (hasBoundedCoeffs_of_hasIntegralCoeffs (h1A m).1), hpt, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end PolydiscSubstitutionPullback

section QuotientPolydiscSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

lemma isAdmissible_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) : IsAdmissible W := fun m =>
  ⟨(hQ.1 m).1, by rw [(hQ.1 m).2, norm_zero]; exact zero_lt_one⟩

lemma subst_eq_comp_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst W f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hQ.1 m).2) f).symm

lemma constantCoeff_comp_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f) = constantCoeff f := by
  rw [constantCoeff_comp (isAdmissible_of_isQuotientPolydisc hQ) hf]
  have : (fun m => constantCoeff (W m)) = (0 : Fin j → P) := funext fun m => (hQ.1 m).2
  rw [this, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_zero]

lemma isAdmissible_of_pullback_eq_subst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) (hI : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst W f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) (hLt : ∀ m, pullback g τ (W m) = subst W (t m)) :
    IsAdmissible t := by
  intro m
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hWb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (W m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.1 m).1
  constructor
  · refine hasIntegralCoeffs_of_supNorm_le_one (ht m) ?_
    rw [← hI _ (ht m), ← hLt m, pullback, QuotientPolydiscHomogeneity.supNorm_map _ (norm_symm_apply_of_isometry hg)]
    exact supNorm_le_one_of_hasIntegralCoeffs (hasIntegralCoeffs_comp hA (hQ.1 m).1)
  · have e := congrArg constantCoeff (hLt m)
    rw [subst_eq_comp_of_isQuotientPolydisc hQ, constantCoeff_comp_of_isQuotientPolydisc hQ (ht m), pullback, constantCoeff_map, constantCoeff_comp hA hWb] at e
    rw [← e]
    simp only [RingEquiv.coe_toRingHom]
    rw [norm_symm_apply_of_isometry hg]
    exact inOpenUnitPolydisc_evalPoint (isAdmissible_of_isQuotientPolydisc hQ) (fun l => (hτ.1 l).2) m

theorem exists_isPolydiscAutomorphism_comp_eq_subst_map {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W)
    (hI : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst W f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) (hLt : ∀ m, pullback g τ (W m) = subst W (t m)) :
    ∃ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ' ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m) = subst (fun l => map (g : P →+* P) (W l)) (τ' m) := by
  have hAt := isAdmissible_of_pullback_eq_subst hQ hI hg hτ ht hLt
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  refine ⟨fun m => map (g : P →+* P) (t m), QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hg ⟨hAt, ?_⟩, fun m => ?_⟩
  · obtain ⟨ρ, h0, h1, hW', ht', -⟩ := Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.exists_isAdmissibleSubst_of_isAdmissible hAW hAt (inOpenUnitPolydisc_zero (P := P))
    obtain ⟨ρ2, h02, h12, hτ', hW2, -⟩ := Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.exists_isAdmissibleSubst_of_isAdmissible hA hAW (inOpenUnitPolydisc_zero (P := P))
    have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (t m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian t) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian W := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hW' ht' h0 h1
    have e2 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian W) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτ' hW2 h02 h12
    have e3 : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (t m)) = fun m => map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m)) :=
      funext fun m => by rw [← subst_eq_comp_of_isQuotientPolydisc hQ, ← hLt m]; rfl
    have e4 := congrArg (fun F => ‖constantCoeff F‖) (congrArg Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian e3)
    rw [e1, ← QuotientPolydiscHomogeneity.map_jacobian, e2, constantCoeff_map, map_mul, map_mul, norm_mul,
      constantCoeff_comp_of_isQuotientPolydisc hQ (QuotientPolydiscHomogeneity.hasBoundedCoeffs_jacobian fun m => ht m)] at e4
    simp only [RingEquiv.coe_toRingHom] at e4
    rw [norm_symm_apply_of_isometry hg, norm_mul, constantCoeff_comp hA (ArtinSchreierTower.hasBoundedCoeffs_of_hasConstantNorm hQ.2.1),
      QuotientPolydiscHomogeneity.norm_evalTsum_of_hasConstantNorm hQ.2.1 (fun l => (hτ.1 l).2), hτ.2, mul_one] at e4
    have hc : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian W)‖ ≠ 0 := norm_ne_zero_iff.2 hQ.2.1.1
    exact mul_right_cancel₀ hc (e4.trans (one_mul _).symm)
  · rw [← map_map_symm g (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (W m))]
    show map _ (pullback g τ (W m)) = _
    rw [hLt m, map_subst (hasSubst_of_constantCoeff_zero fun l => (hQ.1 l).2)]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem pullback_subst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W)
    (hI : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst W f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) (hLt : ∀ m, pullback g τ (W m) = subst W (t m))
    {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) :
    pullback g τ (subst W h) = subst W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp t (map (g.symm : P →+* P) h)) := by
  have hAt := isAdmissible_of_pullback_eq_subst hQ hI hg hτ ht hLt
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g.symm : P →+* P) h) := QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ (norm_symm_apply_of_isometry hg) hh
  rw [subst_eq_comp_of_isQuotientPolydisc hQ, subst_eq_comp_of_isQuotientPolydisc hQ, pullback, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hA hAW hh, map_comp_of_isometry (norm_symm_apply_of_isometry hg) (isAdmissible_comp hA hAW) hh]
  have e : (fun m => map (g.symm : P →+* P) (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp τ W m)) = Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp W t := by
    funext m; show pullback g τ (W m) = _; rw [hLt m, subst_eq_comp_of_isQuotientPolydisc hQ]; rfl
  rw [e, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.comp_comp hAW hAt hb]

lemma evalTsum_pullback {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (pullback g τ F) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ fun l => g (x l)) F) := by
  have hA := isAdmissible_of_isPolydiscAutomorphism hτ
  have hgx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (x l) := fun l => by rw [hg]; exact hx l
  have := evalTsum_map_of_isometry (i := (g.symm : P →+* P)) (fun y => norm_symm_apply_of_isometry hg y) hgx (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hA hF)
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
  rw [pullback, this, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hA hgx hF]

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_pullback_eq_subst_of_fixesByConjugation (hCF : DescendsOfConstantOnFibers k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {w β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w)
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst w (β' m))
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a')
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) :
    ∃ t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (t m)) ∧ ∀ m, pullback g τ (w m) = subst w (t m) := by
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hgx : ∀ x : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (x l) := fun x hx l => by rw [h.iso]; exact hx l
  have hval : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w (evalPoint τ fun l => g (x l))) (β' n) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w x) (β' n)) := by
    intro x hx n
    have hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalPoint τ fun l => g (x l)) := inOpenUnitPolydisc_evalPoint hA (hgx x hx)
    have hβb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β n) := by rw [(hβ n).2, subst_eq_comp_of_isQuotientPolydisc hQ]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAW (hβ n).1
    have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w (evalPoint τ fun l => g (x l))) (β' n) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ fun l => g (x l)) (β n) := by
      rw [(hβ n).2, subst_eq_comp_of_isQuotientPolydisc hQ, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hAW hz (hβ n).1]
    have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint τ fun l => g (x l)) (β n) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (x l)) (map (g : P →+* P) (β n)) := by
      rw [← h.conj n, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hA (hgx x hx) hβb]
    have e3 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (x l)) (map (g : P →+* P) (β n)) = g (Desingularization.NonarchimedeanAnalysis.evalTsum x (β n)) := by
      have := evalTsum_map_of_isometry (i := (g : P →+* P)) (fun y => h.iso y) hx hβb
      simpa using this
    have e4 : Desingularization.NonarchimedeanAnalysis.evalTsum x (β n) = Desingularization.NonarchimedeanAnalysis.evalTsum (evalPoint w x) (β' n) := by
      rw [(hβ n).2, subst_eq_comp_of_isQuotientPolydisc hQ, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.evalTsum_comp hAW hx (hβ n).1]
    rw [e1, e2, e3, e4]
  have key : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs t ∧ pullback g τ (w m) = subst w t := by
    intro m
    have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.1 m).1
    obtain ⟨t, htb, -, heq⟩ := hCF j P w (pullback g τ (w m)) hP hQ (hasBoundedCoeffs_pullback h.iso hA hwb) (by
      intro x x' hx hx' hxx'
      rw [evalTsum_pullback h.iso h.aut hx hwb, evalTsum_pullback h.iso h.aut hx' hwb]
      congr 1
      have hy : evalPoint w (evalPoint τ fun l => g (x l)) = evalPoint w (evalPoint τ fun l => g (x' l)) :=
        hinj _ _ (inOpenUnitPolydisc_evalPoint hAW (inOpenUnitPolydisc_evalPoint hA (hgx x hx))) (inOpenUnitPolydisc_evalPoint hAW (inOpenUnitPolydisc_evalPoint hA (hgx x' hx'))) (fun n => by
          rw [hval x hx n, hval x' hx' n, show evalPoint w x = evalPoint w x' from funext hxx'])
      exact congrFun hy m)
    exact ⟨t, htb, heq⟩
  choose t ht using key
  exact ⟨t, fun m => (ht m).1, fun m => (ht m).2⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end QuotientPolydiscSubstitution

end QuotientPolydiscSubstitution

section TowerLevelSubstitution

section PullbackImage

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

noncomputable def pullbackHom (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (map (g.symm : P →+* P)).comp
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.2.2 (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.1 (exists_isAdmissibleSubst_of_isAdmissible hτ).choose_spec.2.1).toRingHom

lemma pullbackHom_apply (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    pullbackHom g hτ f = pullback g τ f := rfl

noncomputable def substHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.2.2 (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.1 (exists_isAdmissibleSubst_of_isAdmissible hW).choose_spec.2.1).toRingHom

open Classical in
noncomputable def substImage (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if hW : IsAdmissible W then (substHom hW).range else ⊥

open Classical in
noncomputable def pullbackImage (g : P ≃+* P) (τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  if h : IsAdmissible τ ∧ IsAdmissible W then
    ((substImage W).comap ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map (pullbackHom g h.1)
  else ⊥

lemma mem_substImage {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsAdmissible W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ substImage W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h := by
  rw [substImage, dif_pos hW, RingHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

lemma mem_pullbackImage {g : P ≃+* P} {τ W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) (hW : IsAdmissible W) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} :
    y ∈ pullbackImage g τ W ↔ ∃ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ y = pullback g τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h) := by
  rw [pullbackImage, dif_pos ⟨hτ, hW⟩, Subring.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subring.mem_comap, mem_substImage hW] at hx
    obtain ⟨h, hh, he⟩ := hx
    exact ⟨h, hh, by rw [pullbackHom_apply]; exact congrArg (pullback g τ) he⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h, Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hW hh⟩, ?_, rfl⟩
    rw [Subring.mem_comap, mem_substImage hW]; exact ⟨h, hh, rfl⟩

lemma pullback_sum_mul (g : P ≃+* P) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ) {d : ℕ} (a b : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b i)) :
    pullback g τ (∑ i, a i * b i) = ∑ i, pullback g τ (a i) * pullback g τ (b i) := by
  have e : (∑ i, a i * b i) =
      ((∑ i, (⟨a i, ha i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * ⟨b i, hb i⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by simp
  rw [e, ← pullbackHom_apply g hτ, map_sum]
  simp only [map_mul, pullbackHom_apply]

lemma pullback_zero (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : pullback g τ 0 = 0 := by
  simp [pullback, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem mem_pullbackImage_of_mem_closure {K : Type*} [Field K] [Algebra (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K]
    (hinj : Function.Injective (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K))
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hs : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s)
    (hcl : algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K s ∈ Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K '' (pullbackImage g τ W))) :
    s ∈ pullbackImage g τ W := by
  obtain ⟨σ', -, -, -, hg', hinv1, hinv2⟩ := h.exists_symm hβ
  have hA := isAdmissible_of_isPolydiscAutomorphism h.aut
  have hAW := isAdmissible_of_isQuotientPolydisc hQ
  have hA' := isAdmissible_of_isPolydiscAutomorphism hg'.aut
  obtain ⟨d, bas, hbI, hspanQ, hindQ⟩ := hQ.2.2.1
  have hsb : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W f) := fun f hf => by
    rw [subst_eq_comp_of_isQuotientPolydisc hQ]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAW hf
  refine Desingularization.NilpotentDerivations.SeparableTowers.mem_of_mem_subfieldClosure_of_finite_free_basis (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) hinj (O := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).toSubring)
    (fun i => pullback g τ (bas i)) (fun i => hasBoundedCoeffs_pullback h.iso hA (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))) ?_ ?_ hs hcl
  · intro s' hs'
    have hb' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pullback g.symm (fun m => map (g.symm : P →+* P) (σ' m)) s') :=
      hasBoundedCoeffs_pullback hg'.iso hA' hs'
    obtain ⟨c, hcb, hc⟩ := hspanQ _ hb'
    refine ⟨fun i => pullback g τ (subst W (c i)),
      fun i => (mem_pullbackImage hA hAW).2 ⟨c i, hcb i, by simp only [subst_eq_comp_of_isQuotientPolydisc hQ]⟩, ?_⟩
    rw [← hinv2 s' hs', hc, pullback_sum_mul g hA _ _ (fun i => hsb _ (hcb i))
      (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))]
  · intro c hc hsum
    choose hh hhb hhe using fun i => (mem_pullbackImage hA hAW).1 (hc i)
    have hXb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i, subst W (hh i) * bas i) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hsb _ (hhb i)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i))
    have hX : ∑ i, subst W (hh i) * bas i = 0 := by
      have e : pullback g τ (∑ i, subst W (hh i) * bas i) = 0 := by
        rw [pullback_sum_mul g hA _ _ (fun i => hsb _ (hhb i)) (fun i => hasBoundedCoeffs_of_hasIntegralCoeffs (hbI i)), ← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hhe i, subst_eq_comp_of_isQuotientPolydisc hQ]
      rw [← hinv1 _ hXb, e, pullback_zero]
    intro i
    have h0 : hh i = 0 := by
      have := hindQ hh hhb i
      rw [hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hhb i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
    rw [hhe i, h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, pullback_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end PullbackImage

section ArtinSchreierTowerCoordinates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ}

lemma levelCoords_congr (T T' : ArtinSchreierTower j P) (n : ℕ) (hv : ∀ i ≤ n, T.v i = T'.v i) (ha : ∀ i < n, T.a i = T'.a i)
    (hπ : ∀ i < n, T.π i = T'.π i) : ∀ l ≤ n, T.levelCoords p l = T'.levelCoords p l := by
  intro l
  induction l with
  | zero => intro _; simp only [ArtinSchreierTower.levelCoords]; exact hv 0 (Nat.zero_le _)
  | succ l ih =>
    intro hl
    simp only [ArtinSchreierTower.levelCoords]
    rw [ih (by omega), hv (l + 1) hl, ha l (by omega), hπ l (by omega)]

theorem exists_artinSchreierTower_levelCoords_eq (hj : 0 < j) (π₀ : P) (hπ₀ : π₀ ≠ 0 ∧ ‖π₀‖ < 1) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) :
    ∃ T : ArtinSchreierTower j P, T.r = r ∧ T.levelCoords p r = w ∧ ∀ l ≤ r, IsArtinSchreierTower p l (T.levelCoords p l) := by
  induction hw with
  | base v hv =>
    refine ⟨⟨0, fun _ => v, fun _ => ⟨0, hj⟩, fun _ => π₀, fun _ => hv, fun _ => hπ₀⟩, rfl, rfl, ?_⟩
    intro l hl
    have : l = 0 := by omega
    subst this
    exact IsArtinSchreierTower.base _ hv
  | step r w a π v hw hπ hπ1 hv ih =>
    obtain ⟨T, -, hW, hlev⟩ := ih
    let T' : ArtinSchreierTower j P := ⟨r + 1, fun i => if i = r + 1 then v else T.v i,
      fun i => if i = r then a else T.a i, fun i => if i = r then π else T.π i,
      fun i => by split_ifs; exacts [hv, T.aut i],
      fun i => by split_ifs; exacts [⟨hπ, hπ1⟩, T.π_lt i]⟩
    have hag : ∀ l ≤ r, T'.levelCoords p l = T.levelCoords p l := levelCoords_congr T' T r
      (fun i hi => by simp only [T', if_neg (show i ≠ r + 1 by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
    have htop : T'.levelCoords p (r + 1) =
        fun m => (subst w (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
      funext m
      simp only [ArtinSchreierTower.levelCoords]
      rw [hag r le_rfl, hW]
      simp [T']
    refine ⟨T', rfl, htop, fun l hl => ?_⟩
    rcases eq_or_lt_of_le hl with h | h
    · subst h; rw [htop]; exact IsArtinSchreierTower.step r w a π v hw hπ hπ1 hv
    · rw [hag l (by omega)]; exact hlev l (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

variable {W W' v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}

lemma subst_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    W' = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  rw [hW']; funext m
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => constantCoeff_eq_zero_of_isAdmissibleSubst hA l), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => constantCoeff_eq_zero_of_isAdmissibleSubst hW l)]

lemma exists_comp_subst_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) : ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W h' := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv)
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAv le_rfl zero_le_one hh, ?_⟩
  rw [subst_artinSchreierSubst_eq_comp hW hπ hv hW', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hW hAv hh]

lemma exists_comp_artinSchreierSubst_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    ∃ u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u ∧ ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h →
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp W (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) h) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u h) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv)
  obtain ⟨u, hu, h1, -⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine ⟨u, hu, fun h hh => ?_⟩
  have hub : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u h) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hh
  rw [subst_artinSchreierSubst_eq_comp hW hπ hv hW', Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hW hAv hub, Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp hA (isAdmissibleSubst_of_isAutFixingOrigin hv) hub,
    ← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu hh, show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (u m)) = fun m => X m from funext h1,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

variable {W W' v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P}

lemma exists_comp_eq_sum_mul_pow (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ e, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G e)) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp W f = ∑ e : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' (G e) * W a ^ (e : ℕ) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_comp_artinSchreierSubst_eq_comp hW hπ hv hW'
  obtain ⟨G0, hG0, hT⟩ := exists_sumCompMulXPow_eq (p := p) (a := a) hπ hf
  refine ⟨fun e => Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (G0 e), fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hG0 e), ?_⟩
  have hb1 : ∀ e, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G0 e)) := fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hG0 e)
  rw [← hT, sumCompMulXPow, comp_sum hW _ _ (fun e => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hb1 e) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hW le_rfl zero_lt_one (hb1 e) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _), comp_pow hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, hup _ (hG0 e)]

lemma exists_pow_sub_mul_eq_comp (hW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W) (hπ : ‖π‖ < 1) (hv : IsAutFixingOrigin v)
    (hW' : W' = fun m => subst W (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (v m))) :
    ∃ b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b ∧ W a ^ p - C (π ^ (p - 1)) * W a = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W' b := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_comp_artinSchreierSubst_eq_comp hW hπ hv hW'
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), ?_⟩
  rw [← hup _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, artinSchreierSubst_self, comp_sub hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a)), comp_pow hW (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end ArtinSchreierTowerCoordinates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

instance instIsDomainPolydiscSeries : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _

lemma isAdmissibleSubst_zero_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W := isAdmissibleSubst_zero_iff.2 hQ.1

lemma levelCoords_succ (T : ArtinSchreierTower j P) (l : ℕ) : T.levelCoords p (l + 1) =
    fun m => subst (T.levelCoords p l) (subst (artinSchreierSubst p (T.a l) (T.π l) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T.v (l + 1) m)) := rfl

theorem exists_comp_numLevels_eq_comp (T : ArtinSchreierTower j P) (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l)) :
    ∀ n l, T.r ≤ l + n → l ≤ T.r → ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h →
      ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p T.r) h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p l) h' := by
  intro n
  induction n with
  | zero =>
    intro l h1 h2 h hh
    have : l = T.r := by omega
    subst this
    exact ⟨h, hh, rfl⟩
  | succ n ih =>
    intro l h1 h2 h hh
    rcases eq_or_lt_of_le h2 with e | e
    · subst e
      exact ⟨h, hh, rfl⟩
    · obtain ⟨h1', hb1, he1⟩ := ih (l + 1) (by omega) e h hh
      obtain ⟨h2', hb2, he2⟩ := exists_comp_subst_artinSchreierSubst_eq_comp (isAdmissibleSubst_zero_of_isQuotientPolydisc (hQ l h2)) (T.π_lt l).2 (T.aut (l + 1))
        (levelCoords_succ T l) hb1
      exact ⟨h2', hb2, he1.trans he2⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_finiteDimensional_isSeparable_substImage (T : ArtinSchreierTower j P) (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l)) :
    ∃ N : IntermediateField (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      FiniteDimensional (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) N ∧
      Algebra.IsSeparable (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) N ∧
      algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (substImage (T.levelCoords p 0) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ N := by
  set K := FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  set ι := algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K
  set B : Subfield K := Subfield.closure (ι '' (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_polydiscSeries p
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) p
  have hι := IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K
  set S : ℕ → Set K := fun l => ι '' (substImage (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  set x : ℕ → K := fun l => ι (T.levelCoords p l (T.a l))
  obtain ⟨h0, h1, h2⟩ := Desingularization.NilpotentDerivations.SeparableTowers.subset_adjoin_finiteDimensional_isSeparable_of_root_tower (F := B) p (r := T.r) S x
    (fun y hy => ⟨⟨y, Subfield.subset_closure hy⟩, rfl⟩)
    (fun l hl => by
      rintro y ⟨z, hz, rfl⟩
      have hQl := hQ l hl.le
      obtain ⟨h, hh, rfl⟩ := (mem_substImage (isAdmissible_of_isQuotientPolydisc hQl)).1 hz
      obtain ⟨G, hG, he⟩ := exists_comp_eq_sum_mul_pow (isAdmissibleSubst_zero_of_isQuotientPolydisc hQl) (T.π_lt l).2 (T.aut (l + 1)) (levelCoords_succ T l) hh
      have hQ1 := hQ (l + 1) hl
      rw [he, map_sum]
      refine sum_mem fun e _ => ?_
      rw [map_mul, map_pow]
      have hxm : x l ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))
      have hgm : ι (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p (l + 1)) (G e)) ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_left _ ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨G e, hG e, rfl⟩, rfl⟩)
      exact mul_mem hgm (pow_mem hxm _))
    (fun l hl => by
      have hQl := hQ l hl.le
      have hQ1 := hQ (l + 1) hl
      obtain ⟨b, hb, he⟩ := exists_pow_sub_mul_eq_comp (isAdmissibleSubst_zero_of_isQuotientPolydisc hQl) (T.π_lt l).2 (T.aut (l + 1)) (levelCoords_succ T l)
      refine ⟨ι (C (T.π l ^ (p - 1))), ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨C (T.π l ^ (p - 1)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _,
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C _ _).symm⟩, rfl⟩, ι (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p (l + 1)) b), ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨b, hb, rfl⟩, rfl⟩,
        ?_, ?_⟩
      · intro h0
        have h1 : (C (T.π l ^ (p - 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := hι (by rw [h0, map_zero])
        have h2 := congrArg constantCoeff h1
        rw [constantCoeff_C, map_zero] at h2
        exact pow_ne_zero _ (T.π_lt l).1 h2
      · simp only [x]
        rw [← map_pow, ← map_mul, ← map_sub, ← map_sub, he, sub_self, map_zero])
  exact ⟨_, h1, h2, h0⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

end TowerLevelSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ} [Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

lemma hasBoundedCoeffs_of_mem_pullbackImage {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {g : P ≃+* P}
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hy : y ∈ pullbackImage g τ W) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := by
  obtain ⟨f, hf, rfl⟩ := (mem_pullbackImage (isAdmissible_of_isPolydiscAutomorphism h.aut) (isAdmissible_of_isQuotientPolydisc hQ)).1 hy
  exact hasBoundedCoeffs_pullback h.iso (isAdmissible_of_isPolydiscAutomorphism h.aut) (Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp (isAdmissible_of_isQuotientPolydisc hQ) hf)

lemma mem_substImage_levelCoords_zero (T : ArtinSchreierTower j P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : f ∈ substImage (T.levelCoords p 0) := by
  have hv := T.aut 0
  obtain ⟨u, hu, h1, -⟩ := ArtinSchreierTower.exists_inverse_of_isAutFixingOrigin hv
  have hW0 : T.levelCoords p 0 = T.v 0 := rfl
  rw [hW0, mem_substImage (isAdmissible_of_isPolydiscAutomorphism hv.1)]
  refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩
  rw [← ArtinSchreierTower.comp_comp (ArtinSchreierTower.isAdmissibleSubst_of_isAutFixingOrigin hv) hu hf,
    show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.v 0) (u m)) = fun m => X m from funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

theorem substImage_numLevels_le_pullbackImage (hCF : DescendsOfConstantOnFibers k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l))
    (hI : ∀ l ≤ T.r, ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst (T.levelCoords p l) f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst (T.levelCoords p T.r) (β' m))
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a')
    {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) {l : ℕ} (hl : l ≤ T.r) :
    substImage (T.levelCoords p T.r) ≤ pullbackImage g τ (T.levelCoords p l) := by
  have hQr := hQ T.r le_rfl
  have hAWr := isAdmissible_of_isQuotientPolydisc hQr
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [(hβ m).2, subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAWr (hβ m).1
  intro y hy
  obtain ⟨f, hf, rfl⟩ := (mem_substImage hAWr).1 hy
  obtain ⟨σ', -, -, -, hg', -, hinv2⟩ := h.exists_symm hβb
  obtain ⟨t, htb, ht⟩ := exists_pullback_eq_subst_of_fixesByConjugation hCF hP hQr hβ hinj hg'
  have hls := pullback_subst hQr (hI T.r le_rfl) hg'.iso hg'.aut htb ht hf
  have hAt := isAdmissible_of_pullback_eq_subst hQr (hI T.r le_rfl) hg'.iso hg'.aut htb ht
  have hb2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp t (map ((g.symm).symm : P →+* P) f)) :=
    Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAt (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ (norm_symm_apply_of_isometry hg'.iso) hf)
  obtain ⟨h3, hb3, he3⟩ := exists_comp_numLevels_eq_comp T hQ T.r l (by omega) hl _ hb2
  rw [← subst_eq_comp_of_isQuotientPolydisc hQr]
  rw [← hinv2 (subst (T.levelCoords p T.r) f) (by rw [subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp hAWr hf), hls,
    subst_eq_comp_of_isQuotientPolydisc hQr, he3]
  exact (mem_pullbackImage (isAdmissible_of_isPolydiscAutomorphism h.aut) (isAdmissible_of_isQuotientPolydisc (hQ l hl))).2 ⟨h3, hb3, rfl⟩

theorem pullbackImage_le_of_adjoin_eq (hCF : DescendsOfConstantOnFibers k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l))
    (hI : ∀ l ≤ T.r, ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst (T.levelCoords p l) f) = Desingularization.NonarchimedeanAnalysis.supNorm f)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) ∧ β m = subst (T.levelCoords p T.r) (β' m))
    (hinj : ∀ a a' : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β' m)) → a = a')
    {g g' : P ≃+* P} {τ τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : FixesByConjugation β g τ) (h' : FixesByConjugation β g' τ') {l : ℕ}
    (hl : l ≤ T.r)
    (hM : IntermediateField.adjoin (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
        (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (pullbackImage g τ (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
      IntermediateField.adjoin (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
        (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (pullbackImage g' τ' (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) :
    pullbackImage g τ (T.levelCoords p l) ≤ pullbackImage g' τ' (T.levelCoords p l) := by
  have hQr := hQ T.r le_rfl
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [(hβ m).2, subst_eq_comp_of_isQuotientPolydisc hQr]; exact Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup.hasBoundedCoeffs_comp (isAdmissible_of_isQuotientPolydisc hQr) (hβ m).1
  intro s hs
  have hsb := hasBoundedCoeffs_of_mem_pullbackImage (hQ l hl) h hs
  refine mem_pullbackImage_of_mem_closure (IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) (hQ l hl) hβb
    h' hsb ?_
  have h1 : algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) s ∈
      IntermediateField.adjoin (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))))
        (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (pullbackImage g τ (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) :=
    IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
  rw [hM] at h1
  refine (show (IntermediateField.adjoin _ _).toSubfield ≤ _ from ?_) h1
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_le.2 (Set.union_subset ?_ Subfield.subset_closure)
  rintro y ⟨b, rfl⟩
  exact Subfield.closure_mono (Set.image_mono (substImage_numLevels_le_pullbackImage hCF hP T hQ hI hβ hinj h' hl)) b.2

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback
