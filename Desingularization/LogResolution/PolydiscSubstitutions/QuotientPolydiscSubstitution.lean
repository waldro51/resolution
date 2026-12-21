module

public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits
public import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
public import Desingularization.LogResolution.IsometricExtensions.AdmissibleTupleGroup
public import Desingularization.LogResolution.IsometricExtensions.PullbackOrthonormalBasis

@[expose] public section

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
