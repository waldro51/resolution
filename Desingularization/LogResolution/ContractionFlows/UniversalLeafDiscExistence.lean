module

public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTower
public import Desingularization.LogResolution.ContractionFlows.BaseMapBaseChange
public import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
public import Desingularization.LogResolution.ContractionFlows.JacobianOfSubstitution
public import Desingularization.LogResolution.ContractionFlows.UniversalLeaf
public import Desingularization.LogResolution.ContractionFlows.TaylorShiftReparametrization
public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierSymmetry

@[expose] public section

section IsometricLevelMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isIsometric_symm {g : P ≃+* P} (hg : IsIsometric g) : IsIsometric g.symm := fun x => by
  have := hg (g.symm x)
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

lemma map_ringEquiv_symm_map_ringEquiv (g : P ≃+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I
  simp

lemma inOpenUnitPolydisc_apply_of_isIsometric {g : P ≃+* P} (hg : IsIsometric g) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (a l) :=
  fun l => by
    rw [hg]
    exact ha l

lemma exists_isAdmissibleSubst_and_norm_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  obtain ⟨ρ₁, h01, h11, a₁⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ₂, h02, h12, a₂⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  exact ⟨max ρ₁ ρ₂, le_max_of_le_left h01, max_lt h11 h12, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a₁ (le_max_left _ _),
    fun m => (a₂ m).trans (le_max_right _ _)⟩

lemma evalTsum_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (τ m)) f := by
  obtain ⟨ρ, h0, h1, hA, hρ⟩ := exists_isAdmissibleSubst_and_norm_le hτ ha
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hρ hf

theorem evalTsum_eq_of_comp_eq_subst_map {g : P ≃+* P} (hg : IsIsometric g) {τ τ' w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ')
    (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0)
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map (g : P →+* P) (w l)) (τ' m))
    {a₀ a : Fin j → P} (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hτa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m) :
    ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (w l))) (τ' m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) := by
  intro m
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  have hga := inOpenUnitPolydisc_apply_of_isIsometric hg ha₀
  have e1 := evalTsum_comp hτ hga (f := w m) ⟨1, (hw m).1⟩
  simp only [hτa] at e1
  rw [h m] at e1
  rw [← e1, BaseChangeConjugation.evalTsum_subst (fun l => coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg' hw l) hga ⟨1, (hτ'.1 m).1⟩]
  congr 1
  funext l
  exact (DeckSetTranslation.evalTsum_map (g : P →+* P) hg' ha₀ ⟨1, (hw l).1⟩).symm

lemma comp_comp_of_comp_eq_X {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = f := by
  obtain ⟨ρ, h0, h1, a, b, -⟩ := exists_lt_one_isAdmissibleSubst_three hτ hσ hτ
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp b a h0 h1 hf, funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]

lemma comp_map_symm_eq_map_symm_comp_map {g : P ≃+* P} (hg : IsIsometric g) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map (g.symm : P →+* P) (σ m)) f =
      map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (g : P →+* P) f)) := by
  have hgs : IsIsometric (g.symm : P →+* P) := fun x => isIsometric_symm hg x
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  obtain ⟨ρ, h0, h1, a⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  rw [QuotientPolydiscHomogeneity.map_comp _ hgs a h0 h1 (QuotientPolydiscHomogeneity.hasBoundedCoeffs_map _ hg' hf), map_ringEquiv_symm_map_ringEquiv]

theorem exists_preservesLevels_symm {p : ℕ} {T : ArtinSchreierTower j P} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {g : P ≃+* P}
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hK : T.PreservesLevels p β g τ)
    (hW : ∀ i m, CoeffNormLeOne (T.levelCoords p i m) ∧ constantCoeff (T.levelCoords p i m) = 0) :
    ∃ τ₂, T.PreservesLevels p β g.symm τ₂ ∧ ∀ a₀ a : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m) →
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g.symm (a l)) (τ₂ m) = a₀ m := by
  obtain ⟨hg, hτ, hβτ, hlev⟩ := hK
  have hgs : IsIsometric (g.symm : P →+* P) := fun x => isIsometric_symm hg x
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  refine ⟨fun m => map (g.symm : P →+* P) (σ m), ⟨isIsometric_symm hg, QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hgs hσ,
    fun m => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [comp_map_symm_eq_map_symm_comp_map hg hσ (hβ m), ← hβτ m, comp_comp_of_comp_eq_X hτ hσ hστ (hβ m)]
  · obtain ⟨τ', hτ', h⟩ := hlev i hi
    obtain ⟨σ', hσ', hτσ', -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ'
    refine ⟨fun m => map (g.symm : P →+* P) (σ' m), QuotientPolydiscHomogeneity.isPolydiscAutomorphism_map _ hgs hσ', fun m => ?_⟩
    obtain ⟨ρ, h0, h1, aτ, aσ, aτ'⟩ := exists_lt_one_isAdmissibleSubst_three hτ hσ hτ'
    have hWg := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hg' (hW i)
    have hWs := coeffNormLeOne_map_and_constantCoeff_map_eq_zero hgs (hW i)
    have hσ'B : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' m) := ⟨1, (hσ'.1 m).1⟩
    rw [comp_map_symm_eq_map_symm_comp_map hg hσ ⟨1, (hW i m).1⟩, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hWs l).2),
      ← QuotientPolydiscHomogeneity.map_comp _ hgs (isAdmissibleSubst_of_coeffNormLeOne (hW i) h0) h0 h1 hσ'B]
    congr 1
    set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (map (g : P →+* P) (T.levelCoords p i l)) with hV
    have aV : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ V := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp aσ (isAdmissibleSubst_of_coeffNormLeOne hWg h0) h0 h1.le
    have c1 : ∀ l, T.levelCoords p i l = Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (τ' l) := fun l => by
      rw [← comp_comp_of_comp_eq_X hτ hσ hστ ⟨1, (hW i l).1⟩, h l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun l => (hWg l).2),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp aσ (isAdmissibleSubst_of_coeffNormLeOne hWg h0) h0 h1 ⟨1, (hτ'.1 l).1⟩]
    have c2 : T.levelCoords p i = fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp V (τ' l) := funext c1
    conv_rhs => rw [c2]
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp aV aτ' h0 h1 hσ'B, hτσ', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  · intro a₀ a ha₀ ha hτa m
    show Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (g.symm : P →+* P) (a l)) (map (g.symm : P →+* P) (σ m)) = a₀ m
    rw [DeckSetTranslation.evalTsum_map (g.symm : P →+* P) hgs ha ⟨1, (hσ.1 m).1⟩]
    have e : a = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) := funext fun m => (hτa m).symm
    rw [e, ← evalTsum_comp hτ (inOpenUnitPolydisc_apply_of_isIsometric hg ha₀) ⟨1, (hσ.1 m).1⟩, hτσ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    simp

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end IsometricLevelMap

section ConstantMulRescaling

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma hasBoundedCoeffs_map {g : P →+* P} (hg : IsIsometric g) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma comp_eq_map_of_comp_subst_eq_map {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, CoeffNormLeOne (w m) ∧ constantCoeff (w m) = 0) {g : P →+* P}
    (hg : IsIsometric g) (hinj : ∀ f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f' →
      subst (fun l => map g (w l)) f = subst (fun l => map g (w l)) f' → f = f')
    {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) {τ τ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ₁)
    (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (w m) = subst (fun l => map g (w l)) (τ₁ m))
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (subst w (β' m)) = map g (subst w (β' m))) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ₁ (β' m) = map g (β' m) := by
  obtain ⟨ρ, h0, h1', -, a₁, -⟩ := exists_lt_one_isAdmissibleSubst_three hτ hτ₁ hτ
  apply hinj _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp a₁ h0 h1'.le (hβ' m)) (hasBoundedCoeffs_map hg (hβ' m))
  rw [← comp_subst_eq_subst_map_comp hw hg hτ hτ₁ h1 (hβ' m), h2 m, map_subst (fun l => (hw l).2) g]

lemma evalTsum_subst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) : Desingularization.NonarchimedeanAnalysis.evalTsum x (subst G F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m)) F :=
  (mvTaylorShiftSubConst_subst hx hG hF).2

lemma inOpenUnitPolydisc_evalTsum {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m) := fun m => (coeffNormLeOne_mvTaylorShiftSubConst hx (hG m).1).2.2.2 (hG m).2

lemma exists_evalTsum_eq_of_isArtinSchreierTower {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : IsArtinSchreierTower p r w) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m := by
  have h := ((hTL j P hM r w hw).2.2.2 P (RingHom.id P) (fun x => rfl)).2.2 hM.ac z hz
  simp only [map_id, RingHom.id_apply] at h
  have hne : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Set.encard_empty] at h
    have : (p ^ r : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact this (by exact_mod_cast h.symm)
  obtain ⟨a, ha, haz⟩ := hne
  exact ⟨a, ha, haz⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma formalPartialDeriv_C_mul (b : Fin j) (κ : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C κ * f) = C κ * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  ext K; simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C_mul]; ring

lemma jacobian_C_mul (κ : P) (β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => C κ * β' m) = C (κ ^ j) * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β' := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C κ * β' a)) = (C κ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) • Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β' a) := by
    ext a b; simp [formalPartialDeriv_C_mul]
  rw [this, Matrix.det_smul, Fintype.card_fin, map_pow]

lemma evalTsum_jacobian_C_mul_ne_zero {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {κ : P} (hκ : κ ≠ 0) {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (h : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') ≠ 0) : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => C κ * β' m) ≠ 0 := by
  rw [jacobian_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_jacobian β' hβ'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  exact mul_ne_zero (pow_ne_zero _ hκ) h

lemma coeffNormLeOne_C_mul_of_norm_mul_le_one {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Cb : ℝ} (hCb : ∀ m I, ‖coeff I (β' m)‖ ≤ Cb) {κ : P}
    (hκ : ‖κ‖ * Cb ≤ 1) (hκ0 : 0 ≤ Cb) (m : Fin j) : CoeffNormLeOne (C κ * β' m) := fun I => by
  rw [coeff_C_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hCb m I) (norm_nonneg _)).trans hκ

lemma subst_C_mul_eq_constantCoeff_add_X {U : Fin j → PowerSeries P} (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {i : Fin j} {lam κ : P}
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) (m : Fin j) :
    (subst U (C κ * β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (C κ * β' m)) + if m = i then PowerSeries.C (κ * lam) * PowerSeries.X else 0 := by
  rw [subst_mul (hasSubst_of_constantCoeff_eq_zero hU0), subst_C, hline m, map_mul, constantCoeff_C]
  have hC : (C κ : MvPowerSeries Unit P) = PowerSeries.C κ := rfl
  rw [hC]
  split_ifs
  · simp only [map_mul]; ring
  · simp only [map_mul]; ring

lemma comp_C_mul_eq_of_comp_eq_map {g : P →+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {κ : P} (hκ : g κ ≠ 0)
    (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β' m) = map g (β' m)) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C κ * β' m) = C (κ / g κ) * map g (C κ * β' m) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, h m, map_mul, map_C, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hκ]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end ConstantMulRescaling

section UniversalLeafDisc

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma subst_X (f : PowerSeries P) : PowerSeries.subst (PowerSeries.X : PowerSeries P) f = f := by
  show MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X () : MvPowerSeries Unit P)) f = f
  rw [show (fun _ : Unit => (MvPowerSeries.X () : MvPowerSeries Unit P)) = MvPowerSeries.X from
    funext fun _ => rfl, MvPowerSeries.subst_self]
  rfl

lemma isUniversalLeafDisc_X {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) :
    IsUniversalLeafDisc (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) U U PowerSeries.X := by
  refine ⟨hU, coeffNormLeOne_X (), PowerSeries.constantCoeff_X, ⟨1, by simp⟩, by simp, fun m => ?_, ?_⟩
  · rw [subst_X_of_constantCoeff_eq_zero (fun m => (hU m).2) m, subst_X]
  intro Q _ _ i hi σ _ a f ha hf hf0 h
  refine ⟨f, hf, hf0, ?_, fun m => ?_⟩
  · rw [PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hf0)]
  · have hm := h m
    rwa [map_X, subst_X_of_constantCoeff_eq_zero (fun m => (ha m).2) m] at hm

theorem isUniversalLeaf_X {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) :
    IsUniversalLeaf (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) U U PowerSeries.X := by
  refine ⟨hU, coeffNormLeOne_X (), PowerSeries.constantCoeff_X, fun S₀ hS => ?_⟩
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => evalViaTaylorShift S₀ (U l)) := fun l => (coeffNormLeOne_taylorShiftSubConst hS (hU l).1).2.2.2 (hU l).2
  have e1 : (fun m => mvTaylorShiftSubConst (fun l => evalViaTaylorShift S₀ (U l)) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = fun m => X m :=
    funext fun m => (mvTaylorShiftSubConst_X hx m).1
  rw [e1, (taylorShiftSubConst_X hS).1, (taylorShiftSubConst_X hS).2]
  exact isUniversalLeafDisc_X fun m => ⟨(coeffNormLeOne_taylorShiftSubConst hS (hU m).1).1, (coeffNormLeOne_taylorShiftSubConst hS (hU m).1).2.1⟩

theorem isUniversalLeafDisc_of_isUniversalLeaf {F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hF : ∀ m, constantCoeff (F m) = 0) (hU : ∀ m, PowerSeries.constantCoeff (U m) = 0) (h : IsUniversalLeaf F U u A) :
    IsUniversalLeafDisc F U u A := by
  obtain ⟨hu, -, hA0, hG⟩ := h
  have H := hG 0 (by simp)
  have e0 : (fun l => evalViaTaylorShift 0 (u l)) = 0 := funext fun l => by rw [(taylorShiftSubConst_zero _).2, (hu l).2]; rfl
  have e1 : (fun m => mvTaylorShiftSubConst (fun l => evalViaTaylorShift 0 (u l)) (F m)) = F :=
    funext fun m => by rw [e0, mvTaylorShiftSubConst_zero, hF m, map_zero, sub_zero]
  have e2 : (fun m => taylorShiftSubConst (evalViaTaylorShift 0 A) (U m)) = U :=
    funext fun m => by rw [(taylorShiftSubConst_zero _).2, hA0, (taylorShiftSubConst_zero _).1, hU m, map_zero, sub_zero]
  have e3 : (fun m => taylorShiftSubConst 0 (u m)) = u :=
    funext fun m => by rw [(taylorShiftSubConst_zero _).1, (hu m).2, map_zero, sub_zero]
  have e4 : taylorShiftSubConst 0 A = A := by rw [(taylorShiftSubConst_zero _).1, hA0, map_zero, sub_zero]
  rw [e1, e2, e3, e4] at H
  exact H

theorem isUniversalLeafDisc_subst {F v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hv0 : ∀ m, constantCoeff (v m) = 0) (hvI : ∀ m, CoeffNormLeOne (v m)) (hd0 : ∀ m, constantCoeff (d m) = 0)
    (hdI : ∀ m, CoeffNormLeOne (d m)) (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m)
    (hL : IsUniversalLeafDisc F U u A) :
    IsUniversalLeafDisc (fun m => subst v (F m)) U (fun m => subst u (d m)) A := by
  obtain ⟨hu, hAI, hA0, hAu, hA1, hAeq, hAuniv⟩ := hL
  have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hu m).2
  have hu2 : ∀ m, constantCoeff (subst u (d m)) = 0 := fun m => constantCoeff_subst_eq_zero hu0 (hd0 m)
  refine ⟨fun m => ⟨coeffNormLeOne_subst_of_constantCoeff_eq_zero hu0 (fun m => (hu m).1) (hdI m), hu2 m⟩, hAI, hA0, hAu, hA1, fun m => ?_, ?_⟩
  · rw [subst_subst hv0 hu2, ← hAeq m]
    congr 1
    funext n
    rw [← subst_subst hd0 hu0, hdv n, subst_X_of_constantCoeff_eq_zero hu0]
  intro Q _ _ i hi σ _ a f ha hf hf0 hxf
  have ha0 : ∀ m, constantCoeff (a m) = 0 := fun m => (ha m).2
  have hvm0 : ∀ n, constantCoeff (map i (v n)) = 0 := fun n => constantCoeff_map_eq_zero i (hv0 n)
  set a' : Fin j → MvPowerSeries σ Q := fun n => subst a (map i (v n)) with ha'
  have ha'I : ∀ n, CoeffNormLeOne (a' n) ∧ constantCoeff (a' n) = 0 := fun n =>
    ⟨coeffNormLeOne_subst_of_constantCoeff_eq_zero ha0 (fun m => (ha m).1) (coeffNormLeOne_map hi (hvI n)), constantCoeff_subst_eq_zero ha0 (hvm0 n)⟩
  have ha'eq : ∀ m, subst a' (map i (F m)) = PowerSeries.subst f (PowerSeries.map i (U m)) := fun m => by
    rw [← hxf m, map_subst hv0 i, subst_subst hvm0 ha0]
  obtain ⟨θ, hθI, hθ0, hθA, hθu⟩ := hAuniv Q i hi σ a' f ha'I hf hf0 ha'eq
  refine ⟨θ, hθI, hθ0, hθA, fun m => ?_⟩
  have K : subst a' (map i (d m)) = a m := by
    rw [ha', ← subst_subst hvm0 ha0, ← map_subst hv0 i, hvd m, map_X, subst_X_of_constantCoeff_eq_zero ha0]
  have K' : subst a' (map i (d m)) = PowerSeries.subst θ (PowerSeries.map i (subst u (d m))) := by
    rw [show a' = fun s => subst (fun _ : Unit => θ) (map i (u s)) from funext hθu,
      ← subst_subst (fun s => constantCoeff_map_eq_zero i (hu0 s)) (fun _ => hθ0), ← map_subst hu0 i]
    rfl
  rw [← K, K']

lemma taylorShift_zero (g : PowerSeries P) : taylorShift 0 g = g := by
  have h1 : taylorShift 0 g = taylorShiftSubConst 0 g + PowerSeries.C (evalViaTaylorShift 0 g) := by unfold taylorShiftSubConst; ring
  rw [h1, (taylorShiftSubConst_zero g).1, (taylorShiftSubConst_zero g).2, sub_add_cancel]

theorem isUniversalLeaf_subst_artinSchreierLevelMap {p : ℕ} [Fact p.Prime] [CharP P p] {F' v d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a : Fin j} {π : P} (hπ : ‖π‖ < 1)
    (hF' : ∀ m, CoeffNormLeOne (F' m) ∧ constantCoeff (F' m) = 0)
    (hv : ∀ m, CoeffNormLeOne (v m) ∧ constantCoeff (v m) = 0) (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hvd : ∀ m, subst v (d m) = X m) (hdv : ∀ m, subst d (v m) = X m)
    {U u' : Fin j → PowerSeries P} {A' e y : PowerSeries P}
    (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0) (hG : IsUniversalLeaf F' U u' A')
    (he0 : PowerSeries.constantCoeff e = 0) (hy0 : PowerSeries.constantCoeff y = 0)
    (hE : ∀ S₀ : P, ‖S₀‖ < 1 → IsArtinSchreierUniversal p π (taylorShift (PowerSeries.constantCoeff (taylorShift S₀ e)) (subst u' (d a)))
      (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) (taylorShift S₀ y)) :
    IsUniversalLeaf (fun m => subst (artinSchreierLevelMap p v a π) (F' m)) U
      (fun m => if m = a then y else PowerSeries.subst e (subst u' (d m))) (PowerSeries.subst e A') := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hπ' : ‖π‖ ≤ 1 := hπ.le
  have hv0 : ∀ m, constantCoeff (v m) = 0 := fun m => (hv m).2
  have hvI : ∀ m, CoeffNormLeOne (v m) := fun m => (hv m).1
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  have hdI : ∀ m, CoeffNormLeOne (d m) := fun m => (hd m).1
  have hL0 : IsUniversalLeafDisc F' U u' A' := isUniversalLeafDisc_of_isUniversalLeaf (fun m => (hF' m).2) (fun m => (hU m).2) hG
  obtain ⟨hu', hA'I, hA'0, hGS⟩ := hG
  have hu'0 : ∀ m, PowerSeries.constantCoeff (u' m) = 0 := fun m => (hu' m).2
  have hu'I : ∀ m, CoeffNormLeOne (u' m) := fun m => (hu' m).1
  have hE0 : IsArtinSchreierUniversal p π (subst u' (d a)) e y := by
    have h0 := hE 0 (by simp)
    simpa only [taylorShift_zero, he0, map_zero, sub_zero] using h0
  have hO := isLeaf_subst_artinSchreierConj hp F' v d a hπ' U u' A' e y hv0 hvI hd0 hdI hdv hvd hL0 hE0 hy0
  obtain ⟨-, heI, -, -, hyI, hyeq, -⟩ := hE0
  set uu : Fin j → PowerSeries P := fun m => if m = a then y else PowerSeries.subst e (subst u' (d m)) with huu
  obtain ⟨huI, hAI, hA0, -⟩ := hO
  refine ⟨huI, hAI, hA0, fun S₀ hS => ?_⟩
  have hu0 : ∀ m, PowerSeries.constantCoeff (uu m) = 0 := fun m => (huI m).2
  have hut0 : ∀ m, constantCoeff (subst u' (d m)) = 0 := fun m => constantCoeff_subst_eq_zero hu'0 (hd0 m)
  have he0' : ∀ _ : Unit, PowerSeries.constantCoeff e = 0 := fun _ => he0
  have K1 : ∀ n, subst uu (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst (fun _ : Unit => e) (subst u' (d n)) := fun n => by
    rw [subst_artinSchreierSubst hu0]
    split_ifs with h
    · subst h; simp only [huu, if_pos rfl]; exact hyeq
    · simp only [huu, if_neg h]; rfl
  have K2 : ∀ m, subst uu (artinSchreierLevelMap p v a π m) = subst (fun _ : Unit => e) (u' m) := fun m => by
    unfold artinSchreierLevelMap
    rw [subst_subst (constantCoeff_artinSchreier hp a π) hu0, funext K1, ← subst_subst hut0 he0', ← subst_subst hd0 hu'0, hdv m, subst_X_of_constantCoeff_eq_zero hu'0]
  have hT : ‖evalViaTaylorShift S₀ e‖ < 1 := (coeffNormLeOne_taylorShiftSubConst hS heI).2.2.2 he0
  have hx₀D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => evalViaTaylorShift S₀ (uu l)) := fun l => (coeffNormLeOne_taylorShiftSubConst hS (huI l).1).2.2.2 (huI l).2
  have hx₁D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) := fun l => (coeffNormLeOne_taylorShiftSubConst hT (hu'I l)).2.2.2 (hu'0 l)
  have hASg : ∀ n, CoeffNormLeOne (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun n => ⟨coeffNormLeOne_artinSchreier a hπ' n, constantCoeff_artinSchreier hp a π n⟩
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun n =>
    (coeffNormLeOne_mvTaylorShiftSubConst hx₀D (coeffNormLeOne_artinSchreier a hπ' n)).2.2.2 (constantCoeff_artinSchreier hp a π n)
  have hGG : ∀ n, CoeffNormLeOne (artinSchreierLevelMap p v a π n) ∧ constantCoeff (artinSchreierLevelMap p v a π n) = 0 :=
    fun n => ⟨coeffNormLeOne_artinSchreierConj hp hvI a hπ' n, constantCoeff_artinSchreierConj hp hv0 a π n⟩
  have hkey : ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierLevelMap p v a π n) = evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' n) := fun n => by
    rw [← (taylorShiftSubConst_mvSubst hS huI (hGG n).1).2, K2 n]
    exact (taylorShiftSubConst_subst hS heI he0 (hu'I n)).2
  have hzv : ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n) =
      evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' n) := fun n => by
    rw [← hkey n]
    exact ((mvTaylorShiftSubConst_subst hx₀D hASg (hvI n)).2).symm
  have hx₁d : ∀ n, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) (d n) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun n => by
    have h1 := (mvTaylorShiftSubConst_subst hzD hv (hdI n)).2
    simp only [hvd n, (mvTaylorShiftSubConst_X hzD n).2, hzv] at h1
    exact h1.symm
  have hdv'' : ∀ m, subst (fun n => mvTaylorShiftSubConst (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) (d n))
      (mvTaylorShiftSubConst (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v m)) = X m := fun m => by
    have h1 := (mvTaylorShiftSubConst_subst hx₁D hd (hvI m)).1
    simp only [hdv m, hx₁d, (mvTaylorShiftSubConst_X hx₁D m).1] at h1
    exact h1.symm
  have hvd'' : ∀ m, subst (fun n => mvTaylorShiftSubConst (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n))
      (mvTaylorShiftSubConst (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) (d m)) = X m := fun m => by
    have h1 := (mvTaylorShiftSubConst_subst hzD hv (hdI m)).1
    simp only [hvd m, hzv, (mvTaylorShiftSubConst_X hzD m).1] at h1
    exact h1.symm
  have hE1 : IsArtinSchreierUniversal p π (subst (fun l => taylorShiftSubConst (evalViaTaylorShift S₀ e) (u' l)) (mvTaylorShiftSubConst (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) (d a)))
      (taylorShiftSubConst S₀ e) (taylorShiftSubConst S₀ y) := by
    have h3 : IsArtinSchreierUniversal p π (taylorShiftSubConst (evalViaTaylorShift S₀ e) (subst u' (d a))) (taylorShiftSubConst S₀ e) (taylorShiftSubConst S₀ y) := isArtinSchreierUniversal_sub_constantCoeff (hE S₀ hS)
    rwa [(taylorShiftSubConst_mvSubst hT hu' (hdI a)).1] at h3
  have hO1 := isLeaf_subst_artinSchreierConj hp (fun m => mvTaylorShiftSubConst (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) (F' m))
    (fun n => mvTaylorShiftSubConst (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n))
    (fun n => mvTaylorShiftSubConst (fun l => evalViaTaylorShift (evalViaTaylorShift S₀ e) (u' l)) (d n)) a hπ' (fun m => taylorShiftSubConst (evalViaTaylorShift (evalViaTaylorShift S₀ e) A') (U m))
    (fun m => taylorShiftSubConst (evalViaTaylorShift S₀ e) (u' m)) (taylorShiftSubConst (evalViaTaylorShift S₀ e) A') (taylorShiftSubConst S₀ e) (taylorShiftSubConst S₀ y)
    (fun n => (coeffNormLeOne_mvTaylorShiftSubConst hzD (hvI n)).2.1) (fun n => (coeffNormLeOne_mvTaylorShiftSubConst hzD (hvI n)).1)
    (fun n => (coeffNormLeOne_mvTaylorShiftSubConst hx₁D (hdI n)).2.1) (fun n => (coeffNormLeOne_mvTaylorShiftSubConst hx₁D (hdI n)).1) hdv'' hvd''
    (hGS (evalViaTaylorShift S₀ e) hT) hE1 (coeffNormLeOne_taylorShiftSubConst hS hyI).2.1
  have E' : (fun n => mvTaylorShiftSubConst (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierLevelMap p v a π n)) =
      artinSchreierLevelMap p (fun n => mvTaylorShiftSubConst (fun k => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => evalViaTaylorShift S₀ (uu l)) (artinSchreierSubst p a π k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (v n)) a π :=
    funext fun n => by
      show mvTaylorShiftSubConst (fun l => evalViaTaylorShift S₀ (uu l)) (subst (artinSchreierSubst p a π) (v n)) = subst (artinSchreierSubst p a π) _
      rw [(mvTaylorShiftSubConst_subst hx₀D hASg (hvI n)).1]
      simp only [mvTaylorShiftSubConst_artinSchreierSubst hx₀D a hπ']
  convert hO1 using 1
  · funext m
    rw [(mvTaylorShiftSubConst_subst hx₀D hGG (hF' m).1).1, E']
    simp only [hkey]
  · rw [(taylorShiftSubConst_subst hS heI he0 hA'I).2]
  · funext m
    by_cases h : m = a
    · simp only [huu, if_pos h]
    · simp only [huu, if_neg h]
      rw [(taylorShiftSubConst_subst hS heI he0 (coeffNormLeOne_subst_of_constantCoeff_eq_zero hu'0 hu'I (hdI m))).1, (taylorShiftSubConst_mvSubst hT hu' (hdI m)).1]
  · exact (taylorShiftSubConst_subst hS heI he0 hA'I).1

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end UniversalLeafDisc

section ArtinSchreierSplittingRadii

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma exists_norm_coeff_le_of_hasBoundedCoeffs {β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ m I, ‖coeff I (β' m)‖ ≤ Cb := by
  choose C hC using hβ'
  refine ⟨∑ m, max (C m) 0, Finset.sum_nonneg fun m _ => le_max_right _ _, fun m I => ?_⟩
  exact (hC m I).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun m => max (C m) 0) (fun m _ => le_max_right _ _) (Finset.mem_univ m)))

theorem artinSchreierSplitsOn_of_splitsOn_of_preservesLevels {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {i : Fin j} {lam : P} (hlam : lam ≠ 0) {U : Fin j → PowerSeries P}
    (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0)
    {l : ℕ} (hl : l < T.r) {u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hG : IsUniversalLeaf (levelMap p T (l + 1) (T.r - (l + 1))) U u A) {d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0) (hvd : ∀ m, subst (T.v (l + 1)) (d m) = X m)
    (hdv : ∀ m, subst d (T.v (l + 1) m) = X m) {g : P ≃+* P} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hK : T.PreservesLevels p β g τ)
    {T₀ T₀' : P} (h0 : ‖T₀‖ < 1) (h0' : ‖T₀'‖ < 1) {a a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀)
    (hτa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (a₀ l)) (τ m) = a m)
    (hxa : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (T.levelCoords p (l + 1) m) = evalViaTaylorShift T₀ (u m))
    (hxa₀ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (T.levelCoords p (l + 1) m) = evalViaTaylorShift T₀' (u m)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) T₀ r → ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) T₀' r := by
  haveI : IsAlgClosed P := hM.ac
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hg, hτ, hβτ, hlev⟩ := hK
  have hg' : IsIsometric (g : P →+* P) := fun x => hg x
  have hW : ∀ n m, CoeffNormLeOne (T.levelCoords p n m) ∧ constantCoeff (T.levelCoords p n m) = 0 :=
    fun n m => ⟨coeffNormLeOne_levelCoords hp T n m, constantCoeff_levelCoords hp T n m⟩
  have hinj : ∀ n, ∀ f f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f' →
      subst (fun l => map (g : P →+* P) (T.levelCoords p n l)) f =
        subst (fun l => map (g : P →+* P) (T.levelCoords p n l)) f' → f = f' :=
    fun n f f' hf hf' h => eq_of_subst_eq_of_isArtinSchreierTower hTL hM (isArtinSchreierTower_map hTL hM (isArtinSchreierTower_levelCoords T n) g hg') hf hf' h
  obtain ⟨τl, hτl, hl1⟩ := hlev l (by omega)
  obtain ⟨τ1, hτ1, hl2⟩ := hlev (l + 1) (by omega)
  obtain ⟨τr, hτr, hl3⟩ := hlev T.r le_rfl
  have hG1 : ∀ m, CoeffNormLeOne (nextLevelMap p T l m) ∧ constantCoeff (nextLevelMap p T l m) = 0 :=
    fun m => ⟨coeffNormLeOne_nextLevelMap hp T l m, constantCoeff_nextLevelMap hp T l m⟩
  have hFs : ∀ m, CoeffNormLeOne (levelMap p T (l + 1) (T.r - (l + 1)) m) ∧
      constantCoeff (levelMap p T (l + 1) (T.r - (l + 1)) m) = 0 :=
    fun m => ⟨coeffNormLeOne_levelMap hp T _ _ m, constantCoeff_levelMap hp T _ _ m⟩
  have hWr : ∀ m, T.levelCoords p T.r m = subst (T.levelCoords p (l + 1)) (levelMap p T (l + 1) (T.r - (l + 1)) m) := fun m => by
    rw [← levelCoords_add_eq_subst_levelMap hp T]; congr 1; omega
  have c1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τl (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) m) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun n => map (g : P →+* P) (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) n)) (τ1 m) :=
    comp_eq_comp_map_of_conj_subst (hW l) hg' (hinj l) hG1 hτ hτl hτ1 hl1 (fun m => hl2 m)
  have c2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ1 (levelMap p T (l + 1) (T.r - (l + 1)) m) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun n => map (g : P →+* P) (levelMap p T (l + 1) (T.r - (l + 1)) n)) (τr m) :=
    comp_eq_comp_map_of_conj_subst (hW (l + 1)) hg' (hinj (l + 1)) hFs hτ hτ1 hτr hl2 (fun m => by
      rw [← hWr m, hl3 m]; congr 1; funext n; rw [hWr n])
  have c3' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τr (β' m) = map (g : P →+* P) (β' m) :=
    comp_eq_map_of_comp_subst_eq_map (hW T.r) hg' (hinj T.r) hβ' hτ hτr hl3 (fun m => by rw [← hββ m]; exact hβτ m)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_coeff_le_of_hasBoundedCoeffs hβ'
  obtain ⟨κ, hκn⟩ := hM.onto (1 / (Cb + 1)) (by positivity)
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hκn
    have : (0 : ℝ) < 1 / (Cb + 1) := by positivity
    linarith
  have hgκ : g κ ≠ 0 := by intro h; exact hκ0 (g.injective (by rw [h, map_zero]))
  have hκC : ‖κ‖ * Cb ≤ 1 := by
    rw [hκn, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  set B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => C κ * β' m with hB
  have hBI : ∀ m, CoeffNormLeOne (B m) := coeffNormLeOne_C_mul_of_norm_mul_le_one hCb hκC hCb0
  have hν : ‖κ / g κ‖ = 1 := by rw [norm_div, hg, div_self (norm_ne_zero_iff.2 hκ0)]
  have c3 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τr (B m) = C (κ / g κ) * map (g : P →+* P) (B m) := comp_C_mul_eq_of_comp_eq_map hgκ c3'
  have hlineB := subst_C_mul_eq_constantCoeff_add_X (fun m => (hU m).2) (κ := κ) hline
  have hjac : ∀ y : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian B) ≠ 0 := fun y hy => by
    obtain ⟨a'', ha'', hay⟩ := exists_evalTsum_eq_of_isArtinSchreierTower hTL hM (isArtinSchreierTower_levelCoords (p := p) T T.r) hy
    have := evalTsum_jacobian_ne_zero_of_hasConstantNorm (hW T.r) hβ' (by
      rw [show (fun m => subst (T.levelCoords p T.r) (β' m)) = β from funext fun m => (hββ m).symm]
      exact hJ) ha''
    rw [show (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a'' (T.levelCoords p T.r m)) = y from funext hay] at this
    exact evalTsum_jacobian_C_mul_ne_zero hy hκ0 hβ' this
  have hL0 := isUniversalLeafDisc_of_isUniversalLeaf (fun m => (hFs m).2) (fun m => (hU m).2) hG
  have hx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (evalViaTaylorShift T₀' (u l))) (τ1 m) = evalViaTaylorShift T₀ (u m) := fun m => by
    have := evalTsum_eq_of_comp_eq_subst_map hg hτ hτ1 (hW (l + 1)) hl2 ha₀ ha hτa m
    rw [← hxa m, ← this]; congr 1; funext n; rw [hxa₀ n]
  obtain ⟨θ, hθI, hθ0, hθu⟩ := exists_reparam_taylorShiftSubConst_of_symmetry hFs hBI (mul_ne_zero hκ0 hlam) hν hU hlineB
    hL0.2.2.2.2.2.1 hG hg hτ1 hτr c2 c3 hjac h0 h0' hx
  set z : Fin j → P := fun n => Desingularization.NonarchimedeanAnalysis.evalTsum a (T.levelCoords p l n)
  set z' : Fin j → P := fun n => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (T.levelCoords p l n)
  have hzx : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) m) = evalViaTaylorShift T₀ (u m) := fun m => by
    rw [← hxa m, levelCoords_succ, evalTsum_subst ha (hW l) (hG1 m).1]; rfl
  have hzx' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z' (artinSchreierLevelMap p (T.v (l + 1)) (T.a l) (T.π l) m) = evalViaTaylorShift T₀' (u m) := fun m => by
    rw [← hxa₀ m, levelCoords_succ, evalTsum_subst ha₀ (hW l) (hG1 m).1]; rfl
  have hτz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun n => g (z' n)) (τl m) = z m := evalTsum_eq_of_comp_eq_subst_map hg hτ hτl (hW l) hl1 ha₀ ha hτa
  exact artinSchreierSplitsOn_of_symmetry (fun m => ⟨coeffNormLeOne_levelMaps T (l + 1) m, constantCoeff_levelMaps T (l + 1) m⟩) hd hvd hdv (T.π_lt l).2
    (T.π_lt l).1 hG.1 hg hτl hτ1 c1 h0 h0' (inOpenUnitPolydisc_evalTsum ha (hW l)) (inOpenUnitPolydisc_evalTsum ha₀ (hW l)) hzx hzx' hτz
    hθI hθ0 hθu hr0 hr1

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem finite_setOf_artinSchreierSplitsOn_radii {p : ℕ} [Fact p.Prime] [CharP P p] (hTL : TowerProperties.{u} p) (hM : IsMaximalValuedField P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (hFO : T.HasFiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0)
    {l : ℕ} (hl : l < T.r) {u : Fin j → PowerSeries P} {A : PowerSeries P}
    (hG : IsUniversalLeaf (levelMap p T (l + 1) (T.r - (l + 1))) U u A) {d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0) (hvd : ∀ m, subst (T.v (l + 1)) (d m) = X m)
    (hdv : ∀ m, subst d (T.v (l + 1) m) = X m) :
    {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
      R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) e₀ r}}.Finite := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hW : ∀ n m, CoeffNormLeOne (T.levelCoords p n m) ∧ constantCoeff (T.levelCoords p n m) = 0 :=
    fun n m => ⟨coeffNormLeOne_levelCoords hp T n m, constantCoeff_levelCoords hp T n m⟩
  set Rs : P → Set ℝ := fun e₀ => {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p (T.π l) (subst u (d (T.a l))) e₀ r}
    with hRs
  have hx : ∀ e₀ : P, ‖e₀‖ < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => evalViaTaylorShift e₀ (u m) :=
    fun e₀ h m => (coeffNormLeOne_taylorShiftSubConst h (hG.1 m).1).2.2.2 (hG.1 m).2
  have hpt : ∀ e₀ : P, ∃ a : Fin j → P, ‖e₀‖ < 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (T.levelCoords p (l + 1) m) = evalViaTaylorShift e₀ (u m) :=
    fun e₀ => by
      by_cases h : ‖e₀‖ < 1
      · obtain ⟨a, ha, haz⟩ := exists_evalTsum_eq_of_isArtinSchreierTower hTL hM (isArtinSchreierTower_levelCoords (p := p) T (l + 1)) (hx e₀ h)
        exact ⟨a, fun _ => ⟨ha, haz⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
  choose pt hpt using hpt
  set L : Set (Fin j → P) := {a | ∃ e₀ : P, ‖e₀‖ < 1 ∧ pt e₀ = a} with hL
  obtain ⟨S, hSf, hSL, hS⟩ := hFO L (fun a ⟨e₀, he, hae⟩ => hae ▸ (hpt e₀ he).1)
  have key : ∀ e₀ e₀' : P, ‖e₀‖ < 1 → ‖e₀'‖ < 1 → ∀ (g : P ≃+* P) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), T.PreservesLevels p β g τ →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g (pt e₀' l)) (τ m) = pt e₀ m) → Rs e₀ = Rs e₀' := by
    intro e₀ e₀' h h' g τ hK hτa
    obtain ⟨τ₂, hK₂, hinv⟩ := exists_preservesLevels_symm hβ hK hW
    have hτa₂ := hinv (pt e₀') (pt e₀) (hpt e₀' h').1 (hpt e₀ h).1 hτa
    ext r
    simp only [hRs, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r0, r1, hs⟩
      exact ⟨r0, r1, artinSchreierSplitsOn_of_splitsOn_of_preservesLevels hTL hM T hβ' hββ hJ hlam hU hline hl hG hd hvd hdv hK h h' (hpt e₀ h).1
        (hpt e₀' h').1 hτa (hpt e₀ h).2 (hpt e₀' h').2 r0 r1 hs⟩
    · rintro ⟨r0, r1, hs⟩
      exact ⟨r0, r1, artinSchreierSplitsOn_of_splitsOn_of_preservesLevels hTL hM T hβ' hββ hJ hlam hU hline hl hG hd hvd hdv hK₂ h' h (hpt e₀' h').1
        (hpt e₀ h).1 hτa₂ (hpt e₀' h').2 (hpt e₀ h).2 r0 r1 hs⟩
  classical
  let f : (Fin j → P) → Set ℝ := fun s =>
    if h : ∃ e₀ : P, ‖e₀‖ < 1 ∧ pt e₀ = s then Rs (Classical.choose h) else ∅
  refine (hSf.image f).subset ?_
  rintro R ⟨e₀, he₀, rfl⟩
  obtain ⟨a₀, ha₀S, g, τ, hK, hτa⟩ := hS (pt e₀) ⟨e₀, he₀, rfl⟩
  refine ⟨a₀, ha₀S, ?_⟩
  have hex : ∃ e₀' : P, ‖e₀'‖ < 1 ∧ pt e₀' = a₀ := hSL ha₀S
  simp only [f, dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  refine (key e₀ _ he₀ h1 g τ hK ?_).symm
  rw [h2]; exact hτa

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end ArtinSchreierSplittingRadii

section LevelMaps

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma constantCoeff_jacobian (v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian v) = (linearPartMatrix v).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, linearPartMatrix]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma exists_inverse_levelMaps {p : ℕ} (T : ArtinSchreierTower j P) (l : ℕ) : ∃ d : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0) ∧
    (∀ m, subst (T.v l) (d m) = X m) ∧ ∀ m, subst d (T.v l m) = X m := by
  obtain ⟨d, hd, h1, h2, -⟩ := exists_subst_inverse_of_norm_det_eq_one (T.v l) (fun m => ⟨coeffNormLeOne_levelMaps T l m, constantCoeff_levelMaps T l m⟩)
    (by rw [← constantCoeff_jacobian]; exact (T.aut l).1.2)
  exact ⟨d, hd, h2, h1⟩

variable [CompleteSpace P]

theorem exists_isUniversalLeaf_levelMap {k : Type u} [Field k] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] (hA : ExistsArtinSchreierUniversalSolutionEverywhere k p)
    (hTL : TowerProperties.{u} p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (T : ArtinSchreierTower j P)
    {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m)) (hββ : ∀ m, β m = subst (T.levelCoords p T.r) (β' m))
    (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (hFO : T.HasFiniteOrbits p β) {i : Fin j} {lam : P} (hlam : lam ≠ 0)
    {U : Fin j → PowerSeries P} (hU : ∀ m, CoeffNormLeOne (U m) ∧ PowerSeries.constantCoeff (U m) = 0)
    (hline : ∀ m, (subst U (β' m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β' m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0) :
    ∀ n l, l + n = T.r → ∃ u A, IsUniversalLeaf (levelMap p T l n) U u A := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  intro n
  induction n with
  | zero => intro l _; exact ⟨U, PowerSeries.X, isUniversalLeaf_X hU⟩
  | succ n ih =>
    intro l hln
    obtain ⟨u, A, hG⟩ := ih (l + 1) (by omega)
    obtain ⟨d, hd, hvd, hdv⟩ := exists_inverse_levelMaps (p := p) T (l + 1)
    have hk : T.r - (l + 1) = n := by omega
    have hG' : IsUniversalLeaf (levelMap p T (l + 1) (T.r - (l + 1))) U u A := by rw [hk]; exact hG
    have hfin := finite_setOf_artinSchreierSplitsOn_radii hTL hM T hβ' hββ hβ hJ hFO hlam hU hline (by omega) hG' hd hvd hdv
    have hu0 : ∀ m, constantCoeff (u m) = 0 := fun m => (hG.1 m).2
    have hHI : CoeffNormLeOne (subst u (d (T.a l)) : PowerSeries P) := coeffNormLeOne_subst_of_constantCoeff_eq_zero hu0 (fun m => (hG.1 m).1) (hd _).1
    have hH0 : PowerSeries.constantCoeff (subst u (d (T.a l)) : PowerSeries P) = 0 := constantCoeff_subst_eq_zero hu0 (hd _).2
    obtain ⟨e, y, he0, hy0, hE⟩ := hA P hP (T.π l) 0 (subst u (d (T.a l))) (T.π_lt l).1 hHI
      (by rw [hH0, zero_pow hp.ne', mul_zero, sub_zero]) (T.π_lt l).2 (by simp) hfin
    exact ⟨_, _, isUniversalLeaf_subst_artinSchreierLevelMap (T.π_lt l).2 (fun m => ⟨coeffNormLeOne_levelMap hp T n (l + 1) m, constantCoeff_levelMap hp T n (l + 1) m⟩)
      (fun m => ⟨coeffNormLeOne_levelMaps T (l + 1) m, constantCoeff_levelMaps T (l + 1) m⟩) hd hvd hdv hU hG he0 hy0 hE⟩

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end LevelMaps

section UniversalLeafDiscExistence

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsUniversalLeafDisc_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ExistsArtinSchreierUniversalSolutionEverywhere k p) (hTL : TowerProperties.{u} p) : ExistsUniversalLeafDisc k p := by
  intro j P _ _ _ T β β' i lam U hP hlam hββ hJ hFO _ hU hline
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) := fun m => (hββ m).1
  have hββ' : ∀ m, β m = subst (T.levelCoords p T.r) (β' m) := fun m => (hββ m).2
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [hββ' m]
    obtain ⟨C, hC⟩ := hβ' m
    refine ⟨max C 0, fun I => ?_⟩
    have hW0 : ∀ l, constantCoeff (T.levelCoords p T.r l) = 0 := constantCoeff_levelCoords hp T T.r
    exact Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution.norm_coeff_subst_le hW0 (coeffNormLeOne_levelCoords hp T T.r) (le_max_right _ _)
      (fun I => (hC I).trans (le_max_left _ _)) I
  obtain ⟨u, A, hG⟩ := exists_isUniversalLeaf_levelMap hA hTL hP T hβ' hββ' hβ hJ hFO hlam hU hline T.r 0 (by omega)
  have hL := isUniversalLeafDisc_of_isUniversalLeaf (fun m => constantCoeff_levelMap hp T T.r 0 m) (fun m => (hU m).2) hG
  obtain ⟨d, hd, hvd, hdv⟩ := exists_inverse_levelMaps (p := p) T 0
  have hL' := isUniversalLeafDisc_subst (fun m => constantCoeff_levelMaps T 0 m) (fun m => coeffNormLeOne_levelMaps T 0 m) (fun m => (hd m).2)
    (fun m => (hd m).1) hvd hdv hL
  have hW : T.levelCoords p T.r = fun m => subst (T.v 0) (levelMap p T 0 T.r m) := by
    funext m
    have := levelCoords_add_eq_subst_levelMap hp T T.r 0 m
    rw [Nat.zero_add] at this
    exact this
  exact ⟨_, _, hW ▸ hL'⟩

end Desingularization.LogResolution.ArtinSchreierFlows

end UniversalLeafDiscExistence
