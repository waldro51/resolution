module

public import Desingularization.LogResolution.OrthonormalFrames.SubstitutionJacobian
public import Desingularization.LogResolution.IsometricExtensions.SeparatingBasisOfPowMem
public import Desingularization.LogResolution.PurelyInseparableApproximation.FrobeniusPowerCoeff
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
public import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder
public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField

@[expose] public section

section CoordinateChange

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {R : Type u} [CommRing R] {n : ℕ}

noncomputable def exponentInl (J : Fin n ⊕ Fin 0 →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => J (Sum.inl m)

lemma mapDomain_inl_exponentInl (J : Fin n ⊕ Fin 0 →₀ ℕ) : Finsupp.mapDomain Sum.inl (exponentInl J) = J := by
  ext x
  rcases x with m | z
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; rfl
  · exact z.elim0

lemma coeff_subst_X_inl (f : MvPowerSeries (Fin n) R) (J : Fin n ⊕ Fin 0 →₀ ℕ) :
    coeff J (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) R)) f) = coeff (exponentInl J) f := by
  conv_lhs => rw [← mapDomain_inl_exponentInl J]
  exact Desingularization.LogResolution.DeckTransformations.FrobeniusSpan.coeff_mapDomain_inl_subst_X_inl f (exponentInl J)

lemma exponentInl_zero : exponentInl (0 : Fin n ⊕ Fin 0 →₀ ℕ) = 0 := by ext; rfl

lemma exponentInl_single (m : Fin n) : exponentInl (Finsupp.single (Sum.inl m : Fin n ⊕ Fin 0) 1) = Finsupp.single m 1 := by
  ext m'; simp [exponentInl, Finsupp.single_apply]

lemma hasSubst_X_inl : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) R)) :=
  hasSubst_of_constantCoeff_zero (fun m => by simp)

end

section
variable {k K Q₀ Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q₀] [IsUltrametricDist Q₀]
  [Algebra k Q₀] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] {p n : ℕ}

theorem exists_coordinateChange_of_isVirtualCoordinates (hV : VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystemBaseChangeAndVolume k p) (hE : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q₀) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (t : Fin n → K) (ht : IsSeparatingBasis k t) (η : K →ₐ[k] Q₀) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η))
    (Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q₀) (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (i : Q₀ →ₐ[k] Q) (hi : IsIsometric i) (g : Q ≃ₐ[k] Q) (hg : IsIsometric g) (hgη : ∀ h, g (i (η h)) = i (η h)) :
    ∃ τ' : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q, (∀ m, CoeffNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0) ∧
      (∀ h, subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) (map (i : Q₀ →+* Q) (Φ h)) =
        subst τ' (map (g : Q →+* Q) (map (i : Q₀ →+* Q) (Φ h)))) ∧
      ‖(Matrix.of fun l m : Fin n => coeff (Finsupp.single (Sum.inl m) 1) (τ' l)).det‖ = 1 := by
  classical
  have hR := Desingularization.LogResolution.FiberSystems.GenericTaylorMap.isRelativePBasis_bot_of_isSeparatingBasis t ht
  have hF0 : IsFiberSystem ⊥ t η Φ := (hV K Q₀ n η Φ hΦ hsm).1 t ht
  obtain ⟨Φ1, hΦ1, hF1⟩ := (hFV K Q₀ n ⊥ t η Φ hE hR hF0 hsm).1 Q i hi
  let Φg : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q := (mapAlgHom (g : Q →ₐ[k] Q)).comp Φ1
  have hΦg : ∀ h, Φg h = map (g : Q →+* Q) (Φ1 h) := fun h => rfl
  have hctr : IsContractingPolydisc ⊥ (i.comp η) Φg := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΦg, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hF1.ctr.const h]
      exact hgη h
    · rw [hΦg, coeff_map]
      exact (hg _).trans_le (hF1.ctr.contr h I)
    · rw [hΦg, hF1.ctr.cst b hb, map_C]
      exact congrArg C (hgη b)
  have hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Φg (t a)) = g (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Φ1 (t a)) := by
    unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
    change _ = (g : Q →+* Q) _
    rw [RingHom.map_det]
    congr 1
  have hFg : IsFiberSystem ⊥ t (i.comp η) Φg :=
    ((hFV K Q n ⊥ t (i.comp η) Φ1 hQ hR hF1
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η i hi hsm)).2.2.1 Φg hctr).2 (by rw [hlin]; exact (hg _).symm.le)
  let Ψ2 : K →ₐ[k] MvPowerSeries (Fin n ⊕ Fin 0) Q :=
    ((substAlgHom (hasSubst_X_inl (R := Q) (n := n))).restrictScalars k).comp Φ1
  have hΨ2 : ∀ h, Ψ2 h = subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) (Φ1 h) :=
    fun h => by simp [Ψ2]
  have hctr2 : IsContractingPolydisc ⊥ ((AlgHom.id k Q).comp (i.comp η)) Ψ2 := by
    rw [AlgHom.id_comp]
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [hΨ2, ← coeff_zero_eq_constantCoeff_apply, coeff_subst_X_inl, exponentInl_zero,
        coeff_zero_eq_constantCoeff_apply]
      exact hF1.ctr.const h
    · rw [hΨ2, coeff_subst_X_inl]; exact hF1.ctr.contr h _
    · rw [hΨ2, hF1.ctr.cst b hb, subst_C]
  obtain ⟨τ', hτ', hτe⟩ := hFg.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin n ⊕ Fin 0) Ψ2 hctr2
  have hτe' : ∀ h, Ψ2 h = subst τ' (Φg h) := fun h => by rw [hτe h]; congr 1
  refine ⟨τ', hτ', fun h => ?_, ?_⟩
  · rw [← hΦ1 h, ← hΨ2, hτe' h]; rfl
  · have hτ1 : ∀ c, HasOrderAtLeast 1 (τ' c) := fun c => hasOrderAtLeast_one_iff.2 (hτ' c).2
    have hmat : (Matrix.of fun a m : Fin n => coeff (Finsupp.single m 1) (Φ1 (t a))) =
        (Matrix.of fun a c : Fin n => coeff (Finsupp.single c 1) (Φg (t a))) *
          Matrix.of fun l m : Fin n => coeff (Finsupp.single (Sum.inl m) 1) (τ' l) := by
      ext a m
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have e1 := coeff_single_one_subst hτ1 (Φg (t a)) (Sum.inl m)
      rw [← hτe', hΨ2, coeff_subst_X_inl, exponentInl_single] at e1
      exact e1
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul] at hdet
    have h1 : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Φ1 (t a)‖ ≠ 0 := norm_ne_zero_iff.2 hF1.et
    have h2 : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Φg (t a)‖ = ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Φ1 (t a)‖ := by
      rw [hlin]; exact hg _
    have h3 := congrArg norm hdet
    rw [norm_mul] at h3
    change ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Φ1 (t a)‖ = ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Φg (t a)‖ * _ at h3
    rw [h2] at h3
    field_simp at h3
    exact h3.symm

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition

end CoordinateChange

section ArtinSchreierTowerAutomorphism

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] {p : ℕ}

lemma norm_symm_apply_of_isIsometric (g : Q ≃ₐ[k] Q) (hg : Desingularization.LogResolution.FiberSystems.IsIsometric g) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

theorem exists_isPolydiscAutomorphism_subst_eq_of_isArtinSchreierTower (hTowerInvFactors : TowerInvariantFactors k p) (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {j r : ℕ} (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hW : Desingularization.LogResolution.FiberSystems.IsArtinSchreierTower p r W) (hWq : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W)
    (hiso : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G → Desingularization.NonarchimedeanAnalysis.supNorm (subst W G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.supNorm G)
    (g : Q ≃ₐ[k] Q) (hg : Desingularization.LogResolution.FiberSystems.IsIsometric g) (σ0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ0 : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin σ0)
    (Rel : (Fin j → Q) → (Fin j → Q) → Prop)
    (hsep : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) ↔ Rel a a'))
    (hconj : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (Rel a a' ↔
      Rel (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m))) (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a' (σ0 m))))) :
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      ∀ i, subst W (σ i) = subst σ0 (map (g : Q →+* Q) (W i)) := by
  classical
  haveI : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hgi : ∀ x, ‖(g : Q →+* Q) x‖ = ‖x‖ := hg
  have hW0 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W m) ∧ constantCoeff (W m) = 0 := hWq.1
  have hWb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (W m) := fun m => ⟨1, (hW0 m).1⟩
  have hWgb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : Q →+* Q) (W m)) :=
    fun m => Desingularization.LogResolution.FiberSystems.DeckSetTranslation.hasBoundedCoeffs_map _ hgi (hWb m)
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ0.1
  set f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun i => subst σ0 (map (g : Q →+* Q) (W i)) with hfdef
  have hf_eq : ∀ i, f i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ0 (map (g : Q →+* Q) (W i)) := fun i => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0.2 _).symm
  have hfb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i) := fun i => by rw [hf_eq]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadm hρ0 hρ1.le (hWgb i)
  have hev : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) =
      g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m))) (W i)) := by
    intro a ha i
    obtain ⟨ρa, ha0, ha1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ ρa) σ0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_left _ _)
    have hm1 : max ρ ρa < 1 := max_lt hρ1 ha1
    rw [hf_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm' (le_max_of_le_left hρ0) hm1 (fun m => (hρa m).trans (le_max_right _ _))
      (hWgb i)]
    have hb : ∀ m, ‖g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m))‖ < 1 := fun m => by
      rw [norm_symm_apply_of_isIsometric g hg]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hadm' (le_max_of_le_left hρ0) hm1.le
        (fun m => (hρa m).trans (le_max_right _ _)) m).trans_lt hm1
    have := Desingularization.LogResolution.FiberSystems.DeckSetTranslation.evalTsum_map (g : Q →+* Q) hgi hb (hWb i)
    simp only [RingHom.coe_coe, AlgEquiv.apply_symm_apply] at this
    exact this
  have hinD : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ0 m)) := by
    intro a ha m
    obtain ⟨ρa, ha0, ha1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
    have hadm' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst (max ρ ρa) σ0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hadm (le_max_left _ _)
    have hm1 : max ρ ρa < 1 := max_lt hρ1 ha1
    rw [norm_symm_apply_of_isIsometric g hg]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hadm' (le_max_of_le_left hρ0) hm1.le
      (fun m => (hρa m).trans (le_max_right _ _)) m).trans_lt hm1
  have hfib : ∀ i a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (W m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (W m)) →
      Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (f i) := by
    intro i a a' ha ha' hw
    have hR := (hconj a a' ha ha').1 ((hsep a a' ha ha').1 hw)
    have hw' := (hsep _ _ (hinD a ha) (hinD a' ha')).2 hR
    rw [hev a ha, hev a' ha', hw' i]
  choose σ hσb hσe using fun i => hTowerInvFactors j Q r W hQ hW (f i) (hfb i) (hfib i)
  have hc0 : ∀ i, constantCoeff (σ i) = 0 := by
    intro i
    have e := congrArg constantCoeff (hσe i)
    rw [Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => (hW0 m).2), hfdef] at e
    simp only at e
    rw [Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz.constantCoeff_subst_of_constantCoeff_eq_zero hσ0.2, constantCoeff_map, (hW0 i).2, map_zero] at e
    exact e.symm
  have hint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (σ i) := by
    intro i I
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (σ i) ≤ 1 := by
      rw [← hiso _ (hσb i), ← hσe i, hf_eq]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadm hρ0 hρ1.le (hWgb i)).trans ?_
      rw [Desingularization.LogResolution.FiberSystems.DeckSetTranslation.supNorm_map _ hgi]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hW0 i).1
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hσb i) I).trans h1
  have hW1 : ∀ m, Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.HasOrderAtLeast 1 (W m) := fun m => Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hW0 m).2
  have hσ01 : ∀ m, Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.HasOrderAtLeast 1 (σ0 m) := fun m => Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hσ0.2 m)
  have hl1 : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => subst W (σ i)) = Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W := jacobianAtOrigin_subst σ W hW1
  have hl2 : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => subst σ0 (map (g : Q →+* Q) (W i))) =
      Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => map (g : Q →+* Q) (W i)) * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ0 := jacobianAtOrigin_subst _ σ0 hσ01
  have hl3 : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun i => map (g : Q →+* Q) (W i)) = g (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W) := by
    unfold Desingularization.LogResolution.FiberSystems.jacobianAtOrigin
    change _ = (g : Q →+* Q) _
    rw [RingHom.map_det]
    congr 1
  have hlσ0 : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ0‖ = 1 := by rw [← constantCoeff_jacobian]; exact hσ0.1.2
  have hlW : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W ≠ 0 := by rw [← constantCoeff_jacobian]; exact hWq.2.1.1
  have heq : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W = g (Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W) * Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ0 := by
    rw [← hl1, ← hl3, ← hl2]
    congr 1
    funext i
    exact (hσe i).symm
  have hn := congrArg norm heq
  rw [norm_mul, norm_mul, hg, hlσ0, mul_one] at hn
  have hlσ : ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin σ‖ = 1 := by
    have hpos : 0 < ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin W‖ := norm_pos_iff.2 hlW
    nlinarith [hn, hpos]
  refine ⟨σ, ⟨fun m => ⟨hint m, by rw [hc0]; simp⟩, by rw [constantCoeff_jacobian]; exact hlσ⟩, hc0, fun i => ?_⟩
  exact (hσe i).symm

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition

end ArtinSchreierTowerAutomorphism

section BaseToAllSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PowerDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {Q : Type u} [NormedField Q]

lemma hasSubst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h : ∀ i, constantCoeff (a i) = 0) :
    HasSubst a :=
  hasSubst_of_constantCoeff_zero h

lemma constantCoeff_subst_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ Q} (h : ∀ i, constantCoeff (a i) = 0)
    {f : MvPowerSeries σ Q} (hf : constantCoeff f = 0) : constantCoeff (subst a f) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero h) h hf

lemma map_subst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {Q' : Type u} [NormedField Q'] (φ : Q →+* Q')
    {a : σ → MvPowerSeries τ Q} (h : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ Q) :
    map φ (subst a f) = subst (fun i => map φ (a i)) (map φ f) :=
  map_subst (hasSubst_of_constantCoeff_eq_zero h) f

lemma constantCoeff_map_eq_zero {σ : Type} {Q' : Type u} [NormedField Q'] (φ : Q →+* Q') {f : MvPowerSeries σ Q}
    (hf : constantCoeff f = 0) : constantCoeff (map φ f) = 0 := by
  rw [constantCoeff_map, hf, map_zero]

lemma map_baseToAll {n j : ℕ} (hj : j ≤ n) {Q' : Type u} [NormedField Q'] (φ : Q →+* Q') (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    map φ (baseToAll hj f) = baseToAll hj (map φ f) := by
  unfold baseToAll
  rw [map_subst_of_constantCoeff_eq_zero φ (fun m => constantCoeff_X _)]
  congr 1
  funext m
  exact map_X _ _

lemma subst_baseToAll {n j : ℕ} (hj : j ≤ n) {Y : Type} (ci : Fin n → MvPowerSeries Y Q)
    (hci : ∀ m, constantCoeff (ci m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    subst ci (baseToAll hj f) = subst (fun m => ci (Fin.castLE hj m)) f := by
  unfold baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero fun m => constantCoeff_X _) (hasSubst_of_constantCoeff_eq_zero hci)]
  congr 1
  funext m
  exact subst_X (hasSubst_of_constantCoeff_eq_zero hci) _

theorem subst_subst_baseToAll_eq_subst {n j : ℕ} (hj : j ≤ n) {Y : Type} (τ : Y → MvPowerSeries Y Q) [Finite Y]
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (cg ci : Fin n → MvPowerSeries Y Q)
    (hcg : ∀ m, constantCoeff (cg m) = 0) (hci : ∀ m, constantCoeff (ci m) = 0)
    (wg wi σ σ0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hwi : ∀ m, constantCoeff (wi m) = 0)
    (hσ0c : ∀ m, constantCoeff (σ0 m) = 0)
    (τ0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτσ : ∀ m, τ0 (Fin.castLE hj m) = baseToAll hj (σ0 m))
    (hAB : ∀ m, subst τ (cg m) = subst ci (τ0 m))
    (hσ : ∀ i, subst wi (σ i) = subst σ0 (wg i)) (i : Fin j) :
    subst τ (subst cg (baseToAll hj (wg i))) = subst (fun i' => subst ci (baseToAll hj (wi i'))) (σ i) := by
  have hcg' : ∀ m, constantCoeff (cg (Fin.castLE hj m)) = 0 := fun m => hcg _
  have hci' : ∀ m, constantCoeff (ci (Fin.castLE hj m)) = 0 := fun m => hci _
  rw [subst_baseToAll hj cg hcg, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hcg') (hasSubst_of_constantCoeff_eq_zero hτ0)]
  have hR : (fun i' => subst ci (baseToAll hj (wi i'))) =
      fun i' => subst (fun m => ci (Fin.castLE hj m)) (wi i') :=
    funext fun i' => subst_baseToAll hj ci hci _
  rw [hR, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hwi) (hasSubst_of_constantCoeff_eq_zero hci'), hσ i,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hσ0c) (hasSubst_of_constantCoeff_eq_zero hci')]
  congr 1
  funext m
  rw [← subst_baseToAll hj ci hci (σ0 m), ← hτσ m, hAB]

lemma subst_sumElim_subst_X_inl {n : ℕ} (τ' : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) Q)
    (hτ' : ∀ m, constantCoeff (τ' m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) :
    subst (Sum.elim τ' fun z => z.elim0) (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) F) =
      subst τ' F := by
  have h0 : ∀ x, constantCoeff ((Sum.elim τ' fun z : Fin 0 => z.elim0) x) = 0 := by
    intro x
    rcases x with m | z
    · exact hτ' m
    · exact z.elim0
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero fun m => constantCoeff_X _) (hasSubst_of_constantCoeff_eq_zero h0)]
  congr 1
  funext m
  rw [subst_X (hasSubst_of_constantCoeff_eq_zero h0)]
  rfl

lemma map_subst_X_inl {n : ℕ} {Q' : Type u} [NormedField Q'] (φ : Q →+* Q') (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) :
    map φ (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q)) F) =
      subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) Q')) (map φ F) := by
  rw [map_subst_of_constantCoeff_eq_zero φ (fun m => constantCoeff_X _)]
  congr 1
  funext m
  exact map_X _ _

end

end Desingularization.LogResolution.DeckTransformations.PowerDecomposition

end BaseToAllSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.PowerDecomposition

lemma PowerDecomposition.map_ringHom_comp {σ : Type} {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (F : MvPowerSeries σ A) : map (g.comp f) F = map g (map f F) := by
  ext I
  simp [coeff_map]

theorem everyAdmissibleLayerActs_of_towerInvariantFactors {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTowerInvFactors : TowerInvariantFactors k p) (hTL : FiberSystems.TowerProperties.{u} p) (hBC : StateBaseChangeExists k p) (hC : StateConjugateTriangular k p)
    (hV : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) : EveryAdmissibleLayerActs k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hF hsj hP hJ _ _ hst E L Y hstY
  refine ⟨fun E' g hg => ?_⟩
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
  haveI : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  set iR : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hiR
  set gR : E'.Q →+* E'.Q := (g : E'.Q →+* E'.Q) with hgR
  have hgη : ∀ h, g (E'.i (L.η h)) = E'.i (L.η h) := fun h => hg.2 _ ⟨h, rfl⟩
  have hgI : FiberSystems.IsIsometric g := hg.1
  obtain ⟨τ', hτ', hτA, hτdet⟩ := exists_coordinateChange_of_isVirtualCoordinates hV hFV E.big E'.big t
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) L.η (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L) Y.Φ Y.vc E'.i E'.iso g hgI hgη
  set τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := Sum.elim τ' fun z => z.elim0 with hτdef
  have hτ0 : ∀ x, constantCoeff (τ x) = 0 := by
    intro x
    rcases x with m | z
    · exact (hτ' m).2
    · exact z.elim0
  have hA : ∀ h, subst τ (map (gR.comp iR) (Y.taylor ⟨L.η h, Y.L_le h⟩)) =
      map iR (Y.taylor ⟨L.η h, Y.L_le h⟩) := by
    intro h
    rw [Y.taylor_pointEmbedding h, map_subst_X_inl, map_subst_X_inl, subst_sumElim_subst_X_inl τ' (fun m => (hτ' m).2),
      PowerDecomposition.map_ringHom_comp]
    exact (hτA h).symm
  obtain ⟨S1, hS1, -⟩ := hBC K E.Q v G L.η hF.vff hF.thick (fun h => (Y.iso h).trans (hv h))
    (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L) n t j Y.S E' E.big
  obtain ⟨τ0, σ0, hτ0a, hσ0a, hτσ, hΦc, -, hRel⟩ := hC K E'.Q (E'.i.comp L.η) (E'.i.comp L.η) n t j hj
    S1 S1 g E'.big (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) rfl hgI hgη
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry L.η E'.i E'.iso (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_pointEmbedding L))
  obtain ⟨r, hr⟩ := hstY.tow
  have hMaxE : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hMaxQ : FiberSystems.IsMaximalValuedField E'.Q := ⟨E'.big.ac, E'.big.sph, E'.big.onto⟩
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E'.Q := fun m => map iR (Y.w m) with hWdef
  have hWt : FiberSystems.IsArtinSchreierTower p r W := ((hTL j E.Q hMaxE r Y.w hr).2.2.2 E'.Q iR E'.iso).1
  obtain ⟨hWq, hWiso, -, -⟩ := hTL j E'.Q hMaxQ r W hWt
  obtain ⟨σ, hσaut, hσc, hσeq⟩ := exists_isPolydiscAutomorphism_subst_eq_of_isArtinSchreierTower hTowerInvFactors E'.big W hWt hWq (fun G hG => (hWiso G hG).2) g hgI σ0
    hσ0a (QuotientRel S1 hj κ) (fun a a' ha ha' => hstY.sepE E' S1 hS1 a a' ha ha')
    (fun a a' ha ha' => hRel κ a a' ha ha')
  have hc0 : ∀ m, constantCoeff (Y.c m) = 0 := fun m => (Y.c_int m).2
  set A : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := fun m => subst τ (map (gR.comp iR) (Y.c m)) with hAdef
  set B : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := fun m => subst (fun m' => map iR (Y.c m')) (τ0 m)
    with hBdef
  have hci0 : ∀ m, constantCoeff (map iR (Y.c m)) = 0 := fun m => constantCoeff_map_eq_zero _ (hc0 m)
  have hcg0 : ∀ m, constantCoeff (map (gR.comp iR) (Y.c m)) = 0 := fun m => constantCoeff_map_eq_zero _ (hc0 m)
  have hAB : A = B := by
    refine eq_of_subst_eq_of_generates (p := p) (fun h : S1.M => map gR (S1.Φ h)) ?_ (fun m => Desingularization.LogResolution.DeckTransformations.PowerDecomposition.constantCoeff_subst_eq_zero hτ0 (hcg0 m))
      (fun m => Desingularization.LogResolution.DeckTransformations.PowerDecomposition.constantCoeff_subst_eq_zero hci0 (hτ0a.2 m)) ?_
    · intro N m
      obtain ⟨r', h', a', -, ha'⟩ := S1.vc.gen N m 2 one_lt_two
      refine ⟨r', h', fun s => g (a' s), fun I hI => ?_⟩
      have e1 : coeff I (∑ s, g (a' s) • map gR (S1.Φ (h' s))) = g (coeff I (∑ s, a' s • S1.Φ (h' s))) := by
        simp [map_sum, coeff_map, smul_eq_mul, map_mul, hgR]
      rw [e1, ha' I hI, coeff_X]
      split_ifs <;> simp
    · intro h
      have hh0 : (h : K) ∈ Y.S.M := hS1.1 ▸ h.2
      let h0 : Y.S.M := ⟨h, hh0⟩
      have hS1h : S1.Φ h = map iR (Y.S.Φ h0) := hS1.2 h0 h rfl
      have hmS : (h : K) ∈ S.M := Y.M_eq ▸ hh0
      let h00 : S.M := ⟨h, hmS⟩
      have hT : Y.taylor ⟨L.η h, Y.L_le h⟩ = subst Y.c (Y.S.Φ h0) := by
        have := Y.taylor_eq_subst_coordChange ⟨L.η h00, pointEmbedding_mem_completedFirstVarsField h00⟩ (Y.L_le h)
        rw [flagTaylor_pointEmbedding_eq_seriesMap hP.ac Y h00 h0 rfl] at this
        exact this
      have hB : subst B (map gR (S1.Φ h)) = map iR (Y.taylor ⟨L.η h, Y.L_le h⟩) := by
        rw [hBdef, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hτ0a.2) (hasSubst_of_constantCoeff_eq_zero hci0), ← hΦc h h rfl, hS1h,
          ← map_subst_of_constantCoeff_eq_zero iR hc0, hT]
      have hA' : subst A (map gR (S1.Φ h)) = map iR (Y.taylor ⟨L.η h, Y.L_le h⟩) := by
        rw [hAdef, hS1h, ← PowerDecomposition.map_ringHom_comp, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hcg0) (hasSubst_of_constantCoeff_eq_zero hτ0),
          ← map_subst_of_constantCoeff_eq_zero _ hc0, ← hT]
        exact hA h
      rw [hA', hB]
  have hst' : ∀ i', Y.st' i' = subst Y.c (baseToAll hj (Y.w i')) := Y.w_eq
  refine ⟨τ, σ, fun m => ?_, ?_, hσaut, hσc, hA, fun i => ?_⟩
  · rcases m with m | z
    · exact hτ' m
    · exact z.elim0
  · have := det_sum_fin_zero_eq τ (fun x => x)
    simp only [hτdef, Sum.elim_inl] at this
    rw [this]
    exact hτdet
  · have hW0 : ∀ m, constantCoeff (W m) = 0 := fun m => (hWq.1 m).2
    simp only [hst']
    rw [map_subst_of_constantCoeff_eq_zero _ hc0, map_baseToAll]
    have hR : (fun i' => map iR (subst Y.c (baseToAll hj (Y.w i')))) =
        fun i' => subst (fun m => map iR (Y.c m)) (baseToAll hj (W i')) := by
      funext i'
      rw [map_subst_of_constantCoeff_eq_zero _ hc0, map_baseToAll]
    rw [hR, PowerDecomposition.map_ringHom_comp]
    exact subst_subst_baseToAll_eq_subst hj τ hτ0 _ _ hcg0 hci0 (fun m => map gR (W m)) W σ σ0 hW0 hσ0a.2 τ0 hτσ
      (fun m => congrFun hAB m) hσeq i

end Desingularization.LogResolution.DeckTransformations
