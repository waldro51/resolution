module

public import Desingularization.LogResolution.AdditivePolynomials.TaylorEvaluation
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame

@[expose] public section

section DeckGroupCorrespondence

section DeckTaylorExpansion

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra hc; push_neg at hc; exact hI (Finsupp.ext hc)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

lemma det_ne_zero_of_constantCoeff_jacobian_ne_zero {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) ≠ 0) :
    (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0 := by
  have e : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
    simp
  rwa [← e]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma map_castLE_mem_coeffField (m : Fin j) : η (t (Fin.castLE hj m)) ∈ Y.Kj := by
  set h₀ : Y.S₀.M := ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  have honly : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Y.S₀.Φ h₀) := Y.S₀.base ⟨Fin.castLE hj m, m.2⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h₀) := ⟨_, fun I => Y.S₀.vc.contr h₀ I⟩
  set fF : Y.O := ⟨Y.S₀.Φ h₀, (Y.O_eq _).2 hb⟩
  have := boundedEval_mem_coeffField_of_eq_baseToAll Y (fiberCoeff hj (Y.S₀.Φ h₀) 0) fF (baseToAll_fiberCoeff_zero_of_varsSubset hj honly).symm
  rwa [Y.ξ_L h₀ fF rfl] at this

variable (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)

include hSt hT1 in
theorem eq_deckSubstitution (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P)) :
    δ₁ = deckSubstitution hSt hK hδ₀ := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (baseMap Y.S hj m) = baseMap Y.S hj m := by
    intro m
    have hmem : η (t (Fin.castLE hj m)) ∈ U.K' := by rw [← hK]; exact map_castLE_mem_coeffField m
    set xη : U.K' := ⟨_, hmem⟩
    have hTβ : taylorSubfieldHom hSt hK xη = baseMap Y.S hj m := by
      rw [taylorSubfieldHom_apply hSt hK xη ⟨_, Y.Kj_le (map_castLE_mem_coeffField m)⟩ rfl]
      unfold taylorBase baseMap
      rw [hT1 ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl]
    have hres : restrictSubfield h xη = xη := Subtype.ext (by
      rw [coe_restrictSubfield]; exact congrArg Subtype.val (h.fixes_range (t (Fin.castLE hj m))))
    rw [← hTβ, comp_deckSubstitution_taylorSubfieldHom hSt hU hK h hδ₀ hi hd, hres]
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ₁.1
  obtain ⟨ρ2, h02, h12, a2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  obtain ⟨ρ3, h03, h13, a3⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ₁.1
  have a1 := isAdmissibleSubst_deckSubstitution hSt hK hδ₀ hd
  set ρ := max (max (Desingularization.LogResolution.DeckTransformations.displacement δ₀) 0) (max ρ2 ρ3)
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (le_max_of_le_left h02)
  have hρ1 : ρ < 1 := max_lt (max_lt hd (by norm_num)) (max_lt h12 h13)
  have A1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (deckSubstitution hSt hK hδ₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a1 (le_max_left _ _)
  have A2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a2 (le_max_of_le_right (le_max_left _ _))
  have A3 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ₁ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le a3 (le_max_of_le_right (le_max_right _ _))
  have hσd : IsDeckTransformation Y.S hj σ := isDeckTransformation_of_inverse Y.S hj hδ₁ hσ h1 h2
  have hbσ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ m) := fun m => (hσ.1 m).1.hasBoundedCoeffs
  have hb1 : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₁ m) := fun m => (hδ₁.1.1 m).1.hasBoundedCoeffs
  have h00 : ∀ i, ‖(0 : Fin j → P) i‖ ≤ ρ := fun i => by simpa using hρ0
  have hc0 : ∀ m, constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (σ m)) = 0 := by
    intro m
    rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp A1 hρ0 hρ1 h00 (hbσ m)]
    have e : (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (deckSubstitution hSt hK hδ₀ i)) =
        fun i => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) (δ₁ i) := by
      funext i
      rw [evalTsum_zero, evalTsum_zero, h0 i]
      show constantCoeff (X i + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ i)) = _
      rw [map_add, constantCoeff_X, zero_add, constantCoeff_taylorSubfieldHom]
    rw [e, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp A3 hρ0 hρ1 h00 (hbσ m), h1 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; rfl
  have hfix : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (σ i)) (baseMap Y.S hj m) = baseMap Y.S hj m := by
    intro m
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp A1 A2 hρ0 hρ1 (hasBoundedCoeffs_baseMap Y.S hj m), hσd.2.1 m, hβ m]
  have hX := eq_X_of_comp_fixes_of_det_ne_zero hc0 hfix (det_ne_zero_of_constantCoeff_jacobian_ne_zero hjac)
  funext m
  calc δ₁ m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => X i) (δ₁ m) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm
    _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (σ i)) (δ₁ m) := by
        congr 1; funext i; exact (hX i).symm
    _ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ₁ m)) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp A1 A2 hρ0 hρ1 (hb1 m)).symm
    _ = deckSubstitution hSt hK hδ₀ m := by rw [h2 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

include hSt hT1 in
theorem isTaylorExpansionOfDeck_and_displacement_eq (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hK : Y.Kj = U.K')
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) {δ : U.AA ≃+* U.AA} (h : IsAdmissibleAut Y U δ)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hi : IsInducedByDeck Y U δ₀ δ) (hd : Desingularization.LogResolution.DeckTransformations.displacement δ₀ < 1)
    {δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ₁ : IsDeckTransformation Y.S hj δ₁) (h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P)) :
    IsTaylorExpansionOfDeck Y U δ δ₁ ∧ Desingularization.LogResolution.DeckTransformations.displacement δ₁ = displacement U δ := by
  rw [eq_deckSubstitution hSt hT1 hU hK hjac h hδ₀ hi hd hδ₁ h0]
  refine ⟨fun c x x' hc hx hx' => ?_, ?_⟩
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (deckSubstitution hSt hK hδ₀) (taylorBase Y x) = taylorBase Y x'
    rw [← taylorSubfieldHom_apply hSt hK ⟨c, hc⟩ x hx,
      ← taylorSubfieldHom_apply hSt hK (restrictSubfield h ⟨c, hc⟩) x' (by rw [coe_restrictSubfield, hx']), comp_deckSubstitution_taylorSubfieldHom hSt hU hK h hδ₀ hi hd]
  · rw [displacement_eq_displacement_of_isInducedByDeck hU hT hK h hδ₀ hi, Desingularization.LogResolution.DeckTransformations.displacement, Desingularization.LogResolution.DeckTransformations.displacement]
    congr 1; funext m
    show Desingularization.NonarchimedeanAnalysis.supNorm (X m + taylorSubfieldHom hSt hK (deckShiftSubfield hK hδ₀ m) - X m) = _
    rw [add_sub_cancel_left, supNorm_taylorSubfieldHom, norm_deckShiftSubfield]

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end DeckTaylorExpansion

section DeckGroupCorrespondence

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {hj : j ≤ n} {Y : DescentLevel p η t j hj .top} {U : FramedSeriesSetting k p η j}

lemma exists_isAdmissibleAut_isInducedByDeck [CompleteSpace P] (hK : Y.Kj = U.K') (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (hD0 : DeckTransformProperties Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d)
    {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) : ∃ δ, IsAdmissibleAut Y U δ ∧ IsInducedByDeck Y U δ₀ δ := by
  obtain ⟨d, hE⟩ := hex δ₀ hδ₀
  obtain ⟨hd, hd'⟩ := isIsometricOnCombinations_transportEquiv_and_symm hK d hE.2.2
  refine ⟨autOfSubfieldEquiv hK hA d hd hd', isAdmissibleAut_autOfSubfieldEquiv hK hA d hd hd' hδ₀ (hD0.disp δ₀ hδ₀) hE,
    fun y f f' g hf hf' hy => ?_⟩
  have hm : Y.ξ f ∈ Y.Kj := boundedEval_mem_coeffField_of_eq_baseToAll Y g f hf
  rw [autOfSubfieldEquiv_apply_of_eq hK hA d hd hd' y ⟨_, hm⟩ hy]
  exact hE.1 f f' g ⟨_, hm⟩ hf hf' rfl

lemma isDeckTransformation_eq_of_isInducedByDeck (hK : Y.Kj = U.K') {δ : U.AA ≃+* U.AA} {δ₀ δ₀' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) (hδ₀' : IsDeckTransformation Y.S₀ hj δ₀') (hi : IsInducedByDeck Y U δ₀ δ) (hi' : IsInducedByDeck Y U δ₀' δ) :
    δ₀ = δ₀' := by
  funext i
  have e := (apply_coeffCoords_of_isInducedByDeck hK hδ₀ hi i).symm.trans (apply_coeffCoords_of_isInducedByDeck hK hδ₀' hi' i)
  have := congrArg Subtype.val (eq_of_boundedEval_eq Y e)
  exact eq_of_baseToAll_eq hj this

theorem exists_corresponding_deckGroupAction (hU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : FiberSystems.ExistsUniqueTaylorMap.{u} p) [CompleteSpace P] (hK : Y.Kj = U.K')
    (hA : combinationClosure U.K' (rangeSubring η) = U.AA)
    (hSt : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0) (hD0 : DeckTransformProperties Y.S₀ hj) (hD : DeckTransformProperties Y.S hj)
    (hinf : ¬ DeckTransformationsFinite Y.S₀ hj) (hex : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d)
    (hcnt : (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckDisplacementValue Y δ₀ a → SameBlock Y.S hj 0 a ∧ ‖a‖ = Desingularization.LogResolution.DeckTransformations.displacement δ₀) ∧
      ∀ a, SameBlock Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckDisplacementValue Y δ₀ a) :
    ∃ D : DeckGroupAction U, IsDeckCorrespondence Y U D := by
  classical
  have hg := fun δ₀ (hδ₀ : IsDeckTransformation Y.S₀ hj δ₀) => exists_isAdmissibleAut_isInducedByDeck hK hA hD0 hex hδ₀
  let Φ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) → (U.AA ≃+* U.AA) := fun δ₀ =>
    if h : IsDeckTransformation Y.S₀ hj δ₀ then (hg δ₀ h).choose else 1
  have hΦ : ∀ δ₀ (h : IsDeckTransformation Y.S₀ hj δ₀), IsAdmissibleAut Y U (Φ δ₀) ∧ IsInducedByDeck Y U δ₀ (Φ δ₀) := fun δ₀ h => by
    simp only [Φ, dif_pos h]; exact (hg δ₀ h).choose_spec
  let Γ := admissibleAutSubgroup hD0 hK (Y := Y) (U := U)
  have hmem : ∀ δ, δ ∈ Γ ↔ IsAdmissibleAut Y U δ := fun δ => Iff.rfl
  refine ⟨⟨Γ, displacement U, fun δ hδ => ((hmem δ).1 hδ).iso, fun δ hδ => ((hmem δ).1 hδ).fixes_range,
    fun δ hδ => ⟨displacement_nonneg δ, displacement_lt_one ((hmem δ).1 hδ)⟩,
    fun δ hδ y hy => ⟨(((hmem δ).1 hδ).stab y).1 hy, norm_apply_sub_le_displacement_mul hU hT ((hmem δ).1 hδ) y hy⟩,
    fun δ hδ ρ hρ => ⟨fun hle i y hy => ?_, fun hall => ?_⟩, ?_, fun ρ hρ => ?_⟩,
    fun δ hδ => ?_, fun δ₁ hδ₁ => ?_⟩
  · have : y = coordInClosure U i := Subtype.ext hy
    subst this
    exact (le_ciSup (f := fun i => ‖(δ (coordInClosure U i) : P) - U.u i‖) (Finite.bddAbove_range _) i).trans hle
  · exact Real.iSup_le (fun i => hall i (coordInClosure U i) rfl) hρ
  · refine Set.infinite_of_injOn_mapsTo (f := Φ) (s := {δ₀ | IsDeckTransformation Y.S₀ hj δ₀}) ?_ ?_ hinf
    · intro δ₀ h₀ δ₀' h₀' he
      have h1 := (hΦ δ₀ h₀).2
      have h2 := (hΦ δ₀' h₀').2
      rw [he] at h1
      exact isDeckTransformation_eq_of_isInducedByDeck hK h₀ h₀' h1 h2
    · intro δ₀ h₀; exact (hΦ δ₀ h₀).1
  · refine ((hD0.fin ρ hρ).image Φ).subset ?_
    rintro δ ⟨hδ, hle⟩
    have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    refine ⟨δ₀, ⟨hδ₀, ?_⟩, ?_⟩
    · rw [← displacement_eq_displacement_of_isInducedByDeck hU hT hK h hδ₀ hi]; exact hle
    · exact isAdmissibleAut_eq_of_isInducedByDeck hU hT hK hA (hΦ δ₀ hδ₀).1 h hδ₀ (hΦ δ₀ hδ₀).2 hi
  · have h := (hmem δ).1 hδ
    obtain ⟨δ₀, hδ₀, hi⟩ := h.deck
    have hval : IsDeckDisplacementValue Y δ₀ (fun m => (deckShiftSubfield hK hδ₀ m : P)) := fun m f hf => by
      show Y.ξ _ = _; congr 1; exact Subtype.ext hf.symm
    obtain ⟨hsb, -⟩ := hcnt.1 δ₀ _ hδ₀ hval
    obtain ⟨δ₁, ⟨hδ₁, ha⟩, -⟩ := hD.ex 0 _ hsb
    have h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P) := fun m => by
      rw [← evalTsum_zero]; exact (congrFun ha m).symm
    exact ⟨δ₁, hδ₁, isTaylorExpansionOfDeck_and_displacement_eq hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩
  · have hsb := hD.same δ₁ hδ₁ 0 (fun m => by simp)
    obtain ⟨δ₀, hδ₀, hval⟩ := hcnt.2 _ hsb
    obtain ⟨h, hi⟩ := hΦ δ₀ hδ₀
    have h0 : ∀ m, constantCoeff (δ₁ m) = (deckShiftSubfield hK hδ₀ m : P) := fun m => by
      rw [← evalTsum_zero]; exact hval m (ofBoundedBaseSeries Y (hasBoundedCoeffs_sub_X_of_isDeckTransformation hδ₀ m)) rfl
    exact ⟨Φ δ₀, h, isTaylorExpansionOfDeck_and_displacement_eq hSt hT1 hU hT hK hjac h hδ₀ hi (hD0.disp δ₀ hδ₀) hδ₁ h0⟩

end
end Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

end DeckGroupCorrespondence

end DeckGroupCorrespondence

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap

theorem existsDeckGroupActionOfInfinite {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExt : ExistsDeckExtensionToLevelField k p) (hCnt : DeckValuesEqualSameBlock k p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p)
    (hTop : WholeLevelProperties k p) (hSt : TaylorProperties k p .top) (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) : ExistsDeckGroupActionOfInfinite k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hsF heF hkap _ hD0 hD F U hUF hinf
  obtain ⟨hUF⟩ := hUF
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hK : Y.Kj = U.K' :=
    coeffField_eq_of_builtFrom Y U F hUF (hTop K P v G η n t s e' j hj hv hF hs Y hsF heF hkap).1
  have hA : combinationClosure U.K' (rangeSubring η) = U.AA := combinationClosure_eq_adjoinRangeClosure Y U F hUF
  have hS := hSt K P v G η n t s e' j hj hv hF hs Y hsF heF hkap
  have hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj)) ≠ 0 :=
    (hFiberNormHomogeneity K P v G η hF.vff hF.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)).2.1.1
  exact exists_corresponding_deckGroupAction hUU hTay hK hA hS.2.2 hS.1 hjac hD0 hD hinf
    (hExt K P v G η n t s e' j hj hv hF hs Y hsF heF hkap hD0)
    (hCnt K P v G η n t s e' j hj hv hF hs Y hsF heF hkap hD0 hD)

end Desingularization.LogResolution.AnalyticFrames
