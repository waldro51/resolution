module

public import Desingularization.LogResolution.AdditivePolynomials.TaylorSeries
public import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismComp

@[expose] public section

section PolydiscAutomorphismBaseMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) [CompleteSpace P] [CharP P p]

theorem exists_isPolydiscAutomorphism_comp_baseMap_eq (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hT : TaylorExpansionProperties Y) {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀}
    (hδ : IsDeckTransformation Y.S₀ hj δ₀) (hdisp : displacement δ₀ < 1) {d : Y.Kj ≃+* Y.Kj} (hd : IsIsometricExtensionOfDeck Y δ₀ d) {a : Fin j → P}
    (hval : IsDeckDisplacementValue Y δ₀ a) :
    ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (baseMap Y.S hj m) = baseMap Y.S hj m) ∧
      (∀ m, constantCoeff (δ m) = a m) ∧ displacement δ ≤ displacement δ₀ := by
  haveI := charP_subfield p Y.Kj
  set ρ := displacement δ₀ with hρdef
  have hρ0 : 0 ≤ ρ := Real.iSup_nonneg fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have haρ := norm_le_displacement_of_isDeckDisplacementValue Y hδ.1 hval
  let am : Fin j → Y.Kj := fun m => d (Y.uj m) - Y.uj m
  have ham : ∀ m, (am m : P) = a m := fun m => by
    show ((d (Y.uj m) - Y.uj m : Y.Kj) : P) = a m
    rw [Subfield.coe_sub, apply_coeffCoords_of_isIsometricExtensionOfDeck Y hδ.1 hval hd m]; ring
  let δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X m + taylorSeries Y (am m)
  have hTa : ∀ m J, ‖coeff J (taylorSeries Y (am m))‖ ≤ ρ := fun m J =>
    (norm_coeff_taylorSeries_le Y _ J).trans (by rw [ham]; exact haρ m)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m) := fun m I => by
    rw [map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hTa m I).trans hdisp.le))
    rw [coeff_X]; split_ifs <;> simp
  have hc : ∀ m, constantCoeff (δ m) = a m := fun m => by
    simp only [δ, map_add, constantCoeff_X, zero_add, constantCoeff_taylorSeries, ham]
  have hAut : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ := by
    refine ⟨fun m => ⟨hint m, by rw [hc]; exact (haρ m).trans_lt hdisp⟩, ?_⟩
    rw [ContractiveFiniteSums.constantCoeff_jacobian]
    have e : (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)) =
        1 + Matrix.of fun a b => coeff (Finsupp.single b 1) (taylorSeries Y (am a)) := by
      ext a b
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, δ, map_add, coeff_X]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hab]
    rw [e]
    exact norm_det_one_add_eq_one _ fun a b => (hTa a _).trans_lt hdisp
  refine ⟨δ, hAut, fun m => ?_, hc, ?_⟩
  · obtain ⟨hm, hdm⟩ := exists_mem_coeffField_apply_eq_of_isDeckTransformation Y hδ hd m
    set x₀ : Y.Kj := ⟨_, hm⟩
    have hdx₀ : d x₀ = x₀ := Subtype.ext hdm
    let tm : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
    have hb : baseMap Y.S hj m = taylorSeries Y x₀ := by
      unfold baseMap taylorSeries
      rw [hT.taylor_eq_seriesMap tm (Subfield.inclusion Y.Kj_le x₀) rfl]
    have key : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i)) (taylorSeries Y x₀) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x₀) := by
      intro z hz
      set w : Fin j → P := fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i)
      have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := inOpenUnitPolydisc_evalTsum hAut hz
      have hwz : ‖w - z‖ ≤ ρ := by
        refine (pi_norm_le_iff_of_nonneg hρ0).2 fun i => ?_
        have : (w - z) i = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (am i)) := by
          simp only [Pi.sub_apply, w, δ]
          rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) (hasBoundedCoeffs_taylorSeries Y _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; ring
        rw [this]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hz m).le) _ (hasBoundedCoeffs_taylorSeries Y _)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 (hTa i))
      let ψ₁ : Y.Kj →+* P := evalRingHom (taylorSeriesRingHom Y hT) (hasBoundedCoeffs_taylorSeries Y) w hw
      let ψ₂ : Y.Kj →+* P := (evalRingHom (taylorSeriesRingHom Y hT) (hasBoundedCoeffs_taylorSeries Y) z hz).comp d.toRingHom
      have hle : ∀ x, ‖ψ₂ x‖ ≤ ‖x‖ := fun x => by
        show ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x))‖ ≤ ‖(x : P)‖
        refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hz m).le) _ (hasBoundedCoeffs_taylorSeries Y _)).trans ?_
        rw [← norm_apply_of_isIsometricExtensionOfDeck hdisp hd x]
        exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorSeries_le Y _)
      have hclose : ∀ x, ‖ψ₁ x - ψ₂ x‖ ≤ ρ * ‖x‖ := fun x => by
        have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x)‖ ≤ ρ * ‖(x : P)‖ :=
          (norm_evalTsum_sub_le_mul_of_norm_coeff_le (norm_nonneg _) (norm_coeff_taylorSeries_le Y x) hw hz).trans (mul_le_mul_of_nonneg_right hwz (norm_nonneg _))
        have h2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x)) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x)‖ ≤ ρ * ‖(x : P)‖ := by
          have e : Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x)) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x - x)) := by
            have := map_sub (evalRingHom (taylorSeriesRingHom Y hT) (hasBoundedCoeffs_taylorSeries Y) z hz) (d x) x
            exact this.symm
          rw [e]
          refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hz m).le) _ (hasBoundedCoeffs_taylorSeries Y _)).trans
            (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun J => (norm_coeff_taylorSeries_le Y _ J).trans ?_)
          rw [Subfield.coe_sub]; exact hd.2.1 x
        show ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x))‖ ≤ ρ * ‖(x : P)‖
        calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x))‖ =
            ‖(Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x)) + -(Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x)) - Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y x))‖ := by ring_nf
          _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le h1 h2)
      have hag : ∀ m, ψ₁ (Y.uj m) = ψ₂ (Y.uj m) := fun m => by
        show Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y (Y.uj m)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d (Y.uj m)))
        have e : d (Y.uj m) = Y.uj m + am m := by simp [am]
        rw [e, taylorSeries_add Y hT, taylorSeries_coeffCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X,
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)) (hasBoundedCoeffs_taylorSeries Y _),
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        simp only [w, δ]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) (hasBoundedCoeffs_taylorSeries Y _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]; ring
      have := (hUU Y.Kj (Fin j) Y.uj Y.opbj P ψ₂ hle).1 ψ₁ ρ hdisp hclose hag
      have h3 : Desingularization.NonarchimedeanAnalysis.evalTsum w (taylorSeries Y x₀) = Desingularization.NonarchimedeanAnalysis.evalTsum z (taylorSeries Y (d x₀)) := congrArg (fun f : Y.Kj →+* P => f x₀) this
      rw [h3, hdx₀]
    rw [hb]
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSeries Y x₀) := hasBoundedCoeffs_taylorSeries Y x₀
    rw [← sub_eq_zero]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField Y.T.big (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_comp hAut hbd) hbd) fun z hz => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_comp hAut hbd) hbd, evalTsum_comp hAut hz hbd, key z hz, sub_self]
  · refine Real.iSup_le (fun m => ?_) hρ0
    have : δ m - X m = taylorSeries Y (am m) := by simp only [δ]; ring
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 (hTa m)
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end PolydiscAutomorphismBaseMap

section InjectiveDeckDisplacement

section ConjugateDeckTransformation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero.Conjugation
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def conjugate (σ τu δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i)) (τu m)

lemma hasBoundedCoeffs_of_isPolydiscAutomorphism {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A m) := ⟨1, (hA.1 m).1⟩

variable {σ τu δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma isPolydiscAutomorphism_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (conjugate σ τu δ) :=
  isPolydiscAutomorphism_comp (isPolydiscAutomorphism_comp hσ hδ) hτ

lemma comp_comp_of_comp_eq_X (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τu m) = X m) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu g) = g := by
  rw [comp_comp_eq_comp hσ hτ hg]
  simp_rw [h2]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self g

lemma comp_apply_conjugate_eq (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (conjugate σ τu δ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (τu m) := by
  unfold conjugate
  rw [comp_comp_eq_comp hτ (isPolydiscAutomorphism_comp hσ hδ) (hasBoundedCoeffs_of_isPolydiscAutomorphism hτ m)]
  have e : (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i))) = δ := funext fun i => by
    rw [comp_comp_eq_comp hτ hσ (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i)]
    simp_rw [h1]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
  rw [e]

lemma comp_comp_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu g) := by
  rw [comp_comp_eq_comp hτ (isPolydiscAutomorphism_conjugate hσ hτ hδ) hg, comp_comp_eq_comp hδ hτ hg]
  congr 1
  funext m
  exact comp_apply_conjugate_eq hσ hτ h1 hδ m

lemma comp_conjugate_inverse_eq (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (i : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) (σ i) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (δ i) := by
  unfold conjugate
  rw [← comp_comp_eq_comp (isPolydiscAutomorphism_comp hσ hδ) hτ (hasBoundedCoeffs_of_isPolydiscAutomorphism hσ i), h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma eq_comp_comp_conjugate (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu) (h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (σ m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (i : Fin j) :
    δ i = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate σ τu δ) (σ i)) := by
  rw [comp_conjugate_inverse_eq hσ hτ h1 hδ, comp_comp_eq_comp hτ hσ (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i)]
  simp_rw [h1]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _).symm

lemma displacement_nonneg (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : 0 ≤ displacement δ := Real.iSup_nonneg fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

lemma supNorm_sub_X_le_displacement {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (i : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (δ i - X i) ≤ displacement δ := by
  unfold displacement
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove i

theorem displacement_conjugate_le {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu)
    (h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τu m) = X m) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) : displacement (conjugate σ τu δ) ≤ displacement δ := by
  have hA := isPolydiscAutomorphism_conjugate hσ hτ hδ
  refine Real.iSup_le (fun m => ?_) (displacement_nonneg δ)
  have hX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨1, hasIntegralCoeffs_X m⟩
  refine supNorm_le_of_forall_norm_evalTsum_le hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isPolydiscAutomorphism hA m) hX) (displacement_nonneg δ) fun x hx => ?_
  set z : Fin j → P := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (σ l) with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inOpenUnitPolydisc_evalTsum hσ hx
  set y : Fin j → P := fun i => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum hδ hzD
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum x (conjugate σ τu δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (τu m) := by
    unfold conjugate
    rw [evalTsum_comp (isPolydiscAutomorphism_comp hσ hδ) hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hτ m)]
    congr 1
    funext i
    exact evalTsum_comp hσ hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i)
  have e2 : x m = Desingularization.NonarchimedeanAnalysis.evalTsum z (τu m) := by
    rw [← evalTsum_comp hσ hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hτ m), h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (hasBoundedCoeffs_of_isPolydiscAutomorphism hA m) hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, e1, e2]
  refine (norm_evalTsum_sub_le_of_hasIntegralCoeffs (hτ.1 m).1 hyD hzD).trans ?_
  refine (pi_norm_le_iff_of_nonneg (displacement_nonneg δ)).2 fun i => ?_
  have e3 : (y - z) i = Desingularization.NonarchimedeanAnalysis.evalTsum z (δ i - X i) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i) ⟨1, hasIntegralCoeffs_X i⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  rw [e3]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun l => (hzD l).le) _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isPolydiscAutomorphism hδ i) ⟨1, hasIntegralCoeffs_X i⟩)).trans
    (supNorm_sub_X_le_displacement i)

end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero.Conjugation

end ConjugateDeckTransformation

section InjectiveDeckDisplacement

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

namespace Conjugation

lemma tensorNorm_comp_eq {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : TangentModelData p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτu0 : ∀ m, constantCoeff (τu m) = 0)
    (hτc : ∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h))
    {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (h₀ : Fin r → S₀.M) :
    tensorNorm S hj (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) (fun s => (⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ : S.M)) =
      tensorNorm S₀ hj c h₀ := by
  unfold tensorNorm
  have hs := hasSubst_of_constantCoeff_zero hτ0
  have e : ∀ s, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) * S.Φ ⟨(h₀ s : K), by rw [hM]; exact (h₀ s).2⟩ =
      subst τ (baseToAll hj (c s) * S₀.Φ (h₀ s)) := fun s => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτu0, ← subst_baseToAll hj hτ0 hτu0 hτc, hΦ (h₀ s) _ rfl, subst_mul hs]
  rw [Finset.sum_congr rfl fun s _ => e s, ← coe_substAlgHom hs, ← map_sum, coe_substAlgHom hs]
  exact supNorm_subst_of_isPolydiscAutomorphism hτ hτ0
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_baseToAll hj (hc s)) ⟨_, S₀.vc.contr (h₀ s)⟩)

end Conjugation

theorem exists_injective_isDeckTransformation_displacement_le {k : Type u} [Field k] {K Q : Type u} [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [CompleteSpace Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {p n j : ℕ} {ι : K →ₐ[k] Q}
    {t : Fin n → K} (hj : j ≤ n) (S₀ S : TangentModelData p ι t j) (hM : S.M = S₀.M)
    (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτu : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu)
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hτc : ∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m))
    (hΦ : ∀ (h : S₀.M) (h' : S.M), (h' : K) = h → S.Φ h' = subst τ (S₀.Φ h)) :
    ∃ F : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q), ∀ δ, IsDeckTransformation S hj δ →
      IsDeckTransformation S₀ hj (F δ) ∧ displacement (F δ) ≤ displacement δ ∧ ∀ δ', IsDeckTransformation S hj δ' → F δ = F δ' → δ = δ' := by
  obtain ⟨σ, hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτu
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by rw [← constantCoeff_baseToAll hj, ← hτc, hτ0]
  have hb : ∀ m, baseMap S hj m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (baseMap S₀ hj m) := fun m => by
    have e := hΦ ⟨t (Fin.castLE hj m), S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
      ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl
    unfold baseMap
    rw [e, eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (S₀.base ⟨Fin.castLE hj m, m.2⟩), subst_baseToAll hj hτ0 hτu0 hτc, fiberCoeff_baseToAll_zero,
      fiberCoeff_baseToAll_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτu0]
  have hbB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S₀ hj m) := fun m =>
    ⟨_, fun J => by unfold baseMap; rw [coeff_fiberCoeff]; exact S₀.vc.contr _ _⟩
  refine ⟨Conjugation.conjugate σ τu, fun δ hδ => ⟨⟨Conjugation.isPolydiscAutomorphism_conjugate hσ hτu hδ.1, fun m => ?_, fun r c h₀ hc => ?_⟩,
    Conjugation.displacement_conjugate_le hQ hσ hτu h2 hδ.1, fun δ' hδ' hF => funext fun i => ?_⟩⟩
  · have hd := hδ.2.1 m
    rw [hb] at hd
    rw [← Conjugation.comp_comp_of_comp_eq_X hσ hτu h2 (hasBoundedCoeffs_comp (Conjugation.isPolydiscAutomorphism_conjugate hσ hτu hδ.1) (hbB m)),
      Conjugation.comp_comp_conjugate hσ hτu h1 hδ.1 (hbB m), hd, Conjugation.comp_comp_of_comp_eq_X hσ hτu h2 (hbB m)]
  · have hc' : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Conjugation.conjugate σ τu δ) (c s)) := fun s =>
      hasBoundedCoeffs_comp (Conjugation.isPolydiscAutomorphism_conjugate hσ hτu hδ.1) (hc s)
    have hk : (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Conjugation.conjugate σ τu δ) (c s))) = fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τu (c s)) :=
      funext fun s => Conjugation.comp_comp_conjugate hσ hτu h1 hδ.1 (hc s)
    rw [← Conjugation.tensorNorm_comp_eq hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc' h₀, hk,
      hδ.2.2 r _ _ (fun s => hasBoundedCoeffs_comp hτu (hc s)),
      Conjugation.tensorNorm_comp_eq hj S₀ S hM τ τu hτ hτ0 hτu0 hτc hΦ _ hc h₀]
  · rw [Conjugation.eq_comp_comp_conjugate hσ hτu h1 hδ.1 i, hF, ← Conjugation.eq_comp_comp_conjugate hσ hτu h1 hδ'.1 i]

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end InjectiveDeckDisplacement

end InjectiveDeckDisplacement

section TranslatedSubstitutionUniqueness

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

namespace TranslateSubstitution
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem eq_zero_of_evalTsum_eq_constantCoeff {g : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g a)) {v : Fin j → P} (hv : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc v)
    (hfib : ∀ a, Desingularization.NonarchimedeanAnalysis.evalTsum v (g a) = constantCoeff (g a)) (hsmall : ‖v‖ < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g)‖) :
    v = 0 := by
  have hO : ∀ f, f ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_boundedSeries
  let ψ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* P := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom v hv).toRingHom
  have hψ : ContractiveFiniteSums.IsContractive ψ :=
    ⟨fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hv m).le) _ f.2, fun b => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom v hv).commutes b⟩
  have hψX : ∀ l, ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ = v l := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X v l
  set r := ‖v‖ with hr
  set c := ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g)‖ with hc
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc0 : 0 < c := lt_of_le_of_lt hr0 hsmall
  have hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r := fun l => by
    rw [hψX]; exact norm_le_pi_norm v l
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (g a)
  have hLa : ∀ i, ‖(L.mulVec v) i‖ ≤ r ^ 2 := by
    intro i
    have h2 := ContractiveFiniteSums.norm_map_sub_firstOrder_le hO hψ hr0 hX ⟨g i, (hO _).2 ⟨1, hg i⟩⟩
    have e : ψ ⟨g i, (hO _).2 ⟨1, hg i⟩⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum v (g i) := rfl
    simp only [hψX] at h2
    rw [e, hfib i, sub_self, zero_sub, norm_neg] at h2
    have hs : Desingularization.NonarchimedeanAnalysis.supNorm (g i) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hg i)
    refine le_trans ?_ ((h2.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg r))).trans (by rw [mul_one]))
    rfl
  have hdet : ‖L.det‖ = c := by rw [hc, ContractiveFiniteSums.constantCoeff_jacobian]
  have hLle : ∀ a b, ‖L a b‖ ≤ 1 := fun a b => hg a _
  have key : L.det • v = L.adjugate.mulVec (L.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbound : ∀ m, c * ‖v m‖ ≤ r ^ 2 := by
    intro m
    have := congrFun key m
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← hdet, ← norm_mul, this]
    show ‖∑ i, L.adjugate m i * (L.mulVec v) i‖ ≤ _
    refine ContractiveFiniteSums.norm_sum_le_of_forall_le _ _ (sq_nonneg r) fun i _ => ?_
    rw [norm_mul]
    calc _ ≤ 1 * r ^ 2 := mul_le_mul (ContractiveFiniteSums.norm_adjugate_apply_le_one L hLle _ _) (hLa i) (norm_nonneg _) zero_le_one
      _ = r ^ 2 := one_mul _
  have hle : r ≤ r ^ 2 / c :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => (le_div_iff₀ hc0).2 (by linarith [hbound m])
  by_contra hne
  have hrpos : 0 < r := norm_pos_iff.2 hne
  rw [le_div_iff₀ hc0] at hle
  nlinarith

lemma formalPartialDeriv_C (b : Fin j) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have := congrArg (fun F => F b) h; simp at this

lemma jacobian_translateSubst (a : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) = 1 := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have : (Matrix.of fun x y => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a x)) = Matrix.of fun x y => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv y (X x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    ext x y
    simp only [Matrix.of_apply]
    rw [show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a x = C (a x) + X x from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add]
  rw [this]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X
end
end TranslateSubstitution

namespace TranslateSubstitution
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma constantCoeff_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha h0 hf]; congr 1; funext m; simp

theorem eq_of_evalTsum_eq_of_norm_sub_lt {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {B : ℝ} (hB : ∀ m I, ‖coeff I (β m)‖ ≤ B) (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {lam : P} (hlam : ‖lam‖ * B ≤ 1) {y y' : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hy' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y')
    (hsmall : ‖y - y'‖ < ‖lam‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)
    (hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum y' (β m)) : y = y' := by
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => ⟨B, hB m⟩
  have hv : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (y - y') := inOpenUnitPolydisc_sub hy hy'
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hy'
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr
  set g : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a => C lam * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') (β a) with hgdef
  have hg : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g a) := fun a I => by
    rw [hgdef]; simp only
    rw [coeff_C_mul, norm_mul]
    have : ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') (β a))‖ ≤ B := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hy' (hβb a)) I).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst hy' (hβb a)]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((norm_nonneg _).trans (hB a 0)) (hB a)
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans hlam
  have hfib : ∀ a, Desingularization.NonarchimedeanAnalysis.evalTsum (y - y') (g a) = constantCoeff (g a) := fun a => by
    rw [hgdef]; simp only
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hv (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hy' (hβb a)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, map_mul,
      constantCoeff_C, constantCoeff_comp_translateSubst hy' (hβb a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hy' hv (hβb a)]
    congr 1
    rw [← hev a]; congr 1; funext m; simp
  have hjg : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g) = lam ^ j * Desingularization.NonarchimedeanAnalysis.evalTsum y' (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
    rw [ContractiveFiniteSums.constantCoeff_jacobian]
    have hM : (Matrix.of fun a b => coeff (Finsupp.single b 1) (g a)) =
        lam • Matrix.of fun a b => coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') (β a)) := by
      ext a b; simp [hgdef, coeff_C_mul]
    rw [hM, Matrix.det_smul, Fintype.card_fin, ← ContractiveFiniteSums.constantCoeff_jacobian,
      jacobian_comp hadm hβb h0 h1, map_mul, jacobian_translateSubst, map_one, mul_one,
      constantCoeff_comp_translateSubst hy' (hasBoundedCoeffs_jacobian hβb)]
  have hn : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g)‖ = ‖lam‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := by
    rw [hjg, norm_mul, norm_pow, norm_evalTsum_of_hasConstantNorm hjac hy']
  have := eq_zero_of_evalTsum_eq_constantCoeff hg hv hfib (by rw [hn]; exact hsmall)
  exact sub_eq_zero.1 this
end
end TranslateSubstitution

theorem eq_of_comp_eq_self_of_constantCoeff_eq {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {j : ℕ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ')
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m) (hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m) = β m)
    (h0 : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) : δ = δ' := by
  choose Cb hCb using hβ
  set B : ℝ := 1 + ∑ m, |Cb m| with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ m, |Cb m| := Finset.sum_nonneg fun m _ => abs_nonneg _
    linarith
  have hB : ∀ m I, ‖coeff I (β m)‖ ≤ B := fun m I => by
    have h1 : |Cb m| ≤ ∑ m, |Cb m| :=
      Finset.single_le_sum (f := fun m => |Cb m|) (fun m _ => abs_nonneg _) (Finset.mem_univ m)
    linarith [hCb m I, le_abs_self (Cb m)]
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => ⟨B, hB m⟩
  obtain ⟨lam, hlam⟩ := hP.onto (1 / B) (by positivity)
  have hlamB : ‖lam‖ * B ≤ 1 := by rw [hlam, one_div, inv_mul_cancel₀ (by positivity)]
  have hlam0 : 0 < ‖lam‖ := by rw [hlam]; positivity
  set c₀ := ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ with hc₀
  have hc0 : 0 < c₀ := norm_pos_iff.2 hjac.1
  set R := ‖lam‖ ^ j * c₀ with hR
  have hR0 : 0 < R := by positivity
  set ρ := min (R / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨π, hπ⟩ := hP.onto ρ hρ0.le
  have hπ0 : π ≠ 0 := fun h => by rw [h, norm_zero] at hπ; linarith
  have hD0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hpt : ∀ w : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w → ∀ m,
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => π * w i) (δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => π * w i) (δ' m) := by
    intro w hw
    set z : Fin j → P := fun i => π * w i with hz
    have hzle : ∀ i, ‖z i‖ ≤ ρ := fun i => by
      rw [hz]; simp only; rw [norm_mul, hπ]
      exact (mul_le_of_le_one_right hρ0.le (hw i).le)
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun i => lt_of_le_of_lt (hzle i) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have hzn : ‖z‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 hzle
    set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ m) with hy
    set y' : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ' m) with hy'
    have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum hδ hzD
    have hyD' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y' := inOpenUnitPolydisc_evalTsum hδ' hzD
    have hclose : ‖y - y'‖ < R := by
      refine lt_of_le_of_lt (b := ρ) ?_ (lt_of_le_of_lt (min_le_left (R / 2) (1 / 2)) (half_lt_self hR0))
      refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun m => ?_
      have e : (y - y') m = (Desingularization.NonarchimedeanAnalysis.evalTsum z (δ m) - Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)) - (Desingularization.NonarchimedeanAnalysis.evalTsum z (δ' m) - Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ' m)) := by
        rw [evalTsum_zero, evalTsum_zero, h0 m]; simp [hy, hy']
      rw [e]
      have l1 := norm_evalTsum_sub_le_of_hasIntegralCoeffs (hδ.1 m).1 hzD hD0
      have l2 := norm_evalTsum_sub_le_of_hasIntegralCoeffs (hδ'.1 m).1 hzD hD0
      rw [sub_zero] at l1 l2
      exact (norm_sub_le_max _ _).trans (max_le (l1.trans hzn) (l2.trans hzn))
    have hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum y' (β m) := fun m => by
      rw [hy, hy', ← evalTsum_comp hδ hzD (hβb m), ← evalTsum_comp hδ' hzD (hβb m), hb m, hb' m]
    have := TranslateSubstitution.eq_of_evalTsum_eq_of_norm_sub_lt hB hjac hlamB hyD hyD' hclose hev
    intro m
    exact congrFun this m
  funext m
  set f := δ m - δ' m with hf
  have hfi : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f := hasIntegralCoeffs_sub (hδ.1 m).1 (hδ'.1 m).1
  let s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I f * π ^ I.degree
  have hsc : ∀ I, coeff I s = coeff I f * π ^ I.degree := fun I => rfl
  have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s := ⟨1, fun I => by
    rw [hsc, norm_mul, norm_pow, hπ]
    exact mul_le_one₀ (hfi I) (pow_nonneg hρ0.le _)
      (pow_le_one₀ hρ0.le ((min_le_right _ _).trans (by norm_num)))⟩
  have hs0 : s = 0 := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP hsb fun w hw => ?_
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => π * w i) := fun i => by
      rw [norm_mul, hπ]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hρ0.le (hw i).le)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have e : Desingularization.NonarchimedeanAnalysis.evalTsum w s = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => π * w i) f := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]; congr 1; funext I; rw [hsc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_const_mul]; ring
    rw [e, hf, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD ⟨1, (hδ.1 m).1⟩ ⟨1, (hδ'.1 m).1⟩, hpt w hw m, sub_self]
  have hf0 : f = 0 := by
    ext I
    have := congrArg (coeff I) hs0
    rw [hsc, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hπ0)
  exact sub_eq_zero.1 hf0

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end TranslatedSubstitutionUniqueness

section IsometricBaseChange

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

theorem exists_baseChange_of_isometry {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    [NormedField Q] [Algebra k Q] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (S : TangentModelData p ι t j)
    (e : P →ₐ[k] Q) (he : ∀ x, ‖e x‖ = ‖x‖) (ι' : K →ₐ[k] Q) (hι : ∀ g, ι' g = e (ι g)) :
    ∃ S' : TangentModelData p ι' t j, S'.M = S.M ∧
      ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map (e : P →+* Q) (S.Φ h) := by
  classical
  let Φ' : S.M →ₐ[k] MvPowerSeries (Fin n) Q := (MvPowerSeries.mapAlgHom (σ := Fin n) e).comp S.Φ
  have hΦ' : ∀ h, Φ' h = map (e : P →+* Q) (S.Φ h) := fun h => rfl
  refine ⟨TangentModelData.mk S.M S.a S.pow_mem S.base_mem Φ' ?_ ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [hΦ', constantCoeff_map, S.vc.const h]
      simp [hι]
    · intro h I
      rw [hΦ', coeff_map]
      have h1 := S.vc.contr h I
      simp only [AlgHom.comp_apply] at h1 ⊢
      rw [hι]
      simpa [he] using h1
    · intro N m c hc
      obtain ⟨r, h, a, ha, hI⟩ := S.vc.gen N m c hc
      refine ⟨r, h, fun s => e (a s), ?_, ?_⟩
      · intro s
        have := ha s
        simp only [AlgHom.comp_apply] at this ⊢
        rw [hι, he, he]
        exact this
      · intro I hI'
        have key : (∑ s, e (a s) • Φ' (h s)) = map (e : P →+* Q) (∑ s, a s • S.Φ (h s)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hΦ', smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
          rfl
        rw [key, coeff_map, hI I hI', ← map_X (f := (e : P →+* Q)), coeff_map]
  · intro m I hI
    refine S.base m I ?_
    intro h0
    apply hI
    show coeff I (map (e : P →+* Q) (S.Φ ⟨t m.1, S.base_mem m⟩)) = 0
    rw [coeff_map, h0, map_zero]
  · intro h h' hh
    have : h' = h := Subtype.ext hh
    subst this
    rfl

theorem exists_isometric_embedding_baseField {k : Type u} [Field k] (hBE : FiberSystems.ExistsBigIsometricExtension.{u} k) (hUE : FiberSystems.IsometryExtends.{u})
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] {p : ℕ}
    {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) :
    ∃ (E : BigIsometricExtension k P) (i₀' : Y.P₀ →ₐ[k] E.Q), (∀ x, ‖i₀' x‖ = ‖x‖) ∧ ∀ g : K, i₀' (Y.ι₀ g) = E.i (η g) := by
  classical
  have hi₀ : ∀ x, ‖Y.i₀ x‖ = ‖x‖ := by
    intro x
    rw [← Y.ξ_C x, Y.ξ_iso]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C x
  obtain ⟨Q, _, _, _, i, hbig, hiso, hcard⟩ :=
    hBE P (fun c hc => Y.T.big.triv c hc) (max (Cardinal.mk K) Cardinal.aleph0)
  let f : K →ₐ[k] Q := (i.comp Y.i₀).comp Y.ι₀
  let e : K ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  let F : Subfield Q := f.fieldRange.toSubfield
  let σ : F →+* Q := (i.comp η).toRingHom.comp (e.symm : f.fieldRange →+* K)
  have hσf : ∀ g : K, ∀ x : F, (x : Q) = f g → σ x = i (η g) := by
    intro g x hx
    have : e.symm x = g := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext hx
    show i (η (e.symm x)) = i (η g)
    rw [this]
  have hσ : ∀ x : F, ‖σ x‖ = ‖(x : Q)‖ := by
    intro x
    obtain ⟨g, hg⟩ : ∃ g, e g = x := ⟨e.symm x, e.apply_symm_apply x⟩
    have hx : (x : Q) = f g := by rw [← hg]; rfl
    rw [hσf g x hx, hx, hiso]
    show ‖η g‖ = ‖i (Y.i₀ (Y.ι₀ g))‖
    rw [hiso, hi₀, Y.iso₀]
  have hFc : Cardinal.mk F < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) :=
    lt_of_le_of_lt (le_trans (le_of_eq (Cardinal.mk_congr e.toEquiv).symm) (le_max_left _ _)) hcard
  have hac : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) := lt_of_le_of_lt (le_max_right _ _) hcard
  obtain ⟨G, hGiso, hG⟩ := hUE Q ⟨hbig.ac, hbig.sph, hbig.onto⟩ F σ hσ (Or.inl ⟨hac, hFc⟩)
  have hGk : ∀ c : k, G (algebraMap k Q c) = algebraMap k Q c := by
    intro c
    have hmem : algebraMap k Q c ∈ F := ⟨algebraMap k K c, by simp [f]⟩
    have := hG ⟨algebraMap k Q c, hmem⟩
    simp only at this
    rw [this, hσf (algebraMap k K c) ⟨_, hmem⟩ (by simp [f])]
    simp
  let Ga : Q ≃ₐ[k] Q := AlgEquiv.ofRingEquiv (f := G) hGk
  refine ⟨⟨Q, hbig, i, hiso⟩, (Ga.toAlgHom.comp (i.comp Y.i₀)), ?_, ?_⟩
  · intro x
    show ‖G (i (Y.i₀ x))‖ = ‖x‖
    rw [hGiso, hiso, hi₀]
  · intro g
    show G (i (Y.i₀ (Y.ι₀ g))) = i (η g)
    have hmem : i (Y.i₀ (Y.ι₀ g)) ∈ F := ⟨g, rfl⟩
    rw [show G (i (Y.i₀ (Y.ι₀ g))) = G ((⟨_, hmem⟩ : F) : Q) from rfl, hG]
    exact hσf g _ rfl

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end IsometricBaseChange

section IsometryTransport

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {p n j : ℕ}
  {t : Fin n → K} (hj : j ≤ n)

lemma baseMap_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : TangentModelData p ι₁ t j) (S₂ : TangentModelData p ι₂ t j)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) (m : Fin j) :
    baseMap S₁ hj m = baseMap S₂ hj m := by
  unfold baseMap
  rw [hΦ _ ⟨t (Fin.castLE hj m), S₂.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl]

lemma tensorNorm_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : TangentModelData p ι₁ t j) (S₂ : TangentModelData p ι₂ t j) (hM : S₁.M = S₂.M)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (h : Fin r → S₂.M) : tensorNorm S₂ hj c h = tensorNorm S₁ hj c (fun s => ⟨h s, by rw [hM]; exact (h s).2⟩) := by
  unfold tensorNorm
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hΦ _ _ rfl]

theorem isDeckTransformation_congr {ι₁ ι₂ : K →ₐ[k] Q} (S₁ : TangentModelData p ι₁ t j) (S₂ : TangentModelData p ι₂ t j) (hM : S₁.M = S₂.M)
    (hΦ : ∀ (h₁ : S₁.M) (h₂ : S₂.M), (h₁ : K) = h₂ → S₁.Φ h₁ = S₂.Φ h₂) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    IsDeckTransformation S₁ hj δ → IsDeckTransformation S₂ hj δ := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [← baseMap_congr hj S₁ S₂ hΦ m]
    exact h2 m
  · rw [tensorNorm_congr hj S₁ S₂ hM hΦ, tensorNorm_congr hj S₁ S₂ hM hΦ]
    exact h3 r c _ hc
end

section
variable {P Q : Type u} [NormedField P] [NormedField Q] {j : ℕ}

lemma displacement_map_of_isometry (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    displacement (fun m => map i (δ m)) = displacement δ := by
  unfold displacement
  congr 1
  funext m
  rw [show map i (δ m) - X m = map i (δ m - X m) by rw [map_sub, map_X], supNorm_map i hi]

lemma map_injective (i : P →+* Q) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : map i f = map i g) : f = g := by
  ext I
  have := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at this
  exact i.injective this
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end IsometryTransport

section DisplacementValue

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

open Classical in
noncomputable def displacementValue (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : Fin j → P := fun m =>
  if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (δ₀ m - X m)) then Y.ξ ⟨_, (Y.O_eq _).2 h⟩ else 0

lemma isDeckDisplacementValue_displacementValue {δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) : IsDeckDisplacementValue Y δ₀ (displacementValue Y δ₀) := by
  intro m f hf
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (δ₀ m - X m)) := hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m)
  simp only [displacementValue, dif_pos hb]
  congr 1; exact Subtype.ext hf.symm

lemma eq_of_displacementValue_eq {δ₀ δ₀' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀')
    (h : displacementValue Y δ₀ = displacementValue Y δ₀') : δ₀ = δ₀' := by
  funext m
  have hb := hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ m)
  have hb' := hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_sub_X_of_isPolydiscAutomorphism hδ' m)
  have h1 := congrFun h m
  simp only [displacementValue, dif_pos hb, dif_pos hb'] at h1
  have h2 : ‖Y.ξ (⟨_, (Y.O_eq _).2 hb⟩ - ⟨_, (Y.O_eq _).2 hb'⟩)‖ = 0 := by
    rw [map_sub, h1, sub_self, norm_zero]
  rw [Y.ξ_iso] at h2
  have h3 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb hb') h2
  have h4 : baseToAll hj (δ₀ m - X m) = baseToAll hj (δ₀' m - X m) := sub_eq_zero.1 h3
  have h5 := congrArg (fun F => fiberCoeff hj F 0) h4
  simp only [fiberCoeff_baseToAll_zero] at h5
  exact sub_left_injective h5

variable [CompleteSpace P] [CharP P p]

theorem exists_isDeckTransformation_isDeckDisplacementValue (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension.{u} k) (hT : TaylorExpansionProperties Y)
    (hFiberPreserving : IsometriesPermuteFibers Y.S hj) (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap Y.S hj))) (hbb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap Y.S hj m))
    (hDE : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d)
    (hTC : ∀ (E : BigIsometricExtension k P) (S₀' S' : TangentModelData p (E.i.comp η) t j), S'.M = S₀'.M →
      ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
        (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) ∧
        ∀ (h : S₀'.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = subst τ (S₀'.Φ h))
    (hS₀ : DeckTransformProperties Y.S₀ hj) (hS : DeckTransformProperties Y.S hj) (a : Fin j → P) (ha : SameBlock Y.S hj 0 a) :
    ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckDisplacementValue Y δ₀ a := by
  classical
  have hR : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ δ, IsDeckTransformation Y.S hj δ ∧ displacementValue Y δ₀ = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)) ∧
      displacement δ ≤ displacement δ₀ := by
    intro δ₀ hδ₀
    obtain ⟨d, hd⟩ := hDE δ₀ hδ₀
    have hdisp := hS₀.disp δ₀ hδ₀
    have hval := isDeckDisplacementValue_displacementValue Y hδ₀.1
    have hsb := sameBlock_zero_of_displacement_lt_one Y hUU hUE hT hFiberPreserving hδ₀ hdisp hd hval
    obtain ⟨δ, ⟨hδ, hδv⟩, _⟩ := hS.ex 0 _ hsb
    obtain ⟨δ', hδ'A, hδ'b, hδ'c, hδ'd⟩ := exists_isPolydiscAutomorphism_comp_baseMap_eq Y hUU hT hδ₀ hdisp hd hval
    have he : δ = δ' := eq_of_comp_eq_self_of_constantCoeff_eq Y.T.big hbb hjac hδ.1 hδ'A hδ.2.1 hδ'b (fun m => by
      rw [hδ'c, ← evalTsum_zero]; exact (congrFun hδv m).symm)
    exact ⟨δ, hδ, hδv, he ▸ hδ'd⟩
  let R : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun δ₀ =>
    if h : IsDeckTransformation Y.S₀ hj δ₀ then Classical.choose (hR δ₀ h) else 0
  have hRs : ∀ δ₀ (h : IsDeckTransformation Y.S₀ hj δ₀), IsDeckTransformation Y.S hj (R δ₀) ∧
      displacementValue Y δ₀ = (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (R δ₀ m)) ∧ displacement (R δ₀) ≤ displacement δ₀ := fun δ₀ h => by
    simp only [R, dif_pos h]; exact Classical.choose_spec (hR δ₀ h)
  obtain ⟨E, i₀', hiso, hpt⟩ := exists_isometric_embedding_baseField hBE hUE Y
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  let E₀ : BigIsometricExtension k Y.P₀ := { Q := E.Q, big := E.big, i := i₀', iso := hiso }
  obtain ⟨S', hS'M, hS'Φ⟩ := exists_baseChange_of_isometry Y.S E.i E.iso (E.i.comp η) (fun g => rfl)
  obtain ⟨S₀'', h''M, h''Φ⟩ := exists_baseChange_of_isometry Y.S₀ i₀' hiso (E₀.i.comp Y.ι₀) (fun g => rfl)
  obtain ⟨S₀', h'M, h'Φ⟩ := exists_baseChange_of_isometry Y.S₀ i₀' hiso (E.i.comp η) (fun g => (hpt g).symm)
  have hBC : Desingularization.LogResolution.DeckTransformations.IsBaseChange Y.S E S' := ⟨hS'M, hS'Φ⟩
  have hBC₀ : Desingularization.LogResolution.DeckTransformations.IsBaseChange Y.S₀ E₀ S₀'' := ⟨h''M, h''Φ⟩
  have hM : S'.M = S₀'.M := by rw [hS'M, h'M, Y.M_eq]
  obtain ⟨τ, τu, hτ, hτu, hτ0, hτc, hτΦ⟩ := hTC E S₀' S' hM
  obtain ⟨F, hF⟩ := exists_injective_isDeckTransformation_displacement_le E.big hj S₀' S' hM τ τu hτ hτu hτ0 hτc hτΦ
  have hcg : ∀ δ, IsDeckTransformation S₀' hj δ → IsDeckTransformation S₀'' hj δ := isDeckTransformation_congr hj S₀' S₀'' (h'M.trans h''M.symm)
    (fun h₁ h₂ e => by
      rw [h'Φ ⟨h₁, by rw [← h'M]; exact h₁.2⟩ h₁ rfl, h''Φ ⟨h₂, by rw [← h''M]; exact h₂.2⟩ h₂ rfl]
      congr 2; exact Subtype.ext e)
  have hchain : ∀ δ, IsDeckTransformation Y.S hj δ → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧
      (fun m => map (i₀' : Y.P₀ →+* E.Q) (δ₀ m)) = F (fun m => map (E.i : P →+* E.Q) (δ m)) := by
    intro δ hδ
    have hδ' : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ m)) :=
      ((hS.bc E S' hBC).1 _).2 ⟨δ, hδ, rfl⟩
    obtain ⟨δ₀, hδ₀, he⟩ := ((hS₀.bc E₀ S₀'' hBC₀).1 _).1 (hcg _ (hF _ hδ').1)
    exact ⟨δ₀, hδ₀, he.symm⟩
  let Ψ : (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) := fun δ =>
    if h : IsDeckTransformation Y.S hj δ then Classical.choose (hchain δ h) else 0
  have hΨs : ∀ δ (h : IsDeckTransformation Y.S hj δ), IsDeckTransformation Y.S₀ hj (Ψ δ) ∧
      (fun m => map (i₀' : Y.P₀ →+* E.Q) (Ψ δ m)) = F (fun m => map (E.i : P →+* E.Q) (δ m)) :=
    fun δ h => by
      simp only [Ψ, dif_pos h]; exact Classical.choose_spec (hchain δ h)
  have hcount : ∀ ρ : ℝ, ρ < 1 → R '' {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ} =
      {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ ρ} := by
    intro ρ hρ
    have hfin₀ := hS₀.fin ρ hρ
    have hfin := hS.fin ρ hρ
    have hA : {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ ρ}.ncard ≤
        {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ}.ncard := by
      refine Set.ncard_le_ncard_of_injOn Ψ (fun δ hδ => ⟨(hΨs δ hδ.1).1, ?_⟩)
        (fun δ₁ h₁ δ₂ h₂ e => ?_) hfin₀
      · have hδ' : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ m)) :=
          ((hS.bc E S' hBC).1 _).2 ⟨δ, hδ.1, rfl⟩
        calc displacement (Ψ δ) = displacement (fun m => map (i₀' : Y.P₀ →+* E.Q) (Ψ δ m)) :=
              (displacement_map_of_isometry _ hiso _).symm
          _ = displacement (F (fun m => map (E.i : P →+* E.Q) (δ m))) := by rw [(hΨs δ hδ.1).2]
          _ ≤ displacement (fun m => map (E.i : P →+* E.Q) (δ m)) := (hF _ hδ').2.1
          _ = displacement δ := displacement_map_of_isometry _ E.iso _
          _ ≤ ρ := hδ.2
      · have hd1 : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ₁ m)) :=
          ((hS.bc E S' hBC).1 _).2 ⟨δ₁, h₁.1, rfl⟩
        have hd2 : IsDeckTransformation S' hj (fun m => map (E.i : P →+* E.Q) (δ₂ m)) :=
          ((hS.bc E S' hBC).1 _).2 ⟨δ₂, h₂.1, rfl⟩
        have e2 : F (fun m => map (E.i : P →+* E.Q) (δ₁ m)) =
            F (fun m => map (E.i : P →+* E.Q) (δ₂ m)) := by
          rw [← (hΨs δ₁ h₁.1).2, ← (hΨs δ₂ h₂.1).2, e]
        have e3 := (hF _ hd1).2.2 _ hd2 e2
        funext m; exact map_injective _ (congrFun e3 m)
    have hsub : R '' {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ} ⊆
        {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ ρ} := by
      rintro _ ⟨δ₀, h₀, rfl⟩
      exact ⟨(hRs δ₀ h₀.1).1, (hRs δ₀ h₀.1).2.2.trans h₀.2⟩
    have hinj : Set.InjOn R {δ₀ | IsDeckTransformation Y.S₀ hj δ₀ ∧ displacement δ₀ ≤ ρ} := fun δ₁ h₁ δ₂ h₂ e =>
      eq_of_displacementValue_eq Y h₁.1.1 h₂.1.1 (by rw [(hRs δ₁ h₁.1).2.1, (hRs δ₂ h₂.1).2.1, e])
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_image_of_injOn hinj]; exact hA) hfin
  obtain ⟨δa, ⟨hδa, hva⟩, _⟩ := hS.ex 0 a ha
  have hmem : δa ∈ {δ | IsDeckTransformation Y.S hj δ ∧ displacement δ ≤ displacement δa} := ⟨hδa, le_rfl⟩
  rw [← hcount _ (hS.disp δa hδa)] at hmem
  obtain ⟨δ₀, h₀, hRδ⟩ := hmem
  refine ⟨δ₀, h₀.1, ?_⟩
  have : a = displacementValue Y δ₀ := by rw [hva, (hRs δ₀ h₀.1).2.1, hRδ]
  rw [this]; exact isDeckDisplacementValue_displacementValue Y h₀.1.1
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end DisplacementValue
