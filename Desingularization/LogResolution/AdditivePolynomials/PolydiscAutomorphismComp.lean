module

public import Desingularization.LogResolution.AdditivePolynomials.SmallDisplacementSameBlock
public import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame

@[expose] public section

section DescentLevelSameBlock

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem forallDescentLevel_sameBlock_and_norm_eq_displacement {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hDE : ExistsDeckExtensionToLevelField k p)
    (hST : TaylorProperties k p .top) (hFibersPermutedByIsometries : IsometriesPermuteFibersOfSeparatingBasis k p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) :
    ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S₀ hj →
      ∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckDisplacementValue Y δ₀ a → SameBlock Y.S hj 0 a ∧ ‖a‖ = displacement δ₀ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀ δ₀ a hδ hval
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨d, hd⟩ := hDE K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀ δ₀ hδ
  have hST' := hST K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap
  have hT : TaylorExpansionProperties Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hFiberPreserving : IsometriesPermuteFibers Y.S hj :=
    hFibersPermutedByIsometries K P v G η hF.vff hF.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)
  refine ⟨?_, ?_⟩
  · exact sameBlock_zero_of_displacement_lt_one Y hUU hUE hT hFiberPreserving hδ (hS₀.disp δ₀ hδ) hd hval
  · exact norm_eq_displacement_of_isDeckDisplacementValue Y hδ.1 hval

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end DescentLevelSameBlock

section PolydiscAutomorphismMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)

lemma norm_coeff_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    ‖coeff I (map i f)‖ = ‖coeff I f‖ := by rw [coeff_map, hi]

lemma supNorm_map (hi : ∀ x, ‖i x‖ = ‖x‖) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; ext I; exact norm_coeff_map i hi f I

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_evalTsum_of_hasConstantNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ = ‖constantCoeff f‖ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, hf.2⟩
  have hc0 : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ ‖constantCoeff f‖ 1 (f - C (constantCoeff f)) := by
    intro J
    rw [map_sub, coeff_C]
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply]; positivity
    · rw [if_neg hJ, sub_zero]
      have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, mul_one]; exact hf.2 J
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ (norm_nonneg _) hfil
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, pow_one] at h1
  have hlt : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f‖ < ‖constantCoeff f‖ :=
    lt_of_le_of_lt h1 (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := Desingularization.NonarchimedeanAnalysis.evalTsum a f - constantCoeff f)
    (y := constantCoeff f) hlt.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right hlt.le]

theorem jacobian_comp {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ)
    (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') * Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ := by
  have hent : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a))) =
      (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a))) * Matrix.of fun c b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
    Matrix.of fun a c => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv c (σ' a)).det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

lemma hasBoundedCoeffs_jacobian {σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (σ' a)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian σ') := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian; rw [Matrix.det_apply]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> rw [h]
    · rw [one_smul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ _) _
    · rw [Units.neg_smul, one_smul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hσ _) _)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · simp

lemma hasIntegralCoeffs_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := fun I => by
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma isCoeffBoundedPow_one_one_of_constantCoeff_eq_zero {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs h) (h0 : constantCoeff h = 0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 h := fun J => by
  by_cases hJ : J = 0
  · subst hJ; rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero]; positivity
  · have h1 : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    have : 1 - J.degree = 0 := by omega
    rw [this, pow_zero, mul_one]; exact hh J

variable [CompleteSpace P]

lemma norm_constantCoeff_comp_eq_one {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) (h1 : ‖constantCoeff g‖ = 1) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g)‖ = 1 := by
  set g0 := constantCoeff g with hg0
  have hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g - C g0) := hasIntegralCoeffs_sub hg (hasIntegralCoeffs_C h1.le)
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g = C g0 + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (g - C g0) := by
    conv_lhs => rw [show g = C g0 + (g - C g0) by ring]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) ⟨1, hh⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
  have hsmall : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (g - C g0))‖ ≤ ρ := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ hρ0 hρ1.le zero_le_one
      (isCoeffBoundedPow_one_one_of_constantCoeff_eq_zero hh (by rw [map_sub, constantCoeff_C, hg0, sub_self]) hρ0) 0
    simpa [coeff_zero_eq_constantCoeff_apply] using this
  rw [e, map_add, constantCoeff_C, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, h1]
  · exact max_eq_left (hsmall.trans hρ1.le)
  · rw [h1]; exact (hsmall.trans_lt hρ1).ne'

end

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end PolydiscAutomorphismMap

section PolydiscAutomorphismComp

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

lemma inOpenUnitPolydisc_sub {y z : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => y m - z m := fun m =>
  lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt (hy m) (hz m))

theorem norm_evalTsum_sub_le_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) {y z : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum y f - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ ‖y - z‖ := by
  have hw := inOpenUnitPolydisc_sub hy hz
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum y f = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => y m - z m) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hz hw hfb]; congr 1; funext m; ring
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum z f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) := by
    rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hz h0 hfb]; congr 1; funext m; simp
  rw [e1, e2]
  have hnw : ‖y - z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun m => by simpa using hw m
  have := norm_evalTsum_sub_constantCoeff_le (norm_nonneg (y - z)) hnw
    (fun m => by simpa using norm_le_pi_norm (y - z) m) zero_le_one
    (f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) (fun I => by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hz hfb) I).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst hz hfb]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf)
  rwa [mul_one] at this

theorem isPolydiscAutomorphism_comp {A B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism B) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (B m) := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hB'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hB
  have hA'' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)
  have hB'' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB' (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hA'' hB'' hρ0 hρ1.le) ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA'' hB'' hρ0 hρ1, map_mul, norm_mul,
    norm_constantCoeff_comp_eq_one hA'' hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hB.1 m).1) hB.2, hA.2, one_mul]

lemma comp_comp_eq_comp {A B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism B) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (Desingularization.NonarchimedeanAnalysis.Polydisc.comp B f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (B m)) f := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hB'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hB
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB' (le_max_right ρ1 ρ2))
    (le_max_of_le_left h10) (max_lt h11 h21) hf

lemma hasBoundedCoeffs_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) := by
  obtain ⟨ρ, h0, h1, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA' h0 h1.le hf

lemma evalTsum_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (A m)) f := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hx'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (hx' m).trans (le_max_right _ _)) hf

lemma inOpenUnitPolydisc_evalTsum {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (A m) := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hx'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  intro m
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun i => (hx' i).trans (le_max_right _ _)) m) (max_lt h11 h21)

theorem supNorm_le_of_forall_norm_evalTsum_le {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ c := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField hP hf]
  exact Real.iSup_le (fun x => h x.1 x.2) hc
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma fiberCoeff_baseToAll_zero (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : fiberCoeff hj (baseToAll hj g) 0 = g := by
  ext J; rw [coeff_fiberCoeff, Finsupp.mapDomain_zero, add_zero, coeff_mapDomain_castLE_baseToAll]

lemma subst_baseToAll {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hj : j ≤ n) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hτu0 : ∀ m, constantCoeff (τu m) = 0) (hτ : ∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (baseToAll hj f) = baseToAll hj (subst τu f) := by
  unfold baseToAll
  rw [subst_comp_subst_apply (hasSubst_X_castLE hj) (hasSubst_of_constantCoeff_zero hτ0),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτu0) (hasSubst_X_castLE hj)]
  congr 1; funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero hτ0), hτ m]; rfl
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero

end PolydiscAutomorphismComp
