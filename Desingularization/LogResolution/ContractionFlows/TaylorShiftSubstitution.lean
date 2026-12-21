module

public import Desingularization.LogResolution.UniformizationStates.TangentModels
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.RingTheory.PowerSeries.Substitution

@[expose] public section

section TaylorShiftTranslation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

noncomputable def evalViaTaylorShift (S₀ : P) (g : PowerSeries P) : P := PowerSeries.constantCoeff (taylorShift S₀ g)

noncomputable def taylorShiftSubConst (S₀ : P) (g : PowerSeries P) : PowerSeries P :=
  taylorShift S₀ g - PowerSeries.C (evalViaTaylorShift S₀ g)

noncomputable def mvTaylorShiftSubConst (x : Fin j → P) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) F - C (Desingularization.NonarchimedeanAnalysis.evalTsum x F)

lemma monomialEval_zero {I : Fin j →₀ ℕ} (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  have hm' : m ∈ I.support := by simpa using hm
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact Finset.prod_eq_zero hm' (by simp [zero_pow (Finsupp.mem_support_iff.1 hm')])

lemma evalTsum_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) F = constantCoeff F := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero hI, mul_zero])]
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]

lemma exists_isAdmissibleSubst_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) ∧ ∀ m, ‖x m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact ⟨ρ, h0, h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le h, h⟩

lemma constantCoeff_comp_of_isAdmissibleSubst {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hτ hρ0 hρ1 (fun m => by simpa using hρ0) hf]
  simp only [evalTsum_zero]

lemma constantCoeff_translateSubst (x : Fin j → P) (m : Fin j) : constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x m) = x m := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

lemma hasBoundedCoeffs_of_coeffNormLeOne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma constantCoeff_comp_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f) = Desingularization.NonarchimedeanAnalysis.evalTsum x f := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  rw [constantCoeff_comp_of_isAdmissibleSubst hA h0 h1 hf]
  simp only [constantCoeff_translateSubst]

lemma coeffNormLeOne_comp_translateSubst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  intro I
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le (hasBoundedCoeffs_of_coeffNormLeOne hf)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA h0 h1.le (hasBoundedCoeffs_of_coeffNormLeOne hf)).trans (supNorm_le_one hf))

lemma coeffNormLeOne_sub_C {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) {c : P} (hc : ‖c‖ ≤ 1) : CoeffNormLeOne (f - C c) := by
  classical
  intro I
  rw [map_sub, coeff_C, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) ?_)
  rw [norm_neg]
  split_ifs <;> simp [hc]

lemma norm_evalTsum_le_one {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f‖ ≤ 1 :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) f (hasBoundedCoeffs_of_coeffNormLeOne hf)).trans (supNorm_le_one hf)

lemma norm_evalTsum_lt_one {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f)
    (h0 : constantCoeff f = 0) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f‖ < 1 := by
  obtain ⟨ρ, h0', h1, -, hr⟩ := exists_isAdmissibleSubst_translateSubst hx
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 1 f := fun J => by
    by_cases hJ : J = 0
    · subst hJ
      simp [h0, h0']
    · have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, one_mul]
      exact hf J
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow h0' h1.le hr zero_le_one hfil).trans_lt (by simpa using h1)

theorem coeffNormLeOne_mvTaylorShiftSubConst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) :
    CoeffNormLeOne (mvTaylorShiftSubConst x F) ∧ constantCoeff (mvTaylorShiftSubConst x F) = 0 ∧ ‖Desingularization.NonarchimedeanAnalysis.evalTsum x F‖ ≤ 1 ∧
      (constantCoeff F = 0 → ‖Desingularization.NonarchimedeanAnalysis.evalTsum x F‖ < 1) := by
  refine ⟨coeffNormLeOne_sub_C (coeffNormLeOne_comp_translateSubst hx hF) (norm_evalTsum_le_one hx hF), ?_, norm_evalTsum_le_one hx hF,
    norm_evalTsum_lt_one hx hF⟩
  rw [mvTaylorShiftSubConst, map_sub, constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne hF), constantCoeff_C, sub_self]

theorem mvTaylorShiftSubConst_X {x : Fin j → P} (_hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (m : Fin j) : mvTaylorShiftSubConst x (X m) = X m ∧ Desingularization.NonarchimedeanAnalysis.evalTsum x (X m) = x m := by
  refine ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X x m⟩
  rw [mvTaylorShiftSubConst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  ring

theorem mvTaylorShiftSubConst_zero (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : mvTaylorShiftSubConst 0 F = F - C (constantCoeff F) := by
  have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (0 : Fin j → P) = fun m => X m := by
    funext m
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  rw [mvTaylorShiftSubConst, this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, evalTsum_zero]

theorem comp_translateSubst_mul_add_sub_pow_C {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) (c : P) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f * g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f + g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f + Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) g ∧
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (f ^ n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) f ^ n ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (C c) = C c := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_translateSubst hx
  set H := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hA h0 h1
  have key : ∀ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = H a := fun _ => rfl
  set F : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := ⟨f, hasBoundedCoeffs_of_coeffNormLeOne hf⟩
  set G : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := ⟨g, hasBoundedCoeffs_of_coeffNormLeOne hg⟩
  have eF : f = (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  have eG : g = (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  refine ⟨?_, ?_, ?_, ?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C _ c⟩
  · rw [eF, eG, ← Subalgebra.coe_mul, key, key, key, map_mul]
  · rw [eF, eG, ← Subalgebra.coe_add, key, key, key, map_add]
  · rw [eF, eG, ← Subalgebra.coe_sub, key, key, key, map_sub]
  · rw [eF, ← SubmonoidClass.coe_pow, key, key, map_pow]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end TaylorShiftTranslation

section TranslateSubstComposition

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma comp_sub {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have key : ∀ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hτ hρ0 hρ1 a := fun _ => rfl
  have eF : f = ((⟨f, hf⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  have eG : g = ((⟨g, hg⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
  rw [eF, eG, ← Subalgebra.coe_sub, key, key, key, map_sub]

lemma comp_translateSubst {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (y : Fin j → P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y m) = C (y m) + τ m := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma isAdmissibleSubst_of_constantCoeff_eq_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ G :=
  fun m => ⟨(hG m).1, by rw [(hG m).2, norm_zero]; exact hρ0⟩

theorem mvTaylorShiftSubConst_subst {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) :
    mvTaylorShiftSubConst x (subst G F) = subst (fun m => mvTaylorShiftSubConst x (G m)) (mvTaylorShiftSubConst (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m)) F) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum x (subst G F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m)) F := by
  set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (G m) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => norm_evalTsum_lt_one hx (hG m).1 (hG m).2
  obtain ⟨ρ, h0, h1, hrx, hry⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc hx hyD
  have hAx : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hrx
  have hAy : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hry
  have hAG : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ G := isAdmissibleSubst_of_constantCoeff_eq_zero h0 hG
  set τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => mvTaylorShiftSubConst x (G m) with hτ'
  have hτ'i : ∀ m, CoeffNormLeOne (τ' m) ∧ constantCoeff (τ' m) = 0 := fun m =>
    ⟨(coeffNormLeOne_mvTaylorShiftSubConst hx (hG m).1).1, (coeffNormLeOne_mvTaylorShiftSubConst hx (hG m).1).2.1⟩
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ' := isAdmissibleSubst_of_constantCoeff_eq_zero h0 hτ'i
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := hasBoundedCoeffs_of_coeffNormLeOne hF
  have hsub : subst G F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp G F := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hG m).2) F).symm
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum x (subst G F) = Desingularization.NonarchimedeanAnalysis.evalTsum y F := by
    rw [hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAG h0 h1 hrx hFb]
  refine ⟨?_, hev⟩
  have h2 : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (G m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y m) := by
    funext m
    rw [comp_translateSubst hAτ h0 h1]; simp only [hτ', mvTaylorShiftSubConst, hy]; ring
  have hryb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y) F) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAy h0 h1.le hFb
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hτ'i m).2), mvTaylorShiftSubConst, mvTaylorShiftSubConst, comp_sub hAτ h0 h1 hryb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
    hev, hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAx hAG h0 h1 hFb, h2, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAτ hAy h0 h1 hFb]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end TranslateSubstComposition

section VariableSubstitution

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def substVar (i : Fin j) (g : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := PowerSeries.subst (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) g

lemma coeff_substVar (i : Fin j) (g : PowerSeries P) (J : Fin j →₀ ℕ) :
    coeff J (substVar i g) = if J = Finsupp.single i (J i) then PowerSeries.coeff (J i) g else 0 := by
  classical
  unfold substVar
  convert PowerSeries.coeff_subst_single i g J

lemma coeff_single_substVar (i : Fin j) (g : PowerSeries P) (n : ℕ) :
    coeff (Finsupp.single i n) (substVar i g) = PowerSeries.coeff n g := by
  rw [coeff_substVar]
  simp

lemma substVar_injective (i : Fin j) : Function.Injective (substVar (P := P) i) := fun f g h => by
  ext n
  rw [← coeff_single_substVar i f n, ← coeff_single_substVar i g n, h]

lemma constantCoeff_substVar (i : Fin j) (g : PowerSeries P) : constantCoeff (substVar i g) = PowerSeries.constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero i, coeff_single_substVar,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeffNormLeOne_substVar (i : Fin j) {g : PowerSeries P} (hg : CoeffNormLeOne g) : CoeffNormLeOne (substVar i g) := fun J => by
  rw [coeff_substVar]
  split_ifs
  · exact hg _
  · simp

lemma coeffNormLeOne_of_coeffNormLeOne_substVar (i : Fin j) {g : PowerSeries P} (hg : CoeffNormLeOne (substVar i g)) : CoeffNormLeOne g := fun J => by
  have h1 := hg (Finsupp.single i (J ()))
  rw [coeff_single_substVar] at h1
  have hJ : J = Finsupp.single () (J ()) := by
    ext
    simp
  rw [hJ]
  exact h1

lemma hasSubst_X (i : Fin j) : PowerSeries.HasSubst (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := PowerSeries.HasSubst.X i

lemma substVar_C (i : Fin j) (c : P) : substVar i (PowerSeries.C c) = C c := PowerSeries.subst_C c

lemma substVar_X (i : Fin j) : substVar i (PowerSeries.X : PowerSeries P) = X i := PowerSeries.subst_X (hasSubst_X i)

lemma substVar_mul (i : Fin j) (f g : PowerSeries P) : substVar i (f * g) = substVar i f * substVar i g :=
  PowerSeries.subst_mul (hasSubst_X i) f g

lemma substVar_add (i : Fin j) (f g : PowerSeries P) : substVar i (f + g) = substVar i f + substVar i g :=
  PowerSeries.subst_add (hasSubst_X i) f g

lemma substVar_sub (i : Fin j) (f g : PowerSeries P) : substVar i (f - g) = substVar i f - substVar i g :=
  PowerSeries.subst_sub (hasSubst_X i) f g

lemma substVar_pow (i : Fin j) (f : PowerSeries P) (n : ℕ) : substVar i (f ^ n) = substVar i f ^ n :=
  PowerSeries.subst_pow (hasSubst_X i) f n

lemma substVar_subst {σ : Type} [Finite σ] (i : Fin j) {u : σ → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (F : MvPowerSeries σ P) :
    substVar i (subst u F) = subst (fun m => substVar i (u m)) F := by
  unfold substVar
  rw [PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i)]
  rfl

lemma subst_substVar {k : ℕ} (i : Fin j) {b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries k P} (hb : ∀ m, constantCoeff (b m) = 0)
    (g : PowerSeries P) : subst b (substVar i g) = PowerSeries.subst (b i) g := by
  unfold substVar
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i) (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext _
  exact subst_X (hasSubst_of_constantCoeff_zero hb) i

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end VariableSubstitution

section TranslateVariableSubstitution

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma coeff_C_add_X_pow (i : Fin j) (s : P) (n : ℕ) (J : Fin j →₀ ℕ) :
    coeff J ((C s + X i) ^ n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      if J = Finsupp.single i (J i) then (n.choose (J i) : P) * s ^ (n - J i) else 0 := by
  classical
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff J ((X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ k * C s ^ (n - k) * (n.choose k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
        = if k = J i ∧ J = Finsupp.single i (J i) then
            (n.choose (J i) : P) * s ^ (n - J i) else 0 := by
    intro k _
    rw [← map_natCast (C (σ := Fin j) (R := P)), ← map_pow, coeff_mul_C, coeff_mul_C,
      coeff_X_pow]
    by_cases hk : J = Finsupp.single i k
    · have hJi : J i = k := by rw [hk]; simp
      rw [if_pos hk, if_pos ⟨hJi.symm, hJi ▸ hk⟩, hJi]
      ring
    · rw [if_neg hk,
        if_neg (fun (h : k = J i ∧ J = Finsupp.single i (J i)) => hk (h.1 ▸ h.2))]
      ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hJ : J = Finsupp.single i (J i)
  · simp only [hJ.symm, and_true]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (J i)]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · simp [hJ]

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single i n) = τ i ^ n := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

theorem comp_translateSubst_substVar [IsUltrametricDist P] (x : Fin j → P) (i : Fin j) (g : PowerSeries P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (substVar i g) = substVar i (taylorShift (x i) g) := by
  classical
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  set f : (Fin j →₀ ℕ) → P := fun I => coeff I (substVar i g) * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) I)
    with hf
  have hsupp : Function.support f ⊆ Set.range (Finsupp.single i) := by
    intro I hI
    have h1 : coeff I (substVar i g) ≠ 0 := fun h => hI (by simp [hf, h])
    rw [coeff_substVar] at h1
    split_ifs at h1 with h
    · exact ⟨I i, h.symm⟩
    · exact absurd rfl h1
  rw [← (Finsupp.single_injective i).tsum_eq hsupp]
  simp only [hf, coeff_single_substVar, monomialSubst_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, coeff_C_add_X_pow]
  rw [coeff_substVar]
  split_ifs with hJ
  · set m := J i
    rw [taylorShift, PowerSeries.coeff_mk]
    set h : ℕ → P := fun n => PowerSeries.coeff n g * ((n.choose m : P) * x i ^ (n - m))
      with hh
    have hs2 : Function.support h ⊆ Set.range (fun l : ℕ => l + m) := by
      intro n hn
      by_cases hnm : n < m
      · exact absurd (by simp [hh, Nat.choose_eq_zero_of_lt hnm]) hn
      · exact ⟨n - m, by simp only; omega⟩
    rw [← (add_left_injective m).tsum_eq hs2]
    refine tsum_congr fun l => ?_
    simp only [hh, Nat.add_sub_cancel]
    ring
  · simp

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end TranslateVariableSubstitution

section UnivariateTaylorShift

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma coeffNormLeOne_subst {G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) : CoeffNormLeOne (subst G F) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hG m).2)]
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 G := isAdmissibleSubst_of_constantCoeff_eq_zero le_rfl hG
  intro I
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one (hasBoundedCoeffs_of_coeffNormLeOne hF)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA le_rfl zero_le_one (hasBoundedCoeffs_of_coeffNormLeOne hF)).trans (supNorm_le_one hF))

lemma substVar_taylorShiftSubConst {S₀ : P} {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (i : Fin j) (hxi : x i = S₀) {g : PowerSeries P}
    (hg : CoeffNormLeOne g) : substVar i (taylorShiftSubConst S₀ g) = mvTaylorShiftSubConst x (substVar i g) ∧ evalViaTaylorShift S₀ g = Desingularization.NonarchimedeanAnalysis.evalTsum x (substVar i g) := by
  have h1 := comp_translateSubst_substVar x i g
  rw [hxi] at h1
  have h2 : evalViaTaylorShift S₀ g = Desingularization.NonarchimedeanAnalysis.evalTsum x (substVar i g) := by
    rw [← constantCoeff_comp_translateSubst hx (hasBoundedCoeffs_of_coeffNormLeOne (coeffNormLeOne_substVar i hg)), h1, constantCoeff_substVar]; rfl
  refine ⟨?_, h2⟩
  rw [taylorShiftSubConst, substVar_sub, substVar_C, mvTaylorShiftSubConst, h1, h2]

lemma inOpenUnitPolydisc_const {S₀ : P} (h : ‖S₀‖ < 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun _ : Fin j => S₀) := fun _ => h

lemma taylorShift_C (s c : P) : taylorShift s (PowerSeries.C c) = PowerSeries.C c := by
  apply substVar_injective (0 : Fin 1)
  rw [← comp_translateSubst_substVar (fun _ : Fin 1 => s) 0, substVar_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma substVar_powerSeriesSubst (i : Fin j) {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0)
    (h : PowerSeries P) : substVar i (PowerSeries.subst a h) = PowerSeries.subst (substVar i a) h := by
  rw [PowerSeries.subst_def, substVar_subst i (fun _ => ha)]; rfl

theorem coeffNormLeOne_taylorShiftSubConst {S₀ : P} (h : ‖S₀‖ < 1) {g : PowerSeries P} (hg : CoeffNormLeOne g) :
    CoeffNormLeOne (taylorShiftSubConst S₀ g) ∧ PowerSeries.constantCoeff (taylorShiftSubConst S₀ g) = 0 ∧ ‖evalViaTaylorShift S₀ g‖ ≤ 1 ∧
      (PowerSeries.constantCoeff g = 0 → ‖evalViaTaylorShift S₀ g‖ < 1) := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx 0 rfl hg
  obtain ⟨r1, r2, r3, r4⟩ := coeffNormLeOne_mvTaylorShiftSubConst hx (coeffNormLeOne_substVar 0 hg)
  refine ⟨coeffNormLeOne_of_coeffNormLeOne_substVar 0 (k1 ▸ r1), ?_, k2 ▸ r3, fun h0 => k2 ▸ r4 (by rw [constantCoeff_substVar, h0])⟩
  rw [← constantCoeff_substVar (0 : Fin 1), k1, r2]

theorem taylorShiftSubConst_zero (g : PowerSeries P) : taylorShiftSubConst 0 g = g - PowerSeries.C (PowerSeries.constantCoeff g) ∧
    evalViaTaylorShift 0 g = PowerSeries.constantCoeff g := by
  have hr : taylorShift (0 : P) g = g := by
    apply substVar_injective (0 : Fin 1)
    have := comp_translateSubst_substVar (fun _ : Fin 1 => (0 : P)) 0 g
    have e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun _ : Fin 1 => (0 : P)) = fun m => X m := by funext m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self] at this; exact this.symm
  have hv : evalViaTaylorShift 0 g = PowerSeries.constantCoeff g := by rw [evalViaTaylorShift, hr]
  exact ⟨by rw [taylorShiftSubConst, hr, hv], hv⟩

theorem taylorShiftSubConst_X {S₀ : P} (h : ‖S₀‖ < 1) : taylorShiftSubConst S₀ PowerSeries.X = PowerSeries.X ∧ evalViaTaylorShift S₀ PowerSeries.X = S₀ := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  have hX1 : CoeffNormLeOne (X 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P) := fun I => by classical rw [coeff_X]; split_ifs <;> simp
  have hX : CoeffNormLeOne (PowerSeries.X : PowerSeries P) := coeffNormLeOne_of_coeffNormLeOne_substVar (0 : Fin 1) (by rw [substVar_X]; exact hX1)
  obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx 0 rfl hX
  obtain ⟨r1, r2⟩ := mvTaylorShiftSubConst_X hx 0
  refine ⟨substVar_injective (0 : Fin 1) ?_, ?_⟩
  · rw [k1, substVar_X, r1]
  · rw [k2, substVar_X, r2]

theorem taylorShift_mul_add_sub_pow_C {S₀ : P} (h : ‖S₀‖ < 1) {f g : PowerSeries P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) (c : P) (n : ℕ) :
    taylorShift S₀ (f * g) = taylorShift S₀ f * taylorShift S₀ g ∧ taylorShift S₀ (f + g) = taylorShift S₀ f + taylorShift S₀ g ∧
    taylorShift S₀ (f - g) = taylorShift S₀ f - taylorShift S₀ g ∧ taylorShift S₀ (f ^ n) = taylorShift S₀ f ^ n ∧
    taylorShift S₀ (PowerSeries.C c) = PowerSeries.C c := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  have T : ∀ q : PowerSeries P, substVar 0 (taylorShift S₀ q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ : Fin 1 => S₀) (substVar 0 q) :=
    fun q => (comp_translateSubst_substVar (fun _ : Fin 1 => S₀) 0 q).symm
  obtain ⟨a1, a2, a3, a4, -⟩ := comp_translateSubst_mul_add_sub_pow_C hx (coeffNormLeOne_substVar 0 hf) (coeffNormLeOne_substVar 0 hg) c n
  refine ⟨substVar_injective (0 : Fin 1) ?_, substVar_injective (0 : Fin 1) ?_, substVar_injective (0 : Fin 1) ?_,
    substVar_injective (0 : Fin 1) ?_, taylorShift_C S₀ c⟩
  · rw [T, substVar_mul, a1, substVar_mul, T, T]
  · rw [T, substVar_add, a2, substVar_add, T, T]
  · rw [T, substVar_sub, a3, substVar_sub, T, T]
  · rw [T, substVar_pow, a4, substVar_pow, T]

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end UnivariateTaylorShift

section TaylorShiftSubstitution

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem taylorShiftSubConst_subst {S₀ : P} (h : ‖S₀‖ < 1) {e g : PowerSeries P} (he : CoeffNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0) (hg : CoeffNormLeOne g) :
    taylorShiftSubConst S₀ (PowerSeries.subst e g) = PowerSeries.subst (taylorShiftSubConst S₀ e) (taylorShiftSubConst (evalViaTaylorShift S₀ e) g) ∧
      evalViaTaylorShift S₀ (PowerSeries.subst e g) = evalViaTaylorShift (evalViaTaylorShift S₀ e) g := by
  have hx := inOpenUnitPolydisc_const (j := 1) h
  set G : Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P := fun _ => substVar 0 e with hG
  have hGi : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0 := fun _ =>
    ⟨coeffNormLeOne_substVar 0 he, by rw [hG, constantCoeff_substVar, he0]⟩
  have hE : substVar 0 (PowerSeries.subst e g) = subst G (substVar 0 g) := by
    rw [substVar_powerSeriesSubst 0 he0, subst_substVar 0 (fun m => (hGi m).2)]
  have hsi : CoeffNormLeOne (PowerSeries.subst e g) :=
    coeffNormLeOne_of_coeffNormLeOne_substVar 0 (hE ▸ coeffNormLeOne_subst hGi (coeffNormLeOne_substVar 0 hg))
  obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx 0 rfl hsi
  obtain ⟨e1, e2⟩ := substVar_taylorShiftSubConst hx 0 rfl he
  obtain ⟨-, hr0, -, hv⟩ := coeffNormLeOne_taylorShiftSubConst h he
  obtain ⟨g1, g2⟩ := substVar_taylorShiftSubConst (inOpenUnitPolydisc_const (j := 1) (hv he0)) 0 rfl hg
  obtain ⟨s1, s2⟩ := mvTaylorShiftSubConst_subst hx hGi (coeffNormLeOne_substVar 0 hg)
  constructor
  · apply substVar_injective (0 : Fin 1)
    have hb := subst_substVar (0 : Fin 1) (b := fun _ : Fin 1 => (substVar 0 (taylorShiftSubConst S₀ e) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P))
      (fun _ => by rw [constantCoeff_substVar, hr0]) (taylorShiftSubConst (evalViaTaylorShift S₀ e) g)
    rw [k1, hE, s1, substVar_powerSeriesSubst 0 hr0, ← hb, g1, e1, e2]
  · rw [k2, hE, s2, g2, e2]

lemma eq_C_constantCoeff (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) : F = C (constantCoeff F) := by
  ext I
  have : I = 0 := Finsupp.ext fun a => a.elim0
  subst this
  simp

theorem taylorShiftSubConst_mvSubst {S₀ : P} (h : ‖S₀‖ < 1) {u : Fin j → PowerSeries P}
    (hu : ∀ m, CoeffNormLeOne (u m) ∧ PowerSeries.constantCoeff (u m) = 0) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : CoeffNormLeOne F) :
    taylorShiftSubConst S₀ (subst u F) = subst (fun m => taylorShiftSubConst S₀ (u m)) (mvTaylorShiftSubConst (fun m => evalViaTaylorShift S₀ (u m)) F) ∧
      evalViaTaylorShift S₀ (subst u F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => evalViaTaylorShift S₀ (u m)) F := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [eq_C_constantCoeff F]
    set c := constantCoeff F
    have h1 : subst u (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = PowerSeries.C c := subst_C c
    have hv : evalViaTaylorShift S₀ (PowerSeries.C c) = c := by
      rw [evalViaTaylorShift, taylorShift_C]; simp
    have hrc : mvTaylorShiftSubConst (fun m => evalViaTaylorShift S₀ (u m)) (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = 0 := by
      rw [mvTaylorShiftSubConst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_self]
    have h0 : (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 0 P) = C 0 := (map_zero _).symm
    rw [h1, hrc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hv, h0, subst_C]
    refine ⟨?_, rfl⟩
    rw [taylorShiftSubConst, taylorShift_C, hv, sub_self, map_zero]
  · set i : Fin j := ⟨0, hj⟩
    have hx := inOpenUnitPolydisc_const (j := j) h
    set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => substVar i (u m) with hG
    have hGi : ∀ m, CoeffNormLeOne (G m) ∧ constantCoeff (G m) = 0 := fun m =>
      ⟨coeffNormLeOne_substVar i (hu m).1, by rw [hG, constantCoeff_substVar, (hu m).2]⟩
    have hE : substVar i (subst u F) = subst G F := substVar_subst i (fun m => (hu m).2) F
    have hsi : CoeffNormLeOne (subst u F) := coeffNormLeOne_of_coeffNormLeOne_substVar i (hE ▸ coeffNormLeOne_subst hGi hF)
    obtain ⟨k1, k2⟩ := substVar_taylorShiftSubConst hx i rfl hsi
    obtain ⟨s1, s2⟩ := mvTaylorShiftSubConst_subst hx hGi hF
    have hum : ∀ m, substVar i (taylorShiftSubConst S₀ (u m)) = mvTaylorShiftSubConst (fun _ => S₀) (G m) ∧
        evalViaTaylorShift S₀ (u m) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ => S₀) (G m) := fun m => substVar_taylorShiftSubConst hx i rfl (hu m).1
    have hr0 : ∀ m, PowerSeries.constantCoeff (taylorShiftSubConst S₀ (u m)) = 0 :=
      fun m => (coeffNormLeOne_taylorShiftSubConst h (hu m).1).2.1
    constructor
    · apply substVar_injective i
      rw [k1, hE, s1, substVar_subst i hr0]
      congr 1
      · funext m
        exact (hum m).1.symm
      · congr 1
        funext m
        exact (hum m).2.symm
    · rw [k2, hE, s2]
      congr 1
      funext m
      exact (hum m).2.symm

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels

end TaylorShiftSubstitution
