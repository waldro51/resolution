module

public import Desingularization.CompleteValuedFields.NonconstantPart
public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels

@[expose] public section

section RecenteringJacobian

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma norm_evalTsum_eq_of_hasConstantNorm {J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm J) {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum c J‖ = ‖constantCoeff J‖ := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hc
  have hJB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs J := ⟨_, hJ.2⟩
  have hpos : 0 < ‖constantCoeff J‖ := norm_pos_iff.2 hJ.1
  have hsplit : Desingularization.NonarchimedeanAnalysis.evalTsum c J = constantCoeff J + Desingularization.NonarchimedeanAnalysis.evalTsum c (J - C (constantCoeff J)) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hc hJB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; ring
  have hsmall : ‖Desingularization.NonarchimedeanAnalysis.evalTsum c (J - C (constantCoeff J))‖ ≤ ‖constantCoeff J‖ * ρ := by
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hpos.le h0)
    intro I
    rw [norm_mul]
    by_cases hI : I = 0
    · subst hI; simp [coeff_zero_eq_constantCoeff_apply]; exact mul_nonneg hpos.le h0
    · rw [map_sub, coeff_C, if_neg hI, sub_zero]
      have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]; intro h; exact hI ((Finsupp.degree_eq_zero_iff I).1 h)
      exact mul_le_mul (hJ.2 I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree h0 hr I).trans (pow_le_of_le_one h0 h1.le (by omega)))
        (norm_nonneg _) hpos.le
  rw [hsplit]
  apply IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm _ |>.trans
  · apply max_eq_left; exact hsmall.trans (by nlinarith)
  · exact (hsmall.trans_lt (by nlinarith)).ne'

lemma coeff_single_eq_constantCoeff_formalPartialDeriv (m : Fin j) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) :
    coeff (Finsupp.single m 1) h = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m h) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]; simp

lemma formalPartialDeriv_translateSubst (c : Fin j → F) (a b : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c a) = if a = b then 1 else 0 := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, map_add, pderiv_C, zero_add]
  split_ifs with h
  · subst h; exact pderiv_X_self
  · exact pderiv_X_of_ne h

lemma formalPartialDeriv_comp_translateSubst {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (b : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g) := by
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr) h0 h1 hg, Finset.sum_eq_single b]
  · rw [formalPartialDeriv_translateSubst, if_pos rfl, mul_one]
  · intro a _ hab; rw [formalPartialDeriv_translateSubst, if_neg hab, mul_zero]
  · simp

lemma evalTsum_det {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (M : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F))
    (hM : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M a b)) : Desingularization.NonarchimedeanAnalysis.evalTsum c M.det = (M.map (Desingularization.NonarchimedeanAnalysis.evalTsum c)).det := by
  set Mb : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F) := fun a b => ⟨M a b, hM a b⟩
  have h1 : M.det = ((Mb.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) := by
    have h := AlgHom.map_det (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F).val Mb
    have e : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) F).val.mapMatrix Mb = M := by ext a b; rfl
    rw [e] at h; exact h.symm
  rw [h1]
  exact AlgHom.map_det (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom c hc) Mb

lemma jacobianAtOrigin_recenterSubConstantCoeff_ne_zero {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) {κ : F} (hκ : κ ≠ 0) :
    Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a) ≠ 0 := by
  have hent : (Matrix.of fun a b => coeff (Finsupp.single b 1) (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a)) =
      κ • (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)).map (Desingularization.NonarchimedeanAnalysis.evalTsum c) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [coeff_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff, map_sub, coeff_C, if_neg (by simp), sub_zero, coeff_single_eq_constantCoeff_formalPartialDeriv,
      formalPartialDeriv_comp_translateSubst hc (hβ a), Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_translateSubst hc) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβ a) b)]
    congr 2; funext l; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  rw [Desingularization.LogResolution.FiberSystems.jacobianAtOrigin, hent, Matrix.det_smul,
    ← evalTsum_det hc (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)) (fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβ a) b)]
  refine mul_ne_zero (pow_ne_zero _ hκ) ?_
  rw [← norm_ne_zero_iff]
  show ‖Desingularization.NonarchimedeanAnalysis.evalTsum c (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ ≠ 0
  rw [norm_evalTsum_eq_of_hasConstantNorm hJ hc]; exact norm_ne_zero_iff.2 hJ.1

lemma exists_inverse_recenterSubConstantCoeff_of_mem_fiber (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (hfib : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (β m) = constantCoeff (β m)) :
    ∃ (κ : F) (s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F), κ ≠ 0 ∧ (∀ m, constantCoeff (s m) = 0) ∧
      (∀ m, subst s (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) = X m) ∧ (∀ m, subst (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a) (s m) = X m) := by
  have hB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hc (hβ m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  set M : ℝ := 1 + ∑ m, Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) with hM
  have hM1 : 1 ≤ M := by
    have := Finset.sum_nonneg (s := Finset.univ) fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m)
    linarith
  obtain ⟨κ, hκ⟩ := hon M⁻¹ (inv_nonneg.2 (by linarith))
  have hκ0 : κ ≠ 0 := by
    rw [← norm_ne_zero_iff, hκ]; exact inv_ne_zero (by linarith)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) ∧ constantCoeff (C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) = 0 := fun m => by
    refine ⟨fun I => ?_, by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_recenterSubConstantCoeff hβ hc hfib, mul_zero]⟩
    rw [coeff_C_mul, norm_mul, hκ]
    have h1 : ‖coeff I (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m)‖ ≤ M := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB m) I).trans (by
      rw [hM]
      have := Finset.single_le_sum (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m))
        (fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ m)
      linarith)
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  obtain ⟨⟨s, hs, -⟩, -⟩ := hN j F (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c a) hint (jacobianAtOrigin_recenterSubConstantCoeff_ne_zero hβ hJ hc hκ0)
  exact ⟨κ, s, hκ0, fun m => (hs m).1, fun m => (hs m).2.1, fun m => (hs m).2.2⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end RecenteringJacobian

section InvariantConstantCoeff

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma evalTsum_constantCoeff_eq_of_comp_eq_self {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ)
    (hdeck : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (δ l)) (β m) = constantCoeff (β m) := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp hδ (hβ m), hdeck]

theorem eq_of_constantCoeff_eq_of_comp_eq_self (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {δ₁ δ₂ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (h₁ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ₁) (h₂ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ₂)
    (hc : ∀ m, constantCoeff (δ₁ m) = constantCoeff (δ₂ m))
    (hd₁ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (β m) = β m) (hd₂ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₂ (β m) = β m) : δ₁ = δ₂ := by
  set c : Fin j → F := fun l => constantCoeff (δ₁ l) with hcdef
  have hcD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c := fun m => (h₁ m).2
  have hfib := evalTsum_constantCoeff_eq_of_comp_eq_self hβ h₁ hd₁
  obtain ⟨κ, s, hκ, hs0, -, hinv⟩ := exists_inverse_recenterSubConstantCoeff_of_mem_fiber hN hon hβ hJ hcD hfib
  funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_add_subst_subConstantCoeff_of_comp_eq_self hβ hcD hfib hκ hs0 hinv h₁ (fun _ => rfl) hd₁ m,
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_add_subst_subConstantCoeff_of_comp_eq_self hβ hcD hfib hκ hs0 hinv h₂ (fun l => (hc l).symm) hd₂ m]

end

section
variable {j : ℕ} {F F' : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F'] (i : F →+* F') (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma map_translateSubst (c : Fin j → F) (m : Fin j) : map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst c m) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun l => i (c l)) m := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

lemma map_subConstantCoeff (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) (m : Fin j) : map i (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff β m) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff (fun l => map i (β l)) m := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff, constantCoeff_map]

lemma map_recenterSubConstantCoeff {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (m : Fin j) :
    map i (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff β c m) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff (fun l => map i (β l)) (fun l => i (c l)) m := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff, map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.map_comp i hi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_translateSubst hc) (hβ m), map_C, constantCoeff_map]
  congr 2; funext l; exact map_translateSubst i hi c l

theorem exists_map_eq_of_comp_map_eq_self (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {c : Fin j → F} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) (hfib : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (β m) = constantCoeff (β m))
    {δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F'} (hδ' : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ') (hδc : ∀ m, constantCoeff (δ' m) = i (c m))
    (hd' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (map i (β m)) = map i (β m)) :
    ∃ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne D ∧ (∀ m, map i (D m) = δ' m) ∧
      (∀ m, constantCoeff (D m) = c m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (β m) = β m := by
  obtain ⟨κ, s, hκ, hs0, hinv2, hinv⟩ := exists_inverse_recenterSubConstantCoeff_of_mem_fiber hN hon hβ hJ hc hfib
  set D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F := fun m => C (c m) + subst (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff β a) (s m) with hDdef
  have hh := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasSubst_C_mul_subConstantCoeff hβ hc hfib hκ hs0
  have hf := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasSubst_C_mul_recenterSubConstantCoeff hβ hc hfib hκ hs0
  have hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (β m)) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
  have hc' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => i (c l) := fun m => by rw [hi]; exact hc m
  have hfib' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => i (c l)) (map i (β m)) = constantCoeff (map i (β m)) :=
    fun m => by rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_map i hi hc (hβ m), hfib, constantCoeff_map]
  have hκ' : i κ ≠ 0 := by rw [← norm_ne_zero_iff, hi, norm_ne_zero_iff]; exact hκ
  have hs0' : ∀ m, constantCoeff (map i (s m)) = 0 := fun m => by
    rw [constantCoeff_map, hs0, map_zero]
  have hinv' : ∀ m, subst (fun a => C (i κ) * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.recenterSubConstantCoeff (fun l => map i (β l)) (fun l => i (c l)) a)
      (map i (s m)) = X m := fun m => by
    have := congrArg (MvPowerSeries.map i) (hinv m)
    rw [map_subst hf] at this
    simpa [map_recenterSubConstantCoeff i hi hβ hc] using this
  have hmapD : ∀ m, map i (D m) = δ' m := fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_add_subst_subConstantCoeff_of_comp_eq_self hβ' hc' hfib' hκ' hs0' hinv' hδ' hδc hd' m, hDdef]
    simp only [map_add, map_C]
    rw [map_subst hh]
    simp [map_subConstantCoeff i hi]
  have hD0 : ∀ m, constantCoeff (subst (fun a => C κ * Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.subConstantCoeff β a) (s m)) = 0 := fun m =>
    constantCoeff_subst_eq_zero hh (fun a => by rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_subConstantCoeff, mul_zero]) (hs0 m)
  have hDc : ∀ m, constantCoeff (D m) = c m := fun m => by simp [hDdef, hD0 m]
  have hDi : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne D := fun m => ⟨fun I => by
      have h := (hδ' m).1 I
      rw [← hmapD m, coeff_map, hi] at h; exact h,
    by rw [hDc]; exact hc m⟩
  exact ⟨D, hDi, hmapD, hDc, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.comp_subst_subConstantCoeff_eq_self hβ hc hfib hκ hs0 hinv2 hDi⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end InvariantConstantCoeff

section EvalAtTupleRingEquiv

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma isIntegralConstantCoeffLtOne_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ a) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.exists_isAdmissibleSubst_radius_lt_one hτ (a := 0) (fun m => by simp)
  intro a
  refine ⟨fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le (hσ.hasBoundedCoeffs a)) I).trans
    ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hA h0 h1.le (hσ.hasBoundedCoeffs a)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hσ a).1)), ?_⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp hτ (hσ.hasBoundedCoeffs a)]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.inOpenUnitPolydisc_evalTsum hσ (fun m => (hτ m).2) a

lemma evalAtTuple_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ a)) x = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple σ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) := by
  funext a
  exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_comp hτ hx (hσ.hasBoundedCoeffs a)

lemma evalAtTuple_X {x : Fin j → Q} : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)) x = x := by
  funext m
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

variable (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖)
include hg

lemma norm_symm_apply : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by rw [← hg, RingEquiv.apply_symm_apply]

lemma inOpenUnitPolydisc_apply {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g (x m) := fun m => by
  rw [hg]
  exact hx m

lemma inOpenUnitPolydisc_symm_apply {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g.symm (x m) := fun m => by
  rw [norm_symm_apply g hg]
  exact hx m

lemma evalTsum_map_ringEquiv {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g : Q →+* Q) f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g.symm (x m)) f) := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_map (g : Q →+* Q) hg (inOpenUnitPolydisc_symm_apply g hg hx) hf
  simpa using h

lemma evalAtTuple_map_ringEquiv {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (σ a)) x = fun m => g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple σ (fun l => g.symm (x l)) m) := by
  funext m
  exact evalTsum_map_ringEquiv g hg hx (hσ.hasBoundedCoeffs m)

lemma isIntegralConstantCoeffLtOne_map {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hσ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne σ) : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne fun a => map (g : Q →+* Q) (σ a) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_map (g : Q →+* Q) hg hσ

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end EvalAtTupleRingEquiv

section ConjugateInvariantSeries

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma evalTsum_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ a) f := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_comp hτ ha hf

lemma inOpenUnitPolydisc_evalAtTuple {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ a) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.inOpenUnitPolydisc_evalTsum hτ ha

lemma hasBoundedCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.exists_isAdmissibleSubst_radius_lt_one hτ (a := 0) (fun m => by simp)
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le hf

lemma norm_evalAtTuple_sub_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ) {ρ : ℝ} (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ)
    {z : Fin j → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (m : Fin j) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ z m - z m‖ ≤ ρ := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun l => (hz l).le) _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m))
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at h
  exact h.trans (hdisp m)

lemma exists_inverse_evalAtTuple {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) :
    ∃ τi : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τi ∧ (∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) = x) ∧
      ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) = x := by
  obtain ⟨τi, hτi, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  refine ⟨τi, hτi, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← evalAtTuple_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi) hx]; simp only [h1]; exact evalAtTuple_X
  · rw [← evalAtTuple_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi) (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hx]; simp only [h2]; exact evalAtTuple_X

variable {k : Type u} [Field k] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
  (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ)
  {β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m))
  (hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β' m) = map (g : Q →+* Q) (β m))
include hg hτ hβ hβ' hconj

lemma evalTsum_evalAtTuple_eq_map_evalTsum {w : Fin j → Q} (hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ w) (β' m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => g.symm (w l)) (β m)) := by
  rw [← evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hw (hβ' m), hconj, evalTsum_map_ringEquiv g hg hw (hβ m)]

include hQ

theorem exists_comp_eq_self_of_conjugate {δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hδ' : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ') (hd' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β' m) = β' m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) :
    ∃ κ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne κ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp κ (β m) = β m) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (κ m - X m) ≤ ρ) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ' m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g : Q →+* Q) (κ a)) (τ m) := by
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_evalAtTuple hτ
  have hτ1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hgs := norm_symm_apply g hg
  set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ' a) with hGdef
  have hG : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne G := isIntegralConstantCoeffLtOne_comp hτ1 hδ'
  set F : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (τi m) with hFdef
  have hF : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne F := isIntegralConstantCoeffLtOne_comp hG hτi1
  set κ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map (g.symm : Q →+* Q) (F m) with hκdef
  have hκ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne κ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_map _ hgs hF
  have evF : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple F y = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ y)) := fun y hy => by
    rw [evalAtTuple_comp hG hτi1 hy, evalAtTuple_comp hτ1 hδ' hy]
  have key : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → (fun m => g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple κ x m)) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ fun l => g (x l))) :=
    fun x hx => by
      have h1 := evalAtTuple_map_ringEquiv g.symm hgs hF hx
      rw [← evF _ (inOpenUnitPolydisc_apply g hg hx)]
      funext m
      have h2 := congrFun h1 m
      simp only [RingEquiv.symm_symm] at h2
      show g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g.symm : Q →+* Q) (F a)) x m) = _
      rw [h2, RingEquiv.apply_symm_apply]
  have hgx : ∀ x : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (x l) := fun x hx => inOpenUnitPolydisc_apply g hg hx
  refine ⟨κ, hκ, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (hasBoundedCoeffs_comp hκ (hβ m)) (hβ m) fun x hx => ?_
    rw [evalTsum_comp hκ hx (hβ m)]
    apply g.injective
    have hw := inOpenUnitPolydisc_apply g hg (inOpenUnitPolydisc_evalAtTuple hκ hx)
    have e1 := evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβ hβ' hconj hw m
    simp only [RingEquiv.symm_apply_apply] at e1
    rw [← e1, key x hx, hr _ (inOpenUnitPolydisc_evalAtTuple hδ' (inOpenUnitPolydisc_evalAtTuple hτ1 (hgx x hx)))]
    rw [← evalTsum_comp hδ' (inOpenUnitPolydisc_evalAtTuple hτ1 (hgx x hx)) (hβ' m), hd' m,
      evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβ hβ' hconj (hgx x hx) m]
    simp
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.supNorm_le_of_forall_norm_evalTsum_le hQ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hκ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) fun x hx => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (hκ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, ← hg, map_sub]
    have e1 := congrFun (key x hx) m
    rw [show g (Desingularization.NonarchimedeanAnalysis.evalTsum x (κ m)) = g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple κ x m) from rfl, e1]
    set z := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ fun l => g (x l) with hz
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inOpenUnitPolydisc_evalAtTuple hτ1 (hgx x hx)
    have e2 : (fun l => g (x l)) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi z := (hl _ (hgx x hx)).symm
    rw [show g (x m) = (fun l => g (x l)) m from rfl, e2]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτi1 hzD (inOpenUnitPolydisc_evalAtTuple hδ' hzD) hρ0 (norm_evalAtTuple_sub_le hδ' hdisp hzD) m
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (hasBoundedCoeffs_comp hτ1 (hδ'.hasBoundedCoeffs m))
      (hasBoundedCoeffs_comp (isIntegralConstantCoeffLtOne_map g hg hκ) (hτ1.hasBoundedCoeffs m)) fun x hx => ?_
    rw [evalTsum_comp hτ1 hx (hδ'.hasBoundedCoeffs m), evalTsum_comp (isIntegralConstantCoeffLtOne_map g hg hκ) hx (hτ1.hasBoundedCoeffs m)]
    have e1 := evalAtTuple_map_ringEquiv g hg hκ hx
    have e2 := key _ (inOpenUnitPolydisc_symm_apply g hg hx)
    simp only [RingEquiv.apply_symm_apply] at e2
    have : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (κ a)) x = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x)) := by
      rw [e1, ← e2]
    rw [this]
    show Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) m = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x))) m
    rw [hr _ (inOpenUnitPolydisc_evalAtTuple hδ' (inOpenUnitPolydisc_evalAtTuple hτ1 hx))]

theorem exists_conjugate_comp_eq_self {κ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hκ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne κ) (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp κ (β m) = β m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (κ m - X m) ≤ ρ) :
    ∃ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ' ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β' m) = β' m) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (δ' m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g : Q →+* Q) (κ a)) (τ m) := by
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_evalAtTuple hτ
  have hτ1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hgs := norm_symm_apply g hg
  set gκ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => map (g : Q →+* Q) (κ a) with hgκ
  have hgκ1 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne gκ := isIntegralConstantCoeffLtOne_map g hg hκ
  set G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (gκ a) with hGdef
  have hG : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne G := isIntegralConstantCoeffLtOne_comp hτi1 hgκ1
  set δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (τ m) with hδdef
  have hδ' : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ' := isIntegralConstantCoeffLtOne_comp hG hτ1
  have evδ : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' x = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x)) := fun x hx => by
    rw [evalAtTuple_comp hG hτ1 hx, evalAtTuple_comp hτi1 hgκ1 hx]
  have evgκ : ∀ y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ y = fun m => g (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple κ (fun l => g.symm (y l)) m) :=
    fun y hy => evalAtTuple_map_ringEquiv g hg hκ hy
  refine ⟨δ', hδ', fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (hasBoundedCoeffs_comp hδ' (hβ' m)) (hβ' m) fun x hx => ?_
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) := inOpenUnitPolydisc_evalAtTuple hτi1 hx
    have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x l) := inOpenUnitPolydisc_symm_apply g hg hy
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x)) := inOpenUnitPolydisc_evalAtTuple hgκ1 hy
    rw [evalTsum_comp hδ' hx (hβ' m), evδ x hx, evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβ hβ' hconj hw m, evgκ _ hy]
    simp only [RingEquiv.symm_apply_apply]
    rw [← evalTsum_comp hκ hu (hβ m), hd m]
    conv_rhs => rw [← hr x hx]
    rw [evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβ hβ' hconj hy m]
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.supNorm_le_of_forall_norm_evalTsum_le hQ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ'.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) fun x hx => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hx (hδ'.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) := inOpenUnitPolydisc_evalAtTuple hτi1 hx
    have hw : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x)) := inOpenUnitPolydisc_evalAtTuple hgκ1 hy
    rw [show Desingularization.NonarchimedeanAnalysis.evalTsum x (δ' m) = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' x m from rfl, evδ x hx]
    conv_lhs => rw [show x m = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x) m from (congrFun (hr x hx) m).symm]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτ1 hy hw hρ0 (fun l => ?_) m
    rw [evgκ _ hy]
    have hu : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi x l) := inOpenUnitPolydisc_symm_apply g hg hy
    have := norm_evalAtTuple_sub_le hκ hdisp hu l
    rw [← hg, map_sub, RingEquiv.apply_symm_apply] at this
    exact this
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.eq_of_forall_evalTsum_eq hQ (hasBoundedCoeffs_comp hτ1 (hδ'.hasBoundedCoeffs m))
      (hasBoundedCoeffs_comp hgκ1 (hτ1.hasBoundedCoeffs m)) fun x hx => ?_
    rw [evalTsum_comp hτ1 hx (hδ'.hasBoundedCoeffs m), evalTsum_comp hgκ1 hx (hτ1.hasBoundedCoeffs m)]
    show Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple δ' (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ x) m = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple gκ x) m
    rw [evδ _ (inOpenUnitPolydisc_evalAtTuple hτ1 hx), hl x hx]

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end ConjugateInvariantSeries
