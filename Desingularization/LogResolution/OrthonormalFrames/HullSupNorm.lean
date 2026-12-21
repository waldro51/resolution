module

public import Desingularization.LogResolution.OrthonormalFrames.LiftedTaylorHom
public import Desingularization.CompleteValuedFields.PolydiscAutomorphism

@[expose] public section

section PolydiscAutomorphismSupNorm

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem hasBoundedCoeffs_subst_of_norm_coeff_le_one {σ τ : Type} [Finite σ] [DecidableEq τ] {a : σ → MvPowerSeries τ E}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s J, ‖coeff J (a s)‖ ≤ 1)
    {F : MvPowerSeries σ E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a F) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a F) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have h : ∀ J, ‖coeff J (subst a F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun J =>
    Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one ha0 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
      (fun d => by rw [one_pow, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF d) J
  exact ⟨⟨_, h⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) h⟩

theorem supNorm_subst_of_isPolydiscAutomorphism [CompleteSpace E] {m : ℕ} {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm (subst c F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  classical
  have hint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) := fun l => (hc.1 l).1
  obtain ⟨hb, hle⟩ := hasBoundedCoeffs_subst_of_norm_coeff_le_one h0 (fun s J => hint s J) hF
  refine le_antisymm hle ?_
  have hlin : ∀ a' b, coeff (Finsupp.single b 1) (c a') = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')) := by
    intro a' b
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')).det‖ = 1 := by
    have : (Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')) =
        (Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).map constantCoeff := by
      ext a' b; rw [Matrix.of_apply, hlin]; rfl
    rw [this, show ((Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).map constantCoeff).det =
      constantCoeff (Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).det from (RingHom.map_det _ _).symm]
    exact hc.2
  obtain ⟨G, hGA, -, hGc⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero hint h0 hdet
  have hG0 : ∀ l, constantCoeff (G l) = 0 := fun l => norm_le_zero_iff.1 (hGA l).2
  have hFe : subst G (subst c F) = F := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0) (hasSubst_of_constantCoeff_zero hG0)]
    have : (fun l => subst G (c l)) = fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E) := funext fun l => by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG0]; exact hGc l
    rw [this]; exact congrFun subst_self F
  have := (hasBoundedCoeffs_subst_of_norm_coeff_le_one hG0 (fun s J => (hGA s).1 J) hb).2
  rwa [hFe] at this
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end PolydiscAutomorphismSupNorm

section HullSupNorm

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {E : Type u} [NormedField E]

theorem supNorm_map_of_norm_map_eq_pow (φ : E →+* E) (q : ℕ) (hφ : ∀ x, ‖φ x‖ = ‖x‖ ^ q) {G : MvPowerSeries σ E}
    (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ G) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (map φ G) = Desingularization.NonarchimedeanAnalysis.supNorm G ^ q := by
  have hc : ∀ I, ‖coeff I (map φ G)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G ^ q := fun I => by
    rw [coeff_map, hφ]
    exact pow_le_pow_left₀ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I) q
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ G) := ⟨_, hc⟩
  refine ⟨hb, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (pow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G) q) hc) ?_⟩
  refine le_of_forall_lt fun c hc' => ?_
  rcases lt_or_ge c 0 with h0 | h0
  · exact h0.trans_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    rw [pow_zero] at hc'
    have h1 : ∀ I, ‖coeff I (map φ G)‖ = 1 := fun I => by rw [coeff_map, hφ, pow_zero]
    calc c < 1 := hc'
      _ = ‖coeff 0 (map φ G)‖ := (h1 0).symm
      _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  · have hroot : c ^ (1 / (q : ℝ)) < Desingularization.NonarchimedeanAnalysis.supNorm G := by
      have := Real.rpow_lt_rpow h0 hc' (by positivity : (0 : ℝ) < 1 / (q : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G),
        mul_one_div_cancel (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), Real.rpow_one] at this
    obtain ⟨I, hI⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hG hroot
    have h2 : c < ‖coeff I G‖ ^ q := by
      have := pow_lt_pow_left₀ hI (Real.rpow_nonneg h0 _) hq.ne'
      rwa [← Real.rpow_natCast, ← Real.rpow_mul h0,
        one_div_mul_cancel (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), Real.rpow_one] at this
    calc c < ‖coeff I G‖ ^ q := h2
      _ = ‖coeff I (map φ G)‖ := by rw [coeff_map, hφ]
      _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I
end

section
variable {k : Type u} [Field k]

theorem subst_sum_smul {σ τ : Type} {R : Type u} [CommRing R] {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) {r : ℕ} (c : Fin r → R) (F : Fin r → MvPowerSeries σ R) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  have := map_sum (substAlgHom (R := R) ha) (fun s => c s • F s) Finset.univ
  simpa only [map_smul, substAlgHom_apply] using this

theorem norm_coeff_expansion_le {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : PolydiscHull η M B₀ m) (h : M) (I) :
    ‖coeff I (H.ex h)‖ ≤ ‖η h‖ := by
  by_cases h0 : h = 0
  · subst h0; simp
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
  · exact (H.cls h h0 I hI).le

theorem hasBoundedCoeffs_sum_smul_expansion {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [IsUltrametricDist Q]
    [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : PolydiscHull η M B₀ m) {r : ℕ}
    (c : Fin r → Q) (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • H.ex (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, norm_coeff_expansion_le H (h s)⟩

theorem supNorm_sum_smul_eq_of_isHullOver {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : PolydiscHull η M B₀ m)
    {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hov : IsHullOver H Ψ) {r : ℕ} (c : Fin r → Q) (h : Fin r → M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨c0, hc0, hc00, hc0e⟩ := hov
  have := supNorm_subst_of_isPolydiscAutomorphism hc0 hc00 (hasBoundedCoeffs_sum_smul_expansion H c h)
  rw [subst_sum_smul (hasSubst_of_constantCoeff_zero hc00)] at this
  simpa only [hc0e] using this
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end HullSupNorm
