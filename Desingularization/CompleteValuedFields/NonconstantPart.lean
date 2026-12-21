module

public import Desingularization.CompleteValuedFields.IntegralConstantCoeffLtOne

@[expose] public section

section EvalAtTuple

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscRecentering
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def evalAtTuple (τ : Fin j → PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => evalTsum a (τ m)

lemma norm_evalAtTuple_sub_le {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {a b : Fin j → P} (ha : InOpenUnitPolydisc a) (hb : InOpenUnitPolydisc b)
    {r : ℝ} (hr0 : 0 ≤ r) (hab : ∀ m, ‖b m - a m‖ ≤ r) (m : Fin j) :
    ‖evalAtTuple τ b m - evalAtTuple τ a m‖ ≤ r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact norm_evalTsum_sub_le_of_hasIntegralCoeffs (hτ m).1 ha hb hr0 hr1 hab
  · exact ((norm_sub_le_max _ _).trans_lt (max_lt (inOpenUnitPolydisc_evalTsum hτ hb m) (inOpenUnitPolydisc_evalTsum hτ ha m))).le.trans hr1.le

lemma norm_sub_le_of_norm_evalAtTuple_sub_le {τ : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) {a b : Fin j → P} (ha : InOpenUnitPolydisc a) (hb : InOpenUnitPolydisc b)
    {r : ℝ} (hr0 : 0 ≤ r) (hab : ∀ m, ‖evalAtTuple τ b m - evalAtTuple τ a m‖ ≤ r) (m : Fin j) :
    ‖b m - a m‖ ≤ r := by
  obtain ⟨σ', hσ', h1, _⟩ := exists_inverse_of_isPolydiscAutomorphism hτ
  have key : ∀ c : Fin j → P, InOpenUnitPolydisc c → evalAtTuple σ' (evalAtTuple τ c) = c := fun c hc => by
    funext l
    show evalTsum (fun m => evalTsum c (τ m)) (σ' l) = c l
    rw [← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hc ((isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ').hasBoundedCoeffs l), h1, evalTsum_X]
  have hle := norm_evalAtTuple_sub_le (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ') (inOpenUnitPolydisc_evalTsum (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) ha)
    (inOpenUnitPolydisc_evalTsum (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hb) hr0 hab m
  have e1 := congrFun (key a ha) m
  have e2 := congrFun (key b hb) m
  rw [← e1, ← e2]
  exact hle

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma eq_of_forall_evalTsum_eq (hP : IsLargeValuedField k P) {f g : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g)
    (h : ∀ a, InOpenUnitPolydisc a → evalTsum a f = evalTsum a g) : f = g := by
  have := completeSpace_of_sphericallyComplete hP.sph
  exact sub_eq_zero.1 (eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (hasBoundedCoeffs_sub hf hg) fun a ha => by
    rw [evalTsum_sub ha hf hg, h a ha, sub_self])

lemma supNorm_le_of_forall_norm_evalTsum_le (hP : IsLargeValuedField k P) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) {r : ℝ}
    (h : ∀ a, InOpenUnitPolydisc a → ‖evalTsum a f‖ ≤ r) : supNorm f ≤ r := by
  rw [supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField hP hf]
  have : Nonempty {a : Fin j → P // InOpenUnitPolydisc a} := ⟨⟨0, fun m => by simp⟩⟩
  exact ciSup_le fun a => h a.1 a.2

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
include hφ

lemma continuous_of_isometry : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous

omit [IsUltrametricDist P] [IsUltrametricDist Q] hφ in
lemma map_monomialEval (a : Fin j → P) (I : Fin j →₀ ℕ) : φ (monomialEval a I) = monomialEval (fun m => φ (a m)) I := by
  simp [monomialEval, map_pow]

omit [IsUltrametricDist P] [IsUltrametricDist Q] hφ in
lemma map_monomialSubst (τ : Fin j → PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    map φ (monomialSubst τ I) = monomialSubst (fun m => map φ (τ m)) I := by
  simp [monomialSubst, map_pow]

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma hasBoundedCoeffs_map {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) : HasBoundedCoeffs (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma hasIntegralCoeffs_map {f : PolydiscSeries j P} (hf : HasIntegralCoeffs f) : HasIntegralCoeffs (map φ f) := fun I => by
  rw [coeff_map, hφ]; exact hf I

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma isIntegralConstantCoeffLtOne_map {τ : Fin j → PolydiscSeries j P} (h : IsIntegralConstantCoeffLtOne τ) : IsIntegralConstantCoeffLtOne fun m => map φ (τ m) := fun m =>
  ⟨hasIntegralCoeffs_map φ hφ (h m).1, by rw [constantCoeff_map, hφ]; exact (h m).2⟩

variable [CompleteSpace P]

lemma evalTsum_map {a : Fin j → P} (ha : InOpenUnitPolydisc a) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    evalTsum (fun m => φ (a m)) (map φ f) = φ (evalTsum a f) := by
  rw [evalTsum_eq, evalTsum_eq, (summable_coeff_mul_monomialEval ha hf).map_tsum φ (continuous_of_isometry φ hφ)]
  congr 1
  funext I
  rw [coeff_map, map_mul, map_monomialEval]

lemma map_comp {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    map φ (comp τ f) = comp (fun m => map φ (τ m)) (map φ f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_radius_lt_one hτ (a := 0) (fun m => by simp)
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_coeff_mul_coeff_monomialSubst hA h0 h1 hf J).map_tsum φ (continuous_of_isometry φ hφ)]
  congr 1
  funext I
  rw [map_mul, coeff_map, ← map_monomialSubst, coeff_map]

end
end Desingularization.NonarchimedeanAnalysis.PolydiscRecentering

end EvalAtTuple

section NonconstantPart

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscRecentering
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

noncomputable def subConstantCoeff (β : Fin j → PolydiscSeries j F) (m : Fin j) : PolydiscSeries j F := β m - C (constantCoeff (β m))

noncomputable def recenterSubConstantCoeff (β : Fin j → PolydiscSeries j F) (c : Fin j → F) (m : Fin j) : PolydiscSeries j F :=
  comp (translateSubst c) (β m) - C (constantCoeff (β m))

lemma isIntegralConstantCoeffLtOne_translateSubst {c : Fin j → F} (hc : InOpenUnitPolydisc c) : IsIntegralConstantCoeffLtOne (translateSubst c) := fun m =>
  ⟨fun I => by
    rw [translateSubst, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [coeff_C]; split_ifs <;> simp [(hc m).le]
    · rw [coeff_X]; split_ifs <;> simp,
   by simp [translateSubst, hc m]⟩

lemma constantCoeff_subConstantCoeff (β : Fin j → PolydiscSeries j F) (m : Fin j) : constantCoeff (subConstantCoeff β m) = 0 := by
  simp [subConstantCoeff]

lemma constantCoeff_recenterSubConstantCoeff {β : Fin j → PolydiscSeries j F} (hβ : ∀ m, HasBoundedCoeffs (β m)) {c : Fin j → F} (hc : InOpenUnitPolydisc c)
    (hfib : ∀ m, evalTsum c (β m) = constantCoeff (β m)) (m : Fin j) :
    constantCoeff (recenterSubConstantCoeff β c m) = 0 := by
  rw [recenterSubConstantCoeff, map_sub, constantCoeff_comp (isIntegralConstantCoeffLtOne_translateSubst hc) (hβ m), constantCoeff_C]
  have : (fun l => constantCoeff (translateSubst c l)) = c := by funext l; simp [translateSubst]
  rw [this, hfib, sub_self]

noncomputable def nonconstantPart (δ : Fin j → PolydiscSeries j F) (m : Fin j) : PolydiscSeries j F := δ m - C (constantCoeff (δ m))

lemma constantCoeff_nonconstantPart (δ : Fin j → PolydiscSeries j F) (m : Fin j) : constantCoeff (nonconstantPart δ m) = 0 := by
  simp [nonconstantPart]

lemma isAdmissibleSubst_zero_nonconstantPart {δ : Fin j → PolydiscSeries j F} (hδ : IsIntegralConstantCoeffLtOne δ) : IsAdmissibleSubst 0 (nonconstantPart δ) := fun m =>
  ⟨fun I => by
    rw [nonconstantPart, map_sub, coeff_C]
    split_ifs with h
    · subst h; simp [coeff_zero_eq_constantCoeff_apply]
    · rw [sub_zero]; exact (hδ m).1 I,
   by simp [constantCoeff_nonconstantPart]⟩

lemma comp_eq_subst_nonconstantPart {δ : Fin j → PolydiscSeries j F} (hδ : IsIntegralConstantCoeffLtOne δ) {f : PolydiscSeries j F} (hf : HasBoundedCoeffs f) :
    comp δ f = subst (nonconstantPart δ) (comp (translateSubst fun m => constantCoeff (δ m)) f) := by
  set c : Fin j → F := fun m => constantCoeff (δ m) with hcdef
  have hc : InOpenUnitPolydisc c := fun m => (hδ m).2
  obtain ⟨ρ, h0, h1, hr⟩ := exists_lt_one_forall_norm_le hc
  have hA : IsAdmissibleSubst ρ (nonconstantPart δ) := isAdmissibleSubst_of_le (isAdmissibleSubst_zero_nonconstantPart hδ) h0
  have hR : IsAdmissibleSubst ρ (translateSubst c) := isAdmissibleSubst_translateSubst h1.le hr
  rw [← comp_eq_subst (constantCoeff_nonconstantPart δ), comp_comp hA hR h0 h1 hf]
  congr 1; funext m
  rw [translateSubst, comp_add hA h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, nonconstantPart]
  simp [hcdef]

variable {β : Fin j → PolydiscSeries j F} (hβ : ∀ m, HasBoundedCoeffs (β m)) {c : Fin j → F} (hc : InOpenUnitPolydisc c)
  (hfib : ∀ m, evalTsum c (β m) = constantCoeff (β m))
  {κ : F} (hκ : κ ≠ 0) {s : Fin j → PolydiscSeries j F} (hs0 : ∀ m, constantCoeff (s m) = 0)
include hβ hc hfib hκ hs0

lemma hasSubst_C_mul_recenterSubConstantCoeff : HasSubst fun a => C κ * recenterSubConstantCoeff β c a :=
  hasSubst_of_constantCoeff_zero fun a => by
    rw [map_mul, constantCoeff_recenterSubConstantCoeff hβ hc hfib, mul_zero]

lemma hasSubst_C_mul_subConstantCoeff : HasSubst fun a => C κ * subConstantCoeff β a :=
  hasSubst_of_constantCoeff_zero fun a => by rw [map_mul, constantCoeff_subConstantCoeff, mul_zero]

lemma comp_eq_self_iff_subst_nonconstantPart_eq {δ : Fin j → PolydiscSeries j F} (hδ : IsIntegralConstantCoeffLtOne δ) (hδc : ∀ m, constantCoeff (δ m) = c m) (m : Fin j) :
    comp δ (β m) = β m ↔ subst (nonconstantPart δ) (recenterSubConstantCoeff β c m) = subConstantCoeff β m := by
  have hcd : (fun m => constantCoeff (δ m)) = c := funext hδc
  have hS : HasSubst (nonconstantPart δ) := hasSubst_of_constantCoeff_zero (constantCoeff_nonconstantPart δ)
  rw [comp_eq_subst_nonconstantPart hδ (hβ m), hcd, recenterSubConstantCoeff, subConstantCoeff, subst_sub hS, subst_C]
  constructor
  · intro h; rw [h]
  · intro h; exact sub_left_injective h

lemma eq_add_subst_subConstantCoeff_of_comp_eq_self (hinv : ∀ m, subst (fun a => C κ * recenterSubConstantCoeff β c a) (s m) = X m)
    {δ : Fin j → PolydiscSeries j F} (hδ : IsIntegralConstantCoeffLtOne δ) (hδc : ∀ m, constantCoeff (δ m) = c m)
    (hdeck : ∀ m, comp δ (β m) = β m) (m : Fin j) :
    δ m = C (c m) + subst (fun a => C κ * subConstantCoeff β a) (s m) := by
  have hS : HasSubst (nonconstantPart δ) := hasSubst_of_constantCoeff_zero (constantCoeff_nonconstantPart δ)
  have h1 : ∀ a, subst (nonconstantPart δ) (C κ * recenterSubConstantCoeff β c a) = C κ * subConstantCoeff β a := fun a => by
    rw [subst_mul hS, subst_C, (comp_eq_self_iff_subst_nonconstantPart_eq hβ hc hfib hκ hs0 hδ hδc a).1 (hdeck a)]
  have h2 : nonconstantPart δ m = subst (fun a => C κ * subConstantCoeff β a) (s m) := by
    calc nonconstantPart δ m = subst (nonconstantPart δ) (X m) := (subst_X hS m).symm
      _ = subst (nonconstantPart δ) (subst (fun a => C κ * recenterSubConstantCoeff β c a) (s m)) := by rw [hinv]
      _ = _ := by
        rw [subst_comp_subst_apply (hasSubst_C_mul_recenterSubConstantCoeff hβ hc hfib hκ hs0) hS]
        simp only [h1]
  rw [← h2, nonconstantPart, hδc]; ring

lemma comp_subst_subConstantCoeff_eq_self (hinv2 : ∀ m, subst s (C κ * recenterSubConstantCoeff β c m) = X m)
    (hD : IsIntegralConstantCoeffLtOne fun m => C (c m) + subst (fun a => C κ * subConstantCoeff β a) (s m)) (m : Fin j) :
    comp (fun m => C (c m) + subst (fun a => C κ * subConstantCoeff β a) (s m)) (β m) = β m := by
  set D : Fin j → PolydiscSeries j F := fun m => C (c m) + subst (fun a => C κ * subConstantCoeff β a) (s m) with hDdef
  have hh := hasSubst_C_mul_subConstantCoeff hβ hc hfib hκ hs0
  have hD0 : ∀ m, constantCoeff (subst (fun a => C κ * subConstantCoeff β a) (s m)) = 0 := fun m =>
    constantCoeff_subst_eq_zero hh (fun a => by rw [map_mul, constantCoeff_subConstantCoeff, mul_zero]) (hs0 m)
  have hDc : ∀ m, constantCoeff (D m) = c m := fun m => by simp [hDdef, hD0 m]
  have hdz : nonconstantPart D = fun m => subst (fun a => C κ * subConstantCoeff β a) (s m) := by
    funext m; show D m - C (constantCoeff (D m)) = _; rw [hDc m]; simp [hDdef]
  refine (comp_eq_self_iff_subst_nonconstantPart_eq hβ hc hfib hκ hs0 hD hDc m).2 ?_
  have hS0 : HasSubst s := hasSubst_of_constantCoeff_zero hs0
  have hS : HasSubst (nonconstantPart D) := hasSubst_of_constantCoeff_zero (constantCoeff_nonconstantPart D)
  have h1 : subst (nonconstantPart D) (C κ * recenterSubConstantCoeff β c m) = C κ * subConstantCoeff β m := by
    rw [hdz, ← subst_comp_subst_apply hS0 hh, hinv2, subst_X hh]
  rw [subst_mul hS, subst_C] at h1
  have := congrArg (fun x => C κ⁻¹ * x) h1
  simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ] using this

end
end Desingularization.NonarchimedeanAnalysis.PolydiscRecentering

end NonconstantPart
