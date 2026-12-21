module

public import Desingularization.BoundedPowerSeries.PolydiscSeriesSupNorm

@[expose] public section

section SubstOrderBounds

open MvPowerSeries

universe u
namespace Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_eq_single_of_degree_eq_one {I : Fin j →₀ ℕ} (h : I.degree = 1) : ∃ m, I = Finsupp.single m 1 := by
  have hne : I ≠ 0 := by rintro rfl; simp at h
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hne
  have hm1 : 1 ≤ I m := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hm)
  have hle : Finsupp.single m 1 ≤ I := by
    intro i; by_cases hi : i = m
    · subst hi; simpa using hm1
    · simp [Ne.symm hi]
  have hsplit : I = Finsupp.single m 1 + (I - Finsupp.single m 1) := (add_tsub_cancel_of_le hle).symm
  have hdeg : (I - Finsupp.single m 1).degree = 0 := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  refine ⟨m, ?_⟩
  rw [hsplit, (Finsupp.degree_eq_zero_iff _).1 hdeg, add_zero]

variable [DecidableEq (Fin j)]

lemma hasOrderAtLeast_mono {n m : ℕ} {g : PolydiscSeries j P} (h : HasOrderAtLeast n g) (hm : m ≤ n) : HasOrderAtLeast m g :=
  fun J hJ => h J (lt_of_lt_of_le hJ hm)

lemma hasOrderAtLeast_zero (n : ℕ) : HasOrderAtLeast n (0 : PolydiscSeries j P) := fun J _ => by simp

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {f : PolydiscSeries j P} (h : constantCoeff f = 0) : HasOrderAtLeast 1 f := fun J hJ => by
  have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  subst this; rw [coeff_zero_eq_constantCoeff_apply, h]

lemma hasOrderAtLeast_one_X (m : Fin j) : HasOrderAtLeast 1 (X m : PolydiscSeries j P) := hasOrderAtLeast_one_of_constantCoeff_eq_zero (constantCoeff_X m)

lemma hasOrderAtLeast_monomialSubst {κ : Fin j → PolydiscSeries j P} (hκ : ∀ m, HasOrderAtLeast 1 (κ m)) (I : Fin j →₀ ℕ) :
    HasOrderAtLeast I.degree (monomialSubst κ I) := by
  induction I using Finsupp.induction with
  | zero => simpa [monomialSubst_zero] using (hasOrderAtLeast_zero_one : HasOrderAtLeast 0 (1 : PolydiscSeries j P))
  | single_add a b f _ _ ih =>
    rw [monomialSubst_add, monomialSubst_single, map_add, Finsupp.degree_single]
    have := ((hκ a).pow b).mul ih
    simpa using this

lemma hasOrderAtLeast_pow_sub_X_pow {κ : Fin j → PolydiscSeries j P} {d : ℕ} (hκ : ∀ m, HasOrderAtLeast 1 (κ m))
    (hE : ∀ m, HasOrderAtLeast d (κ m - X m)) (a : Fin j) (b : ℕ) :
    HasOrderAtLeast (b + d - 1) (κ a ^ b - X a ^ b) := by
  induction b with
  | zero => simp [hasOrderAtLeast_zero]
  | succ b ih =>
    have e : κ a ^ (b + 1) - X a ^ (b + 1) = (κ a ^ b - X a ^ b) * κ a + X a ^ b * (κ a - X a) := by ring
    rw [e]
    refine HasOrderAtLeast.add (hasOrderAtLeast_mono (ih.mul (hκ a)) (by omega)) ?_
    have := ((hasOrderAtLeast_one_X a).pow b).mul (hE a)
    exact hasOrderAtLeast_mono this (by omega)

lemma hasOrderAtLeast_monomialSubst_sub {κ : Fin j → PolydiscSeries j P} {d : ℕ} (hκ : ∀ m, HasOrderAtLeast 1 (κ m))
    (hE : ∀ m, HasOrderAtLeast d (κ m - X m)) (I : Fin j →₀ ℕ) :
    HasOrderAtLeast (I.degree + d - 1) (monomialSubst κ I - monomialSubst (fun m => X m) I) := by
  induction I using Finsupp.induction with
  | zero => simp [monomialSubst_zero, hasOrderAtLeast_zero]
  | single_add a b f _ _ ih =>
    rw [monomialSubst_add, monomialSubst_add, monomialSubst_single, monomialSubst_single, map_add, Finsupp.degree_single]
    have e : κ a ^ b * monomialSubst κ f - X a ^ b * monomialSubst (fun m => X m) f =
        κ a ^ b * (monomialSubst κ f - monomialSubst (fun m => X m) f) + (κ a ^ b - X a ^ b) * monomialSubst (fun m => X m) f := by
      ring
    rw [e]
    refine HasOrderAtLeast.add ?_ ?_
    · exact hasOrderAtLeast_mono (((hκ a).pow b).mul ih) (by omega)
    · exact hasOrderAtLeast_mono ((hasOrderAtLeast_pow_sub_X_pow hκ hE a b).mul (hasOrderAtLeast_monomialSubst (fun m => hasOrderAtLeast_one_X m) f)) (by omega)

theorem eq_X_of_subst_eq_self {κ β : Fin j → PolydiscSeries j P} (hκ0 : ∀ m, constantCoeff (κ m) = 0)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    (hfix : ∀ l, subst κ (β l) = β l) : κ = fun m => X m := by
  have hS : HasSubst κ := hasSubst_of_constantCoeff_zero hκ0
  have hSX : HasSubst (fun m => (X m : PolydiscSeries j P)) := hasSubst_of_constantCoeff_zero fun m => constantCoeff_X m
  have hκ1 : ∀ m, HasOrderAtLeast 1 (κ m) := fun m => hasOrderAtLeast_one_of_constantCoeff_eq_zero (hκ0 m)
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (β a) with hL
  set R : Fin j → PolydiscSeries j P := fun l => β l - C (constantCoeff (β l)) - ∑ m, C (L l m) * X m with hR
  have hR2 : ∀ l, HasOrderAtLeast 2 (R l) := by
    intro l J hJ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hJ with h0 | h1
    · have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
      subst this
      simp [hR, coeff_zero_eq_constantCoeff_apply]
    · obtain ⟨m', rfl⟩ := exists_eq_single_of_degree_eq_one h1
      simp only [hR, map_sub, map_sum, coeff_C_mul, coeff_X, coeff_C]
      rw [Finset.sum_eq_single m']
      · simp [hL]
      · intro m _ hm
        rw [if_neg (fun h => hm ((Finsupp.single_left_inj one_ne_zero).1 h).symm), mul_zero]
      · simp
  have hsubst : ∀ f : PolydiscSeries j P, subst κ f = MvPowerSeries.substAlgHom (R := P) hS f := fun f => by rw [coe_substAlgHom]
  have hkey : ∀ l, ∑ m, C (L l m) * (κ m - X m) + (subst κ (R l) - R l) = 0 := by
    intro l
    have hb : β l = C (constantCoeff (β l)) + ∑ m, C (L l m) * X m + R l := by simp only [hR]; ring
    have h := hfix l
    have hsR : subst κ (β l) = C (constantCoeff (β l)) + ∑ m, C (L l m) * κ m + subst κ (R l) := by
      conv_lhs => rw [hb]
      rw [hsubst, hsubst, map_add, map_add, map_sum]
      congr 2
      · exact (MvPowerSeries.substAlgHom (R := P) hS).commutes _
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, ← hsubst (X m), subst_X hS]
        congr 1
        exact (MvPowerSeries.substAlgHom (R := P) hS).commutes _
    rw [hsR] at h
    have e : ∑ m, C (L l m) * (κ m - X m) + (subst κ (R l) - R l) =
        (C (constantCoeff (β l)) + ∑ m, C (L l m) * κ m + subst κ (R l)) -
          (C (constantCoeff (β l)) + ∑ m, C (L l m) * X m + R l) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e, h, ← hb, sub_self]
  have hSR : ∀ d, (∀ m, HasOrderAtLeast d (κ m - X m)) → ∀ l, HasOrderAtLeast (d + 1) (subst κ (R l) - R l) := by
    intro d hE l J hJ
    have hRX : R l = subst (fun m => (X m : PolydiscSeries j P)) (R l) := by rw [subst_self]; rfl
    rw [map_sub]
    conv_lhs => arg 2; rw [hRX]
    rw [coeff_subst hS, coeff_subst hSX, ← finsum_sub_distrib (coeff_subst_finite hS _ _)
      (coeff_subst_finite hSX _ _)]
    refine finsum_eq_zero_of_forall_eq_zero fun I => ?_
    rw [← smul_sub]
    by_cases hI : I.degree < 2
    · rw [hR2 l I hI, zero_smul]
    · have := hasOrderAtLeast_monomialSubst_sub hκ1 hE I J (by omega)
      rw [map_sub] at this
      simp only [monomialSubst] at this
      rw [this, smul_zero]
  have ind : ∀ d, ∀ m, HasOrderAtLeast (d + 1) (κ m - X m) := by
    intro d
    induction d with
    | zero => intro m; exact hasOrderAtLeast_one_of_constantCoeff_eq_zero (by rw [map_sub, hκ0, constantCoeff_X, sub_zero])
    | succ d ih =>
      intro m J hJ
      by_cases hJd : J.degree < d + 1
      · exact ih m J hJd
      have hv : L.mulVec (fun m => coeff J (κ m - X m)) = 0 := by
        funext l
        have h := congrArg (coeff J) (hkey l)
        rw [map_add, hSR (d + 1) ih l J hJ, add_zero, map_sum, map_zero] at h
        simp only [coeff_C_mul] at h
        simpa [Matrix.mulVec, dotProduct] using h
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) m
  funext m
  ext J
  have := ind J.degree m J (by omega)
  rwa [map_sub, sub_eq_zero] at this

end
end Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism

end SubstOrderBounds

section IsometryMap

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialSubst_map (g : P →+* P) (τ : Fin j → PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    monomialSubst (fun m => map g (τ m)) I = map g (monomialSubst τ I) := by
  simp [monomialSubst, Finsupp.prod, map_prod, map_pow]

lemma hasBoundedCoeffs_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    HasBoundedCoeffs (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma hasIntegralCoeffs_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : PolydiscSeries j P} (hf : HasIntegralCoeffs f) :
    HasIntegralCoeffs (map g f) := fun I => by rw [coeff_map, hg]; exact hf I

theorem map_comp [CompleteSpace P] (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → PolydiscSeries j P}
    (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    map g (comp τ f) = comp (fun m => map g (τ m)) (map g f) := by
  have hc : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).map_tsum g hc]
  congr 1
  funext I
  rw [map_mul, monomialSubst_map, coeff_map, coeff_map]

lemma evalTsum_zero (f : PolydiscSeries j P) : evalTsum (fun _ => (0 : P)) f = constantCoeff f := by
  unfold evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Finsupp.prod, Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)]),
      mul_zero]

lemma constantCoeff_comp [CompleteSpace P] {ρ : ℝ} {τ : Fin j → PolydiscSeries j P} (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    constantCoeff (comp τ f) = evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, evalTsum_comp hτ hρ0 hρ1 (fun _ => by simpa using hρ0) hf]
  simp only [evalTsum_zero]

lemma norm_evalTsum_eq_one [CompleteSpace P] {F : PolydiscSeries j P} (hF : HasIntegralCoeffs F) (h1 : ‖constantCoeff F‖ = 1)
    {a : Fin j → P} (ha : InOpenUnitPolydisc a) : ‖evalTsum a F‖ = 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_forall_norm_le ha
  have hb : HasBoundedCoeffs F := ⟨1, hF⟩
  have hg : IsCoeffBoundedPow ρ 1 1 (F - C (constantCoeff F)) := by
    refine isCoeffBoundedPow_of_hasOrderAtLeast (fun J => ?_) (fun J hJ => ?_) hρ0
    · rw [map_sub, coeff_C]
      split_ifs with h
      · subst h; simp [coeff_zero_eq_constantCoeff_apply]
      · simpa using hF J
    · have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
      subst this; simp [coeff_zero_eq_constantCoeff_apply]
  have he := norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ zero_le_one hg
  have hsplit : evalTsum a F = constantCoeff F + evalTsum a (F - C (constantCoeff F)) := by
    rw [evalTsum_sub ha hb (hasBoundedCoeffs_C _), evalTsum_C]; ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; linarith), h1]
  exact max_eq_left (by linarith)

theorem isPolydiscAutomorphism_comp [CompleteSpace P] {τ σ' : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) (hσ : IsPolydiscAutomorphism σ') :
    IsPolydiscAutomorphism (fun m => comp τ (σ' m)) := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 h21
  have ha1' := isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)
  have ha2' := isAdmissibleSubst_of_le ha2 (le_max_right ρ1 ρ2)
  have hc := isAdmissibleSubst_comp ha1' ha2' hρ0 hρ1.le
  refine isPolydiscAutomorphism_of_isAdmissibleSubst hρ1 hc ?_
  rw [jacobian_comp ha1' ha2' hρ0 hρ1, map_mul,
    constantCoeff_comp ha1' hρ0 hρ1 (hasIntegralCoeffs_jacobian fun m => (ha2' m).1).hasBoundedCoeffs, norm_mul, hτ.2, mul_one]
  exact norm_evalTsum_eq_one (hasIntegralCoeffs_jacobian fun m => (ha2' m).1) hσ.2 fun m => (hτ.1 m).2

lemma isPolydiscAutomorphism_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) :
    IsPolydiscAutomorphism (fun m => map g (τ m)) := by
  refine ⟨fun m => ⟨hasIntegralCoeffs_map g hg (hτ.1 m).1, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg]
    exact (hτ.1 m).2
  · have : jacobian (fun m => map g (τ m)) = map g (jacobian τ) := by
      simp only [jacobian, RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      simp only [coeff_formalPartialDeriv, coeff_map, map_mul, map_natCast]
    rw [this, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg]
    exact hτ.2

end
end Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism

end IsometryMap
