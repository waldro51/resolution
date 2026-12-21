module

public import Desingularization.PowerSeriesOrder.AlgebraicIndependentPowers
public import Desingularization.LogResolution.IsometricExtensions.CoefficientReduction
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeries

@[expose] public section

section SupNormReduction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  obtain hS := hf 1 one_pos
  refine ⟨1 + ∑ I ∈ hS.toFinset, ‖coeff I f‖, fun I => ?_⟩
  by_cases h : 1 ≤ ‖coeff I f‖
  · have hI : I ∈ hS.toFinset := by simpa using h
    have := Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI
    linarith
  · have := Finset.sum_nonneg (s := hS.toFinset) (fun I _ => norm_nonneg (coeff I f))
    linarith [not_le.1 h]

lemma supNorm_lt_one_of_reduction_eq_zero {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hi : CoeffNormLeOne f) (h0 : reduction f = 0) :
    Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  classical
  have hlt := (reduction_eq_zero_iff hi).1 h0
  obtain hS := hf (1 / 2) (by norm_num)
  by_cases hne : hS.toFinset.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := hS.toFinset.exists_max_image (fun I => ‖coeff I f‖) hne
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (by positivity) fun I => ?_)
      (max_lt (by norm_num) (hlt I₀))
    by_cases h : 1 / 2 ≤ ‖coeff I f‖
    · exact le_max_of_le_right (hI₀ I (by simpa using h))
    · exact le_max_of_le_left (le_of_lt (not_le.1 h))
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    by_contra h
    exact hne ⟨I, by simpa using (le_of_lt (not_le.1 h))⟩

lemma exists_mvPolynomial_eq_reduction {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hi : CoeffNormLeOne f) :
    ∃ W : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q), (W : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) = reduction f := by
  classical
  have hfin : (Function.support fun I => coeff I (reduction f)).Finite := by
    apply (hf 1 one_pos).subset
    intro I hI
    simp only [Function.mem_support, coeff_reduction hi] at hI
    exact le_of_eq ((FiberSystems.ReductionSpanFiltration.residue_ne_zero_iff_norm_eq_one _).1 hI).symm
  refine ⟨∑ I ∈ hfin.toFinset, MvPolynomial.monomial I (coeff I (reduction f)), ?_⟩
  ext I
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp at h; exact h.symm

lemma aeval_coe_mvPowerSeries {κ : Type u} [Field κ] {ι : Type} (V : ι → MvPolynomial (Fin m) κ)
    (G : MvPolynomial ι κ) :
    MvPolynomial.aeval (fun i => (V i : MvPowerSeries (Fin m) κ)) G =
      ((MvPolynomial.aeval V G : MvPolynomial (Fin m) κ) : MvPowerSeries (Fin m) κ) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [MvPowerSeries.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}

theorem supNorm_eq_of_algebraicIndependent_reduction (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) {T : Type u} [CommRing T] [Algebra Q T]
    (Ψ₁ Ψ₂ : T →ₐ[Q] MvPowerSeries (Fin m) Q)
    (hR : ∀ x, Desingularization.NonarchimedeanAnalysis.IsRestricted (Ψ₁ x)) (hB : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ₂ x)) (hle : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₂ x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ x))
    (y : Fin m → T) (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ (y l)) ≤ 1)
    (hind : AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) fun l => reduction (Ψ₂ (y l))) (x : T) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ x) = Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₂ x) := by
  classical
  refine le_antisymm ?_ (hle x)
  by_contra hlt
  push Not at hlt
  have hB1 : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ₁ x) := fun x => hasBoundedCoeffs_of_isRestricted (hR x)
  set N := Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ x) with hN
  have hN0 : 0 < N := lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hlt
  obtain ⟨d, hd⟩ := honto N⁻¹ (inv_nonneg.2 hN0.le)
  set x' := d • x with hx'
  have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ x') = 1 := by
    rw [hx', map_smul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hB1 x), hd, inv_mul_cancel₀ hN0.ne']
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₂ x') < 1 := by
    rw [hx', map_smul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hB x), hd]
    calc N⁻¹ * Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₂ x) < N⁻¹ * N := mul_lt_mul_of_pos_left hlt (inv_pos.2 hN0)
      _ = 1 := inv_mul_cancel₀ hN0.ne'
  have hi1 : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ x) ≤ 1 → CoeffNormLeOne (Ψ₁ x) := fun x h => (coeffNormLeOne_iff_supNorm_le_one (hB1 x)).2 h
  have hi2 : ∀ x, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ₁ x) ≤ 1 → CoeffNormLeOne (Ψ₂ x) := fun x h =>
    (coeffNormLeOne_iff_supNorm_le_one (hB x)).2 ((hle x).trans h)
  have hx'2 : reduction (Ψ₂ x') = 0 := (reduction_eq_zero_iff ((coeffNormLeOne_iff_supNorm_le_one (hB x')).2 h2.le)).2
    fun I => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB x') I) h2
  have hredx : reduction (Ψ₁ x') ≠ 0 := by
    intro h0
    have := supNorm_lt_one_of_reduction_eq_zero (hR x') (hi1 x' h1.le) h0
    linarith
  obtain ⟨F, hF⟩ := exists_mvPolynomial_eq_reduction (hR x') (hi1 x' h1.le)
  choose W hW using fun l => exists_mvPolynomial_eq_reduction (hR (y l)) (hi1 (y l) (hy l))
  have hF0 : F ≠ 0 := by
    rintro rfl; apply hredx; rw [← hF]; simp
  refine Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.false_of_relations_map_to_cons_zero W F hF0 (fun l => reduction (Ψ₂ (y l))) hind ?_
  intro G hG
  obtain ⟨G', hG'⟩ := MvPolynomial.map_surjective (IsLocalRing.residue (normValuationSubring Q))
    IsLocalRing.residue_surjective G
  set u : Fin (m + 1) → T := Fin.cons x' y with hu
  have hu1 : ∀ i, CoeffNormLeOne (Ψ₁ (u i)) := fun i =>
    Fin.cases (by simpa [hu] using hi1 x' h1.le) (fun l => by simpa [hu] using hi1 (y l) (hy l)) i
  have hu2 : ∀ i, CoeffNormLeOne (Ψ₂ (u i)) := fun i =>
    Fin.cases (by simpa [hu] using hi2 x' h1.le) (fun l => by simpa [hu] using hi2 (y l) (hy l)) i
  set X := MvPolynomial.aeval u (G'.map (normValuationSubring Q).subtype) with hX
  have e1 : Ψ₁ X = MvPolynomial.aeval (fun i => Ψ₁ (u i)) (G'.map (normValuationSubring Q).subtype) :=
    MvPolynomial.comp_aeval_apply (f := u) Ψ₁ _
  have e2 : Ψ₂ X = MvPolynomial.aeval (fun i => Ψ₂ (u i)) (G'.map (normValuationSubring Q).subtype) :=
    MvPolynomial.comp_aeval_apply (f := u) Ψ₂ _
  obtain ⟨hI1, hr1⟩ := reduction_aeval hu1 G'
  obtain ⟨hI2, hr2⟩ := reduction_aeval hu2 G'
  rw [← e1] at hI1 hr1
  rw [← e2] at hI2 hr2
  have hfun1 : (fun i => reduction (Ψ₁ (u i))) = fun i =>
      (((Fin.cons F W : Fin (m + 1) → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) i :
        MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) := by
    funext i; refine Fin.cases ?_ (fun l => ?_) i
    · simp [hu, hF]
    · simp [hu, hW]
  have hX1 : reduction (Ψ₁ X) = 0 := by
    rw [hr1, hG', hfun1, aeval_coe_mvPowerSeries, hG]; simp
  have hX1' := supNorm_lt_one_of_reduction_eq_zero (hR X) hI1 hX1
  have hX2 : reduction (Ψ₂ X) = 0 := (reduction_eq_zero_iff hI2).2 fun I =>
    lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB X) I) (lt_of_le_of_lt (hle X) hX1')
  rw [hr2, hG'] at hX2
  have hfun2 : (fun i => reduction (Ψ₂ (u i))) =
      (Fin.cons 0 (fun l => reduction (Ψ₂ (y l))) : Fin (m + 1) → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) := by
    funext i; refine Fin.cases ?_ (fun l => ?_) i
    · simp [hu, hx'2]
    · simp [hu]
  rw [hfun2] at hX2
  exact hX2

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift

end SupNormReduction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_aeval {ι : Type} {y : ι → MvPowerSeries (Fin m) P} (hy : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l))
    (G : MvPolynomial ι P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simpa [MvPowerSeries.algebraMap_apply] using Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := Fin m) c
  | add f g hf hg => rw [map_add]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add hf hg
  | mul_X f i hf => rw [map_mul, MvPolynomial.aeval_X]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul hf (hy i)

theorem algebraicIndependent_reduction_of_norm_coeff_le {y : Fin m → MvPowerSeries (Fin m) P} (hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l))
    (hi : ∀ l, CoeffNormLeOne (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) fun l => reduction (y l) := by
  classical
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro G hG
  by_contra hne
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective (IsLocalRing.residue (normValuationSubring P))
    IsLocalRing.residue_surjective G
  obtain ⟨hI, hr0⟩ := reduction_aeval hi G'
  rw [hG] at hr0
  have hlt := supNorm_lt_one_of_reduction_eq_zero (isRestricted_aeval hr _) hI hr0
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, (G'.map (IsLocalRing.residue (normValuationSubring P))).coeff I₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPolynomial.ext _ _ (by simpa using h))
  rw [MvPolynomial.coeff_map, FiberSystems.ReductionSpanFiltration.residue_ne_zero_iff_norm_eq_one] at hI₀
  have := hg (G'.map (normValuationSubring P).subtype) I₀
  rw [MvPolynomial.coeff_map] at this
  simp only [ValuationSubring.coe_subtype] at this
  rw [hI₀] at this
  linarith

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {m : ℕ}

def unitBallHom (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : normValuationSubring P →+* normValuationSubring Q where
  toFun a := ⟨i a, mem_normValuationSubring.2 (by rw [hi]; exact mem_normValuationSubring.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomUnitBallHom (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : IsLocalHom (unitBallHom i hi) where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    rw [← hi]; exact ha

noncomputable def residueFieldMap (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField Q :=
  IsLocalRing.ResidueField.map (unitBallHom i hi)

lemma reduction_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) :
    reduction (MvPowerSeries.map i f) = MvPowerSeries.map (residueFieldMap i hi) (reduction f) := by
  have hf' : CoeffNormLeOne (MvPowerSeries.map i f) := fun I => by rw [coeff_map, hi]; exact hf I
  ext I
  rw [coeff_reduction hf', coeff_map (residueFieldMap i hi), coeff_reduction hf]
  unfold residueFieldMap
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

lemma hasIntegralCoeffs_pow {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) : ∀ q : ℕ, CoeffNormLeOne (f ^ q)
  | 0 => by simpa using coeffNormLeOne_C (P := P) (m := m) (c := 1) (by simp)
  | q + 1 => by rw [pow_succ]; exact coeffNormLeOne_mul (hasIntegralCoeffs_pow hf q) hf

lemma reduction_pow {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) (q : ℕ) : reduction (f ^ q) = reduction f ^ q := by
  induction q with
  | zero => simp [reduction_one]
  | succ q ih => rw [pow_succ, reduction_mul (hasIntegralCoeffs_pow hf q) hf, ih, pow_succ]

theorem algebraicIndependent_reduction_map_pow (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {y : Fin m → MvPowerSeries (Fin m) P}
    (hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hint : ∀ l, CoeffNormLeOne (y l))
    (hg : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    {q : ℕ} (hq : 0 < q) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) fun l => reduction (MvPowerSeries.map i (y l ^ q)) := by
  have h1 := Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.algebraicIndependent_map (residueFieldMap i hi) _ (Desingularization.FiniteGeneration.AlgebraicIndependenceOfPowers.algebraicIndependent_pow _ (algebraicIndependent_reduction_of_norm_coeff_le hr hint hg) hq)
  have e : (fun l => reduction (MvPowerSeries.map i (y l ^ q))) =
      fun l => MvPowerSeries.map (residueFieldMap i hi) (reduction (y l) ^ q) := by
    funext l; rw [reduction_map i hi (hasIntegralCoeffs_pow (hint l) q), reduction_pow (hint l)]
  rw [e]; exact h1

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift
