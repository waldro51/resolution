module

public import Desingularization.PowerSeriesOrder.AlgebraicIndependentPowers
public import Desingularization.LogResolution.IsometricExtensions.CoefficientReduction
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeries
public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
public import Desingularization.BoundedPowerSeries.ImagesClosure

@[expose] public section

section UnitBallResidueMap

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

end UnitBallResidueMap

section SubstitutionFiber

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {P : Type u} [NormedField P]

lemma isSupported_finset_prod {σ ι : Type} [DecidableEq σ] [DecidableEq ι] (s : Finset ι) (n : ι → ℕ)
    (g : ι → MvPowerSeries σ P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (n i) (g i)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (∑ i ∈ s, n i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_subst_eq_zero {j : ℕ} {τ : Type} {w : Fin j → MvPowerSeries (Fin j) P}
    (hw0 : ∀ i, constantCoeff (w i) = 0) (hjac : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) ≠ 0)
    {ρ : Fin j → MvPowerSeries τ P} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hs : ∀ i, subst ρ (w i) = 0) : ρ = 0 := by
  classical
  have ha : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (w a) with hLdef
  have hL : L.det ≠ 0 := by
    have : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w) = L.det := by
      unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp [hLdef, RingHom.mapMatrix_apply, Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply,
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
    rwa [this] at hjac
  suffices H : ∀ d : ℕ, ∀ l J, J.degree = d → coeff J (ρ l) = 0 by
    funext l; ext J; simpa using H _ l J rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro l J hJ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 hJ
    subst this
    simpa [coeff_zero_eq_constantCoeff_apply] using hρ0 l
  · have hsupp : ∀ s, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast d (ρ s) := fun s J' hJ' => IH _ hJ' s J' rfl
    have key : ∀ i, ∑ l, L i l * coeff J (ρ l) = 0 := by
      intro i
      have h := congrArg (coeff J) (hs i)
      rw [coeff_subst ha, map_zero] at h
      rw [← h]
      symm
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun l => Finsupp.single l 1) ?_]
      · rw [Finset.sum_image (fun a _ b _ hab => Finsupp.single_left_injective one_ne_zero hab)]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [hLdef, Finsupp.prod_single_index, smul_eq_mul]
      · intro D hD
        simp only [Function.mem_support, ne_eq] at hD
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        rw [Finsupp.range_single_one]
        show D.degree = 1
        by_contra hD1
        apply hD
        rcases Nat.lt_or_gt_of_ne hD1 with h0 | h2
        · have : D = 0 := (Finsupp.degree_eq_zero_iff D).1 (by omega)
          subst this
          simp [coeff_zero_eq_constantCoeff_apply, hw0 i]
        · have hS := isSupported_finset_prod D.support (fun s => d * D s) (fun s => ρ s ^ D s)
            (fun s _ => (hsupp s).pow (D s))
          rw [← Finset.mul_sum, ← Finsupp.degree_apply] at hS
          have : coeff J (D.prod fun s e => ρ s ^ e) = 0 := hS J (by
            rw [hJ]
            calc d = d * 1 := (mul_one d).symm
              _ < d * D.degree := Nat.mul_lt_mul_of_pos_left h2 hd)
          rw [this, smul_zero]
    have hv := Matrix.eq_zero_of_mulVec_eq_zero hL (v := fun l => coeff J (ρ l))
      (by funext i; simpa [Matrix.mulVec, dotProduct] using key i)
    exact congrFun hv l

end

section
variable {R : Type u} [CommRing R]

theorem subst_eq_subst_fiber {n j : ℕ} {τ : Type} (ρ : Fin n → MvPowerSeries τ R)
    (h0 : ∀ l, constantCoeff (ρ l) = 0) (hb : ∀ l : Fin n, (l : ℕ) < j → ρ l = 0)
    (f : MvPowerSeries (Fin n) R) :
    subst ρ f = subst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => ρ v.1) (restrictToFiber (j := j) f) := by
  classical
  have ha : HasSubst ρ := hasSubst_of_constantCoeff_zero h0
  have hb' : HasSubst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => ρ v.1) := hasSubst_of_constantCoeff_zero fun v => h0 _
  ext e
  rw [coeff_subst ha, coeff_subst hb']
  set g := fun D : Fin n →₀ ℕ => coeff D f • coeff e (D.prod fun s k => ρ s ^ k) with hg
  have hinj : Function.Injective (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  have hsupp : Function.support g ⊆ Set.range (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) := by
    intro D hD
    by_contra hnot
    apply hD
    have hns : ¬ ((D.support : Set (Fin n)) ⊆ Set.range (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) :=
      fun hsub => hnot ⟨_, Finsupp.mapDomain_comapDomain _ Subtype.val_injective D hsub⟩
    obtain ⟨s, hs, hsn⟩ := Set.not_subset.1 hns
    have hsj : (s : ℕ) < j := by
      by_contra h; exact hsn ⟨⟨s, not_lt.1 h⟩, rfl⟩
    have hs' : s ∈ D.support := hs
    simp only [hg]
    rw [Finsupp.prod, Finset.prod_eq_zero hs' (by rw [hb s hsj, zero_pow (Finsupp.mem_support_iff.1 hs')]),
      map_zero, smul_zero]
  calc ∑ᶠ D, g D = ∑ᶠ D ∈ Set.univ, g D := (finsum_mem_univ g).symm
    _ = ∑ᶠ D ∈ Set.univ ∩ Function.support g, g D := (finsum_mem_inter_support g _).symm
    _ = ∑ᶠ D ∈ Set.range (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)) ∩
          Function.support g, g D := by
        rw [Set.univ_inter, Set.inter_eq_right.2 hsupp]
    _ = ∑ᶠ D ∈ Set.range (Finsupp.mapDomain (M := ℕ) (Subtype.val : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Fin n)), g D :=
        finsum_mem_inter_support g _
    _ = ∑ᶠ E, g (Finsupp.mapDomain Subtype.val E) := finsum_mem_range hinj
    _ = _ := by
        refine finsum_congr fun E => ?_
        simp only [hg]
        rw [Finsupp.prod_mapDomain_index_inj Subtype.val_injective]
        rfl

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem supNorm_subst_le {ι τ : Type} [Fintype ι] {a : ι → MvPowerSeries τ Q}
    (ha1 : ∀ i, CoeffNormLeOne (a i)) (ha0 : ∀ i, constantCoeff (a i) = 0) {g : MvPowerSeries ι Q}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a g) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a g) ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
  have h := fun e => Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_subst_le_of_norm_coeff_le_one (fun i I => ha1 i I) ha0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g)
    (fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg I) e
  exact ⟨⟨_, h⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g) h⟩

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift

end SubstitutionFiber

section LiftCoordinateSeries

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {Q : Type u} [NormedField Q] {n j : ℕ}

lemma fiberAt_zero_eq_restrictToFiber (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiberAt hj (0 : Fin j → Q) f = restrictToFiber (j := j) f := by
  classical
  ext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum 0 (fiberCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · rw [Finsupp.prod_zero_index, mul_one]
    show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
    rw [Finsupp.mapDomain_zero, zero_add]
  · intro I' hI'
    obtain ⟨m, hm⟩ : ∃ m, m ∈ I'.support := by
      by_contra h; push Not at h; exact hI' (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)]),
      mul_zero]

lemma restrictToFiber_map {R S : Type u} [CommRing R] [CommRing S] (i : R →+* S) (f : MvPowerSeries (Fin n) R) :
    restrictToFiber (j := j) (MvPowerSeries.map i f) = MvPowerSeries.map i (restrictToFiber (j := j) f) := by
  ext I; rw [coeff_map]; exact coeff_map i _ f

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

noncomputable def liftCoordSeries (Y : DescentLevel p η t j hj κ) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P := fun l => subst Y.T.lift (Y.c l)

lemma hasSubst_liftSeries (Y : DescentLevel p η t j hj κ) : HasSubst Y.T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (Y.T.lift_int a).2
lemma hasSubst_of_descentLevel (Y : DescentLevel p η t j hj κ) : HasSubst Y.c :=
  hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma constantCoeff_liftCoordSeries (Y : DescentLevel p η t j hj κ) (l : Fin n) : constantCoeff (liftCoordSeries Y l) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_liftSeries Y) (fun a => (Y.T.lift_int a).2) (Y.c_int l).2

lemma coeffNormLeOne_liftCoordSeries (Y : DescentLevel p η t j hj κ) (l : Fin n) : CoeffNormLeOne (liftCoordSeries Y l) := fun I =>
  Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_subst_le_of_norm_coeff_le_one (fun a I => (Y.T.lift_int a).1 I) (fun a => (Y.T.lift_int a).2)
    zero_le_one (fun I => (Y.c_int l).1 I) I

lemma hasSubst_liftCoordSeries (Y : DescentLevel p η t j hj κ) : HasSubst (liftCoordSeries Y) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_liftCoordSeries Y)

lemma hull_expansion_eq_subst_liftCoordSeries (Y : DescentLevel p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (h : Y.S.M) :
    Y.T.H.ex ⟨h, trivial⟩ = subst (liftCoordSeries Y) (Y.S.Φ h) := by
  obtain ⟨hx, he⟩ := htj h
  rw [← Y.T.lift_L h, ← he]
  have := Y.taylor_eq_subst_coordSeries_taylorCompleted ⟨η h, hx⟩ (Y.T.L_le h)
  rw [show (⟨η (h : K), Y.T.L_le h⟩ : Y.T.KK) = ⟨((⟨η h, hx⟩ : Y.KKj) : P), Y.T.L_le h⟩ from rfl, this]
  exact subst_comp_subst_apply (hasSubst_of_descentLevel Y) (hasSubst_liftSeries Y) _

lemma liftCoordSeries_eq_zero_of_lt (Y : DescentLevel p η t j hj κ) (l : Fin n) (hl : (l : ℕ) < j) : liftCoordSeries Y l = 0 := by
  have hX : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
    hasSubst_of_constantCoeff_zero fun m => by simp
  have hz := eq_zero_of_subst_eq_zero (w := Y.w) (fun i => (Y.st.quot.1 i).2) Y.st.quot.2.1.1
    (ρ := fun b : Fin j => liftCoordSeries Y (Fin.castLE hj b)) (fun b => constantCoeff_liftCoordSeries Y _) (fun i => by
      have h1 := Y.T.lift_st i
      rw [Y.w_eq i, subst_comp_subst_apply (hasSubst_of_descentLevel Y) (hasSubst_liftSeries Y)] at h1
      change subst (liftCoordSeries Y) (subst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (Y.w i)) = 0 at h1
      rw [subst_comp_subst_apply hX (hasSubst_liftCoordSeries Y)] at h1
      simpa only [subst_X (hasSubst_liftCoordSeries Y)] using h1)
  have := congrFun hz ⟨l, hl⟩
  simpa using this

lemma hull_expansion_eq_subst_restrictToFiber (Y : DescentLevel p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (h : Y.S.M) :
    Y.T.H.ex ⟨h, trivial⟩ = subst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => liftCoordSeries Y v.1) (restrictToFiber (j := j) (Y.S.Φ h)) :=
  (hull_expansion_eq_subst_liftCoordSeries Y htj h).trans (subst_eq_subst_fiber _ (constantCoeff_liftCoordSeries Y) (liftCoordSeries_eq_zero_of_lt Y) _)

lemma norm_coeff_restrictToFiber_seriesMap_le (Y : DescentLevel p η t j hj κ) (h : Y.S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (restrictToFiber (j := j) (Y.S.Φ h))‖ ≤ ‖η h‖ :=
  Y.S.vc.contr h _

theorem supNorm_hull_combination_le_restrictToFiber (Y : DescentLevel p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (E : BigIsometricExtension k P) {r : ℕ}
    (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩)) ≤
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  set a : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun v => MvPowerSeries.map (E.i : P →+* E.Q) (liftCoordSeries Y v.1) with ha
  have ha0 : ∀ v, constantCoeff (a v) = 0 := fun v => by
    simp [ha, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_liftCoordSeries]
  have ha1 : ∀ v, CoeffNormLeOne (a v) := fun v I => by
    simp only [ha, coeff_map]; rw [hiso]; exact coeffNormLeOne_liftCoordSeries Y _ I
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hρv : HasSubst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => liftCoordSeries Y v.1) := hasSubst_of_constantCoeff_zero fun v => constantCoeff_liftCoordSeries Y _
  have heq : (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩)) =
      subst a (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
    rw [← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, coe_substAlgHom hs, hull_expansion_eq_subst_restrictToFiber Y htj, map_subst hρv]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨‖η (h s)‖, fun I => ?_⟩
    rw [coeff_map, hiso]; exact norm_coeff_restrictToFiber_seriesMap_le Y _ I
  refine ⟨hb, ?_⟩
  rw [heq]
  exact (supNorm_subst_le ha1 ha0 hb).2

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift

end LiftCoordinateSeries

section TensorLift

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.DeckTransformations.HullTensorLift

section
variable {k : Type u} [Field k] {P Q : Type u} [NormedField P] [NormedField Q] [Algebra k P]
  [Algebra k Q] {σ : Type}

noncomputable def mapAlgHom (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q :=
  { MvPowerSeries.map (i : P →+* Q) with
    commutes' := fun c => by
      simp [MvPowerSeries.algebraMap_apply, map_C] }

lemma exists_eq_sum_tmul {B : Type u} [CommRing B] [Algebra k B] (x : Q ⊗[k] B) :
    ∃ (r : ℕ) (c : Fin r → Q) (h : Fin r → B), x = ∑ s, c s ⊗ₜ[k] h s := by
  classical
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset x
  refine ⟨F.card, fun s => (F.equivFin.symm s).1.1, fun s => (F.equivFin.symm s).1.2, ?_⟩
  rw [hF, ← Finset.sum_coe_sort F]
  exact (Equiv.sum_comp F.equivFin.symm (fun i => i.1.1 ⊗ₜ[k] i.1.2)).symm

noncomputable def tensorLift {B : Type u} [CommRing B] [Algebra k B] (g : B →ₐ[k] MvPowerSeries σ Q) :
    Q ⊗[k] B →ₐ[Q] MvPowerSeries σ Q :=
  Algebra.TensorProduct.lift (Algebra.ofId Q (MvPowerSeries σ Q)) g fun _ _ => Commute.all _ _

lemma tensorLift_sum_tmul {B : Type u} [CommRing B] [Algebra k B] (g : B →ₐ[k] MvPowerSeries σ Q) {r : ℕ}
    (c : Fin r → Q) (h : Fin r → B) :
    tensorLift g (∑ s, c s ⊗ₜ[k] h s) = ∑ s, c s • g (h s) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tensorLift, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type}

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ Q) := fun ε hε => by
  apply Set.finite_empty.subset
  intro I hI
  simp only [Set.mem_setOf_eq, map_zero, norm_zero] at hI
  exact absurd hI (not_le.2 hε)

lemma isRestricted_finset_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → MvPowerSeries σ Q)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isRestricted_map {P : Type u} [NormedField P] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map i f) := fun ε hε => by
  simpa [coeff_map, hi] using hf ε hε

lemma isRestricted_sum_smul_map {P : Type u} [NormedField P] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {r : ℕ}
    (c : Fin r → Q) (F : Fin r → MvPowerSeries σ P) (hF : ∀ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (F s)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • MvPowerSeries.map i (F s)) := by
  classical
  exact isRestricted_finset_sum _ _ fun s _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_smul _ (isRestricted_map i hi (hF s))

end
end Desingularization.LogResolution.DeckTransformations.HullTensorLift

end TensorLift
