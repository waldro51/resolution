module

public import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismComp

@[expose] public section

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
