module

public import Desingularization.LogResolution.AdditivePolynomials.ExtendFiberByZero
public import Desingularization.LogResolution.AdditivePolynomials.FiberSupNorm
public import Desingularization.LogResolution.UniformizationStates.OrthonormalFamily

@[expose] public section

section OrthonormalCombinationBasis

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

lemma sum_smul_expansion_eq_zero_of_sum_mul_eq_zero (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {d : ℕ} (h' : Fin d → Y.S.M) (A : Fin d → Y.Kj) (h0 : ∑ l, (A l : P) * η (h' l) = 0) :
    ∑ l, (A l : P) • Y.Hj.ex (h' l) = 0 := by
  have hfib : ∑ l, (A l : P) • restrictToFiber (j := j) (Y.S.Φ (h' l)) = 0 := by
    ext I
    have := RootComponentDecomposition.norm_coeff_sum_smul_restrictToFiber_le Y hT1 hT2 hT3 h' A I
    rw [h0, norm_zero] at this
    rw [norm_le_zero_iff.1 this, map_zero]
  obtain ⟨e, Ψ, ⟨c, hcA, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  have hs := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.isIntegralZeroConst_of_isPolydiscAutomorphism hcA hc0
  obtain ⟨G, hG, h1, -⟩ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.exists_integral_subst_inverse_of_norm_det_eq_one c hs.1 hs.2
  have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hc0
  have e1 : subst c (∑ l, (A l : P) • Y.Hj.ex (h' l)) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom hsub, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom, hcΨ]
    ext I
    have := congrArg (coeff (Finsupp.mapDomain e I)) hfib
    simp only [map_sum, MvPowerSeries.coeff_smul, map_zero] at this ⊢
    simp only [hΨ]
    exact this
  have := h1 (∑ l, (A l : P) • Y.Hj.ex (h' l))
  rw [e1, ← MvPowerSeries.coe_substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hG.2),
    map_zero] at this
  exact this.symm

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_orthonormal_combination_basis (K₀ : Subfield Ω) (hK : Desingularization.AbsorbingWords.SphericallyComplete K₀)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r) {ι : Type*} (T : Finset ι) (f : ι → Ω) :
    ∃ (d : ℕ) (h' : Fin d → ι) (A : Matrix (Fin d) (Fin d) K₀),
      (∀ b, ‖∑ l, (A b l : Ω) * f (h' l)‖ = 1) ∧
      ClosureOfAdjoinRange.IsOrthonormalFamily K₀ (fun b => ∑ l, (A b l : Ω) * f (h' l)) ∧
      ∀ h ∈ T, ∃ β : Fin d → K₀, f h = ∑ b, (β b : Ω) * ∑ l, (A b l : Ω) * f (h' l) := by
  classical
  set s : Set Ω := f '' (T : Set ι) with hs
  obtain ⟨B, hBs, hspan, hli⟩ := exists_linearIndependent K₀ s
  have hBfin : B.Finite := (T.finite_toSet.image f).subset hBs
  set d := hBfin.toFinset.card
  let enum : Fin d ≃ hBfin.toFinset := hBfin.toFinset.equivFin.symm
  have hmem : ∀ i : Fin d, ((enum i : Ω)) ∈ s := fun i => hBs ((hBfin.mem_toFinset).1 (enum i).2)
  choose h' hh'T hh' using fun i => (hmem i)
  set w : Fin d → Ω := fun i => f (h' i) with hw
  have hwe : ∀ i, w i = (enum i : Ω) := fun i => hh' i
  have hwli : LinearIndependent K₀ w := by
    have : w = (Subtype.val : B → Ω) ∘ fun i => ⟨(enum i : Ω), (hBfin.mem_toFinset).1 (enum i).2⟩ := by
      funext i; exact hwe i
    rw [this]
    refine hli.comp _ fun i i' hii => ?_
    apply enum.injective
    have h2 : ((enum i : Ω)) = (enum i' : Ω) := congrArg (fun z : B => (z : Ω)) hii
    exact Subtype.ext h2
  obtain ⟨y, hy1, hyo, hys⟩ := ClosureOfAdjoinRange.exists_isOrthonormalFamily_norm_eq_one_mem_span hK honto d w hwli
  have hA : ∀ b, ∃ c : Fin d → K₀, ∑ l, c l • w l = y b := fun b =>
    (Submodule.mem_span_range_iff_exists_fun K₀).1 (hys b)
  choose A hA using hA
  have hAy : ∀ b, ∑ l, (A b l : Ω) * f (h' l) = y b := fun b => by
    rw [← hA b]; rfl
  have hyli : LinearIndependent K₀ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hyo g i
    have e : ∑ j, (g j : Ω) * y j = 0 := by rw [← hg]; rfl
    rw [e, norm_zero] at this
    exact_mod_cast norm_le_zero_iff.1 this
  have hspan_eq : Submodule.span K₀ (Set.range y) = Submodule.span K₀ (Set.range w) := by
    have : FiniteDimensional K₀ (Submodule.span K₀ (Set.range w)) :=
      FiniteDimensional.span_of_finite K₀ (Set.finite_range w)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hys b
    · rw [finrank_span_eq_card hyli, finrank_span_eq_card hwli]
  refine ⟨d, h', A, fun b => by rw [hAy, hy1], fun c i => by simp only [hAy]; exact hyo c i,
    fun h hh => ?_⟩
  have h1 : f h ∈ Submodule.span K₀ (Set.range w) := by
    have : f h ∈ Submodule.span K₀ s := Submodule.subset_span ⟨h, hh, rfl⟩
    rw [← hspan] at this
    refine Submodule.span_mono ?_ this
    intro x hx
    obtain ⟨i, hi⟩ := enum.surjective ⟨x, (hBfin.mem_toFinset).2 hx⟩
    exact ⟨i, by rw [hwe, hi]⟩
  rw [← hspan_eq] at h1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K₀).1 h1
  refine ⟨β, ?_⟩
  rw [← hβ]
  simp only [hAy]
  rfl

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end OrthonormalCombinationBasis

section FrameOfNormSurjective

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)
  (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
  (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
  (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
include hT1 hT2 hT3

lemma expansion_eq_sum_smul_of_eq_sum_mul {d : ℕ} (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj) (h : Y.S.M)
    (β : Fin d → Y.Kj) (hβ : η h = ∑ b, (β b : P) * ∑ l, (A b l : P) * η (h' l)) :
    Y.Hj.ex h = ∑ b, (β b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
  set co : Fin d → Y.Kj := fun l => -(∑ b, β b * A b l) with hco
  have hrel := sum_smul_expansion_eq_zero_of_sum_mul_eq_zero Y hT1 hT2 hT3 (Fin.cons h h' : Fin (d + 1) → Y.S.M)
    (Fin.cons 1 co : Fin (d + 1) → Y.Kj) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hco]
      push_cast
      rw [hβ]
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, one_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
      ring)
  rw [Fin.sum_univ_succ] at hrel
  simp only [Fin.cons_zero, Fin.cons_succ, hco] at hrel
  push_cast at hrel
  rw [one_smul, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hrel
  rw [hrel]
  simp only [neg_smul, neg_neg, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem exists_frame_of_coeffField_norm_surjective (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r) :
    ∃ (d : ℕ) (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj)
      (γ : Fin (n - j) → Fin d → P), (∀ m b, ‖γ m b‖ ≤ 1) ∧
      (∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l)) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, (A b l : P) • Y.Hj.ex (h' l)) ≤ 1) := by
  classical
  have hc : ∀ m, ∃ c : Y.S.M →₀ P, (c.sum fun i a => a • Y.Hj.ex i) = X m := fun m =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (Y.Hj.coord m)
  choose c hc using hc
  set T : Finset Y.S.M := Finset.univ.biUnion fun m => (c m).support with hT
  obtain ⟨d, h', A, hn1, hONF, hβ⟩ :=
    exists_orthonormal_combination_basis Y.Kj Y.Kj_sph honto T (fun h : Y.S.M => η h)
  choose! β hβ using hβ
  have hex : ∀ h ∈ T, Y.Hj.ex h = ∑ b, (β h b : P) • ∑ l, (A b l : P) • Y.Hj.ex (h' l) :=
    fun h hh => expansion_eq_sum_smul_of_eq_sum_mul Y hT1 hT2 hT3 h' A h (β h) (hβ h hh)
  set γ : Fin (n - j) → Fin d → P := fun m b => ∑ h ∈ (c m).support, c m h * (β h b : P) with hγ
  have hX : ∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l) := by
    intro m
    rw [← hc m, Finsupp.sum]
    rw [Finset.sum_congr rfl fun h hh => by
      rw [hex h (Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, hh⟩)]]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc]
  refine ⟨d, h', A, γ, ?_, hX, ?_⟩
  rotate_left
  · intro b
    obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
    rw [← supNorm_sum_smul_restrictToFiber_eq_expansion Y.S Y.Hj e Ψ hO hΨ]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => ?_
    exact (RootComponentDecomposition.norm_coeff_sum_smul_restrictToFiber_le Y hT1 hT2 hT3 h' (A b) I).trans (hn1 b).le
  · intro m b
    have horth : ∀ (yy : Fin d → Y.Kj) a,
        ‖yy a‖ ≤ ‖∑ b, (yy b : P) * ∑ l, (A b l : P) * η (h' l)‖ := fun yy a => hONF yy a
    have := Y.hull_matrix_compatible d h' A horth (γ m) b
    rwa [← hX m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end FrameOfNormSurjective

section SameBlockPoint

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  {B₀ : IntermediateField k K}

theorem exists_point_evalTsum_expansion_of_sameBlock (S : TangentModelData p η t j) (hj : j ≤ n) (H : PolydiscHull η S.M B₀ (n - j))
    (e : Fin (n - j) ≃ Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Ψ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (hO : IsHullOver H Ψ)
    (hΨ : ∀ h I, coeff I (Ψ h) = coeff (Finsupp.mapDomain e I) (restrictToFiber (j := j) (S.Φ h)))
    {a' : Fin j → P} (hsb : SameBlock S hj 0 a') :
    ∃ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum ζ (H.ex h) := by
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  obtain ⟨ζ, hζ1, hζ⟩ := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.exists_eq_evalTsum_of_norm_sum_le_supNorm H.ex H.restr H.coord (pointMonoidHom S (extendBaseByZero hj a') (norm_extendBaseByZero_lt_one hj ha'))
    (fun s c => by
      rw [sum_eq_sum_equivFin s (fun h => c h * _), sum_eq_sum_equivFin s (fun h => c h • H.ex h)]
      simp only [pointMonoidHom_apply]
      refine (norm_sum_evalTsum_le_supNorm_of_sameBlock S hj hsb _ _).trans (le_of_eq ?_)
      exact supNorm_sum_smul_restrictToFiber_eq_expansion S H e Ψ hO hΨ _ _)
  exact ⟨ζ, hζ1, fun h => hζ h⟩

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

theorem sameBlock_partner_eq_of_frame_values_close (hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hP : IsometriesPermuteFibers Y.S hj) {d : ℕ} (h' : Fin d → Y.S.M)
    (A : Matrix (Fin d) (Fin d) Y.Kj) (γ : Fin (n - j) → Fin d → P) (hγ1 : ∀ m b, ‖γ m b‖ ≤ 1)
    (hX : ∀ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) = ∑ b, γ m b • ∑ l, (A b l : P) • Y.Hj.ex (h' l))
    {a' a'' : Fin j → P} (h1 : SameBlock Y.S hj 0 a') (h2 : SameBlock Y.S hj 0 a'')
    (hz : ∀ b, ‖∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a'') (Y.S.Φ (h' l)) -
      ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a') (Y.S.Φ (h' l))‖ < 1) : a' = a'' := by
  obtain ⟨e, Ψ, hO, hΨ⟩ := Y.Hj_over
  obtain ⟨ζ', hζ'1, hζ'⟩ := exists_point_evalTsum_expansion_of_sameBlock Y.S hj Y.Hj e Ψ hO hΨ h1
  obtain ⟨ζ'', hζ''1, hζ''⟩ := exists_point_evalTsum_expansion_of_sameBlock Y.S hj Y.Hj e Ψ hO hΨ h2
  refine eq_of_expansion_points_close hbig Y.S hj hP Y.Hj e Ψ hO hΨ h1.1.2.1 h2.1.2.1 hζ'1 hζ''1 hζ' hζ'' ?_
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (Y.Hj.ex h) := Y.Hj.restr
  have hYr : ∀ b, Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ l, (A b l : P) • Y.Hj.ex (h' l)) := fun b =>
    Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.isRestricted_sum_smul _ _ _ fun l _ => hr _
  have hev : ∀ ζ : Fin (n - j) → P, (∀ l, ‖ζ l‖ ≤ 1) → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum ζ (X m) =
      ∑ b, γ m b * ∑ l, (A b l : P) * Desingularization.NonarchimedeanAnalysis.evalTsum ζ (Y.Hj.ex (h' l)) := fun ζ hζ m => by
    rw [hX m, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ fun b _ => hYr b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hζ fun l _ => hr _]
  intro l
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ζ'' l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ζ' l, hev ζ'' hζ''1, hev ζ' hζ'1, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun b _ => ?_) hρ1
  rw [← mul_sub, norm_mul]
  simp only [← hζ', ← hζ'']
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ1 l b)).trans (hρ b)

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SameBlockPoint

section SeriesMapCoefficients

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ}
  {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

lemma hasBoundedCoeffs_hasseDeriv {σ : Type} [Fintype σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    (I : σ →₀ ℕ) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I F) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun J => ?_⟩
  show ‖(∏ s, ((J s + I s).choose (I s) : Q)) * coeff (J + I) F‖ ≤ C
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hC _)
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun s _ => IsUltrametricDist.norm_natCast_le_one Q _

theorem coeff_seriesMap_mem_completedField (h : Y.S.M) (I : Fin n →₀ ℕ) : coeff I (Y.S.Φ h) ∈ Y.KKj := by
  have hm : (h : K) ∈ Y.S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  set h₀ : Y.S₀.M := ⟨h, hm⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (Y.S₀.Φ h₀)) := hasBoundedCoeffs_hasseDeriv I ⟨_, Y.S₀.vc.contr h₀⟩
  set f : Y.O := ⟨hasseDeriv I (Y.S₀.Φ h₀), (Y.O_eq _).2 hb⟩
  rw [Y.Φ_eq h₀ h I f rfl rfl]
  exact Y.O_le f

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SeriesMapCoefficients

section SpectralNormIntermediateField

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  [NormedField P] [IsUltrametricDist P] [NormedAlgebra E P]

noncomputable abbrev normedAlgebraIntermediateField (F : IntermediateField E P) : NormedAlgebra E F :=
  { (inferInstance : Algebra E F) with
    norm_smul_le := fun c x => by
      show ‖((c • x : F) : P)‖ ≤ ‖c‖ * ‖(x : P)‖
      rw [IntermediateField.coe_smul, norm_smul] }

lemma norm_eq_spectralValue_minpoly {x : P} (hx : IsIntegral E x) :
    ‖x‖ = spectralValue (minpoly E x) := by
  let _ := normedAlgebraIntermediateField (IntermediateField.adjoin E {x})
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E {x}) :=
    IntermediateField.isAlgebraic_adjoin_simple hx
  have h := NormedAlgebra.norm_eq_spectralNorm E (IntermediateField.AdjoinSimple.gen E x)
  have e : minpoly E (IntermediateField.AdjoinSimple.gen E x) = minpoly E x := by
    rw [← minpoly.algHom_eq (IntermediateField.adjoin E {x}).val Subtype.val_injective]; rfl
  rw [spectralNorm, e] at h
  exact h

theorem norm_algEquiv_apply_of_isIntegral (g : P ≃ₐ[E] P) {x : P} (hx : IsIntegral E x) : ‖g x‖ = ‖x‖ := by
  rw [norm_eq_spectralValue_minpoly hx, norm_eq_spectralValue_minpoly (hx.map g), minpoly.algEquiv_eq]

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end SpectralNormIntermediateField

section ClosedSubfieldEvaluation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E P : Type u} [NontriviallyNormedField E] [CompleteSpace E]
  [NormedField P] [NormedAlgebra E P]

lemma isClosed_of_finiteDimensional (L : IntermediateField E P) [FiniteDimensional E L] : IsClosed (L : Set P) :=
  Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule L.toSubalgebra)

end

section
variable {P : Type u} [NormedField P] {σ : Type}

lemma monomialEval_mem {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) {b : σ → P}
    (hb : ∀ i, b i ∈ L) (I : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I ∈ L := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact prod_mem fun i _ => pow_mem (hb i) _

lemma evalTsum_mem_of_isClosed {S : Type*} [SetLike S P] [SubsemiringClass S P] (L : S) (hL : IsClosed (L : Set P))
    {b : σ → P} (hb : ∀ i, b i ∈ L) {F : MvPowerSeries σ P} (hF : ∀ I, coeff I F ∈ L) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b F ∈ L := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  by_cases hs : Summable fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I
  · refine hL.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun I _ => mul_mem (hF I) (monomialEval_mem L hb I)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem L

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence

end ClosedSubfieldEvaluation
