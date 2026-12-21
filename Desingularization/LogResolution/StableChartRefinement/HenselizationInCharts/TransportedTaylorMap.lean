module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExpansionCoefficientMembership
public import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples

@[expose] public section

section PBasisSpanning

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem charP_ringExpChar [hq : Fact (ringExpChar Ω).Prime] : CharP Ω (ringExpChar Ω) := by
  have h : ExpChar Ω (ringExpChar Ω) := inferInstance
  generalize ringExpChar Ω = q at h hq
  cases h with
  | zero => exact absurd hq.out Nat.not_prime_one
  | prime => assumption

theorem fact_ringExpChar_prime (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] : Fact (ringExpChar Ω).Prime := by
  rw [ringExpChar.eq Ω p]; exact hp

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness in
theorem pSpansWithin_axisRing_coords (A : PowerSeriesFlow L) : PSpansWithin (ringExpChar Ω) (A.Sg : Set Ω) (fun i => ((A.tt i : L) : Ω)) := fun f hf => by
  obtain ⟨c, hc, h⟩ := A.span ⟨f, mem_of_mem_axisRing A hf⟩ hf
  refine ⟨fun I => c I, hc, ?_⟩
  have := congrArg (fun x : L => (x : Ω)) h
  simpa [pMonomial] using this

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness in
theorem exists_eq_sum_pow_of_pSpansWithin {E : IntermediateField k Ω} {S : Subalgebra k Ω} (hS : (S : Set Ω) ⊆ E) {D : ℕ} (t : Fin D → E)
    (h : PSpansWithin (ringExpChar Ω) (S : Set Ω) (fun i => ((t i : E) : Ω))) (f : E) (hf : (f : Ω) ∈ S) :
    ∃ c : (Fin D → Fin (ringExpChar Ω)) → E, (∀ I, ((c I : E) : Ω) ∈ S) ∧
      f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * c I ^ ringExpChar Ω := by
  obtain ⟨c, hc, e⟩ := h f hf
  refine ⟨fun I => ⟨c I, hS (hc I)⟩, hc, Subtype.ext ?_⟩
  simpa [pMonomial] using e

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness in
theorem pSpansWithin_centerSubalgebra [Fact (ringExpChar Ω).Prime] {Y : Subalgebra k Ω} {D : ℕ} {T : Fin D → Ω}
    (h : PSpansWithin (ringExpChar Ω) (Y : Set Ω) T) : PSpansWithin (ringExpChar Ω) ((centerSubalgebra (normValuation Ω) Y : Subalgebra k Ω) : Set Ω) T := by
  haveI := charP_ringExpChar (Ω := Ω)
  refine Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.pSpansWithin_of_isRingOfFractionsIn (A := Y) ⟨le_centerSubalgebra Y, ?_⟩ fun a ha => ?_
  · rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    exact ⟨h, hh, h0, inv_mem_centerSubalgebra hh h1, by rwa [div_mul_cancel₀ _ h0]⟩
  · obtain ⟨c, hc, e⟩ := h a ha
    exact ⟨c, fun I => le_centerSubalgebra Y (hc I), e⟩

theorem centerSubalgebra_subset {E : IntermediateField k Ω} {Y : Subalgebra k Ω} (h : (Y : Set Ω) ⊆ E) :
    ((centerSubalgebra (normValuation Ω) Y : Subalgebra k Ω) : Set Ω) ⊆ E := by
  rintro _ ⟨g, hg, h', hh, -, rfl⟩; exact div_mem (h hg) (h hh)

theorem exists_isAffineModel_supAdjoinFamily (A : PowerSeriesFlow L) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) {κ : Subfield Ω} (hA : A.IsLocalRingOfFiniteType κ) :
    ∃ B : Subalgebra k Ω, IsAffineModel κ (normValuation Ω) (adjoinFamily L b) B ∧
      ((centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) : Subalgebra k Ω) : Set Ω) = centerLocalization (normValuation Ω) B := by
  classical
  obtain ⟨B, hB, hS⟩ := hA
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    have h1 : normValuation Ω (algebraMap k Ω c) ≤ 1 := hB.2.1 _ (B.algebraMap_mem c)
    have h2 : normValuation Ω (algebraMap k Ω c⁻¹) ≤ 1 := hB.2.1 _ (B.algebraMap_mem _)
    have h0 : 0 < normValuation Ω (algebraMap k Ω c) := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; simpa using hc
    rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
    exact le_antisymm h1 h2
  have h := hB.sup_adjoin hw (Finset.univ.image b) (fun z hz => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact (hG.1 i).le.trans (hr1 i))
  have e : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by simp
  rw [e] at h
  refine ⟨_, h, ?_⟩
  have hSg : A.Sg = centerSubalgebra (normValuation Ω) B := SetLike.coe_injective hS
  rw [supAdjoinFamily, hSg, Desingularization.LogResolution.LocalMonomialization.centerSubalgebra_sup_centerSubalgebra]; rfl

theorem extendedCoordinates_mem (A : PowerSeriesFlow L) (i : Fin (A.D + m)) : ((extendedCoordinates A b i : adjoinFamily L b) : Ω) ∈ supAdjoinFamily A b := by
  have : ((extendedCoordinates A b i : adjoinFamily L b) : Ω) ∈ Set.range (fun i => ((extendedCoordinates A b i : adjoinFamily L b) : Ω)) := ⟨i, rfl⟩
  rw [range_extendedCoordinates] at this
  rcases this with ⟨j, hj⟩ | hj
  · exact hj ▸ (le_sup_left : A.Sg ≤ supAdjoinFamily A b) (A.tt_mem j)
  · exact (le_sup_right : _ ≤ supAdjoinFamily A b) (Algebra.subset_adjoin hj)

variable [Fact (ringExpChar Ω).Prime]

theorem isPBasis_extendedCoordinates (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) (extendedCoordinates A b) := by
  haveI := charP_ringExpChar (Ω := Ω)
  have hGT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) L b := by
    refine ⟨fun i h => ?_, fun P d => ?_⟩
    · have := hG.1 i; rw [h, map_zero] at this; exact (hr i).ne this
    · have := hG.2 P d
      simp only [← hG.1] at this
      exact this
  exact (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasis_append_and_isThick_iff_of_isGaussTuple (ringExpChar Ω) hGT rfl le_sup_left (apply_mem_adjoinFamily b) A.tt A.pb).1

theorem pSpansWithin_extendedCoordinates (A : PowerSeriesFlow L) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) ((centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) : Subalgebra k Ω) : Set Ω)
    (fun i => ((extendedCoordinates A b i : adjoinFamily L b) : Ω)) := by
  haveI := charP_ringExpChar (Ω := Ω)
  refine pSpansWithin_centerSubalgebra (Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan.pSpansWithin_sup_adjoin (pSpansWithin_axisRing_coords A) (extendedCoordinates_mem A) (fun i => ?_) ?_)
  · rw [range_extendedCoordinates]; exact Or.inl ⟨i, rfl⟩
  · rw [range_extendedCoordinates]; exact Set.subset_union_right

noncomputable def extendedTranslation (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) :
    PowerSeriesFlow (adjoinFamily L b) where
  τ := extendedTaylorAlgHom A.τ hr hG A.τ0
  τ0 := constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := centerSubalgebra (normValuation Ω) (supAdjoinFamily A b)
  Sg_aff := by
    obtain ⟨κ, h⟩ := A.Sg_aff
    exact ⟨κ, exists_isAffineModel_supAdjoinFamily A hG hr1 h⟩
  Sg_co := fun f e hf => expansionCoeff_mem_centerSubalgebra _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (supAdjoinFamily A b) (supAdjoinFamily_subset A)
    (fun y hy e => expansionCoeff_mem_centerSubalgebra_supAdjoinFamily A hr hG y hy e) f hf e
  D := A.D + m
  tt := extendedCoordinates A b
  tt_mem := fun i => le_centerSubalgebra _ (extendedCoordinates_mem A i)
  pb := isPBasis_extendedCoordinates A hr hG
  span := exists_eq_sum_pow_of_pSpansWithin (centerSubalgebra_subset (supAdjoinFamily_subset A)) _ (pSpansWithin_extendedCoordinates A)
  poly := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨d, hd⟩ := A.poly i
      refine ⟨d, fun e he => ?_⟩
      have : extendedCoordinates A b (Fin.castAdd m i) = inclusion b (A.tt i) := by simp [extendedCoordinates]
      rw [this, expansionCoeff_extendedTaylorAlgHom_inclusion]; exact hd e he
    · refine ⟨0, fun e he => ?_⟩
      have : extendedCoordinates A b (Fin.natAdd A.D i) = familyElem b i := by simp [extendedCoordinates]
      rw [this, expansionCoeff_extendedTaylorAlgHom_familyElem, if_neg (Nat.pos_iff_ne_zero.1 he)]
  lawc := inclusion b A.lawc
  law_le := A.law_le
  map_lawConst_eq_C := by rw [extendedTaylorAlgHom_inclusion, A.map_lawConst_eq_C, PowerSeries.map_C]
  law := expansionCoeff_coeff_extendedTaylorAlgHom_eq_sum A hr hG

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end PBasisSpanning

section FamilyEvaluationNorm

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expansionCoeff_sum {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) {ι : Type*} (s : Finset ι) (f : ι → E) (e : ℕ) :
    expansionCoeff τ e (∑ i ∈ s, f i) = ∑ i ∈ s, expansionCoeff τ e (f i) := by
  simp only [expansionCoeff, map_sum]; exact map_sum E.val _ _

theorem expansionCoeff_mul_of_eq_C {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) {x y : E} (hy : τ y = PowerSeries.C y) (e : ℕ) :
    expansionCoeff τ e (x * y) = expansionCoeff τ e x * y := by
  simp [expansionCoeff, map_mul, hy, PowerSeries.coeff_mul_C]

theorem norm_expansionCoeff_inv_mul_pow_lt {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    {t : ℝ} (ht : 0 ≤ t) {f : E} (hf0 : f ≠ 0)
    (hf : ∀ e, ‖expansionCoeff τ e f‖ * t ^ e ≤ ‖(f : Ω)‖) (hf' : ∀ e, 0 < e → ‖expansionCoeff τ e f‖ * t ^ e < ‖(f : Ω)‖) (e : ℕ) (he : 0 < e) :
    ‖expansionCoeff τ e f⁻¹‖ * t ^ e < ‖(f : Ω)‖⁻¹ := by
  have hfΩ : (f : Ω) ≠ 0 := by exact_mod_cast hf0
  have hpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hfΩ
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hrec := mul_expansionCoeff_inv_succ τ hτ0 hf0 n
  have key : ‖(f : Ω)‖ * (‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1)) < 1 := by
    rw [← mul_assoc, ← norm_mul, hrec, norm_neg]
    refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg ht _) zero_lt_one fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, show n + 1 = (i + 1) + (n - i) by omega, pow_add]
    calc ‖expansionCoeff τ (i + 1) f‖ * ‖expansionCoeff τ (n - i) f⁻¹‖ * (t ^ (i + 1) * t ^ (n - i))
        = (‖expansionCoeff τ (i + 1) f‖ * t ^ (i + 1)) * (‖expansionCoeff τ (n - i) f⁻¹‖ * t ^ (n - i)) := by ring
      _ ≤ (‖expansionCoeff τ (i + 1) f‖ * t ^ (i + 1)) * ‖(f : Ω)‖⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_expansionCoeff_inv_mul_pow_le τ hτ0 ht hf0 hf _) (by positivity)
      _ < ‖(f : Ω)‖ * ‖(f : Ω)‖⁻¹ := mul_lt_mul_of_pos_right (hf' _ (Nat.succ_pos i)) (inv_pos.2 hpos)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  calc ‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1) = ‖(f : Ω)‖⁻¹ * (‖(f : Ω)‖ * (‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1))) := by
        field_simp
    _ < ‖(f : Ω)‖⁻¹ * 1 := mul_lt_mul_of_pos_left key (inv_pos.2 hpos)
    _ = _ := mul_one _

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem evalFamily_eq_sum (p : MvPolynomial (Fin m) L) :
    evalFamily b p = ∑ d ∈ p.support, inclusion b (p.coeff d) * ∏ i, familyElem b i ^ d i := by
  simp [evalFamily, MvPolynomial.eval₂_eq']

theorem extendedTaylorAlgHom_prod_pow (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (d : Fin m → ℕ) :
    extendedTaylorAlgHom A.τ hr hG A.τ0 (∏ i, familyElem (L := L) b i ^ d i) = PowerSeries.C (∏ i, familyElem (L := L) b i ^ d i) := by
  simp [map_prod, map_pow, extendedTaylorAlgHom_familyElem]

theorem expansionCoeff_extendedTaylorAlgHom_evalFamily (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (evalFamily b p) = ∑ d ∈ p.support, expansionCoeff A.τ e (p.coeff d) * ∏ i, b i ^ d i := by
  rw [evalFamily_eq_sum, expansionCoeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [expansionCoeff_mul_of_eq_C _ (extendedTaylorAlgHom_prod_pow A hr hG _), expansionCoeff_extendedTaylorAlgHom_inclusion]
  simp

theorem norm_prod_pow_eq_prod_radius_pow (hG : IsGaussPoint (normValuation Ω) L.val b r) (d : Fin m →₀ ℕ) :
    ‖∏ i, b i ^ d i‖ = ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
  rw [norm_prod]; push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_pow, ← hG.1 i]; rfl

theorem norm_coeff_mul_le_norm_evalFamily (hG : IsGaussPoint (normValuation Ω) L.val b r) (p : MvPolynomial (Fin m) L) (d : Fin m →₀ ℕ) :
    ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) ≤ ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := by
  have h := hG.2 p d
  rw [← coe_evalFamily] at h
  have := (NNReal.coe_le_coe.2 h)
  push_cast at this
  simpa [show ∀ x : Ω, ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ from fun x => rfl] using this

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end FamilyEvaluationNorm

section ExtendedTranslation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Fact (ringExpChar Ω).Prime]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem isNormNonincreasingOnDisc_iff {K : IntermediateField k Ω} (A : PowerSeriesFlow K) (t : ℝ≥0) :
    A.IsNormNonincreasingOnDisc t ↔ ∀ f e, ‖expansionCoeff A.τ e f‖ * (t : ℝ) ^ e ≤ ‖(f : Ω)‖ := by
  unfold PowerSeriesFlow.IsNormNonincreasingOnDisc PowerSeriesFlow.coeff
  simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

theorem isTightAt_iff {K : IntermediateField k Ω} (A : PowerSeriesFlow K) (t : ℝ≥0) :
    A.IsTightAt t ↔ ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖expansionCoeff A.τ e f‖ * (t : ℝ) ^ e = ‖(f : Ω)‖ := by
  unfold PowerSeriesFlow.IsTightAt PowerSeriesFlow.coeff
  simp only [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

section
variable (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r)

theorem norm_expansionCoeff_evalFamily_mul_pow_le {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (evalFamily b p)‖ * (t : ℝ) ^ e ≤ ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := by
  rw [expansionCoeff_extendedTaylorAlgHom_evalFamily]
  refine norm_sum_mul_le_of_forall_le _ _ (by positivity) (norm_nonneg _) fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_prod_radius_pow hG]
  calc ‖expansionCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖expansionCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ ≤ ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) :=
        mul_le_mul_of_nonneg_right ((isNormNonincreasingOnDisc_iff A t).1 hfix _ _) (by positivity)
    _ ≤ _ := norm_coeff_mul_le_norm_evalFamily hG p d

theorem norm_expansionCoeff_evalFamily_mul_pow_lt {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (hnt : ¬ A.IsTightAt t) (p : MvPolynomial (Fin m) L) (hp : evalFamily b p ≠ 0)
    (e : ℕ) (he : 0 < e) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (evalFamily b p)‖ * (t : ℝ) ^ e < ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := by
  have hpos : 0 < ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [expansionCoeff_extendedTaylorAlgHom_evalFamily]
  refine norm_sum_mul_lt_of_forall_lt _ _ (by positivity) hpos fun d hd => ?_
  rw [norm_mul, norm_prod_pow_eq_prod_radius_pow hG]
  have hc : ((p.coeff d : L) : Ω) ≠ 0 := by
    have := MvPolynomial.mem_support_iff.1 hd; exact_mod_cast this
  have hlt : ‖expansionCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e < ‖((p.coeff d : L) : Ω)‖ := by
    refine lt_of_le_of_ne ((isNormNonincreasingOnDisc_iff A t).1 hfix _ _) fun h => hnt ((isTightAt_iff A t).2 ⟨p.coeff d, e, he, hc, h⟩)
  have hrp : 0 < ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hr i) _
  calc ‖expansionCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖expansionCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ < ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := mul_lt_mul_of_pos_right hlt hrp
    _ ≤ _ := norm_coeff_mul_le_norm_evalFamily hG p d

theorem norm_expansionCoeff_mul_pow_le_of_isNormNonincreasingOnDisc {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (x : adjoinFamily L b) (e : ℕ) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e ≤ ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalFamily_div x
  rw [div_eq_mul_inv]
  have h := norm_expansionCoeff_mul_mul_pow_le (extendedTaylorAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))
    (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix p) (norm_expansionCoeff_inv_mul_pow_le _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix q)) e
  refine h.trans (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

theorem norm_expansionCoeff_mul_pow_lt_of_not_isTightAt {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (hnt : ¬ A.IsTightAt t) (x : adjoinFamily L b) (hx : x ≠ 0) (e : ℕ) (he : 0 < e) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e < ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalFamily_div x
  have hp : evalFamily b p ≠ 0 := by rintro h; apply hx; rw [h, zero_div]
  have hqn : 0 < ‖((evalFamily b q : adjoinFamily L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hq)
  have hpn : 0 < ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [div_eq_mul_inv]
  have h := norm_expansionCoeff_mul_mul_pow_lt (extendedTaylorAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) hpn (inv_pos.2 hqn)
    (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix p) (norm_expansionCoeff_inv_mul_pow_le _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix q))
    (norm_expansionCoeff_evalFamily_mul_pow_lt A hr hG hfix hnt p hp)
    (norm_expansionCoeff_inv_mul_pow_lt _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix q) (norm_expansionCoeff_evalFamily_mul_pow_lt A hr hG hfix hnt q hq)) e he
  refine h.trans_le (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

variable (hr1 : ∀ i, r i ≤ 1)

theorem extendedTranslation_coeff (x : adjoinFamily L b) (e : ℕ) : (extendedTranslation A hr hG hr1).coeff e x = expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e x := rfl

theorem extendedTranslation_isNormNonincreasingOnDisc_iff (t : ℝ≥0) : (extendedTranslation A hr hG hr1).IsNormNonincreasingOnDisc t ↔ A.IsNormNonincreasingOnDisc t := by
  constructor
  · intro h f e
    have := h (inclusion b f) e
    rw [extendedTranslation_coeff, expansionCoeff_extendedTaylorAlgHom_inclusion] at this
    exact this
  · intro h
    rw [isNormNonincreasingOnDisc_iff]
    intro f e
    exact norm_expansionCoeff_mul_pow_le_of_isNormNonincreasingOnDisc A hr hG h f e

theorem extendedTranslation_radius : (extendedTranslation A hr hG hr1).radius = A.radius := by
  unfold PowerSeriesFlow.radius
  have : {t | t ≤ 1 ∧ (extendedTranslation A hr hG hr1).IsNormNonincreasingOnDisc t} = {t | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t} := by
    ext t; simp only [Set.mem_setOf_eq, extendedTranslation_isNormNonincreasingOnDisc_iff]
  rw [this]; rfl

theorem extendedTranslation_isTightAt_iff (t : ℝ≥0) (hfix : A.IsNormNonincreasingOnDisc t) : (extendedTranslation A hr hG hr1).IsTightAt t ↔ A.IsTightAt t := by
  constructor
  · intro h
    by_contra hnt
    obtain ⟨f, e, he, hf, heq⟩ := (isTightAt_iff _ t).1 h
    have hf' : f ≠ 0 := fun h' => hf (by rw [h']; rfl)
    exact absurd heq (ne_of_lt (norm_expansionCoeff_mul_pow_lt_of_not_isTightAt A hr hG hfix hnt f hf' e he))
  · rintro ⟨f, e, he, hf, heq⟩
    refine ⟨inclusion b f, e, he, hf, ?_⟩
    rw [extendedTranslation_coeff, expansionCoeff_extendedTaylorAlgHom_inclusion]; exact heq

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ExtendedTranslation

section ExtendedTranslationAutomorphism

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Fact (ringExpChar Ω).Prime]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

omit [Fact (ringExpChar Ω).Prime] in
theorem hasSum_ite_zero_mul_pow (v Y : Ω) : HasSum (fun e : ℕ => (if e = 0 then v else 0) * Y ^ e) v := by
  convert hasSum_ite_eq 0 v using 1
  funext e
  split_ifs with h <;> simp [h]

theorem isTranslationAutomorphism_extendedTranslation [CompleteSpace Ω] (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z : Ω} {j : Fin N} {Φ : IsometricAutFixing L a} {Φ' : IsometricAutFixing (adjoinFamily L b) a}
    (ha : IsGaussPoint (normValuation Ω) (adjoinFamily L b).val a 1) (hΦ : IsTranslationAutomorphism A z j Φ) (hzL : ∃ f : L, (f : Ω) = z) (hz : ‖z‖ < 1)
    (hΦΦ : ∀ f ∈ L, Φ'.g f = Φ.g f) (hb : ∀ i, Φ'.g (b i) = b i) :
    IsTranslationAutomorphism (extendedTranslation A hr hG hr1) z j Φ' := by
  set T := extendedTaylorAlgHom A.τ hr hG A.τ0 with hT
  set Y := z * a j with hYdef
  have haj : ‖a j‖ = 1 := by
    have := ha.1 j
    simp only [Pi.one_apply] at this
    exact normValuation_eq_one_iff.1 this
  have hY : ‖Y‖ < 1 := by
    rw [hYdef, norm_mul, haj, mul_one]
    exact hz
  have hLh : ∀ x ∈ L, Φ'.g x = Φ.g x := hΦΦ
  have hbd : ∀ (x : adjoinFamily L b), (x : Ω) ∈ centerSubalgebra (normValuation Ω) (supAdjoinFamily A b) → ∀ e, ‖expansionCoeff T e x‖ ≤ 1 := fun x hx e =>
    norm_le_one_of_mem_centerSubalgebra (fun y hy => norm_le_one_of_mem_supAdjoinFamily A (norm_le_one_of_isGaussPoint hG hr1) hy) ((extendedTranslation A hr hG hr1).Sg_co x e hx)
  let U : Subalgebra k Ω :=
    { carrier := {x | x ∈ supAdjoinFamily A b ∧ ∃ hx : x ∈ adjoinFamily L b, HasSum (fun e => expansionCoeff T e ⟨x, hx⟩ * Y ^ e) (Φ'.g x)}
      mul_mem' := by
        rintro x y ⟨hx1, hx, hsx⟩ ⟨hy1, hy, hsy⟩
        refine ⟨mul_mem hx1 hy1, mul_mem hx hy, ?_⟩
        have : (⟨x * y, mul_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [this, map_mul]
        exact hasSum_expansionCoeff_mul T hY (hbd _ (le_centerSubalgebra _ hx1)) (hbd _ (le_centerSubalgebra _ hy1)) hsx hsy
      add_mem' := by
        rintro x y ⟨hx1, hx, hsx⟩ ⟨hy1, hy, hsy⟩
        refine ⟨add_mem hx1 hy1, add_mem hx hy, ?_⟩
        have : (⟨x + y, add_mem hx hy⟩ : adjoinFamily L b) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, map_add]
        simp only [expansionCoeff_add, add_mul]
        exact hsx.add hsy
      algebraMap_mem' := fun c => ⟨_root_.algebraMap_mem _ c, _root_.algebraMap_mem (adjoinFamily L b) c, by
        have : (⟨algebraMap k Ω c, _root_.algebraMap_mem (adjoinFamily L b) c⟩ : adjoinFamily L b) = algebraMap k (adjoinFamily L b) c := rfl
        rw [this, AlgEquiv.commutes]
        simp only [expansionCoeff_algebraMap]
        exact hasSum_ite_zero_mul_pow _ _⟩ }
  have hSg : A.Sg ≤ U := fun x hx => by
    have hL := mem_of_mem_axisRing A hx
    refine ⟨(le_sup_left : A.Sg ≤ supAdjoinFamily A b) hx, (le_sup_left : L ≤ adjoinFamily L b) hL, ?_⟩
    have : (⟨x, (le_sup_left : L ≤ adjoinFamily L b) hL⟩ : adjoinFamily L b) = inclusion b ⟨x, hL⟩ := rfl
    rw [this, hLh x hL]
    simp only [hT, expansionCoeff_extendedTaylorAlgHom_inclusion]
    exact hΦ.1 ⟨x, hL⟩ hx
  have hbU : Algebra.adjoin k (Set.range b) ≤ U := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨(le_sup_right : _ ≤ supAdjoinFamily A b) (Algebra.subset_adjoin ⟨i, rfl⟩), apply_mem_adjoinFamily b i, ?_⟩
    have : (⟨b i, apply_mem_adjoinFamily b i⟩ : adjoinFamily L b) = familyElem b i := rfl
    rw [this, hb i]
    simp only [hT, expansionCoeff_extendedTaylorAlgHom_familyElem]
    exact hasSum_ite_zero_mul_pow _ _
  have hYU : supAdjoinFamily A b ≤ U := sup_le hSg hbU
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨g, hg, h, hh, h1, hfe⟩ := hf
    obtain ⟨hg1, hgE, hsg⟩ := hYU hg
    obtain ⟨hh1, hhE, hsh⟩ := hYU hh
    set gE : adjoinFamily L b := ⟨g, hgE⟩
    set hE : adjoinFamily L b := ⟨h, hhE⟩
    have hh0 : h ≠ 0 := by
      rintro rfl
      simp at h1
    have hE0 : hE ≠ 0 := fun h' => hh0 (congrArg Subtype.val h')
    have hfx : f = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hfe, div_eq_mul_inv])
    have hinvb : ∀ e, ‖expansionCoeff T e hE⁻¹‖ ≤ 1 := hbd _ (by simpa [hE] using inv_mem_centerSubalgebra hh h1)
    have hsi := hasSum_expansionCoeff_inv T hY hE0 (hbd _ (le_centerSubalgebra _ hh1)) hinvb hsh
    have hsf := hasSum_expansionCoeff_mul T hY (hbd _ (le_centerSubalgebra _ hg1)) hinvb hsg hsi
    rw [hfx]
    change HasSum (fun e => expansionCoeff T e (gE * hE⁻¹) * (z * a j) ^ e) (Φ'.g ((gE : Ω) * ((hE⁻¹ : adjoinFamily L b) : Ω)))
    rw [map_mul]
    have : ((hE⁻¹ : adjoinFamily L b) : Ω) = (h : Ω)⁻¹ := by simp [hE]
    rw [this, map_inv₀]
    exact hsf
  · obtain ⟨f0, hf0⟩ := hzL
    obtain ⟨hτ, hg⟩ := hΦ.2 f0 hf0
    have hff : f = inclusion b f0 := Subtype.ext (by rw [hf, ← hf0]; rfl)
    refine ⟨?_, ?_⟩
    · rw [hff]
      change extendedTaylorAlgHom A.τ hr hG A.τ0 (inclusion b f0) = _
      rw [extendedTaylorAlgHom_inclusion, hτ, PowerSeries.map_C]
    · rw [hLh z (hf0 ▸ f0.2), hg]

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ExtendedTranslationAutomorphism

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

noncomputable def equivFieldRange : L ≃ₐ[k] Q.fieldRange := AlgEquiv.ofInjectiveField Q

@[simp] theorem coe_equivFieldRange (f : L) : ((equivFieldRange Q f : Q.fieldRange) : Ω) = Q f := rfl

noncomputable def transportedTaylor (τ : L →ₐ[k] PowerSeries L) : Q.fieldRange →ₐ[k] PowerSeries Q.fieldRange :=
  { toRingHom := (PowerSeries.map (equivFieldRange Q).toRingHom).comp (τ.toRingHom.comp (equivFieldRange Q).symm.toRingHom)
    commutes' := fun c => by
      change PowerSeries.map (equivFieldRange Q).toRingHom (τ ((equivFieldRange Q).symm (algebraMap k _ c))) = _
      rw [AlgEquiv.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
        PowerSeries.map_C]
      congr 1
      exact (equivFieldRange Q).commutes c }

theorem transportedTaylor_equivFieldRange (τ : L →ₐ[k] PowerSeries L) (f : L) :
    transportedTaylor Q τ (equivFieldRange Q f) = PowerSeries.map (equivFieldRange Q).toRingHom (τ f) := by
  simp [transportedTaylor]

theorem expansionCoeff_transportedTaylor (τ : L →ₐ[k] PowerSeries L) (e : ℕ) (f : L) :
    expansionCoeff (transportedTaylor Q τ) e (equivFieldRange Q f) = Q (PowerSeries.coeff e (τ f)) := by
  simp [expansionCoeff, transportedTaylor_equivFieldRange, PowerSeries.coeff_map]

theorem constantCoeff_transportedTaylor (τ : L →ₐ[k] PowerSeries L) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f' : Q.fieldRange) :
    PowerSeries.constantCoeff (transportedTaylor Q τ f') = f' := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  rw [transportedTaylor_equivFieldRange, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl

theorem map_groupLawCoeff {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (c : F) (e e₁ e₂ : ℕ) :
    φ (groupLawCoeff c e e₁ e₂) = groupLawCoeff (φ c) e e₁ e₂ := by
  unfold groupLawCoeff; rw [← MvPolynomial.coeff_map, map_pow]; congr 2; simp

theorem coeff_toPowerSeries_coeff_eq_sum (A : PowerSeriesFlow L) (f : L) (e₁ e₂ : ℕ) :
    PowerSeries.coeff e₂ (A.τ (PowerSeries.coeff e₁ (A.τ f))) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), PowerSeries.coeff e (A.τ f) * groupLawCoeff A.lawc e e₁ e₂ := by
  apply Subtype.val_injective
  have h := A.law f e₁ e₂
  simp only [expansionCoeff] at h
  rw [h]; symm
  refine (map_sum L.val.toRingHom _ _).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_groupLawCoeff]; rfl

theorem expansionCoeff_coeff_transportedTaylor_eq_sum (A : PowerSeriesFlow L) (f' : Q.fieldRange) (e₁ e₂ : ℕ) :
    expansionCoeff (transportedTaylor Q A.τ) e₂ (PowerSeries.coeff e₁ (transportedTaylor Q A.τ f')) =
      ∑ e ∈ Finset.range (e₁ + e₂ + 1), expansionCoeff (transportedTaylor Q A.τ) e f' * groupLawCoeff ((equivFieldRange Q A.lawc : Q.fieldRange) : Ω) e e₁ e₂ := by
  obtain ⟨f, rfl⟩ : ∃ f, equivFieldRange Q f = f' := ⟨(equivFieldRange Q).symm f', by simp⟩
  have h1 : PowerSeries.coeff e₁ (transportedTaylor Q A.τ (equivFieldRange Q f)) = equivFieldRange Q (PowerSeries.coeff e₁ (A.τ f)) := by
    rw [transportedTaylor_equivFieldRange, PowerSeries.coeff_map]; rfl
  rw [h1, expansionCoeff_transportedTaylor, coeff_toPowerSeries_coeff_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, expansionCoeff_transportedTaylor, coe_equivFieldRange]
  congr 1
  exact map_groupLawCoeff (Q : L →+* Ω) A.lawc e e₁ e₂

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
