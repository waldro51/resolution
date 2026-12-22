module

public import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
public import Desingularization.LogResolution.UniformizationStates.BestApproximation
public import Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitutionEchelon

@[expose] public section

section NormResidue

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma mem_valuationSubring_iff_norm_le_one {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_valuationSubring_iff_norm_eq_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring_iff_norm_le_one.1 w.val.2
    have h2 := mem_valuationSubring_iff_norm_le_one.1 w.inv.2
    have h3 : (w.val : F) * (w.inv : F) = 1 := congrArg Subtype.val w.val_inv
    have h4 : ‖(w.val : F)‖ * ‖(w.inv : F)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (w.val : F), norm_nonneg (w.inv : F)]
  · intro h
    have ha0 : (a : F) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    let b : (NormedField.valuation (K := F)).valuationSubring :=
      ⟨(a : F)⁻¹, mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])⟩
    have hab : a * b = 1 := Subtype.ext (by
      change (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha0)
    exact IsUnit.of_mul_eq_one (a := a) b hab

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring_iff_norm_eq_one]
  have := mem_valuationSubring_iff_norm_le_one.1 a.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h; exact h.ne

noncomputable def residueOfNormLeOne (x : F) : Desingularization.NonarchimedeanAnalysis.NormResidueField F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

lemma residueOfNormLeOne_eq_residue {x : F} (h : ‖x‖ ≤ 1) : residueOfNormLeOne x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ := by
  rw [residueOfNormLeOne, dif_pos h]

lemma residueOfNormLeOne_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    residueOfNormLeOne (a : F) = IsLocalRing.residue _ a := residueOfNormLeOne_eq_residue (mem_valuationSubring_iff_norm_le_one.1 a.2)

lemma residueOfNormLeOne_zero : residueOfNormLeOne (0 : F) = 0 := by rw [residueOfNormLeOne_eq_residue (by simp), ← map_zero (IsLocalRing.residue _)]; rfl

lemma residueOfNormLeOne_eq_zero_iff {x : F} (hx : ‖x‖ ≤ 1) : residueOfNormLeOne x = 0 ↔ ‖x‖ < 1 := by
  rw [residueOfNormLeOne_eq_residue hx, residue_eq_zero_iff_norm_lt_one]

lemma exists_residueOfNormLeOne_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField F) : ∃ x : F, ‖x‖ ≤ 1 ∧ residueOfNormLeOne x = r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨a, mem_valuationSubring_iff_norm_le_one.1 a.2, residueOfNormLeOne_coe a⟩

lemma norm_eq_one_of_residueOfNormLeOne_ne_zero {x : F} (hx : ‖x‖ ≤ 1) (h : residueOfNormLeOne x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun h' => h ((residueOfNormLeOne_eq_zero_iff hx).2 h'))

end

lemma norm_sum_lt_of_forall_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ι : Type*}
    (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_sum_le_of_forall_le_of_nonneg {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {ι : Type*}
    (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma supNorm_nonneg (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Real.iSup_nonneg fun _ => norm_nonneg _

lemma supNorm_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {c : ℝ} (h : ∀ I, ‖coeff I f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ c := ciSup_le h

lemma norm_coeff_le_supNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (I : Fin j →₀ ℕ) : ‖coeff I f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨C, hC⟩ := hf
  exact le_ciSup (f := fun I => ‖coeff I f‖) ⟨C, by rintro _ ⟨I, rfl⟩; exact hC I⟩ I

lemma hasIntegralCoeffs_of_supNorm_le_one {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f := fun I => (norm_coeff_le_supNorm hf I).trans h

lemma supNorm_one_le : Desingularization.NonarchimedeanAnalysis.supNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 := by
  refine supNorm_le fun I => ?_
  rw [coeff_one]; split_ifs <;> simp

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def ofSubfield (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

lemma ofAdjoinRange_ofSubfield (g : U.K') : U.jA (ofSubfield U g) = U.jO (U.taylor g) := U.compat g

lemma supNorm_taylor_le (g : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((U.taylor g : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ‖(g : P)‖ := supNorm_le fun I => U.norm_coeff_taylor_le g I

lemma norm_ofBoundedSeries (g : U.O) : ‖U.jO g‖ = Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h1 := U.orthO 1 (fun _ => 1) (by intro i; simp) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0]; simp) (fun _ => g)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h1
  refine le_antisymm ((h1 _ (supNorm_nonneg _)).2 fun _ => le_rfl) ((h1 _ (norm_nonneg _)).1 le_rfl 0)

lemma norm_ofAdjoinRange_le (y : U.AA) : ‖U.jA y‖ ≤ ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    simp [this]
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖⁻¹ (by positivity)
  have hl0 : l ≠ 0 := by
    intro h; rw [h, norm_zero] at hln
    exact (inv_ne_zero (norm_ne_zero_iff.2 hy)) hln.symm
  have hlK : l ∈ U.K' := U.le₁ hl
  have hliK : l⁻¹ ∈ U.K' := U.K'.inv_mem hlK
  set z : U.AA := ofSubfield U ⟨l, hlK⟩ * y with hz
  have hzn : ‖(z : P)‖ = 1 := by
    simp only [hz, ofSubfield, Subring.coe_mul, norm_mul, hln]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)
  have h1 := U.orthO 1 (fun _ => z) (by intro i; rw [hzn]) (by
    intro c _ i; rw [Fin.sum_univ_one, Subsingleton.elim i 0, norm_mul, hzn, mul_one]) (fun _ => 1)
  simp only [Fin.sum_univ_one, map_one, one_mul] at h1
  have hz1 : ‖U.jA z‖ ≤ 1 := (h1 1 zero_le_one).2 fun _ => supNorm_one_le
  have hyz : y = ofSubfield U ⟨l⁻¹, hliK⟩ * z := by
    apply Subtype.ext
    simp only [hz, ofSubfield, Subring.coe_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
  have hjy : U.jA y = U.jO (U.taylor ⟨l⁻¹, hliK⟩) * U.jA z := by
    conv_lhs => rw [hyz]
    rw [map_mul, ofAdjoinRange_ofSubfield]
  rw [hjy]
  calc ‖U.jO (U.taylor ⟨l⁻¹, hliK⟩) * U.jA z‖ ≤ ‖U.jO (U.taylor ⟨l⁻¹, hliK⟩)‖ * ‖U.jA z‖ := norm_mul_le _ _
    _ ≤ ‖(y : P)‖ * 1 := by
        refine mul_le_mul ?_ hz1 (norm_nonneg _) (norm_nonneg _)
        rw [norm_ofBoundedSeries]
        refine (supNorm_taylor_le U _).trans (le_of_eq ?_)
        change ‖l⁻¹‖ = _
        rw [norm_inv, hln, inv_inv]
    _ = ‖(y : P)‖ := mul_one _

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end NormResidue

section SphericallyCompleteApproximation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

lemma exists_best_approx_of_sphericallyComplete (hK : Desingularization.AbsorbingWords.SphericallyComplete K') {r : ℕ} (m : Fin r → M) (w : M) :
    ∃ c : Fin r → M, (∀ l, c l ∈ K') ∧ ∀ c' : Fin r → M, (∀ l, c' l ∈ K') →
      ‖w - ∑ l, c l * m l‖ ≤ ‖w - ∑ l, c' l * m l‖ := by
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.AlgClosedValuedFields.BestApproximation.exists_forall_norm_sub_sum_smul_le (N := 1) K' hK r (fun l _ => m l) (fun _ => w)
  have key : ∀ c : Fin r → K', ((fun _ : Fin 1 => w) - ∑ i, (c i : M) • fun _ : Fin 1 => m i) =
      fun _ => w - ∑ l, (c l : M) * m l := by
    intro c
    funext x
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨fun l => c l, fun l => (c l).2, fun c' hc' => ?_⟩
  have h := hc (fun l => ⟨c' l, hc' l⟩)
  rw [key, key, pi_norm_const, pi_norm_const] at h
  exact h

variable (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hv : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
  (A : Subring M) (hA : K'.toSubring ≤ A)
include hK hv hA

lemma exists_orthogonal_normOne_family_spanning : ∀ (t : ℕ) (w : Fin t → M), (∀ i, w i ∈ A) → ∃ (r : ℕ) (m : Fin r → M) (a : Fin t → Fin r → M),
      (∀ l, m l ∈ A ∧ ‖m l‖ = 1) ∧ (∀ i l, a i l ∈ K') ∧
      (∀ c : Fin r → M, (∀ l, c l ∈ K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * m l‖) ∧
      ∀ i, w i = ∑ l, a i l * m l := by
  intro t
  induction t with
  | zero =>
    intro w _
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun l => Fin.elim0 l, fun i => Fin.elim0 i,
      fun _ _ l => Fin.elim0 l, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro w hw
    obtain ⟨r, m, a, hm, ha, horth, hwa⟩ := ih (fun i => w (Fin.castSucc i)) (fun i => hw _)
    obtain ⟨c, hcK, hc⟩ := exists_best_approx_of_sphericallyComplete K' hK m (w (Fin.last t))
    set d := w (Fin.last t) - ∑ l, c l * m l with hd
    have hcA : ∀ l, c l ∈ A := fun l => hA (hcK l)
    have hdA : d ∈ A := A.sub_mem (hw _) (A.sum_mem fun l _ => A.mul_mem (hcA l) (hm l).1)
    by_cases hd0 : d = 0
    · refine ⟨r, m, Fin.lastCases c a, hm, ?_, horth, ?_⟩
      · intro i l
        induction i using Fin.lastCases with
        | last => simpa using hcK l
        | cast i => simpa using ha i l
      · intro i
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; rw [← sub_eq_zero, ← hd, hd0]
        | cast i => simpa using hwa i
    · obtain ⟨lam, hlK, hln⟩ := hv ‖d‖⁻¹ (by positivity)
      have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
      have hl0 : lam ≠ 0 := by
        intro h
        rw [h, norm_zero] at hln
        exact (inv_ne_zero hdn) hln.symm
      have hld : ‖lam * d‖ = 1 := by rw [norm_mul, hln, inv_mul_cancel₀ hdn]
      refine ⟨r + 1, Fin.snoc m (lam * d),
        Fin.lastCases (Fin.snoc c lam⁻¹) (fun i => Fin.snoc (a i) 0), ?_, ?_, ?_, ?_⟩
      · intro l
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact ⟨A.mul_mem (hA hlK) hdA, hld⟩
        | cast l => simpa using hm l
      · intro i l
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          induction l using Fin.lastCases with
          | last => simpa using K'.inv_mem hlK
          | cast l => simpa using hcK l
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          induction l using Fin.lastCases with
          | last => simpa using K'.zero_mem
          | cast l => simpa using ha i l
      · intro c' hc' l'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        set S := ∑ l : Fin r, c' (Fin.castSucc l) * m l with hS
        set e := c' (Fin.last r) with he
        have h1 : ‖e‖ ≤ ‖S + e * (lam * d)‖ := by
          by_cases he0 : e = 0
          · rw [he0, norm_zero]; exact norm_nonneg _
          have hel : e * lam ≠ 0 := mul_ne_zero he0 hl0
          have hrw : S + e * (lam * d) =
              (e * lam) * (w (Fin.last t) - ∑ l, (c l - c' (Fin.castSucc l) / (e * lam)) * m l) := by
            rw [hd, hS]
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
            have hx : ∀ l, e * lam * (c' (Fin.castSucc l) / (e * lam) * m l) =
                c' (Fin.castSucc l) * m l := by
              intro l
              field_simp
            simp only [hx]
            ring
          have hmem : ∀ l, c l - c' (Fin.castSucc l) / (e * lam) ∈ K' := fun l =>
            K'.sub_mem (hcK l) (K'.div_mem (hc' _) (K'.mul_mem (hc' _) hlK))
          rw [hrw, norm_mul, norm_mul]
          calc ‖e‖ = ‖e‖ * ‖lam‖ * ‖d‖ := by rw [mul_assoc, hln, inv_mul_cancel₀ hdn, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hc _ hmem) (by positivity)
        have h2 : ‖S‖ ≤ ‖S + e * (lam * d)‖ := by
          have hx : S = (S + e * (lam * d)) + (-(e * (lam * d))) := by ring
          calc ‖S‖ = ‖(S + e * (lam * d)) + (-(e * (lam * d)))‖ := by rw [← hx]
            _ ≤ max ‖S + e * (lam * d)‖ ‖-(e * (lam * d))‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ _ := by
              rw [norm_neg, norm_mul, hld, mul_one]
              exact max_le le_rfl h1
        induction l' using Fin.lastCases with
        | last => exact h1
        | cast l => exact (horth (fun l => c' (Fin.castSucc l)) (fun l => hc' _) l).trans h2
      · intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul, hd]
          ring
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          exact hwa i

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end SphericallyCompleteApproximation

section OrthonormalApproximation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def IsOrthonormal {s : ℕ} (m : Fin s → U.AA) : Prop := (∀ i, ‖(m i : P)‖ = 1) ∧
  ∀ c : Fin s → P, (∀ i, c i ∈ U.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * (m i : P)‖

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
  exact ⟨x, U.le₁ hx, hxr⟩

lemma exists_orthonormal_approx_lt_one (f : U.OO) (hf : ‖f‖ ≤ 1) : ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ IsOrthonormal U m ∧ ‖f - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 := by
  obtain ⟨s₀, c₀, g, hfg⟩ := U.dense f 1 one_pos
  obtain ⟨r, m', a, hm, ha, horth, hwa⟩ := exists_orthogonal_normOne_family_spanning U.K' U.sph (exists_mem_coeffField_norm_eq U) U.AA U.aff.2.2.1 s₀
    (fun i => η (g i)) (fun i => U.hL _)
  let m : Fin r → U.AA := fun l => ⟨m' l, (hm l).1⟩
  let d : Fin r → U.O := fun l => ∑ i, c₀ i * U.taylor ⟨a i l, ha i l⟩
  have hsum : ∑ i, U.jO (c₀ i) * U.jA ⟨η (g i), U.hL (g i)⟩ = ∑ l, U.jO (d l) * U.jA (m l) := by
    have e1 : ∀ i, (⟨η (g i), U.hL (g i)⟩ : U.AA) = ∑ l, ofSubfield U ⟨a i l, ha i l⟩ * m l := by
      intro i
      apply Subtype.ext
      change η (g i) = _
      rw [hwa i]
      push_cast [ofSubfield, m]
      rfl
    simp only [e1, map_sum, map_mul, ofAdjoinRange_ofSubfield, Finset.mul_sum, d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum] at hfg
  have hg1 : ‖∑ l, U.jO (d l) * U.jA (m l)‖ ≤ 1 := by
    have e : ∑ l, U.jO (d l) * U.jA (m l) = f + -(f - ∑ l, U.jO (d l) * U.jA (m l)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hf (by rw [norm_neg]; exact hfg.le))
  have hint := (U.orthO r m (fun l => (hm l).2.le) horth d 1 zero_le_one).1 hg1
  exact ⟨r, d, m, fun l => hasIntegralCoeffs_of_supNorm_le_one ((U.O_eq _).1 (d l).2) (hint l),
    ⟨fun l => (hm l).2, horth⟩, hfg⟩

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end OrthonormalApproximation

section UnitriangularStabilizer

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {κ : Type u} [Field κ] {M : ℕ}

lemma map_coeffPairing {R S : Type u} [CommRing R] [CommRing S] (φ : κ →+* R) (ψ : R →+* S)
    (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) R) :
    ψ (coeffPairing φ l G) = coeffPairing (ψ.comp φ) l (map ψ G) := by
  simp only [coeffPairing, Finsupp.sum, map_sum, map_mul, coeff_map, RingHom.comp_apply]

lemma map_linearSubst {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (g : Matrix (Fin M) (Fin M) R)
    (G : MvPolynomial (Fin M) R) : map ψ (linearSubst g G) = linearSubst (g.map ψ) (map ψ G) := by
  have key : (map ψ).comp (linearSubst g).toRingHom = (linearSubst (g.map ψ)).toRingHom.comp (map ψ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [linearSubst]
    · intro i
      simp [linearSubst, map_sum, Matrix.map_apply]
  exact RingHom.congr_fun key G

lemma linearSubst_one {R : Type u} [CommRing R] (G : MvPolynomial (Fin M) R) :
    linearSubst (1 : Matrix (Fin M) (Fin M) R) G = G := by
  have key : linearSubst (1 : Matrix (Fin M) (Fin M) R) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [linearSubst, Matrix.one_apply]
  rw [key]
  rfl

lemma linearSubst_C {R : Type u} [CommRing R] (g : Matrix (Fin M) (Fin M) R) (r : R) :
    linearSubst g (C r) = C r := by simp [linearSubst]

lemma eq_zero_of_sum_C_mul_basis_mem {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}
    (F : WeightEchelonBasis I Cb) (c : Fin F.m → κ) (h : ∑ i, C (c i) * F.y i ∈ I) : c = 0 := by
  have hl := DiagonalLeadingTerm.linearIndependent_mkQ_basis F
  rw [Fintype.linearIndependent_iff] at hl
  funext i
  apply hl c _ i
  simp_rw [← map_smul, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.restrictScalars_mem]
  simpa [smul_eq_C_mul] using h

lemma mem_span_map_top {R : Type u} [CommRing R] (φ : κ →+* R) (Q : MvPolynomial (Fin M) R) :
    Q ∈ Submodule.span R (map φ '' ((⊤ : Subalgebra κ (MvPolynomial (Fin M) κ)) : Set _)) := by
  rw [Q.as_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  have key : monomial β (AddMonoidAlgebra.coeff Q β) = AddMonoidAlgebra.coeff Q β • map φ (monomial β 1) := by
    rw [map_monomial, φ.map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Algebra.mem_top, rfl⟩)

lemma linearSubst_map_mem_map_of_memUnitriangularStabilizer {R : Type u} [CommRing R] (φ : κ →+* R) {I : Ideal (MvPolynomial (Fin M) κ)}
    {J : Set (MvPolynomial (Fin M) κ)} (hJ : Ideal.span J = I) {γ : Matrix (Fin M) (Fin M) R}
    (hγ : MemUnitriangularStabilizer φ J γ) : ∀ G ∈ I, linearSubst γ (map φ G) ∈ I.map (map φ) := by
  intro G hG
  rw [← hJ] at hG
  let Φ : MvPolynomial (Fin M) κ →+* MvPolynomial (Fin M) R := (linearSubst γ).toRingHom.comp (map φ)
  have hle : Ideal.span J ≤ (I.map (map φ)).comap Φ := by
    rw [Ideal.span_le]
    intro G' hG'
    have h1 : linearSubst γ (map φ G') ∈ Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ J :=
      hγ.2 _ (Submodule.subset_span ⟨G', hG', rfl⟩)
    have h2 : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap φ J ≤ (I.map (map φ)).restrictScalars R := by
      rw [Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.spanMap, Submodule.span_le]
      rintro _ ⟨G'', hG'', rfl⟩
      exact Ideal.mem_map_of_mem _ (hJ ▸ Ideal.subset_span hG'')
    exact h2 h1
  exact hle hG

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end UnitriangularStabilizer

section BoundedDegreeRelations

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {κ : Type u} [Field κ] {M : ℕ}

theorem not_isWound_boundedDegreeRelations (hR : TriangularSubstActsOnEchelonBasis.{u}) (I : Ideal (MvPolynomial (Fin M) κ)) (J : Set (MvPolynomial (Fin M) κ))
    (hJ : Ideal.span J = I) (hW : ¬ IsWound J)
    (hlin : ∀ c : Fin M → κ, ∑ l, C (c l) * X l ∈ I → c = 0)
    (F : WeightEchelonBasis I ⊤) (hN : 1 ≤ F.N) : ¬ IsWound F.boundedDegreeRelations := by
  classical
  intro hStableNonzero
  simp only [IsWound, not_forall] at hW
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hW
  set φ : κ →+* Polynomial (SeparableClosure κ) := Polynomial.C.comp (algebraMap κ (SeparableClosure κ))
    with hφ
  obtain ⟨l, hl⟩ := hR κ M I ⊤ F (fun _ _ => Algebra.mem_top)
  have hI := linearSubst_map_mem_map_of_memUnitriangularStabilizer φ hJ hγ
  have hSepClosureCase := hl (Polynomial (SeparableClosure κ)) φ φ γ (fun a l h => hγ.1.2 a l h) hI
    (fun i => mem_span_map_top φ _)
  dsimp only at hSepClosureCase
  obtain ⟨hTri, hdiag, hcong, hstab⟩ := hSepClosureCase
  have hmid : (map (RingHom.id κ) : MvPolynomial (Fin M) κ →+* _) = RingHom.id _ :=
    RingHom.ext MvPolynomial.map_id
  have h1 := hl κ (RingHom.id κ) (RingHom.id κ) 1 (fun a l h => Matrix.one_apply_ne (ne_of_lt h))
    (by intro G hG; rw [hmid, Ideal.map_id, RingHom.id_apply, linearSubst_one]; exact hG)
    (fun i => mem_span_map_top _ _)
  dsimp only at h1
  have hpid : ∀ i i', coeffPairing (RingHom.id κ) (l i') (F.y i) = if i = i' then 1 else 0 := by
    intro i
    have hc := h1.2.2.1 i
    simp only [hmid, Ideal.map_id, RingHom.id_apply, linearSubst_one, Matrix.of_apply] at hc
    set q : Fin F.m → κ := fun i' => (if i = i' then 1 else 0) - coeffPairing (RingHom.id κ) (l i') (F.y i) with hq
    have e : ∑ i', C (q i') * F.y i' = F.y i - ∑ i', C (coeffPairing (RingHom.id κ) (l i') (F.y i)) * F.y i' := by
      simp only [hq, map_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp [apply_ite C]
    rw [← e] at hc
    have h0 := eq_zero_of_sum_C_mul_basis_mem F q hc
    intro i'
    have := congrFun h0 i'
    simp only [hq, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  set Θ : Matrix (Fin F.m) (Fin F.m) (Polynomial (SeparableClosure κ)) :=
    Matrix.of fun i i' => coeffPairing φ (l i') (linearSubst γ (map φ (F.y i))) with hΘ
  have hγc : γ.map (Polynomial.constantCoeff) = 1 := by
    rw [← hγ0]; ext a b; simp [Polynomial.constantCoeff_apply]
  have hcφ : Polynomial.constantCoeff.comp φ = algebraMap κ (SeparableClosure κ) := by
    ext c; simp [hφ]
  have hΘ0 : Θ.map (fun f => f.coeff 0) = 1 := by
    ext i i'
    simp only [Matrix.map_apply, hΘ, Matrix.of_apply]
    rw [← Polynomial.constantCoeff_apply, map_coeffPairing, hcφ, map_linearSubst, hγc, linearSubst_one, map_map, hcφ]
    have := map_coeffPairing (RingHom.id κ) (algebraMap κ (SeparableClosure κ)) (l i') (F.y i)
    rw [RingHom.comp_id] at this
    rw [← this, hpid, Matrix.one_apply]
    split_ifs <;> simp
  have hΘstab : MemUnitriangularStabilizer φ F.boundedDegreeRelations Θ := by
    refine ⟨⟨fun i => ?_, hTri⟩, hstab⟩
    rw [hdiag i]
    exact Finset.prod_eq_one fun a _ => by rw [hγ.1.1 a, one_pow]
  have hΘ1 := hStableNonzero Θ hΘstab hΘ0
  set 𝔞 := I.map (map φ) with h𝔞
  let π := Ideal.Quotient.mk 𝔞
  let Ψ : MvPolynomial (Fin M) κ →+* _ := π.comp ((linearSubst γ).toRingHom.comp (map φ))
  let Ψ' : MvPolynomial (Fin M) κ →+* _ := π.comp (map φ)
  have hy : ∀ i, Ψ (F.y i) = Ψ' (F.y i) := by
    intro i
    have hc := hcong i
    have e : ∑ i', C (Θ i i') * map φ (F.y i') = map φ (F.y i) := by
      rw [hΘ1]; simp [Matrix.one_apply]
    rw [hΘ] at e
    rw [e] at hc
    exact Ideal.Quotient.eq.2 hc
  have hZ : ∀ Z ∈ I, Ψ Z = Ψ' Z := by
    intro Z hZ
    change π (linearSubst γ (map φ Z)) = π (map φ Z)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hI Z hZ),
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hZ)]
  have hC : ∀ c, Ψ (C c) = Ψ' (C c) := by
    intro c
    change π (linearSubst γ (map φ (C c))) = π (map φ (C c))
    rw [map_C, linearSubst_C]
  have hX : ∀ a, Ψ (X a) = Ψ' (X a) := by
    intro a
    have hw : WeightLt F.N (monomialWeight F.N (Finsupp.single a 1) + 1) (X a : MvPolynomial (Fin M) κ) := by
      refine ⟨by rw [totalDegree_X]; exact hN, fun α hα => ?_⟩
      rw [support_X, Finset.mem_singleton] at hα
      rw [hα]; exact Nat.lt_succ_self _
    obtain ⟨c, -, hc⟩ := F.span (X a) Algebra.mem_top _ hw
    have e : (X a : MvPolynomial (Fin M) κ) = (X a - ∑ i, C (c i) * F.y i) + ∑ i, C (c i) * F.y i := by ring
    rw [e, map_add, map_add, hZ _ hc, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hC, hy]
  apply hγ1
  letI : Module κ (Polynomial (SeparableClosure κ)) := inferInstance
  have hs : ∀ (c : κ) (r : Polynomial (SeparableClosure κ)), c • r = φ c * r := by
    intro c r; rw [Algebra.smul_def, Polynomial.algebraMap_apply]; rfl
  let B := Module.Basis.ofVectorSpace κ (Polynomial (SeparableClosure κ))
  refine Matrix.ext fun a l' => ?_
  have e2 : ∑ l, C ((1 : Matrix (Fin M) (Fin M) (Polynomial (SeparableClosure κ))) a l) *
      (X l : MvPolynomial (Fin M) (Polynomial (SeparableClosure κ))) = X a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; rw [Matrix.one_apply_ne hb.symm, map_zero, zero_mul]
    · simp
  have hmem : ∑ l, C (γ a l - (1 : Matrix (Fin M) (Fin M) _) a l) * map φ (X l) ∈ 𝔞 := by
    have := Ideal.Quotient.eq.1 (hX a)
    change linearSubst γ (map φ (X a)) - map φ (X a) ∈ 𝔞 at this
    convert this using 1
    rw [map_X, linearSubst, aeval_X]
    simp only [map_X, map_sub, sub_mul, Finset.sum_sub_distrib, e2]
  have hb : ∀ b, (fun l => B.repr (γ a l - (1 : Matrix (Fin M) (Fin M) _) a l) b) = 0 := by
    intro b
    apply hlin
    have := DiagonalLeadingTerm.basisComponent_mem_of_mem_map φ hs B b I hmem
    rw [map_sum] at this
    simp only [DiagonalLeadingTerm.basisComponent_C_mul_map φ hs, smul_eq_C_mul] at this
    exact this
  have : B.repr (γ a l' - (1 : Matrix (Fin M) (Fin M) _) a l') = 0 := by
    ext b; exact congrFun (hb b) l'
  rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at this
  exact this

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end BoundedDegreeRelations

section FrameReduction

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {σ : Type}

lemma isReduction_iff (G : MvPolynomial σ F) (Gb : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField F)) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries σ F) Gb ↔ ∀ β, ‖AddMonoidAlgebra.coeff G β‖ ≤ 1 ∧ residueOfNormLeOne (AddMonoidAlgebra.coeff G β) = AddMonoidAlgebra.coeff Gb β := by
  constructor
  · intro h β
    obtain ⟨a, ha, hr⟩ := h β
    rw [MvPolynomial.coeff_coe] at ha
    rw [← ha]
    exact ⟨mem_valuationSubring_iff_norm_le_one.1 a.2, by rw [residueOfNormLeOne_coe, hr]⟩
  · intro h β
    refine ⟨⟨AddMonoidAlgebra.coeff G β, mem_valuationSubring_iff_norm_le_one.2 (h β).1⟩, by rw [MvPolynomial.coeff_coe], ?_⟩
    rw [← residueOfNormLeOne_coe]; exact (h β).2

lemma exists_isReduction (Gb : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField F)) : ∃ G : MvPolynomial σ F, Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries σ F) Gb := by
  classical
  choose L hL using fun r : Desingularization.NonarchimedeanAnalysis.NormResidueField F => exists_residueOfNormLeOne_eq r
  let L' : Desingularization.NonarchimedeanAnalysis.NormResidueField F → F := fun r => if r = 0 then 0 else L r
  have hL0 : L' 0 = 0 := by simp [L']
  let G : MvPolynomial σ F := ∑ β ∈ Gb.support, monomial β (L' (AddMonoidAlgebra.coeff Gb β))
  refine ⟨G, (isReduction_iff _ _).2 fun β => ?_⟩
  have hc : AddMonoidAlgebra.coeff G β = L' (AddMonoidAlgebra.coeff Gb β) := by
    simp only [G, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · push_neg at h; rw [h, hL0]
  rw [hc]
  by_cases h0 : AddMonoidAlgebra.coeff Gb β = 0
  · simp only [L', h0, if_true, norm_zero, zero_le_one, residueOfNormLeOne_zero, and_self]
  · simp only [L', h0, if_false]; exact hL _

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

lemma norm_prod_pow_le_one (hx : ∀ a, ‖x a‖ ≤ 1) (d : Fin M →₀ ℕ) : ‖∏ i ∈ d.support, x i ^ d i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)

lemma norm_evalCoeffField_lt_one (hx : ∀ a, ‖x a‖ ≤ 1) (G : MvPolynomial (Fin M) K') (hG : ∀ β, ‖((AddMonoidAlgebra.coeff G β : K') : P)‖ < 1) :
    ‖evalCoeffField K' x G‖ < 1 := by
  rw [evalCoeffField, MvPolynomial.eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul]
  calc ‖K'.subtype (AddMonoidAlgebra.coeff G d)‖ * ‖∏ i ∈ d.support, x i ^ d i‖ ≤ ‖K'.subtype (AddMonoidAlgebra.coeff G d)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_prod_pow_le_one x hx d) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hG d

lemma evalCoeffField_mem (A : Subring P) (hK : K'.toSubring ≤ A) (hx : ∀ a, x a ∈ A) (G : MvPolynomial (Fin M) K') :
    evalCoeffField K' x G ∈ A := by
  rw [evalCoeffField, MvPolynomial.eval₂_eq]
  exact A.sum_mem fun d _ => A.mul_mem (hK (AddMonoidAlgebra.coeff G d).2) (A.prod_mem fun i _ => A.pow_mem (hx i) _)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma norm_frame_le_one (a : Fin U.M) : ‖U.x a‖ ≤ 1 := (U.aff.1 a).2

lemma eq_zero_of_sum_C_mul_X_mem_residueIdeal (c : Fin U.M → Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (h : ∑ l, C (c l) * X l ∈ U.I) : c = 0 := by
  classical
  obtain ⟨G, hG, hlt⟩ := (U.I_eq _).1 h
  rw [isReduction_iff] at hG
  by_contra hne
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, c l₀ ≠ 0 := by
    by_contra h'; push_neg at h'; exact hne (funext h')
  have hcoef : ∀ β, AddMonoidAlgebra.coeff (∑ l, C (c l) * X l : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) β =
      ∑ l, if Finsupp.single l 1 = β then c l else 0 := by
    intro β; rw [coeff_sum]; simp [coeff_C_mul, coeff_X]
  let a : Fin U.M → U.K' := fun l => AddMonoidAlgebra.coeff G (Finsupp.single l 1)
  let L : MvPolynomial (Fin U.M) U.K' := ∑ l, C (a l) * X l
  have hLc : ∀ β, AddMonoidAlgebra.coeff L β = ∑ l, if Finsupp.single l 1 = β then a l else 0 := by
    intro β; rw [coeff_sum]; simp [L, coeff_C_mul, coeff_X]
  have hR : ∀ β, ‖((AddMonoidAlgebra.coeff (G - L) β : U.K') : P)‖ < 1 := by
    intro β
    rw [MvPolynomial.coeff_sub, hLc]
    by_cases hβ : ∃ l, Finsupp.single l 1 = β
    · obtain ⟨l, rfl⟩ := hβ
      rw [Finset.sum_eq_single l]
      · simp [a]
      · intro b _ hb; rw [if_neg]; intro e; exact hb (Finsupp.single_left_injective one_ne_zero e)
      · simp
    · push_neg at hβ
      simp only [hβ, if_false, Finset.sum_const_zero, sub_zero]
      have h2 := (hG β).2
      rw [hcoef] at h2
      simp only [hβ, if_false, Finset.sum_const_zero] at h2
      exact (residueOfNormLeOne_eq_zero_iff (hG β).1).1 h2
  have hev : evalCoeffField U.K' U.x G = ∑ l, (a l : P) * U.x l + evalCoeffField U.K' U.x (G - L) := by
    have e : G = L + (G - L) := by ring
    conv_lhs => rw [e]
    simp [evalCoeffField, L, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum]
  have hsmall := norm_evalCoeffField_lt_one U.K' U.x (norm_frame_le_one U) (G - L) hR
  have ha₀' : ‖a l₀‖ = 1 := by
    refine norm_eq_one_of_residueOfNormLeOne_ne_zero (hG _).1 ?_
    change residueOfNormLeOne (AddMonoidAlgebra.coeff G _) ≠ 0
    rw [(hG _).2, hcoef, Finset.sum_eq_single l₀]
    · simpa using hl₀
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Finsupp.single_left_injective one_ne_zero e)
    · simp
  have ha₀ : ‖(a l₀ : P)‖ = 1 := ha₀'
  have hbig : 1 ≤ ‖∑ l, (a l : P) * U.x l‖ := by
    rw [← ha₀]; exact U.orth (fun l => (a l : P)) (fun l => (a l).2) l₀
  rw [hev, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)] at hlt
  exact absurd hlt (not_lt.2 (le_max_of_le_left hbig))

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

end FrameReduction
