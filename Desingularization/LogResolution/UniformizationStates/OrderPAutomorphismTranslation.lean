module

public import Desingularization.LogResolution.UniformizationStates.PeriodicContraction
public import Desingularization.CompleteValuedFields.DividedDifferenceNorm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

section DividedDifferenceUnit

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_single_mul (b : Fin j) (y z : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff (Finsupp.single b 1) (y * z) =
      coeff (Finsupp.single b 1) y * constantCoeff z + constantCoeff y * coeff (Finsupp.single b 1) z := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp only [Finset.sum_map, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map]
  rw [Finset.Nat.antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply]
  ring

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma norm_mul_sub_mul_le {x x' y y' : P} {ε : ℝ} (hx : ‖x - x'‖ ≤ ε) (hy : ‖y - y'‖ ≤ ε) (hy1 : ‖y‖ ≤ 1)
    (hx1 : ‖x'‖ ≤ 1) : ‖x * y - x' * y'‖ ≤ ε := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy1).trans hx
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans hy

theorem IsPeriodicContraction.exists_divDiff_eq_one (H : IsPeriodicContraction p τ a₀) :
    ∃ h : BoundedSeries j P, H.ordP.D h = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 ∧
      ∀ b, ‖coeff (Finsupp.single b 1) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if b = a₀ then 1 else 0)‖ ≤
        ‖constantCoeff (τ a₀)‖ := by
  set π := constantCoeff (τ a₀) with hπdef
  have hp2 := hp.out.two_le
  have hτ := H.isAdmissibleSubst
  have hX : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1)) := hasIntegralCoeffs_X_pow a₀ (p - 1)
  have hcl := norm_coeff_iterate_differenceQuotient_sub_derivation_le τ π hτ (norm_nonneg _) H.lt H.ne H.lt.le H.disp hX
  let xP : BoundedSeries j P := ⟨X a₀ ^ (p - 1), ⟨1, hX⟩⟩
  set A := (differenceQuotient τ π)^[p - 1] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))
  set g := (differenceQuotient τ π)^[p - 2] ((X a₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (p - 1))
  have hq : ((p - 1).factorial : P) ≠ 0 := (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) (by omega)).ne_zero
  have hq1 : ‖((p - 1).factorial : P)‖ = 1 := Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_natCast_eq_one hq
  have hA0 : ‖constantCoeff A - ((p - 1).factorial : P)‖ ≤ ‖π‖ := by
    have := (hcl (p - 1)).2.2 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_derivation_iterate_pred_X_pow_pred τ a₀ H.ne] at this
  have hAn : ‖constantCoeff A‖ = 1 := by
    have hlt : ‖constantCoeff A - ((p - 1).factorial : P)‖ < ‖((p - 1).factorial : P)‖ := by
      rw [hq1]; exact hA0.trans_lt H.lt
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
    rw [sub_add_cancel, max_eq_right hlt.le, hq1] at this; exact this
  obtain ⟨A', hA'i, hAA'⟩ := exists_hasIntegralCoeffs_mul_eq_one (hcl (p - 1)).1 hAn
  let Ab : BoundedSeries j P := H.ordP.D^[p - 1] xP
  have hAb : (Ab : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = A := H.coe_divDiff_iterate (p - 1) xP
  let A'b : BoundedSeries j P := ⟨A', ⟨1, hA'i⟩⟩
  have hinv : A'b * Ab = 1 := Subtype.ext (by
    show A' * (Ab : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1; rw [hAb, mul_comm, hAA'])
  have hDAb : H.ordP.D Ab = 0 := by
    show H.ordP.D (H.ordP.D^[p - 1] xP) = 0
    rw [← Function.iterate_succ_apply' H.ordP.D, show (p - 1).succ = p by omega]; exact H.ordP.iterate_divDiff_prime_eq_zero xP
  let h0 : BoundedSeries j P := H.ordP.D^[p - 2] xP * A'b
  have hDh0 : H.ordP.D h0 = 1 := by
    show H.ordP.D (H.ordP.D^[p - 2] xP * A'b) = 1
    rw [H.ordP.divDiff_mul, H.ordP.divDiff_eq_zero_of_mul_eq_one hinv hDAb, mul_zero, zero_add, H.ordP.endo_eq_self_of_divDiff_eq_zero (H.ordP.divDiff_eq_zero_of_mul_eq_one hinv hDAb),
      ← Function.iterate_succ_apply' H.ordP.D, show (p - 2).succ = p - 1 by omega, mul_comm, hinv]
  have hh0 : (h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = g * A' := by
    show ((H.ordP.D^[p - 2] xP : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * A' = _
    rw [H.coe_divDiff_iterate]
  refine ⟨h0 - algebraMap P (BoundedSeries j P) (constantCoeff (h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), ?_, ?_, ?_, fun b => ?_⟩
  · rw [H.ordP.divDiff_sub, hDh0, H.divDiff_algebraMap, sub_zero]
  · show Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) _)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, hh0, sub_eq_add_neg]
    have hgA : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g * A') := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (hcl (p - 2)).1 hA'i
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hgA (fun I => ?_)
    rw [map_neg, norm_neg]
    exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hgA)) I
  · show constantCoeff ((h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) _) = 0
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_sub, constantCoeff_C, sub_self]
  · show ‖coeff (Finsupp.single b 1) ((h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) _) - _‖ ≤ _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_sub, coeff_C, if_neg (by simp), sub_zero, hh0, coeff_single_mul]
    set q : P := ((p - 1).factorial : P)
    have hα : constantCoeff A * constantCoeff A' = 1 := by rw [← map_mul, hAA', map_one]
    have hα0 : constantCoeff A ≠ 0 := by intro h; rw [h, norm_zero] at hAn; exact zero_ne_one hAn
    have hA'0 : constantCoeff A' = (constantCoeff A)⁻¹ := eq_inv_of_mul_eq_one_right hα
    have hy : ‖constantCoeff A' - q⁻¹‖ ≤ ‖π‖ := by
      rw [hA'0, inv_sub_inv hα0 hq, norm_div, norm_mul, hAn, hq1, one_mul, div_one, norm_sub_rev]
      exact hA0
    have hsc := coeff_derivation_iterate_sub_two_X_pow_pred (p := p) τ a₀ H.ne hp2
    have hγb : ‖coeff (Finsupp.single b 1) g - (if b = a₀ then q else 0)‖ ≤ ‖π‖ := by
      have := (hcl (p - 2)).2.2 (Finsupp.single b 1)
      rwa [map_sub, hsc.2 b] at this
    have hγ0 : ‖constantCoeff g‖ ≤ ‖π‖ := by
      have := (hcl (p - 2)).2.2 0
      rwa [coeff_zero_eq_constantCoeff_apply, map_sub, hsc.1, sub_zero] at this
    have ht : (if b = a₀ then (1 : P) else 0) = (if b = a₀ then q else 0) * q⁻¹ := by
      split_ifs <;> simp [hq]
    rw [ht]
    have e : coeff (Finsupp.single b 1) g * constantCoeff A' + constantCoeff g * coeff (Finsupp.single b 1) A' -
        (if b = a₀ then q else 0) * q⁻¹ =
        (coeff (Finsupp.single b 1) g * constantCoeff A' - (if b = a₀ then q else 0) * q⁻¹) +
          constantCoeff g * coeff (Finsupp.single b 1) A' := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine norm_mul_sub_mul_le hγb hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hA'i) ?_
      split_ifs
      · rw [hq1]
      · simp
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hA'i _)).trans hγ0

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end DividedDifferenceUnit

section FallingBinomial

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma coe_fallingBinomial_eq_prod (S : Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData (BoundedSeries j P) p) (h : BoundedSeries j P) (hπS : ((S.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff (τ a₀)))
    {m : ℕ} (hm : m < p) :
    ((S.fallingBinomial h m : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (∏ k ∈ Finset.range m, ((h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C ((k : P) * constantCoeff (τ a₀)))) *
      C (((m.factorial : ℕ) : P)⁻¹) := by
  have hne : ((m.factorial : ℕ) : P) ≠ 0 := (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hm).ne_zero
  let u : (BoundedSeries j P)ˣ := ⟨((m.factorial : ℕ) : BoundedSeries j P), algebraMap P (BoundedSeries j P) (((m.factorial : ℕ) : P)⁻¹),
    by rw [← map_natCast (algebraMap P (BoundedSeries j P)), ← map_mul, mul_inv_cancel₀ hne, map_one],
    by rw [← map_natCast (algebraMap P (BoundedSeries j P)), ← map_mul, inv_mul_cancel₀ hne, map_one]⟩
  have hinv : Ring.inverse ((m.factorial : ℕ) : BoundedSeries j P) = algebraMap P (BoundedSeries j P) (((m.factorial : ℕ) : P)⁻¹) := by
    have : ((m.factorial : ℕ) : BoundedSeries j P) = (u : BoundedSeries j P) := rfl
    rw [this, Ring.inverse_unit]; rfl
  unfold Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.fallingBinomial Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.fallingProduct
  rw [hinv]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  congr 1
  rw [show (((∏ k ∈ Finset.range m, (h - (k : BoundedSeries j P) * S.π)) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      ∏ k ∈ Finset.range m, (((h - (k : BoundedSeries j P) * S.π) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from
        map_prod (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  show (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - ((k : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ((S.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [hπS, show ((k : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (k : P) from by rw [map_natCast]; rfl, ← map_mul]

lemma IsPeriodicContraction.coe_π (H : IsPeriodicContraction p τ a₀) : ((H.ordP.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff (τ a₀)) := by
  show ((algebraMap P (BoundedSeries j P) (constantCoeff (τ a₀)) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma IsPeriodicContraction.hasIntegralCoeffs_fallingBinomial (H : IsPeriodicContraction p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) {m : ℕ} (hm : m < p) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((H.ordP.fallingBinomial h m : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [coe_fallingBinomial_eq_prod H.ordP h H.coe_π hm]
  refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul ?_ (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ?_)
  · refine Finset.prod_induction _ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (fun x y hx hy => Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hx hy) Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_one (fun k _ => ?_)
    rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hh (fun I => ?_)
    rw [map_neg, norm_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C ?_ I
    rw [norm_mul]
    exact mul_le_one₀ (norm_natCast_le_one k) (norm_nonneg _) H.lt.le
  · rw [norm_inv, Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_natCast_eq_one (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hm).ne_zero, inv_one]

lemma IsPeriodicContraction.hasIntegralCoeffs_divDiff_iterate (H : IsPeriodicContraction p τ a₀) (k : ℕ) (f : BoundedSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((H.ordP.D^[k] f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (fun J => (H.norm_coeff_divDiff_le f J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))

lemma IsPeriodicContraction.hasIntegralCoeffs_components_of_eq_sum (H : IsPeriodicContraction p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hDh : H.ordP.D h = 1)
    (x : BoundedSeries j P) (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (z : ℕ → BoundedSeries j P) (hz : ∀ i, H.ordP.D (z i) = 0)
    (hs : x = ∑ i ∈ Finset.range p, z i * H.ordP.fallingBinomial h i) : ∀ m < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have Q : ∀ n, ∀ m, p - n ≤ m → m < p → Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro n
    induction n with
    | zero => intro m h1 h2; omega
    | succ n ih =>
      intro m h1 h2
      by_cases hmn : p - n ≤ m
      · exact ih m hmn h2
      have e1 : H.ordP.D^[m] x = ∑ i ∈ Finset.range p,
          ((if m < i then z i * H.ordP.fallingBinomial h (i - m) else 0) + (if i = m then z m else 0)) := by
        rw [hs, H.ordP.iterate_divDiff_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [H.ordP.iterate_divDiff_mul_fallingBinomial hDh (hz i) m (Finset.mem_range.1 hi)]
        by_cases hlt : m < i
        · rw [if_pos hlt.le, if_pos hlt, if_neg (by omega), add_zero]
        · by_cases heq : i = m
          · subst heq; rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, zero_add, Nat.sub_self,
              H.ordP.fallingBinomial_zero, mul_one]
          · rw [if_neg (by omega), if_neg hlt, if_neg heq, add_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range p) m (fun _ => z m),
        if_pos (Finset.mem_range.2 h2)] at e1
      have e2 : z m = H.ordP.D^[m] x - ∑ i ∈ Finset.range p, (if m < i then z i * H.ordP.fallingBinomial h (i - m) else 0) := by
        rw [e1]; ring
      rw [e2]
      show Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (((H.ordP.D^[m] x : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
        ((∑ i ∈ Finset.range p, (if m < i then z i * H.ordP.fallingBinomial h (i - m) else 0) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
      rw [sub_eq_add_neg]
      refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (H.hasIntegralCoeffs_divDiff_iterate m x hx) (fun I => ?_)
      rw [map_neg, norm_neg]
      rw [show ((∑ i ∈ Finset.range p, (if m < i then z i * H.ordP.fallingBinomial h (i - m) else 0) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
        ∑ i ∈ Finset.range p, (((if m < i then z i * H.ordP.fallingBinomial h (i - m) else 0) : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from
          map_sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _]
      refine norm_coeff_sum_le _ _ zero_le_one (fun i hi K => ?_) I
      split_ifs with hmi
      · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (ih i (by omega) (Finset.mem_range.1 hi)) (H.hasIntegralCoeffs_fallingBinomial hh (by
          have := Finset.mem_range.1 hi; omega)) K
      · simp
  intro m hm
  exact Q p m (by omega) hm

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsPeriodicContraction.coe_fallingBinomial_eq_prod_mul_self (H : IsPeriodicContraction p τ a₀) (h : BoundedSeries j P) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) :
    ((H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      (∏ k ∈ Finset.range (i - 1), ((h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (((k + 1 : ℕ) : P) * constantCoeff (τ a₀)))) *
        (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * C (((i.factorial : ℕ) : P)⁻¹) := by
  rw [coe_fallingBinomial_eq_prod H.ordP h H.coe_π hip]
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  rw [Finset.prod_range_succ', Nat.add_sub_cancel]
  simp

lemma IsPeriodicContraction.coeff_single_fallingBinomial_le (H : IsPeriodicContraction p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (h0 : constantCoeff (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) (c : Fin j) :
    constantCoeff ((H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 ∧
    (i = 1 → ((H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = h) ∧
    (2 ≤ i → ‖coeff (Finsupp.single c 1) ((H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖constantCoeff (τ a₀)‖) := by
  rw [H.coe_fallingBinomial_eq_prod_mul_self h hi hip]
  refine ⟨by simp [h0], fun h1 => by subst h1; simp, fun h2 => ?_⟩
  set R := ∏ k ∈ Finset.range (i - 1), ((h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (((k + 1 : ℕ) : P) * constantCoeff (τ a₀)))
  rw [show R * (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * C (((i.factorial : ℕ) : P)⁻¹) =
      C (((i.factorial : ℕ) : P)⁻¹) * (R * (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) by ring, coeff_C_mul, coeff_single_mul, h0, mul_zero,
    zero_add, norm_mul, norm_mul, norm_inv,
    Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_natCast_eq_one (Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure.DividedDifferenceData.isUnit_factorial_of_lt (A := P) (p := p) hip).ne_zero, inv_one, one_mul]
  have hR : ‖constantCoeff R‖ ≤ ‖constantCoeff (τ a₀)‖ := by
    simp only [R, map_prod, map_sub, h0, constantCoeff_C, zero_sub, norm_prod, norm_neg]
    have hle : ∀ k ∈ Finset.range (i - 1), ‖((k + 1 : ℕ) : P) * constantCoeff (τ a₀)‖ ≤
        ‖constantCoeff (τ a₀)‖ := fun k _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _)
    calc ∏ k ∈ Finset.range (i - 1), ‖((k + 1 : ℕ) : P) * constantCoeff (τ a₀)‖
        ≤ ∏ _k ∈ Finset.range (i - 1), ‖constantCoeff (τ a₀)‖ :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hle
      _ = ‖constantCoeff (τ a₀)‖ ^ (i - 1) := by simp
      _ ≤ ‖constantCoeff (τ a₀)‖ := pow_le_of_le_one (norm_nonneg _) H.lt.le (by omega)
  exact (mul_le_of_le_one_right (norm_nonneg _) (hh _)).trans hR

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsPeriodicContraction.norm_coeff_single_component_zero_sub_le (H : IsPeriodicContraction p τ a₀) {h : BoundedSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (h0 : constantCoeff (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0)
    (hlin : ∀ c, ‖coeff (Finsupp.single c 1) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if c = a₀ then 1 else 0)‖ ≤
      ‖constantCoeff (τ a₀)‖)
    (x : BoundedSeries j P) (z : ℕ → BoundedSeries j P) (hzi : ∀ m < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (z m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hs : x = ∑ i ∈ Finset.range p, z i * H.ordP.fallingBinomial h i) (c : Fin j) :
    ‖coeff (Finsupp.single c 1) (z 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (coeff (Finsupp.single c 1) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
      constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0))‖ ≤ ‖constantCoeff (τ a₀)‖ := by
  have hp2 := hp.out.two_le
  set e := Finsupp.single c 1
  let t : ℕ → P := fun i => coeff e (((z i * H.ordP.fallingBinomial h i : BoundedSeries j P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  have hx : coeff e (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ i ∈ Finset.range p, t i := by
    rw [hs, show ((∑ i ∈ Finset.range p, z i * H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      ∑ i ∈ Finset.range p, ((z i * H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from map_sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P).val _ _,
      map_sum]
  have ht0 : t 0 = coeff e (z 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    simp only [t, H.ordP.fallingBinomial_zero, mul_one]
  have hti : ∀ i, 1 ≤ i → i < p → t i = constantCoeff (z i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) *
      coeff e ((H.ordP.fallingBinomial h i : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun i hi hip => by
    simp only [t, Subalgebra.coe_mul, e]
    rw [coeff_single_mul, (H.coeff_single_fallingBinomial_le hh h0 hi hip c).1, mul_zero, zero_add]
  let s : ℕ → P := fun i => (if i = 0 then 0 else -t i) +
    (if i = 1 then constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) else 0)
  have hsum : coeff e (z 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (coeff e (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
      constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0)) = ∑ i ∈ Finset.range p, s i := by
    simp only [s, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range p) 1,
      if_pos (Finset.mem_range.2 (show 1 < p by omega))]
    have : ∑ i ∈ Finset.range p, (if i = 0 then (0 : P) else -t i) = -(∑ i ∈ Finset.range p, t i) + t 0 := by
      rw [← Finset.sum_neg_distrib]
      have hpt : ∀ i ∈ Finset.range p, (if i = 0 then (0 : P) else -t i) = -t i + (if i = 0 then t 0 else 0) :=
        fun i _ => by split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range p) 0,
        if_pos (Finset.mem_range.2 (by omega))]
    rw [this, hx, ht0]; ring
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i hi => ?_)
  have hip := Finset.mem_range.1 hi
  simp only [s]
  by_cases h0i : i = 0
  · subst h0i; simp
  by_cases h1i : i = 1
  · subst h1i
    rw [if_neg (by omega), if_pos rfl, hti 1 le_rfl (by omega), (H.coeff_single_fallingBinomial_le hh h0 le_rfl (by omega) c).2.1 rfl]
    rw [show -(constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * coeff e (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
      constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) =
      -(constantCoeff (z 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (coeff e (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if c = a₀ then 1 else 0))) by ring,
      norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (hzi 1 (by omega)))).trans
      (hlin c)
  · rw [if_neg h0i, if_neg h1i, add_zero, norm_neg, hti i (by omega) hip, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (hzi i hip))).trans
      ((H.coeff_single_fallingBinomial_le hh h0 (by omega) hip c).2.2 (by omega))

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end FallingBinomial

section ShearMatrix

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_prod_sub_le {ι : Type*} (s : Finset ι) (x y : ι → P) {ε : ℝ} (hε : 0 ≤ ε)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1) (hxy : ∀ i ∈ s, ‖x i - y i‖ ≤ ε) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        (x a - y a) * ∏ i ∈ s, x i + y a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [e]
    have hX : ‖∏ i ∈ s, x i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hX).trans (hxy a (Finset.mem_insert_self a s))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hy a (Finset.mem_insert_self a s))).trans
        (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hy i (Finset.mem_insert_of_mem hi))
          (fun i hi => hxy i (Finset.mem_insert_of_mem hi)))

lemma norm_det_sub_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) P) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i k, ‖M i k‖ ≤ 1) (hN : ∀ i k, ‖N i k‖ ≤ 1) (hMN : ∀ i k, ‖M i k - N i k‖ ≤ ε) :
    ‖M.det - N.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε (fun σ _ => ?_)
  rw [← smul_sub]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact norm_prod_sub_le _ _ _ hε (fun i _ => hM _ _) (fun i _ => hN _ _) (fun i _ => hMN _ _)
  · rw [h, Units.neg_smul, one_smul, norm_neg]
    exact norm_prod_sub_le _ _ _ hε (fun i _ => hM _ _) (fun i _ => hN _ _) (fun i _ => hMN _ _)

def shearMatrix {n : ℕ} (a₀ : Fin n) (lam : Fin n → P) : Matrix (Fin n) (Fin n) P :=
  Matrix.of fun m c => (if m = c then 1 else 0) - (if m = a₀ then 0 else lam m) * (if c = a₀ then 1 else 0)

lemma det_shearMatrix {n : ℕ} (a₀ : Fin n) (lam : Fin n → P) : (shearMatrix a₀ lam).det = 1 := by
  have : shearMatrix a₀ lam = 1 + Matrix.replicateCol Unit (fun m => -(if m = a₀ then 0 else lam m)) *
      Matrix.replicateRow Unit (fun c => if c = a₀ then (1 : P) else 0) := by
    ext m c
    simp [shearMatrix, Matrix.one_apply, Matrix.replicateCol, Matrix.replicateRow, Matrix.mul_apply]
    split_ifs <;> ring
  rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct]
  rw [add_eq_left]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  split_ifs with h <;> simp [h]

lemma norm_det_eq_one_of_near_shearMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) P) (a₀ : Fin n) (lam : Fin n → P) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hM : ∀ i k, ‖M i k‖ ≤ 1) (hlam : ∀ m, ‖lam m‖ ≤ 1)
    (hMN : ∀ i k, ‖M i k - shearMatrix a₀ lam i k‖ ≤ ε) : ‖M.det‖ = 1 := by
  have hN : ∀ i k, ‖shearMatrix a₀ lam i k‖ ≤ 1 := fun i k => by
    simp only [shearMatrix, Matrix.of_apply]
    refine (Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates.norm_sub_le_max _ _).trans (max_le (by split_ifs <;> simp) ?_)
    rw [norm_mul]
    refine mul_le_one₀ (by split_ifs <;> simp [hlam]) (norm_nonneg _) (by split_ifs <;> simp)
  have h := norm_det_sub_le M (shearMatrix a₀ lam) hε0 hM hN hMN
  rw [det_shearMatrix] at h
  have hlt : ‖M.det - 1‖ < ‖(1 : P)‖ := by rw [norm_one]; exact h.trans_lt hε
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
  rw [sub_add_cancel, max_eq_right hlt.le, norm_one] at this; exact this

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end ShearMatrix

section PivotCoordinates

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

noncomputable def IsPeriodicContraction.pivotCoordinate (H : IsPeriodicContraction p τ a₀) : BoundedSeries j P := Classical.choose H.exists_divDiff_eq_one

lemma IsPeriodicContraction.divDiff_pivotCoordinate (H : IsPeriodicContraction p τ a₀) : H.ordP.D H.pivotCoordinate = 1 := (Classical.choose_spec H.exists_divDiff_eq_one).1
lemma IsPeriodicContraction.hasIntegralCoeffs_pivotCoordinate (H : IsPeriodicContraction p τ a₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (Classical.choose_spec H.exists_divDiff_eq_one).2.1
lemma IsPeriodicContraction.constantCoeff_pivotCoordinate (H : IsPeriodicContraction p τ a₀) : constantCoeff (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
  (Classical.choose_spec H.exists_divDiff_eq_one).2.2.1
lemma IsPeriodicContraction.norm_coeff_single_pivotCoordinate_sub_le (H : IsPeriodicContraction p τ a₀) (b : Fin j) :
    ‖coeff (Finsupp.single b 1) (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - (if b = a₀ then 1 else 0)‖ ≤ ‖constantCoeff (τ a₀)‖ :=
  (Classical.choose_spec H.exists_divDiff_eq_one).2.2.2 b

noncomputable def boundedX (m : Fin j) : BoundedSeries j P := ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩

noncomputable def IsPeriodicContraction.decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) : ℕ → BoundedSeries j P :=
  Classical.choose (H.ordP.exists_sum_fallingBinomial H.divDiff_pivotCoordinate (boundedX m))

lemma IsPeriodicContraction.divDiff_decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) (i : ℕ) : H.ordP.D (H.decompSeq m i) = 0 :=
  (Classical.choose_spec (H.ordP.exists_sum_fallingBinomial H.divDiff_pivotCoordinate (boundedX m))).1 i
lemma IsPeriodicContraction.boundedX_eq_sum_decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) :
    boundedX m = ∑ i ∈ Finset.range p, H.decompSeq m i * H.ordP.fallingBinomial H.pivotCoordinate i :=
  (Classical.choose_spec (H.ordP.exists_sum_fallingBinomial H.divDiff_pivotCoordinate (boundedX m))).2

lemma IsPeriodicContraction.hasIntegralCoeffs_decompSeq (H : IsPeriodicContraction p τ a₀) (m : Fin j) : ∀ i < p, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.decompSeq m i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  H.hasIntegralCoeffs_components_of_eq_sum H.hasIntegralCoeffs_pivotCoordinate H.divDiff_pivotCoordinate (boundedX m) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m) (H.decompSeq m) (H.divDiff_decompSeq m) (H.boundedX_eq_sum_decompSeq m)

noncomputable def IsPeriodicContraction.coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  if m = a₀ then (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  else (H.decompSeq m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C (constantCoeff (H.decompSeq m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

lemma IsPeriodicContraction.hasIntegralCoeffs_coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (H.coordinates m) := by
  unfold IsPeriodicContraction.coordinates; split_ifs
  · exact H.hasIntegralCoeffs_pivotCoordinate
  · have hz := H.hasIntegralCoeffs_decompSeq m 0 hp.out.pos
    rw [sub_eq_add_neg]
    refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add hz (fun I => ?_)
    rw [map_neg, norm_neg]; exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs hz) I

lemma IsPeriodicContraction.constantCoeff_coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) : constantCoeff (H.coordinates m) = 0 := by
  unfold IsPeriodicContraction.coordinates; split_ifs
  · exact H.constantCoeff_pivotCoordinate
  · rw [map_sub, constantCoeff_C, sub_self]

lemma IsPeriodicContraction.coe_endo (H : IsPeriodicContraction p τ a₀) (f : BoundedSeries j P) : ((H.ordP.T f : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f := rfl

lemma IsPeriodicContraction.comp_coordinates (H : IsPeriodicContraction p τ a₀) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (H.coordinates m) = H.coordinates m + if m = a₀ then C (constantCoeff (τ a₀)) else 0 := by
  unfold IsPeriodicContraction.coordinates
  by_cases hm : m = a₀
  · rw [if_pos hm, if_pos hm, ← H.coe_endo, H.ordP.hT, H.divDiff_pivotCoordinate, mul_one]
    show (H.pivotCoordinate : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ((H.ordP.π : BoundedSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
    rw [H.coe_π]
  · simp only [hm, if_false, add_zero]
    have hz : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H.decompSeq m 0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (H.decompSeq m 0).2
    rw [comp_sub_of_hasBoundedCoeffs H.isAdmissibleSubst (norm_nonneg _) H.lt hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, ← H.coe_endo,
      H.ordP.endo_eq_self_of_divDiff_eq_zero (H.divDiff_decompSeq m 0)]

lemma IsPeriodicContraction.norm_coeff_single_coordinates_sub_shearMatrix_le (H : IsPeriodicContraction p τ a₀) (m c : Fin j) :
    ‖coeff (Finsupp.single c 1) (H.coordinates m) -
      shearMatrix a₀ (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c‖ ≤ ‖constantCoeff (τ a₀)‖ := by
  by_cases hm : m = a₀
  · subst hm
    have e : shearMatrix m (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c = if c = m then 1 else 0 := by
      simp only [shearMatrix, Matrix.of_apply, if_true, zero_mul, sub_zero]
      by_cases h : c = m
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [e]
    unfold IsPeriodicContraction.coordinates; rw [if_pos rfl]
    exact H.norm_coeff_single_pivotCoordinate_sub_le c
  · have e : shearMatrix a₀ (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m c =
        (if m = c then 1 else 0) - constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (if c = a₀ then 1 else 0) := by
      simp only [shearMatrix, Matrix.of_apply, if_neg hm]
    have ex : coeff (Finsupp.single c 1) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if m = c then 1 else 0 := by
      rw [coeff_X]
      by_cases h : m = c
      · subst h; simp
      · rw [if_neg h, if_neg]
        intro h'; exact h ((Finsupp.single_left_inj one_ne_zero).1 h').symm
    rw [e, ← ex]
    unfold IsPeriodicContraction.coordinates; rw [if_neg hm, map_sub, coeff_C, if_neg (by simp), sub_zero]
    exact H.norm_coeff_single_component_zero_sub_le H.hasIntegralCoeffs_pivotCoordinate H.constantCoeff_pivotCoordinate H.norm_coeff_single_pivotCoordinate_sub_le (boundedX m) (H.decompSeq m) (H.hasIntegralCoeffs_decompSeq m) (H.boundedX_eq_sum_decompSeq m) c

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end PivotCoordinates

section CoordinateChange

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsPeriodicContraction.norm_det_coeff_single_coordinates (H : IsPeriodicContraction p τ a₀) :
    ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (H.coordinates a)).det‖ = 1 :=
  norm_det_eq_one_of_near_shearMatrix _ a₀ (fun m => constantCoeff (H.decompSeq m 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (norm_nonneg _) H.lt
    (fun a b => H.hasIntegralCoeffs_coordinates a _)
    (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (H.hasIntegralCoeffs_decompSeq m 1 hp.out.one_lt))
    (fun a b => H.norm_coeff_single_coordinates_sub_shearMatrix_le a b)

lemma IsPeriodicContraction.norm_constantCoeff_jacobian_coordinates (H : IsPeriodicContraction p τ a₀) : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian H.coordinates)‖ = 1 := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  convert H.norm_det_coeff_single_coordinates using 3
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma IsPeriodicContraction.isAutFixingOrigin_coordinates (H : IsPeriodicContraction p τ a₀) : Desingularization.LogResolution.FiberSystems.IsAutFixingOrigin H.coordinates :=
  ⟨⟨fun m => ⟨H.hasIntegralCoeffs_coordinates m, by rw [H.constantCoeff_coordinates]; simp⟩, H.norm_constantCoeff_jacobian_coordinates⟩, H.constantCoeff_coordinates⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {a₀ : Fin j}

lemma IsPeriodicContraction.isAdmissibleSubst_coordinates (H : IsPeriodicContraction p τ a₀) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖constantCoeff (τ a₀)‖ H.coordinates := fun m =>
  ⟨H.hasIntegralCoeffs_coordinates m, by rw [H.constantCoeff_coordinates, norm_zero]; exact norm_nonneg _⟩

lemma IsPeriodicContraction.comp_comp_coordinates_eq_comp_translation (H : IsPeriodicContraction p τ a₀) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a₀ (constantCoeff (τ a₀))) F) := by
  have h0 := norm_nonneg (constantCoeff (τ a₀))
  have hT := isAdmissibleSubst_translation a₀ (constantCoeff (τ a₀)) H.lt.le
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissibleSubst H.isAdmissibleSubst_coordinates h0 H.lt hF, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissibleSubst_coordinates hT h0 H.lt hF]
  congr 1; funext m
  rw [H.comp_coordinates m]
  unfold translation
  split_ifs
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add H.isAdmissibleSubst_coordinates h0 H.lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
  · rw [add_zero, add_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

lemma constantCoeff_comp_eq_zero {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : ∀ m, constantCoeff (v m) = 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : constantCoeff g = 0) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp v g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, tsum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff_apply, hg, zero_mul]
  · intro I hI
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst hv I 0 (by
      rw [map_zero]; exact Nat.pos_of_ne_zero (fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h))), mul_zero]

theorem IsPeriodicContraction.invariantsAreSeriesIn (H : IsPeriodicContraction p τ a₀) :
    Desingularization.LogResolution.FiberSystems.InvariantsAreSeriesIn {τ} fun m => (subst H.coordinates (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ (constantCoeff (τ a₀)) m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  set π := constantCoeff (τ a₀)
  have h0 := norm_nonneg π
  obtain ⟨G, hG, hvG, hGv⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero H.hasIntegralCoeffs_coordinates H.constantCoeff_coordinates H.norm_det_coeff_single_coordinates
  have hG' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hG h0
  have hAS := isAdmissibleSubst_zero_artinSchreierSubst (P := P) (p := p) a₀ hp.out.one_lt.le H.lt.le
  have hAS' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ π) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hAS h0
  have hGv' : ∀ {Y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Y → Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates Y) = Y := fun hY => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hG' H.isAdmissibleSubst_coordinates h0 H.lt hY]
    have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp G (H.coordinates m)) = fun m => X m := funext hGv
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  have hw : ∀ m, subst H.coordinates (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ π m) :=
    fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst H.constantCoeff_coordinates _).symm
  have hw0 : ∀ m, constantCoeff (subst H.coordinates (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 0 := fun m => by
    rw [hw]; exact constantCoeff_comp_eq_zero H.constantCoeff_coordinates (constantCoeff_artinSchreierSubst a₀ π m)
  have hwA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (fun m => subst H.coordinates (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m => by
    refine ⟨?_, by rw [hw0, norm_zero]; exact h0⟩
    show Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (subst H.coordinates (Desingularization.LogResolution.FiberSystems.artinSchreierSubst p a₀ π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    rw [hw]
    exact fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp H.isAdmissibleSubst_coordinates h0 H.lt.le ⟨1, (hAS m).1⟩) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le H.isAdmissibleSubst_coordinates h0 H.lt.le ⟨1, (hAS m).1⟩).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hAS m).1))
  intro f hf
  constructor
  · intro hinv
    have hτf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f = f := hinv τ rfl
    set F := Desingularization.NonarchimedeanAnalysis.Polydisc.comp G f
    have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hG' h0 H.lt.le hf
    have hfF : f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates F := by
      show f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G f)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissibleSubst_coordinates hG' h0 H.lt hf]
      have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp H.coordinates (G m)) = fun m => X m := funext hvG
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    have hFt : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translation a₀ π) F = F := by
      have e1 := H.comp_comp_coordinates_eq_comp_translation hFb
      rw [← hfF, hτf] at e1
      have := congrArg (Desingularization.NonarchimedeanAnalysis.Polydisc.comp G) e1
      rw [hGv' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_translation a₀ π H.lt.le) h0 H.lt.le hFb)] at this
      exact this.symm
    obtain ⟨g, hg, hFg⟩ := (comp_translation_eq_self_iff a₀ π H.ne H.lt hFb).1 hFt
    refine ⟨g, hg, ?_⟩
    rw [hfF, hFg, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (constantCoeff_artinSchreierSubst a₀ π), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissibleSubst_coordinates hAS' h0 H.lt hg,
      ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0]
    congr 1; funext m; exact (hw m).symm
  · rintro ⟨g, hg, rfl⟩ δ hδ
    rw [Set.mem_singleton_iff] at hδ; subst hδ
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp H.isAdmissibleSubst hwA h0 H.lt hg]
    congr 1; funext m
    rw [hw, H.comp_comp_coordinates_eq_comp_translation ⟨1, (hAS m).1⟩, comp_translation_artinSchreierSubst a₀ π H.lt m]

end

end Desingularization.LogResolution.AlgClosedValuedFields.DifferenceQuotients

end CoordinateChange

section OrderPAutomorphismTranslation

open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

theorem orderPAutIsTranslation {p : ℕ} [Fact p.Prime] : Desingularization.LogResolution.FiberSystems.OrderPAutIsTranslation.{u} p := by
  intro j P _ _ _ hM τ a₀ hτ hne hdisp hper
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hM.sph
  have H : DifferenceQuotients.IsPeriodicContraction p τ a₀ := ⟨fun m => (hτ.1 m).1, hne, (hτ.1 a₀).2, hdisp, hper⟩
  exact ⟨H.coordinates, a₀, constantCoeff (τ a₀), H.isAutFixingOrigin_coordinates, rfl, H.comp_coordinates, H.invariantsAreSeriesIn⟩

end Desingularization.LogResolution.AlgClosedValuedFields

end OrderPAutomorphismTranslation
