module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Desingularization.LogResolution.OrthonormalFrames.NormEvalLowerBound
public import Desingularization.LogResolution.OrthonormalFrames.UltrametricPolynomialEstimates
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.PowerSeriesOrder.SimpleRootPowMem

@[expose] public section

section PBasisCoefficient

open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {t : Fin n → K} {s : ℕ}

noncomputable def pBasisMonomial (t : Fin n → K) (I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) : K := ∏ m, t m.1 ^ (I m : ℕ)

open Classical in
noncomputable def pBasisCoeff (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (x : K) : (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K :=
  if hx : x = 0 then 0 else Classical.choose (hgr.2.2 x hx)

lemma pBasisCoeff_zero (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) : pBasisCoeff v hgr 0 = 0 := by simp [pBasisCoeff]

lemma valuation_sub_sum_pBasisCoeff_lt (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (x : K) (hx : x ≠ 0) :
    v (x - ∑ I, pBasisMonomial t I * pBasisCoeff v hgr x I ^ p) < v x := by
  have := Classical.choose_spec (hgr.2.2 x hx)
  simp only [pBasisCoeff, hx, dite_false, pBasisMonomial]
  exact this

lemma valuation_pBasisMonomial_mul_pBasisCoeff_pow_le (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (x : K) (I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) :
    v (pBasisMonomial t I * pBasisCoeff v hgr x I ^ p) ≤ v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [pBasisCoeff_zero, (Fact.out : p.Prime).ne_zero]
  have h1 := hgr.1 (pBasisCoeff v hgr x) I
  have h2 := valuation_sub_sum_pBasisCoeff_lt v hgr x hx
  have h3 : v (∑ I, pBasisMonomial t I * pBasisCoeff v hgr x I ^ p) = v x := by
    have := Valuation.map_sub_eq_of_lt_left v h2
    rw [sub_sub_cancel] at this
    exact this
  simp only [pBasisMonomial] at h3 ⊢
  exact h1.trans h3.le

theorem exists_valuation_sub_sum_mul_pow_lt (hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p t s) (B : Subring K) (hB : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ B) (N : ℕ) :
    ∀ h : K, h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ i, b i ∈ B) ∧
      (∀ i, v (b i * a i ^ p ^ N) ≤ v h) ∧ v (h - ∑ i, b i * a i ^ p ^ N) < v h := by
  induction N with
  | zero =>
    intro h hh
    refine ⟨1, fun _ => 1, fun _ => h, fun _ => B.one_mem, fun _ => by simp, ?_⟩
    simpa using (Valuation.pos_iff v).2 hh
  | succ N ih =>
    intro h hh
    obtain ⟨r, b, a, hb, hle, hlt⟩ := ih h hh
    have hvh : 0 < v h := (Valuation.pos_iff v).2 hh
    let e := Fintype.equivFin (Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p))
    let b' : Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K := fun x => b x.1 * pBasisMonomial t x.2 ^ p ^ N
    let a' : Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) → K := fun x => pBasisCoeff v hgr (a x.1) x.2
    refine ⟨Fintype.card (Fin r × (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p)), fun i => b' (e.symm i), fun i => a' (e.symm i),
      ?_, ?_, ?_⟩
    · intro i
      refine B.mul_mem (hb _) (B.pow_mem ?_ _)
      exact B.prod_mem fun m _ => B.pow_mem (hB m) _
    · intro i
      simp only [b', a']
      generalize e.symm i = x
      obtain ⟨i0, I⟩ := x
      have : b i0 * pBasisMonomial t I ^ p ^ N * pBasisCoeff v hgr (a i0) I ^ p ^ (N + 1) =
          b i0 * (pBasisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        rw [mul_pow, ← pow_mul, ← pow_succ']; ring
      rw [this]
      calc v (b i0 * (pBasisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N)
          = v (b i0) * v (pBasisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by rw [map_mul, map_pow]
        _ ≤ v (b i0) * v (a i0) ^ p ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (valuation_pBasisMonomial_mul_pBasisCoeff_pow_le v hgr _ _) _) (by positivity)
        _ = v (b i0 * a i0 ^ p ^ N) := by rw [map_mul, map_pow]
        _ ≤ v h := hle i0
    · have hsum : ∑ i, b' (e.symm i) * a' (e.symm i) ^ p ^ (N + 1) =
          ∑ i0, b i0 * (∑ I, pBasisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        rw [Equiv.sum_comp e.symm (fun x => b' x * a' x ^ p ^ (N + 1)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        rw [sum_pow_char_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [b', a']
        rw [mul_pow, ← pow_mul, ← pow_succ']; ring
      rw [hsum]
      have hsplit : h - ∑ i0, b i0 * (∑ I, pBasisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N =
          (h - ∑ i, b i * a i ^ p ^ N) +
            ∑ i0, b i0 * (a i0 - ∑ I, pBasisMonomial t I * pBasisCoeff v hgr (a i0) I ^ p) ^ p ^ N := by
        simp only [sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsplit]
      refine Valuation.map_add_lt v hlt (Valuation.map_sum_lt v hvh.ne' fun i0 _ => ?_)
      rcases eq_or_ne (a i0) 0 with ha | ha
      · rw [ha, pBasisCoeff_zero]
        simp [(Fact.out : p.Prime).ne_zero, hvh]
      rcases eq_or_ne (b i0) 0 with hb0 | hb0
      · simp [hb0, hvh]
      refine lt_of_lt_of_le ?_ (hle i0)
      rw [map_mul, map_mul, map_pow, map_pow]
      have hb0' : 0 < v (b i0) := (Valuation.pos_iff v).2 hb0
      refine mul_lt_mul_of_pos_left ?_ hb0'
      exact pow_lt_pow_left₀ (valuation_sub_sum_pBasisCoeff_lt v hgr _ ha) (by positivity) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

end PBasisCoefficient

section ResidueClassPowers

open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma residue_eq_iff_norm_sub_lt_one (a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) :
    IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) b ↔ ‖(a : Q) - b‖ < 1 := by
  have e : ((a - b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = (a : Q) - b := rfl
  have hab : ‖((a - b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (a - b).2
  rw [e] at hab
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    by_contra h'
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (a - b)).2 (by rw [e]; exact le_antisymm hab (not_lt.1 h'))
    exact this h
  · intro h
    by_contra h'
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (a - b)).1 h'
    rw [e] at this
    linarith

noncomputable def residueSubfield (K' : Subfield Q) : Subfield (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) where
  carrier := {r | ∃ a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q, (a : Q) ∈ K' ∧ IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a = r}
  zero_mem' := ⟨0, K'.zero_mem, map_zero _⟩
  one_mem' := ⟨1, K'.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, K'.add_mem ha hb, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, K'.mul_mem ha hb, map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, K'.neg_mem ha, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h0 : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a = 0
    · exact ⟨0, K'.zero_mem, by rw [h0, _root_.inv_zero, map_zero]⟩
    have h1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 h0
    have hne : (a : Q) ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    let b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨(a : Q)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (by rw [norm_inv, h1, inv_one])⟩
    refine ⟨b, K'.inv_mem ha, ?_⟩
    have hab : a * b = 1 := by ext; simp [b, hne]
    have := congrArg (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) hab
    rw [map_mul, map_one] at this
    exact (eq_inv_of_mul_eq_one_right this)

lemma residue_mem_residueSubfield {K' : Subfield Q} {a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q} (ha : (a : Q) ∈ K') :
    IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) a ∈ residueSubfield K' := ⟨a, ha, rfl⟩

open Polynomial in
theorem exists_norm_sub_lt_one_of_norm_pow_sub_lt_one {p : ℕ} [Fact p.Prime] [CharP Q p] (K' : Subfield Q) (x : Q) (hx : ‖x‖ ≤ 1)
    (g : Q[X]) (hg : ∀ i, g.coeff i ∈ K' ∧ ‖g.coeff i‖ ≤ 1) (h0 : ‖g.eval x‖ < 1)
    (h1 : ‖(derivative g).eval x‖ = 1) (m : ℕ) (c₀ : Q) (hc₀ : c₀ ∈ K') (hxc : ‖x ^ p ^ m - c₀‖ < 1) :
    ∃ c ∈ K', ‖x - c‖ < 1 := by
  have hcp : CharP (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    have : ((p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = 0 := by simp
    have h2 : (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) = 0 := Subtype.ext this
    rw [← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) p, h2, map_zero]
  obtain ⟨gO, hgO⟩ : g ∈ lifts (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype :=
    (lifts_iff_coeff_lifts g).2 fun i => ⟨⟨g.coeff i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hg i).2⟩, rfl⟩
  have hgO' : gO.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype = g := hgO
  let xo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩
  have ev : ∀ P : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)[X], ((P.eval xo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = (P.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype).eval x := by
    intro P
    rw [eval_map]
    exact (eval₂_at_apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype xo).symm
  have hc0 : ‖c₀‖ ≤ 1 := by
    have : c₀ = x ^ p ^ m - (x ^ p ^ m - c₀) := by ring
    rw [this]; exact norm_sub_le_of_norm_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hxc.le
  let co : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q := ⟨c₀, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hc0⟩
  have hmem := Desingularization.FiniteGeneration.AlgebraicIndependenceBounds.mem_of_isSimpleRoot_of_pow_mem (residueSubfield K') (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) xo)
    (gO.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))) (fun i => by
      rw [Polynomial.coeff_map]
      refine residue_mem_residueSubfield ?_
      have := congrArg (fun P => P.coeff i) hgO'
      simp only [Polynomial.coeff_map] at this
      show ((gO.coeff i : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) ∈ K'
      have e : ((gO.coeff i : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype (gO.coeff i) := rfl
      rw [e, this]; exact (hg i).1)
    (by
      rw [eval_map, eval₂_at_apply, ← map_zero (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)), residue_eq_iff_norm_sub_lt_one]
      have := ev gO
      rw [hgO'] at this
      rw [show ((eval xo gO : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) - ((0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) : Q) = eval x g by rw [this]; simp]
      exact h0)
    (by
      rw [Polynomial.derivative_map, eval_map, eval₂_at_apply]
      intro h
      have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one ((derivative gO).eval xo)).2 (by
        rw [ev, ← Polynomial.derivative_map, hgO']; exact h1)
      exact this h)
    m (by
      rw [← map_pow]
      have : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) (xo ^ p ^ m) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q) co := by
        rw [residue_eq_iff_norm_sub_lt_one]; simpa [xo, co] using hxc
      rw [this]; exact residue_mem_residueSubfield hc₀)
  obtain ⟨c, hcK, hc⟩ := hmem
  refine ⟨c, hcK, ?_⟩
  have := (residue_eq_iff_norm_sub_lt_one xo c).1 hc.symm
  simpa [xo] using this

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

end ResidueClassPowers

section MonicApproximateRoot

open scoped NNReal

universe u

namespace Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

open Polynomial in
theorem exists_monic_norm_coeff_le_one_norm_eval_lt_one (Kj : Subfield Q) (G : Q[X]) (hG : ∀ i, G.coeff i ∈ Kj ∧ ‖G.coeff i‖ ≤ 1)
    (hone : ∃ i, ‖G.coeff i‖ = 1) (y : Q) (hy : ‖y‖ ≤ 1) (hGy : ‖G.eval y‖ < 1) :
    ∃ F : Polynomial Kj, F.Monic ∧ (∀ i, ‖F.coeff i‖ ≤ 1) ∧ ‖(F.map Kj.subtype).eval y‖ < 1 := by
  classical
  set S := (Finset.range (G.natDegree + 1)).filter (fun i => ‖G.coeff i‖ = 1)
  obtain ⟨i0, hi0⟩ := hone
  have hi0S : i0 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), hi0⟩
    refine le_natDegree_of_ne_zero ?_
    intro h; rw [h, norm_zero] at hi0; exact zero_ne_one hi0
  have hne : S.Nonempty := ⟨i0, hi0S⟩
  set d := S.max' hne
  have hdS : d ∈ S := S.max'_mem hne
  have hd1 : ‖G.coeff d‖ = 1 := (Finset.mem_filter.1 hdS).2
  have hdn : d < G.natDegree + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hdS).1
  have hmax : ∀ i, d < i → ‖G.coeff i‖ < 1 := by
    intro i hi
    by_cases hin : i < G.natDegree + 1
    · rcases lt_or_eq_of_le (hG i).2 with h | h
      · exact h
      · exact absurd (S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hin, h⟩)) (not_le.2 hi)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact zero_lt_one
  set u := G.coeff d
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hd1; exact zero_ne_one hd1
  let c : Fin d → Kj := fun i => ⟨G.coeff i / u, Kj.div_mem (hG i).1 (hG d).1⟩
  have hc : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    show ‖G.coeff i / u‖ ≤ 1
    rw [norm_div, hd1, div_one]; exact (hG i).2
  refine ⟨X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_, ?_⟩
  · intro n
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    refine norm_add_le_of_norm_le ?_ (norm_sum_le_of_norm_le _ _ zero_le_one fun i _ => ?_)
    · split_ifs <;> simp
    · rw [coeff_C_mul_X_pow]; split_ifs
      · exact hc i
      · simp
  · set Fk : Polynomial Kj := X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)
    have hev0 : (Fk.map Kj.subtype).eval y = y ^ d + ∑ i : Fin d, (G.coeff i / u) * y ^ (i : ℕ) := by
      simp only [Fk, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
      rfl
    have hev : u * (Fk.map Kj.subtype).eval y = ∑ i ∈ Finset.range (d + 1), G.coeff i * y ^ i := by
      rw [hev0, Finset.sum_range_succ, Fin.sum_univ_eq_sum_range (fun i => (G.coeff i / u) * y ^ i) d,
        mul_add, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have hsplit := Finset.sum_range_add_sum_Ico (fun i => G.coeff i * y ^ i) (Nat.succ_le_of_lt hdn)
    rw [← eval_eq_sum_range] at hsplit
    have htail : ‖∑ i ∈ Finset.Ico (d + 1) (G.natDegree + 1), G.coeff i * y ^ i‖ < 1 :=
      norm_sum_lt_of_norm_lt _ _ zero_lt_one fun i hi => by
        rw [norm_mul, norm_pow]
        calc ‖G.coeff i‖ * ‖y‖ ^ i ≤ ‖G.coeff i‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hy
          _ < 1 := by rw [mul_one]; exact hmax i (by have := (Finset.mem_Ico.1 hi).1; omega)
    have hhead : ‖∑ i ∈ Finset.range (d + 1), G.coeff i * y ^ i‖ < 1 := by
      have : ∑ i ∈ Finset.range (d + 1), G.coeff i * y ^ i =
          G.eval y - ∑ i ∈ Finset.Ico (d + 1) (G.natDegree + 1), G.coeff i * y ^ i := by
        rw [← hsplit]; ring
      rw [this, sub_eq_add_neg]
      exact norm_add_lt_of_norm_lt hGy (by rw [norm_neg]; exact htail)
    rw [← hev, norm_mul, hd1, one_mul] at hhead
    exact hhead

theorem exists_norm_pow_sub_lt_one_of_orthogonal_basis {p : ℕ} [Fact p.Prime] [CharP Q p] (K' Kj : Subfield Q) {d e : ℕ} (b : Fin d → Q)
    (hb : ∀ i, b i ∈ Kj ∧ ‖b i‖ ≤ 1 ∧ ∃ c ∈ K', ‖b i ^ p ^ e - c‖ < 1)
    (hspan : ∀ x ∈ Kj, ∃ c : Fin d → Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i)
    (horth : ∀ c : Fin d → Q, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖)
    (x : Q) (hx : x ∈ Kj) (hx1 : ‖x‖ ≤ 1) : ∃ c ∈ K', ‖x ^ p ^ e - c‖ < 1 := by
  choose c' hc'K hc' using fun i => (hb i).2.2
  obtain ⟨c, hcK, rfl⟩ := hspan x hx
  refine ⟨∑ i, c i ^ p ^ e * c' i, K'.sum_mem fun i _ => K'.mul_mem (K'.pow_mem (hcK i) _) (hc'K i), ?_⟩
  rw [sum_pow_char_pow, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_norm_lt _ _ zero_lt_one fun i _ => ?_
  rw [mul_pow, ← mul_sub, norm_mul, norm_pow]
  calc ‖c i‖ ^ p ^ e * ‖b i ^ p ^ e - c' i‖ ≤ 1 * ‖b i ^ p ^ e - c' i‖ := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) ((horth c hcK i).trans hx1)
    _ < 1 := by rw [one_mul]; exact hc' i

end
end Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

end MonicApproximateRoot

section CompletedFirstVariablesField

open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

open MvPowerSeries
section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

theorem pointEmbedding_pow_mem_completedFirstVarsField (h : K) : L.η h ^ p ^ S₀.a ∈ L.KKj := by
  have hm := S₀.pow_mem h
  set f := S₀.Φ ⟨h ^ p ^ S₀.a, hm⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, fun I => S₀.vc.contr ⟨h ^ p ^ S₀.a, hm⟩ I⟩
  have key := L.ξ_L ⟨h ^ p ^ S₀.a, hm⟩ ⟨f, (L.O_eq f).2 hb⟩ rfl
  rw [← map_pow, ← key]
  exact L.O_le _

theorem pow_mem_completedFirstVarsField_of_mem_sup [ExpChar E.Q p] (x : E.Q) (hx : x ∈ L.K' ⊔ L.η.fieldRange.toSubfield) :
    x ^ p ^ S₀.a ∈ L.KKj := by
  have hle : L.K' ⊔ L.η.fieldRange.toSubfield ≤ L.KKj.comap (iterateFrobenius E.Q p S₀.a) := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · show y ^ p ^ S₀.a ∈ L.KKj
      refine L.Kj_le ?_
      rw [L.Kj_eq]
      exact (le_sup_left : L.K' ≤ _) (pow_mem hy _)
    · obtain ⟨h, rfl⟩ := hy
      exact pointEmbedding_pow_mem_completedFirstVarsField h
  exact hle hx
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end CompletedFirstVariablesField

open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.BoundedSeriesSubalgebra

theorem everyLayerHasExpansion {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    EveryLayerHasExpansion k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hFr hsj hBig hJ _ _ hSt E L Y
  have hn : ∀ x, ‖L.η x‖ = v x := fun x => (Y.iso x).trans (hv x)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : IsAlgClosed E.Q := E.big.ac
  refine ⟨?_, ?_⟩
  · intro h N hh
    obtain ⟨r, b, a, hb, hle, hlt⟩ := exists_valuation_sub_sum_mul_pow_lt v hFr.gr (baseSubfield k t j).toSubalgebra.toSubring
      (fun m => IntermediateField.subset_adjoin _ _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩) N h hh
    refine ⟨r, b, a, hb, fun i => ?_, ?_⟩
    · rw [hn, hn]; exact_mod_cast hle i
    · rw [hn, hn]; exact_mod_cast hlt
  · intro x hx g hg hx1 hgx hg'x
    have hK'j : L.K' ≤ L.Kj := by rw [L.Kj_eq]; exact le_sup_left
    have hy : x ^ p ^ S.a ∈ L.KKj := OrthonormalFamilies.pow_mem_completedFirstVarsField_of_mem_sup x hx
    have hy1 : ‖x ^ p ^ S.a‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
    have hone_g : ∃ i, ‖g.coeff i‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ i, ‖g.coeff i‖ < 1 := fun i => lt_of_le_of_ne (hg i).2 (hno i)
      have : ‖(Polynomial.derivative g).eval x‖ < 1 := by
        rw [Polynomial.eval_eq_sum_range]
        refine norm_sum_lt_of_norm_lt _ _ zero_lt_one fun i _ => ?_
        rw [Polynomial.coeff_derivative, norm_mul, norm_mul, norm_pow]
        have h1 : ‖((i : E.Q) + 1)‖ ≤ 1 := by
          have := IsUltrametricDist.norm_natCast_le_one E.Q (i + 1)
          push_cast at this; exact this
        calc ‖g.coeff (i + 1)‖ * ‖(i : E.Q) + 1‖ * ‖x‖ ^ i ≤ ‖g.coeff (i + 1)‖ * 1 * 1 := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hx1
          _ < 1 := by rw [mul_one, mul_one]; exact hlt _
      rw [hg'x] at this; exact lt_irrefl _ this
    set φ := iterateFrobenius E.Q p S.a
    have hφ : ∀ c, φ c = c ^ p ^ S.a := fun c => iterateFrobenius_def p S.a c
    have hGc : ∀ i, (g.map φ).coeff i ∈ L.Kj ∧ ‖(g.map φ).coeff i‖ ≤ 1 := fun i => by
      rw [Polynomial.coeff_map, hφ]
      exact ⟨L.Kj.pow_mem (hK'j (hg i).1) _, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg i).2⟩
    have hone : ∃ i, ‖(g.map φ).coeff i‖ = 1 := by
      obtain ⟨i, hi⟩ := hone_g
      exact ⟨i, by rw [Polynomial.coeff_map, hφ, norm_pow, hi, one_pow]⟩
    have hGy : ‖(g.map φ).eval (x ^ p ^ S.a)‖ < 1 := by
      rw [← hφ, Polynomial.eval_map, Polynomial.eval₂_at_apply, hφ, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hgx (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    obtain ⟨F, hFm, hFc, hFy⟩ := exists_monic_norm_coeff_le_one_norm_eval_lt_one L.Kj (g.map φ) hGc hone _ hy1 hGy
    have hfull : ∀ r : ℝ, 0 < r → ∃ c ∈ L.Kj, ‖c‖ = r := fun r hr => by
      obtain ⟨a0, ha0⟩ := hBig.onto r hr.le
      exact ⟨E.i a0, hK'j (L.le₁ a0), by rw [E.iso, ha0]⟩
    obtain ⟨c₁, hc₁, hyc⟩ := exists_norm_sub_lt_one_of_norm_eval_lt_one L.KKj L.ζ L.ζ_add L.ζ_mul L.ζ_C L.ζ_iso hfull L.ζ_dense
      F.natDegree F hFm rfl hFc _ hy hy1 hFy
    have hc₁1 : ‖c₁‖ ≤ 1 := by
      have : c₁ = x ^ p ^ S.a - (x ^ p ^ S.a - c₁) := by ring
      rw [this]; exact norm_sub_le_of_norm_le hy1 hyc.le
    obtain ⟨d, e, b, hb, hspan, horth⟩ := L.rad
    obtain ⟨c₀, hc₀, hc₀'⟩ := exists_norm_pow_sub_lt_one_of_orthogonal_basis L.K' L.Kj b hb hspan horth c₁ hc₁ hc₁1
    refine exists_norm_sub_lt_one_of_norm_pow_sub_lt_one L.K' x hx1 g hg hgx hg'x (S.a + e) c₀ hc₀ ?_
    have : x ^ p ^ (S.a + e) - c₀ = (x ^ p ^ S.a - c₁) ^ p ^ e + (c₁ ^ p ^ e - c₀) := by
      rw [sub_pow_char_pow, pow_add, pow_mul]; ring
    rw [this]
    refine norm_add_lt_of_norm_lt ?_ hc₀'
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hyc (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

end Desingularization.LogResolution.DeckTransformations
