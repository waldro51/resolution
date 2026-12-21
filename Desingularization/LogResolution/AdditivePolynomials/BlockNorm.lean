module

public import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphism
public import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesApprox
public import Desingularization.CompleteValuedFields.PolynomialApprox

@[expose] public section

section FiniteCombination

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

def IsFiniteCombination (Y : DescentLevel p η t j hj κ) (Q : Y.S.M →+* P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (x : P) : Prop :=
  ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M), G = ∑ s, c s • Y.Hj.ex (h s) ∧
    x = ∑ s, c s * Q (h s)

variable {Y : DescentLevel p η t j hj κ} {Q : Y.S.M →+* P}

lemma isFiniteCombination_C (a : P) : IsFiniteCombination Y Q (C a) a :=
  ⟨1, fun _ => a, fun _ => 1, by simp [smul_eq_C_mul], by simp⟩

lemma IsFiniteCombination.add {G G' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x x' : P} (h1 : IsFiniteCombination Y Q G x) (h2 : IsFiniteCombination Y Q G' x') :
    IsFiniteCombination Y Q (G + G') (x + x') := by
  obtain ⟨r, c, h, rfl, rfl⟩ := h1
  obtain ⟨r', c', h', rfl, rfl⟩ := h2
  exact ⟨r + r', Fin.append c c', Fin.append h h', by simp [Fin.sum_univ_add],
    by simp [Fin.sum_univ_add]⟩

lemma sum_finProdFinEquiv_symm {X : Type*} [AddCommMonoid X] {r r' : ℕ} (F : Fin r → Fin r' → X) :
    ∑ i : Fin (r * r'), F (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 =
      ∑ s, ∑ s', F s s' := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => F q.1 q.2), Fintype.sum_prod_type]

lemma IsFiniteCombination.mul {G G' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x x' : P} (h1 : IsFiniteCombination Y Q G x) (h2 : IsFiniteCombination Y Q G' x') :
    IsFiniteCombination Y Q (G * G') (x * x') := by
  obtain ⟨r, c, h, rfl, rfl⟩ := h1
  obtain ⟨r', c', h', rfl, rfl⟩ := h2
  refine ⟨r * r', fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
    fun i => h (finProdFinEquiv.symm i).1 * h' (finProdFinEquiv.symm i).2, ?_, ?_⟩
  · rw [sum_finProdFinEquiv_symm (fun s s' => (c s * c' s') • Y.Hj.ex (h s * h' s')), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul, smul_mul_smul_comm]
  · rw [sum_finProdFinEquiv_symm (fun s s' => (c s * c' s') * Q (h s * h' s')), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul]; ring

lemma IsFiniteCombination.neg {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x : P} (h1 : IsFiniteCombination Y Q G x) : IsFiniteCombination Y Q (-G) (-x) := by
  have := (isFiniteCombination_C (Y := Y) (Q := Q) (-1)).mul h1
  simpa using this

lemma IsFiniteCombination.sub {G G' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P} {x x' : P} (h1 : IsFiniteCombination Y Q G x) (h2 : IsFiniteCombination Y Q G' x') :
    IsFiniteCombination Y Q (G - G') (x - x') := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

lemma isFiniteCombination_expansion (h : Y.S.M) : IsFiniteCombination Y Q (Y.Hj.ex h) (Q h) :=
  ⟨1, fun _ => 1, fun _ => h, by simp, by simp⟩

lemma isFiniteCombination_finsupp_sum (c : Y.S.M →₀ P) :
    IsFiniteCombination Y Q (c.sum fun i a => a • Y.Hj.ex i) (c.sum fun i a => a * Q i) := by
  classical
  let e := c.support.equivFin
  refine ⟨c.support.card, fun s => c (e.symm s), fun s => e.symm s, ?_, ?_⟩
  · rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun i : c.support => c i • Y.Hj.ex i)).symm
  · rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e.symm (fun i : c.support => c i * Q i)).symm

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

theorem exists_evalTsum_expansion_eq_of_norm_le_supNorm (Y : DescentLevel p η t j hj κ) (Q : Y.S.M →+* P)
    (hQ : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → Y.S.M),
      ‖∑ s, c s * Q (h s)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Y.Hj.ex (h s))) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) := by
  have := completeSpace_of_descentLevel Y
  have hb : ∀ G x, IsFiniteCombination Y Q G x → ‖x‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := by
    rintro G x ⟨r, c, h, rfl, rfl⟩; exact hQ r c h
  have hX : ∀ l, ∃ x, IsFiniteCombination Y Q (X l) x := by
    intro l
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Y.Hj.coord l)
    exact ⟨_, hc ▸ isFiniteCombination_finsupp_sum c⟩
  choose z hz using hX
  have hz1 : ∀ l, ‖z l‖ ≤ 1 := fun l => (hb _ _ (hz l)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l).le
  have hpoly : ∀ q : MvPolynomial (Fin (n - j)) P,
      IsFiniteCombination Y Q (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) (MvPolynomial.eval z q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using isFiniteCombination_C a
    | add p q hp hq => simpa using hp.add hq
    | mul_X p l hp => simpa using hp.mul (hz l)
  refine ⟨z, hz1, fun h => ?_⟩
  by_contra hne
  have hd : 0 < ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set ε := ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)‖ / 2 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨q, hq⟩ := Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.exists_mvPolynomial_coeff_approx (Y.Hj.ex h) (Y.Hj.restr h) hε
  have hdiff : ∀ I, ‖coeff I (Y.Hj.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P))‖ ≤ ε := fun I => by
    rw [map_sub, MvPolynomial.coeff_coe]; exact (hq I).2.le
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (Y.Hj.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le hdiff
  have r1 : ‖Q h - MvPolynomial.eval z q‖ ≤ ε := (hb _ _ ((isFiniteCombination_expansion h).sub (hpoly q))).trans hsup
  have r2 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) - MvPolynomial.eval z q‖ ≤ ε := by
    rw [← Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.evalTsum_coe, ← Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hz1 (Y.Hj.restr h)
      (Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.isRestricted_coe q)]
    exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le hz1 hε.le hdiff
  have : ‖Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h)‖ ≤ ε := by
    have e : Q h - Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = (Q h - MvPolynomial.eval z q) -
        (Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) - MvPolynomial.eval z q) := by ring
    rw [e]
    have := IsUltrametricDist.norm_add_le_max (Q h - MvPolynomial.eval z q)
      (-(Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) - MvPolynomial.eval z q))
    rw [norm_neg, ← sub_eq_add_neg] at this
    exact this.trans (max_le r1 r2)
  linarith

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end FiniteCombination

section BlockNorm

open scoped NNReal Topology
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

lemma norm_coeff_seriesMap_le (Y : DescentLevel p η t j hj κ) (h : Y.S.M) (I : Fin n →₀ ℕ) :
    ‖coeff I (Y.S.Φ h)‖ ≤ ‖η h‖ := Y.S.vc.contr h I

lemma hasBoundedCoeffs_seriesMap (Y : DescentLevel p η t j hj κ) (h : Y.S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S.Φ h) := ⟨_, norm_coeff_seriesMap_le Y h⟩

noncomputable def pointHom (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) : Y.S.M →+* P :=
  haveI := completeSpace_of_descentLevel Y
  { toFun := fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)
    map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one b
    map_mul' := fun x y => by
      simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb (hasBoundedCoeffs_seriesMap Y x) (hasBoundedCoeffs_seriesMap Y y)
    map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero b
    map_add' := fun x y => by
      simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hasBoundedCoeffs_seriesMap Y x) (hasBoundedCoeffs_seriesMap Y y) }

lemma pointHom_apply (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) (h : Y.S.M) :
    pointHom Y hb h = Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h) := rfl

lemma hasBoundedCoeffs_fiberAt_seriesMap (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) (h : Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj a (Y.S.Φ h)) := by
  refine ⟨‖η h‖, fun I => ?_⟩
  exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le (fun m => (ha m).le) (norm_nonneg _) fun J => norm_coeff_seriesMap_le Y h _

lemma norm_sum_mul_evalTsum_extend_zero_le_blockNorm (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (ha : ∀ m, ‖a m‖ < 1) {r : ℕ}
    (c : Fin r → P) (h : Fin r → Y.S.M) :
    ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ (h s))‖ ≤ blockNorm Y.S hj a c h := by
  unfold blockNorm
  have hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • restrictToFiberAt hj a (Y.S.Φ (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt_seriesMap Y ha (h s))
  refine le_trans (le_of_eq ?_) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hB 0)
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, evalTsum_extend_zero_eq_fiberCoeff, smul_eq_mul]
  rfl

theorem exists_evalTsum_expansion_eq_of_sameBlock (Y : DescentLevel p η t j hj κ) {a : Fin j → P} (hs : SameBlock Y.S hj 0 a) :
    ∃ z : Fin (n - j) → P, (∀ l, ‖z l‖ ≤ 1) ∧
      ∀ h, Desingularization.NonarchimedeanAnalysis.evalTsum z (Y.Hj.ex h) = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend (Fin.castLE hj) a 0) (Y.S.Φ h) := by
  have ha : ∀ m, ‖a m‖ < 1 := hs.1.2.1
  have hb := norm_extend_zero_lt_one hj ha
  obtain ⟨z, hz, hQ⟩ := exists_evalTsum_expansion_eq_of_norm_le_supNorm Y (pointHom Y hb) fun r c h => by
    simp only [pointHom_apply]
    exact (norm_sum_mul_evalTsum_extend_zero_le_blockNorm Y ha c h).trans (le_of_eq (by rw [← hs.2 r c h, blockNorm_zero]))
  exact ⟨z, hz, fun h => (hQ h).symm⟩

theorem distLtOne_evalTsum_seriesMap (Y : DescentLevel p η t j hj κ) {b : Fin n → P} (hb : ∀ m, ‖b m‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : Y.S.M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum b (Y.S.Φ h)) := by
  have := completeSpace_of_descentLevel Y
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have := Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ (norm_nonneg _) (norm_coeff_seriesMap_le Y h)
  rw [Y.S.vc.const] at this
  exact this

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

end BlockNorm
