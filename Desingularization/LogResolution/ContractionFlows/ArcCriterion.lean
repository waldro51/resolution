module

public import Desingularization.LogResolution.ContractionFlows.ImageArc
public import Desingularization.LogResolution.ContractionFlows.EvalTsumDifferenceBound
public import Desingularization.LogResolution.ContractionFlows.EvalAtPoint
public import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
public import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria
public import Desingularization.LogResolution.ContractionFlows.ConstantCoeffDominanceMap
public import Desingularization.LogResolution.IsometricExtensions.SeriesComposition
public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
public import Desingularization.LogResolution.ContractionFlows.BaseSeriesCoordinateChange

@[expose] public section

section OneVariableEvalCoeffBound

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def natEquivUnitFinsupp : ℕ ≃ (Unit →₀ ℕ) := (Finsupp.equivFunOnFinite.trans (Equiv.funUnique Unit ℕ)).symm

lemma natEquivUnitFinsupp_apply (n : ℕ) : natEquivUnitFinsupp n () = n := by simp [natEquivUnitFinsupp]

lemma coeff_natEquivUnitFinsupp_mul_monomialEval (T₀ : Q) (h : PowerSeries Q) (n : ℕ) :
    coeff (natEquivUnitFinsupp n) h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) (natEquivUnitFinsupp n) = PowerSeries.coeff n h * T₀ ^ n := by
  rw [coeff_unit_eq_powerSeries_coeff, monomialEval_unit, natEquivUnitFinsupp_apply]

lemma summable_and_evalAtPoint_eq_tsum {T₀ : Q} (hT : ‖T₀‖ < 1) {h : PowerSeries Q} (hh : CoeffNormLeOne h) :
    Summable (fun n => PowerSeries.coeff n h * T₀ ^ n) ∧
      evalAtPoint T₀ h = ∑' n, PowerSeries.coeff n h * T₀ ^ n := by
  have hs : Summable (fun I => coeff I h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) I) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (fun _ => hT) (f := h) ⟨1, hh⟩
  have e : (fun n => PowerSeries.coeff n h * T₀ ^ n) =
      (fun I => coeff I h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) I) ∘ natEquivUnitFinsupp :=
    funext fun n => (coeff_natEquivUnitFinsupp_mul_monomialEval T₀ h n).symm
  refine ⟨e ▸ (natEquivUnitFinsupp.summable_iff).2 hs, ?_⟩
  rw [evalAtPoint, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, e, Function.comp_def, Equiv.tsum_eq natEquivUnitFinsupp (fun I => coeff I h * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval _ I)]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

theorem exists_norm_coeff_mul_pow_le_norm_evalAtPoint {k : Type u} [Field k] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) {f : PowerSeries Q}
    (hf : CoeffNormLeOne f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ) :
    ∃ T₀ : Q, ‖T₀‖ ≤ r ∧ ‖PowerSeries.coeff d f‖ * r ^ d ≤ ‖evalAtPoint T₀ f‖ := by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hQ
  set a : ℕ → ℝ := fun e => ‖PowerSeries.coeff e f‖ * r ^ e with ha
  have hc1 : ∀ e, ‖PowerSeries.coeff e f‖ ≤ 1 := fun e => by
    simpa [coeff_unit_eq_powerSeries_coeff] using hf (Finsupp.single () e)
  by_cases had : a d = 0
  · refine ⟨0, by rw [norm_zero]; exact hr0.le, ?_⟩
    show a d ≤ _
    rw [had]; exact norm_nonneg _
  have hadpos : 0 < a d := lt_of_le_of_ne (by positivity) (Ne.symm had)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hadpos hr1
  set N := n + d with hNdef
  have hN : r ^ (N + 1) < a d :=
    (pow_le_pow_of_le_one hr0.le hr1.le (by omega : n ≤ N + 1)).trans_lt hn
  have hdN : d ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  obtain ⟨es, hes, hmax⟩ := (Finset.range (N + 1)).exists_max_image a ⟨d, hdN⟩
  have hMpos : 0 < a es := hadpos.trans_le (hmax d hdN)
  obtain ⟨π, hπ⟩ := hQ.onto r hr0.le
  set K : Q := PowerSeries.coeff es f * π ^ es with hKdef
  have hK : ‖K‖ = a es := by rw [hKdef, norm_mul, norm_pow, hπ]
  have hK0 : K ≠ 0 := fun h => by rw [h, norm_zero] at hK; linarith
  let P : MvPolynomial Unit Q := ∑ e ∈ Finset.range (N + 1),
    MvPolynomial.monomial (Finsupp.single () e) (PowerSeries.coeff e f * π ^ e / K)
  have hPc : ∀ I, P.coeff I = ∑ e ∈ Finset.range (N + 1),
      if Finsupp.single () e = I then PowerSeries.coeff e f * π ^ e / K else 0 := by
    intro I; simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hterm : ∀ e ∈ Finset.range (N + 1), ‖PowerSeries.coeff e f * π ^ e / K‖ ≤ 1 := by
    intro e he
    rw [norm_div, norm_mul, norm_pow, hπ, hK, div_le_one hMpos]; exact hmax e he
  have hP1 : ∀ I, ‖P.coeff I‖ ≤ 1 := by
    intro I; rw [hPc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun e he => ?_
    split_ifs
    · exact hterm e he
    · simp
  have hPs : ‖P.coeff (Finsupp.single () es)‖ = 1 := by
    rw [hPc, Finset.sum_eq_single es
      (fun b _ hb => if_neg (fun h => hb (Finsupp.single_injective () h)))
      (fun h => absurd hes h), if_pos rfl, div_self hK0, norm_one]
  obtain ⟨z, hz, hzP⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_norm_eval_eq_one P hP1 hPs
  have hTr : ‖π * z ()‖ ≤ r := by
    rw [norm_mul, hπ]; exact mul_le_of_le_one_right hr0.le (hz ())
  refine ⟨π * z (), hTr, ?_⟩
  set T₀ := π * z () with hT₀
  have hT : ‖T₀‖ < 1 := hTr.trans_lt hr1
  obtain ⟨hsum, hev⟩ := summable_and_evalAtPoint_eq_tsum hT hf
  rw [hev, ← hsum.sum_add_tsum_nat_add (N + 1)]
  have hfin : ∑ i ∈ Finset.range (N + 1), PowerSeries.coeff i f * T₀ ^ i =
      K * MvPolynomial.eval z P := by
    simp only [P, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.prod_single_index (h := fun n e => z n ^ e) (pow_zero _), hT₀, mul_pow]
    field_simp
  have htail : ‖∑' i, PowerSeries.coeff (i + (N + 1)) f * T₀ ^ (i + (N + 1))‖ ≤ r ^ (N + 1) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun i => ?_
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff (i + (N + 1)) f‖ * ‖T₀‖ ^ (i + (N + 1)) ≤ 1 * r ^ (i + (N + 1)) :=
          mul_le_mul (hc1 _) (pow_le_pow_left₀ (norm_nonneg _) hTr _) (by positivity) zero_le_one
      _ ≤ r ^ (N + 1) := by
          rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hNormMulEval : ‖K * MvPolynomial.eval z P‖ = a es := by rw [norm_mul, hzP, mul_one, hK]
  rw [hfin]
  have hlt : ‖∑' i, PowerSeries.coeff (i + (N + 1)) f * T₀ ^ (i + (N + 1))‖ <
      ‖K * MvPolynomial.eval z P‖ := by
    rw [hNormMulEval]; linarith [hmax d hdN]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hNormMulEval]
  exact hmax d hdN

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end OneVariableEvalCoeffBound

section StrictCoeffNormSubst

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_coeff_mul_lt_one {f g : PowerSeries Q} (hf : ∀ d, ‖PowerSeries.coeff d f‖ < 1)
    (hg : ∀ d, ‖PowerSeries.coeff d g‖ ≤ 1) (n : ℕ) : ‖PowerSeries.coeff n (f * g)‖ < 1 := by
  rw [PowerSeries.coeff_mul]
  apply norm_sum_lt_one
  intro x _
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ ≤ ‖PowerSeries.coeff x.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

lemma norm_coeff_monomialOfFamily_le_one {σ : Type} [Fintype σ] [DecidableEq σ] {l : σ → PowerSeries Q}
    (hl : ∀ s d, ‖PowerSeries.coeff d (l s)‖ ≤ 1) (I : σ →₀ ℕ) (d : ℕ) :
    ‖PowerSeries.coeff d (monomialOfFamily l I)‖ ≤ 1 := by
  have := weightedCoeffBounded_monomialOfFamily (r := 1) one_pos zero_le_one (X := l) (fun s n => by simpa using hl s n) I d
  simpa using this

theorem norm_coeff_subst_lt_one {σ : Type} [Fintype σ] [DecidableEq σ]
    {l : σ → PowerSeries Q} (hl0 : ConstantCoeffsZero l) (hl : ∀ s d, ‖PowerSeries.coeff d (l s)‖ < 1)
    {G : MvPowerSeries σ Q} (hG : ∀ I, ‖coeff I G‖ ≤ 1) {m : ℕ} (hm : 0 < m) :
    ‖PowerSeries.coeff m (subst l G : PowerSeries Q)‖ < 1 := by
  rw [coeff_subst_eq_sum_of_subset hl0 G m (multiIndicesDegreeLe σ m) subset_rfl]
  apply norm_sum_lt_one
  intro I _
  by_cases hI : I = 0
  · subst hI
    rw [monomialOfFamily_zero, PowerSeries.coeff_one, if_neg hm.ne']
    simp
  · obtain ⟨s, hs⟩ : ∃ s, I s ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hI (Finsupp.ext h)
    have hdec : I = Finsupp.single s 1 + (I - Finsupp.single s 1) := by
      ext t
      rcases eq_or_ne s t with rfl | h
      · simp; omega
      · simp [h]
    have hmn : monomialOfFamily l I = l s * monomialOfFamily l (I - Finsupp.single s 1) := by
      conv_lhs => rw [hdec]
      rw [monomialOfFamily_add, monomialOfFamily_single, pow_one]
    rw [hmn, norm_mul]
    have h1 := norm_coeff_mul_lt_one (hl s)
      (norm_coeff_monomialOfFamily_le_one (fun s d => (hl s d).le) (I - Finsupp.single s 1)) m
    calc ‖coeff I G‖ * ‖PowerSeries.coeff m (l s * monomialOfFamily l (I - Finsupp.single s 1))‖
        ≤ 1 * ‖PowerSeries.coeff m (l s * monomialOfFamily l (I - Finsupp.single s 1))‖ :=
          mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h1

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end StrictCoeffNormSubst

section ImageArcCoeffBounds

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NilpotentDerivations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

lemma evalTsum_zero {σ : Type} {Q : Type u} [NormedField Q] (f : MvPowerSeries σ Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → Q) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hI
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → Q) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by simp [zero_pow hs])
    rw [this, mul_zero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
  {ψ : closedSubring T →+* PowerSeries Z.E.Q} {τ : Fin n → PowerSeries Z.E.Q}
  (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma norm_coeff_endArc_le [Fact p.Prime] {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ ≤ 1)
    (hτbd : ∀ m d, ‖PowerSeries.coeff d (τ m)‖ ≤ c₂) (l : Fin (j + 1)) (d : ℕ) :
    ‖PowerSeries.coeff d (endArc (Y := Y) (Z := Z) τ l)‖ ≤ c₂ := by
  have hZ : ConstantCoeffsZero (Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) := by
    rintro (m | m); exacts [hτ m, m.elim0]
  have hG : ∀ s, WeightedCoeffBounded 1 ((Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) s) c₂ := by
    rintro (m | m)
    · intro e; rw [one_pow, mul_one]; exact hτbd m e
    · exact m.elim0
  have hg := weightedCoeffBounded_subst zero_lt_one hc₂0 hc₂0 hZ hG (G := map (Z.E.i : P →+* Z.E.Q) (Y.T.st l)) (fun I => by
    rw [coeff_map, show ‖(Z.E.i : P →+* Z.E.Q) (coeff I (Y.T.st l))‖ = ‖coeff I (Y.T.st l)‖ from Z.E.iso _]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_baseSeries, norm_zero, zero_mul]; exact hc₂0
    · have h1 : 1 ≤ I.degree := Nat.one_le_iff_ne_zero.2 fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h)
      calc ‖coeff I (Y.T.st l)‖ * c₂ ^ I.degree ≤ 1 * c₂ ^ 1 :=
            mul_le_mul (coeffNormLeOne_baseSeries l I) (pow_le_pow_of_le_one hc₂0 hc₂1 h1) (by positivity) zero_le_one
        _ = c₂ := by ring)
  simpa [endArc] using hg d

lemma constantCoeffsZero_imageArc : ConstantCoeffsZero (imageArc hT ψ τ) := fun l => by
  show constantCoeff (subst _ _) = 0
  rw [Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeffsZero_arcSubst hT hψ0 hτ), constantCoeff_map,
    (W.flow.1 l).2, map_zero]

omit hψ0 hτ in
lemma coeffNormLeOne_of_weightedCoeffBounded {f : PowerSeries Z.E.Q} (hf : WeightedCoeffBounded 1 f 1) : CoeffNormLeOne f := fun I => by
  rw [coeff_unit_eq_powerSeries_coeff]; simpa using hf (I ())

lemma coeffNormLeOne_imageArc (hfbI : CoeffNormLeOne (displacement hT ψ)) (haI : ∀ l, CoeffNormLeOne (endArc (Y := Y) (Z := Z) τ l)) (l : Fin (j + 1)) :
    CoeffNormLeOne (imageArc hT ψ τ l) := by
  have hO : ∀ o, CoeffNormLeOne (arcSubst hT ψ τ o) := by
    rintro (_ | l')
    · intro I; show ‖coeff I (-displacement hT ψ)‖ ≤ 1; rw [map_neg, norm_neg]; exact hfbI I
    · exact haI l'
  refine coeffNormLeOne_of_weightedCoeffBounded (weightedCoeffBounded_subst zero_lt_one zero_le_one zero_le_one (constantCoeffsZero_arcSubst hT hψ0 hτ)
    (weightedCoeffBounded_one_of_coeffNormLeOne hO) (G := map (Z.E.i : P →+* Z.E.Q) (W.φ l)) fun I => ?_)
  rw [one_pow, mul_one, coeff_map,
    show ‖(Z.E.i : P →+* Z.E.Q) (coeff I (W.φ l))‖ = ‖coeff I (W.φ l)‖ from Z.E.iso _]
  exact (W.flow.1 l).1 I

theorem norm_coeff_displacement_le [Fact p.Prime] [CompleteSpace Z.E.Q] {χ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q}
    (hχ : IsAutFixingOrigin χ)
    (he : ∀ m, ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) = subst (imageArc hT ψ τ) (χ m))
    {c₁ c₂ r' : ℝ} (hc₁0 : 0 ≤ c₁) (hc₁ : c₁ < 1) (hc₂0 : 0 ≤ c₂) (hc₂ : c₂ < 1)
    (hebd : ∀ m d, ‖PowerSeries.coeff d (ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)))‖ ≤ c₁)
    (hτbd : ∀ m d, ‖PowerSeries.coeff d (τ m)‖ ≤ c₂) (hfbI : CoeffNormLeOne (displacement hT ψ))
    (h2pt : ∀ (A B : Fin (j + 1) → Z.E.Q) (F : Z.E.Q), (∀ m, ‖A m‖ ≤ max c₁ c₂) →
      (∀ m, ‖B m‖ ≤ max c₁ c₂) → ‖F‖ < 1 → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum A (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
          if m = Fin.last j then Z.E.i (W.lam : P) * F else 0) → ‖F‖ ≤ r') :
    ∀ d, ‖PowerSeries.coeff d (displacement hT ψ)‖ ≤ r' := by
  have haI : ∀ l, CoeffNormLeOne (endArc (Y := Y) (Z := Z) τ l) := fun l I => by
    rw [coeff_unit_eq_powerSeries_coeff]; exact (norm_coeff_endArc_le hψ0 hτ hc₂0 hc₂.le hτbd l _).trans hc₂.le
  have hfb0 : PowerSeries.constantCoeff (displacement hT ψ) = 0 := constantCoeffsZero_arcCoords hT hψ0 hτ (.inr 0)
  have heZ := constantCoeffsZero_imageArc hT hψ0 hτ
  have heI := coeffNormLeOne_imageArc hT hψ0 hτ hfbI haI
  have haZ := constantCoeffsZero_endArc (Y := Y) (Z := Z) hψ0 hτ
  obtain ⟨σ', hσA, hσ1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hχ.1
  have hσ0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have h := congrArg constantCoeff (hσ1 m)
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hχ.2, Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero hχ.2, constantCoeff_X] at h
  have hpt : ∀ T₀ : Z.E.Q, ‖T₀‖ < 1 → ‖evalAtPoint T₀ (displacement hT ψ)‖ ≤ r' := by
    intro T₀ hT₀
    have hT1 : ∀ _ : Unit, ‖T₀‖ < 1 := fun _ => hT₀
    have hTp : ∀ n : ℕ, ‖T₀‖ ^ n ≤ 1 := fun n => pow_le_one₀ (norm_nonneg _) hT₀.le
    set A : Fin (j + 1) → Z.E.Q := fun l => evalAtPoint T₀ (endArc (Y := Y) (Z := Z) τ l) with hAdef
    set B : Fin (j + 1) → Z.E.Q := fun l => evalAtPoint T₀ (imageArc hT ψ τ l) with hBdef
    have hA : ∀ m, ‖A m‖ ≤ max c₁ c₂ := fun m =>
      (norm_evalAtPoint_le hc₂0 fun n => (mul_le_mul (norm_coeff_endArc_le hψ0 hτ hc₂0 hc₂.le hτbd m n) (hTp n)
        (by positivity) hc₂0).trans (by rw [mul_one])).trans (le_max_right _ _)
    have hBint : ∀ m, ‖B m‖ ≤ ‖T₀‖ := fun m => norm_evalAtPoint_le_norm_of_coeffNormLeOne hT₀.le (heI m) (heZ m)
    have hzB : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (χ m) =
        evalAtPoint T₀ (ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m))) := fun m => by
      rw [he m]; exact (evalAtPoint_subst hT₀ heZ heI ⟨1, (hχ.1.1 m).1⟩).symm
    have hz : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum B (χ m)‖ ≤ c₁ := fun m => by
      rw [hzB m]
      exact norm_evalAtPoint_le hc₁0 fun n => (mul_le_mul (hebd m n) (hTp n) (by positivity) hc₁0).trans
        (by rw [mul_one])
    have hB : ∀ m, ‖B m‖ ≤ max c₁ c₂ := by
      intro m
      have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖T₀‖ χ := fun l => ⟨(hχ.1.1 l).1, by rw [hχ.2 l, norm_zero]; exact norm_nonneg _⟩
      have e1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm (norm_nonneg _) hT₀ hBint (f := σ' m) ⟨1, (hσA.1 m).1⟩
      rw [hσ1 m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at e1
      rw [e1]
      have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum B (χ l)) := fun l => (hz l).trans_lt hc₁
      have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin (j + 1) → Z.E.Q) := fun l => by simp
      have := norm_evalTsum_sub_evalTsum_le (hσA.1 m).1 hzD h0D hc₁0 (fun l => by simpa using hz l)
      rw [evalTsum_zero, hσ0, sub_zero] at this
      exact this.trans (le_max_left _ _)
    have hrel : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum A (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
          if m = Fin.last j then Z.E.i (W.lam : P) * evalAtPoint T₀ (displacement hT ψ) else 0 := by
      intro m
      have hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) :=
        Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.hasBoundedCoeffs_map _ Z.E.iso (Y.st.fac m).1
      have e := congrArg (evalAtPoint T₀) (subst_imageArc_normalFormSeries hT hψ0 hτ m)
      rw [evalAtPoint_subst hT₀ heZ heI hG] at e
      rw [e]
      have hsB := hasBoundedCoeffs_subst_of_coeffNormLeOne haZ haI hG
      split_ifs with hm
      · have hfbB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (displacement hT ψ) := ⟨1, hfbI⟩
        have hCB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C (Z.E.i (W.lam : P)) : PowerSeries Z.E.Q) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _
        have hCe : Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ : Unit => T₀) (PowerSeries.C (Z.E.i (W.lam : P)) : PowerSeries Z.E.Q) =
            Z.E.i (W.lam : P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C _ _
        have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hT1 hsB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hCB hfbB)
        have hm' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hT1 hCB hfbB
        rw [evalAtPoint, hs, hm', hCe, ← evalAtPoint, evalAtPoint_subst hT₀ haZ haI hG]
        rfl
      · rw [sub_zero, sub_zero, evalAtPoint_subst hT₀ haZ haI hG]
    have hF1 : ‖evalAtPoint T₀ (displacement hT ψ)‖ < 1 := (norm_evalAtPoint_le_norm_of_coeffNormLeOne hT₀.le hfbI hfb0).trans_lt hT₀
    exact h2pt A B _ hA hB hF1 hrel
  intro d
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := d) fun r hr0 hr1 => ?_
  obtain ⟨T₀, hT₀r, hge⟩ := exists_norm_coeff_mul_pow_le_norm_evalAtPoint Z.E.big hfbI hr0 hr1 d
  exact hge.trans (hpt T₀ (hT₀r.trans_lt hr1))

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end ImageArcCoeffBounds

section NormalFormSeriesEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.ConstantDisplacement

lemma exists_evalTsum_eq_constantCoeff_sub_of_comp_eq_map {J : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {β : Fin J → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {g : Q ≃+* Q} (hg : ∀ x, ‖g x‖ = ‖x‖)
    {τ : Fin J → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries J Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hcmp : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (β m) = map (g : Q →+* Q) (β m))
    {A B : Fin J → Q} (hA0 : ∀ m, constantCoeff (τ m) = A m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hA : ∀ m, ‖A m‖ ≤ ρ) (hB : ∀ m, ‖B m‖ ≤ ρ) (c : Fin J → Q)
    (hBA : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum A (β m) - c m) :
    ∃ y : Fin J → Q, (∀ m, ‖y m‖ ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y (β m) = constantCoeff (β m) - g.symm (c m) := by
  obtain ⟨σ', hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hAD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc A := fun m => (hA m).trans_lt hρ1
  have hBD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc B := fun m => (hB m).trans_lt hρ1
  have hτA : mapPoint τ 0 = A := by rw [mapPoint_zero]; funext m; exact hA0 m
  set x : Fin J → Q := mapPoint σ' B with hx
  have hσA : mapPoint σ' A = 0 := by
    funext m
    rw [← hτA]
    show Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τ 0) (σ' m) = 0
    rw [← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) inOpenUnitPolydisc_zero (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1), hτσ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
    rfl
  have hxn : ∀ m, ‖x m‖ ≤ ρ := by
    intro m
    have h := ArcSubstitution.norm_evalTsum_sub_evalTsum_le (hσ.1 m).1 hBD hAD hρ0
      (fun l => by
        rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB l) (by rw [norm_neg]; exact hA l))) (f := σ' m)
    have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum A (σ' m) = 0 := congrFun hσA m
    rw [h2, sub_zero] at h
    exact h
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (hxn m).trans_lt hρ1
  have hτx : mapPoint τ x = B := by
    funext m
    show Desingularization.NonarchimedeanAnalysis.evalTsum x (τ m) = B m
    rw [hx, ← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ) hBD (hasBoundedCoeffs_of_hasIntegralCoeffs (hτ.1 m).1), hστ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  refine ⟨fun m => g.symm (x m), fun m => by rw [norm_symm_apply g hg]; exact hxn m, fun m => ?_⟩
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g : Q →+* Q) (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum B (β m) := by
    rw [← hcmp m, evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hxD (hβ m), hτx]
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum A (β m) = g (constantCoeff (β m)) := by
    rw [← hτA, ← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) inOpenUnitPolydisc_zero (hβ m), hcmp m, Desingularization.LogResolution.FiberSystems.ConstantDisplacement.evalTsum_zero, constantCoeff_map]
    rfl
  have e3 := evalTsum_map g.symm (norm_symm_apply g hg) x (map (g : Q →+* Q) (β m))
  rw [map_symm_map] at e3
  rw [e3, e1, hBA m, e2, map_sub, RingEquiv.symm_apply_apply]

theorem exists_lt_one_norm_le_of_evalTsum_normalFormSeries_eq {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPr : LineParamBoundedOfNotOverconvergent k) (hFI : FlatLevelEtaleInjective k p) (hHF : HomogeneousOfFlatQuotientCoordinates k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K NNReal) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n)
    (hv : ∀ g, ‖η g‖ = v g) {G : GroundField p K v} {e' : ℕ} (fr : ValuedPBasisFrame k p v G t s e') (hs : s ≤ j) (Y : DescentLevel p η t (j + 1) hj .flat)
    (W : LineFlow Y) (E : BigIsometricExtension k P) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ r' : ℝ, r' < 1 ∧ ∀ (A B : Fin (j + 1) → E.Q) (F : E.Q), (∀ m, ‖A m‖ ≤ ρ) → (∀ m, ‖B m‖ ≤ ρ) →
      ‖F‖ < 1 → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum B (map (E.i : P →+* E.Q) (Y.β' m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum A (map (E.i : P →+* E.Q) (Y.β' m)) - if m = Fin.last j then E.i (W.lam : P) * F else 0) →
      ‖F‖ ≤ r' := by
  classical
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  set lam' : E.Q := E.i (W.lam : P) with hlam'
  have hlam0 : lam' ≠ 0 := by
    intro h0
    have := E.iso (W.lam : P)
    rw [← hlam', h0, norm_zero] at this
    exact W.lam_mem.2 (by exact_mod_cast norm_eq_zero.1 this.symm)
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  have hsep := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis fr
  obtain ⟨-, hBc, -⟩ := hBaseMapHomogeneous K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S hbig hsep
  obtain ⟨hjac, hinj⟩ := hFI K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S Y.w Y.β' hbig hBc Y.st
  have hHA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k Y.β' ∅ :=
    hHF K P v G η fr.vff fr.thick hv hSm n t (j + 1) hj Y.S hbig hsep Y.w Y.β' Y.st
  set β : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q := fun m => map (E.i : P →+* E.Q) (Y.β' m) with hβdef
  have hβB : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => ScaledLine.hasBoundedCoeffs_map _ E.iso (Y.st.fac m).1
  have hnotOver : ¬ IsOverconvergent (fun m => map (E.i : P →+* E.Q) (W.φ m)) := by
    rintro ⟨R, ρ', hR, hρ', hbnd⟩
    refine W.max ⟨R, ρ', hR, hρ', fun i m hm => ?_⟩
    have h1 := hbnd i m
    simp only [MvPowerSeries.coeff_map, AlgHom.coe_toRingHom, E.iso] at h1
    have h2 := W.φ_eq i m 0 hm
    rw [Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply, Y.tay'_c] at h2
    rw [h2] at h1
    exact h1
  have hinj' : ∀ (E' : BigIsometricExtension k E.Q) (a a' : Fin (j + 1) → E'.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E'.i : E.Q →+* E'.Q) (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (E'.i : E.Q →+* E'.Q) (β m))) →
      a = a' := by
    intro E' a a' ha ha' h
    let E2 : BigIsometricExtension k P := BigIsometricExtension.mk E'.Q E'.big (E'.i.comp E.i)
      (fun x => by simp only [AlgHom.comp_apply, E'.iso, E.iso])
    exact hinj E2 a a' ha ha' fun m => h m
  set ρ0 := max ρ 0 with hρ0def
  have hρ0 : 0 ≤ ρ0 := le_max_right _ _
  have hρ1 : ρ0 < 1 := max_lt hρ zero_lt_one
  obtain ⟨r, hr1, hr⟩ := hPr E.Q (j + 1) β (Fin.last j) lam' (fun m => map (E.i : P →+* E.Q) (W.φ m))
    E.big hlam0 hβB (ScaledLine.constantCoeffDominates_det_jacobian_map _ E.iso hjac) hinj'
    (ScaledLine.isFlow_map _ E.iso W.flow) hnotOver ρ0 hρ1
  refine ⟨r, hr1, fun A B F hA hB hF hAB => ?_⟩
  have hA' : ∀ m, ‖A m‖ ≤ ρ0 := fun m => (hA m).trans (le_max_left _ _)
  have hB' : ∀ m, ‖B m‖ ≤ ρ0 := fun m => (hB m).trans (le_max_left _ _)
  have hAD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc A := fun m => (hA' m).trans_lt hρ1
  obtain ⟨g, τ, hτ0, hg, hτ, hcmp, -⟩ := hHA E.Q (E.i : P →+* E.Q) E.big E.iso A hAD
  obtain ⟨y, hy, hyeq⟩ := exists_evalTsum_eq_constantCoeff_sub_of_comp_eq_map hβB hg hτ hcmp hτ0 hρ0 hρ1 hA' hB'
    (fun m => if m = Fin.last j then lam' * F else 0) hAB
  set b : E.Q := -(g.symm (lam' * F)) / lam' with hb
  have hnb : ‖b‖ = ‖F‖ := by
    have hl : ‖lam'‖ ≠ 0 := norm_ne_zero_iff.2 hlam0
    rw [hb, norm_div, norm_neg, norm_symm_apply g hg, norm_mul, mul_div_cancel_left₀ _ hl]
  rw [← hnb]
  refine hr b y (by rw [hnb]; exact hF) hy fun m => ?_
  rw [hyeq m]
  by_cases hm : m = Fin.last j
  · rw [if_pos hm, if_pos hm, hb, mul_div_cancel₀ _ hlam0, sub_eq_add_neg]
  · rw [if_neg hm, if_neg hm, map_zero, sub_zero, add_zero]

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end NormalFormSeriesEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem arcCriterion_of_lineParamBounded {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPr : LineParamBoundedOfNotOverconvergent k) (hFI : FlatLevelEtaleInjective k p) (hHF : HomogeneousOfFlatQuotientCoordinates k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hPB : ExistsNormalFormPBasis k p) (hToDiscCoordinates : ExistsBaseSeriesCoordChange k p) : ArcCriterion k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv fr hs Y hsF heF hkap W Z T hT N CC hCC hL hpow
  intro φ hφ hKb hη
  classical
  haveI : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : IsAlgClosed Z.E.Q := Z.E.big.ac
  have hAC : ∀ y ∈ closedSubring T, y ^ p ^ N ∈ CC := fun y hy => hpow y hy
  set ψ := frobeniusRoot p N hAC φ with hψdef
  have hq : p ^ N ≠ 0 := pow_ne_zero N (Fact.out : p.Prime).ne_zero
  have hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y := by
    intro y
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_frobeniusRoot, (hφ _).2]
    show (iterateFrobeniusEquiv Z.E.Q p N).symm ((y : Z.E.Q) ^ p ^ N) = y
    rw [← iterateFrobeniusEquiv_def, RingEquiv.symm_apply_apply]
  have hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Z.E.Q)‖ := by
    intro y m
    have h1 := ((hφ ⟨_, hAC y y.2⟩).1.1 m).2
    rw [← pow_coeff_frobeniusRoot, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 (by simpa [norm_pow] using h1)
  obtain ⟨cK, hcK, hKb'⟩ := hKb
  obtain ⟨cL, hcL, hη'⟩ := hη
  obtain ⟨c₁, hc₁, hc₁0, hroot⟩ := exists_lt_one_le_mul_of_pow_le_mul p (max_lt hcK hcL) N
  have hψK : ∀ y : closedSubring T, (y : Z.E.Q) ∈ T.K' → ∀ m, 0 < m →
      ‖PowerSeries.coeff m (ψ y)‖ ≤ c₁ * ‖(y : Z.E.Q)‖ := by
    intro y hy m hm
    refine hroot _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [← norm_pow, pow_coeff_frobeniusRoot, ← norm_pow]
    exact (hKb' ⟨_, hAC y y.2⟩ ⟨y, hy, rfl⟩ m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hψL : ∀ h m, 0 < m → ‖PowerSeries.coeff m (ψ (embeddingToClosedSubring T h))‖ ≤ c₁ * ‖(Z.E.i.comp η) h‖ := by
    intro h m hm
    refine hroot _ _ (norm_nonneg _) (norm_nonneg _) ?_
    rw [← norm_pow, pow_coeff_frobeniusRoot, ← norm_pow]
    exact (hη' ⟨_, hAC _ (embeddingToClosedSubring T h).2⟩ ⟨h ^ p ^ N, by simp [map_pow]⟩ m hm).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨tt, htt, -, hdec⟩ := hPB K P v G η n t s e' j hj hv fr hs Y hsF heF hkap
  obtain ⟨χ, hχ, hst⟩ := hToDiscCoordinates K P v G η n t s e' j hj hv fr hs Y hsF heF hkap W Z
  obtain ⟨τ, hτ, hrep⟩ := exists_subst_seriesEmbedding_eq T ψ hψ0 hψle hVC (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis fr)
  have hτ0 : ∀ m, PowerSeries.constantCoeff (τ m) = 0 := fun m => (hτ m).2
  set c₂ : ℝ := 2 * c₁ / (1 + c₁) with hc₂def
  have hc₂ : c₂ < 1 := by rw [hc₂def, div_lt_one (by linarith)]; linarith
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hτbd := norm_coeff_le_two_mul_div_one_add_of_repr T ψ hc₁ hc₁0 hψL hτ hrep
  have hb₀1 : ‖(Z.b₀ : Z.E.Q)‖ ≤ 1 := by
    have h : ‖((Z.us (.inr 0) : Z.Kb) : Z.E.Q)‖ ≤ 1 :=
      (Z.opb_s.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 (.inr 0)
    rwa [Z.us_eq.2 0] at h
  have hfbI : CoeffNormLeOne (Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution.displacement hT ψ) := fun I => by
    rw [coeff_unit_eq_powerSeries_coeff, Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution.displacement, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((hψle _ _).trans hb₀1) ?_)
    rw [PowerSeries.coeff_C]; split_ifs
    · exact hb₀1
    · rw [norm_zero]; exact zero_le_one
  have hl1 : ∀ s, CoeffNormLeOne (arcCoords hT ψ τ s) := by
    rintro (m | a)
    · exact (hτ m).1
    · exact hfbI
  have hRA := apply_eq_substTaylorHom_of_mem_closedSubring hT hψ0 hτ0 hrep tt htt hdec hψle hl1
  have he : ∀ m, ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) =
      subst (imageArc hT ψ τ) (χ m) := fun m =>
    apply_coeffFieldToClosedSubring_sub_C_eq_subst_imageArc hT hψ0 hτ0 hst m (apply_coeffFieldToClosedSubring_eq_substTaylorHom hT hψ0 hτ0 hrep tt htt hdec (Y.T.u m))
  have hebd : ∀ m d, ‖PowerSeries.coeff d (ψ (coeffFieldToClosedSubring hT (Y.T.u m)) -
      PowerSeries.C (Z.κ (Y.T.u m)))‖ ≤ c₁ := by
    intro m d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hψ0, PowerSeries.constantCoeff_C]
      simp [coeffFieldToClosedSubring, hc₁0]
    · rw [map_sub, PowerSeries.coeff_C, if_neg hd.ne', sub_zero]
      refine (hψK _ (coeffFieldEmbedding_mem_coeffField hT _) d hd).trans ?_
      have hu : ‖(Z.κ (Y.T.u m))‖ ≤ 1 := by
        rw [Z.κ_iso]; exact (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m
      simpa [coeffFieldToClosedSubring] using mul_le_of_le_one_right hc₁0 hu
  obtain ⟨r', hr'1, h2⟩ := exists_lt_one_norm_le_of_evalTsum_normalFormSeries_eq hPr hFI hHF hBaseMapHomogeneous v η n t s j hj hv fr hs Y W Z.E (max_lt hc₁ hc₂)
  have hclaim := norm_coeff_displacement_le hT hψ0 hτ0 hχ he hc₁0 hc₁ hc₂0 hc₂ hebd hτbd hfbI h2
  have hl : ∀ s d, ‖PowerSeries.coeff d (arcCoords hT ψ τ s)‖ < 1 := by
    rintro (m | a) d
    · exact (hτbd m d).trans_lt hc₂
    · exact (hclaim d).trans_lt hr'1
  intro y hy1 m hm
  have hyA : (y : Z.E.Q) ∈ closedSubring T := hCC y.2
  have e1 := coeff_mul_pow_frobeniusRoot p N hAC φ (y : Z.E.Q) hyA y.2 m
  rw [Subtype.coe_eta] at e1
  rw [← e1, ← hψdef, hRA, substTaylorHom_apply]
  exact norm_coeff_subst_lt_one (constantCoeffsZero_arcCoords hT hψ0 hτ0) hl (fun I => (Z.norm_coeff_taylor_le _ I).trans hy1)
    (Nat.mul_pos hm (pow_pos (Fact.out : p.Prime).pos N))

end Desingularization.LogResolution.ArtinSchreierFlows
