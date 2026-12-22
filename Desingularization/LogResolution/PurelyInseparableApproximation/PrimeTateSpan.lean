module

public import Desingularization.LogResolution.PurelyInseparableApproximation.SeparablePowerIndependence
public import Desingularization.LogResolution.PurelyInseparableApproximation.NormOneTateRepresentation
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section DigitMultiIndex

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {m p : ℕ} [hp : Fact p.Prime]

noncomputable def multiIndexOfDigits (J : Fin m → Fin p) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => (J k : ℕ)

lemma multiIndexOfDigits_apply (J : Fin m → Fin p) (k : Fin m) : multiIndexOfDigits J k = J k := rfl

noncomputable def remAddSmulEquiv : (Fin m → Fin p) × (Fin m →₀ ℕ) ≃ (Fin m →₀ ℕ) where
  toFun x := multiIndexOfDigits x.1 + p • x.2
  invFun N := (fun k => ⟨N k % p, Nat.mod_lt _ hp.out.pos⟩, Finsupp.mapRange (· / p) (Nat.zero_div p) N)
  left_inv x := by
    obtain ⟨J, N⟩ := x
    have hJ : ∀ k, (J k : ℕ) < p := fun k => (J k).2
    ext k
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, multiIndexOfDigits_apply]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hJ k)]
    · simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, multiIndexOfDigits_apply]
      rw [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (hJ k), zero_add]
  right_inv N := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, multiIndexOfDigits_apply,
      Finsupp.mapRange_apply]
    exact Nat.mod_add_div _ _

lemma remAddSmulEquiv_apply (J : Fin m → Fin p) (N : Fin m →₀ ℕ) : remAddSmulEquiv (J, N) = multiIndexOfDigits J + p • N := rfl

end

section
variable {E : Type u} [NormedField E] {m : ℕ}

lemma monomialEval_nsmul (w : Fin m → E) (n : ℕ) (N : Fin m →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (n • N) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N ^ n := by
  induction n with
  | zero => simp [zero_nsmul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  | succ n ih => rw [succ_nsmul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, ih, pow_succ]

lemma monomialEval_multiIndexOfDigits {p : ℕ} (w : Fin m → E) (J : Fin m → Fin p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (multiIndexOfDigits J) = ∏ k, w k ^ (J k : ℕ) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_fintype _ _ (fun k => pow_zero _)]
  rfl

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end DigitMultiIndex

section FrobeniusCombination

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {m j : ℕ}

noncomputable def frobeniusCombination (mu : (Fin j → Fin p) → E)
    (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E) : MvPowerSeries (Fin m) E :=
  fun N0 => ∑ I, mu I * coeff ((remAddSmulEquiv (m := m) (p := p)).symm N0).2 (d (I, ((remAddSmulEquiv (m := m) (p := p)).symm N0).1)) ^ p

lemma coeff_frobeniusCombination (mu : (Fin j → Fin p) → E) (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E)
    (J : Fin m → Fin p) (N : Fin m →₀ ℕ) :
    coeff (remAddSmulEquiv (J, N)) (frobeniusCombination mu d) = ∑ I, mu I * coeff N (d (I, J)) ^ p := by
  show frobeniusCombination mu d (remAddSmulEquiv (J, N)) = _
  unfold frobeniusCombination
  rw [Equiv.symm_apply_apply]

lemma isRestricted_frobeniusCombination (mu : (Fin j → Fin p) → E) (hmu : ∀ I, ‖mu I‖ ≤ 1)
    (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E) (hd : ∀ α, Desingularization.NonarchimedeanAnalysis.IsRestricted (d α)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (frobeniusCombination mu d) := by
  classical
  intro δ hδ
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  apply (Set.finite_iUnion fun α : (Fin j → Fin p) × (Fin m → Fin p) =>
    ((hd α) δ' hδ').image fun N => remAddSmulEquiv (α.2, N)).subset
  intro N0 hN0
  simp only [Set.mem_ofPred_eq] at hN0
  obtain ⟨⟨J, N⟩, rfl⟩ := (remAddSmulEquiv (m := m) (p := p)).surjective N0
  rw [coeff_frobeniusCombination] at hN0
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and] at hno
  have hlt : ∀ I, ‖coeff N (d (I, J))‖ < δ' := fun I => by
    by_contra h
    push Not at h
    exact hno (I, J) N h rfl
  have key : ‖∑ I, mu I * coeff N (d (I, J)) ^ p‖ < δ := by
    refine norm_sum_lt_of_forall_lt _ _ hδ fun I _ => ?_
    rw [norm_mul, norm_pow]
    have h1 : ‖coeff N (d (I, J))‖ < 1 := (hlt I).trans_le (min_le_right _ _)
    have h2 : ‖coeff N (d (I, J))‖ ^ p ≤ ‖coeff N (d (I, J))‖ :=
      pow_le_of_le_one (norm_nonneg _) h1.le hp.out.ne_zero
    calc ‖mu I‖ * ‖coeff N (d (I, J))‖ ^ p ≤ 1 * ‖coeff N (d (I, J))‖ :=
          mul_le_mul (hmu I) h2 (by positivity) zero_le_one
      _ < δ := by rw [one_mul]; exact (hlt I).trans_le (min_le_left _ _)
  linarith

lemma hasSum_pow_char {ι : Type*} {f : ι → E} {a : E} (h : HasSum f a) :
    HasSum (fun i => f i ^ p) (a ^ p) := by
  have hc : Continuous (frobenius E p) := by
    have hf : ⇑(frobenius E p) = fun x => x ^ p := funext fun x => frobenius_def p x
    rw [hf]
    exact continuous_pow p
  have hm := h.map (frobenius E p) hc
  simpa [Function.comp_def, frobenius_def] using hm

lemma evalTsum_frobeniusCombination {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1) (mu : (Fin j → Fin p) → E)
    (hmu : ∀ I, ‖mu I‖ ≤ 1)
    (d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E) (hd : ∀ α, Desingularization.NonarchimedeanAnalysis.IsRestricted (d α)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (frobeniusCombination mu d) = ∑ α : (Fin j → Fin p) × (Fin m → Fin p),
      mu α.1 * (∏ k, w k ^ (α.2 k : ℕ)) * Desingularization.NonarchimedeanAnalysis.evalTsum w (d α) ^ p := by
  classical
  set F : (Fin m →₀ ℕ) → E := fun N0 => coeff N0 (frobeniusCombination mu d) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N0
  have hsum : Summable F :=
    summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_norm_le (isRestricted_frobeniusCombination mu hmu d hd) (norm_monomialEval_le_one hw))
  have hsum2 : Summable (F ∘ (remAddSmulEquiv (m := m) (p := p))) :=
    (Equiv.summable_iff (remAddSmulEquiv (m := m) (p := p))).2 hsum
  have hfib : ∀ J, Summable fun N => F (remAddSmulEquiv (J, N)) := fun J =>
    hsum2.comp_injective (i := fun N => (J, N)) (fun N N' h => (Prod.ext_iff.1 h).2)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← Equiv.tsum_eq (remAddSmulEquiv (m := m) (p := p))]
  refine (show _ = ∑' x, (F ∘ (remAddSmulEquiv (m := m) (p := p))) x from rfl).trans ?_
  rw [hsum2.tsum_prod' hfib, tsum_fintype]
  simp only [Function.comp_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hd' : ∀ I, HasSum (fun N => (coeff N (d (I, J)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N) ^ p)
      (Desingularization.NonarchimedeanAnalysis.evalTsum w (d (I, J)) ^ p) := fun I =>
    hasSum_pow_char (summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_norm_le (hd (I, J)) (norm_monomialEval_le_one hw))).hasSum
  have hH : HasSum (fun N => ∑ I, mu I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (multiIndexOfDigits J) * (coeff N (d (I, J)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N) ^ p)
      (∑ I, mu I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (multiIndexOfDigits J) * Desingularization.NonarchimedeanAnalysis.evalTsum w (d (I, J)) ^ p) :=
    hasSum_sum fun I _ => (hd' I).mul_left _
  have heq : (fun N => F (remAddSmulEquiv (J, N))) =
      fun N => ∑ I, mu I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (multiIndexOfDigits J) * (coeff N (d (I, J)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w N) ^ p := by
    funext N
    simp only [F]
    rw [coeff_frobeniusCombination, remAddSmulEquiv_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, monomialEval_nsmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [heq, hH.tsum_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [monomialEval_multiIndexOfDigits]

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end FrobeniusCombination

section BasisMonomial

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ}

noncomputable def basisMonomial (u : Fin j → K') (I : Fin j → Fin p) : E := ∏ i, ((u i : K') : E) ^ (I i : ℕ)

noncomputable def basisVarMonomial (u : Fin j → K') (w : Fin m → E) (α : (Fin j → Fin p) × (Fin m → Fin p)) : E :=
  basisMonomial u α.1 * ∏ k, w k ^ (α.2 k : ℕ)

lemma norm_le_one_of_isOrthonormalPBasis (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (i : Fin j) : ‖((u i : K') : E)‖ ≤ 1 :=
  (hO.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 i

lemma norm_basisMonomial_le_one (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (I : Fin j → Fin p) : ‖(basisMonomial u I : E)‖ ≤ 1 := by
  unfold basisMonomial
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_isOrthonormalPBasis u hO i)

lemma norm_basisVarMonomial_le_one (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1)
    (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖basisVarMonomial u w α‖ ≤ 1 := by
  unfold basisVarMonomial
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (norm_basisMonomial_le_one u hO _) (by positivity) ?_
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro k _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw k)

lemma exists_basisMonomial_decomposition (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : E) (hx : x ∈ K') :
    ∃ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') ∧ (∀ I, ‖a I‖ ^ p ≤ ‖x‖) ∧
      x = ∑ I, basisMonomial u I * a I ^ p := by
  obtain ⟨a, ha⟩ := hO.1 ⟨x, hx⟩
  refine ⟨fun I => (a I : E), fun I => (a I).2, fun I => ?_, ?_⟩
  · have h := (hO.2 a I).1
    rw [← ha] at h
    exact h
  · have h := congrArg (fun y : K' => (y : E)) ha
    refine h.trans ?_
    push_cast
    rfl

lemma norm_pow_le_norm_sum_basisMonomial_mul_pow (u : Fin j → K') (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : (Fin j → Fin p) → E) (ha : ∀ I, a I ∈ K')
    (I : Fin j → Fin p) : ‖a I‖ ^ p ≤ ‖∑ I, basisMonomial u I * a I ^ p‖ := by
  have h1 := (hO.2 (fun I => ⟨a I, ha I⟩) I).1
  have h2 : ((∑ I', (∏ i, u i ^ (I' i : ℕ)) * (⟨a I', ha I'⟩ : K') ^ p : K') : E) =
      ∑ I, basisMonomial u I * a I ^ p := by
    unfold basisMonomial
    push_cast
    rfl
  calc ‖a I‖ ^ p = ‖(⟨a I, ha I⟩ : K')‖ ^ p := rfl
    _ ≤ _ := h1
    _ = ‖((∑ I', (∏ i, u i ^ (I' i : ℕ)) * (⟨a I', ha I'⟩ : K') ^ p : K') : E)‖ := rfl
    _ = _ := by rw [h2]

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end BasisMonomial

section TateBasisDecomposition

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma exists_basisVarMonomial_decomposition_of_memTateAlgebra (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ k, ‖w k‖ ≤ 1) {t : E} (ht : MemTateAlgebra K' w t) :
    ∃ c : (Fin j → Fin p) × (Fin m → Fin p) → E, (∀ α, MemTateAlgebra K' w (c α)) ∧
      t = ∑ α, basisVarMonomial u w α * c α ^ p := by
  classical
  obtain ⟨ρ, s, hsr, hsc, rfl⟩ := ht
  choose a haK hab hae using fun N0 => exists_basisMonomial_decomposition u hO (coeff N0 s) (hsc N0).1
  let d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E :=
    fun α N => a (remAddSmulEquiv (α.2, N)) α.1
  have hdc : ∀ α N, coeff N (d α) = a (remAddSmulEquiv (α.2, N)) α.1 := fun α N => rfl
  have hdr : ∀ α, Desingularization.NonarchimedeanAnalysis.IsRestricted (d α) := by
    intro α δ hδ
    set δ' := min δ 1
    have hδ' : 0 < δ' := lt_min hδ one_pos
    have hfin := hsr (δ' ^ p) (pow_pos hδ' p)
    apply (hfin.preimage (f := fun N => (remAddSmulEquiv (m := m) (p := p)) (α.2, N))
      (fun N _ N' _ h => (Prod.ext_iff.1 ((remAddSmulEquiv (m := m) (p := p)).injective h)).2)).subset
    intro N hN
    simp only [Set.mem_ofPred_eq, hdc] at hN ⊢
    calc δ' ^ p ≤ ‖a (remAddSmulEquiv (α.2, N)) α.1‖ ^ p :=
          pow_le_pow_left₀ hδ'.le ((min_le_left _ _).trans hN) p
      _ ≤ _ := hab _ _
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hsc 0).2
  have hdb : ∀ α N, ‖coeff N (d α)‖ ≤ max 1 ρ := by
    intro α N
    rw [hdc]
    by_cases h1 : ‖a (remAddSmulEquiv (α.2, N)) α.1‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      calc ‖a (remAddSmulEquiv (α.2, N)) α.1‖ ≤ ‖a (remAddSmulEquiv (α.2, N)) α.1‖ ^ p :=
            le_self_pow₀ h1.le hp.out.ne_zero
        _ ≤ _ := hab _ _
        _ ≤ ρ := (hsc _).2
        _ ≤ _ := le_max_right _ _
  have hsig : frobeniusCombination (basisMonomial u) d = s := by
    ext N0
    obtain ⟨⟨J, N⟩, rfl⟩ := (remAddSmulEquiv (m := m) (p := p)).surjective N0
    rw [coeff_frobeniusCombination, hae]
    exact Finset.sum_congr rfl fun I _ => rfl
  refine ⟨fun α => Desingularization.NonarchimedeanAnalysis.evalTsum w (d α), fun α => ⟨max 1 ρ, d α, hdr α, fun N => ⟨by rw [hdc]; exact haK _ _,
    hdb α N⟩, rfl⟩, ?_⟩
  rw [← hsig, evalTsum_frobeniusCombination hw (basisMonomial u) (norm_basisMonomial_le_one u hO) d hdr]
  rfl

lemma norm_le_of_memTateAlgebra_of_norm_sum_le (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) {κ : (Fin j → Fin p) × (Fin m → Fin p) → E}
    (hκ : ∀ α, MemTateAlgebra K' w (κ α)) {B : ℝ} (hB : 0 ≤ B) (hS : ‖∑ α, basisVarMonomial u w α * κ α ^ p‖ ≤ B ^ p)
    (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖κ α‖ ≤ B := by
  classical
  have hw : ∀ k, ‖w k‖ ≤ 1 := hG.1
  choose ρ d hdr hdc hde using hκ
  have hsig : Desingularization.NonarchimedeanAnalysis.evalTsum w (frobeniusCombination (basisMonomial u) d) = ∑ α, basisVarMonomial u w α * κ α ^ p := by
    rw [evalTsum_frobeniusCombination hw (basisMonomial u) (norm_basisMonomial_le_one u hO) d hdr]
    exact Finset.sum_congr rfl fun α _ => by rw [hde]; rfl
  have hsK : ∀ N0, coeff N0 (frobeniusCombination (basisMonomial u) d) ∈ K' := by
    intro N0
    obtain ⟨⟨J, N⟩, rfl⟩ := (remAddSmulEquiv (m := m) (p := p)).surjective N0
    rw [coeff_frobeniusCombination]
    refine K'.sum_mem fun I _ => K'.mul_mem ?_ (K'.pow_mem (hdc _ N).1 _)
    unfold basisMonomial
    exact K'.prod_mem fun i _ => K'.pow_mem (u i).2 _
  have hcoef : ∀ N, ‖coeff N (d α)‖ ≤ B := by
    intro N
    have h1 := norm_coeff_le_norm_evalTsum hG (isRestricted_frobeniusCombination (basisMonomial u) (norm_basisMonomial_le_one u hO) d hdr) hsK (remAddSmulEquiv (α.2, N))
    rw [coeff_frobeniusCombination, hsig] at h1
    have h2 := norm_pow_le_norm_sum_basisMonomial_mul_pow u hO (fun I => coeff N (d (I, α.2))) (fun I => (hdc _ N).1) α.1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB hp.out.ne_zero).1 (h2.trans (h1.trans hS))
  rw [← hde]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hw _ (hasBoundedCoeffs_of_isRestricted (hdr α))).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB hcoef)

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end TateBasisDecomposition

section TateSubringClosure

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma exists_div_of_mem_closure_tateSubring (hw : ∀ k, ‖w k‖ ≤ 1) {x : E} (hx : x ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) :
    ∃ y z, MemTateAlgebra K' w y ∧ MemTateAlgebra K' w z ∧ z ≠ 0 ∧ x = y / z := by
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  rw [Subring.closure_eq] at hy hz
  by_cases h : z = 0
  · exact ⟨0, 1, memTateAlgebra_zero, memTateAlgebra_one, one_ne_zero, by simp [h]⟩
  · exact ⟨y, z, hy, hz, h, rfl⟩

lemma mem_closure_tateSubring_of_memTateAlgebra (hw : ∀ k, ‖w k‖ ≤ 1) {x : E} (hx : MemTateAlgebra K' w x) :
    x ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) := Subfield.subset_closure hx

lemma memTateAlgebra_pow (hw : ∀ k, ‖w k‖ ≤ 1) {x : E} (hx : MemTateAlgebra K' w x) (n : ℕ) : MemTateAlgebra K' w (x ^ n) :=
  (tateSubring (K' := K') hw).pow_mem hx n

lemma memTateAlgebra_prod (hw : ∀ k, ‖w k‖ ≤ 1) {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, MemTateAlgebra K' w (f i)) :
    MemTateAlgebra K' w (∏ i ∈ s, f i) := (tateSubring (K' := K') hw).prod_mem h

lemma exists_basisVarMonomial_decomposition_of_mem_closure (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ k, ‖w k‖ ≤ 1) (l : E)
    (hl : l ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) :
    ∃ c : (Fin j → Fin p) × (Fin m → Fin p) → E,
      (∀ α, c α ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) ∧ l = ∑ α, basisVarMonomial u w α * c α ^ p := by
  obtain ⟨y, z, hy, hz, hz0, rfl⟩ := exists_div_of_mem_closure_tateSubring hw hl
  obtain ⟨c, hc, hce⟩ := exists_basisVarMonomial_decomposition_of_memTateAlgebra hO hw (memTateAlgebra_mul hw hy (memTateAlgebra_pow hw hz (p - 1)))
  refine ⟨fun α => c α / z, fun α => (Subfield.closure _).div_mem (mem_closure_tateSubring_of_memTateAlgebra hw (hc α)) (mem_closure_tateSubring_of_memTateAlgebra hw hz), ?_⟩
  have hzp : z ^ p = z ^ (p - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  have : ∑ α, basisVarMonomial u w α * (c α / z) ^ p = (y * z ^ (p - 1)) / z ^ p := by
    rw [hce, Finset.sum_div]
    exact Finset.sum_congr rfl fun α _ => by rw [div_pow, mul_div_assoc]
  rw [this, hzp]
  field_simp

lemma norm_le_of_mem_closure_tateSubring_of_norm_sum_le (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) {ρ : (Fin j → Fin p) × (Fin m → Fin p) → E}
    (hρ : ∀ α, ρ α ∈ Subfield.closure (tateSubring (K' := K') hG.1 : Set E)) {B : ℝ} (hB : 0 ≤ B)
    (hS : ‖∑ α, basisVarMonomial u w α * ρ α ^ p‖ ≤ B ^ p) (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖ρ α‖ ≤ B := by
  classical
  have hw := hG.1
  choose y z hy hz hz0 hρe using fun α => exists_div_of_mem_closure_tateSubring hw (hρ α)
  set Z := ∏ β, z β
  have hZ0 : Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun β _ => hz0 β
  have hκ : ∀ β, MemTateAlgebra K' w (ρ β * Z) := by
    intro β
    have : ρ β * Z = y β * ∏ γ ∈ Finset.univ.erase β, z γ := by
      rw [hρe β, show Z = ∏ β, z β from rfl, ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ β)]
      field_simp [hz0 β]
    rw [this]; exact memTateAlgebra_mul hw (hy β) (memTateAlgebra_prod hw _ _ fun γ _ => hz γ)
  have hS' : ‖∑ β, basisVarMonomial u w β * (ρ β * Z) ^ p‖ ≤ (‖Z‖ * B) ^ p := by
    have : ∑ β, basisVarMonomial u w β * (ρ β * Z) ^ p = Z ^ p * ∑ β, basisVarMonomial u w β * ρ β ^ p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
    rw [this, norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have := norm_le_of_memTateAlgebra_of_norm_sum_le hO hG hκ (by positivity) hS' α
  rw [norm_mul, mul_comm] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.2 hZ0)

lemma adjoinVariables_le_closure_tateSubring (hw : ∀ k, ‖w k‖ ≤ 1) :
    adjoinVariables K' w ≤ Subfield.closure (tateSubring (K' := K') hw : Set E) := by
  refine sup_le (fun x hx => mem_closure_tateSubring_of_memTateAlgebra hw (memTateAlgebra_of_mem hx)) (Subfield.closure_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_closure_tateSubring_of_memTateAlgebra hw ⟨1, memTateAlgebra_variable k⟩

lemma eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) {Kc : Subfield E}
    (hKc : (Kc : Set E) = closure (adjoinVariables K' w : Set E))
    (κ : (Fin j → Fin p) × (Fin m → Fin p) → E) (hκ : ∀ α, κ α ∈ Kc)
    (h0 : ∑ α, basisVarMonomial u w α * κ α ^ p = 0) (α : (Fin j → Fin p) × (Fin m → Fin p)) : κ α = 0 := by
  classical
  have hw := hG.1
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖κ α‖ ≤ ε := by
    intro ε hε
    have hcl : ∀ β, κ β ∈ closure (adjoinVariables K' w : Set E) := fun β => by rw [← hKc]; exact hκ β
    choose ρ hρR hρd using fun β => Metric.mem_closure_iff.1 (hcl β) ε hε
    have hρL : ∀ β, ρ β ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) :=
      fun β => adjoinVariables_le_closure_tateSubring hw (hρR β)
    have hS : ‖∑ β, basisVarMonomial u w β * ρ β ^ p‖ ≤ ε ^ p := by
      have : ∑ β, basisVarMonomial u w β * ρ β ^ p = ∑ β, basisVarMonomial u w β * (ρ β - κ β) ^ p := by
        rw [← sub_zero (∑ β, basisVarMonomial u w β * ρ β ^ p), ← h0, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun β _ => by rw [sub_pow_char]; ring
      rw [this]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun β _ => ?_
      rw [norm_mul, norm_pow]
      have h1 : ‖ρ β - κ β‖ ≤ ε := by
        rw [← dist_eq_norm, dist_comm]; exact (hρd β).le
      calc ‖basisVarMonomial u w β‖ * ‖ρ β - κ β‖ ^ p ≤ 1 * ε ^ p :=
            mul_le_mul (norm_basisVarMonomial_le_one u hO hw β) (pow_le_pow_left₀ (norm_nonneg _) h1 p) (by positivity)
              zero_le_one
        _ = ε ^ p := one_mul _
    have h2 := norm_le_of_mem_closure_tateSubring_of_norm_sum_le hO hG hρL hε.le hS α
    have h3 : ‖κ α - ρ α‖ ≤ ε := by rw [← dist_eq_norm]; exact (hρd α).le
    have := IsUltrametricDist.norm_add_le_max (κ α - ρ α) (ρ α)
    rw [sub_add_cancel] at this
    exact this.trans (max_le h3 h2)
  by_contra hne
  have hpos : 0 < ‖κ α‖ := norm_pos_iff.2 hne
  have := hsmall (‖κ α‖ / 2) (by positivity)
  linarith

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end TateSubringClosure

section FrobeniusDecompositionIndependence

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Polynomial

section
variable {E : Type u} [Field E] {A : Subring E}

lemma isIntegral_of_mem_span_range {Kc : Subfield E} {d : ℕ} (e : Fin d → E)
    (hspanKc : ∀ y ∈ A, y ∈ Submodule.span Kc (Set.range e)) {a : E} (ha : a ∈ A) : IsIntegral Kc a := by
  classical
  by_contra hni
  have hli : LinearIndependent Kc (fun i : Fin (d + 1) => a ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    apply hni
    let Q : Kc[X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (g i)
    have hQc : Q.coeff i = g i := by
      simp only [Q, finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        rw [Polynomial.coeff_monomial_apply, if_neg]
        exact fun h => hb (Fin.ext h)
      · simp
    have hQ0 : Q ≠ 0 := by
      intro h
      rw [h, Polynomial.coeff_zero] at hQc
      exact hgi hQc.symm
    have hQa : aeval a Q = 0 := by
      simp only [Q, map_sum, aeval_monomial]
      rw [← hg]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]
    exact IsAlgebraic.isIntegral ⟨Q, hQ0, hQa⟩
  have h1 := linearIndependent_le_span' _ hli (Set.range e)
    (by rintro _ ⟨i, rfl⟩; exact hspanKc _ (A.pow_mem ha _))
  rw [Cardinal.mk_fin] at h1
  norm_cast at h1
  have h2 : Fintype.card (Set.range e) ≤ d := (Fintype.card_range_le e).trans (by simp)
  omega

lemma isIntegral_of_minpoly_coeff_mem {L0 Kc : Subfield E} {a : E} (hint : IsIntegral Kc a)
    (hmin : ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0) : IsIntegral L0 a := by
  classical
  set D := (minpoly Kc a).natDegree
  let P : L0[X] := ∑ i ∈ Finset.range (D + 1), monomial i (⟨((minpoly Kc a).coeff i : E), hmin i⟩ : L0)
  have hPc : P.coeff D = ⟨((minpoly Kc a).coeff D : E), hmin D⟩ := by
    simp only [P, finsetSum_coeff]
    rw [Finset.sum_eq_single D]
    · simp
    · intro b _ hb
      rw [Polynomial.coeff_monomial_apply, if_neg hb]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self D)) h
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hPc
    have h3 := congrArg Subtype.val hPc
    simp only [ZeroMemClass.coe_zero] at h3
    rw [(minpoly.monic hint).coeff_natDegree] at h3
    simp at h3
  have hPa : aeval a P = 0 := by
    have h1 := aeval_eq_sum_range (R := Kc) (p := minpoly Kc a) a
    rw [minpoly.aeval] at h1
    simp only [P, map_sum, aeval_monomial]
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
  exact IsAlgebraic.isIntegral ⟨P, hP0, hPa⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}

lemma linearIndepOverSubfield_of_frobenius_decomposition {ι : Type*} [Fintype ι] (M : ι → E) (hLK : L0 ≤ Kc)
    (hspan : ∀ l ∈ L0, ∃ c : ι → E, (∀ α, c α ∈ L0) ∧ l = ∑ α, M α * c α ^ p)
    (hind : ∀ κ : ι → E, (∀ α, κ α ∈ Kc) → ∑ α, M α * κ α ^ p = 0 → ∀ α, κ α = 0)
    (hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ L0)
    (hint : ∀ a ∈ A, IsIntegral L0 a)
    (hclear : ∀ l ∈ L0, ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A)
    {r : ℕ} (f : Fin r → E) (hf : ∀ i, f i ∈ A) (hL : LinearIndepOverSubfield L0 f) : LinearIndepOverSubfield Kc f := by
  classical
  choose N hN using fun i => exists_isSeparable_pow_char_pow (p := p) (hint _ (hf i))
  exact linearIndepOverSubfield_of_adjoin_of_separable_pow M hLK hspan hind hmin hint hclear (Finset.univ.sup N) f hf
    (fun i => isSeparable_pow_pow_mono (hN i) (Finset.le_sup (Finset.mem_univ i))) f
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) hL

lemma exists_coeffs_mem_subfield_of_mem_span (hLK : L0 ≤ Kc)
    (hclaim : ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ A) → LinearIndepOverSubfield L0 f → LinearIndepOverSubfield Kc f)
    {d : ℕ} (e : Fin d → E) (heA : ∀ i, e i ∈ A) (heK : LinearIndepOverSubfield Kc e)
    (hspanKc : ∀ y ∈ A, y ∈ Submodule.span Kc (Set.range e)) {y : E} (hy : y ∈ A) :
    ∃ l : Fin d → E, (∀ i, l i ∈ L0) ∧ y = ∑ i, l i * e i := by
  classical
  by_contra hno
  set F : Fin (d + 1) → E := Fin.cons y e
  have hFA : ∀ i, F i ∈ A := fun i => Fin.cases hy heA i
  have heL : LinearIndepOverSubfield L0 e := fun c hc hs => heK c (fun i => hLK (hc i)) hs
  have hFL : LinearIndepOverSubfield L0 F := by
    intro a ha hs
    rw [Fin.sum_univ_succ] at hs
    simp only [F, Fin.cons_zero, Fin.cons_succ] at hs
    have h0 : a 0 = 0 := by
      by_contra h0
      apply hno
      refine ⟨fun (i : Fin d) => -(a i.succ) / a 0,
        fun (i : Fin d) => L0.div_mem (L0.neg_mem (ha _)) (ha 0), ?_⟩
      have hy' : a 0 * y = -∑ i : Fin d, a i.succ * e i := eq_neg_of_add_eq_zero_left hs
      calc y = (a 0 * y) / a 0 := by field_simp
        _ = (-∑ i : Fin d, a i.succ * e i) / a 0 := by rw [hy']
        _ = ∑ i : Fin d, -(a i.succ) / a 0 * e i := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
    have hrest : ∀ i : Fin d, a i.succ = 0 := by
      rw [h0, zero_mul, zero_add] at hs
      exact heL (fun (i : Fin d) => a i.succ) (fun i => ha _) hs
    intro i
    exact Fin.cases h0 hrest i
  have hFK := hclaim F hFA hFL
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 (hspanKc y hy)
  have := hFK (Fin.cons (-1) (fun (i : Fin d) => (k i : E))) (fun (i : Fin (d + 1)) =>
    Fin.cases (by simpa using Kc.neg_mem Kc.one_mem) (fun (i : Fin d) => by simpa using (k i).2) i) ?_ 0
  · simp at this
  · rw [Fin.sum_univ_succ]
    simp only [F, Fin.cons_zero, Fin.cons_succ]
    rw [← hk]
    simp [Subfield.smul_def]

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end FrobeniusDecompositionIndependence

section PrimeTateSpan

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

lemma exists_mul_memTateAlgebra_of_mem_closure {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    {K' : Subfield E} {m : ℕ} {w : Fin m → E} (hw : ∀ k, ‖w k‖ ≤ 1) {ι : Type*} [Fintype ι]
    (x : ι → E) (hx : ∀ i, x i ∈ Subfield.closure (tateSubring (K' := K') hw : Set E)) :
    ∃ r, MemTateAlgebra K' w r ∧ r ≠ 0 ∧ ∀ i, MemTateAlgebra K' w (r * x i) := by
  classical
  choose y z hy hz hz0 hxe using fun i => exists_div_of_mem_closure_tateSubring hw (hx i)
  refine ⟨∏ i, z i, memTateAlgebra_prod hw _ _ fun i _ => hz i, Finset.prod_ne_zero_iff.2 fun i _ => hz0 i,
    fun i => ?_⟩
  have key : (∏ i, z i) * x i = y i * ∏ γ ∈ Finset.univ.erase i, z γ := by
    rw [hxe i, ← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)]
    field_simp [hz0 i]
  rw [key]
  exact memTateAlgebra_mul hw (hy i) (memTateAlgebra_prod hw _ _ fun γ _ => hz γ)

end Desingularization.LogResolution.DeckTransformations.TateSubring

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.TateSubring

theorem tateSpanOfFiniteReduction_of_prime {p : ℕ} [Fact p.Prime] : TateSpanOfFiniteReduction.{u} p := by
  intro E _ _ _ _ K' Kc A j u hO m d s w e b hK hfull hG hKc hA hKA hwA he hb horth hspanKc hminT
    hred y hy
  classical
  have hw : ∀ k, ‖w k‖ ≤ 1 := hG.1
  have hKcl : IsClosed (Kc : Set E) := by rw [hKc]; exact isClosed_closure
  have hKKc : ∀ x ∈ K', x ∈ Kc := fun x hx => by
    rw [← SetLike.mem_coe, hKc]; exact subset_closure ((le_sup_left : K' ≤ adjoinVariables K' w) hx)
  have hwKc : ∀ k, w k ∈ Kc := fun k => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure ((le_sup_right : Subfield.closure (Set.range w) ≤ adjoinVariables K' w)
      (Subfield.subset_closure ⟨k, rfl⟩))
  have hTA : ∀ z, Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w z → z ∈ A := fun z ⟨_, h⟩ => mem_of_memTateAlgebra A hA (fun x hx => hKA hx) hwA h
  have hTKc : ∀ z, Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w z → z ∈ Kc := fun z ⟨_, h⟩ => mem_of_memTateAlgebra Kc.toSubring hKcl hKKc hwKc h
  have hLK : Subfield.closure (tateSubring (K' := K') hw : Set E) ≤ Kc :=
    Subfield.closure_le.2 fun z hz => hTKc z hz
  have hmin : ∀ a ∈ A, ∀ i, ((minpoly Kc a).coeff i : E) ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) :=
    fun a ha i => mem_closure_tateSubring_of_memTateAlgebra hw (hminT a ha i)
  have hint : ∀ a ∈ A, IsIntegral (Subfield.closure (tateSubring (K' := K') hw : Set E)) a :=
    fun a ha => isIntegral_of_minpoly_coeff_mem (isIntegral_of_mem_span_range e hspanKc ha) (hmin a ha)
  have hclear : ∀ l ∈ Subfield.closure (tateSubring (K' := K') hw : Set E), ∃ g,
      g ∈ Subfield.closure (tateSubring (K' := K') hw : Set E) ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A := by
    intro l hl
    obtain ⟨y', z, hy', hz, hz0, rfl⟩ := exists_div_of_mem_closure_tateSubring hw hl
    exact ⟨z, mem_closure_tateSubring_of_memTateAlgebra hw hz, hTA z hz, hz0, by rw [mul_div_cancel₀ _ hz0]; exact hTA _ hy'⟩
  have hclaim : ∀ {r : ℕ} (f : Fin r → E), (∀ i, f i ∈ A) →
      LinearIndepOverSubfield (Subfield.closure (tateSubring (K' := K') hw : Set E)) f → LinearIndepOverSubfield Kc f :=
    fun f hf hL => linearIndepOverSubfield_of_frobenius_decomposition (basisVarMonomial u w) hLK (exists_basisVarMonomial_decomposition_of_mem_closure hO hw) (eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero hO hG hKc) hmin hint hclear f hf hL
  have heK : LinearIndepOverSubfield Kc e := fun c hc hs i => by
    have := horth c hc i
    rw [hs, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hco := fun z (hz : z ∈ A) => exists_coeffs_mem_subfield_of_mem_span hLK hclaim e (fun i => (he i).1) heK hspanKc hz
  choose lb hlb hlbe using fun k => hco (b k) (hb k).1
  obtain ⟨ly, hly, hlye⟩ := hco y hy
  obtain ⟨r1, hr1T, hr10, hr1x⟩ := exists_mul_memTateAlgebra_of_mem_closure hw (fun q : Fin s × Fin d => lb q.1 q.2)
    (fun q => hlb q.1 q.2)
  obtain ⟨r2, hr2T, hr20, hr2x⟩ := exists_mul_memTateAlgebra_of_mem_closure hw ly hly
  have hr0 : r1 * r2 ≠ 0 := mul_ne_zero hr10 hr20
  obtain ⟨l, hlK, hl⟩ := hfull ‖r1 * r2‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hr1 : ‖l * (r1 * r2)‖ = 1 := by
    rw [norm_mul, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hr0)]
  refine exists_memTateAlgebra_repr_of_norm_one_mul tateSubmoduleNormedGenerators hK hfull hG hTKc hTA hKA (fun i => (he i).2) horth
    (fun i => (hb i).1) hred hy hr1 (fun k => ?_) ?_
  · refine ⟨fun i => l * r2 * (r1 * lb k i), fun i => memTateAlgebra_mul hw (memTateAlgebra_mul hw (memTateAlgebra_of_mem hlK)
      hr2T) (hr1x (k, i)), ?_⟩
    rw [hlbe k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · refine ⟨fun i => l * r1 * (r2 * ly i), fun i => memTateAlgebra_mul hw (memTateAlgebra_mul hw (memTateAlgebra_of_mem hlK)
      hr1T) (hr2x i), ?_⟩
    rw [hlye, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Desingularization.LogResolution.DeckTransformations

end PrimeTateSpan
