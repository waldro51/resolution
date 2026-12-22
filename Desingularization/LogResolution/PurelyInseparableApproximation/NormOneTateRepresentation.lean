module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraMembership
public import Desingularization.LogResolution.UniformizationStates.TateSubmoduleGenerators

@[expose] public section

section TateModule

section TateSeriesNormBound

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma norm_monomialEval_le_one (hw : ∀ i, ‖w i‖ ≤ 1) (I : Fin m →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I‖ ≤ 1 := by
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hw I

lemma norm_coeff_le_norm_evalTsum (hG : IsGaussVariables K' w) {c : MvPowerSeries (Fin m) E} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hK : ∀ I, coeff I c ∈ K') (I : Fin m →₀ ℕ) : ‖coeff I c‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum w c‖ := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, h1, h2⟩ := exists_between hlt
  have hδ : 0 < δ := (norm_nonneg _).trans_lt h1
  set S := (hr δ hδ).toFinset
  have hS : ∀ J, J ∈ S ↔ δ ≤ ‖coeff J c‖ := fun J => by simp [S]
  let Pl : MvPolynomial (Fin m) E := ∑ J ∈ S, MvPolynomial.monomial J (coeff J c)
  have hcP : ∀ J, Pl.coeff J = if J ∈ S then coeff J c else 0 := fun J => by
    simp only [Pl, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hPK : ∀ J, Pl.coeff J ∈ K' := fun J => by
    rw [hcP]; split_ifs
    · exact hK J
    · exact K'.zero_mem
  have hev : MvPolynomial.eval w Pl = ∑ J ∈ S, coeff J c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w J := by
    simp only [Pl, map_sum, MvPolynomial.eval_monomial]; rfl
  have hsum : Summable fun J => coeff J c * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w J :=
    summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_norm_le hr (norm_monomialEval_le_one hG.1))
  have hdiff : ‖Desingularization.NonarchimedeanAnalysis.evalTsum w c - MvPolynomial.eval w Pl‖ ≤ δ := by
    rw [hev, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine norm_tsum_sub_sum_le hsum S hδ.le fun J hJ => ?_
    rw [hS] at hJ; push Not at hJ
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hG.1 J)).trans hJ.le
  have hP : ‖MvPolynomial.eval w Pl‖ ≤ δ := by
    have := IsUltrametricDist.norm_add_le_max (MvPolynomial.eval w Pl - Desingularization.NonarchimedeanAnalysis.evalTsum w c) (Desingularization.NonarchimedeanAnalysis.evalTsum w c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((norm_sub_rev _ _).le.trans hdiff) h1.le)
  have hI : I ∈ S := (hS I).2 h2.le
  have := hG.2 Pl hPK I
  rw [hcP, if_pos hI] at this
  linarith

lemma memTateAlgebra_norm_self (hG : IsGaussVariables K' w) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : MemTateAlgebra K' w ‖y‖ y := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  exact ⟨c, hr, fun I => ⟨(hc I).1, norm_coeff_le_norm_evalTsum hG hr (fun I => (hc I).1) I⟩, rfl⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (t : ι → P) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i ∈ s, ‖t i‖ < δ) : ‖∑ i ∈ s, t i‖ < δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma tendsToZeroCofinite_of_norm_le_geometric {t : ℕ → P} {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ n, ‖t n‖ ≤ C * ρ ^ n) :
    TendsToZeroCofinite t := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : (0:ℝ) < |C| + 1)) hρ
  apply (Set.finite_lt_nat N).subset
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn ⊢
  by_contra hge; push Not at hge
  have h1 : ρ ^ n ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ.le hge
  have h2 : C * ρ ^ n ≤ (|C| + 1) * ρ ^ N := by
    calc C * ρ ^ n ≤ |C| * ρ ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ (|C| + 1) * ρ ^ N := mul_le_mul (by linarith) h1 (by positivity) (by positivity)
  have h3 : (|C| + 1) * ρ ^ N < δ := by
    rw [lt_div_iff₀ (by positivity)] at hN; linarith
  linarith [h n]

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end TateSeriesNormBound

section ContractingApproximation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

open Filter Topology

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma exists_mul_pow_lt {C ρ δ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → C * ρ ^ n < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : (0:ℝ) < C + 1)) hρ
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ρ ^ n ≤ ρ ^ N := pow_le_pow_of_le_one hρ0 hρ.le hn
  rw [lt_div_iff₀ (by positivity)] at hN
  nlinarith [pow_nonneg hρ0 n]

lemma summable_and_memTateAlgebra_tsum (hw : ∀ i, ‖w i‖ ≤ 1) (hK : IsClosed (K' : Set E)) {f : ℕ → E} {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ n, MemTateAlgebra K' w (C * ρ ^ n) (f n)) :
    Summable f ∧ MemTateAlgebra K' w C (∑' n, f n) := by
  classical
  have hfn : ∀ n, ‖f n‖ ≤ C * ρ ^ n := fun n => norm_le_of_memTateAlgebra hw (h n)
  choose γ hγr hγc hγe using h
  have hCn : ∀ n, C * ρ ^ n ≤ C := fun n => mul_le_of_le_one_right hC (pow_le_one₀ hρ0 hρ.le)
  have hnull : ∀ I, TendsToZeroCofinite fun n => coeff I (γ n) := fun I => tendsToZeroCofinite_of_norm_le_geometric hρ0 hρ fun n => (hγc n I).2
  let g : MvPowerSeries (Fin m) E := fun I => ∑' n, coeff I (γ n)
  have hg : ∀ I, coeff I g = ∑' n, coeff I (γ n) := fun I => rfl
  have hF : TendsToZeroCofinite fun x : ℕ × (Fin m →₀ ℕ) => coeff x.2 (γ x.1) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w x.2 := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_mul_pow_lt hC hρ0 hρ hδ
    apply (Set.Finite.biUnion (Finset.range N).finite_toSet
      fun n _ => (Set.finite_singleton n).prod (hγr n δ hδ)).subset
    rintro ⟨n, I⟩ hx
    simp only [Set.mem_ofPred_eq, norm_mul] at hx
    have h1 : δ ≤ ‖coeff I (γ n)‖ :=
      hx.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hw I))
    have hn : n < N := by
      by_contra hge; push Not at hge
      linarith [hN n hge, (hγc n I).2]
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Finset.coe_range, Set.mem_Iio]
    exact ⟨n, hn, rfl, h1⟩
  have hFs := summable_of_tendsToZeroCofinite hF
  have hgr : Desingularization.NonarchimedeanAnalysis.IsRestricted g := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_mul_pow_lt hC hρ0 hρ hδ
    apply (Set.Finite.biUnion (Finset.range N).finite_toSet fun n _ => hγr n δ hδ).subset
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI
    simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio]
    by_contra hno
    push Not at hno
    have h1 : ‖∑ n ∈ Finset.range N, coeff I (γ n)‖ < δ :=
      norm_sum_lt_of_forall_lt _ _ hδ fun n hn => lt_of_not_ge fun h' => hno n (Finset.mem_range.1 hn) h'
    have h2 : ‖∑' n, coeff I (γ n) - ∑ n ∈ Finset.range N, coeff I (γ n)‖ ≤ C * ρ ^ N :=
      norm_tsum_sub_sum_le (summable_of_tendsToZeroCofinite (hnull I)) _ (by positivity) fun n hn => by
        have : N ≤ n := by simpa using hn
        exact (hγc n I).2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ0 hρ.le this) hC)
    have h3 := IsUltrametricDist.norm_add_le_max
      (∑' n, coeff I (γ n) - ∑ n ∈ Finset.range N, coeff I (γ n)) (∑ n ∈ Finset.range N, coeff I (γ n))
    rw [sub_add_cancel] at h3
    rw [hg] at hI
    linarith [max_lt (h2.trans_lt (hN N le_rfl)) h1, h3]
  have hsf : Summable f := summable_of_tendsToZeroCofinite (tendsToZeroCofinite_of_norm_le_geometric hρ0 hρ hfn)
  refine ⟨hsf, g, hgr, fun I => ⟨?_, ?_⟩, ?_⟩
  · rw [hg]; exact tsum_mem_subfield_of_isClosed hK fun n => (hγc n I).1
  · rw [hg]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun n => (hγc n I).2.trans (hCn n)
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    simp only [hg]
    have e1 : ∀ I, (∑' n, coeff I (γ n)) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I = ∑' n, coeff I (γ n) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I :=
      fun I => (tsum_mul_right).symm
    simp only [e1]
    have e2 : ∀ n, f n = ∑' I, coeff I (γ n) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I := fun n => by rw [← hγe n, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    simp only [e2]
    have hFs' : Summable (Function.uncurry fun (n : ℕ) (I : Fin m →₀ ℕ) => coeff I (γ n) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I) :=
      hFs
    exact hFs'.tsum_comm

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma exists_eq_sum_mul_of_contracting_approx (hw : ∀ i, ‖w i‖ ≤ 1) (hK : IsClosed (K' : Set E)) {s : ℕ} (b : Fin s → E)
    (Mp : E → Prop) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hstep : ∀ x, Mp x → ∃ β : Fin s → E, (∀ i, MemTateAlgebra K' w ‖x‖ (β i)) ∧
      Mp (x - ∑ i, β i * b i) ∧ ‖x - ∑ i, β i * b i‖ ≤ ρ * ‖x‖)
    (y : E) (hy : Mp y) : ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i := by
  classical
  choose β hβ hM hn using hstep
  let seq : ℕ → {x // Mp x} := fun n => Nat.rec ⟨y, hy⟩
    (fun _ x => ⟨x.1 - ∑ i, β x.1 x.2 i * b i, hM x.1 x.2⟩) n
  have hs0 : seq 0 = ⟨y, hy⟩ := rfl
  have hsS : ∀ n, (seq (n + 1)).1 = (seq n).1 - ∑ i, β (seq n).1 (seq n).2 i * b i := fun n => rfl
  have hnorm : ∀ n, ‖(seq n).1‖ ≤ ‖y‖ * ρ ^ n := by
    intro n; induction n with
    | zero => simp [hs0]
    | succ n ih =>
      rw [hsS, pow_succ]
      calc _ ≤ ρ * ‖(seq n).1‖ := hn _ _
        _ ≤ ρ * (‖y‖ * ρ ^ n) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ‖y‖ * (ρ ^ n * ρ) := by ring
  let B : ℕ → Fin s → E := fun n i => β (seq n).1 (seq n).2 i
  have hB : ∀ n i, MemTateAlgebra K' w (‖y‖ * ρ ^ n) (B n i) := fun n i => memTateAlgebra_mono (hβ _ _ i) (hnorm n)
  have hsum := fun i => summable_and_memTateAlgebra_tsum hw hK (norm_nonneg y) hρ0 hρ (fun n => hB n i)
  refine ⟨fun i => ∑' n, B n i, fun i => (hsum i).2, ?_⟩
  have hH : HasSum (fun n => ∑ i, B n i * b i) (∑ i, (∑' n, B n i) * b i) :=
    hasSum_sum fun i _ => ((hsum i).1.hasSum).mul_right (b i)
  have htel : ∀ N, ∑ n ∈ Finset.range N, ∑ i, B n i * b i = y - (seq N).1 := by
    intro N; induction N with
    | zero => simp [hs0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hsS]; ring
  have hlim : Tendsto (fun N => (seq N).1) atTop (𝓝 0) := by
    apply squeeze_zero_norm hnorm
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul ‖y‖
  have h1 := hH.tendsto_sum_nat
  simp only [htel] at h1
  have h2 : Tendsto (fun N => y - (seq N).1) atTop (𝓝 (y - 0)) := tendsto_const_nhds.sub hlim
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h2 h1

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end ContractingApproximation

section TateModule

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

def MemTateAlgebra (K' : Subfield E) (w : Fin m → E) (y : E) : Prop := ∃ ρ, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w ρ y

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma memTateAlgebra_add {y y' : E} (h : MemTateAlgebra K' w y) (h' : MemTateAlgebra K' w y') : MemTateAlgebra K' w (y + y') := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨ρ', h'⟩ := h'
  exact ⟨_, memTateAlgebra_add_max hw h h'⟩

lemma memTateAlgebra_mul {y y' : E} (h : MemTateAlgebra K' w y) (h' : MemTateAlgebra K' w y') : MemTateAlgebra K' w (y * y') := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨ρ', h'⟩ := h'
  exact ⟨_, memTateAlgebra_mul_radius hw h h'⟩

lemma memTateAlgebra_neg {y : E} (h : MemTateAlgebra K' w y) : MemTateAlgebra K' w (-y) := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨_, memTateAlgebra_neg_radius hw h⟩

lemma memTateAlgebra_sub {y y' : E} (h : MemTateAlgebra K' w y) (h' : MemTateAlgebra K' w y') : MemTateAlgebra K' w (y - y') := by
  rw [sub_eq_add_neg]
  exact memTateAlgebra_add hw h (memTateAlgebra_neg hw h')

omit hw in
lemma memTateAlgebra_of_mem {c : E} (hc : c ∈ K') : MemTateAlgebra K' w c := ⟨_, memTateAlgebra_norm_of_mem hc⟩

omit hw in
lemma memTateAlgebra_zero : MemTateAlgebra K' w 0 := memTateAlgebra_of_mem K'.zero_mem

omit hw in
lemma memTateAlgebra_one : MemTateAlgebra K' w 1 := memTateAlgebra_of_mem K'.one_mem

lemma memTateAlgebra_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, MemTateAlgebra K' w (f i)) :
    MemTateAlgebra K' w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (memTateAlgebra_zero : MemTateAlgebra K' w 0)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact memTateAlgebra_add hw (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def tateSubring : Subring E where
  carrier := {y | MemTateAlgebra K' w y}
  mul_mem' := fun h h' => memTateAlgebra_mul hw h h'
  one_mem' := memTateAlgebra_one
  add_mem' := fun h h' => memTateAlgebra_add hw h h'
  zero_mem' := memTateAlgebra_zero
  neg_mem' := fun h => memTateAlgebra_neg hw h

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E} {s : ℕ} (b : Fin s → E) (y : E)

def MemTateModule (K' : Subfield E) (w : Fin m → E) (x : E) : Prop :=
  ∃ (cb : Fin s → E) (c0 : E), (∀ k, MemTateAlgebra K' w (cb k)) ∧ MemTateAlgebra K' w c0 ∧ x = ∑ k, cb k * b k + c0 * y

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma memTateModule_add {x x' : E} (h : MemTateModule b y K' w x) (h' : MemTateModule b y K' w x') : MemTateModule b y K' w (x + x') := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  obtain ⟨cb', c0', hcb', hc0', rfl⟩ := h'
  refine ⟨cb + cb', c0 + c0', fun k => memTateAlgebra_add hw (hcb k) (hcb' k), memTateAlgebra_add hw hc0 hc0', ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma memTateModule_mul_left {a x : E} (ha : MemTateAlgebra K' w a) (h : MemTateModule b y K' w x) : MemTateModule b y K' w (a * x) := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  refine ⟨fun k => a * cb k, a * c0, fun k => memTateAlgebra_mul hw ha (hcb k), memTateAlgebra_mul hw ha hc0, ?_⟩
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

omit hw in
lemma memTateModule_zero : MemTateModule b y K' w 0 :=
  ⟨0, 0, fun _ => memTateAlgebra_zero, memTateAlgebra_zero, by simp⟩

lemma memTateModule_sum {ι : Type*} (t : Finset ι) (f : ι → E) (h : ∀ i ∈ t, MemTateModule b y K' w (f i)) :
    MemTateModule b y K' w (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using memTateModule_zero b y (K' := K') (w := w)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact memTateModule_add b y hw (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma memTateModule_sub_sum_mul {x : E} (h : MemTateModule b y K' w x) (β : Fin s → E) (hβ : ∀ i, MemTateAlgebra K' w (β i)) :
    MemTateModule b y K' w (x - ∑ i, β i * b i) := by
  obtain ⟨cb, c0, hcb, hc0, rfl⟩ := h
  refine ⟨fun k => cb k - β k, c0, fun k => memTateAlgebra_sub hw (hcb k) (hβ k), hc0, ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

omit hw in
lemma memTateModule_self : MemTateModule b y K' w y := ⟨0, 1, fun _ => memTateAlgebra_zero, memTateAlgebra_one, by simp⟩

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E} {s : ℕ} {b : Fin s → E} {A : Subring E}

lemma exists_approx_of_reduction (hw : ∀ i, ‖w i‖ ≤ 1) (hfull : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
    (hKA : K'.toSubring ≤ A)
    (hred : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ c : Fin s → E, (∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w 1 (c i)) ∧ ‖y - ∑ i, c i * b i‖ < 1)
    {x : E} (hx : x ∈ A) : ∃ (β : Fin s → E) (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w ‖x‖ (β i)) ∧ ‖x - ∑ i, β i * b i‖ ≤ ρ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, 0, le_rfl, one_pos, fun i => by simpa using memTateAlgebra_zero_of_nonneg le_rfl, by simp⟩
  obtain ⟨l, hlK, hl⟩ := hfull ‖x‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hl0 : l ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    exact (inv_pos.2 hxn).ne' hl.symm
  have hlxA : l * x ∈ A := A.mul_mem (hKA hlK) hx
  have hlx : ‖l * x‖ = 1 := by rw [norm_mul, hl, inv_mul_cancel₀ hxn.ne']
  obtain ⟨c, hc, hlt⟩ := hred _ hlxA hlx.le
  have hli : ‖l⁻¹‖ = ‖x‖ := by rw [norm_inv, hl, inv_inv]
  refine ⟨fun i => l⁻¹ * c i, ‖l * x - ∑ i, c i * b i‖, norm_nonneg _, hlt, fun i => ?_, ?_⟩
  · have := memTateAlgebra_const_mul hw (K'.inv_mem hlK) (hc i)
    rwa [mul_one, hli] at this
  · have : x - ∑ i, l⁻¹ * c i * b i = l⁻¹ * (l * x - ∑ i, c i * b i) := by
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
      simp only [mul_assoc]
    rw [this, norm_mul, hli, mul_comm]

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end TateModule

end TateModule

section SubtypeSeries

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mul_norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (a : ι → E) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, c * ‖a i‖ ≤ B) : c * ‖∑ i ∈ s, a i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    calc c * ‖a b + ∑ i ∈ s, a i‖ ≤ c * max ‖a b‖ ‖∑ i ∈ s, a i‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hc
      _ = max (c * ‖a b‖) (c * ‖∑ i ∈ s, a i‖) := mul_max_of_nonneg _ _ hc
      _ ≤ B := max_le (h b (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

noncomputable abbrev mapSubtypeSeries (K' : Subfield E) (m : ℕ) :
    MvPowerSeries (Fin m) K' →+* MvPowerSeries (Fin m) E := MvPowerSeries.map K'.subtype

lemma isRestricted_mapSubtypeSeries {c : MvPowerSeries (Fin m) K'} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) : Desingularization.NonarchimedeanAnalysis.IsRestricted (mapSubtypeSeries K' m c) :=
  fun δ hδ => hc δ hδ

lemma memTateAlgebra_evalTsum_mapSubtypeSeries {c : MvPowerSeries (Fin m) K'} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w (Desingularization.NonarchimedeanAnalysis.supNorm c) (Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m c)) :=
  ⟨mapSubtypeSeries K' m c, isRestricted_mapSubtypeSeries hc, fun I => ⟨(coeff I c).2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hc) I⟩, rfl⟩

lemma evalTsum_mapSubtypeSeries_sum (hw : ∀ i, ‖w i‖ ≤ 1) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin m) K') (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (∑ i ∈ s, f i)) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, map_add,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hw (isRestricted_mapSubtypeSeries (h b (Finset.mem_insert_self _ _)))
        (isRestricted_mapSubtypeSeries (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

def seriesOfCoeffMem (c : MvPowerSeries (Fin m) E) (hc : ∀ I, coeff I c ∈ K') : MvPowerSeries (Fin m) K' :=
  fun I => ⟨coeff I c, hc I⟩

lemma mapSubtypeSeries_seriesOfCoeffMem (c : MvPowerSeries (Fin m) E) (hc : ∀ I, coeff I c ∈ K') :
    mapSubtypeSeries K' m (seriesOfCoeffMem c hc) = c := by
  ext I; rfl

lemma isRestricted_seriesOfCoeffMem {c : MvPowerSeries (Fin m) E} (hc : ∀ I, coeff I c ∈ K') (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (seriesOfCoeffMem c hc) := fun δ hδ => hr δ hδ

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end SubtypeSeries

section NormOneTateRepresentation

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' Kc : Subfield E}
  {A : Subring E} {m d s : ℕ} {w : Fin m → E} {e : Fin d → E} {b : Fin s → E}

theorem exists_memTateAlgebra_repr_of_norm_one_mul (hT : TateSubmoduleNormedGenerators.{u}) (hK : IsClosed (K' : Set E))
    (hfull : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) (hG : IsGaussVariables K' w)
    (hTKc : ∀ z, MemTateAlgebra K' w z → z ∈ Kc) (hTA : ∀ z, MemTateAlgebra K' w z → z ∈ A) (hKA : K'.toSubring ≤ A)
    (he : ∀ i, ‖e i‖ ≤ 1)
    (horth : ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖)
    (hb : ∀ i, b i ∈ A)
    (hred : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ c : Fin s → E, (∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w 1 (c i)) ∧ ‖y - ∑ i, c i * b i‖ < 1)
    {y : E} (hy : y ∈ A) {r : E} (hr1 : ‖r‖ = 1)
    (hcb : ∀ k, ∃ τ : Fin d → E, (∀ i, MemTateAlgebra K' w (τ i)) ∧ r * b k = ∑ i, τ i * e i)
    (hcy : ∃ τ : Fin d → E, (∀ i, MemTateAlgebra K' w (τ i)) ∧ r * y = ∑ i, τ i * e i) :
    ∃ c : Fin s → E, (∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i := by
  classical
  have hw : ∀ i, ‖w i‖ ≤ 1 := hG.1
  have : CompleteSpace K' := hK.completeSpace_coe
  have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr1; exact zero_ne_one hr1
  have hMA : ∀ x, MemTateModule b y K' w x → x ∈ A := by
    rintro x ⟨cb, c0, hcb', hc0, rfl⟩
    exact A.add_mem (A.sum_mem fun k _ => A.mul_mem (hTA _ (hcb' k)) (hb k)) (A.mul_mem (hTA _ hc0) hy)
  choose τb hτb hτbe using hcb
  obtain ⟨τy, hτy, hτye⟩ := hcy
  have hcoord : ∀ x, MemTateModule b y K' w x →
      ∃ ξ : Fin d → E, (∀ i, MemTateAlgebra K' w (ξ i)) ∧ r * x = ∑ i, ξ i * e i := by
    rintro x ⟨cb, c0, hcb', hc0, rfl⟩
    refine ⟨fun i => ∑ k, cb k * τb k i + c0 * τy i, fun i => memTateAlgebra_add hw
      (memTateAlgebra_sum hw _ _ fun k _ => memTateAlgebra_mul hw (hcb' k) (hτb k i)) (memTateAlgebra_mul hw hc0 (hτy i)), ?_⟩
    rw [mul_add, Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, hτbe k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [mul_left_comm, hτye, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hnx : ∀ x (ξ : Fin d → E), (∀ i, MemTateAlgebra K' w (ξ i)) → r * x = ∑ i, ξ i * e i →
      ∀ i, ‖ξ i‖ ≤ ‖x‖ := by
    intro x ξ hξ hx i
    have := horth ξ (fun i => hTKc _ (hξ i)) i
    rwa [← hx, norm_mul, hr1, one_mul] at this
  let Mset : Set (Fin d → MvPowerSeries (Fin m) K') :=
    {X | (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (X i)) ∧ ∃ x, MemTateModule b y K' w x ∧ r * x = ∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (X i)) * e i}
  have h0 : (0 : Fin d → MvPowerSeries (Fin m) K') ∈ Mset :=
    ⟨fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, 0, memTateModule_zero b y, by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]⟩
  have hadd : ∀ X ∈ Mset, ∀ X' ∈ Mset, X + X' ∈ Mset := by
    rintro X ⟨hXr, x, hx, hxe⟩ X' ⟨hX'r, x', hx', hx'e⟩
    refine ⟨fun i => isRestricted_add (hXr i) (hX'r i), x + x', memTateModule_add b y hw hx hx', ?_⟩
    simp only [Pi.add_apply, map_add]
    rw [mul_add, hxe, hx'e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hw (isRestricted_mapSubtypeSeries (hXr i)) (isRestricted_mapSubtypeSeries (hX'r i)), add_mul]
  have hsmul : ∀ c : MvPowerSeries (Fin m) K', Desingularization.NonarchimedeanAnalysis.IsRestricted c → ∀ X ∈ Mset, c • X ∈ Mset := by
    rintro c hc X ⟨hXr, x, hx, hxe⟩
    refine ⟨fun i => isRestricted_mul hc (hXr i), Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m c) * x,
      memTateModule_mul_left b y hw ⟨_, memTateAlgebra_evalTsum_mapSubtypeSeries hc⟩ hx, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [mul_left_comm, hxe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hw (isRestricted_mapSubtypeSeries hc) (isRestricted_mapSubtypeSeries (hXr i)), mul_assoc]
  obtain ⟨t, g, hgM, hdec⟩ := hT K' m d Mset (fun X hX => hX.1) h0 hadd hsmul
  choose xl hxlM hxle using fun l => (hgM l).2
  have hmarg := fun l => exists_approx_of_reduction hw hfull hKA hred (hMA _ (hxlM l))
  choose β ρl hρ0 hρ1 hβ hβn using hmarg
  obtain ⟨ε, hε0, hε1, hεl⟩ := exists_uniform_bound_lt_one_fin ρl hρ1
  have hxl_norm : ∀ l, ‖xl l‖ = ‖∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (g l i)) * e i‖ := fun l => by
    rw [← hxle l, norm_mul, hr1, one_mul]
  refine exists_eq_sum_mul_of_contracting_approx hw hK b (MemTateModule b y K' w) hε0 hε1 ?_ y (memTateModule_self b y)
  intro x hx
  obtain ⟨ξ, hξ, hxe⟩ := hcoord x hx
  have hξn := hnx x ξ hξ hxe
  have hself : ∀ i, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w ‖ξ i‖ (ξ i) := fun i => memTateAlgebra_norm_self hG (hξ i).choose_spec
  choose X' hX'r hX'c hX'e using hself
  let X : Fin d → MvPowerSeries (Fin m) K' := fun i => seriesOfCoeffMem (X' i) (fun I => (hX'c i I).1)
  have hXl : ∀ i, mapSubtypeSeries K' m (X i) = X' i := fun i => mapSubtypeSeries_seriesOfCoeffMem _ _
  have hξX : ∀ i, ξ i = Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (X i)) := fun i => by rw [hXl, hX'e]
  have hXM : X ∈ Mset := ⟨fun i => isRestricted_seriesOfCoeffMem _ (hX'r i), x, hx, by simp only [← hξX]; exact hxe⟩
  obtain ⟨C, hCr, hXeq, hCn⟩ := hdec X hXM
  have hXsup : (⨆ i', Desingularization.NonarchimedeanAnalysis.supNorm (X i')) ≤ ‖x‖ :=
    Real.iSup_le (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => (hX'c i I).2.trans (hξn i)) (norm_nonneg _)
  let γ : Fin t → E := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (C l))
  have hγ : ∀ l, Desingularization.LogResolution.DeckTransformations.MemTateAlgebra K' w (Desingularization.NonarchimedeanAnalysis.supNorm (C l)) (γ l) := fun l => memTateAlgebra_evalTsum_mapSubtypeSeries (hCr l)
  have hbd : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm (C l) * ‖xl l‖ ≤ ‖x‖ := fun l => by
    rw [hxl_norm l]
    refine mul_norm_sum_le_of_forall_le _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    calc Desingularization.NonarchimedeanAnalysis.supNorm (C l) * (‖Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (g l i))‖ * ‖e i‖) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (C l) * Desingularization.NonarchimedeanAnalysis.supNorm (g l i) := by
          apply mul_le_mul_of_nonneg_left _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
          exact (mul_le_of_le_one_right (norm_nonneg _) (he i)).trans
            (norm_le_of_memTateAlgebra hw (memTateAlgebra_evalTsum_mapSubtypeSeries ((hgM l).1 i)))
      _ ≤ _ := (hCn l i).trans hXsup
  have hXi : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (X i)) = ∑ l, γ l * Desingularization.NonarchimedeanAnalysis.evalTsum w (mapSubtypeSeries K' m (g l i)) := fun i => by
    have h1 := congrFun hXeq i
    rw [h1, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [evalTsum_mapSubtypeSeries_sum hw _ _ (fun l _ => isRestricted_mul (hCr l) ((hgM l).1 i))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hw (isRestricted_mapSubtypeSeries (hCr l)) (isRestricted_mapSubtypeSeries ((hgM l).1 i))]
  have hid : x = ∑ l, γ l * xl l := by
    apply mul_left_cancel₀ hr0
    rw [hxe, Finset.mul_sum]
    simp only [hξX, hXi, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, hxle l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrew : x - ∑ i, (∑ l, γ l * β l i) * b i = ∑ l, γ l * (xl l - ∑ i, β l i * b i) := by
    conv_lhs => rw [hid]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    exact Finset.sum_comm
  refine ⟨fun i => ∑ l, γ l * β l i, fun i => ?_, ?_, ?_⟩
  · exact memTateAlgebra_sum_radius hw _ (norm_nonneg _) _ fun l _ => memTateAlgebra_mono (memTateAlgebra_mul_radius hw (hγ l) (hβ l i)) (hbd l)
  · rw [hrew]
    exact memTateModule_sum b y hw _ _ fun l _ => memTateModule_mul_left b y hw ⟨_, hγ l⟩
      (memTateModule_sub_sum_mul b y hw (hxlM l) (β l) fun i => ⟨_, hβ l i⟩)
  · rw [hrew]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    calc ‖γ l‖ * ‖xl l - ∑ i, β l i * b i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (C l) * (ρl l * ‖xl l‖) :=
          mul_le_mul (norm_le_of_memTateAlgebra hw (hγ l)) (hβn l) (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ = ρl l * (Desingularization.NonarchimedeanAnalysis.supNorm (C l) * ‖xl l‖) := by ring
      _ ≤ ε * ‖x‖ := mul_le_mul (hεl l) (hbd l) (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_nonneg _)) hε0

end

end Desingularization.LogResolution.DeckTransformations.TateSubring

end NormOneTateRepresentation
