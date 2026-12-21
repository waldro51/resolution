module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraMembership

@[expose] public section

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
