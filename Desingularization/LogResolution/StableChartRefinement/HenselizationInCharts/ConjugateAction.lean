module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IsometricAutomorphisms
public import Desingularization.CompleteValuedFields.EvalTsum

@[expose] public section

section ConvergentSeries

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
theorem summable_of_tendsto_zero [CompleteSpace Ω] {u : ℕ → Ω} (h : Tendsto u atTop (𝓝 0)) : Summable u := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop]

theorem norm_tsum_lt_of_tendsto_zero {u : ℕ → Ω} {r : ℝ} (hr : 0 < r) (h : Tendsto u atTop (𝓝 0)) (hu : ∀ e, ‖u e‖ < r) :
    ‖∑' e, u e‖ < r := by
  have h2 : ∀ᶠ e in atTop, ‖u e‖ < r / 2 := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 h).eventually (gt_mem_nhds (half_pos hr))
    exact this
  obtain ⟨E, hE⟩ := eventually_atTop.1 h2
  set M : ℝ≥0 := (Finset.range E).sup (fun e => ‖u e‖₊) with hM
  have hMr : (M : ℝ) < r := by
    have hr' : (⊥ : ℝ≥0) < ⟨r, hr.le⟩ := by
      change (0 : ℝ≥0) < ⟨r, hr.le⟩; exact_mod_cast hr
    have : M < ⟨r, hr.le⟩ := (Finset.sup_lt_iff hr').2 fun e _ => by
      change (‖u e‖₊ : ℝ) < r; exact hu e
    exact_mod_cast this
  have hb : ∀ e, ‖u e‖ ≤ max (M : ℝ) (r / 2) := by
    intro e
    by_cases he : e < E
    · refine le_max_of_le_left ?_
      have : ‖u e‖₊ ≤ M := Finset.le_sup (f := fun e => ‖u e‖₊) (Finset.mem_range.2 he)
      exact_mod_cast this
    · exact le_max_of_le_right (hE e (not_lt.1 he)).le
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (le_max_of_le_right (by positivity)) hb) ?_
  exact max_lt hMr (half_lt_self hr)

theorem norm_tsum_le_of_forall_norm_le {u : ℕ → Ω} {r : ℝ} (hr : 0 ≤ r) (hu : ∀ e, ‖u e‖ ≤ r) : ‖∑' e, u e‖ ≤ r :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hr hu
end

variable {L : IntermediateField k Ω}

noncomputable def seriesTerm (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) (e : ℕ) : Ω :=
  P (PowerSeries.coeff e (A.τ f)) * x ^ e

noncomputable def series (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) : Ω := ∑' e, seriesTerm A P x f e

def TermsTendstoZero (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) : Prop := Tendsto (seriesTerm A P x f) atTop (𝓝 0)

variable (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω)

theorem seriesTerm_add (f g : L) (e : ℕ) : seriesTerm A P x (f + g) e = seriesTerm A P x f e + seriesTerm A P x g e := by
  simp only [seriesTerm, map_add, add_mul]

theorem seriesTerm_mul (f g : L) (n : ℕ) :
    seriesTerm A P x (f * g) n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, seriesTerm A P x f kl.1 * seriesTerm A P x g kl.2 := by
  simp only [seriesTerm, map_mul, PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; ring

theorem seriesTerm_algebraMap (c : k) (e : ℕ) :
    seriesTerm A P x (algebraMap k L c) e = if e = 0 then algebraMap k Ω c else 0 := by
  simp only [seriesTerm, AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

variable [CompleteSpace Ω]

theorem series_add {f g : L} (hf : TermsTendstoZero A P x f) (hg : TermsTendstoZero A P x g) : series A P x (f + g) = series A P x f + series A P x g := by
  simp only [series, seriesTerm_add]
  exact (summable_of_tendsto_zero hf).tsum_add (summable_of_tendsto_zero hg)

theorem termsTendstoZero_mul {f g : L} (hf : TermsTendstoZero A P x f) (hg : TermsTendstoZero A P x g) : TermsTendstoZero A P x (f * g) ∧
    series A P x (f * g) = series A P x f * series A P x g := by
  have sf := summable_of_tendsto_zero hf
  have sg := summable_of_tendsto_zero hg
  have sfg := sf.mul_of_nonarchimedean sg
  have sa := summable_sum_mul_antidiagonal_of_summable_mul sfg
  have e1 : seriesTerm A P x (f * g) = fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, seriesTerm A P x f kl.1 * seriesTerm A P x g kl.2 :=
    funext (seriesTerm_mul A P x f g)
  refine ⟨?_, ?_⟩
  · unfold TermsTendstoZero; rw [e1]; exact sa.tendsto_atTop_zero
  · unfold series; rw [e1]; exact (sf.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg sfg).symm

theorem termsTendstoZero_algebraMap (c : k) : TermsTendstoZero A P x (algebraMap k L c) ∧ series A P x (algebraMap k L c) = algebraMap k Ω c := by
  have e1 : seriesTerm A P x (algebraMap k L c) = fun e => if e = 0 then algebraMap k Ω c else 0 :=
    funext (seriesTerm_algebraMap A P x c)
  refine ⟨?_, ?_⟩
  · unfold TermsTendstoZero; rw [e1]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun e he => ?_
    rw [if_neg (by omega)]
  · unfold series; rw [e1, tsum_ite_eq]

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ConvergentSeries

section RadiusHypotheses

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

structure RadiusHypotheses (A : PowerSeriesFlow L) (z' : L) : Prop where
  invariant_at_radius : A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊
  nt : ¬ A.IsTightAt ‖(z' : Ω)‖₊
  nul : ∀ f : L, (f : Ω) ∈ A.Sg → Tendsto (fun e => ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e) atTop (𝓝 0)

theorem norm_apply_eq_of_preservesValuation {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (f : L) : ‖P f‖ = ‖(f : Ω)‖ := by
  have h : ‖P f‖₊ = ‖(f : Ω)‖₊ := hP f
  exact congrArg (fun r : ℝ≥0 => (r : ℝ)) h

variable {A : PowerSeriesFlow L} {z' : L}

theorem norm_coeff_mul_norm_pow_le (H : RadiusHypotheses A z') (f : L) (e : ℕ) : ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e ≤ ‖(f : Ω)‖ := by
  have := H.invariant_at_radius f e
  exact_mod_cast this

theorem norm_coeff_mul_norm_pow_lt (H : RadiusHypotheses A z') (f : L) (hf : (f : Ω) ≠ 0) (e : ℕ) (he : 0 < e) :
    ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e < ‖(f : Ω)‖ := by
  refine lt_of_le_of_ne (norm_coeff_mul_norm_pow_le H f e) fun heq => H.nt ⟨f, e, he, hf, ?_⟩
  apply NNReal.eq; push_cast; exact heq

theorem coeff_eq_coeff_toPowerSeries (f : L) (e : ℕ) : A.coeff e f = ((PowerSeries.coeff e (A.τ f) : L) : Ω) := rfl

theorem norm_seriesTerm_le {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖) (f : L) (e : ℕ) :
    ‖seriesTerm A P x f e‖ ≤ ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e := by
  rw [seriesTerm, norm_mul, norm_pow, norm_apply_eq_of_preservesValuation hP, ← coeff_eq_coeff_toPowerSeries]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx e) (norm_nonneg _)

theorem termsTendstoZero_of_mem_axisRing (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf : (f : Ω) ∈ A.Sg) : TermsTendstoZero A P x f := by
  unfold TermsTendstoZero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_seriesTerm_le hP hx f) (H.nul f hf)

theorem seriesTerm_zero (P : L →ₐ[k] Ω) (x : Ω) (f : L) : seriesTerm A P x f 0 = P f := by
  rw [seriesTerm, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

variable [CompleteSpace Ω]

theorem norm_series_sub_lt_norm (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hn : TermsTendstoZero A P x f) (hf : (f : Ω) ≠ 0) : ‖series A P x f - P f‖ < ‖(f : Ω)‖ := by
  have hs := summable_of_tendsto_zero hn
  rw [series, hs.tsum_eq_zero_add, seriesTerm_zero, add_sub_cancel_left]
  refine norm_tsum_lt_of_tendsto_zero (norm_pos_iff.2 hf) (hn.comp (tendsto_add_atTop_nat 1)) fun e => ?_
  exact lt_of_le_of_lt (norm_seriesTerm_le hP hx f (e + 1)) (norm_coeff_mul_norm_pow_lt H f hf (e + 1) (Nat.succ_pos e))

theorem series_ne_zero (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hn : TermsTendstoZero A P x f) (hf : (f : Ω) ≠ 0) : series A P x f ≠ 0 := by
  intro h0
  have := norm_series_sub_lt_norm H hP hx hn hf
  rw [h0, zero_sub, norm_neg, norm_apply_eq_of_preservesValuation hP] at this
  exact lt_irrefl _ this

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end RadiusHypotheses

section FlowSubalgebra

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [norm_neg, ← sub_eq_add_neg] at this

theorem norm_eq_of_norm_sub_lt {b b' : Ω} (h : ‖b' - b‖ < ‖b‖) : ‖b'‖ = ‖b‖ := by
  have h1 : ‖b'‖ ≤ max ‖b' - b‖ ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (b' - b) b
    rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖b' - b‖ ‖b'‖ := by
    have := IsUltrametricDist.norm_add_le_max (-(b' - b)) b'
    rwa [norm_neg, neg_sub, sub_add_cancel] at this
  rcases le_total ‖b' - b‖ ‖b‖ with hle | hle
  · rw [max_eq_right hle] at h1
    rcases le_total ‖b' - b‖ ‖b'‖ with hle' | hle'
    · rw [max_eq_right hle'] at h2
      exact le_antisymm h1 h2
    · rw [max_eq_left hle'] at h2
      linarith
  · linarith

theorem norm_div_sub_div_lt {a a' b b' : Ω} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : ‖a' - a‖ < ‖a‖) (hb' : ‖b' - b‖ < ‖b‖) :
    ‖a' / b' - a / b‖ < ‖a / b‖ := by
  have nb := norm_eq_of_norm_sub_lt hb'
  have hb'0 : b' ≠ 0 := by
    intro h
    rw [h, norm_zero] at nb
    exact hb (norm_eq_zero.1 nb.symm)
  have e : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b * b') := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, nb, norm_div]
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnum : ‖(a' - a) * b - a * (b' - b)‖ < ‖a‖ * ‖b‖ := by
    refine lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_mul_of_pos_right ha' hbpos
    · rw [norm_mul]
      exact mul_lt_mul_of_pos_left hb' hapos
  rw [div_lt_div_iff₀ (mul_pos hbpos hbpos) hbpos]
  calc ‖(a' - a) * b - a * (b' - b)‖ * ‖b‖ < ‖a‖ * ‖b‖ * ‖b‖ :=
        mul_lt_mul_of_pos_right hnum hbpos
    _ = ‖a‖ * (‖b‖ * ‖b‖) := by ring

def MemFlowSubalgebra (A : PowerSeriesFlow L) (f : L) : Prop := (f : Ω) ∈ A.Sg

theorem exists_memCenter_eq_div (A : PowerSeriesFlow L) (f : L) : ∃ p q : L, MemFlowSubalgebra A p ∧ MemFlowSubalgebra A q ∧ q ≠ 0 ∧ f = p / q := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 (f : Ω)).1 f.2
  have hBL : ∀ y ∈ B, y ∈ L := fun y hy =>
    (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, (div_one y).symm⟩
  have hBS : ∀ y ∈ B, y ∈ A.Sg := fun y hy => by
    have : y ∈ (A.Sg : Set Ω) := by
      rw [hS]
      exact ⟨y, hy, 1, one_mem _, map_one _, (div_one y).symm⟩
    exact this
  by_cases h0 : h = 0
  · refine ⟨0, 1, ?_, ?_, one_ne_zero, ?_⟩
    · show ((0 : L) : Ω) ∈ A.Sg
      rw [ZeroMemClass.coe_zero]
      exact zero_mem _
    · show ((1 : L) : Ω) ∈ A.Sg
      rw [OneMemClass.coe_one]
      exact one_mem _
    · apply Subtype.ext
      rw [hf, h0, div_zero]
      simp
  · refine ⟨⟨g, hBL g hg⟩, ⟨h, hBL h hh⟩, hBS g hg, hBS h hh,
      fun e => h0 (congrArg Subtype.val e), ?_⟩
    apply Subtype.ext
    rw [hf]
    simp

theorem memCenter_mul {A : PowerSeriesFlow L} {p q : L} (hp : MemFlowSubalgebra A p) (hq : MemFlowSubalgebra A q) : MemFlowSubalgebra A (p * q) := by
  unfold MemFlowSubalgebra at *
  rw [MulMemClass.coe_mul]
  exact mul_mem hp hq

theorem memCenter_add {A : PowerSeriesFlow L} {p q : L} (hp : MemFlowSubalgebra A p) (hq : MemFlowSubalgebra A q) : MemFlowSubalgebra A (p + q) := by
  unfold MemFlowSubalgebra at *
  rw [AddMemClass.coe_add]
  exact add_mem hp hq

theorem memCenter_algebraMap (A : PowerSeriesFlow L) (c : k) : MemFlowSubalgebra A (algebraMap k L c) := by
  unfold MemFlowSubalgebra
  rw [IntermediateField.coe_algebraMap_apply]
  exact Subalgebra.algebraMap_mem _ c

noncomputable def reprNum (A : PowerSeriesFlow L) (f : L) : L := (exists_memCenter_eq_div A f).choose
noncomputable def reprDen (A : PowerSeriesFlow L) (f : L) : L := (exists_memCenter_eq_div A f).choose_spec.choose
theorem memCenter_reprNum_and_reprDen (A : PowerSeriesFlow L) (f : L) :
    MemFlowSubalgebra A (reprNum A f) ∧ MemFlowSubalgebra A (reprDen A f) ∧ reprDen A f ≠ 0 ∧ f = reprNum A f / reprDen A f :=
  (exists_memCenter_eq_div A f).choose_spec.choose_spec

noncomputable def extensionFun (A : PowerSeriesFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) : Ω :=
  series A P x (reprNum A f) / series A P x (reprDen A f)

variable {A : PowerSeriesFlow L} {z' : L} [CompleteSpace Ω]

theorem coe_ne_zero {f : L} (h : f ≠ 0) : (f : Ω) ≠ 0 := fun h0 => h (Subtype.ext h0)

theorem extensionFun_eq_series_div (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f p q : L} (hp : MemFlowSubalgebra A p) (hq : MemFlowSubalgebra A q) (hq0 : q ≠ 0) (hf : f = p / q) :
    extensionFun A P x f = series A P x p / series A P x q := by
  obtain ⟨hp', hq', hq0', hf'⟩ := memCenter_reprNum_and_reprDen A f
  set p' := reprNum A f
  set q' := reprDen A f
  have e1 : p * q' = p' * q := by
    rw [hf] at hf'
    field_simp at hf'
    linear_combination hf'
  have m1 := (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2
  have m2 := (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp') (termsTendstoZero_of_mem_axisRing H hP hx hq)).2
  have n1 := series_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)
  have n2 := series_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq') (coe_ne_zero hq0')
  unfold extensionFun
  rw [div_eq_div_iff n2 n1, ← m2, ← m1, e1]

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end FlowSubalgebra

section ExtensionAlgHom

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {z' : L} [CompleteSpace Ω]

theorem series_one (P : L →ₐ[k] Ω) (x : Ω) : series A P x 1 = 1 := by
  have h := (termsTendstoZero_algebraMap A P x 1).2
  rwa [map_one, map_one] at h

theorem series_zero (P : L →ₐ[k] Ω) (x : Ω) : series A P x 0 = 0 := by
  have h := (termsTendstoZero_algebraMap A P x 0).2
  rwa [map_zero, map_zero] at h

theorem memCenter_one (A : PowerSeriesFlow L) : MemFlowSubalgebra A 1 := by
  have h := memCenter_algebraMap A 1
  rwa [map_one] at h

theorem memCenter_zero (A : PowerSeriesFlow L) : MemFlowSubalgebra A 0 := by
  have h := memCenter_algebraMap A 0
  rwa [map_zero] at h

noncomputable def extensionAlgHom (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω)
    (hx : ‖x‖ ≤ ‖(z' : Ω)‖) : L →ₐ[k] Ω where
  toFun := extensionFun A P x
  map_one' := by
    rw [extensionFun_eq_series_div H hP hx (memCenter_one A) (memCenter_one A) one_ne_zero (div_one 1).symm, series_one, div_one]
  map_mul' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
    obtain ⟨hp', hq', hq0', hg⟩ := memCenter_reprNum_and_reprDen A g
    have e : f * g = (reprNum A f * reprNum A g) / (reprDen A f * reprDen A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    rw [extensionFun_eq_series_div H hP hx (memCenter_mul hp hp') (memCenter_mul hq hq') (mul_ne_zero hq0 hq0') e,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hp')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hq) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2]
    unfold extensionFun; rw [mul_div_mul_comm]
  map_zero' := by
    rw [extensionFun_eq_series_div H hP hx (memCenter_zero A) (memCenter_one A) one_ne_zero (zero_div 1).symm, series_zero, zero_div]
  map_add' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
    obtain ⟨hp', hq', hq0', hg⟩ := memCenter_reprNum_and_reprDen A g
    have e : f + g = (reprNum A f * reprDen A g + reprNum A g * reprDen A f) / (reprDen A f * reprDen A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    have n1 := termsTendstoZero_of_mem_axisRing H hP hx (memCenter_mul hp hq')
    have n2 := termsTendstoZero_of_mem_axisRing H hP hx (memCenter_mul hp' hq)
    rw [extensionFun_eq_series_div H hP hx (memCenter_add (memCenter_mul hp hq') (memCenter_mul hp' hq)) (memCenter_mul hq hq') (mul_ne_zero hq0 hq0') e,
      series_add A P x n1 n2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp') (termsTendstoZero_of_mem_axisRing H hP hx hq)).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hq) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2]
    have s1 := series_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)
    have s2 := series_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq') (coe_ne_zero hq0')
    unfold extensionFun; field_simp
  commutes' c := by
    rw [extensionFun_eq_series_div H hP hx (memCenter_algebraMap A c) (memCenter_one A) one_ne_zero (div_one _).symm, series_one, div_one,
      (termsTendstoZero_algebraMap A P x c).2]

theorem extensionAlgHom_apply (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    (f : L) : extensionAlgHom H P hP x hx f = extensionFun A P x f := rfl

theorem extensionAlgHom_eq_series_of_memCenter (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf : MemFlowSubalgebra A f) : extensionAlgHom H P hP x hx f = series A P x f := by
  rw [extensionAlgHom_apply, extensionFun_eq_series_div H hP hx hf (memCenter_one A) one_ne_zero (div_one f).symm, series_one, div_one]

theorem norm_extensionAlgHom_sub_lt (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf0 : f ≠ 0) : ‖extensionAlgHom H P hP x hx f - P f‖ < ‖P f‖ := by
  obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
  have hp0 : reprNum A f ≠ 0 := by
    intro h
    rw [h, zero_div] at hf
    exact hf0 hf
  have ePf : P f = P (reprNum A f) / P (reprDen A f) := by rw [← map_div₀, ← hf]
  rw [extensionAlgHom_apply, ePf]
  unfold extensionFun
  have hPp : P (reprNum A f) ≠ 0 := by
    intro h
    have h2 := norm_apply_eq_of_preservesValuation hP (reprNum A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hp0 (norm_eq_zero.1 h2.symm)
  have hPq : P (reprDen A f) ≠ 0 := by
    intro h
    have h2 := norm_apply_eq_of_preservesValuation hP (reprDen A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hq0 (norm_eq_zero.1 h2.symm)
  refine norm_div_sub_div_lt hPp hPq ?_ ?_
  · rw [norm_apply_eq_of_preservesValuation hP]; exact norm_series_sub_lt_norm H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hp) (coe_ne_zero hp0)
  · rw [norm_apply_eq_of_preservesValuation hP]; exact norm_series_sub_lt_norm H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)

theorem norm_apply_mul_le_norm {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    ‖P z' * s 0‖ ≤ ‖(z' : Ω)‖ := by
  rw [norm_mul, norm_apply_eq_of_preservesValuation hP]
  exact mul_le_of_le_one_right (norm_nonneg _) hs

open Classical in
noncomputable def specializeAt (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) : L →ₐ[k] Ω :=
  if h : PreservesValuation (normValuation Ω) P ∧ ‖s 0‖ ≤ 1 then extensionAlgHom H P h.1 (P z' * s 0) (norm_apply_mul_le_norm h.1 h.2) else P

theorem specializeAt_eq_extensionAlgHom (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    specializeAt H P s = extensionAlgHom H P hP (P z' * s 0) (norm_apply_mul_le_norm hP hs) := by
  rw [specializeAt, dif_pos ⟨hP, hs⟩]

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ExtensionAlgHom

section ConjugateAction

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {z' : L}

theorem norm_eq_one_of_isGaussPoint {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h : ‖a i‖₊ = 1 := hGa.1 i
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem radiusHypotheses_of_isTranslationAutomorphism {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricAutFixing L a} (hGa : IsGaussPoint (normValuation Ω) L.val a 1)
    (hax : IsTranslationAutomorphism A z' j Φ) (hfix : A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) : RadiusHypotheses A z' where
  invariant_at_radius := hfix
  nt := hnt
  nul f hf := by
    have h := (hax.1 f hf).summable.tendsto_atTop_zero
    have h2 := h.norm
    rw [norm_zero] at h2
    refine h2.congr fun e => ?_
    rw [norm_mul, norm_pow, norm_mul, norm_eq_one_of_isGaussPoint hGa j, mul_one]

variable [CompleteSpace Ω]

theorem eq_specializeAt_of_isConjugateAction (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricAutFixing L a}
    (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (hax : IsTranslationAutomorphism A z' j Φ) (a' : Fin N → Ω) (Q Q' : L →ₐ[k] Ω)
    (hQ : PreservesValuation (normValuation Ω) Q) (hM : Φ.IsConjugateAction true a' Q Q') : Q' = specializeAt H Q ![a' j] := by
  obtain ⟨J, hJ, hJQ, hJa, hQ'⟩ := hM
  have ha' : ‖(![a' j] : Fin 1 → Ω) 0‖ ≤ 1 := by
    rw [Matrix.cons_val_zero, ← hJa j, hJ, norm_eq_one_of_isGaussPoint hGa j]
  rw [specializeAt_eq_extensionAlgHom H hQ ha']
  have hcont : Continuous J := (AddMonoidHomClass.isometry_of_norm J hJ).continuous
  have key : ∀ p : L, MemFlowSubalgebra A p → Q' p = series A Q (Q z' * (![a' j] : Fin 1 → Ω) 0) p := by
    intro p hp
    have hs := (hax.1 p hp).map J hcont
    rw [hQ' p, if_pos rfl, ← hs.tsum_eq]
    unfold series
    congr 1; funext e
    simp only [Function.comp, seriesTerm, map_mul, map_pow, coeff_eq_coeff_toPowerSeries, hJQ, hJa, Matrix.cons_val_zero]
  ext f
  obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
  have e1 : Q' f = Q' (reprNum A f) / Q' (reprDen A f) := by rw [← map_div₀, ← hf]
  have e2 : extensionAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') f = extensionAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') (reprNum A f) /
      extensionAlgHom H Q hQ _ (norm_apply_mul_le_norm hQ ha') (reprDen A f) := by rw [← map_div₀, ← hf]
  rw [e1, e2, key _ hp, key _ hq, extensionAlgHom_eq_series_of_memCenter H Q hQ _ _ hp, extensionAlgHom_eq_series_of_memCenter H Q hQ _ _ hq]

theorem isTrivialOnGraded_of_isTranslationAutomorphism (H : RadiusHypotheses A z') {N : ℕ} {a : Fin N → Ω} {j : Fin N} {Φ : IsometricAutFixing L a}
    (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (hax : IsTranslationAutomorphism A z' j Φ) : Φ.IsTrivialOnGraded := by
  intro f hf hf0
  have hM : Φ.IsConjugateAction true a L.val ((Φ.g : Ω →ₐ[k] Ω).comp L.val) :=
    ⟨AlgEquiv.refl, fun z => rfl, fun f => rfl, fun i => rfl, fun f => by simp⟩
  have hOv : PreservesValuation (normValuation Ω) L.val := fun f => rfl
  have e := eq_specializeAt_of_isConjugateAction H hGa hax a L.val _ hOv hM
  have hs : ‖(![a j] : Fin 1 → Ω) 0‖ ≤ 1 := by rw [Matrix.cons_val_zero, norm_eq_one_of_isGaussPoint hGa j]
  have := norm_extensionAlgHom_sub_lt H L.val hOv _ (norm_apply_mul_le_norm hOv hs) (f := ⟨f, hf⟩) (fun h => hf0 (congrArg Subtype.val h))
  rw [← specializeAt_eq_extensionAlgHom H hOv hs, ← e] at this
  simpa using this

theorem hasSum_specializeAt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (specializeAt H P s f) := by
  rw [specializeAt_eq_extensionAlgHom H hP (hs 0), extensionAlgHom_eq_series_of_memCenter H P hP _ _ hf]
  exact (summable_of_tendsto_zero (termsTendstoZero_of_mem_axisRing H hP (norm_apply_mul_le_norm hP (hs 0)) hf)).hasSum

theorem norm_specializeAt_sub_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω}
    (hs : ∀ i, ‖s i‖ ≤ 1) {f : L} (hf : f ≠ 0) : ‖specializeAt H P s f - P f‖ < ‖P f‖ := by
  rw [specializeAt_eq_extensionAlgHom H hP (hs 0)]
  exact norm_extensionAlgHom_sub_lt H P hP _ _ hf

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end ConjugateAction
