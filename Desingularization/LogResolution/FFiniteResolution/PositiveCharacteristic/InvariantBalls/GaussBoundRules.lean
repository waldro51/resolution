module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BoundedOnPolydiscCompExpansion
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MultiplicativeWeight
public import Mathlib.Data.Finsupp.MonomialOrder

@[expose] public section

section BoundedRootsOfMonic

section LeadingTerm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma monomialOrder_nonempty [Finite σ] : Nonempty (MonomialOrder.{0, 0} σ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  exact ⟨MonomialOrder.lex⟩

lemma eq_and_eq_of_add_eq_of_toSyn_le (m : MonomialOrder.{0, 0} σ) {p q d e : σ →₀ ℕ} (hpq : p + q = d + e)
    (hp : m.toSyn p ≤ m.toSyn d) (hq : m.toSyn q ≤ m.toSyn e) : p = d ∧ q = e := by
  have h1 : m.toSyn p + m.toSyn q = m.toSyn d + m.toSyn e := by rw [← map_add, ← map_add, hpq]
  have h2 : m.toSyn p + m.toSyn e = m.toSyn d + m.toSyn e := by
    apply le_antisymm (add_le_add hp le_rfl)
    calc m.toSyn d + m.toSyn e = m.toSyn p + m.toSyn q := h1.symm
      _ ≤ m.toSyn p + m.toSyn e := add_le_add le_rfl hq
  rw [← map_add, ← map_add] at h2
  have h3 : p = d := add_right_cancel (m.toSyn.injective h2)
  subst h3
  exact ⟨rfl, add_left_cancel hpq⟩

lemma toSyn_add_le_add (m : MonomialOrder.{0, 0} σ) {p q d e : σ →₀ ℕ}
    (hp : m.toSyn p ≤ m.toSyn d) (hq : m.toSyn q ≤ m.toSyn e) : m.toSyn (p + q) ≤ m.toSyn (d + e) := by
  rw [map_add, map_add]; exact add_le_add hp hq

def IsLeadingTerm (w : SeminormPoint k K) (W : (σ →₀ ℕ) → ℝ) (m : MonomialOrder.{0, 0} σ) (F : MvPowerSeries σ K) (A : ℝ)
    (d₀ : σ →₀ ℕ) : Prop :=
  (∀ d, w.v (coeff d F) * W d ≤ A) ∧ w.v (coeff d₀ F) * W d₀ = A ∧
    ∀ d, m.toSyn d₀ < m.toSyn d → w.v (coeff d F) * W d < A

lemma mul_lt_mul_of_lt_or_lt {x y A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A) (hyB : y ≤ B) (hA : 0 < A) (hB : 0 < B)
    (h : x < A ∨ y < B) : x * y < A * B := by
  rcases h with h | h
  · calc x * y ≤ x * B := mul_le_mul_of_nonneg_left hyB hx
      _ < A * B := mul_lt_mul_of_pos_right h hB
  · calc x * y ≤ A * y := mul_le_mul_of_nonneg_right hxA hy
      _ < A * B := mul_lt_mul_of_pos_left h hA

lemma toFun_coeff_mul_weight_lt_of_toSyn_lt (w : SeminormPoint k K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) (hG : HasCoeffsIn w.R G) {A B : ℝ} {d₀ e₀ : σ →₀ ℕ} (hLF : IsLeadingTerm w W m F A d₀)
    (hLG : IsLeadingTerm w W m G B e₀) (hA : 0 < A) (hB : 0 < B) (p : (σ →₀ ℕ) × (σ →₀ ℕ))
    (h : m.toSyn d₀ < m.toSyn p.1 ∨ m.toSyn e₀ < m.toSyn p.2) :
    w.v (coeff p.1 F * coeff p.2 G) * W (p.1 + p.2) < A * B := by
  rw [w.mul _ (hF _) _ (hG _), hW.2.2]
  have := mul_lt_mul_of_lt_or_lt (mul_nonneg (w.nonneg _) (hW.2.1 p.1)) (mul_nonneg (w.nonneg _) (hW.2.1 p.2))
    (hLF.1 p.1) (hLG.1 p.2) hA hB (h.imp (hLF.2.2 _) (hLG.2.2 _))
  calc w.v (coeff p.1 F) * w.v (coeff p.2 G) * (W p.1 * W p.2)
      = (w.v (coeff p.1 F) * W p.1) * (w.v (coeff p.2 G) * W p.2) := by ring
    _ < A * B := this

lemma isLeadingTerm_mul (w : SeminormPoint k K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) (hG : HasCoeffsIn w.R G) {A B : ℝ} {d₀ e₀ : σ →₀ ℕ} (hLF : IsLeadingTerm w W m F A d₀)
    (hLG : IsLeadingTerm w W m G B e₀) (hA : 0 < A) (hB : 0 < B) : IsLeadingTerm w W m (F * G) (A * B) (d₀ + e₀) := by
  classical
  refine ⟨toFun_coeff_mul_weight_le w hW hF hG hA.le hB.le hLF.1 hLG.1, ?_, ?_⟩
  · have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hlead : w.v (coeff d₀ F * coeff e₀ G) * W (d₀ + e₀) = A * B := by
      rw [w.mul _ (hF _) _ (hG _), hW.2.2, ← hLF.2.1, ← hLG.2.1]; ring
    have hrest : w.v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), coeff p.1 F * coeff p.2 G)
        * W (d₀ + e₀) < A * B := by
      refine toFun_sum_mul_lt w _ _ (fun p _ => mul_mem (hF _) (hG _)) (hW.2.1 _) (mul_pos hA hB) ?_
      intro p hp
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := toFun_coeff_mul_weight_lt_of_toSyn_lt w hW m hF hG hLF hLG hA hB p ?_
      · rwa [hp.2] at h
      by_contra hc
      push Not at hc
      have := eq_and_eq_of_add_eq_of_toSyn_le m hp.2 hc.1 hc.2
      exact hp.1 (Prod.ext this.1 this.2)
    have hlt : w.v (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), coeff p.1 F * coeff p.2 G)
        < w.v (coeff d₀ F * coeff e₀ G) := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc (hW.2.1 (d₀ + e₀))
      linarith
    rw [toFun_add_eq_of_lt w (mul_mem (hF _) (hG _)) (sum_mem fun p _ => mul_mem (hF _) (hG _)) hlt, hlead]
  · intro c hc
    rw [coeff_mul]
    refine toFun_sum_mul_lt w _ _ (fun p _ => mul_mem (hF _) (hG _)) (hW.2.1 _) (mul_pos hA hB) ?_
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := toFun_coeff_mul_weight_lt_of_toSyn_lt w hW m hF hG hLF hLG hA hB p ?_
    · rwa [hp] at h
    by_contra h'
    push Not at h'
    have := toSyn_add_le_add m h'.1 h'.2
    rw [hp] at this
    exact absurd hc (not_lt.mpr this)

lemma isLeadingTerm_one (w : SeminormPoint k K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) :
    IsLeadingTerm w W m (1 : MvPowerSeries σ K) 1 0 := by
  classical
  refine ⟨fun d => ?_, by simp [coeff_one, w.one, hW.1], fun d hd => ?_⟩
  · rw [coeff_one]; split_ifs with h
    · subst h; simp [w.one, hW.1]
    · simp [toFun_zero]
  · have : d ≠ 0 := by rintro rfl; exact lt_irrefl _ hd
    simp [coeff_one, this, toFun_zero]

lemma isLeadingTerm_pow (w : SeminormPoint k K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ) {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn w.R F) {A : ℝ} {d₀ : σ →₀ ℕ} (hL : IsLeadingTerm w W m F A d₀) (hA : 0 < A) (n : ℕ) :
    IsLeadingTerm w W m (F ^ n) (A ^ n) (n • d₀) := by
  induction n with
  | zero => simpa using isLeadingTerm_one w hW m
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact isLeadingTerm_mul w hW m (hasCoeffsIn_pow w hF n) hF ih hL (pow_pos hA n) hA

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights

end LeadingTerm

section PolydiscWeight

open scoped BigOperators
open MvPowerSeries Filter Topology
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def polydiscWeight (ρ : σ → ℝ) (r : ℝ) (d : σ →₀ ℕ) : ℝ := radiusPow ρ d * r ^ Finsupp.degree d

lemma isMultiplicativeWeight_polydiscWeight {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {r : ℝ} (hr : 0 ≤ r) : IsMultiplicativeWeight (polydiscWeight ρ r) :=
  isMultiplicativeWeight_mul_pow_degree (isMultiplicativeWeight_radiusPow hρ) hr

lemma toFun_coeff_mul_polydiscWeight_le (w : SeminormPoint k K) {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t r : ℝ} (hr : 0 ≤ r) (h : IsBoundedOnPolydisc w ρ F t)
    (d : σ →₀ ℕ) : w.v (coeff d F) * polydiscWeight ρ r d ≤ t * r ^ Finsupp.degree d := by
  unfold polydiscWeight
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2 d) (pow_nonneg hr _)

lemma toFun_coeff_mul_polydiscWeight_le_of_le_one (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (h : IsBoundedOnPolydisc w ρ F t) (d : σ →₀ ℕ) : w.v (coeff d F) * polydiscWeight ρ r d ≤ t := by
  unfold polydiscWeight
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (w.nonneg _) ((isMultiplicativeWeight_radiusPow hρ).2.1 d))
    (pow_le_one₀ hr0 hr1)).trans (h.2 d)

lemma setOf_le_finite_of_le_geometric [Finite σ] {a : (σ →₀ ℕ) → ℝ} {B s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : ∀ d, a d ≤ B * s ^ Finsupp.degree d) : ∀ c, 0 < c → {d | c ≤ a d}.Finite := by
  intro c hc
  by_cases hB : B ≤ 0
  · apply Set.Finite.subset Set.finite_empty
    intro d hd
    have h1 := h d
    have h2 : B * s ^ Finsupp.degree d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB (pow_nonneg hs0 _)
    exact absurd (le_trans (le_trans (le_of_eq rfl) hd) (h1.trans h2)) (not_le.mpr hc)
  · push Not at hB
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hc hB) hs1
    apply (Finsupp.finite_of_degree_lt (σ := σ) N).subset
    intro d hd
    simp only [Set.mem_ofPred_eq] at hd ⊢
    by_contra hc'
    push Not at hc'
    have h3 : s ^ Finsupp.degree d ≤ s ^ N := pow_le_pow_of_le_one hs0 hs1.le hc'
    have h4 : B * s ^ Finsupp.degree d < c := by
      calc B * s ^ Finsupp.degree d ≤ B * s ^ N := mul_le_mul_of_nonneg_left h3 hB.le
        _ < B * (c / B) := mul_lt_mul_of_pos_left hN hB
        _ = c := by field_simp
    linarith [h d]

lemma exists_isLeadingTerm (w : SeminormPoint k K) {W : (σ →₀ ℕ) → ℝ} (hW : IsMultiplicativeWeight W) (m : MonomialOrder.{0, 0} σ)
    (F : MvPowerSeries σ K) (hfin : ∀ c, 0 < c → {d | c ≤ w.v (coeff d F) * W d}.Finite)
    (d₁ : σ →₀ ℕ) (h₁ : 0 < w.v (coeff d₁ F) * W d₁) : ∃ A d₀, 0 < A ∧ IsLeadingTerm w W m F A d₀ := by
  classical
  set a : (σ →₀ ℕ) → ℝ := fun d => w.v (coeff d F) * W d with ha
  have hD := hfin _ h₁
  set D := hD.toFinset
  have hd₁ : d₁ ∈ D := by simp [D]
  obtain ⟨d₂, hd₂, hmax⟩ := D.exists_max_image a ⟨d₁, hd₁⟩
  have hA : 0 < a d₂ := lt_of_lt_of_le h₁ (hmax d₁ hd₁)
  have hall : ∀ d, a d ≤ a d₂ := by
    intro d
    by_cases hd : a d₁ ≤ a d
    · exact hmax d (by simpa [D, ha] using hd)
    · exact (le_of_lt (not_le.mp hd)).trans (hmax d₁ hd₁)
  set Mx := D.filter (fun d => a d = a d₂)
  have hd₂' : d₂ ∈ Mx := by simp [Mx, hd₂]
  obtain ⟨d₀, hd₀, hmax'⟩ := Mx.exists_max_image m.toSyn ⟨d₂, hd₂'⟩
  refine ⟨a d₂, d₀, hA, hall, (Finset.mem_filter.mp hd₀).2, fun d hd => ?_⟩
  rcases lt_or_eq_of_le (hall d) with h | h
  · exact h
  · exfalso
    have hdD : d ∈ D := by
      simp only [D, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (hmax d₁ hd₁).trans (le_of_eq h.symm)
    have := hmax' d (Finset.mem_filter.mpr ⟨hdD, h⟩)
    exact absurd hd (not_lt.mpr this)

lemma le_of_forall_mul_pow_le {X t : ℝ} (n : ℕ) (h : ∀ s : ℝ, 0 ≤ s → s < 1 → X * s ^ n ≤ t) : X ≤ t := by
  have ht : Tendsto (fun s : ℝ => X * s ^ n) (𝓝[<] 1) (𝓝 (X * 1 ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ s in 𝓝[<] (1 : ℝ), X * s ^ n ≤ t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
      (fun s hs => h s hs.1.le hs.2)
  have := le_of_tendsto ht ev
  simpa using this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights

end PolydiscWeight

section BoundedRootsOfMonic

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
universe u
variable (k : Type u) [Field k]

theorem PolydiscWeights.toFun_coeff_mul_coeff_le_of_mul : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ}
    {F G : MvPowerSeries σ K} {s s' t : ℝ}, (∀ i, 0 ≤ ρ i) →
    IsBoundedOnPolydisc w ρ F s → IsBoundedOnPolydisc w ρ G s' → IsBoundedOnPolydisc w ρ (F * G) t → ∀ d e,
    w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) ≤ t := by
  intro K _ _ σ _ w ρ F G s s' t hρ hF hG hFG d e
  classical
  obtain ⟨m⟩ := monomialOrder_nonempty (σ := σ)
  have ht : 0 ≤ t := le_trans (mul_nonneg (w.nonneg _) ((isMultiplicativeWeight_radiusPow hρ).2.1 0)) (hFG.2 0)
  apply le_of_forall_mul_pow_le (Finsupp.degree d + Finsupp.degree e)
  intro r hr0 hr1
  have hW : IsMultiplicativeWeight (polydiscWeight ρ r) := isMultiplicativeWeight_polydiscWeight hρ hr0
  have key : w.v (coeff d F) * radiusPow ρ d * (w.v (coeff e G) * radiusPow ρ e) * r ^ (Finsupp.degree d + Finsupp.degree e)
      = (w.v (coeff d F) * polydiscWeight ρ r d) * (w.v (coeff e G) * polydiscWeight ρ r e) := by
    unfold polydiscWeight; rw [pow_add]; ring
  rw [key]
  have ha0 := mul_nonneg (w.nonneg (coeff d F)) (hW.2.1 d)
  have hb0 := mul_nonneg (w.nonneg (coeff e G)) (hW.2.1 e)
  rcases eq_or_lt_of_le ha0 with ha | ha
  · rw [← ha, zero_mul]; exact ht
  rcases eq_or_lt_of_le hb0 with hb | hb
  · rw [← hb, mul_zero]; exact ht
  obtain ⟨A, d₀, hA, hLA⟩ := exists_isLeadingTerm w hW m F (setOf_le_finite_of_le_geometric hr0 hr1 (toFun_coeff_mul_polydiscWeight_le w hr0 hF)) d ha
  obtain ⟨B, e₀, hB, hLeadingTermRight⟩ := exists_isLeadingTerm w hW m G (setOf_le_finite_of_le_geometric hr0 hr1 (toFun_coeff_mul_polydiscWeight_le w hr0 hG)) e hb
  have hL := isLeadingTerm_mul w hW m hF.1 hG.1 hLA hLeadingTermRight hA hB
  have h1 : A * B ≤ t := by
    rw [← hL.2.1]
    exact (toFun_coeff_mul_polydiscWeight_le w hr0 hFG _).trans (mul_le_of_le_one_right ht (pow_le_one₀ hr0 hr1.le))
  exact (mul_le_mul (hLA.1 d) (hLeadingTermRight.1 e) hb0 hA.le).trans h1

theorem PolydiscWeights.isBoundedOnPolydisc_one_of_monic_eval_eq_zero : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ}
    {F : MvPowerSeries σ K} {s : ℝ} (P : Polynomial (MvPowerSeries σ K)), (∀ i, 0 ≤ ρ i) → IsBoundedOnPolydisc w ρ F s →
    P.Monic → (∀ i, IsBoundedOnPolydisc w ρ (P.coeff i) 1) → P.eval F = 0 → IsBoundedOnPolydisc w ρ F 1 := by
  intro K _ _ σ _ w ρ F s P hρ hF hP hPc hPF
  classical
  refine ⟨hF.1, fun d => ?_⟩
  obtain ⟨m⟩ := monomialOrder_nonempty (σ := σ)
  apply le_of_forall_mul_pow_le (Finsupp.degree d)
  intro r hr0 hr1
  have hW : IsMultiplicativeWeight (polydiscWeight ρ r) := isMultiplicativeWeight_polydiscWeight hρ hr0
  rw [show w.v (coeff d F) * radiusPow ρ d * r ^ Finsupp.degree d = w.v (coeff d F) * polydiscWeight ρ r d by
    unfold polydiscWeight; ring]
  rcases eq_or_lt_of_le (mul_nonneg (w.nonneg (coeff d F)) (hW.2.1 d)) with ha | ha
  · rw [← ha]; exact zero_le_one
  obtain ⟨A, d₀, hA, hLA⟩ := exists_isLeadingTerm w hW m F (setOf_le_finite_of_le_geometric hr0 hr1 (toFun_coeff_mul_polydiscWeight_le w hr0 hF)) d ha
  refine le_trans (hLA.1 d) ?_
  by_contra hA1
  push Not at hA1
  have heq : F ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree, P.coeff i * F ^ i) := by
    have h := hPF
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h
    linear_combination h
  have hL := isLeadingTerm_pow w hW m hF.1 hLA hA P.natDegree
  have hv := hL.2.1
  have hmem : coeff (P.natDegree • d₀) (∑ i ∈ Finset.range P.natDegree, P.coeff i * F ^ i) ∈ w.R := by
    rw [map_sum]; exact sum_mem fun i _ => hasCoeffsIn_mul w (hPc i).1 (hasCoeffsIn_pow w hF.1 i) _
  rw [heq, map_neg, toFun_neg w hmem, map_sum] at hv
  have hlt : w.v (∑ i ∈ Finset.range P.natDegree, coeff (P.natDegree • d₀) (P.coeff i * F ^ i))
      * polydiscWeight ρ r (P.natDegree • d₀) < A ^ P.natDegree := by
    refine toFun_sum_mul_lt w _ _ (fun i _ => hasCoeffsIn_mul w (hPc i).1 (hasCoeffsIn_pow w hF.1 i) _) (hW.2.1 _)
      (pow_pos hA _) (fun i hi => ?_)
    have hb := toFun_coeff_mul_weight_le w hW (hPc i).1 (hasCoeffsIn_pow w hF.1 i) zero_le_one (pow_pos hA i).le
      (toFun_coeff_mul_polydiscWeight_le_of_le_one w hρ hr0 hr1.le (hPc i)) (isLeadingTerm_pow w hW m hF.1 hLA hA i).1 (P.natDegree • d₀)
    rw [one_mul] at hb
    exact hb.trans_lt (pow_lt_pow_right₀ hA1 (Finset.mem_range.mp hi))
  linarith

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end BoundedRootsOfMonic

end BoundedRootsOfMonic

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussBoundRules : GaussBoundRules k where
  mono := fun hF hρ ht => GaussBoundRules.isBoundedOnPolydisc_mono hF hρ ht
  nonneg := fun hF => GaussBoundRules.toFun_constantCoeff_le_of_isBoundedOnPolydisc hF
  const := fun hρ => GaussBoundRules.isBoundedOnPolydisc_C_and_X hρ
  add := fun hρ hF hG => GaussBoundRules.isBoundedOnPolydisc_add_and_sub hρ hF hG
  mul := fun hρ hF hG => GaussBoundRules.isBoundedOnPolydisc_mul hρ hF hG
  cancel := PolydiscWeights.toFun_coeff_mul_coeff_le_of_mul k
  inv := fun hρ hu hF => GaussBoundRules.isBoundedOnPolydisc_inv hρ hu hF
  subst := fun _ hρ' hF hc => GaussBoundRules.isBoundedOnPolydisc_subst hρ' hF hc
  dbl_iff := fun τ₁ τ₂ => GaussBoundRules.isBoundedOnPolydisc_compExpansion_iff τ₁ τ₂
  double_of_fixes := fun hρ' h1 h2 => GaussBoundRules.isBoundedOnPolydisc_compExpansion hρ' h1 h2
  word_fixes := fun l hl => GaussBoundRules.isInvariantUnderUnitPolydisc_wordExpansion l hl
  schwarz := fun hρ hρ' hc0 hc1 hF hz => GaussBoundRules.isBoundedOnPolydisc_scale_of_vanishing hρ hρ' hc0 hc1 hF hz
  integral := PolydiscWeights.isBoundedOnPolydisc_one_of_monic_eval_eq_zero k
  frac := fun τ => GaussBoundRules.isInvariantUnderPolydisc_of_isLocalizationOf τ
  scl_iff := fun hv => GaussBoundRules.isBoundedOnPolydisc_rescale_iff hv
  exists_deformation_eq_rescale := fun τ v hτ => GaussBoundRules.exists_isConstantCoeffSection_eq_rescaleFamily τ v hτ
  rp_const := fun r d => GaussBoundRules.radiusPow_const_eq_pow_degree r d
  gauss_iff := fun hF => GaussBoundRules.gaussNorm_le_iff_isBoundedOnPolydisc hF
  keeps := fun hw hρ hF => GaussBoundRules.isBoundedOnPolydisc_one_of_hasCoeffsIn hw hρ hF

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
