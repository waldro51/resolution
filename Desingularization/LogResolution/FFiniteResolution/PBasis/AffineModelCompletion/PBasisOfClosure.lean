import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions

section ValuationClosureSubfield

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_valuationClosure_of_mem {X : Set Ω} {a : Ω} (ha : a ∈ X) : a ∈ valuationClosure w X :=
  fun _ hε => ⟨a, ha, by rw [sub_self, map_zero]; exact hε⟩

theorem add_mem_valuationClosure {K : Subfield Ω} {a b : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) (hb : b ∈ valuationClosure w (K : Set Ω)) :
    a + b ∈ valuationClosure w (K : Set Ω) := by
  intro ε hε
  obtain ⟨x, hx, hax⟩ := ha ε hε
  obtain ⟨y, hy, hby⟩ := hb ε hε
  refine ⟨x + y, K.add_mem hx hy, ?_⟩
  have : a + b - (x + y) = (a - x) + (b - y) := by ring
  rw [this]; exact w.map_add_lt hax hby

theorem neg_mem_valuationClosure {K : Subfield Ω} {a : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) : -a ∈ valuationClosure w (K : Set Ω) := by
  intro ε hε
  obtain ⟨x, hx, hax⟩ := ha ε hε
  refine ⟨-x, K.neg_mem hx, ?_⟩
  have : -a - -x = -(a - x) := by ring
  rw [this, Valuation.map_neg]; exact hax

theorem mul_mem_valuationClosure {K : Subfield Ω} {a b : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) (hb : b ∈ valuationClosure w (K : Set Ω)) :
    a * b ∈ valuationClosure w (K : Set Ω) := by
  intro ε hε
  set M : ℝ≥0 := w a + w b + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; exact le_add_self
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set δ : ℝ≥0 := min (ε / M) 1 with hδ
  have hδ0 : 0 < δ := lt_min (div_pos hε hM0) zero_lt_one
  obtain ⟨x, hx, hax⟩ := ha δ hδ0
  obtain ⟨y, hy, hby⟩ := hb δ hδ0
  refine ⟨x * y, K.mul_mem hx hy, ?_⟩
  have e : a * b - x * y = a * (b - y) + (a - x) * y := by ring
  have hwy : w y ≤ M := by
    have : y = b - (b - y) := by ring
    rw [this]
    refine le_trans (w.map_sub _ _) (max_le ?_ ?_)
    · rw [hM]; exact le_trans le_add_self le_self_add
    · exact le_trans hby.le (le_trans (min_le_right _ _) hM1)
  have hwa : w a ≤ M := by rw [hM, add_assoc]; exact le_self_add
  have hδM : δ * M ≤ ε := by
    calc δ * M ≤ ε / M * M := mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le
      _ = ε := div_mul_cancel₀ ε hM0.ne'
  rw [e]
  refine w.map_add_lt ?_ ?_
  · rw [map_mul]
    calc w a * w (b - y) ≤ M * w (b - y) := mul_le_mul_of_nonneg_right hwa zero_le
      _ < M * δ := mul_lt_mul_of_pos_left hby hM0
      _ = δ * M := mul_comm _ _
      _ ≤ ε := hδM
  · rw [map_mul]
    calc w (a - x) * w y ≤ w (a - x) * M := mul_le_mul_of_nonneg_left hwy zero_le
      _ < δ * M := mul_lt_mul_of_pos_right hax hM0
      _ ≤ ε := hδM

theorem inv_mem_valuationClosure {K : Subfield Ω} {a : Ω} (ha : a ∈ valuationClosure w (K : Set Ω)) : a⁻¹ ∈ valuationClosure w (K : Set Ω) := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact mem_valuationClosure_of_mem w K.zero_mem
  intro ε hε
  have hα : 0 < w a := by
    rw [pos_iff_ne_zero]; exact (map_ne_zero w).mpr h0
  obtain ⟨x, hx, hax⟩ := ha (min (ε * w a * w a) (w a)) (lt_min (by positivity) hα)
  have hwx : w x = w a := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le hax (min_le_right _ _)
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero] at hwx; exact hα.ne' hwx.symm
  refine ⟨x⁻¹, K.inv_mem hx, ?_⟩
  have e : a⁻¹ - x⁻¹ = (x - a) * a⁻¹ * x⁻¹ := by field_simp
  rw [e, map_mul, map_mul, Valuation.map_inv, Valuation.map_inv, hwx, Valuation.map_sub_swap]
  have h1 : w (a - x) * ((w a)⁻¹ * (w a)⁻¹) < ε * w a * w a * ((w a)⁻¹ * (w a)⁻¹) :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hax (min_le_left _ _)) (by positivity)
  have h2 : ε * w a * w a * ((w a)⁻¹ * (w a)⁻¹) = ε := by field_simp
  rw [h2, ← mul_assoc] at h1
  exact h1

def closureSubfield (K : Subfield Ω) : Subfield Ω where
  carrier := valuationClosure w (K : Set Ω)
  mul_mem' := mul_mem_valuationClosure w
  one_mem' := mem_valuationClosure_of_mem w K.one_mem
  add_mem' := add_mem_valuationClosure w
  zero_mem' := mem_valuationClosure_of_mem w K.zero_mem
  neg_mem' := neg_mem_valuationClosure w
  inv_mem' := fun _ ha => inv_mem_valuationClosure w ha

theorem coe_closureSubfield (K : Subfield Ω) : (closureSubfield w K : Set Ω) = valuationClosure w (K : Set Ω) := rfl

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end ValuationClosureSubfield

section PBasisOfClosure

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization

universe u

variable {p : ℕ} [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem valuation_sum_mul_pow_le {ι : Type} [Fintype ι] (b d : ι → Ω) (δ : ℝ≥0) (hδ : δ ≤ 1)
    (hd : ∀ I, w (d I) ≤ δ) : w (∑ I, b I * d I ^ p) ≤ (∑ I, w (b I)) * δ := by
  classical
  apply Valuation.map_sum_le
  intro I _
  rw [map_mul, map_pow]
  have h1 : w (d I) ^ p ≤ δ := by
    calc w (d I) ^ p ≤ δ ^ p := pow_le_pow_left₀ zero_le (hd I) p
      _ ≤ δ := pow_le_of_le_one zero_le hδ (Fact.out : p.Prime).ne_zero
  calc w (b I) * w (d I) ^ p ≤ w (b I) * δ := mul_le_mul_of_nonneg_left h1 zero_le
    _ ≤ (∑ I, w (b I)) * δ :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun I => w (b I)) (fun _ _ => zero_le)
        (Finset.mem_univ I)) zero_le

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)

theorem restrict_apply (y : L) : Desingularization.restrict w L y = w (y : Ω) := rfl

theorem coe_pMonomial {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → L) (I : ι → Fin p) :
    ((pMonomial p t I : L) : Ω) = pMonomial p (fun i => (t i : Ω)) I := by
  simp [pMonomial]

theorem exists_pos_mul_valuation_pow_le_of_isThick (ht : IsThick p (Desingularization.restrict w L)) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → L)
    (hb : IsPBasis p t) : ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : (ι → Fin p) → L) (I : ι → Fin p),
      c * w (a I : Ω) ^ p ≤ w (∑ J, pMonomial p (fun i => (t i : Ω)) J * (a J : Ω) ^ p) := by
  classical
  set e := (Fintype.equivFin (ι → Fin p)).symm
  have hind : Desingularization.LogResolution.ThickLocalUniformization.IsPIndependent p (fun j => pMonomial p t (e j)) := by
    intro a ha j
    obtain ⟨z, -, hz⟩ := hb 0
    have h1 : (0 : L) = ∑ I, pMonomial p t I * (a (e.symm I)) ^ p := by
      rw [ha.symm]
      exact (Fintype.sum_equiv e.symm _ _ (fun j => by simp)).symm
    have h2 : (0 : L) = ∑ I, pMonomial p t I * (0 : (ι → Fin p) → L) I ^ p := by
      simp [zero_pow (Fact.out : p.Prime).ne_zero]
    have := (hz _ h1).trans (hz _ h2).symm
    have := congrFun this (e j)
    simpa using this
  obtain ⟨c, hc, hcb⟩ := ht _ _ hind
  refine ⟨c, hc, fun a I => ?_⟩
  have := hcb (fun j => a (e j)) (e.symm I)
  simp only [Equiv.apply_symm_apply, restrict_apply] at this
  refine le_trans this (le_of_eq ?_)
  congr 1
  push_cast
  rw [← Fintype.sum_equiv e (fun j => pMonomial p (fun i => (t i : Ω)) (e j) * ((a (e j) : L) : Ω) ^ p)
    (fun J => pMonomial p (fun i => (t i : Ω)) J * ((a J : L) : Ω) ^ p) (fun j => rfl)]
  apply Finset.sum_congr rfl
  intro j _
  rw [coe_pMonomial]

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)

theorem exists_inv_add_one_lt {q : ℝ≥0} (hq : 0 < q) : ∃ N : ℕ, ∀ n ≥ N, ((n : ℝ≥0) + 1)⁻¹ < q := by
  obtain ⟨N, hN⟩ := exists_nat_gt q⁻¹
  refine ⟨N, fun n hn => ?_⟩
  apply inv_lt_of_inv_lt₀ hq
  calc q⁻¹ < N := hN
    _ ≤ n := by exact_mod_cast hn
    _ < n + 1 := lt_add_one _

theorem eq_zero_of_sum_pMonomial_mul_pow_eq_zero (hth : IsThick p (Desingularization.restrict w L)) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → L)
    (hb : IsPBasis p t) (a : (ι → Fin p) → Ω) (ha : ∀ I, a I ∈ valuationClosure w (L : Set Ω))
    (hs : ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p = 0) : ∀ I, a I = 0 := by
  classical
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_valuation_pow_le_of_isThick w L hth t hb
  intro I0
  by_contra hne
  set α := w (a I0) with hαdef
  have hα : 0 < α := pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hne)
  set B : ℝ≥0 := ∑ I, w (pMonomial p (fun i => (t i : Ω)) I) + 1 with hBdef
  have hB : 0 < B := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  set δ : ℝ≥0 := min (min (α / 2) 1) (c * α ^ p / (2 * B)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
  have hδ1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  choose x hx hax using fun I => ha I δ hδ
  let xL : (ι → Fin p) → L := fun I => ⟨x I, hx I⟩
  have h1 := hcb xL I0
  have hxα : w (x I0) = α := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le (hax I0) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
      (NNReal.half_lt_self hα.ne').le))
  have h2 : ∑ I, pMonomial p (fun i => (t i : Ω)) I * x I ^ p =
      ∑ I, pMonomial p (fun i => (t i : Ω)) I * (x I - a I) ^ p := by
    have e : ∀ I, (x I - a I) ^ p = x I ^ p - a I ^ p := fun I => sub_pow_char _ _
    simp_rw [e, mul_sub, Finset.sum_sub_distrib, hs, sub_zero]
  have h3 := valuation_sum_mul_pow_le w (fun I => pMonomial p (fun i => (t i : Ω)) I) (fun I => x I - a I) δ hδ1
    (fun I => by rw [Valuation.map_sub_swap]; exact (hax I).le)
  change c * w (x I0) ^ p ≤ w (∑ J, pMonomial p (fun i => (t i : Ω)) J * x J ^ p) at h1
  rw [h2, hxα] at h1
  have h4 : (∑ I, w (pMonomial p (fun i => (t i : Ω)) I)) * δ ≤ c * α ^ p / 2 := by
    calc (∑ I, w (pMonomial p (fun i => (t i : Ω)) I)) * δ ≤ B * δ :=
          mul_le_mul_of_nonneg_right (by rw [hBdef]; exact le_self_add) zero_le
      _ ≤ B * (c * α ^ p / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le
      _ = c * α ^ p / 2 := by field_simp
  have h5 : c * α ^ p ≤ c * α ^ p / 2 := le_trans h1 (le_trans h3 h4)
  have h6 : 0 < c * α ^ p := by positivity
  exact absurd h5 (not_le.mpr (NNReal.half_lt_self h6.ne'))

theorem exists_eq_sum_pMonomial_mul_pow (hcw : IsCompleteValuation w) (hth : IsThick p (Desingularization.restrict w L)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → L) (hb : IsPBasis p t) (f : Ω) (hf : f ∈ valuationClosure w (L : Set Ω)) :
    ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ valuationClosure w (L : Set Ω)) ∧
      f = ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p := by
  classical
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_valuation_pow_le_of_isThick w L hth t hb
  set ε : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹ with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεmono : ∀ {n N : ℕ}, N ≤ n → ε n ≤ ε N := by
    intro n N h
    apply inv_anti₀ (by positivity)
    have : (N : ℝ≥0) ≤ n := by exact_mod_cast h
    gcongr
  choose F hF hfF using fun n => hf (ε n) (hε n)
  choose comp hcomp using fun n => (hb ⟨F n, hF n⟩).exists
  set T : (ι → Fin p) → Ω := fun I => pMonomial p (fun i => (t i : Ω)) I with hTdef
  have hFc : ∀ n, F n = ∑ I, T I * ((comp n I : L) : Ω) ^ p := by
    intro n
    have := congrArg (fun y : L => (y : Ω)) (hcomp n)
    simp only at this
    rw [this]
    push_cast
    apply Finset.sum_congr rfl
    intro I _
    rw [coe_pMonomial]
  have hcau : ∀ I, ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      w (((comp m I : L) : Ω) - ((comp n I : L) : Ω)) < η := by
    intro I η hη
    obtain ⟨N, hN⟩ := exists_inv_add_one_lt (show 0 < c * η ^ p by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hcb (fun J => comp m J - comp n J) I
    have h2 : ∑ J, T J * (((comp m J - comp n J : L)) : Ω) ^ p = F m - F n := by
      rw [hFc m, hFc n, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro J _
      push_cast
      rw [sub_pow_char, mul_sub]
    rw [h2] at h1
    have h3 : w (F m - F n) < ε N := by
      have : F m - F n = (F m - f) + (f - F n) := by ring
      rw [this]
      refine w.map_add_lt ?_ ?_
      · rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le (hfF m) (hεmono hm)
      · exact lt_of_lt_of_le (hfF n) (hεmono hn)
    have h4 : c * w (((comp m I - comp n I : L)) : Ω) ^ p < c * η ^ p :=
      lt_of_le_of_lt h1 (lt_trans h3 (hN N le_rfl))
    have h5 := lt_of_mul_lt_mul_left h4 zero_le
    push_cast at h5
    exact lt_of_pow_lt_pow_left₀ p zero_le h5
  choose a ha using fun I => hcw (fun n => ((comp n I : L) : Ω)) (hcau I)
  refine ⟨a, fun I ε' hε' => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := ha I ε' hε'
    exact ⟨(comp N I : Ω), (comp N I).2, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  · rw [← sub_eq_zero]
    by_contra hne
    set η := w (f - ∑ I, T I * a I ^ p) with hηdef
    have hη : 0 < η := pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hne)
    set B : ℝ≥0 := ∑ I, w (T I) + 1 with hBdef
    have hB : 0 < B := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    set δ : ℝ≥0 := min (η / (2 * B)) 1 with hδdef
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hev : ∀ᶠ n in Filter.atTop, ∀ I, w (((comp n I : L) : Ω) - a I) < δ := by
      rw [Filter.eventually_all]
      intro I
      obtain ⟨N, hN⟩ := ha I δ hδ
      exact Filter.eventually_atTop.mpr ⟨N, hN⟩
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨N2, hN2⟩ := exists_inv_add_one_lt hη
    set n := max N1 N2
    have e1 : f - ∑ I, T I * a I ^ p = (f - F n) + ∑ I, T I * (((comp n I : L) : Ω) - a I) ^ p := by
      rw [hFc n]
      have e : ∀ I, (((comp n I : L) : Ω) - a I) ^ p = ((comp n I : L) : Ω) ^ p - a I ^ p :=
        fun I => sub_pow_char _ _
      simp_rw [e, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : w (f - F n) < η := lt_trans (hfF n) (hN2 n (le_max_right _ _))
    have h2 := valuation_sum_mul_pow_le w T (fun I => ((comp n I : L) : Ω) - a I) δ (min_le_right _ _)
      (fun I => (hN1 n (le_max_left _ _) I).le)
    have h3 : (∑ I, w (T I)) * δ < η := by
      calc (∑ I, w (T I)) * δ ≤ B * δ := mul_le_mul_of_nonneg_right (by rw [hBdef]; exact le_self_add) zero_le
        _ ≤ B * (η / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
        _ = η / 2 := by field_simp
        _ < η := NNReal.half_lt_self hη.ne'
    have h4 : w (f - ∑ I, T I * a I ^ p) < η := by
      rw [e1]; exact w.map_add_lt h1 (lt_of_le_of_lt h2 h3)
    exact absurd h4 (lt_irrefl _)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end PBasisOfClosure
