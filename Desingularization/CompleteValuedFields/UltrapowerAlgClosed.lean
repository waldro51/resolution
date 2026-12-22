module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.Positivity
public import Desingularization.CompleteValuedFields.MaximalImmediateExtension
public import Mathlib.Analysis.Normed.Field.WithAbs

@[expose] public section

section NormedUltrapower

section UltralimNorm

open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

noncomputable abbrev hyperfilterNat : Filter ℕ := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma apply_add_le_add (x y : L) : (w (x + y) : ℝ) ≤ w x + w y := by
  have h : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by exact_mod_cast w.map_add x y
  exact h.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

lemma apply_add_le_max (x y : L) : (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by
  exact_mod_cast w.map_add x y

lemma abs_sub_le_apply_sub (x y : L) : |(w x : ℝ) - w y| ≤ w (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have := apply_add_le_add w (x - y) y
    rw [sub_add_cancel] at this
    linarith
  · have := apply_add_le_add w (y - x) x
    rw [sub_add_cancel, Valuation.map_sub_swap] at this
    linarith

def boundedSequences : Subring (ℕ → L) where
  carrier := {f | ∃ R : ℝ, ∀ k, (w (f k) : ℝ) ≤ R}
  zero_mem' := ⟨0, fun k => by simp⟩
  one_mem' := ⟨1, fun k => by simp⟩
  add_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    exact ⟨max R S, fun k => (apply_add_le_max w (f k) (g k)).trans (max_le_max (hR k) (hS k))⟩
  neg_mem' := by
    rintro f ⟨R, hR⟩
    exact ⟨R, fun k => by simpa using hR k⟩
  mul_mem' := by
    rintro f g ⟨R, hR⟩ ⟨S, hS⟩
    refine ⟨R * S, fun k => ?_⟩
    show (w (f k * g k) : ℝ) ≤ R * S
    rw [map_mul, NNReal.coe_mul]
    exact mul_le_mul (hR k) (hS k) (NNReal.coe_nonneg _) ((NNReal.coe_nonneg _).trans (hR k))

def nullIdeal : Ideal (boundedSequences w) where
  carrier := {f | Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 0)}
  zero_mem' := by
    show Tendsto (fun k => (w ((0 : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 0)
    simp [tendsto_const_nhds]
  add_mem' := by
    intro f g hf hg
    refine squeeze_zero (fun k => NNReal.coe_nonneg _) (fun k => ?_) (by simpa using hf.add hg)
    exact apply_add_le_add w ((f : ℕ → L) k) ((g : ℕ → L) k)
  smul_mem' := by
    rintro ⟨c, R, hR⟩ f hf
    refine squeeze_zero (fun k => NNReal.coe_nonneg _) (fun k => ?_)
      (by simpa using hf.const_mul R)
    show (w (c k * (f : ℕ → L) k) : ℝ) ≤ R * w ((f : ℕ → L) k)
    rw [map_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (hR k) (NNReal.coe_nonneg _)

lemma exists_tendsto_hyperfilterNat (f : boundedSequences w) : ∃ ℓ, Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 ℓ) := by
  obtain ⟨R, hR⟩ := f.2
  obtain ⟨ℓ, -, hℓ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).ultrafilter_le_nhds
    ((hyperfilter ℕ : Ultrafilter ℕ).map (fun k => (w ((f : ℕ → L) k) : ℝ))) (by
      rw [Ultrafilter.coe_map]
      exact tendsto_principal.2 (Eventually.of_forall fun k => ⟨NNReal.coe_nonneg _, hR k⟩))
  exact ⟨ℓ, by rw [Ultrafilter.coe_map] at hℓ; exact hℓ⟩

noncomputable def ultralimNorm (f : boundedSequences w) : ℝ := limUnder hyperfilterNat (fun k => (w ((f : ℕ → L) k) : ℝ))

lemma tendsto_ultralimNorm (f : boundedSequences w) : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 (ultralimNorm w f)) :=
  tendsto_nhds_limUnder (exists_tendsto_hyperfilterNat w f)

lemma ultralimNorm_eq_of_tendsto {f : boundedSequences w} {ℓ : ℝ} (h : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 ℓ)) :
    ultralimNorm w f = ℓ := tendsto_nhds_unique (tendsto_ultralimNorm w f) h

lemma ultralimNorm_nonneg (f : boundedSequences w) : 0 ≤ ultralimNorm w f :=
  ge_of_tendsto (tendsto_ultralimNorm w f) (Eventually.of_forall fun _ => NNReal.coe_nonneg _)

lemma ultralimNorm_le_of_eventually_le {f : boundedSequences w} {R : ℝ} (h : ∀ᶠ k in hyperfilterNat, (w ((f : ℕ → L) k) : ℝ) ≤ R) : ultralimNorm w f ≤ R :=
  le_of_tendsto (tendsto_ultralimNorm w f) h

lemma ultralimNorm_mul (f g : boundedSequences w) : ultralimNorm w (f * g) = ultralimNorm w f * ultralimNorm w g := by
  apply ultralimNorm_eq_of_tendsto
  have := (tendsto_ultralimNorm w f).mul (tendsto_ultralimNorm w g)
  refine this.congr fun k => ?_
  show (w ((f : ℕ → L) k) : ℝ) * w ((g : ℕ → L) k) = w ((f : ℕ → L) k * (g : ℕ → L) k)
  rw [map_mul, NNReal.coe_mul]

lemma ultralimNorm_add_le_max (f g : boundedSequences w) : ultralimNorm w (f + g) ≤ max (ultralimNorm w f) (ultralimNorm w g) :=
  le_of_tendsto_of_tendsto' (tendsto_ultralimNorm w (f + g)) ((tendsto_ultralimNorm w f).max (tendsto_ultralimNorm w g))
    fun k => apply_add_le_max w ((f : ℕ → L) k) ((g : ℕ → L) k)

lemma ultralimNorm_one : ultralimNorm w 1 = 1 := by
  apply ultralimNorm_eq_of_tendsto
  show Tendsto (fun k => (w (1 : L) : ℝ)) hyperfilterNat (𝓝 1)
  simp [tendsto_const_nhds]

lemma mem_nullIdeal_iff_ultralimNorm_eq_zero (f : boundedSequences w) : f ∈ nullIdeal w ↔ ultralimNorm w f = 0 := by
  constructor
  · intro h
    exact ultralimNorm_eq_of_tendsto w h
  · intro h
    have := tendsto_ultralimNorm w f
    rw [h] at this
    exact this

lemma ultralimNorm_eq_of_sub_mem_nullIdeal {f g : boundedSequences w} (h : f - g ∈ nullIdeal w) : ultralimNorm w f = ultralimNorm w g := by
  apply ultralimNorm_eq_of_tendsto
  have h1 : Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ) - w ((g : ℕ → L) k)) hyperfilterNat (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h
    rw [Real.norm_eq_abs]
    exact abs_sub_le_apply_sub w _ _
  simpa using h1.add (tendsto_ultralimNorm w g)

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

end UltralimNorm

open Filter Topology
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma mem_nullIdeal_iff_tendsto (f : boundedSequences w) :
    f ∈ nullIdeal w ↔ Tendsto (fun k => (w ((f : ℕ → L) k) : ℝ)) hyperfilterNat (𝓝 0) := Iff.rfl

lemma exists_mul_sub_one_mem_nullIdeal (f : boundedSequences w) (hℓ : 0 < ultralimNorm w f) : ∃ g : boundedSequences w, f * g - 1 ∈ nullIdeal w := by
  classical
  set ℓ := ultralimNorm w f with hℓdef
  let g : ℕ → L := fun k => if ℓ / 2 < (w ((f : ℕ → L) k) : ℝ) then ((f : ℕ → L) k)⁻¹ else 0
  have hg : g ∈ boundedSequences w := by
    refine ⟨2 / ℓ, fun k => ?_⟩
    by_cases h : ℓ / 2 < (w ((f : ℕ → L) k) : ℝ)
    · have e : g k = ((f : ℕ → L) k)⁻¹ := if_pos h
      rw [e, map_inv₀, NNReal.coe_inv]
      have hpos : 0 < (w ((f : ℕ → L) k) : ℝ) := lt_trans (by linarith) h
      rw [inv_le_comm₀ hpos (by positivity), inv_div]
      exact h.le
    · have e : g k = 0 := if_neg h
      rw [e, map_zero, NNReal.coe_zero]; positivity
  refine ⟨⟨g, hg⟩, ?_⟩
  have hev : ∀ᶠ k in hyperfilterNat, ℓ / 2 < (w ((f : ℕ → L) k) : ℝ) :=
    (tendsto_ultralimNorm w f).eventually (lt_mem_nhds (by linarith))
  rw [mem_nullIdeal_iff_tendsto]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with k hk
  have hne : (f : ℕ → L) k ≠ 0 := by
    intro h0; rw [h0, map_zero, NNReal.coe_zero] at hk; linarith
  have e1 : (((f * ⟨g, hg⟩ - 1 : boundedSequences w) : ℕ → L) k) = (f : ℕ → L) k * g k - 1 := rfl
  have e2 : g k = ((f : ℕ → L) k)⁻¹ := if_pos hk
  rw [e1, e2, mul_inv_cancel₀ hne, sub_self, map_zero, NNReal.coe_zero]

lemma isField_quotient_nullIdeal : IsField (boundedSequences w ⧸ nullIdeal w) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h1 : (1 : boundedSequences w) ∈ nullIdeal w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h.symm
    rw [mem_nullIdeal_iff_ultralimNorm_eq_zero, ultralimNorm_one] at h1
    exact one_ne_zero h1⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf : f ∉ nullIdeal w := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hℓ : 0 < ultralimNorm w f :=
      lt_of_le_of_ne (ultralimNorm_nonneg w f) (fun h => hf ((mem_nullIdeal_iff_ultralimNorm_eq_zero w f).2 h.symm))
    obtain ⟨g, hg⟩ := exists_mul_sub_one_mem_nullIdeal w f hℓ
    refine ⟨Ideal.Quotient.mk _ g, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (nullIdeal w)), Ideal.Quotient.eq]
    exact hg

instance instIsMaximalNullIdeal : (nullIdeal w).IsMaximal := Ideal.Quotient.maximal_of_isField _ (isField_quotient_nullIdeal w)

abbrev UltrapowerQuotient := boundedSequences w ⧸ nullIdeal w

noncomputable instance instFieldUltrapowerQuotient : Field (UltrapowerQuotient w) := Ideal.Quotient.field _

noncomputable def quotientNorm (q : UltrapowerQuotient w) : ℝ := ultralimNorm w (Ideal.Quotient.mk_surjective q).choose

lemma quotientNorm_mk (f : boundedSequences w) : quotientNorm w (Ideal.Quotient.mk (nullIdeal w) f) = ultralimNorm w f := by
  unfold quotientNorm
  apply ultralimNorm_eq_of_sub_mem_nullIdeal
  exact Ideal.Quotient.eq.1 (Ideal.Quotient.mk_surjective _).choose_spec

noncomputable def ultrapowerAbs : AbsoluteValue (UltrapowerQuotient w) ℝ where
  toFun := quotientNorm w
  map_mul' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk, ultralimNorm_mul]
  nonneg' a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientNorm_mk]; exact ultralimNorm_nonneg w f
  eq_zero' a := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [quotientNorm_mk, Ideal.Quotient.eq_zero_iff_mem, mem_nullIdeal_iff_ultralimNorm_eq_zero]
  add_le' a b := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_add, quotientNorm_mk, quotientNorm_mk, quotientNorm_mk]
    exact (ultralimNorm_add_le_max w f g).trans (max_le_add_of_nonneg (ultralimNorm_nonneg w f) (ultralimNorm_nonneg w g))

lemma ultrapowerAbs_mk (f : boundedSequences w) : ultrapowerAbs w (Ideal.Quotient.mk (nullIdeal w) f) = ultralimNorm w f := quotientNorm_mk w f

abbrev NormedUltrapower := WithAbs (ultrapowerAbs w)

noncomputable def ultrapowerClass (f : boundedSequences w) : NormedUltrapower w := WithAbs.toAbs (ultrapowerAbs w) (Ideal.Quotient.mk (nullIdeal w) f)

lemma norm_ultrapowerClass (f : boundedSequences w) : ‖ultrapowerClass w f‖ = ultralimNorm w f := ultrapowerAbs_mk w f

lemma ultrapowerClass_surjective (x : NormedUltrapower w) : ∃ f, ultrapowerClass w f = x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.ofAbs
  exact ⟨f, by rw [ultrapowerClass, hf]⟩

lemma ultrapowerClass_sub (f g : boundedSequences w) : ultrapowerClass w (f - g) = ultrapowerClass w f - ultrapowerClass w g := by
  simp [ultrapowerClass, map_sub]

lemma ultrapowerClass_add (f g : boundedSequences w) : ultrapowerClass w (f + g) = ultrapowerClass w f + ultrapowerClass w g := by
  simp [ultrapowerClass, map_add]

instance instIsUltrametricDistNormedUltrapower : IsUltrametricDist (NormedUltrapower w) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    obtain ⟨f, rfl⟩ := ultrapowerClass_surjective w x
    obtain ⟨g, rfl⟩ := ultrapowerClass_surjective w y
    rw [← ultrapowerClass_add, norm_ultrapowerClass, norm_ultrapowerClass, norm_ultrapowerClass]
    exact ultralimNorm_add_le_max w f g

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

end NormedUltrapower

section UltrapowerNestedBalls

open Filter Topology Polynomial
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

lemma norm_sub_le_of_consecutive_le {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] (F : ℕ → Ω) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) : ∀ m, n ≤ m → (∀ j, n ≤ j → j < m → ‖F (j + 1) - F j‖ ≤ B) →
      ‖F m - F n‖ ≤ B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simpa using hB
  | succ m hnm ih =>
    intro h
    have e : F (m + 1) - F n = (F (m + 1) - F m) + (F m - F n) := by ring
    rw [e]
    exact (norm_add_le_max _ _).trans (max_le (h m hnm (Nat.lt_succ_self m))
      (ih fun j h1 h2 => h j h1 (Nat.lt_succ_of_lt h2)))

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma apply_sub_le_of_consecutive_le (F : ℕ → L) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∀ m, n ≤ m →
    (∀ j, n ≤ j → j < m → (w (F (j + 1) - F j) : ℝ) ≤ B) → (w (F m - F n) : ℝ) ≤ B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simpa using hB
  | succ m hnm ih =>
    intro h
    have e : F (m + 1) - F n = (F (m + 1) - F m) + (F m - F n) := by ring
    rw [e]
    exact (apply_add_le_max w _ _).trans (max_le (h m hnm (Nat.lt_succ_self m))
      (ih fun j h1 h2 => h j h1 (Nat.lt_succ_of_lt h2)))

lemma coe_sub_apply (f g : boundedSequences w) (k : ℕ) :
    ((f - g : boundedSequences w) : ℕ → L) k = (f : ℕ → L) k - (g : ℕ → L) k := rfl

theorem nestedClosedBallsIntersect_normedUltrapower : NestedClosedBallsIntersect (NormedUltrapower w) := by
  classical
  intro c ρ hρ hc
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => (norm_nonneg _).trans (hc n)
  choose f hf using fun n => ultrapowerClass_surjective w (c n)
  let A : ℕ → Set ℕ := fun j =>
    {k | (w ((f (j + 1) : ℕ → L) k - (f j : ℕ → L) k) : ℝ) < ρ j + 1 / (j + 1)}
  have hA : ∀ j, ∀ᶠ k in hyperfilterNat, k ∈ A j := by
    intro j
    have h1 : ultralimNorm w (f (j + 1) - f j) ≤ ρ j := by
      rw [← norm_ultrapowerClass, ultrapowerClass_sub, hf, hf]; exact hc j
    have h2 : ultralimNorm w (f (j + 1) - f j) < ρ j + 1 / (j + 1) := by
      have : (0 : ℝ) < 1 / (j + 1) := by positivity
      linarith
    exact (tendsto_ultralimNorm w _).eventually (gt_mem_nhds h2)
  let N : ℕ → ℕ := fun k => Nat.findGreatest (fun n => ∀ j < n, k ∈ A j) k
  have hN : ∀ k j, j < N k → k ∈ A j := by
    intro k
    exact Nat.findGreatest_spec (P := fun n => ∀ j < n, k ∈ A j) (Nat.zero_le k)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  have hNge : ∀ k n, n ≤ k → (∀ j < n, k ∈ A j) → n ≤ N k :=
    fun k n h1 h2 => Nat.le_findGreatest h1 h2
  let x : ℕ → L := fun k => (f (N k) : ℕ → L) k
  have hx : ∀ n k, n ≤ N k → (w (x k - (f n : ℕ → L) k) : ℝ) ≤ ρ n + 1 / (n + 1) := by
    intro n k hn
    refine apply_sub_le_of_consecutive_le w (fun m => (f m : ℕ → L) k) n (by have := hρ0 n; positivity) (N k) hn ?_
    intro j hj1 hj2
    have h := hN k j hj2
    simp only [A, Set.mem_setOf_eq] at h
    refine h.le.trans (add_le_add (hρ hj1) ?_)
    gcongr
  obtain ⟨R0, hR0⟩ := (f 0).2
  have hxb : x ∈ boundedSequences w := by
    refine ⟨max (ρ 0 + 1) R0, fun k => ?_⟩
    have h1 := hx 0 k (Nat.zero_le _)
    have e : x k = (x k - (f 0 : ℕ → L) k) + (f 0 : ℕ → L) k := by ring
    rw [e]
    refine (apply_add_le_max w _ _).trans (max_le_max ?_ (hR0 k))
    simpa using h1
  refine ⟨ultrapowerClass w ⟨x, hxb⟩, fun n => ?_⟩
  have hm : ∀ m, ‖ultrapowerClass w ⟨x, hxb⟩ - c m‖ ≤ ρ m + 1 / (m + 1) := by
    intro m
    rw [← hf, ← ultrapowerClass_sub, norm_ultrapowerClass]
    apply ultralimNorm_le_of_eventually_le
    have hE : ∀ᶠ k in hyperfilterNat, m ≤ k ∧ ∀ j ∈ Finset.range m, k ∈ A j := by
      refine (Filter.eventually_ge_atTop m |>.filter_mono ?_).and
        ((Filter.eventually_all_finset _).2 fun j _ => hA j)
      exact (hyperfilter_le_cofinite).trans_eq Nat.cofinite_eq_atTop
    filter_upwards [hE] with k hk
    rw [coe_sub_apply]
    exact hx m k (hNge k m hk.1 fun j hj => hk.2 j (Finset.mem_range.2 hj))
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hε
  set m := max m0 n
  have hmn : n ≤ m := le_max_right _ _
  have h1 := hm m
  have h2 : ‖c m - c n‖ ≤ ρ n :=
    norm_sub_le_of_consecutive_le c n (hρ0 n) m hmn fun j hj _ => (hc j).trans (hρ hj)
  have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m0 : ℝ) + 1) := by
    gcongr; exact_mod_cast le_max_left m0 n
  have e : ultrapowerClass w ⟨x, hxb⟩ - c n = (ultrapowerClass w ⟨x, hxb⟩ - c m) + (c m - c n) := by ring
  rw [e]
  refine lt_of_le_of_lt ((norm_add_le_max _ _).trans (max_le_max h1 h2)) ?_
  rw [max_lt_iff]
  constructor
  · have := hρ hmn; linarith
  · linarith

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

end UltrapowerNestedBalls

section UltrapowerAlgClosed

open Filter Topology Polynomial
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

def constSeqHom : L →+* boundedSequences w where
  toFun a := ⟨fun _ => a, ⟨w a, fun _ => le_rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def ultrapowerClassHom : boundedSequences w →+* NormedUltrapower w :=
  (WithAbs.equiv (ultrapowerAbs w)).symm.toRingHom.comp (Ideal.Quotient.mk (nullIdeal w))

lemma ultrapowerClassHom_apply (f : boundedSequences w) : ultrapowerClassHom w f = ultrapowerClass w f := rfl

noncomputable def diagonalEmbedding : L →+* NormedUltrapower w := (ultrapowerClassHom w).comp (constSeqHom w)

lemma norm_diagonalEmbedding (a : L) : ‖diagonalEmbedding w a‖ = (w a : ℝ) := by
  show ‖ultrapowerClass w (constSeqHom w a)‖ = _
  rw [norm_ultrapowerClass]
  exact ultralimNorm_eq_of_tendsto w tendsto_const_nhds

def evalIndexHom (k : ℕ) : boundedSequences w →+* L := (Pi.evalRingHom (fun _ : ℕ => L) k).comp (boundedSequences w).subtype

lemma evalIndexHom_apply (k : ℕ) (f : boundedSequences w) : evalIndexHom w k f = (f : ℕ → L) k := rfl

lemma apply_root_le_of_coeff_le {d : ℕ} (b : ℕ → L) (y : L) (R : ℝ≥0) (hR : 1 ≤ R)
    (hb : ∀ i < d, w (b i) ≤ R) (hroot : y ^ d + ∑ i ∈ Finset.range d, b i * y ^ i = 0) :
    w y ≤ R := by
  by_contra h
  push_neg at h
  have hy1 : 1 < w y := lt_of_le_of_lt hR h
  have hy0 : 0 < w y := lt_trans zero_lt_one hy1
  have hlt : w (∑ i ∈ Finset.range d, b i * y ^ i) < w y ^ d := by
    apply Valuation.map_sum_lt w (pow_ne_zero _ hy0.ne')
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    calc w (b i) * w y ^ i ≤ R * w y ^ i := mul_le_mul_of_nonneg_right (hb i hi') (by positivity)
      _ < w y * w y ^ i := mul_lt_mul_of_pos_right h (pow_pos hy0 _)
      _ = w y ^ (i + 1) := by ring
      _ ≤ w y ^ d := pow_le_pow_right₀ hy1.le hi'
  have hlt' : w (∑ i ∈ Finset.range d, b i * y ^ i) < w (y ^ d) := by rw [map_pow]; exact hlt
  have := Valuation.map_add_eq_of_lt_left w hlt'
  rw [hroot, map_zero, map_pow] at this
  exact (pow_ne_zero _ hy0.ne') this.symm

theorem isAlgClosed_normedUltrapower [IsAlgClosed L] : IsAlgClosed (NormedUltrapower w) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hmon hirr
  set d := p.natDegree
  have hd : 0 < d := hmon.natDegree_pos.2 hirr.ne_one
  choose a ha using fun i => ultrapowerClass_surjective w (p.coeff i)
  choose Rb hRb using fun i => (a i).2
  let R : ℝ≥0 := ⟨1 + ∑ i ∈ Finset.range d, |Rb i|, by positivity⟩
  have hR1 : 1 ≤ R := by
    show (1 : ℝ) ≤ 1 + ∑ i ∈ Finset.range d, |Rb i|
    have : 0 ≤ ∑ i ∈ Finset.range d, |Rb i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hRa : ∀ i < d, ∀ k, w ((a i : ℕ → L) k) ≤ R := by
    intro i hi k
    rw [← NNReal.coe_le_coe]
    show (w ((a i : ℕ → L) k) : ℝ) ≤ 1 + ∑ i ∈ Finset.range d, |Rb i|
    have h1 : |Rb i| ≤ ∑ i ∈ Finset.range d, |Rb i| :=
      Finset.single_le_sum (f := fun i => |Rb i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 hi)
    linarith [hRb i k, le_abs_self (Rb i)]
  let q : ℕ → L[X] := fun k =>
    X ^ d + ∑ i ∈ Finset.range d, C ((a i : ℕ → L) k) * X ^ i
  have hsumdeg : ∀ k, (∑ i ∈ Finset.range d, C ((a i : ℕ → L) k) * X ^ i).degree <
      (X ^ d : L[X]).degree := by
    intro k
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  have hqdeg : ∀ k, (q k).degree ≠ 0 := by
    intro k
    simp only [q]
    rw [degree_add_eq_left_of_degree_lt (hsumdeg k), degree_X_pow]
    exact_mod_cast hd.ne'
  choose y hy using fun k => IsAlgClosed.exists_root (q k) (hqdeg k)
  have hyeq : ∀ k, y k ^ d + ∑ i ∈ Finset.range d, (a i : ℕ → L) k * y k ^ i = 0 := by
    intro k
    have := hy k
    simpa [q, IsRoot, eval_finset_sum] using this
  have hyb : y ∈ boundedSequences w := ⟨R, fun k => by
    exact_mod_cast apply_root_le_of_coeff_le w (fun i => (a i : ℕ → L) k) (y k) R hR1 (fun i hi => hRa i hi k)
      (hyeq k)⟩
  set Y : boundedSequences w := ⟨y, hyb⟩
  refine ⟨ultrapowerClass w Y, ?_⟩
  have hp : p = X ^ d + ∑ i ∈ Finset.range d, C (p.coeff i) * X ^ i := hmon.as_sum
  have hz : Y ^ d + ∑ i ∈ Finset.range d, a i * Y ^ i = 0 := by
    apply Subtype.ext; funext k
    have h2 : evalIndexHom w k (Y ^ d + ∑ i ∈ Finset.range d, a i * Y ^ i) = 0 := by
      simp only [map_add, map_sum, map_mul, map_pow, evalIndexHom_apply]; exact hyeq k
    exact h2
  have e : (ultrapowerClass w Y) ^ d + ∑ i ∈ Finset.range d, p.coeff i * (ultrapowerClass w Y) ^ i =
      ultrapowerClassHom w (Y ^ d + ∑ i ∈ Finset.range d, a i * Y ^ i) := by
    simp only [map_add, map_sum, map_mul, map_pow, ultrapowerClassHom_apply, ha]
  rw [hp, eval_add, eval_pow, eval_X, eval_finset_sum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [e, hz, map_zero]

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

end UltrapowerAlgClosed
