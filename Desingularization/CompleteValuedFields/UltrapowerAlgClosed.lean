module

public import Desingularization.CompleteValuedFields.NormedUltrapower
public import Desingularization.CompleteValuedFields.MaximalImmediateExtension
public import Mathlib.Analysis.Normed.Field.WithAbs

@[expose] public section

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
