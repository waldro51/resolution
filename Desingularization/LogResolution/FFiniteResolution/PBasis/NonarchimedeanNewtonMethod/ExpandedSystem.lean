module

public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.NNReal.Basic

@[expose] public section

section ContractingMapIteration

section SupValuationClosure

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable {E : Type*} [Field E] (w : Valuation E ℝ≥0)

theorem valuation_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → E) (B : ι → ℝ≥0) (d : ℝ≥0)
    (ha : ∀ i ∈ s, w (a i) ≤ B i) (hb : ∀ i ∈ s, w (b i) ≤ B i) (hd : ∀ i ∈ s, w (a i - b i) ≤ B i * d) :
    w (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ (∏ i ∈ s, B i) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_prod]
      calc w (a j - b j) * ∏ i ∈ s, w (a i) ≤ (B j * d) * ∏ i ∈ s, B i :=
            mul_le_mul' (hd j (by simp)) (Finset.prod_le_prod' fun i hi => ha i (by simp [hi]))
        _ = B j * (∏ i ∈ s, B i) * d := by ring
    · rw [map_mul]
      calc w (b j) * w (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ B j * ((∏ i ∈ s, B i) * d) :=
            mul_le_mul' (hb j (by simp)) (ih (fun i hi => ha i (by simp [hi])) (fun i hi => hb i (by simp [hi]))
              (fun i hi => hd i (by simp [hi])))
        _ = B j * (∏ i ∈ s, B i) * d := by ring

theorem valuation_pow_sub_pow_le (a b : E) (B d : ℝ≥0) (ha : w a ≤ B) (hb : w b ≤ B) (hd : w (a - b) ≤ B * d) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ B ^ k * d := by
  have := valuation_prod_sub_prod_le w (Finset.range k) (fun _ => a) (fun _ => b) (fun _ => B) d (fun _ _ => ha) (fun _ _ => hb)
    (fun _ _ => hd)
  simpa [Finset.prod_const, Finset.card_range] using this

theorem valuation_prod_le {ι : Type*} (s : Finset ι) (a : ι → E) (B : ι → ℝ≥0) (ha : ∀ i ∈ s, w (a i) ≤ B i) :
    w (∏ i ∈ s, a i) ≤ ∏ i ∈ s, B i := by
  rw [map_prod]; exact Finset.prod_le_prod' ha

noncomputable def supValuation {σ : Type*} [Fintype σ] (V : σ → E) : ℝ≥0 := Finset.univ.sup fun i => w (V i)

theorem le_supValuation {σ : Type*} [Fintype σ] (V : σ → E) (i : σ) : w (V i) ≤ supValuation w V :=
  Finset.le_sup (f := fun i => w (V i)) (Finset.mem_univ i)

theorem supValuation_le {σ : Type*} [Fintype σ] {V : σ → E} {c : ℝ≥0} (h : ∀ i, w (V i) ≤ c) : supValuation w V ≤ c :=
  Finset.sup_le fun i _ => h i

theorem supValuation_sub_le_max {σ : Type*} [Fintype σ] (U V W : σ → E) : supValuation w (U - W) ≤ max (supValuation w (U - V)) (supValuation w (V - W)) :=
  supValuation_le w fun i => by
    have : U i - W i = (U i - V i) + (V i - W i) := by ring
    simp only [Pi.sub_apply, this]
    exact (Valuation.map_add _ _ _).trans (max_le_max (le_supValuation w (U - V) i) (le_supValuation w (V - W) i))

theorem supValuation_sub_comm {σ : Type*} [Fintype σ] (U V : σ → E) : supValuation w (U - V) = supValuation w (V - U) := by
  unfold supValuation; congr 1; funext i; simp [Valuation.map_sub_swap]

def closure (S : Set E) : Set E := {a | InValuationClosure w {a} S}

theorem mem_closure_iff {S : Set E} {a : E} : a ∈ closure w S ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ S, w (a - b) < ε := by
  simp [closure, InValuationClosure]

theorem subset_closure (S : Set E) : S ⊆ closure w S := fun a ha => (mem_closure_iff w).2 fun ε hε => ⟨a, ha, by simpa using hε⟩

theorem mem_closure_of_mem_closure_closure {S : Set E} {a : E} (h : a ∈ closure w (closure w S)) : a ∈ closure w S := by
  rw [mem_closure_iff] at h ⊢
  intro ε hε
  obtain ⟨b, hb, hab⟩ := h ε hε
  obtain ⟨c, hc, hbc⟩ := (mem_closure_iff w).1 hb ε hε
  refine ⟨c, hc, ?_⟩
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact (Valuation.map_add _ _ _).trans_lt (max_lt hab hbc)

theorem closure_mono {S T : Set E} (h : S ⊆ T) : closure w S ⊆ closure w T := fun a ha => (mem_closure_iff w).2 fun ε hε => by
  obtain ⟨b, hb, h'⟩ := (mem_closure_iff w).1 ha ε hε; exact ⟨b, h hb, h'⟩

theorem add_mem_closure (R : Subring E) {a a' : E} (ha : a ∈ closure w R) (ha' : a' ∈ closure w R) : a + a' ∈ closure w R := by
  rw [mem_closure_iff] at *
  intro ε hε
  obtain ⟨b, hb, h1⟩ := ha ε hε
  obtain ⟨b', hb', h2⟩ := ha' ε hε
  refine ⟨b + b', R.add_mem hb hb', ?_⟩
  have : a + a' - (b + b') = (a - b) + (a' - b') := by ring
  rw [this]; exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)

theorem neg_mem_closure (R : Subring E) {a : E} (ha : a ∈ closure w R) : -a ∈ closure w R := by
  rw [mem_closure_iff] at *
  intro ε hε
  obtain ⟨b, hb, h1⟩ := ha ε hε
  refine ⟨-b, R.neg_mem hb, ?_⟩
  have : -a - -b = -(a - b) := by ring
  rw [this, Valuation.map_neg]; exact h1

theorem mul_mem_closure (R : Subring E) {a a' : E} (ha : a ∈ closure w R) (ha' : a' ∈ closure w R) : a * a' ∈ closure w R := by
  rw [mem_closure_iff] at *
  intro ε hε
  set M : ℝ≥0 := max (max (w a) (w a')) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  set η : ℝ≥0 := min ε 1 / M with hη
  have hη0 : 0 < η := div_pos (lt_min hε one_pos) hM0
  have hηM : η * M = min ε 1 := by rw [hη, div_mul_cancel₀ _ hM0.ne']
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hM0]; exact (min_le_right _ _).trans hM1
  obtain ⟨b, hb, h1⟩ := ha η hη0
  obtain ⟨b', hb', h2⟩ := ha' η hη0
  refine ⟨b * b', R.mul_mem hb hb', ?_⟩
  have e : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  have hwb : w b ≤ M := by
    have : b = a - (a - b) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact h1.le.trans (hη1.trans hM1)
  have hwa' : w a' ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]
    calc w (a - b) * w a' ≤ w (a - b) * M := mul_le_mul' le_rfl hwa'
      _ < η * M := mul_lt_mul_of_pos_right h1 hM0
      _ = min ε 1 := hηM
      _ ≤ ε := min_le_left _ _
  · rw [map_mul]
    calc w b * w (a' - b') ≤ M * w (a' - b') := mul_le_mul' hwb le_rfl
      _ < M * η := mul_lt_mul_of_pos_left h2 hM0
      _ = min ε 1 := by rw [mul_comm]; exact hηM
      _ ≤ ε := min_le_left _ _

theorem inv_mem_closure (K : Subfield E) {a : E} (ha : a ∈ closure w K) : a⁻¹ ∈ closure w K := by
  by_cases h0 : a = 0
  · subst h0; simpa using subset_closure w _ K.zero_mem
  rw [mem_closure_iff] at *
  intro ε hε
  have hwa : 0 < w a := by simpa [pos_iff_ne_zero] using h0
  obtain ⟨b, hb, h1⟩ := ha (min (w a) (ε * w a ^ 2)) (lt_min hwa (mul_pos hε (pow_pos hwa 2)))
  have hba : w b = w a := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]; exact h1.trans_le (min_le_left _ _)
  have hb0 : b ≠ 0 := by intro hb0; rw [hb0, map_zero] at hba; exact hwa.ne' hba.symm
  refine ⟨b⁻¹, K.inv_mem hb, ?_⟩
  have e : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [e, map_div₀, map_mul, hba, Valuation.map_sub_swap]
  rw [div_lt_iff₀ (by positivity)]
  calc w (a - b) < ε * w a ^ 2 := h1.trans_le (min_le_right _ _)
    _ = ε * (w a * w a) := by ring

def closureSubring (R : Subring E) : Subring E where
  carrier := closure w R
  zero_mem' := subset_closure w _ R.zero_mem
  one_mem' := subset_closure w _ R.one_mem
  add_mem' := add_mem_closure w R
  neg_mem' := neg_mem_closure w R
  mul_mem' := mul_mem_closure w R

def closureSubfield (K : Subfield E) : Subfield E where
  toSubring := closureSubring w K.toSubring
  inv_mem' := fun _ ha => inv_mem_closure w K ha

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end SupValuationClosure

section ContractingMapIteration

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

theorem le_of_forall_pos_le_max {a b : ℝ≥0} (h : ∀ η : ℝ≥0, 0 < η → a ≤ max η b) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  have := h c (lt_of_le_of_lt (by positivity) hbc)
  rw [max_eq_left hbc.le] at this
  exact absurd this (not_le.2 hca)

theorem exists_div_two_pow_lt (r η : ℝ≥0) (hη : 0 < η) : ∃ K : ℕ, r / 2 ^ K < η := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (r / η) (by norm_num : (1 : ℝ≥0) < 2)
  refine ⟨K, ?_⟩
  rw [div_lt_iff₀ (pow_pos (by norm_num) _)]
  rw [div_lt_iff₀ hη] at hK
  rwa [mul_comm]

theorem eq_zero_of_forall_le_div_two_pow {a r : ℝ≥0} (h : ∀ k : ℕ, a ≤ r / 2 ^ k) : a = 0 := by
  by_contra h0
  obtain ⟨K, hK⟩ := exists_div_two_pow_lt r a (pos_iff_ne_zero.2 h0)
  exact absurd (h K) (not_le.2 hK)

section
variable {E : Type*} [Field E] (w : Valuation E ℝ≥0)

theorem supValuation_zero_le {σ : Type*} [Fintype σ] (c : ℝ≥0) : supValuation w (0 : σ → E) ≤ c := supValuation_le w fun i => by simp

theorem exists_apply_eq_self_mem_closure_of_contracting {σ : Type*} [Fintype σ] (hc : IsCompleteValuation w) (Ψ : (σ → E) → (σ → E)) (x0 X0 : σ → E)
    (r ε : ℝ≥0) (hε : ε ≤ r) (hX0 : supValuation w (X0 - x0) ≤ r)
    (hcon : ∀ X X', supValuation w (X - x0) ≤ r → supValuation w (X' - x0) ≤ r → supValuation w (Ψ X - Ψ X') ≤ supValuation w (X - X') / 2)
    (hfix : supValuation w (Ψ x0 - x0) ≤ ε) (S : Set E) (hS0 : ∀ i, X0 i ∈ S)
    (hSΨ : ∀ X, (∀ i, X i ∈ S) → ∀ i, Ψ X i ∈ S) :
    ∃ X, Ψ X = X ∧ supValuation w (X - x0) ≤ ε ∧ ∀ i, X i ∈ closure w S := by
  set seq : ℕ → σ → E := fun k => Ψ^[k] X0 with hseq
  have hsucc : ∀ k, seq (k + 1) = Ψ (seq k) := fun k => Function.iterate_succ_apply' Ψ k X0
  have h00 : supValuation w (x0 - x0) ≤ r := by rw [sub_self]; exact supValuation_zero_le w r
  have hball : ∀ X, supValuation w (X - x0) ≤ r → supValuation w (Ψ X - x0) ≤ r := fun X hX =>
    (supValuation_sub_le_max w _ (Ψ x0) _).trans (max_le ((hcon X x0 hX h00).trans ((div_le_self (by positivity) (by norm_num)).trans hX))
      (hfix.trans hε))
  have hin : ∀ k, supValuation w (seq k - x0) ≤ r := by
    intro k; induction k with
    | zero => simpa [hseq] using hX0
    | succ k ih => rw [hsucc]; exact hball _ ih
  have hstep : ∀ k, supValuation w (seq (k + 1) - seq k) ≤ r / 2 ^ k := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, div_one]
      refine (supValuation_sub_le_max w _ x0 _).trans (max_le (hin 1) ?_)
      rw [supValuation_sub_comm]; exact hin 0
    | succ k ih =>
      have h := hcon (seq (k + 1)) (seq k) (hin _) (hin _)
      rw [← hsucc (k + 1), ← hsucc k] at h
      refine h.trans ?_
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right ih (by norm_num)
  have hcau : ∀ k l, k ≤ l → supValuation w (seq l - seq k) ≤ r / 2 ^ k := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => rw [sub_self]; exact supValuation_zero_le w _
    | succ l hkl ih =>
      refine (supValuation_sub_le_max w _ (seq l) _).trans (max_le ((hstep l).trans ?_) ih)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) hkl)
  have hcoord : ∀ i, ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ m ≥ N, ∀ n ≥ N, w (seq m i - seq n i) < η := by
    intro i η hη
    obtain ⟨K, hK⟩ := exists_div_two_pow_lt r η hη
    refine ⟨K, fun m hm n hn => ?_⟩
    have e : seq m i - seq n i = (seq m i - seq K i) + (seq K i - seq n i) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · exact ((le_supValuation w (seq m - seq K) i).trans (hcau K m hm)).trans_lt hK
    · rw [Valuation.map_sub_swap]; exact ((le_supValuation w (seq n - seq K) i).trans (hcau K n hn)).trans_lt hK
  choose X hX using fun i => hc (fun k => seq k i) (hcoord i)
  have hXk : ∀ k, supValuation w (X - seq k) ≤ r / 2 ^ k := by
    intro k
    refine supValuation_le w fun i => le_of_forall_pos_le_max fun η hη => ?_
    obtain ⟨N, hN⟩ := hX i η hη
    have e : X i - seq k i = (X i - seq (max N k) i) + (seq (max N k) i - seq k i) := by ring
    simp only [Pi.sub_apply, e]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [Valuation.map_sub_swap]; exact (hN _ (le_max_left _ _)).le
    · exact (le_supValuation w (seq (max N k) - seq k) i).trans (hcau k _ (le_max_right _ _))
  have hXin : supValuation w (X - x0) ≤ r :=
    (supValuation_sub_le_max w _ (seq 0) _).trans (max_le (by simpa using hXk 0) (hin 0))
  have hfx : Ψ X = X := by
    funext i
    rw [← sub_eq_zero, ← Valuation.zero_iff w]
    apply eq_zero_of_forall_le_div_two_pow (r := r) fun k => ?_
    have e : Ψ X i - X i = (Ψ X i - Ψ (seq k) i) + (seq (k + 1) i - X i) := by rw [hsucc]; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · refine (le_supValuation w (Ψ X - Ψ (seq k)) i).trans ((hcon _ _ hXin (hin k)).trans ?_)
      refine (div_le_div_of_nonneg_right (hXk k) (by norm_num)).trans ?_
      exact div_le_self (by positivity) (by norm_num)
    · rw [Valuation.map_sub_swap]
      refine (le_supValuation w (X - seq (k + 1)) i).trans ((hXk (k + 1)).trans ?_)
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  refine ⟨X, hfx, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have h1 : supValuation w (X - x0) ≤ max (supValuation w (X - x0) / 2) ε := by
      calc supValuation w (X - x0) ≤ max (supValuation w (Ψ X - Ψ x0)) (supValuation w (Ψ x0 - x0)) := by
            conv_lhs => rw [← hfx]
            exact supValuation_sub_le_max w _ _ _
        _ ≤ max (supValuation w (X - x0) / 2) ε := max_le_max (hcon _ _ hXin h00) hfix
    rcases le_max_iff.1 h1 with h | h
    · have hpos : 0 < supValuation w (X - x0) := lt_of_le_of_lt (by positivity) hlt
      have : supValuation w (X - x0) / 2 < supValuation w (X - x0) := NNReal.half_lt_self hpos.ne'
      exact absurd h (not_le.2 this)
    · exact absurd h (not_le.2 hlt)
  · intro i
    have hS : ∀ k, ∀ j, seq k j ∈ S := by
      intro k; induction k with
      | zero => simpa [hseq] using hS0
      | succ k ih => rw [hsucc]; exact hSΨ _ ih
    refine (mem_closure_iff w).2 fun η hη => ?_
    obtain ⟨K, hK⟩ := exists_div_two_pow_lt r η hη
    exact ⟨seq K i, hS K i, ((le_supValuation w (X - seq K) i).trans (hXk K)).trans_lt hK⟩

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end ContractingMapIteration

end ContractingMapIteration

section TruncatedExpansion

open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {Jc : Type*} [Fintype Jc] (eI : Jc → α ⊕ β → ℕ) (ex : kst → Jc → kst) (c0 : α → K0) (alK : kst → K0)

noncomputable def truncatedExpansion : ℕ → kst → MvPolynomial β K0
  | 0, c => C (alK c)
  | n + 1, c => ∑ I : Jc,
      (∏ i, (Sum.elim (fun i => C (c0 i)) (fun k => X k) i : MvPolynomial β K0) ^ eI I i) *
        truncatedExpansion n (ex c I) ^ p

def taylorPoint (U : β → E) : α ⊕ β → E := Sum.elim (fun i => (c0 i : E)) U

variable {p K0 eI ex c0 alK}

theorem aeval_truncatedExpansion_zero (U : β → E) (c : kst) : aeval U (truncatedExpansion p K0 eI ex c0 alK 0 c) = (alK c : E) := by
  simp [truncatedExpansion]; rfl

theorem aeval_truncatedExpansion_succ (U : β → E) (n : ℕ) (c : kst) : aeval U (truncatedExpansion p K0 eI ex c0 alK (n + 1) c) =
    ∑ I : Jc, (∏ i, taylorPoint K0 c0 U i ^ eI I i) * aeval U (truncatedExpansion p K0 eI ex c0 alK n (ex c I)) ^ p := by
  simp only [truncatedExpansion, map_sum, map_mul, map_prod, map_pow]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i with
  | inl i => simp [taylorPoint]; rfl
  | inr k => simp [taylorPoint]

variable (w : Valuation E ℝ≥0)

theorem valuation_taylorPoint_le_one {U : β → E} (h0 : ∀ i, w (c0 i : E) ≤ 1) (hU : ∀ k, w (U k) ≤ 1) (i : α ⊕ β) :
    w (taylorPoint K0 c0 U i) ≤ 1 := by
  cases i with
  | inl i => exact h0 i
  | inr k => exact hU k

theorem valuation_prod_taylorPoint_pow_le_one {U : β → E} (h0 : ∀ i, w (c0 i : E) ≤ 1) (hU : ∀ k, w (U k) ≤ 1) (I : Jc) :
    w (∏ i, taylorPoint K0 c0 U i ^ eI I i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (valuation_taylorPoint_le_one w h0 hU i) _

theorem valuation_aeval_truncatedExpansion_le_one (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1) {U : β → E} (hU : ∀ k, w (U k) ≤ 1)
    (n : ℕ) (c : kst) : w (aeval U (truncatedExpansion p K0 eI ex c0 alK n c)) ≤ 1 := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero]; exact h1 c
  | succ n ih =>
    rw [aeval_truncatedExpansion_succ]
    refine Valuation.map_sum_le w fun I _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (valuation_prod_taylorPoint_pow_le_one w h0 hU I) (pow_le_one' (ih _) _)

theorem valuation_prod_taylorPoint_pow_sub_le (h0 : ∀ i, w (c0 i : E) ≤ 1) {U U' : β → E} (hU : ∀ k, w (U k) ≤ 1) (hU' : ∀ k, w (U' k) ≤ 1)
    {d : ℝ≥0} (hd : ∀ k, w (U k - U' k) ≤ d) (I : Jc) :
    w (∏ i, taylorPoint K0 c0 U i ^ eI I i - ∏ i, taylorPoint K0 c0 U' i ^ eI I i) ≤ d := by
  have := valuation_prod_sub_prod_le w Finset.univ (fun i => taylorPoint K0 c0 U i ^ eI I i) (fun i => taylorPoint K0 c0 U' i ^ eI I i)
    (fun _ => 1) d (fun i _ => by rw [map_pow]; exact pow_le_one' (valuation_taylorPoint_le_one w h0 hU i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (valuation_taylorPoint_le_one w h0 hU' i) _) (fun i _ => by
      have h := valuation_pow_sub_pow_le w (taylorPoint K0 c0 U i) (taylorPoint K0 c0 U' i) 1 d (valuation_taylorPoint_le_one w h0 hU i) (valuation_taylorPoint_le_one w h0 hU' i) (by
        cases i with
        | inl i => simp [taylorPoint]
        | inr k => simpa [taylorPoint] using hd k) (eI I i)
      simpa using h)
  simpa using this

theorem valuation_aeval_truncatedExpansion_sub_le (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1) {U U' : β → E}
    (hU : ∀ k, w (U k) ≤ 1) (hU' : ∀ k, w (U' k) ≤ 1) {d : ℝ≥0} (hd : ∀ k, w (U k - U' k) ≤ d) (n : ℕ) (c : kst) :
    w (aeval U (truncatedExpansion p K0 eI ex c0 alK n c) - aeval U' (truncatedExpansion p K0 eI ex c0 alK n c)) ≤ d := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero, aeval_truncatedExpansion_zero, sub_self, map_zero]; exact zero_le
  | succ n ih =>
    rw [aeval_truncatedExpansion_succ, aeval_truncatedExpansion_succ, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun I _ => ?_
    set a := ∏ i, taylorPoint K0 c0 U i ^ eI I i
    set a' := ∏ i, taylorPoint K0 c0 U' i ^ eI I i
    set b := aeval U (truncatedExpansion p K0 eI ex c0 alK n (ex c I))
    set b' := aeval U' (truncatedExpansion p K0 eI ex c0 alK n (ex c I))
    have e : a * b ^ p - a' * b' ^ p = (a - a') * b ^ p + a' * (b ^ p - b' ^ p) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w (a - a') * w b ^ p ≤ d * 1 :=
            mul_le_mul' (valuation_prod_taylorPoint_pow_sub_le w h0 hU hU' hd I) (pow_le_one' (valuation_aeval_truncatedExpansion_le_one w h1 h0 hU n _) _)
        _ = d := mul_one d
    · rw [map_mul]
      have h2 := valuation_pow_sub_pow_le w b b' 1 d (valuation_aeval_truncatedExpansion_le_one w h1 h0 hU n _) (valuation_aeval_truncatedExpansion_le_one w h1 h0 hU' n _)
        (by simpa using ih (ex c I)) p
      calc w a' * w (b ^ p - b' ^ p) ≤ 1 * d := mul_le_mul' (valuation_prod_taylorPoint_pow_le_one w h0 hU' I) (by simpa using h2)
        _ = d := one_mul d

theorem aeval_truncatedExpansion_mem (S : Subring E) (h1 : ∀ c, (alK c : E) ∈ S) (h0 : ∀ i, (c0 i : E) ∈ S) {U : β → E}
    (hU : ∀ k, U k ∈ S) (n : ℕ) (c : kst) : aeval U (truncatedExpansion p K0 eI ex c0 alK n c) ∈ S := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero]; exact h1 c
  | succ n ih =>
    rw [aeval_truncatedExpansion_succ]
    refine S.sum_mem fun I _ => S.mul_mem (S.prod_mem fun i _ => S.pow_mem ?_ _) (S.pow_mem (ih _) _)
    cases i with
    | inl i => exact h0 i
    | inr k => exact hU k

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end TruncatedExpansion

section ExpandedSystem

open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {Jc : Type*} [Fintype Jc] (eI : Jc → α ⊕ β → ℕ) (ex : kst → Jc → kst) (c0 : α → K0) (alK : kst → K0)
variable {γ J : Type*} [Fintype γ] [DecidableEq γ] [Fintype J]
variable (P : γ ⊕ β → J → MvPolynomial γ kst) (T : J → K0)

noncomputable def expandedPolynomial (n : ℕ) (j : γ ⊕ β) (I : J) : MvPolynomial (γ ⊕ β) K0 :=
  ∑ m ∈ (P j I).support, rename Sum.inr (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m)) *
    rename Sum.inl (monomial m (1 : K0))

noncomputable def systemRightSide (n : ℕ) (j : γ ⊕ β) : MvPolynomial (γ ⊕ β) K0 :=
  ∑ I, C (T I) * expandedPolynomial p K0 eI ex c0 alK P n j I ^ p

variable {p K0 eI ex c0 alK P T}

theorem aeval_expandedPolynomial (V : γ ⊕ β → E) (n : ℕ) (j : γ ⊕ β) (I : J) :
    aeval V (expandedPolynomial p K0 eI ex c0 alK P n j I) = ∑ m ∈ (P j I).support,
      aeval (fun k => V (Sum.inr k)) (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m)) *
        ∏ i ∈ m.support, V (Sum.inl i) ^ m i := by
  simp only [expandedPolynomial, map_sum, map_mul, aeval_rename, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rfl

theorem aeval_systemRightSide (V : γ ⊕ β → E) (n : ℕ) (j : γ ⊕ β) :
    aeval V (systemRightSide p K0 eI ex c0 alK P T n j) = ∑ I, (T I : E) * aeval V (expandedPolynomial p K0 eI ex c0 alK P n j I) ^ p := by
  simp only [systemRightSide, map_sum, map_mul, map_pow, aeval_C]
  rfl

theorem pderiv_systemRightSide [CharP E p] (n : ℕ) (j k : γ ⊕ β) : pderiv k (systemRightSide p K0 eI ex c0 alK P T n j) = 0 := by
  have hp0 : (p : MvPolynomial (γ ⊕ β) K0) = 0 := by
    have h : (p : K0) = 0 := by
      apply Subtype.ext
      simp [CharP.cast_eq_zero E p]
    rw [← map_natCast (C : K0 →+* MvPolynomial (γ ⊕ β) K0), h, map_zero]
  simp only [systemRightSide, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero, nsmul_eq_mul, hp0, zero_mul,
    smul_zero]

theorem aeval_systemRightSide_mem (S : Subring E) (hT : ∀ I, (T I : E) ∈ S) (h1 : ∀ c, (alK c : E) ∈ S)
    (h0 : ∀ i, (c0 i : E) ∈ S) {V : γ ⊕ β → E} (hV : ∀ l, V l ∈ S) (n : ℕ) (j : γ ⊕ β) :
    aeval V (systemRightSide p K0 eI ex c0 alK P T n j) ∈ S := by
  rw [aeval_systemRightSide]
  refine S.sum_mem fun I _ => S.mul_mem (hT I) (S.pow_mem ?_ _)
  rw [aeval_expandedPolynomial]
  exact S.sum_mem fun m _ => S.mul_mem (aeval_truncatedExpansion_mem S h1 h0 (fun k => hV _) n _)
    (S.prod_mem fun i _ => S.pow_mem (hV _) _)

variable (w : Valuation E ℝ≥0)

theorem valuation_prod_pow_le_of_sum_le {V : γ ⊕ β → E} {B : ℝ≥0} (hB : 1 ≤ B) (hV : ∀ i, w (V (Sum.inl i)) ≤ B) {Dm : ℕ} (m : γ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ Dm) : w (∏ i ∈ m.support, V (Sum.inl i) ^ m i) ≤ B ^ Dm := by
  refine (valuation_prod_le w m.support _ (fun i => B ^ m i) fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hV i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hB hm

theorem valuation_prod_pow_sub_prod_pow_le {V V' : γ ⊕ β → E} {B d : ℝ≥0} (hB : 1 ≤ B) (hV : ∀ i, w (V (Sum.inl i)) ≤ B)
    (hV' : ∀ i, w (V' (Sum.inl i)) ≤ B) (hd : ∀ l, w (V l - V' l) ≤ d) {Dm : ℕ} (m : γ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ Dm) :
    w (∏ i ∈ m.support, V (Sum.inl i) ^ m i - ∏ i ∈ m.support, V' (Sum.inl i) ^ m i) ≤ B ^ Dm * d := by
  refine (valuation_prod_sub_prod_le w m.support _ _ (fun i => B ^ m i) d (fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hV i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hV' i) _) (fun i _ => valuation_pow_sub_pow_le w _ _ B d (hV i) (hV' i)
      ((hd _).trans (le_mul_of_one_le_left zero_le hB)) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (pow_le_pow_right₀ hB hm) le_rfl

variable (Dm : ℕ) (hdeg : ∀ j I, ∀ m ∈ (P j I).support, ∑ i ∈ m.support, m i ≤ Dm)
include hdeg

theorem valuation_aeval_expandedPolynomial_sub_le (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1) {V V' : γ ⊕ β → E} {B d : ℝ≥0}
    (hB : 1 ≤ B) (hVX : ∀ i, w (V (Sum.inl i)) ≤ B) (hVU : ∀ k, w (V (Sum.inr k)) ≤ 1)
    (hVX' : ∀ i, w (V' (Sum.inl i)) ≤ B) (hVU' : ∀ k, w (V' (Sum.inr k)) ≤ 1) (hd : ∀ l, w (V l - V' l) ≤ d)
    (n : ℕ) (j : γ ⊕ β) (I : J) :
    w (aeval V (expandedPolynomial p K0 eI ex c0 alK P n j I) - aeval V' (expandedPolynomial p K0 eI ex c0 alK P n j I)) ≤ B ^ Dm * d := by
  rw [aeval_expandedPolynomial, aeval_expandedPolynomial, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun m hm => ?_
  set a := aeval (fun k => V (Sum.inr k)) (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m))
  set a' := aeval (fun k => V' (Sum.inr k)) (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m))
  set b := ∏ i ∈ m.support, V (Sum.inl i) ^ m i
  set b' := ∏ i ∈ m.support, V' (Sum.inl i) ^ m i
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w (a - a') * w b ≤ d * B ^ Dm :=
          mul_le_mul' (valuation_aeval_truncatedExpansion_sub_le w h1 h0 hVU hVU' (fun k => hd _) n _) (valuation_prod_pow_le_of_sum_le w hB hVX m (hdeg j I m hm))
      _ = B ^ Dm * d := mul_comm _ _
  · rw [map_mul]
    calc w a' * w (b - b') ≤ 1 * (B ^ Dm * d) :=
          mul_le_mul' (valuation_aeval_truncatedExpansion_le_one w h1 h0 hVU' n _) (valuation_prod_pow_sub_prod_pow_le w hB hVX hVX' hd m (hdeg j I m hm))
      _ = B ^ Dm * d := one_mul _

theorem valuation_aeval_systemRightSide_sub_le [Fact p.Prime] [CharP E p] (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1)
    {Tb : ℝ≥0} (hT : ∀ I, w (T I : E) ≤ Tb) {V V' : γ ⊕ β → E} {B d : ℝ≥0}
    (hB : 1 ≤ B) (hVX : ∀ i, w (V (Sum.inl i)) ≤ B) (hVU : ∀ k, w (V (Sum.inr k)) ≤ 1)
    (hVX' : ∀ i, w (V' (Sum.inl i)) ≤ B) (hVU' : ∀ k, w (V' (Sum.inr k)) ≤ 1) (hd : ∀ l, w (V l - V' l) ≤ d)
    (n : ℕ) (j : γ ⊕ β) :
    w (aeval V (systemRightSide p K0 eI ex c0 alK P T n j) - aeval V' (systemRightSide p K0 eI ex c0 alK P T n j)) ≤ Tb * (B ^ Dm * d) ^ p := by
  rw [aeval_systemRightSide, aeval_systemRightSide, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
  exact mul_le_mul' (hT I) (pow_le_pow_left' (valuation_aeval_expandedPolynomial_sub_le w Dm hdeg h1 h0 hB hVX hVU hVX' hVU' hd n j I) _)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

end ExpandedSystem
