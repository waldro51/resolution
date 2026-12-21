module

public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick

@[expose] public section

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
