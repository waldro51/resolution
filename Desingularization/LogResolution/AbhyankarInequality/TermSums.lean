module

public import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions

@[expose] public section

section LeadingTerms

open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DistinctValueTermSum
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

lemma ne_zero_of_mem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {t : Ω}
    (ht : t ∈ T) : t ≠ 0 := fun h => hT.2.1 (h ▸ ht)

lemma valuation_pos {x : Ω} (hx : x ≠ 0) : 0 < w x := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hx)

lemma div_mem_of_valuation_eq {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T)
    {s t : Ω} (hs : s ∈ T) (ht : t ∈ T) (h : w s = w t) : s / t ∈ κ := by
  have ht0 := ne_zero_of_mem hT ht
  have hm : s * t⁻¹ ∈ T := hT.2.2.1 s hs _ (hT.2.2.2.1 t ht)
  have h1 : w (s * t⁻¹) = 1 := by
    rw [map_mul, map_inv₀, h, mul_inv_cancel₀ ((w.ne_zero_iff).2 ht0)]
  rw [div_eq_mul_inv]; exact hT.2.2.2.2 _ hm h1

lemma valuation_eq_of_valuation_sub_lt {a t : Ω} (h : w (a - t) < w a) : w t = w a :=
  Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact h)

lemma exists_mem_eq_or_leading_term_of_hasLeadingTerms {κ L : IntermediateField k Ω} {T₀ T : Set Ω} (hT : IsTermSystem w κ T)
    (hsub : T₀ ⊆ T) (hL : T₀ ⊆ (L : Set Ω)) (hlead : HasLeadingTerms w T₀ L) :
    ∀ (n : ℕ) (S : Finset Ω), S.card ≤ n → (↑S : Set Ω) ⊆ T → ∀ (f : Ω → Ω), (∀ x ∈ S, f x ∈ L) →
      ∀ l' ∈ L, ∃ l ∈ L, l' + ∑ x ∈ S, f x * x = l ∨
        ∃ t ∈ T, t ∉ T₀ ∧ w (l' + ∑ x ∈ S, f x * x - l - t) < w t := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS _ f _ l' hl'
    refine ⟨l', hl', Or.inl ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)]; simp
  | succ n ih =>
    intro S hS hST f hf l' hl'
    by_cases hz : ∀ x ∈ S, f x = 0
    · refine ⟨l', hl', Or.inl ?_⟩
      rw [Finset.sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul]), add_zero]
    push Not at hz
    obtain ⟨x₁, hx₁S, hfx₁⟩ := hz
    obtain ⟨xs, hxsS, hmax⟩ := S.exists_max_image (fun x => w (f x * x)) ⟨x₁, hx₁S⟩
    have hx0 : ∀ x ∈ S, x ≠ 0 := fun x hx => ne_zero_of_mem hT (hST hx)
    set M := w (f xs * xs) with hM
    have hMpos : 0 < M := lt_of_lt_of_le (valuation_pos (mul_ne_zero hfx₁ (hx0 x₁ hx₁S))) (hmax x₁ hx₁S)
    have hPf : ∀ x ∈ S, w (f x * x) = M → f x ≠ 0 := by
      intro x _ hP h0; rw [h0, zero_mul, map_zero] at hP; exact hMpos.ne' hP.symm
    have hu : ∀ x ∈ S, w (f x * x) = M → ∃ u ∈ T₀, w (f x - u) < w (f x) :=
      fun x hx hP => hlead _ (hf x hx) (hPf x hx hP)
    choose! u huT huw using hu
    have hfs : f xs ≠ 0 := hPf xs hxsS rfl
    have hus : u xs ∈ T₀ := huT xs hxsS rfl
    have hus0 : u xs ≠ 0 := ne_zero_of_mem hT (hsub hus)
    have huval : ∀ x ∈ S, w (f x * x) = M → w (u x * x) = M := by
      intro x hx hP; rw [map_mul, valuation_eq_of_valuation_sub_lt (huw x hx hP), ← map_mul, hP]
    set e : Ω → Ω := fun x => if w (f x * x) = M then u x * x else 0 with he
    set σ := ∑ x ∈ S, e x with hσ
    by_cases hσL : σ ∈ L
    · set g : Ω → Ω := fun x => if w (f x * x) = M then f x - f xs * u x / u xs else f x with hg
      have hgx : ∀ x, g x * x = f x * x - f xs / u xs * e x := by
        intro x; simp only [hg, he]; split_ifs <;> field_simp <;> ring
      have hid : l' + ∑ x ∈ S, f x * x = (l' + f xs * σ / u xs) + ∑ x ∈ S.erase xs, g x * x := by
        have h1 := (Finset.add_sum_erase S (fun x => f x * x) hxsS).symm
        have h2 : σ = e xs + ∑ x ∈ S.erase xs, e x := (Finset.add_sum_erase S e hxsS).symm
        have h3 : e xs = u xs * xs := by simp only [he]; exact if_pos hM.symm
        rw [h1, h2, h3]
        simp only [hgx, Finset.sum_sub_distrib, ← Finset.mul_sum]
        field_simp; ring
      have hgL : ∀ x ∈ S.erase xs, g x ∈ L := by
        intro x hx
        have hxS := Finset.mem_of_mem_erase hx
        simp only [hg]; split_ifs with hP
        · exact L.sub_mem (hf x hxS) (L.div_mem (L.mul_mem (hf xs hxsS) (hL (huT x hxS hP))) (hL hus))
        · exact hf x hxS
      have hl'' : l' + f xs * σ / u xs ∈ L :=
        L.add_mem hl' (L.div_mem (L.mul_mem (hf xs hxsS) hσL) (hL hus))
      have hcard : (S.erase xs).card ≤ n := by
        rw [Finset.card_erase_of_mem hxsS]; omega
      obtain ⟨l, hl, hres⟩ := ih (S.erase xs) hcard
        (fun x hx => hST (Finset.mem_of_mem_erase hx)) g hgL _ hl''
      exact ⟨l, hl, by rw [hid]; exact hres⟩
    · have hσ0 : σ ≠ 0 := fun h => hσL (h ▸ L.zero_mem)
      have hts : u xs * xs ∈ T := hT.2.2.1 _ (hsub hus) _ (hST hxsS)
      have hts0 : u xs * xs ≠ 0 := mul_ne_zero hus0 (hx0 xs hxsS)
      set c := ∑ x ∈ S, e x / (u xs * xs) with hc
      have hcκ : c ∈ κ := by
        refine IntermediateField.sum_mem κ (fun x hx => ?_)
        simp only [he]; split_ifs with hP
        · exact div_mem_of_valuation_eq hT (hT.2.2.1 _ (hsub (huT x hx hP)) _ (hST hx)) hts
            (by rw [huval x hx hP, huval xs hxsS rfl])
        · rw [zero_div]; exact κ.zero_mem
      have hσc : σ = u xs * xs * c := by
        rw [hc, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [mul_div_cancel₀ _ hts0]
      have hc0 : c ≠ 0 := fun h => hσ0 (by rw [hσc, h, mul_zero])
      have hcT := hT.1 c hcκ hc0
      have hσT : σ ∈ T := hσc ▸ hT.2.2.1 _ hts _ hcT.2
      have hσw : w σ = M := by rw [hσc, map_mul, hcT.1, mul_one, huval xs hxsS rfl]
      refine ⟨l', hl', Or.inr ⟨σ, hσT, fun h => hσL (hL h), ?_⟩⟩
      have hdiff : l' + ∑ x ∈ S, f x * x - l' - σ = ∑ x ∈ S, (f x * x - e x) := by
        rw [hσ, Finset.sum_sub_distrib]; ring
      rw [hdiff, hσw]
      refine Valuation.map_sum_lt w hMpos.ne' (fun x hx => ?_)
      simp only [he]; split_ifs with hP
      · rw [← sub_mul, map_mul, ← hP, map_mul]
        exact mul_lt_mul_of_pos_right (huw x hx hP) (valuation_pos (hx0 x hx))
      · rw [sub_zero]; exact lt_of_le_of_ne (hmax x hx) hP

end Desingularization.LogResolution.Henselization.DistinctValueTermSum

end LeadingTerms

section DistinctValueTermSum

open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DistinctValueTermSum
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable (w) in
def IsDistinctValueTermSum (T : Set Ω) (r : Ω) : Prop :=
  ∃ s : Finset Ω, (↑s : Set Ω) ⊆ T ∧ (∀ t ∈ s, ∀ t' ∈ s, w t = w t' → t = t') ∧ r = ∑ t ∈ s, t

open Classical in
lemma valuation_injOn_insert {s : Finset Ω} {x : Ω} (hinj : ∀ a ∈ s, ∀ b ∈ s, w a = w b → a = b)
    (hx : ∀ b ∈ s, w b ≠ w x) : ∀ a ∈ insert x s, ∀ b ∈ insert x s, w a = w b → a = b := by
  classical
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact absurd hab.symm (hx b hb)
  · exact absurd hab (hx a ha)
  · exact hinj a ha b hb hab

lemma isDistinctValueTermSum_zero (T : Set Ω) : IsDistinctValueTermSum w T 0 := ⟨∅, by simp, by simp, by simp⟩

lemma isDistinctValueTermSum_add_mem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r t : Ω}
    (hr : IsDistinctValueTermSum w T r) (ht : t ∈ T) : IsDistinctValueTermSum w T (r + t) := by
  classical
  obtain ⟨s, hsT, hinj, rfl⟩ := hr
  by_cases h : ∃ s₀ ∈ s, w s₀ = w t
  · obtain ⟨s₀, hs₀, hw₀⟩ := h
    have hs₀T := hsT hs₀
    have hs₀0 := ne_zero_of_mem hT hs₀T
    have hq : t / s₀ ∈ κ := div_mem_of_valuation_eq hT ht hs₀T hw₀.symm
    have hsplit : ∑ x ∈ s, x = s₀ + ∑ x ∈ s.erase s₀, x := (Finset.add_sum_erase s _ hs₀).symm
    have herase_ne : ∀ b ∈ s.erase s₀, w b ≠ w s₀ := by
      intro b hb hbw
      exact (Finset.ne_of_mem_erase hb) (hinj b (Finset.mem_of_mem_erase hb) s₀ hs₀ hbw)
    have hinj' : ∀ a ∈ s.erase s₀, ∀ b ∈ s.erase s₀, w a = w b → a = b :=
      fun a ha b hb => hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hsubT : (↑(s.erase s₀) : Set Ω) ⊆ T :=
      fun x hx => hsT (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx))
    by_cases hc : s₀ + t = 0
    · refine ⟨s.erase s₀, hsubT, hinj', ?_⟩
      rw [hsplit, add_assoc, add_comm (∑ x ∈ s.erase s₀, x), ← add_assoc, hc, zero_add]
    · have hfac : s₀ + t = s₀ * (1 + t / s₀) := by field_simp
      have h1q : 1 + t / s₀ ≠ 0 := fun h0 => hc (by rw [hfac, h0, mul_zero])
      have hcT := hT.1 _ (κ.add_mem κ.one_mem hq) h1q
      have hnT : s₀ + t ∈ T := hfac ▸ hT.2.2.1 _ hs₀T _ hcT.2
      have hnw : w (s₀ + t) = w s₀ := by rw [hfac, map_mul, hcT.1, mul_one]
      have hnot : s₀ + t ∉ s.erase s₀ := fun hm => herase_ne _ hm hnw
      refine ⟨insert (s₀ + t) (s.erase s₀), ?_,
        valuation_injOn_insert hinj' (fun b hb => hnw ▸ herase_ne b hb), ?_⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hnT hsubT
      · rw [Finset.sum_insert hnot, hsplit]; ring
  · push Not at h
    have hnot : t ∉ s := fun hm => h t hm rfl
    refine ⟨insert t s, ?_, valuation_injOn_insert hinj h, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset ht hsT
    · rw [Finset.sum_insert hnot, add_comm]

lemma isDistinctValueTermSum_add_sum {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {ι : Type*}
    (F : Finset ι) (g : ι → Ω) (hg : ∀ i ∈ F, g i ∈ T) {r : Ω} (hr : IsDistinctValueTermSum w T r) :
    IsDistinctValueTermSum w T (r + ∑ i ∈ F, g i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hr
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, add_comm (g a), ← add_assoc]
    exact isDistinctValueTermSum_add_mem hT (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      (hg a (Finset.mem_insert_self a F))

lemma isDistinctValueTermSum_sum {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {ι : Type*}
    (F : Finset ι) (g : ι → Ω) (hg : ∀ i ∈ F, g i ∈ T) : IsDistinctValueTermSum w T (∑ i ∈ F, g i) := by
  simpa using isDistinctValueTermSum_add_sum hT F g hg (isDistinctValueTermSum_zero T)

lemma isDistinctValueTermSum_add {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r r' : Ω}
    (hr : IsDistinctValueTermSum w T r) (hr' : IsDistinctValueTermSum w T r') : IsDistinctValueTermSum w T (r + r') := by
  obtain ⟨s, hsT, _, rfl⟩ := hr'
  exact isDistinctValueTermSum_add_sum hT s id (fun i hi => hsT hi) hr

lemma isDistinctValueTermSum_mul {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r r' : Ω}
    (hr : IsDistinctValueTermSum w T r) (hr' : IsDistinctValueTermSum w T r') : IsDistinctValueTermSum w T (r * r') := by
  obtain ⟨s, hsT, _, rfl⟩ := hr
  obtain ⟨s', hsT', _, rfl⟩ := hr'
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact isDistinctValueTermSum_sum hT _ _ (fun i hi => hT.2.2.1 _ (hsT (Finset.mem_product.1 hi).1) _
    (hsT' (Finset.mem_product.1 hi).2))

lemma isDistinctValueTermSum_of_mem_adjoin {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r : Ω}
    (hr : r ∈ Algebra.adjoin k T) : IsDistinctValueTermSum w T r := by
  refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
    (fun x y _ _ hx hy => ?_) hr
  · simpa using isDistinctValueTermSum_add_mem hT (isDistinctValueTermSum_zero T) hx
  · by_cases hc : c = 0
    · rw [hc, map_zero]; exact isDistinctValueTermSum_zero T
    · have h0 : algebraMap k Ω c ≠ 0 := (map_ne_zero _).2 hc
      simpa using isDistinctValueTermSum_add_mem hT (isDistinctValueTermSum_zero T) (hT.1 _ (κ.algebraMap_mem c) h0).2
  · exact isDistinctValueTermSum_add hT hx hy
  · exact isDistinctValueTermSum_mul hT hx hy

lemma exists_mem_valuation_sub_lt_of_isDistinctValueTermSum {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r : Ω}
    (hr : IsDistinctValueTermSum w T r) (h0 : r ≠ 0) : ∃ t ∈ T, w (r - t) < w r := by
  classical
  obtain ⟨s, hsT, hinj, rfl⟩ := hr
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact h0 (by simp)
  obtain ⟨t, hts, hmax⟩ := s.exists_max_image (fun x => w x) hne
  have ht0 := ne_zero_of_mem hT (hsT hts)
  have hlt : w (∑ x ∈ s, x - t) < w t := by
    rw [← Finset.add_sum_erase s _ hts, add_sub_cancel_left]
    refine Valuation.map_sum_lt w ((w.ne_zero_iff).2 ht0) (fun x hx => ?_)
    refine lt_of_le_of_ne (hmax x (Finset.mem_of_mem_erase hx)) (fun h => ?_)
    exact (Finset.ne_of_mem_erase hx) (hinj x (Finset.mem_of_mem_erase hx) t hts h)
  have hweq : w (∑ x ∈ s, x) = w t := Valuation.map_eq_of_sub_lt w hlt
  exact ⟨t, hsT hts, hweq ▸ hlt⟩

end Desingularization.LogResolution.Henselization.DistinctValueTermSum

end DistinctValueTermSum

section TermApproximation

open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DistinctValueTermSum
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

lemma exists_mem_algebraAdjoin_valuation_div_sub_lt {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {a s : Ω}
    (ha : a ∈ Algebra.adjoin k T) (hs : s ∈ Algebra.adjoin k T) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r ∈ Algebra.adjoin k T, w (a / s - r) < ε := by
  by_cases hs0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, by rw [hs0, div_zero, sub_zero, map_zero]; exact hε⟩
  by_cases ha0 : a = 0
  · exact ⟨0, Subalgebra.zero_mem _, by rw [ha0, zero_div, sub_zero, map_zero]; exact hε⟩
  obtain ⟨t, htT, hlt⟩ := exists_mem_valuation_sub_lt_of_isDistinctValueTermSum hT (isDistinctValueTermSum_of_mem_adjoin hT hs) hs0
  have ht0 := ne_zero_of_mem hT htT
  have hwt : w t = w s := valuation_eq_of_valuation_sub_lt hlt
  set q := 1 - s * t⁻¹ with hq
  have hqmem : q ∈ Algebra.adjoin k T :=
    Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (Subalgebra.mul_mem _ hs (Algebra.subset_adjoin (hT.2.2.2.1 t htT)))
  have hwq : w q < 1 := by
    have hq' : q = (t - s) * t⁻¹ := by rw [hq]; field_simp
    have hws : 0 < w s := valuation_pos hs0
    rw [hq', map_mul, map_inv₀, Valuation.map_sub_swap, hwt, mul_inv_lt_iff₀ hws, one_mul]
    exact hlt
  have hwa : 0 < w a := valuation_pos ha0
  have hws : 0 < w s := valuation_pos hs0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos hε hws) hwa) hwq
  set G := ∑ i ∈ Finset.range N, q ^ i with hG
  have hGmem : G ∈ Algebra.adjoin k T :=
    Subalgebra.sum_mem _ (fun i _ => Subalgebra.pow_mem _ hqmem i)
  have hgeom : G * (s * t⁻¹) = 1 - q ^ N := by
    have h := geom_sum_mul q N
    have hq1 : q - 1 = -(s * t⁻¹) := by rw [hq]; ring
    rw [← hG, hq1] at h
    linear_combination -h
  refine ⟨a * t⁻¹ * G, Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ha
    (Algebra.subset_adjoin (hT.2.2.2.1 t htT))) hGmem, ?_⟩
  have hid : a / s - a * t⁻¹ * G = a * q ^ N / s := by
    have h2 : a * t⁻¹ * G = a * (G * (s * t⁻¹)) / s := by field_simp
    rw [h2, hgeom]; field_simp; ring
  rw [hid, map_div₀, map_mul, map_pow, div_lt_iff₀ hws]
  rw [lt_div_iff₀ hwa] at hN
  calc w a * w q ^ N = w q ^ N * w a := mul_comm _ _
    _ < ε * w s := hN

lemma exists_mem_algebraAdjoin_valuation_sub_lt {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k T) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r ∈ Algebra.adjoin k T, w (x - r) < ε := by
  obtain ⟨a, ha, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  exact exists_mem_algebraAdjoin_valuation_div_sub_lt hT ha hs ε hε

end Desingularization.LogResolution.Henselization.DistinctValueTermSum

end TermApproximation

section TermSums

open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.DistinctValueTermSum

theorem termSpanBestApproximation_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOn k Ω w) : TermSpanBestApproximation k Ω w := by
  intro κ₀ κ L T₀ T _h₀ hT hsub hL hlead a ha
  obtain ⟨c, hcT, rfl⟩ := Submodule.mem_span_set.1 ha
  have hsum : (c.sum fun mi r => r • mi) = 0 + ∑ x ∈ c.support, ((c x : L) : Ω) * x := by
    rw [zero_add, Finsupp.sum]; rfl
  rw [hsum]
  exact exists_mem_eq_or_leading_term_of_hasLeadingTerms hT hsub hL hlead _ c.support le_rfl hcT (fun x => ((c x : L) : Ω))
    (fun x _ => (c x).2) 0 L.zero_mem

theorem termSumsDense_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOn k Ω w) : TermSumsDense k Ω w := by
  intro κ E T hT hE
  have key : ∀ a ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ r ∈ Algebra.adjoin k T, w (a - r) < ε := by
    intro a ha ε hε
    have ha' : a ∈ Desingularization.henselization w (IntermediateField.adjoin k T) := by
      rw [← hE]; exact ha
    obtain ⟨c, hc, hac⟩ := ha'.2 ε hε
    obtain ⟨r, hr, hcr⟩ := exists_mem_algebraAdjoin_valuation_sub_lt hT hc ε hε
    refine ⟨r, hr, ?_⟩
    have : a - r = (a - c) + (c - r) := by ring
    rw [this]; exact Valuation.map_add_lt w hac hcr
  refine ⟨fun a ha ha0 => ?_, fun a ha ε hε => ?_⟩
  · obtain ⟨r, hr, har⟩ := key a ha (w a) (valuation_pos ha0)
    have hwr : w r = w a := valuation_eq_of_valuation_sub_lt har
    have hr0 : r ≠ 0 := fun h => by rw [h, map_zero] at hwr; exact (valuation_pos ha0).ne' hwr.symm
    obtain ⟨t, htT, hrt⟩ := exists_mem_valuation_sub_lt_of_isDistinctValueTermSum hT (isDistinctValueTermSum_of_mem_adjoin hT hr) hr0
    refine ⟨t, htT, ?_⟩
    have : a - t = (a - r) + (r - t) := by ring
    rw [this]; exact Valuation.map_add_lt w har (hwr ▸ hrt)
  · obtain ⟨r, hr, har⟩ := key a ha ε hε
    obtain ⟨s, hsT, hinj, rfl⟩ := isDistinctValueTermSum_of_mem_adjoin hT hr
    exact ⟨s, hsT, hinj, har⟩

end Desingularization.LogResolution.Henselization

end TermSums
