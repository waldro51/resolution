module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section PurelyInseparableClosureApproximation

open Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_sub_le_max (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma norm_prod_sub_le_pow_card (β : F) (s : Multiset F) (hs : ∀ δ ∈ s, ‖δ‖ ≤ ‖β‖) :
    ‖(s.map (fun δ => β - δ)).prod‖ ≤ ‖β‖ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons δ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    refine mul_le_mul ?_ (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _)
      (norm_nonneg _)
    exact (norm_sub_le_max β δ).trans (max_le le_rfl (hs δ (Multiset.mem_cons_self _ _)))

lemma norm_prod_sub_sub_pow_mul_le (β : F) {r : ℝ} (hr : 0 ≤ r) (hrβ : r ≤ ‖β‖) (s : Multiset F)
    (hs : ∀ δ ∈ s, ‖δ‖ ≤ r) :
    ‖(s.map (fun δ => β - δ)).prod - β ^ Multiset.card s‖ * ‖β‖ ≤ ‖β‖ ^ Multiset.card s * r := by
  induction s using Multiset.induction_on with
  | empty => simpa using hr
  | cons δ s ih =>
    have hδ : ‖δ‖ ≤ r := hs δ (Multiset.mem_cons_self _ _)
    have hs' : ∀ x ∈ s, ‖x‖ ≤ r := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have ih := ih hs'
    have hQb := norm_prod_sub_le_pow_card β s fun x hx => (hs' x hx).trans hrβ
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set Q := (s.map (fun δ => β - δ)).prod
    set c := Multiset.card s
    have e : (β - δ) * Q - β ^ (c + 1) = β * (Q - β ^ c) - δ * Q := by ring
    rw [e]
    have h1 : ‖β * (Q - β ^ c)‖ ≤ ‖β‖ ^ c * r := by rw [norm_mul, mul_comm]; exact ih
    have h2 : ‖δ * Q‖ ≤ ‖β‖ ^ c * r := by
      rw [norm_mul, mul_comm]; exact mul_le_mul hQb hδ (norm_nonneg _) (by positivity)
    have h3 := (norm_sub_le_max (β * (Q - β ^ c)) (δ * Q)).trans (max_le h1 h2)
    calc ‖β * (Q - β ^ c) - δ * Q‖ * ‖β‖ ≤ ‖β‖ ^ c * r * ‖β‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = ‖β‖ ^ (c + 1) * r := by ring

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (t : ι → F) {M : ℝ} (hM : 0 < M)
    (h : ∀ i ∈ s, ‖t i‖ < M) : ‖∑ i ∈ s, t i‖ < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

def purelyInseparableClosure (K : Subfield F) : Subfield F where
  carrier := {x | ∃ e : ℕ, x ^ p ^ e ∈ K}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [mul_pow, pow_add, pow_mul, pow_mul' y]
    exact K.mul_mem (K.pow_mem ha _) (K.pow_mem hb _)
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [add_pow_char_pow, pow_add, pow_mul, pow_mul' y]
    exact K.add_mem (K.pow_mem ha _) (K.pow_mem hb _)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← zero_sub, sub_pow_char_pow, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    exact K.sub_mem K.zero_mem ha
  inv_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨a, by rw [inv_pow]; exact K.inv_mem ha⟩

variable {p}

lemma le_purelyInseparableClosure (K : Subfield F) : K ≤ purelyInseparableClosure p K := fun x hx => ⟨0, by simpa using hx⟩

lemma mem_purelyInseparableClosure_of_pow_mem {K : Subfield F} {x : F} (s : ℕ) (h : x ^ p ^ s ∈ purelyInseparableClosure p K) : x ∈ purelyInseparableClosure p K := by
  obtain ⟨e, he⟩ := h
  exact ⟨s + e, by rw [pow_add, pow_mul]; exact he⟩

end

lemma eval_mem_of_coeff_mem {F : Type u} [Field F] (S : Subfield F) (g : F[X]) (hg : ∀ n, g.coeff n ∈ S)
    {t : F} (ht : t ∈ S) : g.eval t ∈ S := by
  rw [eval_eq_sum_range]
  exact S.sum_mem fun i _ => S.mul_mem (hg i) (S.pow_mem ht i)

lemma prod_sub_eq_neg_one_pow_mul_prod {F : Type u} [CommRing F] (R : Multiset F) (t : F) :
    (R.map fun ρ => ρ - t).prod = (-1) ^ Multiset.card R * (R.map fun ρ => t - ρ).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    ring

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] {p : ℕ}
  [Fact p.Prime] [CharP F p]

lemma exists_mem_purelyInseparableClosure_norm_sub_pow_mul_le (K : Subfield F) (g : F[X]) (s : ℕ) (hg : g.Monic) (hdeg : g.natDegree = p ^ s)
    (hK : ∀ n, g.coeff n ∈ purelyInseparableClosure p K) (α : F) {r : ℝ} (hr : 0 ≤ r)
    (hroot : ∀ ρ ∈ g.roots, ‖α - ρ‖ ≤ r) (t : F) (ht : t ∈ purelyInseparableClosure p K) (hrt : r ≤ ‖α - t‖) :
    ∃ t' ∈ purelyInseparableClosure p K, ‖α - t'‖ ^ (p ^ s) * ‖α - t‖ ≤ ‖α - t‖ ^ (p ^ s) * r := by
  have hcard : Multiset.card g.roots = p ^ s := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hprod : (g.roots.map fun a => X - C a).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg IsAlgClosed.card_roots_eq_natDegree
  set β := α - t with hβ
  set γ := ((g.roots.map fun ρ => α - ρ).map fun δ => β - δ).prod with hγdef
  have hγ : γ = (-1) ^ (p ^ s) * g.eval t := by
    have e1 : γ = (g.roots.map fun ρ => ρ - t).prod := by
      rw [hγdef, Multiset.map_map]; congr 1; apply Multiset.map_congr rfl; intro ρ _
      simp only [Function.comp_apply, hβ]; ring
    have e2 : g.eval t = (g.roots.map fun ρ => t - ρ).prod := by
      conv_lhs => rw [← hprod]
      rw [eval_multiset_prod, Multiset.map_map]; congr 1; apply Multiset.map_congr rfl; intro ρ _
      simp
    rw [e1, e2, prod_sub_eq_neg_one_pow_mul_prod, hcard]
  have hγm : γ ∈ purelyInseparableClosure p K := by
    rw [hγ]
    exact (purelyInseparableClosure p K).mul_mem ((purelyInseparableClosure p K).pow_mem ((purelyInseparableClosure p K).neg_mem (purelyInseparableClosure p K).one_mem) _)
      (eval_mem_of_coeff_mem _ g hK ht)
  have hN : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq γ hN
  have hcm : c ∈ purelyInseparableClosure p K := mem_purelyInseparableClosure_of_pow_mem s (by rw [hc]; exact hγm)
  refine ⟨t + c, (purelyInseparableClosure p K).add_mem ht hcm, ?_⟩
  have e3 : α - (t + c) = β - c := by rw [hβ]; ring
  have e4 : ‖α - (t + c)‖ ^ (p ^ s) = ‖γ - β ^ Multiset.card (g.roots.map fun ρ => α - ρ)‖ := by
    rw [e3, ← norm_pow, sub_pow_char_pow, hc, Multiset.card_map, hcard, norm_sub_rev]
  rw [e4]
  have hs : ∀ δ ∈ g.roots.map (fun ρ => α - ρ), ‖δ‖ ≤ r := by
    intro δ hδ
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hδ
    exact hroot ρ hρ
  have := norm_prod_sub_sub_pow_mul_le β hr hrt _ hs
  rwa [Multiset.card_map, hcard] at this ⊢

lemma exists_near_mem_purelyInseparableClosure_of_natDegree_eq_pow (K : Subfield F) (g : F[X]) (s : ℕ) (hg : g.Monic) (hdeg : g.natDegree = p ^ s)
    (hK : ∀ n, g.coeff n ∈ purelyInseparableClosure p K) (α : F) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (hroot : ∀ ρ ∈ g.roots, ‖α - ρ‖ ≤ r) : ∃ t ∈ purelyInseparableClosure p K, ‖α - t‖ ≤ r' := by
  by_contra H
  push Not at H
  have hr' : 0 < r' := hr.trans_lt hrr
  set N := p ^ s with hNdef
  set θ := r / r' with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg hr hr'.le
  have hθ1 : θ < 1 := (div_lt_one hr').2 hrr
  have key : ∀ k : ℕ, ∃ t ∈ purelyInseparableClosure p K, ‖α - t‖ ^ N ≤ θ ^ k * ‖α‖ ^ N := by
    intro k
    induction k with
    | zero => exact ⟨0, (purelyInseparableClosure p K).zero_mem, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht, hb⟩ := ih
      have hlt := H t ht
      obtain ⟨t', ht', hb'⟩ := exists_mem_purelyInseparableClosure_norm_sub_pow_mul_le K g s hg hdeg hK α hr hroot t ht (hrr.le.trans hlt.le)
      refine ⟨t', ht', ?_⟩
      set u := ‖α - t‖
      have hu : 0 < u := hr'.trans hlt
      have h1 : ‖α - t'‖ ^ N ≤ u ^ N * θ := by
        have : ‖α - t'‖ ^ N ≤ u ^ N * r / u := by rw [le_div_iff₀ hu]; exact hb'
        refine this.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr hr' hlt.le) (by positivity)
      calc ‖α - t'‖ ^ N ≤ u ^ N * θ := h1
        _ ≤ θ ^ k * ‖α‖ ^ N * θ := mul_le_mul_of_nonneg_right hb hθ0
        _ = θ ^ (k + 1) * ‖α‖ ^ N := by ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < r' ^ N / (‖α‖ ^ N + 1) by positivity) hθ1
  obtain ⟨t, ht, hb⟩ := key k
  have h2 : θ ^ k * ‖α‖ ^ N < r' ^ N := by
    have := (lt_div_iff₀ (by positivity)).1 hk
    nlinarith [pow_nonneg hθ0 k, pow_nonneg (norm_nonneg α) N]
  have h4 : ‖α - t‖ < r' := lt_of_pow_lt_pow_left₀ N hr'.le (hb.trans_lt h2)
  exact lt_asymm h4 (H t ht)

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
lemma norm_natCast_eq_one_of_ne_zero (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (hn : (n : F) ≠ 0) :
    ‖(n : F)‖ = 1 := by
  have hp := (Fact.out : p.Prime)
  have h1 : (n : F) ^ p = (n : F) := by
    have : ZMod.castHom (dvd_refl p) F (n : ZMod p) = (n : F) := map_natCast _ n
    rw [← this, ← map_pow, ZMod.pow_card]
  have h2 : ‖(n : F)‖ ^ p = ‖(n : F)‖ := by rw [← norm_pow, h1]
  have hpos : 0 < ‖(n : F)‖ := norm_pos_iff.2 hn
  have h3 : ‖(n : F)‖ ^ (p - 1) = 1 := by
    have : ‖(n : F)‖ ^ (p - 1) * ‖(n : F)‖ = 1 * ‖(n : F)‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le, h2, one_mul]
    exact mul_right_cancel₀ hpos.ne' this
  exact (pow_eq_one_iff_of_nonneg hpos.le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 h3

omit [IsUltrametricDist F] in
lemma natCast_choose_pow_mul_pow_eq (s m : ℕ) : (((p ^ s * m).choose (p ^ s) : ℕ) : F) = (m : F) := by
  have hq : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos s
  have h1 : ((X + 1 : F[X]) ^ (p ^ s * m)) = expand F (p ^ s) ((X + 1) ^ m) := by
    rw [pow_mul, add_pow_char_pow, one_pow, map_pow, map_add, expand_X, map_one]
  have h2 := congrArg (fun q : F[X] => q.coeff (p ^ s)) h1
  simp only [coeff_X_add_one_pow, coeff_expand hq, dvd_refl, if_true, Nat.div_self hq,
    Nat.choose_one_right] at h2
  exact h2

lemma norm_add_eq_left_of_lt {a b : F} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le le_rfl h.le)
  · have := norm_sub_le_max (a + b) b
    rw [add_sub_cancel_right] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 h)

lemma norm_coeff_prod_X_sub_C_le_pow {r : ℝ} (hr : 0 ≤ r) (s : Multiset F) (hs : ∀ d ∈ s, ‖d‖ ≤ r) (k : ℕ) :
    ‖((s.map fun d => X - C d).prod).coeff k‖ ≤ r ^ (Multiset.card s - k) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k <;> simp [coeff_one]
  | cons d s ih =>
    have hd : ‖d‖ ≤ r := hs d (Multiset.mem_cons_self _ _)
    have ih := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set Q := (s.map fun d => X - C d).prod
    have hQdeg : Q.natDegree = Multiset.card s := natDegree_multiset_prod_X_sub_C_eq_card s
    rw [mul_comm]
    rcases k with _ | i
    · rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, norm_neg, norm_mul]
      calc ‖Q.coeff 0‖ * ‖d‖ ≤ r ^ (Multiset.card s - 0) * r :=
            mul_le_mul (ih 0) hd (norm_nonneg _) (by positivity)
        _ = r ^ (Multiset.card s + 1 - 0) := by simp [pow_succ]
    · rw [coeff_mul_X_sub_C]
      refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
      · simpa using ih i
      · by_cases hi : i + 1 ≤ Multiset.card s
        · rw [norm_mul]
          calc ‖Q.coeff (i + 1)‖ * ‖d‖ ≤ r ^ (Multiset.card s - (i + 1)) * r :=
                mul_le_mul (ih (i + 1)) hd (norm_nonneg _) (by positivity)
            _ = r ^ (Multiset.card s + 1 - (i + 1)) := by
                rw [← pow_succ]; congr 1; omega
        · have : Q.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [this, zero_mul, norm_zero]; positivity

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end PurelyInseparableClosureApproximation

section RootApproximation

open Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [IsUltrametricDist F] [Fact p.Prime] [CharP F p] in
lemma taylor_prod_X_sub_C (α : F) (R : Multiset F) :
    taylor α ((R.map fun ρ => X - C ρ).prod) =
      ((R.map fun ρ => ρ - α).map fun d => X - C d).prod := by
  induction R using Multiset.induction_on with
  | empty => simp [taylor_one]
  | cons a R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, taylor_mul, ih, map_sub, taylor_X, taylor_C]
    ring

omit [Fact p.Prime] [CharP F p] in
lemma norm_sub_le_of_hasseDeriv_eval_eq_zero (p : ℕ) [Fact p.Prime] [CharP F p] (f : F[X]) (hf : f.Monic) (α : F) {r : ℝ} (hr : 0 ≤ r)
    (hroot : ∀ ρ ∈ f.roots, ‖α - ρ‖ ≤ r) (hsplit : Multiset.card f.roots = f.natDegree)
    (j : ℕ) (hj : j ≤ f.natDegree) (hc : ((f.natDegree.choose j : ℕ) : F) ≠ 0) (ζ : F)
    (hζ : (Polynomial.hasseDeriv j f).eval ζ = 0) : ‖α - ζ‖ ≤ r := by
  by_contra hlt
  push Not at hlt
  set n := f.natDegree with hn
  set T := taylor α f with hTdef
  have hT : T = ((f.roots.map fun ρ => ρ - α).map fun d => X - C d).prod := by
    rw [hTdef, ← taylor_prod_X_sub_C]; congr 1
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hsplit).symm
  have hTb : ∀ k, ‖T.coeff k‖ ≤ r ^ (n - k) := by
    intro k
    have := norm_coeff_prod_X_sub_C_le_pow hr (f.roots.map fun ρ => ρ - α) ?_ k
    · rwa [Multiset.card_map, hsplit, ← hT] at this
    · intro d hd
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hd
      rw [norm_sub_rev]; exact hroot ρ hρ
  have hTn : T.coeff n = 1 := by
    have hm : ((f.roots.map fun ρ => ρ - α).map fun d => X - C d).prod.Monic :=
      monic_multiset_prod_of_monic _ _ (fun d _ => monic_X_sub_C d)
    have hd := natDegree_multiset_prod_X_sub_C_eq_card (f.roots.map fun ρ => ρ - α)
    rw [Multiset.card_map, hsplit] at hd
    have := hm.leadingCoeff
    rw [leadingCoeff, hd] at this
    rw [hT]; exact this
  set g := Polynomial.hasseDeriv j f with hg
  have hgc : ∀ i, (taylor α g).coeff i = ((i + j).choose i : F) * T.coeff (i + j) := by
    intro i
    rw [taylor_coeff, hTdef, taylor_coeff]
    have := congrArg (fun L => L f) (hasseDeriv_comp (R := F) i j)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [hg, this, eval_smul, nsmul_eq_mul]
  set Y := ζ - α with hYdef
  have hY : ‖Y‖ = ‖α - ζ‖ := norm_sub_rev _ _
  have hev : (taylor α g).eval Y = 0 := by
    rw [taylor_eval, hYdef, sub_add_cancel]; exact hζ
  have hdeg : (taylor α g).natDegree < n - j + 1 := by
    rw [natDegree_taylor]; exact Nat.lt_succ_of_le (natDegree_hasseDeriv_le f j)
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ] at hev
  have hcoef : (taylor α g).coeff (n - j) = ((n.choose j : ℕ) : F) := by
    rw [hgc, Nat.sub_add_cancel hj, Nat.choose_symm hj, hTn, mul_one]
  set top := (taylor α g).coeff (n - j) * Y ^ (n - j) with htopdef
  have htop : ‖top‖ = ‖Y‖ ^ (n - j) := by
    rw [htopdef, norm_mul, norm_pow, hcoef, norm_natCast_eq_one_of_ne_zero p hc, one_mul]
  have hYpos : 0 < ‖Y‖ := hY ▸ (hr.trans_lt hlt)
  have hrest : ‖∑ i ∈ Finset.range (n - j), (taylor α g).coeff i * Y ^ i‖ < ‖Y‖ ^ (n - j) := by
    apply norm_sum_lt_of_forall_lt _ _ (by positivity)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hgc, norm_mul, norm_mul, norm_pow]
    have h1 : ‖((i + j).choose i : F)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (R := F) _
    have h2 : ‖T.coeff (i + j)‖ ≤ r ^ (n - (i + j)) := hTb _
    have h3 : r ^ (n - (i + j)) * ‖Y‖ ^ i < ‖Y‖ ^ (n - j) := by
      have : n - j = (n - (i + j)) + i := by omega
      rw [this, pow_add]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hY ▸ hlt) hr (by omega)) (by positivity)
    calc ‖((i + j).choose i : F)‖ * ‖T.coeff (i + j)‖ * ‖Y‖ ^ i
        ≤ 1 * r ^ (n - (i + j)) * ‖Y‖ ^ i := by gcongr
      _ < _ := by rw [one_mul]; exact h3
  have hfin := norm_add_eq_left_of_lt (a := top) (hrest.trans_le htop.ge)
  rw [add_comm] at hev
  rw [hev, norm_zero, htop] at hfin
  exact absurd hfin.symm (pow_pos hYpos _).ne'

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] {p : ℕ}
  [Fact p.Prime] [CharP F p]

theorem exists_near_mem_purelyInseparableClosure_of_roots_near (K : Subfield F) (f : F[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hK : ∀ n, f.coeff n ∈ K) (α : F) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r < r')
    (hroot : ∀ ρ ∈ f.roots, ‖α - ρ‖ ≤ r) : ∃ t ∈ purelyInseparableClosure p K, ‖α - t‖ ≤ r' := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨s, m, hnm, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hdeg.ne' p hp.ne_one
  set n := f.natDegree with hn
  have hsn : p ^ s ≤ n := by
    rw [hm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by simp [h] at hm; omega)
  set j := n - p ^ s with hj
  have hjn : j ≤ n := Nat.sub_le _ _
  have hsplit : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  set c : F := ((n.choose j : ℕ) : F) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, hj, Nat.choose_symm hsn, hm, natCast_choose_pow_mul_pow_eq]
    exact fun h => hnm ((CharP.cast_eq_zero_iff F p m).1 h)
  set g0 := Polynomial.hasseDeriv j f with hg0
  have hg0c : ∀ i, g0.coeff i = ((i + j).choose j : F) * f.coeff (i + j) := fun i => by
    rw [hg0, hasseDeriv_coeff]
  have hg0top : g0.coeff (p ^ s) = c := by
    rw [hg0c, show p ^ s + j = n by omega, hf.coeff_natDegree, mul_one]
  have hg0deg : g0.natDegree = p ^ s :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_hasseDeriv_le f j).trans (by omega))
      (by rw [hg0top]; exact hc)
  set g := C c⁻¹ * g0 with hgdef
  have hgdeg : g.natDegree = p ^ s := by rw [hgdef, natDegree_C_mul (inv_ne_zero hc), hg0deg]
  have hgm : g.Monic := by
    rw [Monic, leadingCoeff, hgdeg, hgdef, coeff_C_mul, hg0top, inv_mul_cancel₀ hc]
  have hgK : ∀ i, g.coeff i ∈ purelyInseparableClosure p K := by
    intro i
    apply le_purelyInseparableClosure K
    rw [hgdef, coeff_C_mul, hg0c]
    exact K.mul_mem (K.inv_mem (natCast_mem K _)) (K.mul_mem (natCast_mem K _) (hK _))
  have hgroot : ∀ ρ ∈ g.roots, ‖α - ρ‖ ≤ r := by
    intro ρ hρ
    have h1 := isRoot_of_mem_roots hρ
    rw [IsRoot, hgdef, eval_mul, eval_C] at h1
    have h2 : g0.eval ρ = 0 := (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hc)
    exact norm_sub_le_of_hasseDeriv_eval_eq_zero p f hf α hr hroot hsplit j hjn hc ρ h2
  exact exists_near_mem_purelyInseparableClosure_of_natDegree_eq_pow K g s hgm hgdeg hgK α hr hrr hgroot

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end RootApproximation

section SpectralNorm

open Polynomial IntermediateField
open scoped Cardinal

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {P : Type u} [NormedField P] [Algebra K P]

lemma norm_eq_spectralValue_minpoly (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (y : P) (hy : IsIntegral K y) :
    ‖y‖ = spectralValue (minpoly K y) := by
  have : FiniteDimensional K K⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have : Algebra.IsAlgebraic K K⟮y⟯ := Algebra.IsAlgebraic.of_finite K _
  let f : AbsoluteValue K⟮y⟯ ℝ :=
    { toFun := fun z => ‖(z : P)‖
      map_mul' := fun a b => by simp
      nonneg' := fun _ => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : P) b }
  have h := spectralNorm_unique_field_norm_ext (f := f) (fun c => hK c)
    (AdjoinSimple.gen K y)
  simpa [f, spectralNorm, IntermediateField.minpoly_gen] using h

lemma norm_adjoinSimple_algHom_apply_eq (hK : ∀ c : K, ‖algebraMap K P c‖ = ‖c‖) (α : P) (hα : IsIntegral K α)
    (σ : K⟮α⟯ →ₐ[K] P) (z : K⟮α⟯) : ‖σ z‖ = ‖(z : P)‖ := by
  have : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα
  have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  rw [norm_eq_spectralValue_minpoly hK _ (hz.map σ), show (z : P) = K⟮α⟯.val z from rfl,
    norm_eq_spectralValue_minpoly hK _ (hz.map (K⟮α⟯.val)),
    minpoly.algHom_eq σ σ.injective, minpoly.algHom_eq _ (K⟮α⟯.val).injective]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_le_one_of_eval_eq_zero_of_monic (f : P[X]) (hf : f.Monic) (hc : ∀ i, ‖f.coeff i‖ ≤ 1) (y : P)
    (hy : f.eval y = 0) : ‖y‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hdeg : f.natDegree < f.natDegree + 1 := Nat.lt_succ_self _
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, hf.coeff_natDegree, one_mul] at hy
  have hy1 : 0 < ‖y‖ := one_pos.trans h
  have hrest : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * y ^ i‖ < ‖y ^ f.natDegree‖ := by
    rw [norm_pow]
    apply norm_sum_lt_of_forall_lt _ _ (by positivity)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    calc ‖f.coeff i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ i := by gcongr; exact hc i
      _ < ‖y‖ ^ f.natDegree := by rw [one_mul]; exact pow_lt_pow_right₀ h hi
  have := norm_add_eq_left_of_lt (a := y ^ f.natDegree) hrest
  rw [add_comm, hy, norm_zero, norm_pow] at this
  exact absurd this.symm (pow_pos hy1 _).ne'

variable {K : Type u} [Field K] [Algebra K P]

lemma norm_eq_one_of_isIntegral_of_ne_zero (hK : ∀ c : K, ‖algebraMap K P c‖ ≤ 1) (y : P) (hy : IsIntegral K y)
    (hy0 : y ≠ 0) : ‖y‖ = 1 := by
  have key : ∀ z : P, IsIntegral K z → ‖z‖ ≤ 1 := by
    intro z hz
    refine norm_le_one_of_eval_eq_zero_of_monic ((minpoly K z).map (algebraMap K P)) ((minpoly.monic hz).map _)
      (fun i => by rw [coeff_map]; exact hK _) z ?_
    rw [eval_map_algebraMap, minpoly.aeval]
  have h1 := key y hy
  have hinv : IsIntegral K y⁻¹ := (hy.isAlgebraic.inv).isIntegral
  have h2 := key y⁻¹ hinv
  rw [norm_inv] at h2
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have : 1 ≤ ‖y‖ := by
    by_contra hlt
    push Not at hlt
    have := one_lt_inv₀ hpos |>.2 hlt
    linarith
  linarith

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end SpectralNorm
