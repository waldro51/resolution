import Desingularization.LogResolution.AbhyankarInequality.KrasnerLemma

section HenselRoot

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.HenselLemma
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_eq_coeff_zero_add_mul (H : Polynomial Ω) (d : Ω) :
    H.eval d = H.coeff 0 + d * (H.coeff 1 + d * (divX (divX H)).eval d) := by
  conv_lhs => rw [← X_mul_divX_add H, ← X_mul_divX_add (divX H)]
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX]
  ring

theorem root_unique_of_sub_lt (G : Polynomial Ω) (θ θ' : Ω) (hG : ∀ i, w (G.coeff i) ≤ 1) (hθ : w θ ≤ 1)
    (h0 : G.eval θ = 0) (h0' : G.eval θ' = 0) (hlt : w (θ' - θ) < w ((derivative G).eval θ)) :
    θ' = θ := by
  by_contra hne
  have hd : θ' - θ ≠ 0 := sub_ne_zero.2 hne
  set H := taylor θ G
  have hH : H.eval (θ' - θ) = 0 := by rw [taylor_eval, sub_add_cancel, h0']
  rw [eval_eq_coeff_zero_add_mul, taylor_coeff_zero, taylor_coeff_one, h0, zero_add] at hH
  have h2 := (mul_eq_zero.1 hH).resolve_left hd
  have h1le : w ((derivative G).eval θ) ≤ 1 := by
    rw [← taylor_coeff_one]; exact valuation_taylor_coeff_le_one G θ hG hθ 1
  have hdle : w (θ' - θ) ≤ 1 := (hlt.trans_le h1le).le
  have hq : w ((divX (divX H)).eval (θ' - θ)) ≤ 1 :=
    valuation_eval_le_one _ _ (fun i => by rw [coeff_divX, coeff_divX]; exact valuation_taylor_coeff_le_one G θ hG hθ _) hdle
  have e : (derivative G).eval θ = -((θ' - θ) * (divX (divX H)).eval (θ' - θ)) :=
    eq_neg_of_add_eq_zero_left h2
  rw [e, Valuation.map_neg, map_mul] at hlt
  exact absurd hlt (not_lt.2 (mul_le_of_le_one_right' hq))

theorem isIntegral_of_eval_eq_zero (E : IntermediateField k Ω) (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ E)
    (hG0 : G ≠ 0) {x : Ω} (hx : G.eval x = 0) : IsIntegral E x := by
  have hl : G ∈ lifts (algebraMap E Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  replace hq : q.map (algebraMap E Ω) = G := hq
  have hq0 : q ≠ 0 := by rintro rfl; exact hG0 (by rw [← hq, Polynomial.map_zero])
  exact (show IsAlgebraic E x from ⟨q, hq0, by rw [aeval_def, eval₂_eq_eval_map, hq, hx]⟩).isIntegral

theorem exists_root_mem_henselization [IsAlgClosed Ω] (hHBasic : HenselizationBasicProperties k Ω w) (hNP : NewtonPolygonRootCount Ω w) (hHIso : HenselizationHasIsometricConjugates k Ω w)
    (F : IntermediateField k Ω) (G : Polynomial Ω) (θ₀ : Ω)
    (hG : ∀ i, G.coeff i ∈ Desingularization.henselization w F ∧ w (G.coeff i) ≤ 1) (hθ₀ : θ₀ ∈ Desingularization.henselization w F)
    (hw0 : w θ₀ ≤ 1) (hlt : w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2) :
    ∃ θ ∈ Desingularization.henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀) ∧
      w (θ - θ₀) * w ((derivative G).eval θ₀) = w (G.eval θ₀) := by
  classical
  set h0 := G.eval θ₀ with hh0
  set h1 := (derivative G).eval θ₀ with hh1
  have h1pos : 0 < w h1 := pos_iff_ne_zero.2 fun h => by rw [h] at hlt; simp at hlt
  by_cases h0z : h0 = 0
  · exact ⟨θ₀, hθ₀, h0z, by simpa using h1pos, by simp [h0z]⟩
  have hG0 : G ≠ 0 := by rintro rfl; simp [hh1] at h1pos
  set H := taylor θ₀ G with hHdef
  have hH0 : H ≠ 0 := by rw [hHdef, Ne, taylor_eq_zero]; exact hG0
  have c0 : H.coeff 0 = h0 := taylor_coeff_zero θ₀ G
  have c1 : H.coeff 1 = h1 := taylor_coeff_one θ₀ G
  have hc : ∀ i, w (H.coeff i) ≤ 1 := valuation_taylor_coeff_le_one G θ₀ (fun i => (hG i).2) hw0
  have h1le : w h1 ≤ 1 := c1 ▸ hc 1
  set ρ := w h0 / w h1 with hρ
  have hρ0 : 0 < ρ := div_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0z)) h1pos
  have hρeq : ρ * w h1 = w h0 := div_mul_cancel₀ _ h1pos.ne'
  have hρlt : ρ < w h1 := by
    rw [hρ, div_lt_iff₀ h1pos, ← sq]; exact hlt
  have hρ1 : ρ ≤ 1 := (hρlt.trans_le h1le).le
  have key : ∀ i, 2 ≤ i → w (H.coeff i) * ρ ^ i < w h1 * ρ := by
    intro i hi
    calc w (H.coeff i) * ρ ^ i ≤ ρ ^ i := mul_le_of_le_one_left' (hc i)
      _ = ρ ^ (i - 1) * ρ := by rw [← pow_succ]; congr 1; omega
      _ ≤ ρ * ρ := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hρ1 (by omega)) (by positivity)
      _ < w h1 * ρ := mul_lt_mul_of_pos_right hρlt hρ0
  have hyp1 : ∀ i, w (H.coeff i) * ρ ^ i ≤ w (H.coeff 1) * ρ ^ 1 := by
    intro i
    rw [c1, pow_one]
    rcases i with _ | _ | i
    · rw [c0, pow_zero, mul_one, mul_comm, hρeq]
    · rw [c1, zero_add, pow_one]
    · exact (key _ (by omega)).le
  have hyp0 : ∀ i, w (H.coeff i) * ρ ^ i ≤ w (H.coeff 0) * ρ ^ 0 := by
    intro i
    rw [c0, pow_zero, mul_one, ← hρeq, mul_comm ρ]
    rcases i with _ | _ | i
    · rw [c0, pow_zero, mul_one, ← hρeq, mul_comm ρ]
    · rw [c1, zero_add, pow_one]
    · exact (key _ (by omega)).le
  have closed := (hNP H ρ 1 hH0 hρ0 hyp1).1 (fun i hi => by rw [c1, pow_one]; exact key i hi)
  have opn := (hNP H ρ 0 hH0 hρ0 hyp0).2 (fun i hi => absurd hi (Nat.not_lt_zero _))
  obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [closed]; norm_num)
  obtain ⟨hτr, hτle⟩ := Multiset.mem_filter.1 hτ
  have hτρ : w τ = ρ := by
    refine le_antisymm hτle (not_lt.1 fun h => ?_)
    have : τ ∈ H.roots.filter fun τ => w τ < ρ := Multiset.mem_filter.2 ⟨hτr, h⟩
    rw [Multiset.card_eq_zero.1 opn] at this
    exact Multiset.notMem_zero _ this
  have hGθ : G.eval (τ + θ₀) = 0 := by
    rw [← taylor_eval]; exact ((mem_roots hH0).1 hτr).eq_zero
  have hdist : w (τ + θ₀ - θ₀) = ρ := by rw [add_sub_cancel_right, hτρ]
  refine ⟨τ + θ₀, ?_, hGθ, hdist ▸ hρlt, by rw [hdist, hρeq]⟩
  obtain ⟨E, hE⟩ := (hHBasic F).1
  have hIso := hHIso F E hE
  have hGE : ∀ i, G.coeff i ∈ E := fun i => by
    show G.coeff i ∈ (E : Set Ω); rw [hE]; exact (hG i).1
  have hθ₀E : θ₀ ∈ E := by show θ₀ ∈ (E : Set Ω); rw [hE]; exact hθ₀
  have hint : IsIntegral E (τ + θ₀) := isIntegral_of_eval_eq_zero E G hGE hG0 hGθ
  obtain ⟨s, hs⟩ := minpoly_map_dvd E G hGE hGθ
  set Mm := ((minpoly E (τ + θ₀)).map (algebraMap E Ω)).comp (X + C θ₀) with hMm
  have hMH : Mm ∣ H := ⟨s.comp (X + C θ₀), by rw [hHdef, taylor_apply, hs, mul_comp]⟩
  have hM0 : Mm ≠ 0 := (((minpoly.monic hint).map _).comp_X_add_C _).ne_zero
  have hroot : ∀ σ ∈ Mm.roots, w σ ≤ ρ := by
    intro σ hσ
    have h := ((mem_roots hM0).1 hσ).eq_zero
    rw [hMm, eval_comp] at h
    simp only [eval_add, eval_X, eval_C] at h
    have := valuation_sub_eq_of_aeval_minpoly_eq_zero hIso hint hθ₀E (a' := σ + θ₀) (by rw [aeval_def, eval₂_eq_eval_map]; exact h)
    rw [add_sub_cancel_right, add_sub_cancel_right] at this
    rw [this, hτρ]
  have hcard : Mm.roots.card ≤ 1 := by
    calc Mm.roots.card = (Mm.roots.filter fun τ => w τ ≤ ρ).card := by
          rw [Multiset.filter_eq_self.2 hroot]
      _ ≤ (H.roots.filter fun τ => w τ ≤ ρ).card :=
          Multiset.card_le_card (Multiset.filter_le_filter _ (roots.le_of_dvd hH0 hMH))
      _ = 1 := closed
  rw [IsAlgClosed.card_roots_eq_natDegree, hMm, natDegree_comp, natDegree_X_add_C, mul_one,
    natDegree_map] at hcard
  have h1' : (minpoly E (τ + θ₀)).natDegree = 1 := le_antisymm hcard (minpoly.natDegree_pos hint)
  obtain ⟨c, hc'⟩ := (minpoly.natDegree_eq_one_iff).1 h1'
  rw [← hE, ← hc']; exact c.2

end Desingularization.LogResolution.Henselization.HenselLemma

end HenselRoot

section MonicRootApproximation

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.HenselLemma
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_pos_le_forall_le (S : Finset Ω) (g : Ω → ℝ≥0) (hg : ∀ a ∈ S, 0 < g a) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ r : ℝ≥0, 0 < r ∧ r ≤ ε ∧ ∀ a ∈ S, r ≤ g a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ε, hε, le_rfl, by simp⟩
  | insert a S ha ih =>
    obtain ⟨r, hr0, hrε, hr⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    refine ⟨min r (g a), lt_min hr0 (hg a (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans hrε, ?_⟩
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hr b hb)

theorem pow_card_le_valuation_eval_prod_X_sub_C (c : Ω) (r : ℝ≥0) (s : Multiset Ω) (h : ∀ a ∈ s, r ≤ w (c - a)) :
    r ^ Multiset.card s ≤ w (((s.map fun a => X - C a).prod).eval c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, map_mul, Multiset.card_cons, pow_succ,
      mul_comm]
    simp only [eval_sub, eval_X, eval_C]
    exact mul_le_mul' (h a (Multiset.mem_cons_self _ _))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem exists_monic_root_approx [IsAlgClosed Ω] (l E : IntermediateField k Ω) (hE : (E : Set Ω) = Desingularization.henselization w l) (c : Ω)
    (hcint : IsIntegral E c) (r : ℝ≥0) (hr : 0 < r) :
    ∃ f₁ : Polynomial Ω, f₁.Monic ∧ f₁.natDegree = (minpoly E c).natDegree ∧ (∀ i, f₁.coeff i ∈ l) ∧
      ∃ c', f₁.eval c' = 0 ∧ w (c - c') < r := by
  classical
  set f := (minpoly E c).map (algebraMap E Ω) with hf
  set n := (minpoly E c).natDegree with hn
  have hfn : f.natDegree = n := natDegree_map _
  have hfm : f.Monic := (minpoly.monic hcint).map _
  have hfc : f.eval c = 0 := by rw [hf, eval_map, ← aeval_def, minpoly.aeval]
  set M := max 1 (w c) ^ n with hMdef
  have hM : 0 < M := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  set η := r ^ n / M with hηdef
  have hη : 0 < η := div_pos (pow_pos hr _) hM
  have hex : ∀ i : ℕ, ∃ b, b ∈ l ∧ w (f.coeff i - b) < η := fun i => by
    have : f.coeff i ∈ Desingularization.henselization w l := by
      rw [← hE, hf, coeff_map]; exact SetLike.coe_mem _
    obtain ⟨b, hb, h⟩ := this.2 η hη
    exact ⟨b, hb, h⟩
  choose b hbl hbw using hex
  set f₁ : Polynomial Ω := X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ) with hf₁
  have hdeg : degree (∑ i : Fin n, C (b i) * X ^ (i : ℕ)) < n := degree_sum_fin_lt _
  have hm : f₁.Monic := monic_X_pow_add hdeg
  have hnd : f₁.natDegree = n := by
    rw [hf₁, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoef : ∀ i, f₁.coeff i ∈ l := by
    intro i
    rw [hf₁, coeff_add, coeff_X_pow, finsetSum_coeff]
    refine add_mem (by split_ifs <;> simp) (sum_mem fun j _ => ?_)
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hbl _
    · exact zero_mem _
  have h1 : eval c (X ^ n + ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ i) = 0 := by
    rw [← hfn, ← hfm.as_sum]; exact hfc
  have heval : f₁.eval c = ∑ i : Fin n, (b i - f.coeff i) * c ^ (i : ℕ) := by
    simp only [hf₁, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h1 ⊢
    rw [Finset.sum_range (fun i => f.coeff i * c ^ i)] at h1
    simp only [sub_mul, Finset.sum_sub_distrib]
    linear_combination h1
  have hlt : w (f₁.eval c) < r ^ n := by
    rw [heval]
    refine w.map_sum_lt (pow_pos hr n).ne' fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hp : w c ^ (i : ℕ) ≤ M :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) i.2.le)
    calc w (f.coeff i - b i) * w c ^ (i : ℕ) ≤ w (f.coeff i - b i) * M := by gcongr
      _ < η * M := mul_lt_mul_of_pos_right (hbw i) hM
      _ = r ^ n := div_mul_cancel₀ _ hM.ne'
  have : ∃ c' ∈ f₁.roots, w (c - c') < r := by
    by_contra hno
    push Not at hno
    have := pow_card_le_valuation_eval_prod_X_sub_C c r f₁.roots hno
    rw [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree,
      IsAlgClosed.card_roots_eq_natDegree, hnd] at this
    exact absurd hlt (not_lt.2 this)
  obtain ⟨c', hc', hcw⟩ := this
  exact ⟨f₁, hm, hnd, hcoef, c', ((mem_roots hm.ne_zero).1 hc').eq_zero, hcw⟩

end Desingularization.LogResolution.Henselization.HenselLemma

end MonicRootApproximation
