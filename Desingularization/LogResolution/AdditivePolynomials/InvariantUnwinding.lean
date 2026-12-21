module

public import Desingularization.LogResolution.AdditivePolynomials.AdditivePowerSeries
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Order

@[expose] public section

section XPowQuotient

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

abbrev xPowIdeal (n : ℕ) : Ideal E⟦X⟧ := Ideal.span {X ^ n}

abbrev xPowQuotientMk (n : ℕ) : E⟦X⟧ →ₐ[E] E⟦X⟧ ⧸ xPowIdeal (E := E) n := Ideal.Quotient.mkₐ E (xPowIdeal (E := E) n)

theorem xPowQuotientMk_eq_zero_iff (n : ℕ) (f : E⟦X⟧) :
    xPowQuotientMk (E := E) n f = 0 ↔ ∀ m < n, coeff m f = 0 := by
  rw [xPowQuotientMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]

theorem xPowQuotientMk_eq_sum (n : ℕ) (f : E⟦X⟧) :
    xPowQuotientMk (E := E) n f =
      ∑ m ∈ Finset.range n, coeff m f • xPowQuotientMk (E := E) n (X ^ m) := by
  classical
  have h : xPowQuotientMk (E := E) n (f - ∑ m ∈ Finset.range n, coeff m f • X ^ m) = 0 := by
    rw [xPowQuotientMk_eq_zero_iff]
    intro m' hm'
    rw [map_sub, map_sum]
    simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range.2 hm']
  rw [map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]

theorem linearIndependent_xPowQuotientMk_X_pow (n : ℕ) :
    LinearIndependent E (fun m : Fin n => xPowQuotientMk (E := E) n (X ^ (m : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have h : xPowQuotientMk (E := E) n (∑ m : Fin n, c m • X ^ (m : ℕ)) = 0 := by
    rw [map_sum]; simpa only [map_smul, map_pow] using hc
  have := (xPowQuotientMk_eq_zero_iff n _).1 h m m.2
  rw [map_sum] at this
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_eq_single m (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm))])
    (by simp)] at this
  simpa using this

theorem top_le_span_xPowQuotientMk_X_pow (n : ℕ) :
    ⊤ ≤ span E (Set.range fun m : Fin n => xPowQuotientMk (E := E) n (X ^ (m : ℕ))) := by
  intro q _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (xPowIdeal (E := E) n) q
  rw [xPowQuotientMk_eq_sum, ← Fin.sum_univ_eq_sum_range (fun m => coeff m f • xPowQuotientMk (E := E) n (X ^ m)) n]
  exact sum_mem fun m _ => smul_mem _ _ (subset_span ⟨m, rfl⟩)

theorem finiteDimensional_quotient_xPowIdeal (n : ℕ) : FiniteDimensional E (E⟦X⟧ ⧸ xPowIdeal (E := E) n) :=
  Module.Finite.of_basis (Basis.mk (linearIndependent_xPowQuotientMk_X_pow n) (top_le_span_xPowQuotientMk_X_pow n))

theorem finrank_quotient_xPowIdeal (n : ℕ) : finrank E (E⟦X⟧ ⧸ xPowIdeal (E := E) n) = n := by
  rw [finrank_eq_card_basis (Basis.mk (linearIndependent_xPowQuotientMk_X_pow n) (top_le_span_xPowQuotientMk_X_pow n)), Fintype.card_fin]

theorem linearIndependent_truncMonomial_of_isAdditiveSeries {s : ℕ} (α : Fin s → E⟦X⟧) (hadd : ∀ j, IsAdditiveSeries p (α j))
    (hα : LinearIndependent E α) :
    LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p α) := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  let fl : ℕ → (Fin s → E) →ₗ[E] E := fun n => ∑ j, (coeff n (α j)) • LinearMap.proj j
  have hfl : ∀ n c, fl n c = coeff n (∑ j, c j • α j) := by
    intro n c; simp [fl, map_sum, mul_comm]
  obtain ⟨Fn, hFn⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_finset_of_forall_apply_eq_zero fl (fun c hc => by
    have h0 : ∑ j, c j • α j = 0 := by
      ext n; rw [← hfl]; simpa using hc n
    funext j
    exact Fintype.linearIndependent_iff.1 hα c h0 j)
  set K := Fn.sup id + 1 with hK
  have hFK : ∀ n ∈ Fn, n < p ^ K := fun n hn =>
    lt_of_le_of_lt (Finset.le_sup (f := id) hn) (by have := Nat.lt_pow_self (n := K) hp1; omega)
  have hfd := finiteDimensional_quotient_xPowIdeal (E := E) (p ^ K)
  have hnt : Nontrivial (E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K)) := by
    refine nontrivial_of_ne (xPowQuotientMk (E := E) (p ^ K) 1) 0 ?_
    rw [Ne, xPowQuotientMk_eq_zero_iff]
    intro h
    have := h 0 (pow_pos (Fact.out : p.Prime).pos K)
    simp at this
  have hch : CharP (E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K)) p :=
    charP_of_injective_algebraMap (R := E) (A := E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K))
      (algebraMap E _).injective p
  let V : Submodule E (E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K)) :=
    span E (Set.range fun e : Fin K => xPowQuotientMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ)))
  have hVi : LinearIndependent E (fun e : Fin K => xPowQuotientMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ))) := by
    have := (linearIndependent_xPowQuotientMk_X_pow (E := E) (p ^ K)).comp (fun e : Fin K => (⟨p ^ (e : ℕ),
      Nat.pow_lt_pow_right hp1 e.2⟩ : Fin (p ^ K))) (by
        intro a b h
        have := congrArg Fin.val h
        exact Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le this))
    exact this
  have hVdim : finrank E V = K := by rw [finrank_span_eq_card hVi, Fintype.card_fin]
  have hXV : xPowQuotientMk (E := E) (p ^ K) X ∈ V := subset_span ⟨⟨0, by omega⟩, by simp⟩
  have hVp : ∀ x ∈ V, x ^ p ∈ V := by
    intro x hx
    have := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.pow_mem_span_image_pow p hx
    refine span_le.2 ?_ this
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    show (xPowQuotientMk (E := E) (p ^ K) (X ^ p ^ (e : ℕ))) ^ p ∈ V
    rw [← map_pow, ← pow_mul, ← pow_succ]
    by_cases he : (e : ℕ) + 1 < K
    · exact subset_span ⟨⟨(e : ℕ) + 1, he⟩, rfl⟩
    · have : (e : ℕ) + 1 = K := by have := e.2; omega
      rw [this]
      have h0 : xPowQuotientMk (E := E) (p ^ K) (X ^ p ^ K) = 0 := by
        rw [xPowQuotientMk_eq_zero_iff]
        intro m hm
        rw [coeff_X_pow, if_neg (by omega)]
      rw [h0]; exact zero_mem _
  have hgen : Algebra.adjoin E (V : Set (E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective E (xPowIdeal (E := E) (p ^ K)) q
    show xPowQuotientMk (E := E) (p ^ K) f ∈ _
    rw [xPowQuotientMk_eq_sum]
    refine Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ ?_ _
    rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin hXV) _
  have hdim : finrank E (E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K)) = p ^ finrank E V := by
    rw [finrank_quotient_xPowIdeal, hVdim]
  let β : Fin s → E⟦X⟧ ⧸ xPowIdeal (E := E) (p ^ K) := fun j => xPowQuotientMk (E := E) (p ^ K) (α j)
  have hβV : ∀ j, β j ∈ V := by
    intro j
    show xPowQuotientMk (E := E) (p ^ K) (α j) ∈ V
    rw [xPowQuotientMk_eq_sum]
    refine sum_mem fun m hm => ?_
    by_cases hc : coeff m (α j) = 0
    · rw [hc, zero_smul]; exact zero_mem _
    · obtain ⟨e, rfl⟩ := hadd j m hc
      have he : e < K := (Nat.pow_lt_pow_iff_right hp1).1 (Finset.mem_range.1 hm)
      exact smul_mem _ _ (subset_span ⟨⟨e, he⟩, rfl⟩)
  have hβi : LinearIndependent E β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : xPowQuotientMk (E := E) (p ^ K) (∑ j, c j • α j) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hc
    have h2 := (xPowQuotientMk_eq_zero_iff _ _).1 h1
    have h3 : ∀ n ∈ Fn, fl n c = 0 := fun n hn => by rw [hfl]; exact h2 n (hFK n hn)
    exact fun j => congrFun (hFn c h3) j
  have hb := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.linearIndependent_truncMonomial_of_mem_submodule p V hVp hgen hdim β hβV hβi
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc k
  apply hb c
  have := congrArg (xPowQuotientMk (E := E) (p ^ K)) hc
  rw [map_sum, map_zero] at this
  simpa only [map_smul, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, map_prod, map_pow] using this

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end XPowQuotient

section AdditiveSeriesSubalgebra

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

theorem mem_xPowPPowSubalgebra_of_isAdditiveSeries {M : ℕ} {a : E⟦X⟧} (ha : IsAdditiveSeries p a) (h0 : ∀ e < M, coeff (p ^ e) a = 0) :
    a ∈ xPowPPowSubalgebra (E := E) p M := by
  intro k hk
  obtain ⟨e, rfl⟩ := ha k hk
  by_cases he : e < M
  · exact absurd (h0 e he) hk
  · exact pow_dvd_pow p (by omega)

theorem exists_additiveSpan_le_xPowPPowSubalgebra_sup_span {N : ℕ} (ψ : Fin N → E⟦X⟧) (hψ : ∀ i, IsAdditiveSeries p (ψ i)) (M : ℕ) :
    ∃ (r : ℕ) (β : Fin r → E⟦X⟧) (ex : Fin r → ℕ), (∀ j, β j ∈ additiveSpan (E := E) p ψ) ∧
      Function.Injective ex ∧ (∀ j, ex j < M) ∧ (∀ j, coeff (p ^ ex j) (β j) ≠ 0) ∧
      (∀ j n, n < p ^ ex j → coeff n (β j) = 0) ∧
      additiveSpan (E := E) p ψ ≤ (additiveSpan p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M)) ⊔ span E (Set.range β) := by
  classical
  let good : ℕ → Prop := fun e => ∃ a ∈ additiveSpan (E := E) p ψ, (∀ e' < e, coeff (p ^ e') a = 0) ∧ coeff (p ^ e) a ≠ 0
  let O := (Finset.range M).filter good
  have hb : ∀ e : O, good e.1 := fun e => (Finset.mem_filter.1 e.2).2
  choose b hbA hb0 hb1 using hb
  let eqv := O.equivFin
  refine ⟨O.card, fun j => b (eqv.symm j), fun j => (eqv.symm j).1, fun j => hbA _, ?_, ?_, fun j => hb1 _, ?_, ?_⟩
  · intro i j h
    exact eqv.symm.injective (Subtype.ext h)
  · intro j; exact Finset.mem_range.1 (Finset.mem_filter.1 (eqv.symm j).2).1
  · intro j n hn
    by_contra hc
    obtain ⟨e', rfl⟩ := isAdditiveSeries_of_mem_additiveSpan p ψ hψ (hbA _) n hc
    have : e' < (eqv.symm j).1 := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).1 hn
    exact hc (hb0 _ e' this)
  · suffices H : ∀ d t, M - t = d → ∀ a ∈ additiveSpan (E := E) p ψ, (∀ e' < t, coeff (p ^ e') a = 0) →
        a ∈ (additiveSpan p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M)) ⊔ span E (Set.range fun j => b (eqv.symm j)) by
      intro a ha
      exact H _ 0 rfl a ha (fun e' h => absurd h (Nat.not_lt_zero _))
    intro d
    induction d with
    | zero =>
      intro t ht a ha h0
      refine mem_sup_left (mem_inf.2 ⟨ha, mem_xPowPPowSubalgebra_of_isAdditiveSeries p (isAdditiveSeries_of_mem_additiveSpan p ψ hψ ha) fun e he => h0 e (by omega)⟩)
    | succ d ih =>
      intro t ht a ha h0
      by_cases hc : coeff (p ^ t) a = 0
      · exact ih (t + 1) (by omega) a ha (fun e' he' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 he' with h | h
          · exact h0 e' h
          · rw [h]; exact hc)
      · have htO : t ∈ O := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), a, ha, h0, hc⟩
        set j := eqv ⟨t, htO⟩
        have hj : eqv.symm j = ⟨t, htO⟩ := eqv.symm_apply_apply _
        set c := coeff (p ^ t) a / coeff (p ^ t) (b (eqv.symm j))
        have hbt : coeff (p ^ t) (b (eqv.symm j)) ≠ 0 := by rw [hj]; exact hb1 _
        have hA' : a - c • b (eqv.symm j) ∈ additiveSpan (E := E) p ψ := sub_mem ha (smul_mem _ _ (hbA _))
        have h0' : ∀ e' < t + 1, coeff (p ^ e') (a - c • b (eqv.symm j)) = 0 := by
          intro e' he'
          rw [map_sub, map_smul, smul_eq_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.1 he' with h | h
          · rw [h0 e' h]
            have : coeff (p ^ e') (b (eqv.symm j)) = 0 := by rw [hj]; exact hb0 _ e' h
            rw [this, mul_zero, sub_zero]
          · rw [h]
            simp only [c]
            rw [div_mul_cancel₀ _ hbt, sub_self]
        have := ih (t + 1) (by omega) _ hA' h0'
        have heq : a = (a - c • b (eqv.symm j)) + c • b (eqv.symm j) := by abel
        rw [heq]
        exact add_mem this (mem_sup_right (smul_mem _ _ (subset_span ⟨j, rfl⟩)))

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end AdditiveSeriesSubalgebra

section DigitWeight

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open PowerSeries Module Submodule

section
variable (p : ℕ) [Fact p.Prime]

theorem sum_mul_pow_lt_pow (d : ℕ → ℕ) (hd : ∀ e, d e < p) : ∀ M, ∑ e ∈ Finset.range M, d e * p ^ e < p ^ M := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : d M * p ^ M ≤ (p - 1) * p ^ M := Nat.mul_le_mul_right _ (by have := hd M; omega)
    have h2 : (p - 1) * p ^ M + p ^ M = p ^ M * p := by
      have hp := (Fact.out : p.Prime).pos
      rw [mul_comm (p ^ M) p, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    omega

theorem sum_mul_pow_div_pow_mod_eq (d : ℕ → ℕ) (hd : ∀ e, d e < p) :
    ∀ M t, t < M → (∑ e ∈ Finset.range M, d e * p ^ e) / p ^ t % p = d t := by
  have hp := (Fact.out : p.Prime).pos
  intro M
  induction M with
  | zero => intro t ht; omega
  | succ M ih =>
    intro t ht
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
    · have hpow : p ^ M = p ^ t * (p * p ^ (M - t - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, show d M * (p ^ t * (p * p ^ (M - t - 1))) = p ^ t * (p * (d M * p ^ (M - t - 1))) by ring,
        Nat.add_mul_div_left _ _ (pow_pos hp t), Nat.add_mul_mod_self_left]
      exact ih t h
    · subst h
      rw [Nat.add_mul_div_right _ _ (pow_pos hp t), Nat.div_eq_of_lt (sum_mul_pow_lt_pow p d hd t), zero_add,
        Nat.mod_eq_of_lt (hd t)]

variable {r : ℕ} (ex : Fin r → ℕ)

def weight (k : Fin r → Fin p) : ℕ := ∑ j, (k j : ℕ) * p ^ ex j

def digit (k : Fin r → Fin p) (e : ℕ) : ℕ := ∑ j, if ex j = e then (k j : ℕ) else 0

theorem digit_exponent_eq (hinj : Function.Injective ex) (k : Fin r → Fin p) (j : Fin r) : digit p ex k (ex j) = k j := by
  classical
  simp only [digit]
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (fun h => hb (hinj h))]) (by simp)]
  simp

theorem digit_lt (hinj : Function.Injective ex) (k : Fin r → Fin p) (e : ℕ) : digit p ex k e < p := by
  classical
  by_cases h : ∃ j, ex j = e
  · obtain ⟨j, rfl⟩ := h
    rw [digit_exponent_eq p ex hinj]; exact (k j).2
  · push Not at h
    simp only [digit]
    rw [Finset.sum_eq_zero (fun j _ => if_neg (h j))]
    exact (Fact.out : p.Prime).pos

theorem weight_eq_sum_digit {M : ℕ} (hexM : ∀ j, ex j < M) (k : Fin r → Fin p) :
    weight p ex k = ∑ e ∈ Finset.range M, digit p ex k e * p ^ e := by
  classical
  simp only [weight, digit, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range M) (ex j), if_pos (Finset.mem_range.2 (hexM j))]

theorem weight_lt_pow (hinj : Function.Injective ex) {M : ℕ} (hexM : ∀ j, ex j < M) (k : Fin r → Fin p) :
    weight p ex k < p ^ M := by
  rw [weight_eq_sum_digit p ex hexM]; exact sum_mul_pow_lt_pow p _ (digit_lt p ex hinj k) M

theorem weight_injective (hinj : Function.Injective ex) {M : ℕ} (hexM : ∀ j, ex j < M) {k k' : Fin r → Fin p}
    (h : weight p ex k = weight p ex k') : k = k' := by
  funext j
  have h1 := sum_mul_pow_div_pow_mod_eq p _ (digit_lt p ex hinj k) M (ex j) (hexM j)
  have h2 := sum_mul_pow_div_pow_mod_eq p _ (digit_lt p ex hinj k') M (ex j) (hexM j)
  rw [← weight_eq_sum_digit p ex hexM, h, weight_eq_sum_digit p ex hexM, h2, digit_exponent_eq p ex hinj, digit_exponent_eq p ex hinj] at h1
  exact Fin.ext h1.symm

theorem weight_pos {k : Fin r → Fin p} (hk : k ≠ 0) : 0 < weight p ex k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have : (k j : ℕ) * p ^ ex j ≤ weight p ex k :=
    Finset.single_le_sum (f := fun j => (k j : ℕ) * p ^ ex j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h1 : 0 < (k j : ℕ) := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have h2 := pow_pos (Fact.out : p.Prime).pos (ex j)
  have := Nat.mul_pos h1 h2
  omega

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end DigitWeight

section TruncatedMonomialIndependence

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

attribute [local instance] charP_powerSeries

theorem order_prod {ι : Type*} (s : Finset ι) (f : ι → E⟦X⟧) :
    order (∏ j ∈ s, f j) = ∑ j ∈ s, order (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, order_mul, ih, Finset.sum_insert ha]

theorem eq_zero_of_sum_mul_truncMonomial_mem_xPowPPowSubalgebra (M : ℕ) {m : ℕ} (χ : Fin m → E⟦X⟧) (hχ : ∀ l, χ l ∈ xPowPPowSubalgebra (E := E) p M) {r : ℕ}
    (β : Fin r → E⟦X⟧) (ex : Fin r → ℕ) (hinj : Function.Injective ex) (hexM : ∀ j, ex j < M)
    (hlead : ∀ j, coeff (p ^ ex j) (β j) ≠ 0) (hlow : ∀ j n, n < p ^ ex j → coeff n (β j) = 0)
    (x : (Fin r → Fin p) → E⟦X⟧) (hx : ∀ k, x k ∈ Algebra.adjoin E (Set.range χ)) (Ft : E⟦X⟧)
    (hFt : Ft = ∑ k, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) (hFtV : Ft ∈ xPowPPowSubalgebra (E := E) p M) : ∀ k, k ≠ 0 → x k = 0 := by
  classical
  have hxV : ∀ k, x k ∈ xPowPPowSubalgebra (E := E) p M := fun k =>
    (Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hχ l)) (hx k)
  have hordβ : ∀ j, order (β j) = ((p ^ ex j : ℕ) : ℕ∞) := fun j => order_eq_nat.2 ⟨hlead j, hlow j⟩
  have hordb : ∀ k, order (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = ((weight p ex k : ℕ) : ℕ∞) := by
    intro k
    rw [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, order_prod]
    simp only [order_pow, hordβ, weight, Nat.cast_sum, Nat.cast_mul, nsmul_eq_mul]
  have hon : ∀ f : E⟦X⟧, f ≠ 0 → order f = ((order f).toNat : ℕ∞) :=
    fun f hf => (ENat.coe_toNat (fun h => hf (order_eq_top.1 h))).symm
  have hdivx : ∀ k, x k ≠ 0 → p ^ M ∣ (order (x k)).toNat := fun k hk => hxV k _ (coeff_order hk)
  let o : (Fin r → Fin p) → ℕ := fun k => (order (x k)).toNat + weight p ex k
  have hot : ∀ k, x k ≠ 0 → order (x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = ((o k : ℕ) : ℕ∞) := by
    intro k hk
    rw [order_mul, hon _ hk, hordb]
    simp [o]
  have ht1 : ∀ k, x k ≠ 0 → coeff (o k) (x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) ≠ 0 :=
    fun k hk => (order_eq_nat.1 (hot k hk)).1
  have ht2 : ∀ k, x k ≠ 0 → ∀ n < o k, coeff n (x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = 0 :=
    fun k hk => (order_eq_nat.1 (hot k hk)).2
  intro k0 hk0
  by_contra hx0
  set Ks := Finset.univ.filter (fun k : Fin r → Fin p => k ≠ 0 ∧ x k ≠ 0) with hKs
  have hKne : Ks.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0, hx0⟩⟩
  obtain ⟨ks, hks, hmin⟩ := Finset.exists_min_image Ks o hKne
  obtain ⟨hks0, hksx⟩ := (Finset.mem_filter.1 hks).2
  have hlt : ∀ k ∈ Ks, k ≠ ks → o ks < o k := by
    intro k hk hne
    obtain ⟨_, hkx⟩ := (Finset.mem_filter.1 hk).2
    refine lt_of_le_of_ne (hmin k hk) (fun h => hne ?_)
    apply weight_injective p ex hinj hexM
    obtain ⟨a, ha⟩ := hdivx k hkx
    obtain ⟨b, hb⟩ := hdivx ks hksx
    have h1 := weight_lt_pow p ex hinj hexM k
    have h2 := weight_lt_pow p ex hinj hexM ks
    have e1 : (p ^ M * b + weight p ex ks) % p ^ M = (p ^ M * a + weight p ex k) % p ^ M := by
      rw [← ha, ← hb]; exact congrArg (· % p ^ M) h
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e1
    exact e1.symm
  have hb0 : Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β 0 = 1 := by simp [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial]
  have hS : Ft - x 0 = ∑ k ∈ Ks, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k := by
    rw [hFt, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hb0, mul_one, add_sub_cancel_left]
    refine (Finset.sum_subset (fun k hk => Finset.mem_erase.2 ⟨((Finset.mem_filter.1 hk).2).1,
      Finset.mem_univ _⟩) (fun k hk hnk => ?_)).symm
    have hk0' := (Finset.mem_erase.1 hk).1
    have : x k = 0 := by
      by_contra hxk
      exact hnk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0', hxk⟩)
    rw [this, zero_mul]
  have hSV : Ft - x 0 ∈ xPowPPowSubalgebra (E := E) p M := Subalgebra.sub_mem _ hFtV (hxV 0)
  have hcoef : coeff (o ks) (∑ k ∈ Ks, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k) = coeff (o ks) (x ks * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β ks) := by
    rw [map_sum]
    refine Finset.sum_eq_single ks
      (fun k hk hne => ht2 k ((Finset.mem_filter.1 hk).2).2 _ (hlt k hk hne))
      (fun h => absurd hks h)
  have hne : coeff (o ks) (Ft - x 0) ≠ 0 := by rw [hS, hcoef]; exact ht1 ks hksx
  have hdvd : p ^ M ∣ o ks := hSV _ hne
  have h3 : p ^ M ∣ weight p ex ks := (Nat.dvd_add_right (hdivx ks hksx)).1 hdvd
  have hw0 := Nat.eq_zero_of_dvd_of_lt h3 (weight_lt_pow p ex hinj hexM ks)
  exact (weight_pos p ex hks0).ne' hw0

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end TruncatedMonomialIndependence

section AdditivePolynomialOfPowerSeries

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open PowerSeries Module Submodule

attribute [local instance] charP_powerSeries

theorem pow_pow_mem_additiveSpan {E Rg : Type u} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
    [CharP Rg p] {N : ℕ} (z : Fin N → Rg) {x : Rg} (hx : x ∈ additiveSpan (E := E) p z) (j : ℕ) :
    x ^ p ^ j ∈ additiveSpan (E := E) p z := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_mem_additiveSpan p z ih

theorem exists_additivePoly_factorization_of_powerSeries (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] [CharP E p] {N : ℕ}
    (ψ : Fin N → PowerSeries E) (hψ : ∀ i n, PowerSeries.coeff n (ψ i) ≠ 0 → ∃ e, n = p ^ e)
    (hψ0 : ψ ≠ 0) : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧
        (∀ l n, PowerSeries.coeff n (Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χ l) ψ) ≠ 0 → p ^ M ∣ n) ∧
        ∀ f : MvPolynomial (Fin N) E,
          (∀ n, PowerSeries.coeff n (MvPolynomial.aeval ψ f) ≠ 0 → p ^ M ∣ n) →
          ∃! f' : MvPolynomial (Fin m) E,
            MvPolynomial.aeval ψ f = MvPolynomial.aeval (fun l => Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χ l) ψ) f' := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  have hsh : ∀ i, IsAdditiveSeries p (ψ i) := hψ
  obtain ⟨n, hn⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_forall_ge_gradedFinrank_eq (E := E) p ψ
  obtain ⟨Fk, hFk⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_finset_of_forall_apply_eq_zero (X := ℕ) (V := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p ψ (n + 1))
    (fun k => (coeff k : E⟦X⟧ →ₗ[E] E).comp (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p ψ (n + 1)).subtype)
    (fun x hx => Subtype.ext (PowerSeries.ext fun k => by simpa using hx k))
  refine ⟨Fk.sup id + 1, fun M hM => ?_⟩
  have hUF : ∀ x ∈ additiveSpan (E := E) p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M),
      x ^ p ∈ additiveSpan (E := E) p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M) :=
    fun x hx => mem_inf.2 ⟨pow_mem_additiveSpan p ψ (mem_inf.1 hx).1, Subalgebra.pow_mem _ (mem_inf.1 hx).2 _⟩
  have hUL : ∀ x ∈ additiveSpan (E := E) p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M),
      ∃ e, x ∈ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p ψ e :=
    fun x hx => exists_mem_powSpanFiltration_of_mem_additiveSpan p ψ (mem_inf.1 hx).1
  have hU0 : (additiveSpan (E := E) p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M)) ⊓ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration p ψ (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxL⟩ := mem_inf.1 hx
    have hxV : x ∈ xPowPPowSubalgebra (E := E) p M := (mem_inf.1 hxU).2
    have hxS := isAdditiveSeries_of_mem_additiveSpan p ψ hsh (mem_inf.1 hxU).1
    have := hFk ⟨x, hxL⟩ (fun k hk => by
      by_contra hc
      have hc' : coeff k x ≠ 0 := by simpa using hc
      have hk0 : k ≠ 0 := by
        rintro rfl; exact hc' (coeff_zero_eq_zero_of_isAdditiveSeries p hxS)
      have h1 : p ^ M ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (hxV k hc')
      have h2 : k ≤ Fk.sup id := Finset.le_sup (f := id) hk
      have h3 : M < p ^ M := Nat.lt_pow_self hp1
      omega)
    exact (mem_bot E).2 (congrArg Subtype.val this)
  obtain ⟨m, χ, hχU, hχli, hUspan⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_basis_pow_pow p ψ _ hUF hn hU0 hUL
  have hχA : ∀ l, χ l ∈ additiveSpan (E := E) p ψ := fun l => (mem_inf.1 (hχU l)).1
  have hχV : ∀ l, χ l ∈ xPowPPowSubalgebra (E := E) p M := fun l => (mem_inf.1 (hχU l)).2
  choose χp hχp using fun l => exists_additivePolyEval_eq_of_mem_additiveSpan p ψ (hχA l)
  have hχfun : (fun l => Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χp l) ψ) = χ := funext fun l => (hχp l).symm
  refine ⟨m, χp, ?_, ?_, ?_⟩
  · by_contra hm
    obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := by
      by_contra h; push Not at h; exact hψ0 (funext h)
    have hyU : ψ i ^ p ^ M ∈ additiveSpan (E := E) p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M) :=
      mem_inf.2 ⟨subset_span ⟨(i, M), rfl⟩, pow_pow_mem_xPowPPowSubalgebra p (ψ i) M⟩
    have := hUspan hyU
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Set.range_eq_empty, span_empty] at this
    exact pow_ne_zero _ hi ((mem_bot E).1 this)
  · intro l k hk
    rw [← hχp l] at hk
    exact hχV l k hk
  intro f hf
  have hfV : MvPolynomial.aeval ψ f ∈ xPowPPowSubalgebra (E := E) p M := hf
  obtain ⟨r, β, ex, hβA, hinj, hexM, hlead, hlow, hAβ⟩ := exists_additiveSpan_le_xPowPPowSubalgebra_sup_span p ψ hsh M
  have hUP : additiveSpan (E := E) p ψ ⊓ Subalgebra.toSubmodule (xPowPPowSubalgebra (E := E) p M) ≤
      Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) :=
    hUspan.trans (span_le.2 (by
      rintro _ ⟨q, rfl⟩
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self q.1)) _))
  have hAPβ : ∀ a ∈ additiveSpan (E := E) p ψ,
      a ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun a ha => sup_le_sup_right hUP _ (hAβ ha)
  have hβp : ∀ j, β j ^ p ∈
      Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun j => hAPβ _ (pow_mem_additiveSpan p ψ (hβA j))
  have hFt : MvPolynomial.aeval ψ f ∈
      Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set E⟦X⟧) ∪ Set.range β) := by
    have h1 : Algebra.adjoin E (Set.range ψ) ≤
        Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set E⟦X⟧) ∪ Set.range β) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      have hzi : ψ i ∈ additiveSpan (E := E) p ψ := subset_span ⟨(i, 0), by simp⟩
      obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hAPβ _ hzi)
      rw [← hyw]
      refine add_mem (Algebra.subset_adjoin (Or.inl hy)) ?_
      have hw' : w ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range β)) :=
        (Algebra.span_le_adjoin E _) hw
      exact Algebra.adjoin_mono Set.subset_union_right hw'
    apply h1
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  obtain ⟨x, hxP, hxF⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_sum_mul_truncMonomial_of_mem p _ β (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.mem_spanMulTruncMonomial_of_mem_adjoin p _ β hβp hFt)
  have hx0 := eq_zero_of_sum_mul_truncMonomial_mem_xPowPPowSubalgebra p M χ hχV β ex hinj hexM hlead hlow x hxP _ hxF hfV
  have hF0 : MvPolynomial.aeval ψ f = x 0 := by
    rw [hxF, Finset.sum_eq_single 0 (fun k _ hk => by rw [hx0 k hk, zero_mul]) (by simp)]
    simp [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial]
  obtain ⟨f', hf'⟩ : ∃ f', MvPolynomial.aeval χ f' = x 0 := by
    have := hxP 0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  rw [hχfun]
  refine ⟨f', hF0.trans hf'.symm, fun f'' hf'' => ?_⟩
  have hf3 : MvPolynomial.aeval ψ f = MvPolynomial.aeval χ f'' := hf''
  have hpbw : ∀ J, LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (powPFamily p χ J)) := by
    intro J
    have hA : ∀ i, powPFamily p χ J i ∈ additiveSpan (E := E) p ψ :=
      fun i => pow_pow_mem_additiveSpan p ψ (hχA _) _
    have hind : LinearIndependent E (powPFamily p χ J) := by
      have := hχli.comp
        (fun i : Fin (m * J) => ((finProdFinEquiv.symm i).1, ((finProdFinEquiv.symm i).2 : ℕ)))
        (by
          intro i i' h
          simp only [Prod.mk.injEq] at h
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h.1 (Fin.ext h.2))
      exact this
    exact linearIndependent_truncMonomial_of_isAdditiveSeries p _ (fun i => isAdditiveSeries_of_mem_additiveSpan p ψ hsh (hA i)) hind
  have h2 : MvPolynomial.aeval χ (f'' - f') = 0 := by
    rw [map_sub, ← hf3, hF0, hf', sub_self]
  exact sub_eq_zero.1 (eq_zero_of_aeval_eq_zero_of_linearIndependent p χ hpbw _ h2)

end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end AdditivePolynomialOfPowerSeries

universe u

namespace Desingularization.LogResolution.AnalyticFrames

theorem invariantUnwindingAddSubgroup {p : ℕ} : Desingularization.LogResolution.AlgClosedValuedFields.InvariantUnwindingAddSubgroup.{u} p := by
  intro E _ _ _ N G hG
  exact AdditiveSpan.exists_additivePoly_factorization_of_infinite_addSubgroup p G hG

theorem invariantUnwindingFormalCurve {p : ℕ} : Desingularization.LogResolution.AlgClosedValuedFields.InvariantUnwindingFormalCurve.{u} p := by
  intro E _ _ _ N ψ hψ hψ0
  exact AdditiveSpan.exists_additivePoly_factorization_of_powerSeries p ψ hψ hψ0

end Desingularization.LogResolution.AnalyticFrames
