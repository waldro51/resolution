module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ClosureCompletion
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
public import Desingularization.LogResolution.ThickLocalUniformization.MonomialNormsOnBall
public import Mathlib.Algebra.Algebra.ZMod

@[expose] public section

section ParamIdealAdicCompleteness

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
open Desingularization.LogResolution.ThickLocalUniformization

universe u

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem IsClosureCompletion.exists_eq_of_mem_valuationClosure (h : IsClosureCompletion w i j ι z) {a : Ω} (ha : a ∈ valuationClosure w (Set.range i)) : ∃ s : S, j s = a :=
  (h.range a).2 ha

theorem IsClosureCompletion.exists_eq_of_tendsTo (h : IsClosureCompletion w i j ι z) {x : ℕ → S} {a : Ω} (hx : TendsTo w (fun n => j (x n)) a) :
    ∃ s : S, j s = a :=
  h.exists_eq_of_mem_valuationClosure (mem_valuationClosure_of_mem_valuationClosure_valuationClosure (mem_valuationClosure_of_tendsTo (fun n => h.mem_valuationClosure (x n)) hx))

theorem IsClosureCompletion.exists_lt_one_valuation_le_pow (h : IsClosureCompletion w i j ι z) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ (N : ℕ) (s : S), s ∈ paramIdeal ι z ^ N → w (j s) ≤ ρ ^ N := by
  refine ⟨Finset.univ.sup (fun k => w (i (z k))), ?_, ?_⟩
  · exact (Finset.sup_lt_iff (by norm_num)).2 fun k _ => h.generator_lt_one k
  set ρ := Finset.univ.sup (fun k => w (i (z k)))
  have h1 : ∀ s ∈ paramIdeal ι z, w (j s) ≤ ρ := by
    intro s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨k, rfl⟩
      simp only [Function.comp_apply, h.comp]
      exact Finset.le_sup (f := fun k => w (i (z k))) (Finset.mem_univ k)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
    · intro a x _ hx
      rw [smul_eq_mul, map_mul, Valuation.map_mul]
      calc w (j a) * w (j x) ≤ 1 * ρ := mul_le_mul' (h.le_one a) hx
        _ = ρ := one_mul _
  intro N
  induction N with
  | zero => intro s _; simpa using h.le_one s
  | succ N ih =>
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [map_mul, Valuation.map_mul, pow_succ]
      exact mul_le_mul' (ih a ha) (h1 b hb)
    · intro x y hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)

theorem IsClosureCompletion.tendsTo_zero_of_le_pow (_h : IsClosureCompletion w i j ι z) {ρ : ℝ≥0} (hρ : ρ < 1) {y : ℕ → Ω}
    (hy : ∀ k, w (y k) ≤ ρ ^ k) : TendsTo w y 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero]
  exact lt_of_le_of_lt (le_trans (hy n) (pow_le_pow_of_le_one (by positivity) hρ.le hn)) hN

theorem IsClosureCompletion.exists_mem_paramIdeal_pow_tendsTo_of_sub_mem (h : IsClosureCompletion w i j ι z) (N : ℕ) (f : ℕ → S)
    (hf : ∀ k, f (k + 1) - f k ∈ paramIdeal ι z ^ (N + k)) :
    ∃ s ∈ paramIdeal ι z ^ N, TendsTo w (fun K => j (f K)) (j (f 0 + s)) := by
  classical
  obtain ⟨ρ, hρ, hb⟩ := h.exists_lt_one_valuation_le_pow
  have hfg : (paramIdeal ι z).FG := ⟨Finset.univ.image (ι ∘ z), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  obtain ⟨q, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.FG.pow hfg N)
  have hmem : ∀ k, f (k + 1) - f k ∈ (paramIdeal ι z ^ k) • Submodule.span S (Set.range g) := by
    intro k
    rw [hg, smul_eq_mul, ← pow_add, add_comm]
    exact hf k
  choose c hc hcs using fun k => (Submodule.mem_ideal_smul_span_iff_exists_sum _ g _).1 (hmem k)
  have hsum : ∀ k, f (k + 1) - f k = ∑ l, c k l * g l := by
    intro k
    rw [← hcs k, Finsupp.sum_fintype]
    · rfl
    · intro l; exact zero_smul S (g l)
  have hcb : ∀ l k, w (j (c k l)) ≤ ρ ^ k := fun l k => hb k _ (hc k l)
  choose a ha using fun l => exists_tendsTo_partialSum_of_tendsTo_zero h.compl (fun k => j (c k l)) (h.tendsTo_zero_of_le_pow hρ (hcb l))
  have ha' : ∀ l, ∃ C : S, j C = a l := fun l => by
    refine h.exists_eq_of_tendsTo (x := fun n => ∑ k ∈ Finset.range n, c k l) ?_
    intro ε hε
    obtain ⟨N0, hN0⟩ := ha l ε hε
    refine ⟨N0, fun n hn => ?_⟩
    show w (j (∑ k ∈ Finset.range n, c k l) - a l) < ε
    rw [map_sum]; exact hN0 n hn
  choose C hC using ha'
  refine ⟨∑ l, C l * g l, ?_, ?_⟩
  · rw [← hg]
    exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hfK : ∀ K, j (f K) = j (f 0) + ∑ l, j (g l) * ∑ k ∈ Finset.range K, j (c k l) := by
      intro K
      have e1 : f K = f 0 + ∑ k ∈ Finset.range K, (f (k + 1) - f k) := by
        rw [Finset.sum_range_sub]; ring
      rw [e1, map_add]
      congr 1
      simp_rw [hsum, map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    have : j (f 0 + ∑ l, C l * g l) = j (f 0) + ∑ l, j (g l) * a l := by
      simp only [map_add, map_sum, map_mul, hC]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [this]
    rw [show (fun K => j (f K)) = fun K => j (f 0) + ∑ l, j (g l) * ∑ k ∈ Finset.range K, j (c k l) from
      funext hfK]
    exact (TendsTo.const _).add (TendsTo.sum _ fun l _ => (ha l).const_mul _ (h.le_one _))

theorem IsClosureCompletion.map_span_pow_eq_paramIdeal_pow (_h : IsClosureCompletion w i j ι z) (N : ℕ) :
    Ideal.map ι (Ideal.span (Set.range z) ^ N) = paramIdeal ι z ^ N := by
  rw [Ideal.map_pow, Ideal.map_span, paramIdeal, Set.range_comp]

theorem IsClosureCompletion.map_mem_paramIdeal_pow (h : IsClosureCompletion w i j ι z) {N : ℕ} {r : R} (hr : r ∈ Ideal.span (Set.range z) ^ N) :
    ι r ∈ paramIdeal ι z ^ N := by
  rw [← h.map_span_pow_eq_paramIdeal_pow N]; exact Ideal.mem_map_of_mem _ hr

theorem IsClosureCompletion.exists_pos_mem_paramIdeal_pow_of_valuation_lt (h : IsClosureCompletion w i j ι z) :
    ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ paramIdeal ι z ^ N := by
  intro N
  choose ε hε hεc using h.chart
  let δ : ℕ → ℝ≥0 := fun n => Nat.rec (min (ε N) 1)
    (fun n d => min d (min (ε (N + (n + 1))) ((1 / 2) ^ (n + 1)))) n
  have hδ0 : δ 0 = min (ε N) 1 := rfl
  have hδs : ∀ n, δ (n + 1) = min (δ n) (min (ε (N + (n + 1))) ((1 / 2) ^ (n + 1))) := fun n => rfl
  have hδpos : ∀ n, 0 < δ n := by
    intro n; induction n with
    | zero => rw [hδ0]; exact lt_min (hε N) one_pos
    | succ n ih => rw [hδs]; exact lt_min ih (lt_min (hε _) (pow_pos (by norm_num) _))
  have hδε : ∀ n, δ n ≤ ε (N + n) := by
    intro n; cases n with
    | zero => rw [hδ0]; exact min_le_left _ _
    | succ n => rw [hδs]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδh : ∀ n, δ n ≤ (1 / 2) ^ n := by
    intro n; cases n with
    | zero => rw [hδ0]; simpa using min_le_right _ _
    | succ n => rw [hδs]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hδanti : ∀ n, δ (n + 1) ≤ δ n := fun n => by rw [hδs]; exact min_le_left _ _
  refine ⟨δ 0, hδpos 0, fun s hs => ?_⟩
  choose r hr using fun n => (h.mem_valuationClosure s) (δ n) (hδpos n)
  choose r' hr' using fun n => (hr n).1
  have hd : ∀ n, w (j s - i (r' n)) < δ n := fun n => by rw [hr' n]; exact (hr n).2
  have h0 : r' 0 ∈ Ideal.span (Set.range z) ^ N := by
    apply hεc N
    have e : i (r' 0) = j s - (j s - i (r' 0)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (lt_of_lt_of_le (hd 0) ?_))
    · exact lt_of_lt_of_le hs (by rw [hδ0]; exact min_le_left _ _)
    · rw [hδ0]; exact min_le_left _ _
  have hstep : ∀ k, ι (r' (k + 1)) - ι (r' k) ∈ paramIdeal ι z ^ (N + k) := by
    intro k
    rw [← map_sub]
    apply h.map_mem_paramIdeal_pow
    apply hεc
    rw [map_sub, show i (r' (k + 1)) - i (r' k) = (j s - i (r' k)) - (j s - i (r' (k + 1))) by ring]
    exact lt_of_lt_of_le (lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (hd k) (lt_of_lt_of_le (hd (k + 1)) (hδanti k)))) (hδε k)
  obtain ⟨s', hs', ht⟩ := h.exists_mem_paramIdeal_pow_tendsTo_of_sub_mem N (fun n => ι (r' n)) hstep
  have ht2 : TendsTo w (fun n => j (ι (r' n))) (j s) := by
    intro ε' hε'
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε' (show (1 / 2 : ℝ≥0) < 1 by norm_num)
    refine ⟨K, fun n hn => ?_⟩
    show w (j (ι (r' n)) - j s) < ε'
    rw [h.comp, Valuation.map_sub_swap]
    exact lt_of_lt_of_le (hd n) (le_trans (hδh n)
      (le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hn) hK.le))
  have := h.inj (ht.unique ht2)
  rw [← this]
  exact Ideal.add_mem _ (h.map_mem_paramIdeal_pow h0) hs'

theorem IsClosureCompletion.exists_sub_mem_paramIdeal_pow (h : IsClosureCompletion w i j ι z) (N : ℕ) (s : S) : ∃ r : R, s - ι r ∈ paramIdeal ι z ^ N := by
  obtain ⟨ε, hε, hsm⟩ := h.exists_pos_mem_paramIdeal_pow_of_valuation_lt N
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s ε hε
  exact ⟨r, hsm _ (by rw [map_sub, h.comp]; exact hr)⟩

theorem IsClosureCompletion.paramIdeal_eq_maximalIdeal (h : IsClosureCompletion w i j ι z) [IsLocalRing S] : paramIdeal ι z = maximalIdeal S := by
  apply le_antisymm
  · rw [paramIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, h.mem_maximalIdeal_iff_lt_one, Function.comp_apply, h.comp]
    exact h.generator_lt_one k
  · intro s hs
    rw [h.mem_maximalIdeal_iff_lt_one] at hs
    obtain ⟨ε, hε, hsm⟩ := h.exists_pos_mem_paramIdeal_pow_of_valuation_lt 1
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s (min ε 1) (lt_min hε one_pos)
    have hr1 : w (i r) < 1 := by
      rw [show i r = j s - (j s - i r) by ring]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs (lt_of_lt_of_le hr (min_le_right _ _)))
    have hrm : r ∈ Ideal.span (Set.range z) ^ 1 := by
      rw [pow_one, h.span]; exact (h.max r).2 hr1
    have h1 : s - ι r ∈ paramIdeal ι z ^ 1 :=
      hsm _ (by rw [map_sub, h.comp]; exact lt_of_lt_of_le hr (min_le_left _ _))
    have h2 := h.map_mem_paramIdeal_pow hrm
    rw [pow_one] at h1 h2
    simpa using Ideal.add_mem _ h1 h2

theorem IsClosureCompletion.isAdicComplete_paramIdeal (h : IsClosureCompletion w i j ι z) : IsAdicComplete (paramIdeal ι z) S := by
  obtain ⟨ρ, hρ, hb⟩ := h.exists_lt_one_valuation_le_pow
  have hsm : ∀ (n : ℕ) (x : S), (paramIdeal ι z ^ n • (⊤ : Submodule S S)) = paramIdeal ι z ^ n := fun n x => by
    rw [smul_eq_mul, Ideal.mul_top]
  have H : IsHausdorff (paramIdeal ι z) S := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n, x ∈ paramIdeal ι z ^ n := fun n => by
      have := SModEq.sub_mem.mp (hx n)
      rw [sub_zero, hsm n x] at this; exact this
    apply h.inj
    rw [map_zero]
    have := eq_of_forall_sub_lt (w := w) (a := j x) (b := 0) (fun ε hε => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
      rw [sub_zero]; exact lt_of_le_of_lt (hb n x (hx' n)) hn)
    exact this
  have P : IsPrecomplete (paramIdeal ι z) S := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ {a b : ℕ}, a ≤ b → f b - f a ∈ paramIdeal ι z ^ a := by
      intro a b hab
      have := SModEq.sub_mem.mp (hf hab)
      rw [hsm a (f a)] at this
      rw [← neg_sub]; exact neg_mem this
    have hser : ∀ n, ∃ s ∈ paramIdeal ι z ^ n, TendsTo w (fun K => j (f (n + K))) (j (f n + s)) := by
      intro n
      obtain ⟨s, hs, ht⟩ := h.exists_mem_paramIdeal_pow_tendsTo_of_sub_mem n (fun K => f (n + K)) (fun k => by
        rw [← add_assoc]; exact hf' (Nat.le_succ _))
      exact ⟨s, hs, by simpa using ht⟩
    choose s hs ht using hser
    refine ⟨f 0 + s 0, fun n => ?_⟩
    have hsh : TendsTo w (fun K => j (f (n + K))) (j (f 0 + s 0)) := by
      intro ε hε
      obtain ⟨K, hK⟩ := ht 0 ε hε
      refine ⟨K, fun k hk => ?_⟩
      have := hK (n + k) (by omega)
      simpa using this
    have he := h.inj ((ht n).unique hsh)
    rw [SModEq.sub_mem, hsm n (f n), ← he]
    simpa using neg_mem (hs n)
  exact { toIsHausdorff := H, toIsPrecomplete := P }

end

end Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure

end ParamIdealAdicCompleteness

section ClosureCompletionNoetherian

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
open Desingularization.LogResolution.ThickLocalUniformization

universe u

theorem isNoetherianRing_of_isAdicComplete_of_exists_sub_mem {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] (ι : R →+* S) {m : ℕ}
    (Z : Fin m → S) [IsAdicComplete (Ideal.span (Set.range Z)) S]
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ Ideal.span (Set.range Z) ^ N) : IsNoetherianRing S := by
  classical
  set J := Ideal.span (Set.range Z) with hJ
  set I := MvPolynomial.idealOfVars (Fin m) R with hI
  let f : MvPolynomial (Fin m) R →+* S := MvPolynomial.eval₂Hom ι Z
  have hmap : I.map f = J := by
    rw [hI, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    ext k
    simp [f]
  have hmapn : ∀ n, (I ^ n).map f = J ^ n := fun n => by rw [Ideal.map_pow, hmap]
  have hle : ∀ n, I ^ n ≤ (J ^ n).comap f := fun n => Ideal.map_le_iff_le_comap.1 (le_of_eq (hmapn n))
  have hIn : ∀ n, (I ^ n • ⊤ : Submodule (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) R)) = I ^ n := by
    intro n; rw [smul_eq_mul, Ideal.mul_top]
  let g : ∀ n, AdicCompletion I (MvPolynomial (Fin m) R) →+* S ⧸ J ^ n := fun n =>
    (Ideal.quotientMap (J ^ n) f (hle n)).comp (AdicCompletion.evalₐ I n).toRingHom
  have hg_mk : ∀ n (c : AdicCompletion.AdicCauchySequence I (MvPolynomial (Fin m) R)),
      g n (AdicCompletion.mk I _ c) = Ideal.Quotient.mk (J ^ n) (f (c.val n)) := by
    intro n c
    simp only [g, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
  have hg : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow J hab).comp (g b) = g a := by
    intro a b hab
    ext x
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I _ x
    rw [RingHom.comp_apply, hg_mk, hg_mk]
    rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    apply hle a
    have := (c.property hab)
    rw [SModEq.sub_mem, hIn] at this
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 this
  let Φ := IsAdicComplete.liftRingHom J g hg
  have hApproxLift : ∀ n, ∀ d ∈ J ^ n, ∃ Q ∈ I ^ n, d - f Q ∈ J ^ (n + 1) := by
    intro n d hd
    rw [← hmapn n] at hd
    change d ∈ Ideal.span _ at hd
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact ⟨q, hq, by simp⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨Q1, h1, e1⟩ := hx
      obtain ⟨Q2, h2, e2⟩ := hy
      refine ⟨Q1 + Q2, Ideal.add_mem _ h1 h2, ?_⟩
      rw [map_add, show x + y - (f Q1 + f Q2) = (x - f Q1) + (y - f Q2) by ring]
      exact Ideal.add_mem _ e1 e2
    | smul a x hxs hx =>
      obtain ⟨Q, hQ, e⟩ := hx
      have hxJ : x ∈ J ^ n := by rw [← hmapn n]; exact hxs
      obtain ⟨r, hr⟩ := hdec 1 a
      rw [pow_one] at hr
      refine ⟨MvPolynomial.C r * Q, Ideal.mul_mem_left _ _ hQ, ?_⟩
      rw [smul_eq_mul, map_mul, show f (MvPolynomial.C r) = ι r from MvPolynomial.eval₂Hom_C _ _ _,
        show a * x - ι r * f Q = x * (a - ι r) + ι r * (x - f Q) by ring]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ e)
      rw [pow_succ]
      exact Ideal.mul_mem_mul hxJ hr
  have hsurj : Function.Surjective Φ := by
    intro s
    have hLiftToNextPower : ∀ n (Q : MvPolynomial (Fin m) R), s - f Q ∈ J ^ n →
        ∃ Q', Q' - Q ∈ I ^ n ∧ s - f Q' ∈ J ^ (n + 1) := by
      intro n Q hQ
      obtain ⟨Q1, h1, e1⟩ := hApproxLift n _ hQ
      refine ⟨Q + Q1, by simpa using h1, ?_⟩
      rw [map_add, show s - (f Q + f Q1) = s - f Q - f Q1 by ring]
      exact e1
    choose F hF1 hF2 using hLiftToNextPower
    let seq : (n : ℕ) → {Q : MvPolynomial (Fin m) R // s - f Q ∈ J ^ n} := fun n =>
      Nat.rec ⟨0, by simp⟩ (fun n q => ⟨F n q.1 q.2, hF2 n q.1 q.2⟩) n
    have hseq : ∀ n, (seq (n + 1)).1 = F n (seq n).1 (seq n).2 := fun n => rfl
    let c : AdicCompletion.AdicCauchySequence I (MvPolynomial (Fin m) R) :=
      AdicCompletion.AdicCauchySequence.mk I _ (fun n => (seq n).1) (by
        intro n
        rw [SModEq.sub_mem, hIn, hseq, ← neg_sub]
        exact (Ideal.neg_mem_iff _).2 (hF1 n _ _))
    refine ⟨AdicCompletion.mk I _ c, ?_⟩
    rw [IsHausdorff.eq_iff_smodEq (I := J)]
    intro n
    have hJn : (J ^ n • ⊤ : Submodule S S) = J ^ n := by rw [smul_eq_mul, Ideal.mul_top]
    rw [SModEq.sub_mem, hJn, ← Ideal.Quotient.eq]
    show Ideal.Quotient.mk (J ^ n) (IsAdicComplete.liftRingHom J g hg (AdicCompletion.mk I _ c)) = _
    rw [IsAdicComplete.mk_liftRingHom, hg_mk, Ideal.Quotient.eq, ← neg_sub]
    exact (Ideal.neg_mem_iff _).2 (seq n).2
  have : IsNoetherianRing (AdicCompletion I (MvPolynomial (Fin m) R)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin m) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ Φ hsurj

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  (i : R →+* Ω) (j : S →+* Ω) (ι : R →+* S) {m : ℕ} (z : Fin m → R)
variable {w i j ι z}

theorem IsClosureCompletion.isNoetherianRing (_h : IsClosureCompletion w i j ι z) [IsNoetherianRing R]
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ paramIdeal ι z ^ N) (hcompl : IsAdicComplete (paramIdeal ι z) S) :
    IsNoetherianRing S :=
  haveI : IsAdicComplete (Ideal.span (Set.range (ι ∘ z))) S := hcompl
  isNoetherianRing_of_isAdicComplete_of_exists_sub_mem ι (ι ∘ z) hdec

end

end Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure

end ClosureCompletionNoetherian

section PBasisMaps

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
open Desingularization.LogResolution.ThickLocalUniformization

universe u

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasis_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {t : ι' → A} (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (e : A ≃+* B) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (e ∘ t) := by
  have hm : ∀ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (e ∘ t) I = e (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I) := by
    intro I; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow]
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hm, map_mul, map_pow]
  · intro b hb
    have hb' : e.symm f = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * (e.symm (b I)) ^ p := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hm, map_mul, map_pow, e.symm_apply_apply]
    have := hu (fun I => e.symm (b I)) hb'
    funext I
    have h2 := congrFun this I
    rw [← h2, e.apply_symm_apply]

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem TendsTo.pow_of_le_one {x : ℕ → Ω} {a : Ω} (ha : TendsTo w x a) (hx : ∀ n, w (x n) ≤ 1) (ha1 : w a ≤ 1) :
    ∀ k : ℕ, TendsTo w (fun n => x n ^ k) (a ^ k)
  | 0 => by simpa using TendsTo.const (w := w) (1 : Ω)
  | k + 1 => by
    have := (TendsTo.pow_of_le_one ha hx ha1 k).mul ha (fun n => by rw [Valuation.map_pow]; exact pow_le_one₀ (by positivity) (hx n)) ha1
    simpa [pow_succ] using this

theorem IsClosureCompletion.isPBasis_comp {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] (h : IsClosureCompletion w i j ι z) {n : ℕ} (t : Fin n → R)
    (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) (c : ℝ≥0) (hc : 0 < c)
    (hth : ∀ (a : (Fin n → Fin p) → R) (I : Fin n → Fin p),
      c * w (i (a I)) ^ p ≤ w (i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p))) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (ι ∘ t) := by
  have hm : ∀ J, j (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (ι ∘ t) J) = i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) := by
    intro J; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow, h.comp]
  have hmle : ∀ J, w (i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J)) ≤ 1 := fun J => h.le1 _
  have key : ∀ {X ε : ℝ≥0}, c * X ^ p < c * ε ^ p → X < ε := by
    intro X ε hX
    exact lt_of_pow_lt_pow_left₀ p (by positivity) (lt_of_mul_lt_mul_left hX (by positivity))
  have uniq : ∀ δ : (Fin n → Fin p) → Ω, (∀ J, δ J ∈ valuationClosure w (Set.range i)) →
      ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * δ J ^ p = 0 → ∀ J, δ J = 0 := by
    intro δ hδ h0 I
    apply eq_of_forall_sub_lt
    intro ε hε
    rw [sub_zero]
    set η : ℝ≥0 := min 1 c * ε with hηdef
    have hη : 0 < η := mul_pos (lt_min one_pos hc) hε
    choose x hx hxl using fun J => hδ J η hη
    choose b hb using hx
    have hsum : w (i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * b J ^ p)) < η ^ p := by
      have e : i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * b J ^ p) =
          ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * (x J - δ J) ^ p := by
        simp only [map_sum, map_mul, map_pow, hb, sub_pow_char, mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
      rw [e]
      apply map_sum_lt _ _ (pow_pos hη p)
      intro J _
      rw [Valuation.map_mul, Valuation.map_pow]
      calc w (i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J)) * w (x J - δ J) ^ p ≤ 1 * w (x J - δ J) ^ p :=
            mul_le_mul_of_nonneg_right (hmle J) (by positivity)
        _ < η ^ p := by
          rw [one_mul, Valuation.map_sub_swap]
          exact pow_lt_pow_left₀ (hxl J) (by positivity) hp.out.ne_zero
    have hηp : η ^ p ≤ c * ε ^ p := by
      rw [hηdef, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (pow_le_of_le_one (by positivity) (min_le_left _ _) hp.out.ne_zero) (min_le_right _ _)
    have hbI : w (i (b I)) < ε := key (lt_of_le_of_lt (hth b I) (lt_of_lt_of_le hsum hηp))
    have hηε : η ≤ ε := by
      rw [hηdef]; exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by rw [one_mul])
    rw [show δ I = (δ I - x I) + i (b I) by rw [hb]; ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_lt_of_le (hxl I) hηε) hbI)
  intro f
  obtain ⟨x, hx, hxf⟩ := exists_tendsTo_of_mem_valuationClosure (h.mem_valuationClosure f)
  choose r hr using hx
  choose a ha using fun k => (ht (r k)).exists
  have hcauchy : ∀ J, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N, w (i (a k J) - i (a l J)) < ε := by
    intro J ε hε
    obtain ⟨N, hN⟩ := hxf (c * ε ^ p) (by positivity)
    refine ⟨N, fun k hk l hl => key ?_⟩
    have h1 := hth (fun J => a k J - a l J) J
    have e : i (∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * (a k J - a l J) ^ p) = x k - x l := by
      rw [← hr k, ← hr l, ha k, ha l]
      simp only [map_sum, map_mul, map_pow, map_sub, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [e, map_sub] at h1
    calc c * w (i (a k J) - i (a l J)) ^ p ≤ w (x k - x l) := h1
      _ < c * ε ^ p := by
        rw [show x k - x l = (x k - j f) - (x l - j f) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hN k hk) (hN l hl))
  choose b hb using fun J => h.compl (fun k => i (a k J)) (hcauchy J)
  have hbcl : ∀ J, b J ∈ valuationClosure w (Set.range i) := fun J => mem_valuationClosure_of_tendsTo (fun k => ⟨a k J, rfl⟩) (hb J)
  choose A hA using fun J => (h.range (b J)).2 (hbcl J)
  have hb1 : ∀ J, w (b J) ≤ 1 := fun J => by rw [← hA J]; exact h.le_one _
  have hlim : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * b J ^ p := by
    have t1 : TendsTo w (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p)
        (∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * b J ^ p) :=
      TendsTo.sum _ fun J _ => (TendsTo.pow_of_le_one (w := w) (x := fun k => i (a k J)) (hb J) (fun k => h.le1 _) (hb1 J) p).const_mul _ (hmle J)
    have t2 : TendsTo w (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p) (j f) := by
      have : (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p) = x := by
        funext k; rw [← hr k, ha k]; simp only [map_sum, map_mul, map_pow]
      rw [this]; exact hxf
    exact t2.unique t1
  refine ⟨A, ?_, ?_⟩
  · apply h.inj
    rw [hlim, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, hm, hA]
  · intro b' hb'
    funext J
    have hδ := uniq (fun J => j (b' J) - j (A J)) (fun J => by rw [← map_sub]; exact h.mem_valuationClosure _) (by
      have e1 : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * j (b' J) ^ p := by
        rw [hb', map_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_mul, map_pow, hm]
      have e2 : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * j (A J) ^ p := by
        rw [hlim]; simp only [hA]
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← e1, ← e2, sub_self]) J
    exact h.inj (sub_eq_zero.1 hδ)

end

end Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure

end PBasisMaps

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing
variable {p : ℕ} [Fact p.Prime] [CharP Ω p] {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem isValuationLocal_centerRing (C : ValuationChart (normValuation Ω) K) : IsValuationLocal C.R.toSubring :=
  ⟨fun _ hf => normValuation_le_one_iff.1 (C.valuation_le_one hf), fun _ hf h => C.inv_mem hf (normValuation_eq_one_iff.2 h)⟩

theorem isNoetherianRing_centerRing_and_small_mem_pow (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) :
    IsNoetherianRing C.R.toSubring ∧ ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : C.R.toSubring, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal C.R.toSubring ^ N := by
  refine isNoetherianRing_and_chevalley_of_isThickPBasisRing (p := p) K.toSubfield (Desingularization.restrict (normValuation Ω) K) (fun _ => rfl) _ _ (isThickPBasisRing_comap_chartRing p hk C hT) ?_ (isValuationLocal_centerRing C).le
  ext x
  exact ⟨fun hx => ⟨⟨x, C.mem_of_mem_centerRing hx⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ hy⟩

theorem centerRing_over_subfield_of_le (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ)
    (hκ : κ.toSubring ≤ C.R.toSubring) : letI := algebraOfLE hκ; Algebra.EssFiniteType κ C.R.toSubring := by
  classical
  letI := algebraOfLE hκ
  obtain ⟨A, hA, hR⟩ := hG
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
  have hAR : ∀ f ∈ A, f ∈ C.R := fun f hf => by
    have : f ∈ (C.R : Set Ω) := by rw [hR]; exact le_centerSubalgebra A hf
    exact this
  have hSA : ∀ f ∈ S, f ∈ A := fun f hf => hS ▸ Algebra.subset_adjoin (Or.inr hf)
  let σ : Finset C.R.toSubring := S.attach.image fun f => ⟨f.1, hAR _ (hSA _ f.2)⟩
  have key : ∀ f (hf : f ∈ A), (⟨f, hAR f hf⟩ : C.R.toSubring) ∈ Algebra.adjoin κ (σ : Set C.R.toSubring) := by
    intro f hf
    have hf' : f ∈ Algebra.adjoin κ (S : Set Ω) := (mem_adjoin_union_iff_mem_adjoin hk κ _).1 (hS ▸ hf)
    have : ∀ (h : f ∈ C.R), (⟨f, h⟩ : C.R.toSubring) ∈ Algebra.adjoin κ (σ : Set C.R.toSubring) := by
      have hA' : ∀ g ∈ Algebra.adjoin κ (S : Set Ω), g ∈ C.R := fun g hg => hAR g (hS ▸ (mem_adjoin_union_iff_mem_adjoin hk κ _).2 hg)
      clear hf
      induction hf' using Algebra.adjoin_induction with
      | mem x hx => exact fun _ => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
      | algebraMap c => exact fun _ => Subalgebra.algebraMap_mem _ c
      | add x y hx hy ix iy => exact fun _ => add_mem (ix (hA' x hx)) (iy (hA' y hy))
      | mul x y hx hy ix iy => exact fun _ => mul_mem (ix (hA' x hx)) (iy (hA' y hy))
    exact this _
  refine (Algebra.essFiniteType_iff _ _).2 ⟨σ, fun s => ?_⟩
  have hs : (s : Ω) ∈ centerLocalization (normValuation Ω) A := by rw [← hR]; exact s.2
  obtain ⟨g, hg, h, hh, h1, e⟩ := hs
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  refine ⟨⟨h, hAR h hh⟩, key h hh, (isUnit_iff_norm_eq_one (isValuationLocal_centerRing C) _).2 (normValuation_eq_one_iff.1 h1), ?_⟩
  have : s * ⟨h, hAR h hh⟩ = ⟨g, hAR g hg⟩ := Subtype.ext (by change (s : Ω) * h = g; rw [e]; field_simp)
  rw [this]; exact key g hg

theorem isChartRing_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) : IsChartRing κ C.R.toSubring :=
  have hκ : κ.toSubring ≤ C.R.toSubring := (isBoundedAlgebraOverGround_centerRing (p := p) hG).gr
  isChartRing_of_isNoetherianRing hκ (isValuationLocal_centerRing C) (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).1 (centerRing_over_subfield_of_le hk hG hκ) (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).2

abbrev centerRingClosure (C : ValuationChart (normValuation Ω) K) : Subring Ω := C.R.toSubring.topologicalClosure
noncomputable def toCenterRingClosure (C : ValuationChart (normValuation Ω) K) : C.R →+* centerRingClosure C := Subring.inclusion C.R.toSubring.le_topologicalClosure
noncomputable def coordInClosure (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : centerRingClosure C := toCenterRingClosure C (coordInRing C i)

variable [CompleteSpace Ω]

theorem isClosureCompletion_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) : letI := isLocalRing_chartRing C
    ValuationClosure.IsClosureCompletion (normValuation Ω) C.R.val.toRingHom (centerRingClosure C).subtype (toCenterRingClosure C) (paramInRing C) := by
  letI := isLocalRing_chartRing C
  have hm : normLtOneIdeal C.R.toSubring = Ideal.span (Set.range (paramInRing C)) := by
    rw [span_paramInRing C]; ext f
    exact (mem_normLtOneIdeal_iff (isValuationLocal_centerRing C).le f).trans (normValuation_lt_one_iff.symm.trans (mem_maximalIdeal_chartRing_iff C f).symm)
  refine ⟨ValuationTransport.isCompleteValuation_nnnormValuation Ω, Subtype.val_injective, fun _ => rfl, fun x => ?_, fun r => C.valuation_le_one r.2,
    fun r => mem_maximalIdeal_chartRing_iff C r, span_paramInRing C, fun N => ?_⟩
  · have : x ∈ Set.range (centerRingClosure C).subtype ↔ x ∈ closure (C.R : Set Ω) :=
      ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [this, Metric.mem_closure_iff]
    constructor
    · intro h ε hε
      obtain ⟨b, hb, hd⟩ := h ε hε
      exact ⟨b, ⟨⟨b, hb⟩, rfl⟩, by rw [dist_eq_norm] at hd; exact_mod_cast hd⟩
    · intro h ε hε
      obtain ⟨_, ⟨b, rfl⟩, hd⟩ := h ⟨ε, hε.le⟩ hε
      exact ⟨b, b.2, by rw [dist_eq_norm]; exact_mod_cast hd⟩
  · obtain ⟨ε, hε, h⟩ := (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).2 N
    exact ⟨⟨ε, hε.le⟩, hε, fun r hr => hm ▸ h r (by exact_mod_cast hr)⟩

structure IsNoetherianLocalClosure (p : ℕ) (C : ValuationChart (normValuation Ω) K) : Prop where
  noeth : IsNoetherianRing (centerRingClosure C)
  loc : IsValuationLocal (centerRingClosure C)
  pb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInClosure C)
  max : ∀ s : centerRingClosure C, ‖(s : Ω)‖ < 1 → s ∈ Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C))
  dec : ∀ (N : ℕ) (s : centerRingClosure C), ∃ r : C.R, s - toCenterRingClosure C r ∈ Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C)) ^ N
  res : ∀ s : centerRingClosure C, ∃ r : C.R, ‖(s : Ω) - r‖ < 1

theorem isNoetherianLocalClosure_centerRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) : IsNoetherianLocalClosure p C := by
  letI := isLocalRing_chartRing C
  have h := isClosureCompletion_centerRing hk p C hT
  haveI := C.isNoetherianRing_centerRing hk
  haveI := h.isLocalRing
  obtain ⟨c, hc, hb⟩ := AdmissibleGaussIdeals.exists_pos_mul_valuation_pow_le_sum_pMonomial (isThickPBasisRing_comap_chartRing p hk C hT)
  have hp := h.isPBasis_comp (p := p) (coordInRing C ∘ finIdxEquiv C) (isPBasis_comp_equiv _ (isPBasis_coordInRing C hk)) c hc (fun a I => by
    have := hb (fun I => ⟨a I, C.mem_of_mem_centerRing (a I).2⟩) I
    refine this.trans (le_of_eq ?_)
    change normValuation Ω _ = normValuation Ω _
    congr 1
    simp [pMonomial, coordInField, coordInRing])
  haveI : CharP (centerRingClosure C) p := RingHom.charP (centerRingClosure C).subtype Subtype.val_injective p
  refine ⟨h.isNoetherianRing h.exists_sub_mem_paramIdeal_pow h.isAdicComplete_paramIdeal, ⟨fun x hx => normValuation_le_one_iff.1 (h.le_one ⟨x, hx⟩), fun x hx h1 => ?_⟩, ?_,
    fun s hs => ?_, h.exists_sub_mem_paramIdeal_pow, fun s => (h.exists_sub_lt_one s).imp fun r hr => normValuation_lt_one_iff.1 hr⟩
  · obtain ⟨u, hu⟩ := ((h.isUnit_iff ⟨x, hx⟩).2 (normValuation_eq_one_iff.2 h1)).exists_right_inv
    have e : x * (u : Ω) = 1 := congrArg Subtype.val hu
    rw [← eq_inv_of_mul_eq_one_right e]; exact u.2
  · have := isPBasis_comp_equiv (finIdxEquiv C).symm hp
    convert this using 1
    funext i; simp [coordInClosure]
  · change s ∈ ValuationClosure.paramIdeal _ _
    rw [h.paramIdeal_eq_maximalIdeal, h.mem_maximalIdeal_iff_lt_one]; exact normValuation_lt_one_iff.2 hs

omit [CompleteSpace Ω] in
theorem norm_monomial_injective (C : ValuationChart (normValuation Ω) K) : Function.Injective fun α : Fin C.r → ℕ => ‖∏ i, C.x i ^ α i‖ := by
  intro α β h
  have h0 : ∀ i, normValuation Ω (C.x i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (C.monomialCoords_ne_zero i)
  have h1 : ∏ i, normValuation Ω (C.x i) ^ α i = ∏ i, normValuation Ω (C.x i) ^ β i := by
    have : normValuation Ω (∏ i, C.x i ^ α i) = normValuation Ω (∏ i, C.x i ^ β i) := NNReal.eq h
    simpa only [map_prod, map_pow] using this
  have := C.valIndep.2 (fun i => (α i : ℤ) - β i) (by
    simp only [zpow_sub₀ (h0 _), zpow_natCast, Finset.prod_div_distrib, h1]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  funext i; have := congrFun this i; simp only [Pi.zero_apply] at this; omega

omit [CompleteSpace Ω] in
theorem adaptedCoordinatePoint_of_isPBasis (ho : IsNormSurjective Ω) (C : ValuationChart (normValuation Ω) K) (T : Subring Ω) (hT : IsValuationLocal T) (ι : C.R →+* T) (hι : ∀ r, (ι r : Ω) = r)
    (hp : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p fun i => ι (coordInRing C i))
    (hm : ∀ s : T, ‖(s : Ω)‖ < 1 → s ∈ Ideal.span (Set.range (ι ∘ paramInRing C))) : MonomialBoundsOnBall.AdaptedCoordinatePoint p (fun i => ι (coordInRing C i)) T.subtype := by
  refine ⟨hp, fun f => hT.le f f.2, fun f hf => ?_, fun i => ?_, fun j => ?_, fun i => ?_, ?_, ho⟩
  · have h1 : ‖(f : Ω)‖ < 1 := lt_of_le_of_ne (hT.le f f.2) fun h => hf ((isUnit_iff_norm_eq_one hT f).2 h)
    refine Ideal.span_mono ?_ (hm f h1)
    rintro _ ⟨j, rfl⟩
    refine ⟨finSumFinEquiv.symm j, congrArg ι (Subtype.ext ?_)⟩
    simp only [paramInRing, coordInRing]
    rcases finSumFinEquiv.symm j with a | a <;> rfl
  · change ‖(ι _ : Ω)‖ < 1; rw [hι]; exact normValuation_lt_one_iff.1 (C.x_mem i).2
  · change ‖(ι _ : Ω)‖ < 1; rw [hι]; exact normValuation_lt_one_iff.1 (C.y_mem j).2
  · change (ι _ : Ω) ≠ 0; rw [hι]; exact C.monomialCoords_ne_zero i
  · convert norm_monomial_injective C using 3 with α
    simp only [MonomialBoundsOnBall.xMonomial, map_prod, map_pow]
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ α i) (hι _)

omit [CompleteSpace Ω] [IsUltrametricDist Ω] in
theorem ringHom_apply_eq_of_mem_bot (p : ℕ) [Fact p.Prime] [CharP Ω p] {T : Type u} [CommRing T] (j σ : T →+* Ω) (hj : Function.Injective j)
    (x : T) (hx : j x ∈ (⊥ : Subfield Ω)) : σ x = j x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : Ω) = j x := by
    letI : Algebra (ZMod p) Ω := ZMod.algebra Ω p
    have : (⊥ : Subfield Ω) ≤ (algebraMap (ZMod p) Ω).fieldRange := bot_le
    obtain ⟨c, hc⟩ := this hx
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨n, by rw [← hc, map_intCast]⟩
  have : x = n := hj (by rw [← hn, map_intCast])
  rw [this, map_intCast, map_intCast]

theorem exists_monomial_hull_of_subring (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (C : ValuationChart (normValuation Ω) K) (T : Subring Ω)
    (hN : IsNoetherianRing T) (hT : IsValuationLocal T) (ι : C.R →+* T) (hι : ∀ r, (ι r : Ω) = r)
    (hd : MonomialBoundsOnBall.AdaptedCoordinatePoint p (fun i => ι (coordInRing C i)) T.subtype) (S : Subalgebra k Ω) (hS : S.toSubring ≤ T) (z : S) :
    ∃ E : Finset (Fin C.r → ℕ), ((z : Ω) ≠ 0 → E.Nonempty) ∧
      (∀ b : ℝ, (∀ π, IsInUnitBall S C.x π → ‖π z‖ ≤ b) → ∀ α ∈ E, ‖∏ i, C.x i ^ α i‖ ≤ b) ∧
      ∀ (μ : Ω) (T' : Subring Ω), T ≤ T' → (∀ α ∈ E, (∏ i, C.x i ^ α i) / μ ∈ T') → (z : Ω) / μ ∈ T' := by
  haveI := isLocalRing_of_isValuationLocal hT
  haveI : CharP T p := RingHom.charP T.subtype Subtype.val_injective p
  have hx : ∀ α, ((MonomialBoundsOnBall.xMonomial (fun i => ι (coordInRing C i)) α : T) : Ω) = ∏ i, C.x i ^ α i := fun α => by
    simp only [MonomialBoundsOnBall.xMonomial]; push_cast
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ α i) (hι _)
  obtain ⟨E, h1, h2, h3⟩ := MonomialBoundsOnBall.memSpanMonomialsBoundedOnBall p T Ω _ _ hd ⟨z, hS z.2⟩
  refine ⟨E, fun h0 => h1 fun h => h0 (congrArg Subtype.val h), fun b hb α hα => ?_, fun μ T' hle hE => ?_⟩
  · have hb' : ∀ θ : ℝ, θ < 1 → θ * ‖∏ i, C.x i ^ α i‖ ≤ b := fun θ hθ => by
      obtain ⟨σ, ⟨-, ⟨δ, hδ, hc⟩, hfx, -⟩, hσ⟩ := h3 α hα θ hθ
      let π : S →ₐ[k] Ω :=
        { σ.comp (Subring.inclusion hS) with
          commutes' := fun c => ringHom_apply_eq_of_mem_bot p T.subtype σ Subtype.val_injective ⟨_, hS (S.algebraMap_mem c)⟩ (hk c) }
      have := hb π ⟨⟨δ, hδ, fun f => hc ⟨f, hS f.2⟩⟩, fun i f hf => by
        have e : (⟨f, hS f.2⟩ : T) = ι (coordInRing C (Sum.inl i)) := Subtype.ext (hf.trans (hι (coordInRing C (Sum.inl i))).symm)
        have : π f = f := by
          change σ ⟨f, hS f.2⟩ = f
          rw [e, hfx i]; exact (hι _).trans hf.symm
        rw [this, sub_self, norm_zero]; exact norm_pos_iff.2 (C.monomialCoords_ne_zero i)⟩
      rw [← hx]; exact hσ.trans this
    by_contra hlt
    push_neg at hlt
    set m := ‖∏ i, C.x i ^ α i‖
    have hb0 : 0 ≤ b := by simpa using hb' 0 zero_lt_one
    have hm : 0 < m := hb0.trans_lt hlt
    have := hb' ((b / m + 1) / 2) (by have := (div_lt_one hm).2 hlt; linarith)
    have e : (b / m + 1) / 2 * m = (b + m) / 2 := by field_simp
    rw [e] at this; linarith
  · have : ∀ g ∈ Ideal.span (MonomialBoundsOnBall.xMonomial (fun i => ι (coordInRing C i)) '' (E : Set (Fin C.r → ℕ))), (g : Ω) / μ ∈ T' := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx' => obtain ⟨α, hα, rfl⟩ := hx'; rw [hx]; exact hE α hα
      | zero => simpa using T'.zero_mem
      | add x y _ _ ix iy => rw [Subring.coe_add, add_div]; exact add_mem ix iy
      | smul a x _ ix => rw [smul_eq_mul, Subring.coe_mul, mul_div_assoc]; exact mul_mem (hle a.2) ix
    exact this _ h2

variable [IsAlgClosed Ω]

theorem mem_centerRingClosure_of_mem_localHenselization (C : ValuationChart (normValuation Ω) K) (hN : IsNoetherianRing C.R.toSubring) {z : Ω} (hz : z ∈ localHenselization κ C.R) : z ∈ centerRingClosure C := by
  rw [localHenselization_centerRing_eq_henselValues] at hz
  exact completionImage_subset_closure (isValuationLocal_centerRing C).le hN (henselValues_subset_completionImage (isValuationLocal_centerRing C).le hN hz)

theorem div_mem_localHenselization_of_mem_closure (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) {z b : Ω} (hz : z ∈ localHenselization κ C.R) (hb : b ∈ localHenselization κ C.R)
    (hq : z / b ∈ centerRingClosure C) : z / b ∈ localHenselization κ C.R := by
  rw [localHenselization_centerRing_eq_henselValues] at hz hb ⊢
  exact div_mem_henselValues_of_mem_completionImage (isChartRing_centerRing hk p hG hT) hz hb
    (closure_subset_completionImage (isValuationLocal_centerRing C).le (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).1 (isNoetherianRing_centerRing_and_small_mem_pow hk p C hT).2 hq)

theorem div_mem_localHenselization_of_denominator_mem (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κ) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) {z μ : Ω} (hz : z ∈ localHenselization κ C.R) (hμ : μ ∈ K)
    (hq : z / μ ∈ centerRingClosure C) : z / μ ∈ localHenselization κ C.R := by
  have H : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hG
  obtain ⟨g, hg, h, hh, h0, rfl⟩ := C.exists_eq_div hμ
  rw [div_div_eq_mul_div] at hq ⊢
  exact div_mem_localHenselization_of_mem_closure hk p hG hT (H.mem_henselizationSubalgebra_iff.1 (mul_mem (H.mem_henselizationSubalgebra_iff.2 hz) (H.le_henselizationSubalgebra hh))) (H.mem_henselizationSubalgebra_iff.1 (H.le_henselizationSubalgebra hg)) hq

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
