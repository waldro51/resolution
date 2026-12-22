module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
public import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationMemPow
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionNoetherian
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PrimeRegularParameter

@[expose] public section

section ParameterIdealCompleteness

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem CompletionSetting.exists_eq_of_mem_valuationClosure (h : CompletionSetting w i j ι z) {a : Ω} (ha : a ∈ valuationClosure w (Set.range i)) : ∃ s : S, j s = a :=
  (h.range a).2 ha

theorem CompletionSetting.exists_eq_of_tendsTo (h : CompletionSetting w i j ι z) {x : ℕ → S} {a : Ω} (hx : TendsTo w (fun n => j (x n)) a) :
    ∃ s : S, j s = a :=
  h.exists_eq_of_mem_valuationClosure (valuationClosure_valuationClosure_subset (mem_valuationClosure_of_tendsTo (fun n => h.mem_valuationClosure (x n)) hx))

theorem CompletionSetting.exists_lt_one_forall_valuation_le_pow_of_mem (h : CompletionSetting w i j ι z) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ (N : ℕ) (s : S), s ∈ parameterIdeal ι z ^ N → w (j s) ≤ ρ ^ N := by
  refine ⟨Finset.univ.sup (fun k => w (i (z k))), ?_, ?_⟩
  · exact (Finset.sup_lt_iff (by norm_num)).2 fun k _ => h.valuation_param_lt_one k
  set ρ := Finset.univ.sup (fun k => w (i (z k)))
  have h1 : ∀ s ∈ parameterIdeal ι z, w (j s) ≤ ρ := by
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
      calc w (j a) * w (j x) ≤ 1 * ρ := mul_le_mul' (h.valuation_image_le_one a) hx
        _ = ρ := one_mul _
  intro N
  induction N with
  | zero => intro s _; simpa using h.valuation_image_le_one s
  | succ N ih =>
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [map_mul, Valuation.map_mul, pow_succ]
      exact mul_le_mul' (ih a ha) (h1 b hb)
    · intro x y hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)

theorem CompletionSetting.tendsTo_zero_of_valuation_le_pow (_h : CompletionSetting w i j ι z) {ρ : ℝ≥0} (hρ : ρ < 1) {y : ℕ → Ω}
    (hy : ∀ k, w (y k) ≤ ρ ^ k) : TendsTo w y 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero]
  exact lt_of_le_of_lt (le_trans (hy n) (pow_le_pow_of_le_one (by positivity) hρ.le hn)) hN

theorem CompletionSetting.exists_tendsTo_of_sub_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) (N : ℕ) (f : ℕ → S)
    (hf : ∀ k, f (k + 1) - f k ∈ parameterIdeal ι z ^ (N + k)) :
    ∃ s ∈ parameterIdeal ι z ^ N, TendsTo w (fun K => j (f K)) (j (f 0 + s)) := by
  classical
  obtain ⟨ρ, hρ, hb⟩ := h.exists_lt_one_forall_valuation_le_pow_of_mem
  have hfg : (parameterIdeal ι z).FG := ⟨Finset.univ.image (ι ∘ z), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  obtain ⟨q, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.FG.pow hfg N)
  have hmem : ∀ k, f (k + 1) - f k ∈ (parameterIdeal ι z ^ k) • Submodule.span S (Set.range g) := by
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
  choose a ha using fun l => exists_tendsTo_sum_range_of_tendsTo_zero h.compl (fun k => j (c k l)) (h.tendsTo_zero_of_valuation_le_pow hρ (hcb l))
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
    exact (TendsTo.const _).add (TendsTo.sum _ fun l _ => (ha l).const_mul _ (h.valuation_image_le_one _))

theorem CompletionSetting.map_span_range_pow_eq_parameterIdeal_pow (_h : CompletionSetting w i j ι z) (N : ℕ) :
    Ideal.map ι (Ideal.span (Set.range z) ^ N) = parameterIdeal ι z ^ N := by
  rw [Ideal.map_pow, Ideal.map_span, parameterIdeal, Set.range_comp]

theorem CompletionSetting.map_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) {N : ℕ} {r : R} (hr : r ∈ Ideal.span (Set.range z) ^ N) :
    ι r ∈ parameterIdeal ι z ^ N := by
  rw [← h.map_span_range_pow_eq_parameterIdeal_pow N]; exact Ideal.mem_map_of_mem _ hr

theorem CompletionSetting.exists_pos_mem_parameterIdeal_pow_of_valuation_lt (h : CompletionSetting w i j ι z) :
    ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N := by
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
  have hstep : ∀ k, ι (r' (k + 1)) - ι (r' k) ∈ parameterIdeal ι z ^ (N + k) := by
    intro k
    rw [← map_sub]
    apply h.map_mem_parameterIdeal_pow
    apply hεc
    rw [map_sub, show i (r' (k + 1)) - i (r' k) = (j s - i (r' k)) - (j s - i (r' (k + 1))) by ring]
    exact lt_of_lt_of_le (lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (hd k) (lt_of_lt_of_le (hd (k + 1)) (hδanti k)))) (hδε k)
  obtain ⟨s', hs', ht⟩ := h.exists_tendsTo_of_sub_mem_parameterIdeal_pow N (fun n => ι (r' n)) hstep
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
  exact Ideal.add_mem _ (h.map_mem_parameterIdeal_pow h0) hs'

theorem CompletionSetting.exists_sub_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) (N : ℕ) (s : S) : ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N := by
  obtain ⟨ε, hε, hsm⟩ := h.exists_pos_mem_parameterIdeal_pow_of_valuation_lt N
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s ε hε
  exact ⟨r, hsm _ (by rw [map_sub, h.comp]; exact hr)⟩

theorem CompletionSetting.parameterIdeal_eq_maximalIdeal (h : CompletionSetting w i j ι z) [IsLocalRing S] : parameterIdeal ι z = maximalIdeal S := by
  apply le_antisymm
  · rw [parameterIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, h.mem_maximalIdeal_iff_valuation_lt_one, Function.comp_apply, h.comp]
    exact h.valuation_param_lt_one k
  · intro s hs
    rw [h.mem_maximalIdeal_iff_valuation_lt_one] at hs
    obtain ⟨ε, hε, hsm⟩ := h.exists_pos_mem_parameterIdeal_pow_of_valuation_lt 1
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h.mem_valuationClosure s (min ε 1) (lt_min hε one_pos)
    have hr1 : w (i r) < 1 := by
      rw [show i r = j s - (j s - i r) by ring]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs (lt_of_lt_of_le hr (min_le_right _ _)))
    have hrm : r ∈ Ideal.span (Set.range z) ^ 1 := by
      rw [pow_one, h.span]; exact (h.max r).2 hr1
    have h1 : s - ι r ∈ parameterIdeal ι z ^ 1 :=
      hsm _ (by rw [map_sub, h.comp]; exact lt_of_lt_of_le hr (min_le_left _ _))
    have h2 := h.map_mem_parameterIdeal_pow hrm
    rw [pow_one] at h1 h2
    simpa using Ideal.add_mem _ h1 h2

theorem CompletionSetting.isAdicComplete_parameterIdeal (h : CompletionSetting w i j ι z) : IsAdicComplete (parameterIdeal ι z) S := by
  obtain ⟨ρ, hρ, hb⟩ := h.exists_lt_one_forall_valuation_le_pow_of_mem
  have hsm : ∀ (n : ℕ) (x : S), (parameterIdeal ι z ^ n • (⊤ : Submodule S S)) = parameterIdeal ι z ^ n := fun n x => by
    rw [smul_eq_mul, Ideal.mul_top]
  have H : IsHausdorff (parameterIdeal ι z) S := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n, x ∈ parameterIdeal ι z ^ n := fun n => by
      have := SModEq.sub_mem.mp (hx n)
      rw [sub_zero, hsm n x] at this; exact this
    apply h.inj
    rw [map_zero]
    have := eq_of_forall_valuation_sub_lt (w := w) (a := j x) (b := 0) (fun ε hε => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
      rw [sub_zero]; exact lt_of_le_of_lt (hb n x (hx' n)) hn)
    exact this
  have P : IsPrecomplete (parameterIdeal ι z) S := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ {a b : ℕ}, a ≤ b → f b - f a ∈ parameterIdeal ι z ^ a := by
      intro a b hab
      have := SModEq.sub_mem.mp (hf hab)
      rw [hsm a (f a)] at this
      rw [← neg_sub]; exact neg_mem this
    have hser : ∀ n, ∃ s ∈ parameterIdeal ι z ^ n, TendsTo w (fun K => j (f (n + K))) (j (f n + s)) := by
      intro n
      obtain ⟨s, hs, ht⟩ := h.exists_tendsTo_of_sub_mem_parameterIdeal_pow n (fun K => f (n + K)) (fun k => by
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

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity

end ParameterIdealCompleteness

section CompletionRegularLocalRing

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem mem_minimalPrimes_of_pow_le {A : Type*} [CommRing A] {I P : Ideal A} [hP : P.IsPrime]
    (hIP : I ≤ P) {c : ℕ} (hc : P ^ c ≤ I) : P ∈ I.minimalPrimes := by
  refine ⟨⟨hP, hIP⟩, fun Q hQ _ => ?_⟩
  intro x hx
  exact hQ.1.mem_of_pow_mem c (hQ.2 (hc (Ideal.pow_mem_pow hx c)))

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem map_span_eq_parameterIdeal : Ideal.map ι (Ideal.span (Set.range z)) = parameterIdeal ι z := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem spanFinrank_parameterIdeal_le : (parameterIdeal ι z).spanFinrank ≤ m := by
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range (ι ∘ z))) ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

theorem CompletionSetting.exists_valuation_le_pow_of_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ (N : ℕ) (s : S), s ∈ parameterIdeal ι z ^ N → w (j s) ≤ ρ ^ N := by
  classical
  set ρ : ℝ≥0 := Finset.univ.sup (fun k => w (i (z k))) with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, Finset.sup_lt_iff (by simp)]
    exact fun k _ => h.valuation_param_lt_one k
  have h1 : ∀ s ∈ parameterIdeal ι z, w (j s) ≤ ρ := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simp only [Function.comp_apply, h.comp]
      exact Finset.le_sup (f := fun k => w (i (z k))) (Finset.mem_univ k)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, Valuation.map_mul]
      calc w (j a) * w (j x) ≤ 1 * ρ := mul_le_mul' (h.valuation_image_le_one a) hx
        _ = ρ := one_mul _
  refine ⟨ρ, hρ1, fun N => ?_⟩
  induction N with
  | zero => intro s _; simpa using h.valuation_image_le_one s
  | succ N ih =>
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [map_mul, Valuation.map_mul, pow_succ]
      exact mul_le_mul' (ih a ha) (h1 b hb)
    · intro x y hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)

theorem CompletionSetting.mem_span_pow_of_map_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N)
    (N : ℕ) (x : R) (hx : ι x ∈ parameterIdeal ι z ^ N) : x ∈ Ideal.span (Set.range z) ^ N := by
  obtain ⟨ρ, hρ1, hρ⟩ := h.exists_valuation_le_pow_of_mem_parameterIdeal_pow
  obtain ⟨ε, hε, hεN⟩ := h.chart N
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hρ1
  rw [← map_span_eq_parameterIdeal, ← Ideal.map_pow] at hx
  have hx' : ι x ∈ Submodule.span S (ι '' ((Ideal.span (Set.range z) ^ N : Ideal R) : Set R)) := hx
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hx'
  choose a ha haeq using fun k => (g k).2
  choose b hb using fun k => hdec M (f k)
  set y := ∑ k, b k * a k with hy_def
  have hy : y ∈ Ideal.span (Set.range z) ^ N :=
    Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (ha k)
  have hxy : ι (x - y) ∈ parameterIdeal ι z ^ M := by
    have e : ι (x - y) = ∑ k, (f k - ι (b k)) * ι (a k) := by
      rw [map_sub, ← hfg, hy_def, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, haeq, smul_eq_mul, sub_mul]
    rw [e]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hb k)
  have hw : w (i (x - y)) < ε := by
    rw [← h.comp]; exact lt_of_le_of_lt (hρ M _ hxy) hM
  have e2 : x = (x - y) + y := by ring
  rw [e2]
  exact Ideal.add_mem _ (hεN _ hw) hy

theorem CompletionSetting.ringKrullDim_eq (h : CompletionSetting w i j ι z) [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    (hdim : ringKrullDim R = m) (hjz : parameterIdeal ι z = maximalIdeal S)
    (_hsmall : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N)
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N) : ringKrullDim S = m := by
  classical
  apply le_antisymm
  · calc ringKrullDim S ≤ (maximalIdeal S).spanFinrank := ringKrullDim_le_spanFinrank_maximalIdeal S
      _ ≤ m := by
        rw [← hjz]
        exact_mod_cast (spanFinrank_parameterIdeal_le (ι := ι) (z := z))
  · obtain ⟨s, hsmin, hscard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hscard]
    have hsle : Ideal.span (s : Set S) ≤ maximalIdeal S := hsmin.1.2
    obtain ⟨c, hc⟩ : ∃ c, maximalIdeal S ^ c ≤ Ideal.span (s : Set S) := by
      apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun Q ⟨hsQ, hQ⟩ => hsmin.2 ⟨hQ, hsQ⟩ (le_maximalIdeal hQ.ne_top)
    choose rr hrr using hdec (c + 1)
    set T : Finset R := s.image rr with hT_def
    have hTmax : Ideal.span (T : Set R) ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      intro x hx
      rw [hT_def, Finset.coe_image] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      have hgS : g ∈ maximalIdeal S := hsle (Ideal.subset_span hg)
      have h1 : ι (rr g) ∈ maximalIdeal S := by
        have e : ι (rr g) = g - (g - ι (rr g)) := by ring
        rw [e]; refine Ideal.sub_mem _ hgS ?_
        rw [← hjz]; exact Ideal.pow_le_self (Nat.succ_ne_zero c) (hrr g)
      rw [h.mem_maximalIdeal_iff_valuation_lt_one, h.comp] at h1
      exact (h.max _).2 h1
    have hpow : maximalIdeal R ^ c ≤ Ideal.span (T : Set R) := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson ⊥)
      intro x hx
      have hxS : ι x ∈ Ideal.span (s : Set S) := by
        apply hc
        rw [← hjz, ← map_span_eq_parameterIdeal, ← Ideal.map_pow, h.span]
        exact Ideal.mem_map_of_mem _ hx
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hxS
      choose b hb using fun k => hdec (c + 1) (f k)
      set y := ∑ k, b k * rr (g k) with hy_def
      have hy : y ∈ Ideal.span (T : Set R) := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _
        (Ideal.subset_span (by rw [hT_def, Finset.coe_image]; exact ⟨_, (g k).2, rfl⟩))
      have hxy : ι (x - y) ∈ parameterIdeal ι z ^ (c + 1) := by
        have e : ι (x - y) = ∑ k, (f k * ((g k : S) - ι (rr (g k))) + (f k - ι (b k)) * ι (rr (g k))) := by
          rw [map_sub, ← hfg, hy_def, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, smul_eq_mul]; ring
        rw [e]
        exact Ideal.sum_mem _ fun k _ =>
          Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hrr _)) (Ideal.mul_mem_right _ _ (hb k))
      have hxy' := h.mem_span_pow_of_map_mem_parameterIdeal_pow hdec (c + 1) _ hxy
      rw [h.span] at hxy'
      have e2 : x = y + (x - y) := by ring
      rw [e2]
      refine Submodule.add_mem_sup hy ?_
      rw [Ideal.smul_eq_mul, ← pow_succ']
      exact hxy'
    have hmin : maximalIdeal R ∈ (Ideal.span (T : Set R)).minimalPrimes :=
      mem_minimalPrimes_of_pow_le hTmax hpow
    have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    have hT : T.card ≤ s.card := Finset.card_image_le
    rw [← hdim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 (hh.trans (by exact_mod_cast hT))

theorem CompletionSetting.isRegularLocalRing (h : CompletionSetting w i j ι z) [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    (hdim : ringKrullDim R = m) (hjz : parameterIdeal ι z = maximalIdeal S)
    (hsmall : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N)
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N) : IsRegularLocalRing S := by
  have hd := h.ringKrullDim_eq hdim hjz hsmall hdec
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hd, ← hjz]
  exact_mod_cast (spanFinrank_parameterIdeal_le (ι := ι) (z := z))

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity

end CompletionRegularLocalRing

section CompletionPBasis

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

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

theorem TendsTo.pow_of_valuation_le_one {x : ℕ → Ω} {a : Ω} (ha : TendsTo w x a) (hx : ∀ n, w (x n) ≤ 1) (ha1 : w a ≤ 1) :
    ∀ k : ℕ, TendsTo w (fun n => x n ^ k) (a ^ k)
  | 0 => by simpa using TendsTo.const (w := w) (1 : Ω)
  | k + 1 => by
    have := (TendsTo.pow_of_valuation_le_one ha hx ha1 k).mul ha (fun n => by rw [Valuation.map_pow]; exact pow_le_one₀ (by positivity) (hx n)) ha1
    simpa [pow_succ] using this

theorem CompletionSetting.isLocalHom (h : CompletionSetting w i j ι z) : IsLocalHom ι := by
  refine ⟨fun r hr => ?_⟩
  rw [h.isUnit_iff_valuation_eq_one, h.comp] at hr
  exact h.isUnit_of_valuation_eq_one hr

theorem CompletionSetting.isPBasis_residue_comp {p : ℕ} [Fact p.Prime] (h : CompletionSetting w i j ι z) [IsLocalRing S] {e : ℕ} (W : Fin e → R)
    (hW : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (IsLocalRing.residue R ∘ W)) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (IsLocalRing.residue S ∘ (ι ∘ W)) := by
  have := h.isLocalHom
  have hbij : Function.Bijective (ResidueField.map ι) := by
    refine ⟨(ResidueField.map ι).injective, fun y => ?_⟩
    obtain ⟨s, rfl⟩ := residue_surjective y
    obtain ⟨r, hr⟩ := h.exists_valuation_sub_lt_one s
    refine ⟨residue R r, ?_⟩
    rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, h.mem_maximalIdeal_iff_valuation_lt_one, map_sub, h.comp,
      Valuation.map_sub_swap]
    exact hr
  have e := isPBasis_map_ringEquiv hW (RingEquiv.ofBijective _ hbij)
  have hfun : (RingEquiv.ofBijective _ hbij) ∘ (IsLocalRing.residue R ∘ W) = IsLocalRing.residue S ∘ (ι ∘ W) := by
    funext k
    simp [ResidueField.map_residue]
  rwa [hfun] at e

theorem CompletionSetting.isPBasis_comp_of_isThick {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] (h : CompletionSetting w i j ι z) {n : ℕ} (t : Fin n → R)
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
    apply eq_of_forall_valuation_sub_lt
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
      apply valuation_sum_lt _ _ (pow_pos hη p)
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
  have hb1 : ∀ J, w (b J) ≤ 1 := fun J => by rw [← hA J]; exact h.valuation_image_le_one _
  have hlim : j f = ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * b J ^ p := by
    have t1 : TendsTo w (fun k => ∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * i (a k J) ^ p)
        (∑ J, i (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J) * b J ^ p) :=
      TendsTo.sum _ fun J _ => (TendsTo.pow_of_valuation_le_one (w := w) (x := fun k => i (a k J)) (hb J) (fun k => h.le1 _) (hb1 J) p).const_mul _ (hmle J)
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

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity

end CompletionPBasis

open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_pos_mul_valuation_coeff_pow_le_of_isThick {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω)
    (L : IntermediateField κ Ω) (hthick : IsThick p (Desingularization.restrict w L)) (R : Subalgebra κ L) [IsFractionRing R L]
    {n : ℕ} (t : Fin n → R) (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (a : (Fin n → Fin p) → R) (I : Fin n → Fin p),
      c * w (((a I : R) : L) : Ω) ^ p ≤ w ((((∑ J, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p : R)) : L) : Ω) := by
  classical
  set eq := Fintype.equivFin (Fin n → Fin p) with heq
  set N := Fintype.card (Fin n → Fin p)
  let b : Fin N → L := fun k => ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t (eq.symm k) : R) : L)
  have hsum : ∀ a : (Fin n → Fin p) → R,
      ∑ k, b k * ((a (eq.symm k) : R) : L) ^ p = ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p : R) : L) := by
    intro a
    have h1 : ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * a I ^ p : R) : L) =
        ∑ I, ((Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I : R) : L) * ((a I : R) : L) ^ p := by
      push_cast; rfl
    rw [h1, ← Equiv.sum_comp eq.symm]
  have hind : Desingularization.LogResolution.ThickLocalUniformization.IsPIndependent p b := by
    intro a ha
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ a
    choose r hr using fun k => hd k (Finset.mem_univ k)
    have h0 : ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * r (eq I) ^ p = 0 := by
      apply IsFractionRing.injective R L
      rw [map_zero]
      have : ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t I * r (eq I) ^ p : R) : L) = (d : L) ^ p * ∑ k, b k * a k ^ p := by
        rw [← hsum (fun I => r (eq I))]
        simp only [Equiv.apply_symm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := hr k
        simp only [Algebra.smul_def] at this
        change ((r k : R) : L) = _ at this
        rw [this, show algebraMap R L (d : R) = ((d : R) : L) from rfl]
        ring
      exact this.trans (by rw [ha, mul_zero])
    obtain ⟨_, -, huniq⟩ := ht 0
    have hr0 : (fun I => r (eq I)) = fun _ => 0 := by
      have e1 := huniq (fun I => r (eq I)) h0.symm
      have e2 := huniq (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
      rw [e1, e2]
    intro k
    have hrk : r k = 0 := by simpa using congr_fun hr0 (eq.symm k)
    have := hr k
    rw [hrk, map_zero, Algebra.smul_def] at this
    have hd0 : algebraMap R L (d : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    exact (mul_eq_zero.mp this.symm).resolve_left hd0
  obtain ⟨c, hc, hcb⟩ := hthick N b hind
  refine ⟨c, hc, fun a I => ?_⟩
  have h1 := hcb (fun k => ((a (eq.symm k) : R) : L)) (eq I)
  simp only [Equiv.symm_apply_apply] at h1
  rw [hsum a] at h1
  exact h1

theorem fin_append_comp {α β : Type*} (f : α → β) {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    Fin.append (f ∘ u) (f ∘ v) = f ∘ Fin.append u v := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp

theorem chartCompletionIsRegular : ChartCompletionIsRegular.{u} p := by
  intro Ω _ _ _ w hw κ L hκ hvff hthick R m z hreg k₀ hk₀
  obtain ⟨hrl, hess, hfrac, hdom, hmax, hspan, hdim⟩ := hreg
  have := hrl
  have := hess
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  let i : R →+* Ω := (algebraMap L Ω).comp (algebraMap R L)
  have hi : ∀ r : R, i r = ((r : L) : Ω) := fun _ => rfl
  let A : Subring Ω := (R.map L.val).toSubring
  have hA : ∀ a ∈ A, w a ≤ 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact hdom ⟨r, hr⟩
  have hk : ∀ a : k₀, (a : Ω) ∈ valuationClosure w (A : Set Ω) := hk₀
  let S : Subalgebra k₀ Ω := closureSubalgebra k₀ A hA hk
  let j : S →+* Ω := S.val.toRingHom
  have hιmem : ∀ r : R, i r ∈ S := fun r => mem_valuationClosure_of_mem ⟨(r : L), r.2, rfl⟩
  let ι : R →+* S := i.codRestrict S hιmem
  have hrange : Set.range i = (A : Set Ω) := by
    ext x; constructor
    · rintro ⟨r, rfl⟩; exact ⟨(r : L), r.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have h : CompletionSetting w i j ι z := by
    refine ⟨hw, Subtype.val_injective, fun r => rfl, fun x => ?_, fun r => hdom r, fun r => hmax r, hspan,
      fun N => ?_⟩
    · rw [hrange]
      exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    · exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.smallValuationMemPowOfRegularModel (p := p) Ω w hw κ L hκ hvff hthick R z
        ⟨hrl, hess, hfrac, hdom, hmax, hspan, hdim⟩ N
  have hfrobR : (frobenius R p).Finite := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType κ R hκ
  have : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap κ (ResidueField R)).injective p
  have hfrobQ : (frobenius (ResidueField R) p).Finite := by
    have h1 : ((residue R).comp (frobenius R p)).Finite :=
      (RingHom.Finite.of_surjective _ residue_surjective).comp hfrobR
    have h2 : (residue R).comp (frobenius R p) = (frobenius (ResidueField R) p).comp (residue R) := by
      ext x; simp [frobenius_def]
    rw [h2] at h1
    exact RingHom.Finite.of_comp_finite h1
  obtain ⟨⟨e, Wb, hWb⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) (ResidueField R) hfrobQ
  choose W hW using fun k => residue_surjective (R := R) (Wb k)
  have hWc : residue R ∘ W = Wb := funext hW
  have ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (Fin.append z W) :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift R hrl hfrobR m e z W hspan hdim (hWc ▸ hWb)
  obtain ⟨c, hc, hth⟩ := exists_pos_mul_valuation_coeff_pow_le_of_isThick w κ L hthick R (Fin.append z W) ht
  have hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N := h.exists_sub_mem_parameterIdeal_pow
  have hsmall : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N := h.exists_pos_mem_parameterIdeal_pow_of_valuation_lt
  have hJc : IsAdicComplete (parameterIdeal ι z) S := h.isAdicComplete_parameterIdeal
  have hloc : IsLocalRing S := h.isLocalRing
  have hjz : parameterIdeal ι z = maximalIdeal S := h.parameterIdeal_eq_maximalIdeal
  have hnoeth : IsNoetherianRing S := h.isNoetherianRing hdec hJc
  have hdimS : ringKrullDim S = m := h.ringKrullDim_eq hdim hjz hsmall hdec
  have hregS : IsRegularLocalRing S := h.isRegularLocalRing hdim hjz hsmall hdec
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (ι ∘ Fin.append z W) := h.isPBasis_comp_of_isThick (p := p) (Fin.append z W) ht c hc (fun a I => hth a I)
  have hrpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (residue S ∘ (ι ∘ W)) := h.isPBasis_residue_comp (p := p) W (hWc ▸ hWb)
  refine ⟨S, ι ∘ z, e, ι ∘ W, rfl, fun k => rfl, hregS, hdimS, hjz, hjz ▸ hJc, fun s => h.valuation_image_le_one s,
    fun s => h.mem_maximalIdeal_iff_valuation_lt_one s, fun s => h.exists_valuation_sub_lt_one s, hrpb, ?_, fun k => prime_of_span_eq_maximalIdeal (ι ∘ z) hjz hdimS k⟩
  rw [fin_append_comp]
  exact hpb

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
