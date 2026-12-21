module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist

@[expose] public section

section TruncatedMonomialSums

open MvPolynomial Filter Topology Matrix

namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

section
variable {C : Type*} [CommRing C] (J : Ideal C)

theorem smodEq_pow_smul_top_iff (n : ℕ) (x y : C) :
    x ≡ y [SMOD (J ^ n • ⊤ : Submodule C C)] ↔ x - y ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem eq_of_forall_sub_mem_pow [IsHausdorff J C] (x y : C) (h : ∀ n : ℕ, x - y ∈ J ^ n) : x = y := by
  have : x - y = 0 := IsHausdorff.haus' (I := J) (x - y) (fun n => by
    rw [smodEq_pow_smul_top_iff, sub_zero]; exact h n)
  exact sub_eq_zero.mp this

theorem exists_limit_of_sub_mem_pow [IsPrecomplete J C] (s : ℕ → C) (hs : ∀ a b, a ≤ b → s b - s a ∈ J ^ a) :
    ∃ L, ∀ n, s n - L ∈ J ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) s (fun {a b} hab => by
      rw [smodEq_pow_smul_top_iff, ← neg_sub, neg_mem_iff]; exact hs a b hab)
  exact ⟨L, fun n => (smodEq_pow_smul_top_iff J n _ _).mp (hL n)⟩

theorem exists_eq_self_of_contracting [IsAdicComplete J C] {m : ℕ} (T : (Fin m → C) → (Fin m → C))
    (hmaps : ∀ w, (∀ i, w i ∈ J) → ∀ i, T w i ∈ J)
    (hcontr : ∀ (n : ℕ) w w', (∀ i, w i ∈ J) → (∀ i, w' i ∈ J) →
      (∀ i, w i - w' i ∈ J ^ n) → ∀ i, T w i - T w' i ∈ J ^ (n + 1)) :
    ∃ w : Fin m → C, (∀ i, w i ∈ J) ∧ T w = w := by
  let f : ℕ → (Fin m → C) := fun k => T^[k] 0
  have hfs : ∀ k, f (k + 1) = T (f k) := fun k => Function.iterate_succ_apply' T k 0
  have hfI : ∀ k i, f k i ∈ J := by
    intro k
    induction k with
    | zero => intro i; exact J.zero_mem
    | succ k ih => intro i; rw [hfs]; exact hmaps _ ih i
  have hstep : ∀ k i, f (k + 1) i - f k i ∈ J ^ k := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have := hcontr k _ _ (hfI (k + 1)) (hfI k) ih i
      rwa [← hfs k, ← hfs (k + 1)] at this
  have hcauchy : ∀ a b, a ≤ b → ∀ i, f b i - f a i ∈ J ^ a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro i; simp
    | succ b hab ih =>
      intro i
      have : f (b + 1) i - f a i = (f (b + 1) i - f b i) + (f b i - f a i) := by ring
      rw [this]
      exact add_mem (Ideal.pow_le_pow_right hab (hstep b i)) (ih i)
  have hlim : ∀ i, ∃ L : C, ∀ n, f n i - L ∈ J ^ n := fun i =>
    exists_limit_of_sub_mem_pow J (fun k => f k i) (fun a b hab => hcauchy a b hab i)
  choose L hL using hlim
  have hLf : ∀ n i, L i - f n i ∈ J ^ n := fun n i => by
    rw [← neg_sub, neg_mem_iff]; exact hL i n
  have hLI : ∀ i, L i ∈ J := by
    intro i
    have h1 := hLf 1 i
    rw [pow_one] at h1
    have : L i = (L i - f 1 i) + f 1 i := by ring
    rw [this]; exact add_mem h1 (hfI 1 i)
  refine ⟨L, hLI, ?_⟩
  funext i
  apply eq_of_forall_sub_mem_pow J
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have : T L i - L i = (T L i - T (f n) i) - (L i - f (n + 1) i) := by rw [hfs]; ring
    rw [this]
    exact sub_mem (hcontr n _ _ hLI (hfI n) (hLf n) i) (hLf (n + 1) i)

lemma mulVec_apply_mem {m : ℕ} (K : Ideal C) (M : Matrix (Fin m) (Fin m) C) (v : Fin m → C)
    (hv : ∀ k, v k ∈ K) (i : Fin m) : (M *ᵥ v) i ∈ K := by
  simp only [Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)

theorem exists_eq_zero_of_isUnit_det_mod [IsAdicComplete J C] {m : ℕ} (H : (Fin m → C) → (Fin m → C))
    (M : Matrix (Fin m) (Fin m) C) (u : C) (hu : u * M.det - 1 ∈ J)
    (h0 : ∀ i, H 0 i ∈ J)
    (hE : ∀ (n : ℕ) w w', (∀ i, w i ∈ J) → (∀ i, w' i ∈ J) → (∀ i, w i - w' i ∈ J ^ n) →
      ∀ i, (H w i - (M *ᵥ w) i) - (H w' i - (M *ᵥ w') i) ∈ J ^ (n + 1)) :
    ∃ w : Fin m → C, (∀ i, w i ∈ J) ∧ H w = 0 := by
  have hdet : IsUnit M.det := by
    have := (Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot (I := J) hu)) 1
    simp only [mul_one, sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_right this
  let E : (Fin m → C) → (Fin m → C) := fun w i => H w i - (M *ᵥ w) i
  let T : (Fin m → C) → (Fin m → C) := fun w => -(M⁻¹ *ᵥ E w)
  have hEJ : ∀ w, (∀ i, w i ∈ J) → ∀ i, E w i ∈ J := by
    intro w hw i
    have h := hE 0 w 0 hw (fun _ => J.zero_mem) (fun _ => by simp) i
    rw [zero_add, pow_one] at h
    have e : E w i = (H w i - (M *ᵥ w) i - (H 0 i - (M *ᵥ 0) i)) + H 0 i := by
      simp [E]
    rw [e]; exact add_mem h (h0 i)
  obtain ⟨w, hwJ, hTw⟩ := exists_eq_self_of_contracting J T
    (fun w hw i => by
      simp only [T, Pi.neg_apply]; exact neg_mem (mulVec_apply_mem _ _ _ (hEJ w hw) i))
    (fun n w w' hw hw' hd i => by
      have e : T w i - T w' i = -((M⁻¹ *ᵥ (E w - E w')) i) := by
        simp only [T, Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
      rw [e]
      exact neg_mem (mulVec_apply_mem _ _ _ (fun k => by simpa [E] using hE n w w' hw hw' hd k) i))
  refine ⟨w, hwJ, ?_⟩
  have h1 : M *ᵥ T w = M *ᵥ w := by rw [hTw]
  simp only [T, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec] at h1
  funext i
  have h2 := congrFun h1 i
  simp only [Pi.neg_apply, E] at h2
  simp only [Pi.zero_apply]
  linear_combination -h2

def monomialValue {k : ℕ} (x : Fin k → C) (d : Fin k →₀ ℕ) : C := ∏ i, x i ^ d i

def totalDegree {k : ℕ} (d : Fin k →₀ ℕ) : ℕ := ∑ i, d i

omit [CommRing C] in
lemma totalDegree_add_single {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) :
    totalDegree (d + Finsupp.single i 1) = totalDegree d + 1 := by
  simp [totalDegree, Finset.sum_add_distrib, Finsupp.single_apply]

omit [CommRing C] in
lemma eq_zero_of_totalDegree_eq_zero {k : ℕ} {d : Fin k →₀ ℕ} (h : totalDegree d = 0) : d = 0 := by
  ext i
  exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

omit [CommRing C] in
lemma apply_le_totalDegree {k : ℕ} (d : Fin k →₀ ℕ) (i : Fin k) : d i ≤ totalDegree d :=
  Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit [CommRing C] in
lemma exists_eq_add_single_of_totalDegree_eq_succ {k : ℕ} (d : Fin k →₀ ℕ) (s : ℕ) (h : totalDegree d = s + 1) :
    ∃ i d', d = d' + Finsupp.single i 1 ∧ totalDegree d' = s := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra hc
    push_neg at hc
    have : totalDegree d = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hc i)
    omega
  have hd : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  refine ⟨i, d - Finsupp.single i 1, hd, ?_⟩
  have := totalDegree_add_single (d - Finsupp.single i 1) i
  rw [← hd] at this
  omega

lemma monomialValue_add_single {k : ℕ} (x : Fin k → C) (d : Fin k →₀ ℕ) (i : Fin k) :
    monomialValue x (d + Finsupp.single i 1) = monomialValue x d * x i := by
  unfold monomialValue
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj]
  · simp

lemma monomialValue_zero {k : ℕ} (x : Fin k → C) : monomialValue x 0 = 1 := by simp [monomialValue]

lemma monomialValue_mem_pow_totalDegree {k : ℕ} (x : Fin k → C) (hx : ∀ i, x i ∈ J) (d : Fin k →₀ ℕ) : monomialValue x d ∈ J ^ totalDegree d := by
  unfold monomialValue totalDegree
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

lemma monomialValue_sub_mem_pow {k : ℕ} (x x' : Fin k → C) (hx : ∀ i, x i ∈ J) (hx' : ∀ i, x' i ∈ J) (n : ℕ)
    (hd : ∀ i, x i - x' i ∈ J ^ n) :
    ∀ s (d : Fin k →₀ ℕ), totalDegree d = s + 1 → monomialValue x d - monomialValue x' d ∈ J ^ (n + s) := by
  intro s
  induction s with
  | zero =>
    intro d hd1
    obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_totalDegree_eq_succ d 0 hd1
    obtain rfl := eq_zero_of_totalDegree_eq_zero h0
    rw [monomialValue_add_single, monomialValue_add_single, monomialValue_zero, monomialValue_zero, one_mul, one_mul]
    simpa using hd i
  | succ s ih =>
    intro d hd1
    obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_totalDegree_eq_succ d _ hd1
    rw [monomialValue_add_single, monomialValue_add_single]
    have e : monomialValue x d' * x i - monomialValue x' d' * x' i = (monomialValue x d' - monomialValue x' d') * x i + monomialValue x' d' * (x i - x' i) := by
      ring
    rw [e]
    refine add_mem ?_ ?_
    · rw [show n + (s + 1) = (n + s) + 1 by omega, pow_succ]
      exact Ideal.mul_mem_mul (ih d' h0) (by simpa using hx i)
    · rw [show n + (s + 1) = (s + 1) + n by omega, pow_add]
      exact Ideal.mul_mem_mul (h0 ▸ monomialValue_mem_pow_totalDegree J x' hx' d') (hd i)

noncomputable def boxExponent {k : ℕ} (N : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N

omit [CommRing C] in
lemma mem_Iic_boxExponent_iff {k : ℕ} (N : ℕ) (d : Fin k →₀ ℕ) : d ∈ Finset.Iic (boxExponent N) ↔ ∀ i, d i ≤ N := by
  rw [Finset.mem_Iic, Finsupp.le_def]; simp [boxExponent]

noncomputable def truncatedSum {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (N : ℕ) : C :=
  ∑ d ∈ Finset.Iic (boxExponent N), c d * monomialValue x d

lemma truncatedSum_sub_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J) :
    ∀ a b, a ≤ b → truncatedSum c x b - truncatedSum c x a ∈ J ^ a := by
  intro a b hab
  have hsub : Finset.Iic (boxExponent (k := k) a) ⊆ Finset.Iic (boxExponent b) := by
    intro d hd; rw [mem_Iic_boxExponent_iff] at hd ⊢; exact fun i => (hd i).trans hab
  unfold truncatedSum
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  simp only [Finset.mem_sdiff, mem_Iic_boxExponent_iff] at hd
  obtain ⟨i, hi⟩ : ∃ i, a < d i := by
    by_contra hc; push_neg at hc; exact hd.2 hc
  exact Ideal.pow_le_pow_right (by have := apply_le_totalDegree d i; omega) (monomialValue_mem_pow_totalDegree J x hx d)

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

end TruncatedMonomialSums

section SeriesLimitTaylorEstimate

open MvPolynomial Filter Topology Matrix


namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

lemma totalDegree_single_one {k : ℕ} (i : Fin k) : totalDegree (Finsupp.single i 1) = 1 := by
  have := totalDegree_add_single (0 : Fin k →₀ ℕ) i
  rwa [zero_add, show totalDegree (0 : Fin k →₀ ℕ) = 0 by simp [totalDegree]] at this

section
variable {C : Type*} [CommRing C] (J : Ideal C) [IsPrecomplete J C]

open Classical in
noncomputable def seriesLimit {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) : C :=
  if h : ∀ i, x i ∈ J then Classical.choose (exists_limit_of_sub_mem_pow J (fun N => truncatedSum c x N) (truncatedSum_sub_mem_pow J c x h))
  else 0

lemma truncatedSum_sub_seriesLimit_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (h : ∀ i, x i ∈ J) (N : ℕ) :
    truncatedSum c x N - seriesLimit J c x ∈ J ^ N := by
  unfold seriesLimit; rw [dif_pos h]
  exact Classical.choose_spec (exists_limit_of_sub_mem_pow J (fun N => truncatedSum c x N) (truncatedSum_sub_mem_pow J c x h)) N

omit [IsPrecomplete J C] in
lemma monomialValue_mem_of_ne_zero {k : ℕ} (x : Fin k → C) (hx : ∀ i, x i ∈ J) (d : Fin k →₀ ℕ) (hd : d ≠ 0) :
    monomialValue x d ∈ J := by
  have h1 : 1 ≤ totalDegree d := by
    by_contra hc; exact hd (eq_zero_of_totalDegree_eq_zero (by omega))
  simpa using Ideal.pow_le_pow_right h1 (monomialValue_mem_pow_totalDegree J x hx d)

lemma seriesLimit_sub_const_mem {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J) :
    seriesLimit J c x - c 0 ∈ J := by
  have h0 : (0 : Fin k →₀ ℕ) ∈ Finset.Iic (boxExponent 1) := by rw [mem_Iic_boxExponent_iff]; intro i; simp
  have h1 : truncatedSum c x 1 - c 0 ∈ J := by
    unfold truncatedSum
    rw [← Finset.add_sum_erase _ _ h0, monomialValue_zero, mul_one, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ (monomialValue_mem_of_ne_zero J x hx d ?_)
    exact Finset.ne_of_mem_erase hd
  have h2 := truncatedSum_sub_seriesLimit_mem_pow J c x hx 1
  rw [pow_one] at h2
  have e : seriesLimit J c x - c 0 = (truncatedSum c x 1 - c 0) - (truncatedSum c x 1 - seriesLimit J c x) := by ring
  rw [e]; exact sub_mem h1 h2

omit [IsPrecomplete J C] in
lemma truncatedSum_sub_sub_linear_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x x' : Fin k → C) (hx : ∀ i, x i ∈ J)
    (hx' : ∀ i, x' i ∈ J) (n N : ℕ) (hN : 1 ≤ N) (hd : ∀ i, x i - x' i ∈ J ^ n) :
    truncatedSum c x N - truncatedSum c x' N - ∑ i, c (Finsupp.single i 1) * (x i - x' i) ∈ J ^ (n + 1) := by
  classical
  let ℓ : (Fin k →₀ ℕ) → C := fun d => ∑ i, if d = Finsupp.single i 1 then x i - x' i else 0
  have hs : ∑ i, c (Finsupp.single i 1) * (x i - x' i) = ∑ d ∈ Finset.Iic (boxExponent N), c d * ℓ d := by
    simp only [ℓ, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq', if_pos]
    rw [mem_Iic_boxExponent_iff]; intro j; simp only [Finsupp.single_apply]; split_ifs <;> omega
  rw [hs]
  unfold truncatedSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [← mul_sub, ← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  rcases hdeg : totalDegree d with _ | _ | s
  · obtain rfl := eq_zero_of_totalDegree_eq_zero hdeg
    have : ∀ i, ¬ ((0 : Fin k →₀ ℕ) = Finsupp.single i 1) := fun i h => by
      have := congrArg (fun f => f i) h; simp at this
    simp [ℓ, this, monomialValue_zero]
  · obtain ⟨i, d', rfl, h0⟩ := exists_eq_add_single_of_totalDegree_eq_succ d 0 hdeg
    obtain rfl := eq_zero_of_totalDegree_eq_zero h0
    have hl : ℓ (0 + Finsupp.single i 1) = x i - x' i := by
      simp only [ℓ, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [if_neg]; intro h
        exact hj ((Finsupp.single_left_inj one_ne_zero).mp h).symm
      · simp
    rw [hl, monomialValue_add_single, monomialValue_add_single, monomialValue_zero, monomialValue_zero, one_mul, one_mul, sub_self]
    exact Ideal.zero_mem _
  · have hl : ℓ d = 0 := by
      refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
      have := totalDegree_single_one i; rw [← h] at this; omega
    rw [hl, sub_zero]
    exact Ideal.pow_le_pow_right (by omega) (monomialValue_sub_mem_pow J x x' hx hx' n hd (s + 1) d hdeg)

lemma seriesLimit_sub_sub_linear_mem_pow {k : ℕ} (c : (Fin k →₀ ℕ) → C) (x x' : Fin k → C) (hx : ∀ i, x i ∈ J)
    (hx' : ∀ i, x' i ∈ J) (n : ℕ) (hd : ∀ i, x i - x' i ∈ J ^ n) :
    seriesLimit J c x - seriesLimit J c x' - ∑ i, c (Finsupp.single i 1) * (x i - x' i) ∈ J ^ (n + 1) := by
  have h1 := truncatedSum_sub_sub_linear_mem_pow J c x x' hx hx' n (n + 1) (by omega) hd
  have h2 := truncatedSum_sub_seriesLimit_mem_pow J c x hx (n + 1)
  have h3 := truncatedSum_sub_seriesLimit_mem_pow J c x' hx' (n + 1)
  have e : seriesLimit J c x - seriesLimit J c x' - ∑ i, c (Finsupp.single i 1) * (x i - x' i) =
      (truncatedSum c x (n + 1) - truncatedSum c x' (n + 1) - ∑ i, c (Finsupp.single i 1) * (x i - x' i))
        - (truncatedSum c x (n + 1) - seriesLimit J c x) + (truncatedSum c x' (n + 1) - seriesLimit J c x') := by ring
  rw [e]; exact add_mem (sub_mem h1 h2) h3

lemma map_seriesLimit_eq_tsum {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {k : ℕ}
    (c : (Fin k →₀ ℕ) → C) (x : Fin k → C) (hx : ∀ i, x i ∈ J)
    (ρ : C →+* F) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (hb : ∀ n : ℕ, ∀ y ∈ J ^ n, ‖ρ y‖ ≤ θ ^ n) :
    ρ (seriesLimit J c x) = ∑' d, ρ (c d) * ∏ i, ρ (x i) ^ d i := by
  set g : (Fin k →₀ ℕ) → F := fun d => ρ (c d) * ∏ i, ρ (x i) ^ d i with hg
  have hgd : ∀ d, g d = ρ (c d * monomialValue x d) := fun d => by simp [g, monomialValue, map_prod, map_pow]
  have hnorm : ∀ d, ‖g d‖ ≤ θ ^ (∑ i, d i) := by
    intro d
    rw [hgd, map_mul, norm_mul]
    have hc : ‖ρ (c d)‖ ≤ 1 := by simpa using hb 0 (c d) (by simp)
    calc ‖ρ (c d)‖ * ‖ρ (monomialValue x d)‖ ≤ 1 * θ ^ (∑ i, d i) :=
          mul_le_mul hc (hb _ _ (monomialValue_mem_pow_totalDegree J x hx d)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum : Summable g := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom.tendsto_sum_degree_cofinite_atTop k)
    exact squeeze_zero_norm hnorm h
  have hmono : Monotone (fun N : ℕ => Finset.Iic (boxExponent (k := k) N)) := by
    intro a b hab d hd
    rw [mem_Iic_boxExponent_iff] at hd ⊢; exact fun i => (hd i).trans hab
  have hcov : ∀ d : Fin k →₀ ℕ, ∃ N, d ∈ Finset.Iic (boxExponent N) :=
    fun d => ⟨totalDegree d, (mem_Iic_boxExponent_iff _ d).mpr (apply_le_totalDegree d)⟩
  have ht1 : Tendsto (fun N => ∑ d ∈ Finset.Iic (boxExponent (k := k) N), g d) atTop (𝓝 (∑' d, g d)) :=
    hsum.hasSum.comp (tendsto_atTop_finset_of_monotone hmono hcov)
  have ht2 : Tendsto (fun N => ∑ d ∈ Finset.Iic (boxExponent (k := k) N), g d) atTop (𝓝 (ρ (seriesLimit J c x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
    have e : ∑ d ∈ Finset.Iic (boxExponent (k := k) N), g d - ρ (seriesLimit J c x) = ρ (truncatedSum c x N - seriesLimit J c x) := by
      simp only [hgd, truncatedSum, map_sub, map_sum]
    rw [e]; exact hb N _ (truncatedSum_sub_seriesLimit_mem_pow J c x hx N)
  exact tendsto_nhds_unique ht2 ht1

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

section
variable {C : Type*} [CommRing C] (J : Ideal C) {σ : Type*} [Fintype σ] [DecidableEq σ]
  {R : Type*} [CommRing R] (f : R →+* C) (b : σ → C)

def HasTaylorEstimate (P : MvPolynomial σ R) : Prop := ∀ (n : ℕ) (δ δ' : σ → C), (∀ v, δ v ∈ J) → (∀ v, δ' v ∈ J) →
  (∀ v, δ v - δ' v ∈ J ^ n) →
  eval₂ f (b + δ) P - eval₂ f (b + δ') P - ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) ∈ J ^ (n + 1)

variable {J f b}

lemma HasTaylorEstimate.eval₂_add_sub_eval₂_add_mem_pow {P : MvPolynomial σ R} (h : HasTaylorEstimate J f b P) (n : ℕ) (δ δ' : σ → C) (hδ : ∀ v, δ v ∈ J)
    (hδ' : ∀ v, δ' v ∈ J) (hd : ∀ v, δ v - δ' v ∈ J ^ n) :
    eval₂ f (b + δ) P - eval₂ f (b + δ') P ∈ J ^ n := by
  have h1 := h n δ δ' hδ hδ' hd
  have h2 : ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) ∈ J ^ n :=
    Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (hd v)
  have e : eval₂ f (b + δ) P - eval₂ f (b + δ') P =
      (eval₂ f (b + δ) P - eval₂ f (b + δ') P - ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v)) +
        ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) := by ring
  rw [e]; exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) h1) h2

lemma HasTaylorEstimate.eval₂_add_sub_eval₂_mem {P : MvPolynomial σ R} (h : HasTaylorEstimate J f b P) (δ : σ → C) (hδ : ∀ v, δ v ∈ J) :
    eval₂ f (b + δ) P - eval₂ f b P ∈ J := by
  have := h.eval₂_add_sub_eval₂_add_mem_pow 1 δ 0 hδ (fun _ => J.zero_mem) (fun v => by simpa using hδ v)
  simpa using this

lemma mul_sub_mul_sub_linear_mem_pow {p p' p0 q q' q0 dP dQ : C} (n : ℕ) (eP : p - p' - dP ∈ J ^ (n + 1))
    (eQ : q - q' - dQ ∈ J ^ (n + 1)) (hdP : dP ∈ J ^ n) (cQ : q - q0 ∈ J) (cP : p' - p0 ∈ J)
    (lQ : q - q' ∈ J ^ n) : p * q - p' * q' - (q0 * dP + p0 * dQ) ∈ J ^ (n + 1) := by
  have e2 : p * q - p' * q' - (q0 * dP + p0 * dQ) = (p - p' - dP) * q + dP * (q - q0) +
      (p' - p0) * (q - q') + p0 * (q - q' - dQ) := by ring
  rw [e2]
  refine add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ eP) ?_) ?_) (Ideal.mul_mem_left _ _ eQ)
  · rw [pow_succ]; exact Ideal.mul_mem_mul hdP cQ
  · rw [pow_succ']; exact Ideal.mul_mem_mul cP lQ

lemma hasTaylorEstimate_mul {P Q : MvPolynomial σ R} (hP : HasTaylorEstimate J f b P) (hQ : HasTaylorEstimate J f b Q) : HasTaylorEstimate J f b (P * Q) := by
  intro n δ δ' hδ hδ' hd
  have e1 : ∑ v, eval₂ f b (pderiv v (P * Q)) * (δ v - δ' v) =
      eval₂ f b Q * ∑ v, eval₂ f b (pderiv v P) * (δ v - δ' v) +
        eval₂ f b P * ∑ v, eval₂ f b (pderiv v Q) * (δ v - δ' v) := by
    simp only [pderiv_mul, eval₂_add, eval₂_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [eval₂_mul, eval₂_mul, e1]
  have lQ := hQ.eval₂_add_sub_eval₂_add_mem_pow n δ δ' hδ hδ' hd
  have cQ := hQ.eval₂_add_sub_eval₂_mem δ hδ
  have cP := hP.eval₂_add_sub_eval₂_mem δ' hδ'
  exact mul_sub_mul_sub_linear_mem_pow n (hP n δ δ' hδ hδ' hd) (hQ n δ δ' hδ hδ' hd)
    (Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (hd v)) cQ cP lQ

lemma hasTaylorEstimate_X (w : σ) : HasTaylorEstimate J f b (X w) := by
  intro n δ δ' _ _ _
  have : ∑ v, eval₂ f b (pderiv v (X w : MvPolynomial σ R)) * (δ v - δ' v) = δ w - δ' w := by
    rw [Finset.sum_eq_single w]
    · simp [pderiv_X]
    · intro j _ hj; simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
    · simp
  rw [this, eval₂_X, eval₂_X]
  convert (J ^ (n + 1)).zero_mem using 1
  simp only [Pi.add_apply]; ring

lemma hasTaylorEstimate (P : MvPolynomial σ R) : HasTaylorEstimate J f b P := by
  induction P using MvPolynomial.induction_on with
  | C a => intro n δ δ' _ _ _; simp [pderiv_C]
  | add p q hp hq =>
    intro n δ δ' hδ hδ' hd
    have := add_mem (hp n δ δ' hδ hδ' hd) (hq n δ δ' hδ hδ' hd)
    convert this using 1
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p w hp => exact hasTaylorEstimate_mul hp (hasTaylorEstimate_X w)

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

end SeriesLimitTaylorEstimate

section SeriesSolutionsOfEquations

open MvPolynomial Filter Topology Matrix


namespace Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

universe u

section
variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
  {C : Type*} [CommRing C] (J : Ideal C) (ι : A →+* C)

def seriesCoeff (P : ImplicitPresentation κ I) (l : Fin P.r) : (Fin (P.n l) →₀ ℕ) → C := fun d => ι (algebraMap κ A (P.φ l d))

noncomputable def extendedValues [IsPrecomplete J C] (P : ImplicitPresentation κ I) (y : Fin P.m → C) : Fin P.m ⊕ Fin P.r → C :=
  Sum.elim y fun l => seriesLimit J (seriesCoeff ι P l) (fun i => y (P.arg l i))

theorem exists_eval₂_equations_eq_zero [IsAdicComplete J C] (hι : ∀ a ∈ I, ι a ∈ J) (P : ImplicitPresentation κ I) :
    ∃ y : Fin P.m → C, (∀ a, y a - ι (P.y₀ a) ∈ J) ∧ ∀ j, eval₂ ι (extendedValues J ι P y) (P.G j) = 0 := by
  classical
  obtain ⟨u, hu⟩ := P.hJ
  set bA : Fin P.m ⊕ Fin P.r → A := Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) with hbA
  set b : Fin P.m ⊕ Fin P.r → C := ι ∘ bA with hb
  have hev : ∀ p : MvPolynomial (Fin P.m ⊕ Fin P.r) A, ι (aeval bA p) = eval₂ ι b p := by
    intro p; rw [aeval_def, eval₂_comp_left]; simp [hb]
  set x : (Fin P.m → C) → ∀ l, Fin (P.n l) → C :=
    fun w l i => ι (P.y₀ (P.arg l i)) + w (P.arg l i) with hxdef
  set δ : (Fin P.m → C) → Fin P.m ⊕ Fin P.r → C :=
    fun w => Sum.elim w fun l => seriesLimit J (seriesCoeff ι P l) (x w l) - seriesCoeff ι P l 0 with hδdef
  have hx : ∀ w, (∀ a, w a ∈ J) → ∀ l i, x w l i ∈ J :=
    fun w hw l i => add_mem (hι _ (P.harg l i)) (hw _)
  have hδ : ∀ w, (∀ a, w a ∈ J) → ∀ v, δ w v ∈ J := by
    intro w hw v
    cases v with
    | inl a => exact hw a
    | inr l => exact seriesLimit_sub_const_mem J _ _ (hx w hw l)
  have hvals : ∀ w, extendedValues J ι P (fun a => ι (P.y₀ a) + w a) = b + δ w := by
    intro w; funext v
    cases v with
    | inl a => simp [extendedValues, hb, hδdef, hbA]
    | inr l => simp [extendedValues, hb, hδdef, hbA, seriesCoeff, hxdef]
  set M0 : Matrix (Fin P.m) (Fin P.m) A := Matrix.of fun (j a : Fin P.m) =>
      aeval bA (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval bA (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0
    with hM0
  obtain ⟨w, hwJ, hHw⟩ := exists_eq_zero_of_isUnit_det_mod J (fun w j => eval₂ ι (b + δ w) (P.G j)) (ι.mapMatrix M0) (ι u)
    (by
      have : ι (u * M0.det - 1) ∈ J := hι _ hu
      rwa [map_sub, map_mul, map_one, RingHom.map_det] at this)
    (by
      intro j
      have h1 := (hasTaylorEstimate (J := J) (f := ι) (b := b) (P.G j)).eval₂_add_sub_eval₂_mem (δ 0) (hδ 0 fun _ => J.zero_mem)
      have h2 : eval₂ ι b (P.G j) ∈ J := by rw [← hev]; exact hι _ (P.hG j)
      have e : eval₂ ι (b + δ 0) (P.G j) =
          (eval₂ ι (b + δ 0) (P.G j) - eval₂ ι b (P.G j)) + eval₂ ι b (P.G j) := by ring
      rw [e]; exact add_mem h1 h2)
    (by
      intro n w w' hw hw' hd j
      show eval₂ ι (b + δ w) (P.G j) - (ι.mapMatrix M0 *ᵥ w) j -
        (eval₂ ι (b + δ w') (P.G j) - (ι.mapMatrix M0 *ᵥ w') j) ∈ J ^ (n + 1)
      have hxd : ∀ l i, x w l i - x w' l i = w (P.arg l i) - w' (P.arg l i) := by
        intro l i; simp only [hxdef]; ring
      have hS : ∀ l, seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
          ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i) ∈ J ^ (n + 1) := fun l =>
        seriesLimit_sub_sub_linear_mem_pow J (seriesCoeff ι P l) (x w l) (x w' l) (hx w hw l) (hx w' hw' l) n
          (fun i => by rw [hxd]; exact hd _)
      have T1 := hasTaylorEstimate (J := J) (f := ι) (b := b) (P.G j) n (δ w) (δ w') (hδ w hw) (hδ w' hw')
        (fun v => by
          cases v with
          | inl a => simpa [hδdef] using hd a
          | inr l =>
            simp only [hδdef, Sum.elim_inr]
            have e : seriesLimit J (seriesCoeff ι P l) (x w l) - seriesCoeff ι P l 0 - (seriesLimit J (seriesCoeff ι P l) (x w' l) - seriesCoeff ι P l 0) =
                (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
                  ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) +
                ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i) := by ring
            rw [e]
            exact add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (hS l))
              (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (by rw [hxd]; exact hd _)))
      have key1 : ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ w v - δ w' v) =
          ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * (w a - w' a) +
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l)) := by
        rw [Fintype.sum_sum_type]
        simp only [hδdef, Sum.elim_inl, Sum.elim_inr]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      have hMa : ∀ a, ι (M0 j a) = eval₂ ι b (pderiv (Sum.inl a) (P.G j)) +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            ∑ i, if P.arg l i = a then seriesCoeff ι P l (Finsupp.single i 1) else 0 := by
        intro a
        simp only [hM0, Matrix.of_apply, map_add, map_sum, map_mul, hev, apply_ite ι, map_zero, seriesCoeff]
      have key2 : (ι.mapMatrix M0 *ᵥ w) j - (ι.mapMatrix M0 *ᵥ w') j =
          ∑ a, eval₂ ι b (pderiv (Sum.inl a) (P.G j)) * (w a - w' a) +
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (w (P.arg l i) - w' (P.arg l i)) := by
        rw [← Pi.sub_apply (ι.mapMatrix M0 *ᵥ w), ← Matrix.mulVec_sub]
        have e0 : (ι.mapMatrix M0 *ᵥ (w - w')) j = ∑ a, ι (M0 j a) * (w a - w' a) := by
          simp [Matrix.mulVec, dotProduct]
        rw [e0, Finset.sum_congr rfl (fun a _ => by rw [hMa a])]
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_ite, ite_mul, Finset.sum_ite_eq, mul_assoc]
      have eS : ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) =
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l)) -
            ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (w (P.arg l i) - w' (P.arg l i)) := by
        simp only [hxd, mul_sub, Finset.sum_sub_distrib]
      have e : eval₂ ι (b + δ w) (P.G j) - (ι.mapMatrix M0 *ᵥ w) j -
          (eval₂ ι (b + δ w') (P.G j) - (ι.mapMatrix M0 *ᵥ w') j) =
          (eval₂ ι (b + δ w) (P.G j) - eval₂ ι (b + δ w') (P.G j) -
            ∑ v, eval₂ ι b (pderiv v (P.G j)) * (δ w v - δ w' v)) +
          ∑ l, eval₂ ι b (pderiv (Sum.inr l) (P.G j)) *
            (seriesLimit J (seriesCoeff ι P l) (x w l) - seriesLimit J (seriesCoeff ι P l) (x w' l) -
              ∑ i, seriesCoeff ι P l (Finsupp.single i 1) * (x w l i - x w' l i)) := by
        linear_combination key1 - key2 - eS
      rw [e]
      exact add_mem T1 (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hS l)))
  refine ⟨fun a => ι (P.y₀ a) + w a, fun a => by simpa using hwJ a, fun j => ?_⟩
  rw [hvals]; exact congrFun hHw j

end

end Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits

end SeriesSolutionsOfEquations
