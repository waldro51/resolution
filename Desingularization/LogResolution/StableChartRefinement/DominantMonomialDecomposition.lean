import Desingularization.LogResolution.StableChartRefinement.StableRefinements

section MaxMonomialNorm

open scoped NNReal
open MvPolynomial
namespace Desingularization.LogResolution.PushedBall.MonomialNorm

theorem eval₂_smul_of_isHomogeneous {σ : Type*} [Fintype σ] {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (z : σ → S) (τ : S) {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsHomogeneous n) :
    eval₂ f (fun j => τ * z j) φ = τ ^ n * eval₂ f z φ := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply]
    simp [Finsupp.sum_fintype]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem valuation_eq_one_of_isUnit {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) (a : w.valuationSubring)
    (ha : IsUnit a) : w (a : Ω) = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : w (a : Ω) * w (b : Ω) = 1 := by
    rw [← map_mul]
    have : ((a * b : w.valuationSubring) : Ω) = 1 := by rw [hb]; rfl
    have e : (a : Ω) * (b : Ω) = 1 := this
    rw [e, map_one]
  have ha1 : w (a : Ω) ≤ 1 := (w.mem_valuationSubring_iff _).1 a.2
  have hb1 : w (b : Ω) ≤ 1 := (w.mem_valuationSubring_iff _).1 b.2
  refine le_antisymm ha1 ?_
  by_contra hlt
  push Not at hlt
  have : w (a : Ω) * w (b : Ω) < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb1) hlt
  exact this.ne h1

def monomial {M : Type*} [CommMonoid M] {r : ℕ} (x : Fin r → M) (α : Fin r → ℕ) : M := ∏ i, x i ^ α i

theorem monomial_add_single {M : Type*} [CommMonoid M] {r : ℕ} (x : Fin r → M) (α : Fin r → ℕ) (i : Fin r) :
    monomial x (α + Pi.single i 1) = monomial x α * x i := by
  classical
  unfold monomial
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

section
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {R : Subalgebra k Ω}

theorem coe_monomial {r : ℕ} (x : Fin r → R) (α : Fin r → ℕ) :
    ((monomial x α : R) : Ω) = monomial (fun i => (x i : Ω)) α := by
  unfold monomial; push_cast; rfl

def monomialListSum {r : ℕ} (L : List ((Fin r → ℕ) × R)) (x : Fin r → R) : R := (L.map fun p => p.2 * monomial x p.1).sum

noncomputable def maxMonomialNorm {r : ℕ} (L : List ((Fin r → ℕ) × R)) (x : Fin r → R) : ℝ≥0 :=
  (L.map fun p => w ((monomial x p.1 : R) : Ω)).foldr max 0

theorem le_maxMonomialNorm_of_mem {r : ℕ} (x : Fin r → R) : ∀ (L : List ((Fin r → ℕ) × R)) p, p ∈ L →
    w ((monomial x p.1 : R) : Ω) ≤ maxMonomialNorm w L x
  | [], _, h => by simp at h
  | q :: L, p, h => by
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_maxMonomialNorm_of_mem x L p h).trans (le_max_right _ _)

theorem maxMonomialNorm_lt {r : ℕ} (x : Fin r → R) {t : ℝ≥0} (ht : 0 < t) : ∀ (L : List ((Fin r → ℕ) × R)),
    (∀ p ∈ L, w ((monomial x p.1 : R) : Ω) < t) → maxMonomialNorm w L x < t
  | [], _ => by simpa [maxMonomialNorm] using ht
  | q :: L, h => by
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons]
    exact max_lt (h q (by simp)) (maxMonomialNorm_lt x ht L fun p hp => h p (by simp [hp]))

theorem exists_mem_maxMonomialNorm_eq {r : ℕ} (x : Fin r → R) : ∀ (L : List ((Fin r → ℕ) × R)), 0 < maxMonomialNorm w L x →
    ∃ p ∈ L, maxMonomialNorm w L x = w ((monomial x p.1 : R) : Ω)
  | [], h => by simp [maxMonomialNorm] at h
  | q :: L, h => by
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons] at h ⊢
    rcases le_total (w ((monomial x q.1 : R) : Ω)) ((L.map fun p => w ((monomial x p.1 : R) : Ω)).foldr max 0) with hle | hle
    · rw [max_eq_right hle] at h ⊢
      obtain ⟨p, hp, e⟩ := exists_mem_maxMonomialNorm_eq x L h
      exact ⟨p, by simp [hp], e⟩
    · rw [max_eq_left hle]; exact ⟨q, by simp, rfl⟩

theorem valuation_monomialListSum_le_maxMonomialNorm {r : ℕ} (x : Fin r → R) (hR1 : ∀ f : R, w (f : Ω) ≤ 1) :
    ∀ (L : List ((Fin r → ℕ) × R)), w ((monomialListSum L x : R) : Ω) ≤ maxMonomialNorm w L x
  | [] => by simp [monomialListSum, maxMonomialNorm]
  | q :: L => by
    have ih := valuation_monomialListSum_le_maxMonomialNorm x hR1 L
    simp only [monomialListSum, maxMonomialNorm, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    push_cast
    refine (w.map_add _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (hR1 _)
    · exact_mod_cast ih

theorem monomialListSum_eq_filter {r : ℕ} (x : Fin r → R) (L : List ((Fin r → ℕ) × R)) (α₀ : Fin r → ℕ) :
    monomialListSum L x = ((L.filter fun p => p.1 = α₀).map (·.2)).sum * monomial x α₀ +
      monomialListSum (L.filter fun p => ¬ p.1 = α₀) x := by
  induction L with
  | nil => simp [monomialListSum]
  | cons q L ih =>
    simp only [monomialListSum] at ih ⊢
    by_cases hq : q.1 = α₀
    · simp [hq, ih, add_mul, add_assoc]
    · simp [hq, ih]; ring

end

end Desingularization.LogResolution.PushedBall.MonomialNorm

end MaxMonomialNorm

section DominantMonomialDecomposition

open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.MonomialNorm

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {R : Subalgebra k Ω}

theorem valuation_monomial_pos {r : ℕ} (x : Fin r → R) (hx0 : ∀ i, (x i : Ω) ≠ 0) (α : Fin r → ℕ) :
    0 < w ((monomial x α : R) : Ω) := by
  rw [coe_monomial, monomial, map_prod]
  exact Finset.prod_pos fun i _ => by
    rw [map_pow]; exact pow_pos ((Valuation.pos_iff w).2 (hx0 i)) _

theorem valuation_monomial_le_pow {r : ℕ} (x : Fin r → R) (hx1 : ∀ i, w (x i : Ω) ≤ 1) (α : Fin r → ℕ) (i : Fin r) :
    w ((monomial x α : R) : Ω) ≤ w (x i : Ω) ^ α i := by
  classical
  rw [coe_monomial, monomial, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
  refine mul_le_of_le_one_right' (Finset.prod_le_one (fun _ _ => zero_le) fun j _ => ?_)
  rw [map_pow]; exact pow_le_one₀ zero_le (hx1 j)

theorem finite_setOf_le_valuation_monomial {r : ℕ} (x : Fin r → R) (hx1 : ∀ i, w (x i : Ω) < 1) {c : ℝ≥0} (hc : 0 < c) :
    {α : Fin r → ℕ | c ≤ w ((monomial x α : R) : Ω)}.Finite := by
  have hN : ∀ i, ∃ N : ℕ, w (x i : Ω) ^ N < c := fun i => exists_pow_lt_of_lt_one hc (hx1 i)
  choose N hN using hN
  refine (Set.Finite.pi (t := fun i => Set.Iio (N i)) fun i => Set.finite_Iio _).subset ?_
  intro α hα
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_const]
  intro i
  by_contra hle
  push Not at hle
  have := (valuation_monomial_le_pow w x (fun i => (hx1 i).le) α i).trans (pow_le_pow_right_of_le_one' (hx1 i).le hle)
  exact absurd (lt_of_le_of_lt (le_trans hα this) (hN i)) (lt_irrefl _)

theorem exists_dominant_monomial_decomposition (hR1 : ∀ f : R, w (f : Ω) ≤ 1) {r : ℕ} (x : Fin r → R) (hx0 : ∀ i, (x i : Ω) ≠ 0)
    (hx1 : ∀ i, w (x i : Ω) < 1)
    (hxi : ∀ a b : Fin r → ℕ, w ((monomial x a : R) : Ω) = w ((monomial x b : R) : Ω) → a = b)
    (g : R) (hg : (g : Ω) ≠ 0) :
    ∃ (α₀ : Fin r → ℕ) (h : R) (L : List ((Fin r → ℕ) × R)), h ∉ Ideal.span (Set.range x) ∧
      (∀ p ∈ L, w ((monomial x p.1 : R) : Ω) < w ((monomial x α₀ : R) : Ω)) ∧ g = h * monomial x α₀ + monomialListSum L x := by
  classical
  have hg0 : 0 < w (g : Ω) := (Valuation.pos_iff w).2 hg
  set T : Set ℝ≥0 := {t | ∃ L : List ((Fin r → ℕ) × R), g = monomialListSum L x ∧ t = maxMonomialNorm w L x}
  have hTpos : ∀ L : List ((Fin r → ℕ) × R), g = monomialListSum L x → w (g : Ω) ≤ maxMonomialNorm w L x := fun L hL => by
    rw [hL]; exact valuation_monomialListSum_le_maxMonomialNorm w x hR1 L
  have hTfin : T.Finite := by
    refine ((finite_setOf_le_valuation_monomial w x hx1 hg0).image fun α => w ((monomial x α : R) : Ω)).subset ?_
    rintro t ⟨L, hL, rfl⟩
    obtain ⟨p, -, e⟩ := exists_mem_maxMonomialNorm_eq w x L (lt_of_lt_of_le hg0 (hTpos L hL))
    exact ⟨p.1, by rw [Set.mem_ofPred_eq, ← e]; exact hTpos L hL, e.symm⟩
  have hTne : T.Nonempty := ⟨_, [(0, g)], by simp [monomialListSum, monomial], rfl⟩
  obtain ⟨t, ⟨L, hL, rfl⟩, hmin⟩ := Set.exists_min_image T id hTfin hTne
  have htpos : 0 < maxMonomialNorm w L x := lt_of_lt_of_le hg0 (hTpos L hL)
  obtain ⟨p₀, -, e₀⟩ := exists_mem_maxMonomialNorm_eq w x L htpos
  set α₀ := p₀.1
  refine ⟨α₀, ((L.filter fun p => p.1 = α₀).map (·.2)).sum, L.filter fun p => ¬ p.1 = α₀, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
    set L' := (L.filter fun p => ¬ p.1 = α₀) ++ (List.finRange r).map fun i => (α₀ + Pi.single i 1, b i)
    have hL' : g = monomialListSum L' x := by
      rw [hL, monomialListSum_eq_filter x L α₀, ← hb]
      simp only [L', monomialListSum, List.map_append, List.sum_append, List.map_map]
      rw [add_comm]
      congr 1
      rw [Finset.sum_mul]
      simp only [Function.comp_def, monomial_add_single]
      rw [← List.sum_ofFn]
      simp [List.ofFn_eq_map, mul_comm, mul_left_comm]
      congr 1; exact List.map_congr_left fun i _ => by ring
    have hlt : maxMonomialNorm w L' x < maxMonomialNorm w L x := by
      refine maxMonomialNorm_lt w x htpos L' fun p hp => ?_
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨hpL, hne⟩ := List.mem_filter.1 hp
        refine lt_of_le_of_ne (le_maxMonomialNorm_of_mem w x L p hpL) fun heq => ?_
        rw [e₀] at heq
        exact (of_decide_eq_true hne) (hxi _ _ heq)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
        rw [e₀, monomial_add_single]
        push_cast
        rw [map_mul]
        exact mul_lt_of_lt_one_right (valuation_monomial_pos w x hx0 _) (hx1 i)
    exact absurd (hmin _ ⟨L', hL', rfl⟩) (not_le.2 hlt)
  · intro p hp
    obtain ⟨hpL, hne⟩ := List.mem_filter.1 hp
    refine lt_of_le_of_ne ((le_maxMonomialNorm_of_mem w x L p hpL).trans e₀.le) fun heq => ?_
    exact (of_decide_eq_true hne) (hxi _ _ heq)
  · rw [hL, monomialListSum_eq_filter x L α₀]

end Desingularization.LogResolution.PushedBall.MonomialNorm

end DominantMonomialDecomposition
