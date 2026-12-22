module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
public import Desingularization.LogResolution.StableChartRefinement.StableRefinements
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

section DominantMonomialDecomposition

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
  refine mul_le_of_le_one_right' (Finset.prod_le_one₀ (fun _ _ => zero_le) fun j _ => ?_)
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

end DominantMonomialDecomposition

open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian Desingularization.LogResolution.PushedBall.MonomialNorm

namespace LogJacobianValuation
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def varsInRing (C : ValuationChart w K) : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩

theorem valuation_coe_le_one (C : ValuationChart w K) (f : C.R) : w (f : Ω) ≤ 1 := C.valuation_le_one f.2

theorem eq_of_valuation_monomial_eq (C : ValuationChart w K) (a b : Fin C.r → ℕ)
    (h : w ((monomial (varsInRing C) a : C.R) : Ω) = w ((monomial (varsInRing C) b : C.R) : Ω)) : a = b := by
  have hn : ∀ α : Fin C.r → ℕ, w ((monomial (varsInRing C) α : C.R) : Ω) = ∏ i, w (C.x i) ^ α i := fun α => by
    rw [coe_monomial, monomial, map_prod]; simp [varsInRing]
  rw [hn, hn] at h
  have hne : ∀ i, w (C.x i) ≠ 0 := fun i => (w.ne_zero_iff).2 (C.monomialCoords_ne_zero i)
  have h1 : ∏ i, w (C.x i) ^ ((a i : ℤ) - (b i : ℤ)) = 1 := by
    simp_rw [zpow_sub₀ (hne _), zpow_natCast, Finset.prod_div_distrib, h]
    exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i))
  have := C.valIndep.2 _ h1
  funext i
  have := congrFun this i
  simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
  exact this

theorem exists_eq_mul_monomial_add_monomialListSum (C : ValuationChart w K) (g : C.R) : ∃ (α₀ : Fin C.r → ℕ) (h : C.R) (L : List ((Fin C.r → ℕ) × C.R)),
    ((g : Ω) ≠ 0 → h ∉ Ideal.span (Set.range (varsInRing C)) ∧
      (∀ p ∈ L, w ((monomial (varsInRing C) p.1 : C.R) : Ω) < w ((monomial (varsInRing C) α₀ : C.R) : Ω)) ∧
      g = h * monomial (varsInRing C) α₀ + monomialListSum L (varsInRing C)) := by
  by_cases hg : (g : Ω) = 0
  · exact ⟨0, 0, [], fun h => absurd hg h⟩
  · obtain ⟨α₀, h, L, h1, h2, h3⟩ := exists_dominant_monomial_decomposition w (valuation_coe_le_one C) (varsInRing C) C.monomialCoords_ne_zero (fun i => (C.x_mem i).2)
      (eq_of_valuation_monomial_eq C) g hg
    exact ⟨α₀, h, L, fun _ => ⟨h1, h2, h3⟩⟩

theorem isMonomial_monomial (C : ValuationChart w K) (α : Fin C.r → ℕ) : C.IsMonomial ((monomial (varsInRing C) α : C.R) : Ω) := by
  rw [coe_monomial]; unfold monomial
  exact ValuationChart.IsMonomial.prod _ fun i _ => (C.isMonomial_monomialCoords i).pow _

variable (hD : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ExistsUniqueDualDerivations k Ω w)
include hD

theorem valuation_apply_mul_monomial_le (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (i : C.CoordinateIndex)
    (q : C.R) (α : Fin C.r → ℕ) (f : K) (hf : (f : Ω) = (q : Ω) * ((monomial (varsInRing C) α : C.R) : Ω)) :
    w (d i f) ≤ w ((monomial (varsInRing C) α : C.R) : Ω) := by
  set qK : K := ⟨q, C.mem_of_mem_centerRing q.2⟩
  set mK : K := ⟨_, C.mem_of_mem_centerRing (monomial (varsInRing C) α).2⟩
  have hfe : f = qK * mK := Subtype.ext (by rw [hf]; rfl)
  have hm0 : ((mK : K) : Ω) ≠ 0 := (isMonomial_monomial C α).ne_zero
  have hld : d i mK / mK ∈ C.R := logDeriv_mem_centerRing_of_isMonomial hD C hd i mK (isMonomial_monomial C α)
  have hdq : d i qK ∈ C.R := ((hD K C).2 d hd).1 i qK q.2
  have e : d i f = (mK : Ω) * ((q : Ω) * (d i mK / mK) + d i qK) := by
    rw [hfe, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_of_le_one_right bot_le ?_
  refine (w.map_add _ _).trans (max_le ?_ (C.valuation_le_one hdq))
  rw [map_mul]
  exact mul_le_one' (C.valuation_le_one q.2) (C.valuation_le_one hld)

theorem valuation_apply_le_maxMonomialNorm (C : ValuationChart w K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d) (i : C.CoordinateIndex) :
    ∀ (L : List ((Fin C.r → ℕ) × C.R)) (f : K), (f : Ω) = ((monomialListSum L (varsInRing C) : C.R) : Ω) →
      w (d i f) ≤ maxMonomialNorm w L (varsInRing C)
  | [], f, hf => by
    have : f = 0 := Subtype.ext (by simpa [monomialListSum] using hf)
    simp [this]
  | q :: L, f, hf => by
    set f1 : K := ⟨(q.2 : Ω) * ((monomial (varsInRing C) q.1 : C.R) : Ω),
      C.mem_of_mem_centerRing (C.R.mul_mem q.2.2 (monomial (varsInRing C) q.1).2)⟩
    set f2 : K := ⟨((monomialListSum L (varsInRing C) : C.R) : Ω), C.mem_of_mem_centerRing (monomialListSum L (varsInRing C)).2⟩
    have hl : monomialListSum (q :: L) (varsInRing C) = q.2 * monomial (varsInRing C) q.1 + monomialListSum L (varsInRing C) := by
      simp only [monomialListSum, List.map_cons, List.sum_cons]
    have hfe : f = f1 + f2 := Subtype.ext (by rw [hf, hl]; rfl)
    rw [hfe, map_add]
    simp only [maxMonomialNorm, List.map_cons, List.foldr_cons]
    exact (w.map_add _ _).trans (max_le_max (valuation_apply_mul_monomial_le hD C hd i q.2 q.1 f1 rfl)
      (valuation_apply_le_maxMonomialNorm C hd i L f2 rfl))

theorem valuation_apply_le_of_mem_centerRing (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d)
    (i : C.CoordinateIndex) (f : K) (hf : (f : Ω) ∈ C.R) : w (d i f) ≤ w (f : Ω) := by
  set g : C.R := ⟨f, hf⟩
  by_cases hg : (g : Ω) = 0
  · have : f = 0 := Subtype.ext hg
    simp [this]
  obtain ⟨α₀, h, L, H⟩ := exists_eq_mul_monomial_add_monomialListSum C g
  obtain ⟨hh, hL, he⟩ := H hg
  have hh1 : w (h : Ω) = 1 := by
    by_contra hne
    have hlt : w (h : Ω) < 1 := lt_of_le_of_ne (C.valuation_le_one h.2) hne
    obtain ⟨a, b, ha, -, e⟩ := C.max_eq h h.2 hlt
    have : IsEmpty (Fin C.c) := by rw [hc]; infer_instance
    apply hh
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => ⟨a i, ha i⟩, Subtype.ext ?_⟩
    rw [e]
    simp [varsInRing]
  have hx0 : 0 < w ((monomial (varsInRing C) α₀ : C.R) : Ω) :=
    (Valuation.pos_iff w).2 (isMonomial_monomial C α₀).ne_zero
  have hLt : maxMonomialNorm w L (varsInRing C) < w ((monomial (varsInRing C) α₀ : C.R) : Ω) := maxMonomialNorm_lt w (varsInRing C) hx0 L hL
  have hLw : w ((monomialListSum L (varsInRing C) : C.R) : Ω) < w ((monomial (varsInRing C) α₀ : C.R) : Ω) :=
    (valuation_monomialListSum_le_maxMonomialNorm w (varsInRing C) (valuation_coe_le_one C) L).trans_lt hLt
  have hgv : w (f : Ω) = w ((monomial (varsInRing C) α₀ : C.R) : Ω) := by
    change w (g : Ω) = _
    rw [he]
    push_cast
    rw [Valuation.map_add_eq_of_lt_left, map_mul, hh1, one_mul]
    rw [map_mul, hh1, one_mul]
    exact hLw
  have hl : monomialListSum ((α₀, h) :: L) (varsInRing C) = h * monomial (varsInRing C) α₀ + monomialListSum L (varsInRing C) := by
    simp only [monomialListSum, List.map_cons, List.sum_cons]
  have key := valuation_apply_le_maxMonomialNorm hD C hd i ((α₀, h) :: L) f (by rw [hl, ← he])
  rw [hgv]
  refine key.trans ?_
  simp only [maxMonomialNorm, List.map_cons, List.foldr_cons]
  exact max_le le_rfl hLt.le

theorem valuation_apply_le_of_isDualDerivations (C : ValuationChart w K) (hc : C.c = 0) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivations d)
    (i : C.CoordinateIndex) (f : K) : w (d i f) ≤ w (f : Ω) := by
  obtain ⟨g, hg, h, hh, h0, e⟩ := C.exists_eq_div f.2
  set gK : K := ⟨g, C.mem_of_mem_centerRing hg⟩
  set hK : K := ⟨h, C.mem_of_mem_centerRing hh⟩
  have hfe : f * hK = gK := Subtype.ext (by
    change (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have key : (h : Ω) * d i f = d i gK - (f : Ω) * d i hK := by
    rw [← hfe, Derivation.leibniz]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    ring
  have h1 := valuation_apply_le_of_mem_centerRing hD C hc hd i gK hg
  have h2 := valuation_apply_le_of_mem_centerRing hD C hc hd i hK hh
  have hwh : 0 < w h := (Valuation.pos_iff w).2 h0
  have hgw : w g = w (f : Ω) * w h := by
    rw [← map_mul]; congr 1; rw [e, div_mul_cancel₀ _ h0]
  have hb : w h * w (d i f) ≤ w h * w (f : Ω) := by
    rw [← map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · calc w (d i gK) ≤ w g := h1
        _ = w h * w (f : Ω) := by rw [hgw, mul_comm]
    · rw [map_mul, mul_comm (w h)]
      exact mul_le_mul_of_nonneg_left h2 bot_le
  exact le_of_mul_le_mul_left hb hwh

omit hD in
theorem coords_le_logNormalizer (C : ValuationChart w K) (l : C.CoordinateIndex) : w (C.coords l) ≤ w (C.logNormalizer l) := by
  rcases l with m | l
  · exact le_rfl
  · change w (C.coords (Sum.inr l)) ≤ w 1
    rw [map_one]
    exact C.valuation_le_one (C.coords_mem _)

theorem valuation_eq_one_of_isLogJacobian (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (C C' : ValuationChart w K) (hc : C.c = 0)
    (hle : C.IsDominatedBy C') (J : Ω) (hJ : C.IsLogJacobian C' J) : w J = 1 := by
  obtain ⟨e, d', τ, hd', hτ, rfl⟩ := hJ
  obtain ⟨d, hd⟩ := (hD K C).1
  have hτ' : τ = LogJacobian.coordInField C := funext fun i => Subtype.ext (hτ i)
  subst hτ'
  set A₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i j => d' (e j) (LogJacobian.coordInField C i) / C.logNormalizer i
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (LogJacobian.coordInField C' (e l)) / C'.logNormalizer (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, of_apply]
    have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((LogJacobian.coordInField C i : K) : Ω) = C.coords i) (d' (e j))
      (LogJacobian.coordInField C' (e l)) (C'.logNormalizer (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.logNormalizer_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hA : w A₀.det ≤ 1 := C'.valuation_le_one (det_mem_subalgebra _ _ fun i j => derivMatrix_entry_mem_centerRing hD C C' hle.centerRing_le hle.2 hd' i (e j))
  have hB : w B₀.det ≤ 1 := by
    have : B₀.det ∈ AdjoinFractions.integerSubalgebra hw := det_mem_subalgebra _ _ fun i l => by
      show w (d i (LogJacobian.coordInField C' (e l)) / C'.logNormalizer (e l)) ≤ 1
      rw [map_div₀]
      have hn : 0 < w (C'.logNormalizer (e l)) := (Valuation.pos_iff w).2 (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.logNormalizer_ne_zero C' _)
      rw [div_le_one₀ hn]
      exact (valuation_apply_le_of_isDualDerivations hD C hc hd i _).trans (coords_le_logNormalizer C' (e l))
    exact this
  have h1 : w A₀.det * w B₀.det = 1 := by rw [← map_mul, hdet, map_one]
  apply le_antisymm hA
  by_contra hlt
  push Not at hlt
  have : w A₀.det * w B₀.det < 1 := by
    calc w A₀.det * w B₀.det ≤ w A₀.det := mul_le_of_le_one_right bot_le hB
      _ < 1 := hlt
  rw [h1] at this
  exact lt_irrefl _ this

end LogJacobianValuation

open Desingularization.LogResolution.PushedBall.LogJacobianValuation in
theorem existsChartExpNegEpsEqOne (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsChartExpNegEpsEqOne k Ω := by
  intro κ _ _ hn K hE hP A hA
  obtain ⟨p, hp, hch, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    change ‖algebraMap k Ω c‖₊ = 1
    exact NNReal.eq (by simpa using hn c hc)
  have hD := existsUniqueDualDerivations_of_charP (w := normValuation Ω) p hk
  obtain ⟨C, hG, hCA, -⟩ := hE A hA ∅ (by simp)
  refine ⟨C, hCA, ?_⟩
  have hc : C.c = 0 := by
    have := LargeHahnField.corank_eq_numParamCoords p hk C hG
    unfold CorankPos at hP
    omega
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
  apply le_antisymm
  · calc C.infLogJacobianNorm ≤ normValuation Ω J := infLogJacobianNorm_le_of_isLogJacobian (ValuationChart.IsDominatedBy.refl C) hJ
      _ = 1 := valuation_eq_one_of_isLogJacobian hD hw C C hc (ValuationChart.IsDominatedBy.refl C) J hJ
  · refine le_infLogJacobianNorm ⟨C, J, ValuationChart.IsDominatedBy.refl C, hJ⟩ fun C' J' hle hJ' => ?_
    rw [valuation_eq_one_of_isLogJacobian hD hw C C' hc hle J' hJ']

end Desingularization.LogResolution.PushedBall
