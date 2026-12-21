module

public import Desingularization.CommutativeAlgebra.ProdOneAddXZPow
public import Mathlib.Algebra.Group.Submonoid.Finsupp
public import Mathlib.RingTheory.Filtration

@[expose] public section

section LogHasseDeriv

open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u

def yExponent {σ : Type} (isY : σ → Bool) (N : σ →₀ ℕ) : σ → ℤ := fun i => if isY i then (N i : ℤ) else 0

def yDegree {σ : Type} [Fintype σ] (isY : σ → Bool) (N : σ →₀ ℕ) : ℕ := ∑ i, if isY i then N i else 0

noncomputable abbrev coeffProdOneAddXZPow {k : Type u} [Field k] {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℤ) (N : σ →₀ ℕ) : k :=
  coeff N ((prodOneAddXZPow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k)

structure HasseMonomialData (k A : Type u) [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] (σ : Type) [Fintype σ]
    [DecidableEq σ] where
  D : (σ →₀ ℕ) → A →ₗ[k] A
  D_zero : ∀ f, D 0 f = f
  leib : ∀ N f g, D N (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, D x.1 f * D x.2 g
  isY : σ → Bool
  isW : σ → Bool
  Valid : (σ → ℤ) → Prop
  mon : (σ → ℤ) → A
  valid_add : ∀ p q, Valid p → Valid q → Valid (p + q)
  mon_add : ∀ p q, Valid p → Valid q → mon (p + q) = mon p * mon q
  valid_zero : Valid 0
  mon_zero : mon 0 = 1
  valid_single : ∀ i, isY i = true → Valid (Pi.single i 1)
  delta : ∀ p N, Valid p → mon (yExponent isY N) * D N (mon p) = algebraMap k A (coeffProdOneAddXZPow p N) * mon p
  coeff_eq_zero_of_exists_isW : ∀ p N, Valid p → (∃ i, isW i = true ∧ N i ≠ 0) → (coeffProdOneAddXZPow p N : k) = 0
  ylead : (σ → ℤ) → σ →₀ ℕ
  ylead_spec : ∀ p, Valid p → Valid (p - yExponent isY (ylead p)) ∧ (∀ i, isY i = true → (p - yExponent isY (ylead p)) i = 0) ∧
    D (ylead p) (mon p) = mon (p - yExponent isY (ylead p)) ∧ p = yExponent isY (ylead p) + (p - yExponent isY (ylead p))
  m_span : maximalIdeal A = Ideal.span {x | ∃ p, Valid p ∧ p ≠ 0 ∧ x = mon p}
  gens : ∃ G : Finset (σ → ℤ), (∀ g ∈ G, Valid g ∧ g ≠ 0) ∧ ∀ p, Valid p → p ∈ AddSubmonoid.closure (G : Set (σ → ℤ))

namespace HasseMonomialData
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ]
  [DecidableEq σ] (S : HasseMonomialData k A σ)

def ExistsApproxConstantLift : Prop := ∀ (n : ℕ) (u : A), ∃ l, u - l ∈ maximalIdeal A ∧ ∀ N : σ →₀ ℕ, (∀ i, S.isW i = true → N i = 0) →
  N ≠ 0 → S.D N l ∈ maximalIdeal A ^ (n - N.degree)

theorem isAdmissible_nsmul_and_monomial_nsmul {p : σ → ℤ} (hp : S.Valid p) (n : ℕ) : S.Valid (n • p) ∧ S.mon (n • p) = S.mon p ^ n := by
  induction n with
  | zero => simp [S.valid_zero, S.mon_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact ⟨S.valid_add _ _ ih.1 hp, by rw [S.mon_add _ _ ih.1 hp, ih.2]⟩

theorem isAdmissible_sum_and_monomial_sum {ι : Type} (s : Finset ι) (f : ι → σ → ℤ) (n : ι → ℕ) (hf : ∀ i ∈ s, S.Valid (f i)) :
    S.Valid (∑ i ∈ s, n i • f i) ∧ S.mon (∑ i ∈ s, n i • f i) = ∏ i ∈ s, S.mon (f i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.valid_zero, S.mon_zero]
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := S.isAdmissible_nsmul_and_monomial_nsmul (hf a (Finset.mem_insert_self a s)) (n a)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨S.valid_add _ _ h1.1 ih'.1, by rw [S.mon_add _ _ h1.1 ih'.1, h1.2, ih'.2]⟩

theorem monomial_mem_maximalIdeal {p : σ → ℤ} (hp : S.Valid p) (h0 : p ≠ 0) : S.mon p ∈ maximalIdeal A := by
  rw [S.m_span]; exact Ideal.subset_span ⟨p, hp, h0, rfl⟩

theorem yExponent_eq_sum (N : σ →₀ ℕ) : yExponent S.isY N = ∑ i, (if S.isY i then N i else 0) • (Pi.single i 1 : σ → ℤ) := by
  funext j
  simp only [yExponent, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  split_ifs <;> simp_all

theorem isAdmissible_yExponent_and_monomial_mem_pow (N : σ →₀ ℕ) : S.Valid (yExponent S.isY N) ∧ S.mon (yExponent S.isY N) ∈ maximalIdeal A ^ yDegree S.isY N := by
  classical
  let s : Finset σ := Finset.univ.filter fun i => S.isY i = true
  have hs : yExponent S.isY N = ∑ i ∈ s, N i • (Pi.single i 1 : σ → ℤ) := by
    rw [yExponent_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hv : ∀ i ∈ s, S.Valid (Pi.single i 1) := fun i hi => S.valid_single i (Finset.mem_filter.1 hi).2
  obtain ⟨h1, h2⟩ := S.isAdmissible_sum_and_monomial_sum s (fun i => Pi.single i 1) (fun i => N i) hv
  refine ⟨hs ▸ h1, ?_⟩
  rw [hs, h2]
  have hd : yDegree S.isY N = ∑ i ∈ s, N i := by rw [yDegree, Finset.sum_filter]
  rw [hd]
  have := Ideal.prod_mem_prod (s := s) (I := fun i => maximalIdeal A ^ N i) (x := fun i => S.mon (Pi.single i 1) ^ N i)
    (fun i hi => Ideal.pow_mem_pow (S.monomial_mem_maximalIdeal (hv i hi) (by
      intro h; have := congrFun h i; simp at this)) _)
  rw [Finset.prod_pow_eq_pow_sum] at this
  exact this

theorem yDegree_add (N1 N2 : σ →₀ ℕ) : yDegree S.isY (N1 + N2) = yDegree S.isY N1 + yDegree S.isY N2 := by
  simp only [yDegree, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem yExponent_eq_zero_of_yDegree_eq_zero {N : σ →₀ ℕ} (h : yDegree S.isY N = 0) : yExponent S.isY N = 0 := by
  funext i
  simp only [yExponent, Pi.zero_apply]
  split_ifs with hi
  · have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
    simp only [hi, if_true] at this
    simp [this]
  · rfl

theorem hasseDeriv_mem_maximalIdeal_of_yDegree_eq_zero {x : A} (hx : x ∈ maximalIdeal A) : ∀ N, yDegree S.isY N = 0 → S.D N x ∈ maximalIdeal A := by
  rw [S.m_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, h0, rfl⟩ := hx
    intro N hN
    have h := S.delta p N hp
    rw [S.yExponent_eq_zero_of_yDegree_eq_zero hN, S.mon_zero, one_mul] at h
    rw [h]
    exact Ideal.mul_mem_left _ _ (S.monomial_mem_maximalIdeal hp h0)
  | zero => intro N _; rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => intro N hN; rw [map_add]; exact Ideal.add_mem _ (hx N hN) (hy N hN)
  | smul a x _ hx =>
    intro N hN
    rw [smul_eq_mul, S.leib]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (hx q.2 ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have := S.yDegree_add q.1 q.2
    rw [hq] at this
    omega

theorem hasseDeriv_mem_maximalIdeal_pow_sub_yDegree (n : ℕ) : ∀ N x, x ∈ maximalIdeal A ^ n → S.D N x ∈ maximalIdeal A ^ (n - yDegree S.isY N) := by
  induction n with
  | zero => intro N x _; simp
  | succ n ih =>
    intro N x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [S.leib]
      refine Ideal.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hadd := S.yDegree_add q.1 q.2
      rw [hq] at hadd
      have h1 := ih q.1 a ha
      by_cases h2 : yDegree S.isY q.2 = 0
      · have h3 := S.hasseDeriv_mem_maximalIdeal_of_yDegree_eq_zero hb q.2 h2
        have := Ideal.mul_mem_mul h1 h3
        rw [← pow_succ] at this
        exact Ideal.pow_le_pow_right (by omega) this
      · have := Ideal.mul_mem_right (S.D q.2 b) _ h1
        exact Ideal.pow_le_pow_right (by omega) this
    · intro x y hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy

def logHasseDeriv (N : σ →₀ ℕ) (f : A) : A := S.mon (yExponent S.isY N) * S.D N f

theorem logHasseDeriv_mem_maximalIdeal_pow {n : ℕ} (N : σ →₀ ℕ) {x : A} (hx : x ∈ maximalIdeal A ^ n) : S.logHasseDeriv N x ∈ maximalIdeal A ^ n := by
  have h1 := (S.isAdmissible_yExponent_and_monomial_mem_pow N).2
  have h2 := S.hasseDeriv_mem_maximalIdeal_pow_sub_yDegree n N x hx
  have := Ideal.mul_mem_mul h1 h2
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by omega) this

theorem logHasseDeriv_monomial {p : σ → ℤ} (hp : S.Valid p) (N : σ →₀ ℕ) : S.logHasseDeriv N (S.mon p) = algebraMap k A (coeffProdOneAddXZPow p N) * S.mon p :=
  S.delta p N hp

def IsApproxConstant (n : ℕ) (l : A) : Prop :=
  ∀ N : σ →₀ ℕ, (∀ i, S.isW i = true → N i = 0) → N ≠ 0 → S.D N l ∈ maximalIdeal A ^ (n - N.degree)

theorem isApproxConstant_zero (n : ℕ) : S.IsApproxConstant n 0 := fun N _ _ => by rw [map_zero]; exact Ideal.zero_mem _

theorem isApproxConstant_add {n : ℕ} {a b : A} (ha : S.IsApproxConstant n a) (hb : S.IsApproxConstant n b) : S.IsApproxConstant n (a + b) :=
  fun N h1 h2 => by rw [map_add]; exact Ideal.add_mem _ (ha N h1 h2) (hb N h1 h2)

theorem logHasseDeriv_mul_sub_mul_mem_of_isApproxConstant {n : ℕ} {l : A} (hl : S.IsApproxConstant n l) (N : σ →₀ ℕ) (hN : ∀ i, S.isW i = true → N i = 0) (x : A) :
    S.logHasseDeriv N (l * x) - l * S.logHasseDeriv N x ∈ maximalIdeal A ^ (n - N.degree) := by
  have hmem : ((0 : σ →₀ ℕ), N) ∈ Finset.HasAntidiagonal.antidiagonal N := by simp
  have h : S.D N (l * x) - l * S.D N x ∈ maximalIdeal A ^ (n - N.degree) := by
    rw [S.leib, ← Finset.add_sum_erase _ _ hmem, S.D_zero, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun q hq => ?_
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hq1 : q.1 ≠ 0 := by
      intro h0; apply hne; ext1
      · exact h0
      · simp only; rw [← hq, h0, zero_add]
    have hc : ∀ i, S.isW i = true → q.1 i = 0 := by
      intro i hi; have := hN i hi; rw [← hq] at this; simp only [Finsupp.add_apply] at this; omega
    have hdeg : q.1.degree ≤ N.degree := by rw [← hq, map_add]; omega
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hl q.1 hc hq1))
  have : S.logHasseDeriv N (l * x) - l * S.logHasseDeriv N x = S.mon (yExponent S.isY N) * (S.D N (l * x) - l * S.D N x) := by
    simp only [logHasseDeriv]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ h

end HasseMonomialData
end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

end LogHasseDeriv

section ApproxMonomialExpansion

open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u

namespace HasseMonomialData
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ]
  [DecidableEq σ] (S : HasseMonomialData k A σ)

theorem finite_setOf_monomial_not_mem_maximalIdeal_pow (n : ℕ) : {p | S.Valid p ∧ S.mon p ∉ maximalIdeal A ^ n}.Finite := by
  classical
  obtain ⟨G, hG, hrep⟩ := S.gens
  refine (Set.finite_range (fun v : G → Fin n => ∑ g : G, ((v g : ℕ) • (g : σ → ℤ)))).subset ?_
  rintro p ⟨hp, hpn⟩
  obtain ⟨f, rfl⟩ := AddSubmonoid.mem_closure_finset'.1 (hrep p hp)
  have hmon := S.isAdmissible_sum_and_monomial_sum Finset.univ (fun g : G => (g : σ → ℤ)) f (fun g _ => (hG g g.2).1)
  have hmem : S.mon (∑ g : G, f g • (g : σ → ℤ)) ∈ maximalIdeal A ^ (∑ g : G, f g) := by
    rw [hmon.2]
    have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun g : G => maximalIdeal A ^ f g)
      (x := fun g : G => S.mon g ^ f g)
      (fun g _ => Ideal.pow_mem_pow (S.monomial_mem_maximalIdeal (hG g g.2).1 (hG g g.2).2) _)
    rwa [Finset.prod_pow_eq_pow_sum] at this
  have hlt : ∑ g : G, f g < n := by
    by_contra h
    exact hpn (Ideal.pow_le_pow_right (by omega) hmem)
  exact ⟨fun g => ⟨f g, lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)) hlt⟩,
    rfl⟩

variable [IsNoetherianRing A]

theorem mem_of_forall_mem_sup_maximalIdeal_pow (J : Ideal A) {x : A} (h : ∀ n, x ∈ J ⊔ maximalIdeal A ^ n) : x ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := maximalIdeal A) (M := A ⧸ J)
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hx : (Ideal.Quotient.mk J x) ∈ (⨅ i : ℕ, maximalIdeal A ^ i • (⊤ : Submodule A (A ⧸ J))) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
    have : Ideal.Quotient.mk J (a + b) = b • (Ideal.Quotient.mk J 1) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, map_one, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

def HasApproxMonomialExpansion (n0 n j : ℕ) (x : A) : Prop :=
  ∃ (F : Finset (σ → ℤ)) (l : (σ → ℤ) → A), (∀ p ∈ F, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ j ∧ S.IsApproxConstant n0 (l p)) ∧
    x - ∑ p ∈ F, l p * S.mon p ∈ maximalIdeal A ^ n

theorem hasApproxMonomialExpansion_zero (n0 n j : ℕ) : S.HasApproxMonomialExpansion n0 n j 0 :=
  ⟨∅, fun _ => 0, by simp, by simp⟩

theorem hasApproxMonomialExpansion_add {n0 n j : ℕ} {x y : A} (hx : S.HasApproxMonomialExpansion n0 n j x) (hy : S.HasApproxMonomialExpansion n0 n j y) : S.HasApproxMonomialExpansion n0 n j (x + y) := by
  classical
  obtain ⟨F1, l1, h1, e1⟩ := hx
  obtain ⟨F2, l2, h2, e2⟩ := hy
  refine ⟨F1 ∪ F2, fun p => (if p ∈ F1 then l1 p else 0) + (if p ∈ F2 then l2 p else 0), ?_, ?_⟩
  · intro p hp
    have hc1 : S.IsApproxConstant n0 (if p ∈ F1 then l1 p else 0) := by
      split_ifs with h
      · exact (h1 p h).2.2
      · exact S.isApproxConstant_zero n0
    have hc2 : S.IsApproxConstant n0 (if p ∈ F2 then l2 p else 0) := by
      split_ifs with h
      · exact (h2 p h).2.2
      · exact S.isApproxConstant_zero n0
    rcases Finset.mem_union.1 hp with h | h
    · exact ⟨(h1 p h).1, (h1 p h).2.1, S.isApproxConstant_add hc1 hc2⟩
    · exact ⟨(h2 p h).1, (h2 p h).2.1, S.isApproxConstant_add hc1 hc2⟩
  · have hs : ∑ p ∈ F1 ∪ F2, ((if p ∈ F1 then l1 p else 0) + (if p ∈ F2 then l2 p else 0)) * S.mon p =
        ∑ p ∈ F1, l1 p * S.mon p + ∑ p ∈ F2, l2 p * S.mon p := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right]
    rw [hs]
    have := Ideal.add_mem _ e1 e2
    convert this using 1
    ring

theorem hasApproxMonomialExpansion_mono {n0 n n' j j' : ℕ} {x : A} (hx : S.HasApproxMonomialExpansion n0 n' j' x) (hn : n ≤ n') (hj : j ≤ j') :
    S.HasApproxMonomialExpansion n0 n j x := by
  obtain ⟨F, l, h, e⟩ := hx
  exact ⟨F, l, fun p hp => ⟨(h p hp).1, Ideal.pow_le_pow_right hj (h p hp).2.1, (h p hp).2.2⟩,
    Ideal.pow_le_pow_right hn e⟩

theorem maximalIdeal_pow_le_span_monomial (i : ℕ) :
    maximalIdeal A ^ i ≤ Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i ∧ x = S.mon p} := by
  induction i with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, S.valid_zero, Submodule.mem_top,
      S.mon_zero.symm⟩
  | succ i ih =>
    rw [pow_succ]
    calc maximalIdeal A ^ i * maximalIdeal A
        ≤ Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ maximalIdeal A ^ i ∧ x = S.mon p} *
          Ideal.span {x | ∃ p, S.Valid p ∧ p ≠ 0 ∧ x = S.mon p} := by
          rw [← S.m_span]; exact Ideal.mul_mono_left ih
      _ ≤ _ := by
          rw [Ideal.span_mul_span', Ideal.span_le]
          rintro x ⟨a, ⟨p, hp, hpm, rfl⟩, b, ⟨q, hq, hq0, rfl⟩, rfl⟩
          refine Ideal.subset_span ⟨p + q, S.valid_add _ _ hp hq, ?_, (S.mon_add _ _ hp hq).symm⟩
          rw [S.mon_add _ _ hp hq]
          exact Ideal.mul_mem_mul hpm (S.monomial_mem_maximalIdeal hq hq0)

theorem hasApproxMonomialExpansion_succ_of_mem_pow (hA : S.ExistsApproxConstantLift) (n0 i : ℕ) {z : A} (hz : z ∈ maximalIdeal A ^ i) : S.HasApproxMonomialExpansion n0 (i + 1) i z := by
  classical
  have hz' := S.maximalIdeal_pow_le_span_monomial i hz
  obtain ⟨N, f, g, rfl⟩ := (Submodule.mem_span_set').1 hz'
  refine Finset.sum_induction _ (S.HasApproxMonomialExpansion n0 (i + 1) i) (fun a b ha hb => S.hasApproxMonomialExpansion_add ha hb) (S.hasApproxMonomialExpansion_zero _ _ _) ?_
  intro t _
  obtain ⟨p, hp, hpm, hg⟩ := (g t).2
  obtain ⟨l, hl, hlc⟩ := hA n0 (f t)
  refine ⟨{p}, fun _ => l, ?_, ?_⟩
  · intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact ⟨hp, hpm, hlc⟩
  · rw [Finset.sum_singleton, smul_eq_mul, hg, ← sub_mul, pow_succ']
    exact Ideal.mul_mem_mul hl hpm

theorem hasApproxMonomialExpansion_of_mem_pow (hA : S.ExistsApproxConstantLift) (n0 j : ℕ) : ∀ t, ∀ x ∈ maximalIdeal A ^ j, S.HasApproxMonomialExpansion n0 (j + t) j x := by
  intro t
  induction t with
  | zero => intro x hx; exact ⟨∅, fun _ => 0, by simp, by simpa using hx⟩
  | succ t ih =>
    intro x hx
    obtain ⟨F, l, h, e⟩ := ih x hx
    have h1 : S.HasApproxMonomialExpansion n0 (j + (t + 1)) j (∑ p ∈ F, l p * S.mon p) :=
      ⟨F, l, h, by rw [sub_self]; exact Ideal.zero_mem _⟩
    have h2 : S.HasApproxMonomialExpansion n0 (j + (t + 1)) j (x - ∑ p ∈ F, l p * S.mon p) :=
      S.hasApproxMonomialExpansion_mono (S.hasApproxMonomialExpansion_succ_of_mem_pow hA n0 (j + t) e) (by omega) (by omega)
    have := S.hasApproxMonomialExpansion_add h1 h2
    rwa [add_sub_cancel] at this

end HasseMonomialData
end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

end ApproxMonomialExpansion

section MonomialProjection

open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX
universe u

namespace HasseMonomialData
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [IsLocalRing A] {σ : Type} [Fintype σ]
  [DecidableEq σ] (S : HasseMonomialData k A σ)

noncomputable def projection (c : (σ →₀ ℕ) →₀ k) (g : A) : A := by
  classical
  exact ∑ N ∈ c.support.filter (fun N => ∀ i, S.isW i = true → N i = 0), algebraMap k A (c N) * S.logHasseDeriv N g

theorem logHasseDeriv_sub (N : σ →₀ ℕ) (a b : A) : S.logHasseDeriv N (a - b) = S.logHasseDeriv N a - S.logHasseDeriv N b := by
  simp only [logHasseDeriv, map_sub, mul_sub]

theorem logHasseDeriv_sum (N : σ →₀ ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : S.logHasseDeriv N (∑ i ∈ s, f i) = ∑ i ∈ s, S.logHasseDeriv N (f i) := by
  simp only [logHasseDeriv, map_sum, Finset.mul_sum]

theorem projection_sub (c : (σ →₀ ℕ) →₀ k) (a b : A) : S.projection c (a - b) = S.projection c a - S.projection c b := by
  classical
  simp only [projection, logHasseDeriv_sub, mul_sub, Finset.sum_sub_distrib]

theorem projection_mem (c : (σ →₀ ℕ) →₀ k) (J : Ideal A) (hJ : ∀ N, ∀ f ∈ J, S.logHasseDeriv N f ∈ J) {g : A} (hg : g ∈ J) :
    S.projection c g ∈ J := by
  classical
  exact Ideal.sum_mem _ fun N _ => Ideal.mul_mem_left _ _ (hJ N g hg)

theorem projection_sum_sub_mem_maximalIdeal_pow (Fl : Finset (σ → ℤ)) (p0 : σ → ℤ) (c : (σ →₀ ℕ) →₀ k)
    (hc : ∀ p ∈ Fl, (c.sum fun N a => a * coeffProdOneAddXZPow p N) = if p = p0 then 1 else 0) (Dm : ℕ)
    (hD : ∀ N ∈ c.support, N.degree ≤ Dm) (n0 : ℕ) (F : Finset (σ → ℤ)) (hF : F ⊆ Fl) (hp0 : p0 ∈ F)
    (l : (σ → ℤ) → A) (hl : ∀ p ∈ F, S.Valid p ∧ S.IsApproxConstant n0 (l p)) :
    S.projection c (∑ p ∈ F, l p * S.mon p) - l p0 * S.mon p0 ∈ maximalIdeal A ^ (n0 - Dm) := by
  classical
  set Sf := c.support.filter (fun N => ∀ i, S.isW i = true → N i = 0) with hSf
  have hδ : ∀ p ∈ F, ∑ N ∈ Sf, c N * coeffProdOneAddXZPow p N = if p = p0 then 1 else 0 := by
    intro p hp
    rw [← hc p (hF hp), Finsupp.sum, hSf, Finset.sum_filter_of_ne]
    intro N _ hne
    by_contra hw
    push_neg at hw
    obtain ⟨i, hi, hNi⟩ := hw
    exact hne (by rw [S.coeff_eq_zero_of_exists_isW p N (hl p hp).1 ⟨i, hi, hNi⟩, mul_zero])
  have hSumLogHasseDeriv : ∑ N ∈ Sf, ∑ p ∈ F, algebraMap k A (c N) * (l p * S.logHasseDeriv N (S.mon p)) = l p0 * S.mon p0 := by
    rw [Finset.sum_comm]
    have : ∀ p ∈ F, ∑ N ∈ Sf, algebraMap k A (c N) * (l p * S.logHasseDeriv N (S.mon p)) =
        l p * S.mon p * algebraMap k A (∑ N ∈ Sf, c N * coeffProdOneAddXZPow p N) := by
      intro p hp
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [S.logHasseDeriv_monomial (hl p hp).1, map_mul]; ring
    rw [Finset.sum_congr rfl this]
    rw [Finset.sum_congr rfl fun p hp => by rw [hδ p hp]]
    simp only [apply_ite (algebraMap k A), map_one, map_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' F p0, if_pos hp0]
  have hdiff : S.projection c (∑ p ∈ F, l p * S.mon p) - l p0 * S.mon p0 =
      ∑ N ∈ Sf, ∑ p ∈ F, algebraMap k A (c N) * (S.logHasseDeriv N (l p * S.mon p) - l p * S.logHasseDeriv N (S.mon p)) := by
    rw [← hSumLogHasseDeriv]
    simp only [projection, ← hSf, S.logHasseDeriv_sum, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  refine Ideal.sum_mem _ fun N hN => Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
  have hN' := Finset.mem_filter.1 hN
  exact Ideal.pow_le_pow_right (by have := hD N hN'.1; omega) (S.logHasseDeriv_mul_sub_mul_mem_of_isApproxConstant (hl p hp).2 N hN'.2 (S.mon p))

def monomialSpanSupMaxPow (I : Ideal A) (n : ℕ) : Ideal A :=
  Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ I ⊔ maximalIdeal A ^ n ∧ x = S.mon p}

theorem monomialSpanSupMaxPow_le (I : Ideal A) (n : ℕ) : S.monomialSpanSupMaxPow I n ≤ I ⊔ maximalIdeal A ^ n := by
  rw [monomialSpanSupMaxPow, Ideal.span_le]
  rintro x ⟨p, _, hp, rfl⟩
  exact hp

variable [IsNoetherianRing A]

theorem sup_maximalIdeal_pow_le_monomialSpanSupMaxPow_sup (hA : S.ExistsApproxConstantLift) (I : Ideal A) (hI : ∀ N, ∀ f ∈ I, S.D N f ∈ I) (n : ℕ) :
    ∀ j ≤ n, I ⊔ maximalIdeal A ^ n ≤ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ j := by
  classical
  set Fl := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow n).toFinset with hFl
  have hsep : ∀ p0 ∈ Fl, ∃ c : (σ →₀ ℕ) →₀ k, ∀ p ∈ Fl,
      (c.sum fun N a => a * coeffProdOneAddXZPow p N) = if p = p0 then 1 else 0 := fun p0 h => exists_finsupp_sum_coeff_prodOneAddXZPow_eq_ite Fl p0 h
  choose c hc using hsep
  set Dm := Fl.attach.sup (fun q => (c q.1 q.2).support.sup Finsupp.degree) with hDm
  have hD : ∀ p0 (h : p0 ∈ Fl), ∀ N ∈ (c p0 h).support, N.degree ≤ Dm := by
    intro p0 h N hN
    have h1 : N.degree ≤ (c p0 h).support.sup Finsupp.degree := Finset.le_sup (f := Finsupp.degree) hN
    have h2 := Finset.le_sup (f := fun q : Fl => (c q.1 q.2).support.sup Finsupp.degree) (Finset.mem_attach Fl ⟨p0, h⟩)
    exact h1.trans h2
  set n0 := n + Dm
  have hJ : ∀ N, ∀ f ∈ I ⊔ maximalIdeal A ^ n, S.logHasseDeriv N f ∈ I ⊔ maximalIdeal A ^ n := by
    intro N f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [logHasseDeriv, map_add, mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (hI N a ha)) (S.logHasseDeriv_mem_maximalIdeal_pow N hb)
  intro j
  induction j with
  | zero => intro _; rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ j ih =>
    intro hj g hg
    obtain ⟨h, hh, z, hz, rfl⟩ := Submodule.mem_sup.1 (ih (by omega) hg)
    have hzJ : z ∈ I ⊔ maximalIdeal A ^ n := by
      have := Ideal.sub_mem _ hg (S.monomialSpanSupMaxPow_le I n hh)
      rwa [add_sub_cancel_left] at this
    obtain ⟨F, l, hF, he⟩ := S.hasApproxMonomialExpansion_of_mem_pow hA n0 j (n - j) z hz
    rw [show j + (n - j) = n by omega] at he
    set F' := F.filter (fun p => S.mon p ∉ maximalIdeal A ^ n) with hF'
    have he' : z - ∑ p ∈ F', l p * S.mon p ∈ maximalIdeal A ^ n := by
      have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => S.mon p ∉ maximalIdeal A ^ n)
        (fun p => l p * S.mon p)
      have hrest : ∑ p ∈ F.filter (fun p => ¬ S.mon p ∉ maximalIdeal A ^ n), l p * S.mon p ∈
          maximalIdeal A ^ n := Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (by
            simpa using (Finset.mem_filter.1 hp).2)
      have := Ideal.add_mem _ he hrest
      rw [← hsplit] at this
      convert this using 1
      ring
    have hF'l : F' ⊆ Fl := by
      intro p hp
      obtain ⟨hpF, hpn⟩ := Finset.mem_filter.1 hp
      rw [hFl, Set.Finite.mem_toFinset]
      exact ⟨(hF p hpF).1, hpn⟩
    have hterm : ∀ p ∈ F', l p * S.mon p ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ (j + 1) := by
      intro p hp
      have hpF := (Finset.mem_filter.1 hp).1
      have hpl := hF'l hp
      have h1 := S.projection_mem (c p hpl) _ hJ hzJ
      have h2 := S.projection_sum_sub_mem_maximalIdeal_pow Fl p (c p hpl) (hc p hpl) Dm (hD p hpl) n0 F' hF'l hp l
        (fun q hq => ⟨(hF q (Finset.mem_filter.1 hq).1).1, (hF q (Finset.mem_filter.1 hq).1).2.2⟩)
      rw [show n0 - Dm = n by omega] at h2
      have h3 := S.projection_mem (c p hpl) (maximalIdeal A ^ n) (fun N f hf => S.logHasseDeriv_mem_maximalIdeal_pow N hf) he'
      rw [projection_sub] at h3
      have h4 : l p * S.mon p ∈ I ⊔ maximalIdeal A ^ n := by
        have e : l p * S.mon p = S.projection (c p hpl) z - (S.projection (c p hpl) z - S.projection (c p hpl) (∑ q ∈ F', l q * S.mon q)) -
          (S.projection (c p hpl) (∑ q ∈ F', l q * S.mon q) - l p * S.mon p) := by ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.sub_mem _ h1 (Submodule.mem_sup_right h3)) (Submodule.mem_sup_right h2)
      by_cases hlm : l p ∈ maximalIdeal A
      · refine Submodule.mem_sup_right ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hlm (hF p hpF).2.1
      · have hu : IsUnit (l p) := by
          by_contra hnu
          exact hlm ((IsLocalRing.mem_maximalIdeal _).2 hnu)
        refine Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, (hF p hpF).1, ?_, rfl⟩))
        obtain ⟨u, hu'⟩ := hu
        have : S.mon p = ((u⁻¹ : Aˣ) : A) * (l p * S.mon p) := by
          rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
        rw [this]
        exact Ideal.mul_mem_left _ _ h4
    have hsum : ∑ p ∈ F', l p * S.mon p ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ (j + 1) := Ideal.sum_mem _ hterm
    have hz' : z ∈ S.monomialSpanSupMaxPow I n ⊔ maximalIdeal A ^ (j + 1) := by
      have := Ideal.add_mem _ (Submodule.mem_sup_right (Ideal.pow_le_pow_right (by omega) he')) hsum
      rwa [sub_add_cancel] at this
    exact Ideal.add_mem _ (Submodule.mem_sup_left hh) hz'

theorem eq_span_yFree_monomial_of_hasseDeriv_mem (hA : S.ExistsApproxConstantLift) (I : Ideal A) (hI : ∀ N, ∀ f ∈ I, S.D N f ∈ I) :
    I = Ideal.span {x | ∃ p, S.Valid p ∧ (∀ i, S.isY i = true → p i = 0) ∧ S.mon p ∈ I ∧ x = S.mon p} := by
  classical
  set M : Ideal A := Ideal.span {x | ∃ p, S.Valid p ∧ S.mon p ∈ I ∧ x = S.mon p} with hM
  have hIM : ∀ t, I ≤ M ⊔ maximalIdeal A ^ t := by
    intro t
    have hex : ∀ p, ∃ n, S.mon p ∈ I ∨ S.mon p ∉ I ⊔ maximalIdeal A ^ n := by
      intro p
      by_cases h : S.mon p ∈ I
      · exact ⟨0, Or.inl h⟩
      · by_contra hne
        push_neg at hne
        exact h (HasseMonomialData.mem_of_forall_mem_sup_maximalIdeal_pow I fun n => (hne n).2)
    choose np hnp using hex
    set Ft := (S.finite_setOf_monomial_not_mem_maximalIdeal_pow t).toFinset with hFt
    set n1 := t + ∑ p ∈ Ft, np p with hn1
    intro x hx
    have h1 := S.sup_maximalIdeal_pow_le_monomialSpanSupMaxPow_sup hA I hI n1 n1 le_rfl (Submodule.mem_sup_left hx)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
    refine Ideal.add_mem _ ?_ (Submodule.mem_sup_right (Ideal.pow_le_pow_right (by omega) hb))
    have hle : S.monomialSpanSupMaxPow I n1 ≤ M ⊔ maximalIdeal A ^ t := by
      rw [monomialSpanSupMaxPow, Ideal.span_le]
      rintro y ⟨p, hp, hpI, rfl⟩
      by_cases hpt : S.mon p ∈ maximalIdeal A ^ t
      · exact Submodule.mem_sup_right hpt
      · have hpF : p ∈ Ft := by rw [hFt, Set.Finite.mem_toFinset]; exact ⟨hp, hpt⟩
        rcases hnp p with h | h
        · exact Submodule.mem_sup_left (Ideal.subset_span ⟨p, hp, h, rfl⟩)
        · exfalso
          apply h
          have : np p ≤ n1 := by
            have := Finset.single_le_sum (f := np) (fun _ _ => Nat.zero_le _) hpF
            omega
          exact (sup_le_sup_left (Ideal.pow_le_pow_right this) I) hpI
    exact hle ha
  have hIM' : I ≤ M := fun x hx => HasseMonomialData.mem_of_forall_mem_sup_maximalIdeal_pow M fun t => hIM t hx
  apply le_antisymm
  · refine hIM'.trans ?_
    rw [hM, Ideal.span_le]
    rintro y ⟨p, hp, hpI, rfl⟩
    obtain ⟨hq, hqy, hD, hsum⟩ := S.ylead_spec p hp
    have hqI : S.mon (p - yExponent S.isY (S.ylead p)) ∈ I := by rw [← hD]; exact hI _ _ hpI
    have e := congrArg S.mon hsum
    rw [S.mon_add _ _ (S.isAdmissible_yExponent_and_monomial_mem_pow _).1 hq] at e
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hq, hqy, hqI, rfl⟩)
  · rw [Ideal.span_le]
    rintro y ⟨p, _, _, hp, rfl⟩
    exact hp

end HasseMonomialData
end Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

end MonomialProjection
