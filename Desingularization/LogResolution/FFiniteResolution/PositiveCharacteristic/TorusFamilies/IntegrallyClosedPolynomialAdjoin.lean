module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

section WeightedGaussNorm

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
universe u

section
variable {S : Type*} [CommRing S]

structure IsMulUltrametricSeminorm (a : S → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ a x
  zero : a 0 = 0
  one : a 1 = 1
  mul : ∀ x y, a (x * y) = a x * a y
  add : ∀ x y, a (x + y) ≤ max (a x) (a y)

variable {a : S → ℝ}

theorem IsMulUltrametricSeminorm.map_neg (h : IsMulUltrametricSeminorm a) (x : S) : a (-x) = a x := by
  have h1 : a (-1) * a (-1) = 1 := by rw [← h.mul, neg_mul_neg, one_mul, h.one]
  have h2 : a (-1) = 1 := by
    have h0 := h.nonneg (-1)
    nlinarith
  rw [show -x = -1 * x by ring, h.mul, h2, one_mul]

theorem IsMulUltrametricSeminorm.map_sum_le (h : IsMulUltrametricSeminorm a) {β : Type*} (s : Finset β) (l : β → S) {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ j ∈ s, a (l j) ≤ t) : a (∑ j ∈ s, l j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (h.add _ _).trans (max_le ?_ ?_)
    · exact hl j (Finset.mem_insert_self j s)
    · exact ih fun j' hj' => hl j' (Finset.mem_insert_of_mem hj')

theorem IsMulUltrametricSeminorm.map_sum_eq_of_lt (h : IsMulUltrametricSeminorm a) {β : Type*} {s : Finset β} {l : β → S} {k : β} (hk : k ∈ s)
    (hmax : ∀ j ∈ s, j ≠ k → a (l j) < a (l k)) : a (∑ i ∈ s, l i) = a (l k) :=
  IsNonarchimedean.apply_sum_eq_of_lt l h.add h.map_neg hk hmax
end

section
variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] {a : S → ℝ} (r : ι → ℝ)

noncomputable def radiusWeight (d : ι →₀ ℕ) : ℝ := ∏ j, r j ^ d j

theorem radiusWeight_add (d e : ι →₀ ℕ) : radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e := by
  simp [radiusWeight, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

theorem radiusWeight_pos (hr : ∀ j, 0 < r j) (d : ι →₀ ℕ) : 0 < radiusWeight r d :=
  Finset.prod_pos fun j _ => pow_pos (hr j) _

variable (a)
noncomputable def weightedCoeff (p : MvPolynomial ι S) (d : ι →₀ ℕ) : ℝ := a (AddMonoidAlgebra.coeff p d) * radiusWeight r d
noncomputable def weightedGaussNorm (p : MvPolynomial ι S) : ℝ := ⨆ d, weightedCoeff a r p d
variable {a}

variable {r}
theorem weightedCoeff_nonneg (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (d : ι →₀ ℕ) : 0 ≤ weightedCoeff a r p d :=
  mul_nonneg (h.nonneg _) (radiusWeight_pos r hr d).le

theorem weightedCoeff_eq_zero (h : IsMulUltrametricSeminorm a) (p : MvPolynomial ι S) {d : ι →₀ ℕ} (hd : d ∉ p.support) : weightedCoeff a r p d = 0 := by
  rw [MvPolynomial.notMem_support_iff] at hd
  simp [weightedCoeff, hd, h.zero]

theorem exists_forall_weightedCoeff_le (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) :
    ∃ d, ∀ e, weightedCoeff a r p e ≤ weightedCoeff a r p d := by
  rcases p.support.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun e => ?_⟩
    have hn : e ∉ p.support := by rw [he]; exact Finset.notMem_empty e
    rw [weightedCoeff_eq_zero h p hn]
    exact weightedCoeff_nonneg h hr p 0
  · obtain ⟨d, -, hd⟩ := Finset.exists_max_image p.support (weightedCoeff a r p) hne
    refine ⟨d, fun e => ?_⟩
    by_cases he : e ∈ p.support
    · exact hd e he
    · rw [weightedCoeff_eq_zero h p he]
      exact weightedCoeff_nonneg h hr p d

theorem bddAbove_range_weightedCoeff (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : BddAbove (Set.range (weightedCoeff a r p)) := by
  obtain ⟨d, hd⟩ := exists_forall_weightedCoeff_le h hr p
  refine ⟨weightedCoeff a r p d, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact hd e

theorem weightedCoeff_le_weightedGaussNorm (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (d : ι →₀ ℕ) : weightedCoeff a r p d ≤ weightedGaussNorm a r p :=
  le_ciSup (bddAbove_range_weightedCoeff h hr p) d

theorem weightedGaussNorm_le {p : MvPolynomial ι S} {t : ℝ} (hb : ∀ d, weightedCoeff a r p d ≤ t) : weightedGaussNorm a r p ≤ t := ciSup_le hb

theorem exists_weightedGaussNorm_eq_weightedCoeff (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : ∃ d, weightedGaussNorm a r p = weightedCoeff a r p d := by
  obtain ⟨d, hd⟩ := exists_forall_weightedCoeff_le h hr p
  exact ⟨d, le_antisymm (weightedGaussNorm_le hd) (weightedCoeff_le_weightedGaussNorm h hr p d)⟩

theorem weightedGaussNorm_nonneg (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : 0 ≤ weightedGaussNorm a r p :=
  (weightedCoeff_nonneg h hr p 0).trans (weightedCoeff_le_weightedGaussNorm h hr p 0)

theorem weightedGaussNorm_add_le (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p + q) ≤ max (weightedGaussNorm a r p) (weightedGaussNorm a r q) := by
  apply weightedGaussNorm_le
  intro d
  have hw := (radiusWeight_pos r hr d).le
  have e1 := weightedCoeff_le_weightedGaussNorm h hr p d
  have e2 := weightedCoeff_le_weightedGaussNorm h hr q d
  unfold weightedCoeff at *
  rw [MvPolynomial.coeff_add]
  calc a (AddMonoidAlgebra.coeff p d + AddMonoidAlgebra.coeff q d) * radiusWeight r d
      ≤ max (a (AddMonoidAlgebra.coeff p d)) (a (AddMonoidAlgebra.coeff q d)) * radiusWeight r d :=
        mul_le_mul_of_nonneg_right (h.add _ _) hw
    _ = max (a (AddMonoidAlgebra.coeff p d) * radiusWeight r d) (a (AddMonoidAlgebra.coeff q d) * radiusWeight r d) :=
        max_mul_of_nonneg _ _ hw
    _ ≤ _ := max_le_max e1 e2

theorem weightedGaussNorm_C (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (c : S) : weightedGaussNorm a r (MvPolynomial.C c : MvPolynomial ι S) = a c := by
  classical
  apply le_antisymm
  · apply weightedGaussNorm_le
    intro d
    unfold weightedCoeff
    rw [MvPolynomial.coeff_C]
    split_ifs with hd
    · subst hd
      rw [radiusWeight_zero, mul_one]
    · rw [h.zero, zero_mul]
      exact h.nonneg c
  · have hle := weightedCoeff_le_weightedGaussNorm h hr (MvPolynomial.C c : MvPolynomial ι S) 0
    unfold weightedCoeff at hle
    rwa [MvPolynomial.coeff_C, if_pos rfl, radiusWeight_zero, mul_one] at hle

theorem weightedGaussNorm_X (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (j : ι) : weightedGaussNorm a r (MvPolynomial.X j : MvPolynomial ι S) = r j := by
  classical
  have hw : radiusWeight r (Finsupp.single j 1) = r j := by
    unfold radiusWeight
    rw [Finset.prod_eq_single j (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, pow_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), Finsupp.single_eq_same, pow_one]
  apply le_antisymm
  · apply weightedGaussNorm_le
    intro d
    unfold weightedCoeff
    rw [MvPolynomial.coeff_X']
    split_ifs with hd
    · subst hd
      rw [h.one, one_mul, hw]
    · rw [h.zero, zero_mul]
      exact (hr j).le
  · have hle := weightedCoeff_le_weightedGaussNorm h hr (MvPolynomial.X j : MvPolynomial ι S) (Finsupp.single j 1)
    unfold weightedCoeff at hle
    rwa [MvPolynomial.coeff_X', if_pos rfl, h.one, one_mul, hw] at hle
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end WeightedGaussNorm

section WeightedGaussNormMul

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

section
variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] {a : S → ℝ} {r : ι → ℝ}

theorem mul_radiusWeight_add_eq_weightedCoeff_mul (h : IsMulUltrametricSeminorm a) (p q : MvPolynomial ι S) (x y : ι →₀ ℕ) :
    a (AddMonoidAlgebra.coeff p x * AddMonoidAlgebra.coeff q y) * radiusWeight r (x + y) = weightedCoeff a r p x * weightedCoeff a r q y := by
  unfold weightedCoeff; rw [h.mul, radiusWeight_add]; ring

theorem weightedGaussNorm_mul_le (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p * q) ≤ weightedGaussNorm a r p * weightedGaussNorm a r q := by
  classical
  apply weightedGaussNorm_le
  intro d
  have hw := radiusWeight_pos r hr d
  unfold weightedCoeff
  rw [MvPolynomial.coeff_mul]
  have ht : 0 ≤ weightedGaussNorm a r p * weightedGaussNorm a r q / radiusWeight r d :=
    div_nonneg (mul_nonneg (weightedGaussNorm_nonneg h hr p) (weightedGaussNorm_nonneg h hr q)) hw.le
  have hs := h.map_sum_le (Finset.HasAntidiagonal.antidiagonal d)
    (fun x => AddMonoidAlgebra.coeff p x.1 * AddMonoidAlgebra.coeff q x.2) ht
    (fun x hx => by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [le_div_iff₀ hw, ← hx, mul_radiusWeight_add_eq_weightedCoeff_mul h]
      exact mul_le_mul (weightedCoeff_le_weightedGaussNorm h hr p _) (weightedCoeff_le_weightedGaussNorm h hr q _) (weightedCoeff_nonneg h hr q _) (weightedGaussNorm_nonneg h hr p))
  calc _ ≤ weightedGaussNorm a r p * weightedGaussNorm a r q / radiusWeight r d * radiusWeight r d := mul_le_mul_of_nonneg_right hs hw.le
    _ = _ := div_mul_cancel₀ _ hw.ne'

theorem mul_le_weightedGaussNorm_mul (m : MonomialOrder ι) (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S)
    (hp : 0 < weightedGaussNorm a r p) (hq : 0 < weightedGaussNorm a r q) : weightedGaussNorm a r p * weightedGaussNorm a r q ≤ weightedGaussNorm a r (p * q) := by
  classical
  have hmax : ∀ f : MvPolynomial ι S, 0 < weightedGaussNorm a r f → ∃ d₀, weightedCoeff a r f d₀ = weightedGaussNorm a r f ∧
      ∀ d, weightedCoeff a r f d = weightedGaussNorm a r f → m.toSyn d ≤ m.toSyn d₀ := by
    intro f hf
    obtain ⟨d, hd⟩ := exists_weightedGaussNorm_eq_weightedCoeff h hr f
    have hdM : d ∈ f.support.filter (fun d => weightedCoeff a r f d = weightedGaussNorm a r f) := by
      refine Finset.mem_filter.2 ⟨?_, hd.symm⟩
      by_contra hn
      rw [weightedCoeff_eq_zero h f hn] at hd; linarith
    obtain ⟨d₀, hd₀, hmx⟩ := Finset.exists_max_image _ (fun d => m.toSyn d) ⟨d, hdM⟩
    refine ⟨d₀, (Finset.mem_filter.1 hd₀).2, fun e he => hmx e (Finset.mem_filter.2 ⟨?_, he⟩)⟩
    by_contra hn
    rw [weightedCoeff_eq_zero h f hn] at he; linarith
  obtain ⟨a₀, ha₀, ha⟩ := hmax p hp
  obtain ⟨b₀, hb₀, hb⟩ := hmax q hq
  have hw := radiusWeight_pos r hr (a₀ + b₀)
  have key : a (AddMonoidAlgebra.coeff (p * q) (a₀ + b₀)) =
      a (AddMonoidAlgebra.coeff p a₀ * AddMonoidAlgebra.coeff q b₀) := by
    rw [MvPolynomial.coeff_mul]
    refine h.map_sum_eq_of_lt (l := fun x => AddMonoidAlgebra.coeff p x.1 * AddMonoidAlgebra.coeff q x.2)
      (k := (a₀, b₀)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
    intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine lt_of_mul_lt_mul_right ?_ hw.le
    show a (AddMonoidAlgebra.coeff p x.1 * AddMonoidAlgebra.coeff q x.2) * radiusWeight r (a₀ + b₀) <
      a (AddMonoidAlgebra.coeff p a₀ * AddMonoidAlgebra.coeff q b₀) * radiusWeight r (a₀ + b₀)
    have e1 := mul_radiusWeight_add_eq_weightedCoeff_mul (r := r) h p q x.1 x.2
    have e2 := mul_radiusWeight_add_eq_weightedCoeff_mul (r := r) h p q a₀ b₀
    rw [hx] at e1
    rw [e1, e2, ha₀, hb₀]
    have t1 := weightedCoeff_le_weightedGaussNorm h hr p x.1
    have t2 := weightedCoeff_le_weightedGaussNorm h hr q x.2
    have n1 := weightedCoeff_nonneg h hr p x.1
    by_cases c1 : weightedCoeff a r p x.1 = weightedGaussNorm a r p
    · by_cases c2 : weightedCoeff a r q x.2 = weightedGaussNorm a r q
      · exfalso; apply hne
        have s1 := ha x.1 c1
        have s2 := hb x.2 c2
        have hs : m.toSyn x.1 + m.toSyn x.2 = m.toSyn a₀ + m.toSyn b₀ := by
          rw [← map_add, ← map_add, hx]
        have e3 : m.toSyn x.1 = m.toSyn a₀ := by
          by_contra hne'
          have hlt := add_lt_add_of_lt_of_le (lt_of_le_of_ne s1 hne') s2
          rw [hs] at hlt; exact lt_irrefl _ hlt
        have e4 : x.1 = a₀ := m.toSyn.injective e3
        have e5 : x.2 = b₀ := by rw [e4] at hx; exact add_left_cancel hx
        exact Prod.ext e4 e5
      · rw [c1]; exact mul_lt_mul_of_pos_left (lt_of_le_of_ne t2 c2) hp
    · calc weightedCoeff a r p x.1 * weightedCoeff a r q x.2 ≤ weightedCoeff a r p x.1 * weightedGaussNorm a r q :=
            mul_le_mul_of_nonneg_left t2 n1
        _ < weightedGaussNorm a r p * weightedGaussNorm a r q := mul_lt_mul_of_pos_right (lt_of_le_of_ne t1 c1) hq
  calc weightedGaussNorm a r p * weightedGaussNorm a r q = weightedCoeff a r p a₀ * weightedCoeff a r q b₀ := by rw [ha₀, hb₀]
    _ = a (AddMonoidAlgebra.coeff (p * q) (a₀ + b₀)) * radiusWeight r (a₀ + b₀) := by rw [key, mul_radiusWeight_add_eq_weightedCoeff_mul h]
    _ ≤ weightedGaussNorm a r (p * q) := weightedCoeff_le_weightedGaussNorm h hr (p * q) (a₀ + b₀)

theorem weightedGaussNorm_mul (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p * q) = weightedGaussNorm a r p * weightedGaussNorm a r q := by
  apply le_antisymm (weightedGaussNorm_mul_le h hr p q)
  rcases (weightedGaussNorm_nonneg h hr p).eq_or_lt with hp | hp
  · rw [← hp, zero_mul]; exact weightedGaussNorm_nonneg h hr _
  rcases (weightedGaussNorm_nonneg h hr q).eq_or_lt with hq | hq
  · rw [← hq, mul_zero]; exact weightedGaussNorm_nonneg h hr _
  let _ : LinearOrder ι := LinearOrder.lift' (Finite.equivFin ι) (Finite.equivFin ι).injective
  have : WellFoundedGT ι := Finite.to_wellFoundedGT
  exact mul_le_weightedGaussNorm_mul MonomialOrder.lex h hr p q hp hq

theorem weightedGaussNorm_one (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) : weightedGaussNorm a r (1 : MvPolynomial ι S) = 1 := by
  rw [← MvPolynomial.C_1, weightedGaussNorm_C h hr, h.one]

theorem weightedGaussNorm_pow (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (n : ℕ) :
    weightedGaussNorm a r (p ^ n) = weightedGaussNorm a r p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weightedGaussNorm_one h hr]
  | succ n ih => rw [pow_succ, weightedGaussNorm_mul h hr, ih, pow_succ]

theorem weightedGaussNorm_prod (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) {β : Type*} (s : Finset β) (f : β → MvPolynomial ι S) :
    weightedGaussNorm a r (∏ j ∈ s, f j) = ∏ j ∈ s, weightedGaussNorm a r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, weightedGaussNorm_one h hr]
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, weightedGaussNorm_mul h hr, ih]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end WeightedGaussNormMul

section GaussSeminorm

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def toFieldRange (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) : S →+* i.fieldRange where
  toFun x := ⟨x, hS x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aeval_map_inclusion (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (p : MvPolynomial ι S) : MvPolynomial.aeval v (p.map (toFieldRange i S hS)) = MvPolynomial.aeval v p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem algebraicIndependent_of_le_fieldRange (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) : AlgebraicIndependent S v := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have h2 : p.map (toFieldRange i S hS) = 0 := (injective_iff_map_eq_zero _).1
    (algebraicIndependent_iff_injective_aeval.1 hv) _ (by rw [aeval_map_inclusion]; exact hp)
  ext d
  have := congrArg (fun q => ((AddMonoidAlgebra.coeff q d : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_map, toFieldRange] using this

theorem mem_fieldRange_of_mem_map (i : K →ₐ[k] L) (W : Subalgebra k K) : ∀ x ∈ W.map i, x ∈ i.fieldRange := by
  rintro _ ⟨b, -, rfl⟩
  exact ⟨b, rfl⟩

theorem seminormPoint_map_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

variable (i : K →ₐ[k] L) (w : SeminormPoint k K) {ι : Type} [Fintype ι] (v : ι → L) (r : ι → ℝ)

noncomputable def coeffSeminorm (x : w.R.map i) : ℝ := w.v (Function.invFun i (x : L))

theorem mapSeminorm_apply_of_eq (x : w.R.map i) {f : K} (hf : (x : L) = i f) : coeffSeminorm i w x = w.v f := by
  unfold coeffSeminorm
  rw [hf, Function.leftInverse_invFun (f := (i : K → L)) i.toRingHom.injective f]

theorem isMulUltrametricSeminorm_mapSeminorm : IsMulUltrametricSeminorm (coeffSeminorm i w) := by
  have rep : ∀ x : w.R.map i, ∃ f ∈ w.R, (x : L) = i f := fun x => by
    obtain ⟨f, hf, e⟩ := Subalgebra.mem_map.1 x.2
    exact ⟨f, hf, e.symm⟩
  refine ⟨fun x => w.nonneg _, ?_, ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [mapSeminorm_apply_of_eq i w 0 (f := 0) (by simp), seminormPoint_map_zero]
  · rw [mapSeminorm_apply_of_eq i w 1 (f := 1) (by simp), w.one]
  · obtain ⟨f, hf, hx⟩ := rep x
    obtain ⟨g, hg, hy⟩ := rep y
    rw [mapSeminorm_apply_of_eq i w x hx, mapSeminorm_apply_of_eq i w y hy, mapSeminorm_apply_of_eq i w (x * y) (f := f * g) (by push_cast; rw [hx, hy, map_mul]),
      w.mul f hf g hg]
  · obtain ⟨f, hf, hx⟩ := rep x
    obtain ⟨g, hg, hy⟩ := rep y
    rw [mapSeminorm_apply_of_eq i w x hx, mapSeminorm_apply_of_eq i w y hy, mapSeminorm_apply_of_eq i w (x + y) (f := f + g) (by push_cast; rw [hx, hy, map_add])]
    exact w.add f hf g hg

def MemLaurentRing (x : L) : Prop :=
  ∃ M : ℕ, ∃ p : MvPolynomial ι (w.R.map i), x * (∏ a, v a) ^ M = MvPolynomial.aeval v p

open Classical in
noncomputable def gaussSeminorm (x : L) : ℝ :=
  if h : MemLaurentRing i w v x then weightedGaussNorm (coeffSeminorm i w) r (Classical.choose (Classical.choose_spec h)) / (∏ a, r a) ^ (Classical.choose h)
  else 0

theorem aeval_prod_X : MvPolynomial.aeval v (∏ a, MvPolynomial.X a : MvPolynomial ι (w.R.map i)) = ∏ a, v a := by
  rw [map_prod]
  simp

variable {i w v r}

theorem weightedGaussNorm_prod_X (hr : ∀ a, 0 < r a) : weightedGaussNorm (coeffSeminorm i w) r (∏ a, MvPolynomial.X a : MvPolynomial ι (w.R.map i)) = ∏ a, r a := by
  rw [weightedGaussNorm_prod (isMulUltrametricSeminorm_mapSeminorm i w) hr]
  exact Finset.prod_congr rfl fun a _ => weightedGaussNorm_X (isMulUltrametricSeminorm_mapSeminorm i w) hr a

theorem gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval (hv : AlgebraicIndependent i.fieldRange v) (hr : ∀ a, 0 < r a) {x : L} {M : ℕ}
    {p : MvPolynomial ι (w.R.map i)} (h : x * (∏ a, v a) ^ M = MvPolynomial.aeval v p) :
    gaussSeminorm i w v r x = weightedGaussNorm (coeffSeminorm i w) r p / (∏ a, r a) ^ M := by
  have hL : MemLaurentRing i w v x := ⟨M, p, h⟩
  have inj := algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_of_le_fieldRange i _ (mem_fieldRange_of_mem_map i w.R) v hv)
  unfold gaussSeminorm
  rw [dif_pos hL]
  have h0 := Classical.choose_spec (Classical.choose_spec hL)
  set M0 := Classical.choose hL
  set p0 := Classical.choose (Classical.choose_spec hL)
  have hρ : 0 < ∏ a, r a := Finset.prod_pos fun a _ => hr a
  have hA := isMulUltrametricSeminorm_mapSeminorm i w
  have e : p0 * (∏ a, MvPolynomial.X a) ^ M = p * (∏ a, MvPolynomial.X a) ^ M0 := by
    apply inj
    rw [map_mul, map_mul, map_pow, map_pow, aeval_prod_X, ← h0, ← h]
    ring
  have e2 := congrArg (weightedGaussNorm (coeffSeminorm i w) r) e
  rw [weightedGaussNorm_mul hA hr, weightedGaussNorm_mul hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_prod_X hr] at e2
  rw [div_eq_div_iff (pow_pos hρ _).ne' (pow_pos hρ _).ne']
  exact e2

theorem memLaurentRing_mul {x y : L} (hx : MemLaurentRing i w v x) (hy : MemLaurentRing i w v y) : MemLaurentRing i w v (x * y) := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  exact ⟨M + N, p * q, by rw [map_mul, ← hp, ← hq]; ring⟩

theorem add_mem {x y : L} (hx : MemLaurentRing i w v x) (hy : MemLaurentRing i w v y) : MemLaurentRing i w v (x + y) := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  exact ⟨M + N, p * (∏ a, MvPolynomial.X a) ^ N + q * (∏ a, MvPolynomial.X a) ^ M, by
    rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_prod_X, ← hp, ← hq]; ring⟩

theorem memLaurentRing_apply_of_mem_support {f : K} (hf : f ∈ w.R) : MemLaurentRing i w v (i f) :=
  ⟨0, MvPolynomial.C ⟨i f, (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)⟩, by simp⟩

theorem memLaurentRing_var (a : ι) : MemLaurentRing i w v (v a) := ⟨0, MvPolynomial.X a, by simp⟩

theorem memLaurentRing_var_inv (hv0 : ∀ a, v a ≠ 0) (a : ι) : MemLaurentRing i w v (v a)⁻¹ := by
  classical
  refine ⟨1, ∏ b ∈ Finset.univ.erase a, MvPolynomial.X b, ?_⟩
  rw [map_prod, pow_one, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), ← mul_assoc,
    inv_mul_cancel₀ (hv0 a), one_mul]
  simp

def laurentSubalgebra : Subalgebra k L where
  carrier := {x | MemLaurentRing i w v x}
  mul_mem' := memLaurentRing_mul
  add_mem' := add_mem
  algebraMap_mem' c := by
    show MemLaurentRing i w v (algebraMap k L c)
    rw [← i.commutes c]
    exact memLaurentRing_apply_of_mem_support (Subalgebra.algebraMap_mem _ c)

section
variable (hv : AlgebraicIndependent i.fieldRange v) (hr : ∀ a, 0 < r a)
include hv hr

theorem gaussSeminorm_aeval (p : MvPolynomial ι (w.R.map i)) : gaussSeminorm i w v r (MvPolynomial.aeval v p) = weightedGaussNorm (coeffSeminorm i w) r p := by
  rw [gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr (M := 0) (p := p) (by simp)]
  simp

theorem gaussSeminorm_mul {x y : L} (hx : MemLaurentRing i w v x) (hy : MemLaurentRing i w v y) : gaussSeminorm i w v r (x * y) = gaussSeminorm i w v r x * gaussSeminorm i w v r y := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  rw [gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr hp, gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr hq, gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr (M := M + N) (p := p * q) (by rw [map_mul, ← hp, ← hq]; ring),
    weightedGaussNorm_mul (isMulUltrametricSeminorm_mapSeminorm i w) hr, pow_add, mul_div_mul_comm]

theorem gaussSeminorm_add_le_max {x y : L} (hx : MemLaurentRing i w v x) (hy : MemLaurentRing i w v y) : gaussSeminorm i w v r (x + y) ≤ max (gaussSeminorm i w v r x) (gaussSeminorm i w v r y) := by
  obtain ⟨M, p, hp⟩ := hx
  obtain ⟨N, q, hq⟩ := hy
  have hA := isMulUltrametricSeminorm_mapSeminorm i w
  have hρ : 0 < ∏ a, r a := Finset.prod_pos fun a _ => hr a
  rw [gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr hp, gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr hq, gaussSeminorm_eq_div_of_mul_prod_pow_eq_aeval hv hr (M := M + N)
    (p := p * (∏ a, MvPolynomial.X a) ^ N + q * (∏ a, MvPolynomial.X a) ^ M)
    (by rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_prod_X, ← hp, ← hq]; ring)]
  rw [div_le_iff₀ (pow_pos hρ _)]
  calc _ ≤ max (weightedGaussNorm (coeffSeminorm i w) r (p * (∏ a, MvPolynomial.X a) ^ N)) (weightedGaussNorm (coeffSeminorm i w) r (q * (∏ a, MvPolynomial.X a) ^ M)) :=
        weightedGaussNorm_add_le hA hr _ _
    _ = _ := by
      rw [weightedGaussNorm_mul hA hr, weightedGaussNorm_mul hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_pow hA hr, weightedGaussNorm_prod_X hr, max_mul_of_nonneg _ _ (pow_pos hρ _).le]
      have h1 : (∏ a, r a) ^ M ≠ 0 := (pow_pos hρ _).ne'
      have h2 : (∏ a, r a) ^ N ≠ 0 := (pow_pos hρ _).ne'
      rw [pow_add]
      congr 1
      · field_simp
      · rw [mul_comm ((∏ a, r a) ^ M)]
        field_simp

theorem gaussSeminorm_nonneg (x : L) : 0 ≤ gaussSeminorm i w v r x := by
  have hρ : 0 < ∏ a, r a := Finset.prod_pos fun a _ => hr a
  unfold gaussSeminorm
  split_ifs
  · exact div_nonneg (weightedGaussNorm_nonneg (isMulUltrametricSeminorm_mapSeminorm i w) hr _) (pow_pos hρ _).le
  · exact le_refl _

theorem gaussSeminorm_const (c : w.R.map i) : gaussSeminorm i w v r c = coeffSeminorm i w c := by
  have := gaussSeminorm_aeval hv hr (MvPolynomial.C c)
  rwa [MvPolynomial.aeval_C, weightedGaussNorm_C (isMulUltrametricSeminorm_mapSeminorm i w) hr] at this

theorem gaussSeminorm_apply_of_mem_support {f : K} (hf : f ∈ w.R) : gaussSeminorm i w v r (i f) = w.v f :=
  (gaussSeminorm_const hv hr ⟨i f, Subalgebra.mem_map.2 ⟨f, hf, rfl⟩⟩).trans (mapSeminorm_apply_of_eq i w _ rfl)

theorem gaussSeminorm_zero : gaussSeminorm i w v r 0 = 0 := by
  have := gaussSeminorm_apply_of_mem_support hv hr (w := w) (zero_mem _)
  rwa [map_zero, seminormPoint_map_zero] at this

theorem gaussSeminorm_one : gaussSeminorm i w v r 1 = 1 := by
  have := gaussSeminorm_apply_of_mem_support hv hr (w := w) (one_mem _)
  rwa [map_one, w.one] at this

theorem gaussSeminorm_var (a : ι) : gaussSeminorm i w v r (v a) = r a := by
  have := gaussSeminorm_aeval hv hr (w := w) (MvPolynomial.X a)
  rwa [MvPolynomial.aeval_X, weightedGaussNorm_X (isMulUltrametricSeminorm_mapSeminorm i w) hr] at this
end
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end GaussSeminorm

section SeminormPoint

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {S : Type*} [CommRing S] {a : S → ℝ}
theorem IsMulUltrametricSeminorm.map_pow (h : IsMulUltrametricSeminorm a) (x : S) (n : ℕ) : a (x ^ n) = a x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ n ih => rw [pow_succ, h.mul, ih, pow_succ]
end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem seminormPoint_isMulUltrametricSeminorm (η : SeminormPoint k L) : IsMulUltrametricSeminorm (fun y : η.R => η.v y) :=
  ⟨fun y => η.nonneg _, seminormPoint_map_zero η, η.one, fun y z => η.mul _ y.2 _ z.2, fun y z => η.add _ y.2 _ z.2⟩

theorem toFun_le_one_of_isIntegral (η : SeminormPoint k L) {D : Subalgebra k L} (hD : D ≤ η.R) (h1 : ∀ y ∈ D, η.v y ≤ 1) {x : L} (hx : x ∈ η.R)
    (hint : IsIntegral D x) : η.v x ≤ 1 := by
  obtain ⟨p, hmon, hp⟩ := hint
  have hA := seminormPoint_isMulUltrametricSeminorm η
  set n := p.natDegree
  have hsum := hmon.as_sum
  have heq : x ^ n + ∑ j ∈ Finset.range n, ((p.coeff j : D) : L) * x ^ j = 0 := by
    have : Polynomial.aeval x p = 0 := by rw [Polynomial.aeval_def]; exact hp
    rw [hsum] at this
    simpa [map_add, map_sum, Polynomial.aeval_X, Polynomial.aeval_C] using this
  let y : η.R := ⟨x, hx⟩
  let c : ℕ → η.R := fun j => ⟨(p.coeff j : L), hD (p.coeff j).2⟩
  have heqT : y ^ n + ∑ j ∈ Finset.range n, c j * y ^ j = 0 := by
    apply Subtype.ext
    simpa [y, c] using heq
  by_contra hlt
  push Not at hlt
  have hy : 1 < (fun z : η.R => η.v z) y := hlt
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, pow_zero, Finset.sum_range_zero, add_zero] at heqT
    exact one_ne_zero heqT
  have hyn : y ^ n = -(∑ j ∈ Finset.range n, c j * y ^ j) := eq_neg_of_add_eq_zero_left heqT
  have hb : (fun z : η.R => η.v z) (∑ j ∈ Finset.range n, c j * y ^ j) ≤ η.v x ^ (n - 1) := by
    apply hA.map_sum_le _ _ (pow_nonneg (η.nonneg x) _)
    intro j hj
    rw [Finset.mem_range] at hj
    show η.v ((c j * y ^ j : η.R) : L) ≤ _
    have e1 := hA.mul (c j) (y ^ j)
    have e2 := hA.map_pow y j
    rw [e1, e2]
    have hc : η.v (c j : L) ≤ 1 := h1 _ (p.coeff j).2
    calc η.v (c j : L) * η.v (y : L) ^ j ≤ 1 * η.v x ^ j :=
          mul_le_mul hc (le_refl _) (pow_nonneg (η.nonneg _) _) zero_le_one
      _ ≤ η.v x ^ (n - 1) := by rw [one_mul]; exact pow_le_pow_right₀ hlt.le (by omega)
  have e3 := hA.map_pow y n
  rw [hyn, hA.map_neg] at e3
  have hb' : η.v ((∑ j ∈ Finset.range n, c j * y ^ j : η.R) : L) ≤ η.v x ^ (n - 1) := hb
  rw [e3] at hb'
  have : η.v x ^ (n - 1) < η.v x ^ n := pow_lt_pow_right₀ hlt (by omega)
  have e4 : η.v (y : L) = η.v x := rfl
  rw [e4] at hb'
  linarith
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end SeminormPoint

section IntegrallyClosedPolynomialAdjoin

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem apply_mem_map_iff (i : K →ₐ[k] L) (R : Subalgebra k K) (f : K) : i f ∈ R.map i ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] L) (R : Subalgebra k K) (f : K) : IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [apply_mem_map_iff, ← map_inv₀, apply_mem_map_iff, map_ne_zero]

theorem le_normalization (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

def ringEquivOfMemIff {S T : Type*} [SetLike S L] [SubringClass S L] [SetLike T L] [SubringClass T L] (P : S) (Q : T)
    (h : ∀ x, x ∈ P ↔ x ∈ Q) : P ≃+* Q where
  toFun x := ⟨x, (h x).1 x.2⟩
  invFun x := ⟨x, (h x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (e : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin e) A) := by
  induction e with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ e ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A e).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (ι : Type) [Fintype ι] :
    IsIntegrallyClosed (MvPolynomial ι A) := by
  haveI := isIntegrallyClosed_mvPolynomial_fin A (Fintype.card ι)
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv A (Fintype.equivFin ι)).symm.toRingEquiv

theorem mem_adjoin_iff_mem_sup (R : Subalgebra k L) {ι : Type} (a : ι → L) (x : L) :
    x ∈ Algebra.adjoin R (Set.range a) ↔ x ∈ R ⊔ Algebra.adjoin k (Set.range a) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact (le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin hx)
    | algebraMap r => exact (le_sup_left : R ≤ _) r.2
    | add x y _ _ hx hy => exact AddMemClass.add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hx
    refine (sup_le (fun y hy => ?_) ?_ : R ⊔ Algebra.adjoin k (Set.range a) ≤
      (Algebra.adjoin R (Set.range a)).restrictScalars k) hx
    · exact Subalgebra.algebraMap_mem _ (⟨y, hy⟩ : R)
    · refine Algebra.adjoin_le fun y hy => ?_
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (R := R) hy

theorem isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (S : Subalgebra k L) [IsIntegrallyClosed S] {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent S v) : IsIntegrallyClosed (S ⊔ Algebra.adjoin k (Set.range v) : Subalgebra k L) := by
  haveI := isIntegrallyClosed_mvPolynomial S ι
  haveI : IsIntegrallyClosed (Algebra.adjoin S (Set.range v)) :=
    IsIntegrallyClosed.of_equiv hv.aevalEquiv.toRingEquiv
  exact IsIntegrallyClosed.of_equiv (ringEquivOfMemIff _ _ (mem_adjoin_iff_mem_sup S v))

theorem isIntegrallyClosed_localizationAway (hB : SubalgebraSpecProperties k) (D : Subalgebra k L) [IsIntegrallyClosed D] {m : L} (hm : m ∈ D) (hm0 : m ≠ 0) :
    IsIntegrallyClosed (localizationAway D m) := by
  have hle : D ≤ localizationAway D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra D (localizationAway D m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let M : Submonoid D := Submonoid.powers ⟨m, hm⟩
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (fun h => hm0 (congrArg Subtype.val h)))
  have hinv : m⁻¹ ∈ localizationAway D m := Algebra.subset_adjoin (Or.inr rfl)
  haveI : _root_.IsLocalization M (localizationAway D m) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨(m⁻¹) ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
      show (((y : D) : L)) * (m⁻¹) ^ n = 1
      rw [← hn]
      simp [hm0]
    · obtain ⟨n, hn⟩ := (hB.mem_away hm hm0).1 z.2
      refine ⟨(⟨m ^ n * z, hn⟩, ⟨⟨m, hm⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : L) * (((⟨m, hm⟩ : D) ^ n : D) : L) = m ^ n * z
      simp [mul_comm]
    · have : (x : L) = y := congrArg (fun t : localizationAway D m => (t : L)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAway D m) M hM

theorem mem_of_isIntegral_of_isIntegrallyClosed (A : Subalgebra k L) [IsIntegrallyClosed A]
    (hfrac : ∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) : ∀ x : L, IsIntegral A x → x ∈ A := by
  haveI : IsFractionRing A L := IsFractionRing.of_field A L fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hz⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).1 hx
  exact y.2

theorem normalization_eq_of_forall_isIntegral (A : Subalgebra k L) (h : ∀ x : L, IsIntegral A x → x ∈ A) : GlobalPresentations.normalization A = A :=
  le_antisymm (Algebra.adjoin_le fun x hx => h x hx) (le_normalization A)

theorem var_mem_sup_adjoin (S : Subalgebra k L) {ι : Type} (v : ι → L) (a : ι) :
    v a ∈ S ⊔ Algebra.adjoin k (Set.range v) :=
  (le_sup_right : Algebra.adjoin k (Set.range v) ≤ S ⊔ Algebra.adjoin k (Set.range v))
    (Algebra.subset_adjoin ⟨a, rfl⟩)

theorem exists_eq_div_of_adjoin_eq_top (i : K →ₐ[k] L) (R : Subalgebra k K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → L)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (z : L) :
    ∃ a ∈ (R.map i ⊔ Algebra.adjoin k (Set.range v)), ∃ b ∈ (R.map i ⊔ Algebra.adjoin k (Set.range v)),
      b ≠ 0 ∧ z = a / b := by
  obtain ⟨D, hD⟩ : ∃ D, D = R.map i ⊔ Algebra.adjoin k (Set.range v) := ⟨_, rfl⟩
  rw [← hD]
  let F : Subfield L := Subfield.closure (D : Set L)
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map i, y ∈ D := fun y hy => by
    rw [hD]
    exact (le_sup_left : R.map i ≤ _) hy
  have hk : ∀ c : k, algebraMap k L c ∈ F := fun c => hDF _ (Subalgebra.algebraMap_mem D c)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ((apply_mem_map_iff i R a).2 ha))) (hDF _ (hSD _ ((apply_mem_map_iff i R b).2 hb)))
    · exact hDF _ (by rw [hD]; exact var_mem_sup_adjoin (R.map i) v a)
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set L) ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem mul_coeff_eq_of_mul_aeval_eq (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) (x : L) (hx : x ∈ i.fieldRange) (P Q : MvPolynomial ι S)
    (h : x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q) (d : ι →₀ ℕ) :
    x * ((AddMonoidAlgebra.coeff P d : S) : L) = ((AddMonoidAlgebra.coeff Q d : S) : L) := by
  have h2 := (algebraicIndependent_iff_injective_aeval.1 hv)
    (a₁ := MvPolynomial.C ⟨x, hx⟩ * P.map (toFieldRange i S hS)) (a₂ := Q.map (toFieldRange i S hS))
    (by rw [map_mul, MvPolynomial.aeval_C, aeval_map_inclusion, aeval_map_inclusion]; exact h)
  have := congrArg (fun q => ((AddMonoidAlgebra.coeff q d : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, toFieldRange] using this

theorem aeval_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R' : Subalgebra k L} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (S : Subalgebra k L) {ι : Type}
    (v : ι → L) (hv : ∀ a, v a ∈ R') (P : MvPolynomial ι S) (hP : ∀ d, ((AddMonoidAlgebra.coeff P d : S) : L) ∈ nonUnitsIn R') :
    MvPolynomial.aeval v P ∈ nonUnitsIn R' := by
  rw [← hB.nonU_add hl, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  unfold spanIn
  rw [SetLike.mem_coe]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hp : (∏ j ∈ d.support, v j ^ d j) ∈ R' := prod_mem fun j _ => pow_mem (hv j) _
  have := Submodule.smul_mem (Submodule.span R' (nonUnitsIn R')) (⟨_, hp⟩ : R') (Submodule.subset_span (hP d))
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  exact this

theorem idealSheaf_apply_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π)
    {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => AddMemClass.add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists

end IntegrallyClosedPolynomialAdjoin
