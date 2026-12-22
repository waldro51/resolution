module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Lattice

@[expose] public section

section GaussNorm

namespace Desingularization.NonarchimedeanAnalysis.DiscSeminorms
open Polynomial

variable {R : Type*} [CommRing R] (v : R → ℝ) (r : ℝ)

structure IsMulUltrametricSeminorm : Prop where
  zero : v 0 = 0
  nonneg : ∀ a, 0 ≤ v a
  mul : ∀ a b, v (a * b) = v a * v b
  na : ∀ a b, v (a + b) ≤ max (v a) (v b)
  neg : ∀ a, v (-a) = v a

noncomputable def gaussNorm (f : R[X]) : ℝ :=
  (Finset.range (f.natDegree + 1)).sup' Finset.nonempty_range_add_one
    (fun i => v (f.coeff i) * r ^ i)

variable {v r}

theorem apply_sum_le_of_forall_le (hv : IsMulUltrametricSeminorm v) {ι : Type*} (s : Finset ι) (l : ι → R) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, v (l i) ≤ M) : v (∑ i ∈ s, l i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.zero, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv.na _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem coeff_mul_pow_nonneg (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) : 0 ≤ v (f.coeff i) * r ^ i :=
  mul_nonneg (hv.nonneg _) (pow_nonneg hr _)

theorem gaussNorm_nonneg (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) : 0 ≤ gaussNorm v r f :=
  (coeff_mul_pow_nonneg hv hr f 0).trans (Finset.le_sup' (fun i => v (f.coeff i) * r ^ i) (by simp))

theorem le_gaussNorm (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) : v (f.coeff i) * r ^ i ≤ gaussNorm v r f := by
  by_cases hi : i ≤ f.natDegree
  · exact Finset.le_sup' (fun i => v (f.coeff i) * r ^ i) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), hv.zero, zero_mul]; exact gaussNorm_nonneg hv hr f

theorem gaussNorm_le {f : R[X]} {M : ℝ} (h : ∀ i, v (f.coeff i) * r ^ i ≤ M) : gaussNorm v r f ≤ M :=
  Finset.sup'_le _ _ fun i _ => h i

theorem exists_gaussNorm_eq (f : R[X]) : ∃ i, gaussNorm v r f = v (f.coeff i) * r ^ i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := f.natDegree))
    (fun i => v (f.coeff i) * r ^ i)
  exact ⟨i, hi⟩

theorem exists_least_index_gaussNorm_eq (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) :
    ∃ i, gaussNorm v r f = v (f.coeff i) * r ^ i ∧ ∀ j < i, v (f.coeff j) * r ^ j < gaussNorm v r f := by
  classical
  have h : ∃ i, gaussNorm v r f = v (f.coeff i) * r ^ i := exists_gaussNorm_eq f
  refine ⟨Nat.find h, Nat.find_spec h, fun j hj => ?_⟩
  exact lt_of_le_of_ne (le_gaussNorm hv hr f j) fun e => Nat.find_min h hj e.symm

theorem gaussNorm_add_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r (f + g) ≤ max (gaussNorm v r f) (gaussNorm v r g) := by
  refine gaussNorm_le fun i => ?_
  rw [coeff_add]
  calc v (f.coeff i + g.coeff i) * r ^ i ≤ max (v (f.coeff i)) (v (g.coeff i)) * r ^ i :=
        mul_le_mul_of_nonneg_right (hv.na _ _) (pow_nonneg hr _)
    _ = max (v (f.coeff i) * r ^ i) (v (g.coeff i) * r ^ i) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr _)
    _ ≤ _ := max_le_max (le_gaussNorm hv hr f i) (le_gaussNorm hv hr g i)

theorem gaussNorm_mul_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r (f * g) ≤ gaussNorm v r f * gaussNorm v r g := by
  refine gaussNorm_le fun k => ?_
  rw [coeff_mul]
  have hM := mul_nonneg (gaussNorm_nonneg hv hr f) (gaussNorm_nonneg hv hr g)
  by_cases hr0 : r ^ k = 0
  · rw [hr0, mul_zero]; exact hM
  have hk : 0 < r ^ k := lt_of_le_of_ne (pow_nonneg hr _) (Ne.symm hr0)
  rw [← le_div_iff₀ hk]
  refine apply_sum_le_of_forall_le hv _ _ (div_nonneg hM hk.le) fun x hx => ?_
  rw [le_div_iff₀ hk, hv.mul, ← (Finset.HasAntidiagonal.mem_antidiagonal.mp hx), pow_add]
  calc v (f.coeff x.1) * v (g.coeff x.2) * (r ^ x.1 * r ^ x.2)
      = (v (f.coeff x.1) * r ^ x.1) * (v (g.coeff x.2) * r ^ x.2) := by ring
    _ ≤ gaussNorm v r f * gaussNorm v r g :=
        mul_le_mul (le_gaussNorm hv hr f _) (le_gaussNorm hv hr g _) (coeff_mul_pow_nonneg hv hr g _) (gaussNorm_nonneg hv hr f)

theorem le_gaussNorm_mul (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r f * gaussNorm v r g ≤ gaussNorm v r (f * g) := by
  obtain ⟨i, hi, hli⟩ := exists_least_index_gaussNorm_eq hv hr f
  obtain ⟨j, hj, hlj⟩ := exists_least_index_gaussNorm_eq hv hr g
  rcases (gaussNorm_nonneg hv hr f).eq_or_lt with hf0 | hfp
  · rw [← hf0, zero_mul]; exact gaussNorm_nonneg hv hr _
  rcases (gaussNorm_nonneg hv hr g).eq_or_lt with hg0 | hgp
  · rw [← hg0, mul_zero]; exact gaussNorm_nonneg hv hr _
  refine le_trans (le_of_eq ?_) (le_gaussNorm hv hr (f * g) (i + j))
  rw [coeff_mul, IsNonarchimedean.apply_sum_eq_of_lt (k := (i, j)) _ hv.na hv.neg
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl), hi, hj, hv.mul, pow_add]
  · ring
  intro x hx hne
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : (v (f.coeff x.1) * r ^ x.1) * (v (g.coeff x.2) * r ^ x.2) < gaussNorm v r f * gaussNorm v r g := by
    rcases lt_or_ge x.1 i with h1 | h1
    · have := hli _ h1
      nlinarith [coeff_mul_pow_nonneg hv hr f x.1, le_gaussNorm hv hr g x.2, coeff_mul_pow_nonneg hv hr g x.2]
    · have h2 : x.2 < j := by
        rcases lt_or_eq_of_le h1 with h1 | h1
        · omega
        · exfalso; apply hne; ext <;> simp <;> omega
      have := hlj _ h2
      nlinarith [coeff_mul_pow_nonneg hv hr g x.2, le_gaussNorm hv hr f x.1, coeff_mul_pow_nonneg hv hr f x.1]
  rw [hi, hj] at key
  rw [hv.mul, hv.mul]
  have e1 : (v (f.coeff x.1) * r ^ x.1) * (v (g.coeff x.2) * r ^ x.2) =
      (v (f.coeff x.1) * v (g.coeff x.2)) * r ^ (i + j) := by rw [← hs, pow_add]; ring
  have e2 : (v (f.coeff i) * r ^ i) * (v (g.coeff j) * r ^ j) =
      (v (f.coeff i) * v (g.coeff j)) * r ^ (i + j) := by rw [pow_add]; ring
  rw [e1, e2] at key
  exact lt_of_mul_lt_mul_right key (pow_nonneg hr _)

theorem gaussNorm_mul (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g :=
  le_antisymm (gaussNorm_mul_le hv hr f g) (le_gaussNorm_mul hv hr f g)

end Desingularization.NonarchimedeanAnalysis.DiscSeminorms

end GaussNorm

section SeminormOfRadius

namespace Desingularization.NonarchimedeanAnalysis.DiscSeminorms
open Polynomial

section
variable {R : Type*} [CommRing R]

noncomputable def taylorExpansion (f : R[X]) : R[X][X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (hasseDeriv i f)

theorem coeff_taylorExpansion (f : R[X]) (k : ℕ) : (taylorExpansion f).coeff k = hasseDeriv k f := by
  rw [taylorExpansion, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hasseDeriv_eq_zero_of_lt_natDegree]; simp at h; omega

theorem taylorExpansion_mul (f g : R[X]) : taylorExpansion (f * g) = taylorExpansion f * taylorExpansion g := by
  apply Polynomial.ext; intro k
  rw [coeff_taylorExpansion, coeff_mul, hasseDeriv_mul]
  simp only [coeff_taylorExpansion]

theorem taylorExpansion_add (f g : R[X]) : taylorExpansion (f + g) = taylorExpansion f + taylorExpansion g := by
  apply Polynomial.ext; intro k; simp [coeff_taylorExpansion, coeff_add]

end

section
variable {R S : Type*} [CommRing R] [CommRing S] (ι : R[X] →+* S) (v : S → ℝ) (r : ℝ)

noncomputable def seminormOfRadius (f : R[X]) : ℝ := gaussNorm (fun h => v (ι h)) r (taylorExpansion f)

variable {ι v r}

theorem IsMulUltrametricSeminorm.comp (hv : IsMulUltrametricSeminorm v) : IsMulUltrametricSeminorm (fun h : R[X] => v (ι h)) where
  zero := by simp [hv.zero]
  nonneg _ := hv.nonneg _
  mul a b := by simp [hv.mul]
  na a b := by simpa using hv.na _ _
  neg a := by simp [hv.neg]

theorem seminormOfRadius_mul (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) : seminormOfRadius ι v r (f * g) = seminormOfRadius ι v r f * seminormOfRadius ι v r g := by
  simp only [seminormOfRadius, taylorExpansion_mul]; exact gaussNorm_mul hv.comp hr _ _

theorem seminormOfRadius_add_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    seminormOfRadius ι v r (f + g) ≤ max (seminormOfRadius ι v r f) (seminormOfRadius ι v r g) := by
  simp only [seminormOfRadius, taylorExpansion_add]; exact gaussNorm_add_le hv.comp hr _ _

theorem hasseDeriv_mul_pow_le_seminormOfRadius (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) :
    v (ι (hasseDeriv i f)) * r ^ i ≤ seminormOfRadius ι v r f := by
  have := le_gaussNorm (v := fun h => v (ι h)) (IsMulUltrametricSeminorm.comp (ι := ι) hv) hr (taylorExpansion f) i; rwa [coeff_taylorExpansion] at this

theorem seminormOfRadius_le (f : R[X]) {M : ℝ} (h : ∀ i, v (ι (hasseDeriv i f)) * r ^ i ≤ M) : seminormOfRadius ι v r f ≤ M :=
  gaussNorm_le fun i => by rw [coeff_taylorExpansion]; exact h i

theorem seminormOfRadius_zero (hv : IsMulUltrametricSeminorm v) (f : R[X]) : seminormOfRadius ι v 0 f = v (ι f) := by
  apply le_antisymm
  · refine seminormOfRadius_le f fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hasseDeriv_zero']
    · rw [zero_pow (by omega), mul_zero]; exact hv.nonneg _
  · simpa [hasseDeriv_zero'] using hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv le_rfl f 0

theorem seminormOfRadius_C (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (b : R) : seminormOfRadius ι v r (C b) = v (ι (C b)) := by
  apply le_antisymm
  · refine seminormOfRadius_le _ fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hasseDeriv_zero']
    · rw [hasseDeriv_C i b hi, map_zero, hv.zero, zero_mul]; exact hv.nonneg _
  · simpa [hasseDeriv_zero'] using hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv hr (C b) 0

theorem seminormOfRadius_X_sub_C (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (c : R) :
    seminormOfRadius ι v r (X - C c) = max (v (ι (X - C c))) r := by
  have h1 : hasseDeriv 1 (X - C c : R[X]) = 1 := by
    rw [hasseDeriv_one', derivative_sub, derivative_X, derivative_C, sub_zero]
  apply le_antisymm
  · refine seminormOfRadius_le _ fun i => ?_
    rcases i with _ | _ | i
    · simp [hasseDeriv_zero']
    · rw [h1, map_one, hv1]; simp
    · rw [map_sub, hasseDeriv_X _ (by omega), hasseDeriv_C _ c (by omega), sub_zero, map_zero,
        hv.zero, zero_mul]
      exact le_max_of_le_right hr
  · refine max_le ?_ ?_
    · have := hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv hr (X - C c) 0; rwa [hasseDeriv_zero', pow_zero, mul_one] at this
    · have := hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv hr (X - C c) 1; rwa [h1, map_one, hv1, pow_one, one_mul] at this

theorem seminormOfRadius_sum_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) {κ : Type*} (s : Finset κ) (h : κ → R[X]) {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ i ∈ s, seminormOfRadius ι v r (h i) ≤ M) : seminormOfRadius ι v r (∑ i ∈ s, h i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact seminormOfRadius_le _ fun i => by simp [hv.zero, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (seminormOfRadius_add_le hv hr _ _).trans (max_le (hh a (by simp)) (ih fun i hi => hh i (by simp [hi])))

theorem seminormOfRadius_pow (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (f : R[X]) (n : ℕ) : seminormOfRadius ι v r (f ^ n) = seminormOfRadius ι v r f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, seminormOfRadius_C hv hr, map_one, map_one, hv1]
  | succ n ih => rw [pow_succ, seminormOfRadius_mul hv hr, ih, pow_succ]

end
end Desingularization.NonarchimedeanAnalysis.DiscSeminorms

end SeminormOfRadius

section SeminormOfRadiusContinuous

namespace Desingularization.NonarchimedeanAnalysis.DiscSeminorms
open Polynomial

theorem hasseDeriv_map_eq_map_hasseDeriv {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (i : ℕ)
    (h : R[X]) : hasseDeriv i (h.map φ) = (hasseDeriv i h).map φ := by
  ext n; simp [hasseDeriv_coeff, coeff_map]

section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem C_eval_eq_sum_hasseDeriv_mul_pow (h : R[X]) (c : R) :
    (C (h.eval c) : R[X]) = ∑ i ∈ (taylor (X : R[X]) (h.map C)).support,
      hasseDeriv i h * (C c - X) ^ i := by
  have e := sum_taylor_eq (h.map (C : R →+* R[X])) X
  have e2 := congrArg (eval (C c)) e
  rw [eval_map, eval₂_at_apply] at e2
  rw [← e2, Polynomial.sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_coeff, hasseDeriv_map_eq_map_hasseDeriv, eval_map, eval₂_C_X]
  simp

variable {ι : R[X] →+* S} {v : S → ℝ} {r : ℝ}

theorem IsMulUltrametricSeminorm.map_pow {T : Type*} [CommRing T] {w : T → ℝ} (hw : IsMulUltrametricSeminorm w) (hw1 : w 1 = 1) (a : T) (n : ℕ) :
    w (a ^ n) = w a ^ n := by
  induction n with
  | zero => simp [hw1]
  | succ n ih => rw [pow_succ, hw.mul, ih, pow_succ]

theorem exists_eval_le_hasseDeriv_mul_pow (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (h : R[X]) (c : R) :
    ∃ j, v (ι (C (h.eval c))) ≤ v (ι (hasseDeriv j h)) * v (ι (X - C c)) ^ j := by
  rw [C_eval_eq_sum_hasseDeriv_mul_pow h c, map_sum]
  rcases (taylor (X : R[X]) (h.map C)).support.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, hv.zero]
    exact ⟨0, mul_nonneg (hv.nonneg _) (pow_nonneg (hv.nonneg _) _)⟩
  obtain ⟨j, -, hj⟩ := IsNonarchimedean.finset_image_add_of_nonempty (f := v)
    (fun i => ι (hasseDeriv i h * (C c - X) ^ i)) hv.na hne
  refine ⟨j, hj.trans (le_of_eq ?_)⟩
  rw [map_mul, hv.mul, map_pow, hv.map_pow hv1, ← neg_sub, map_neg, hv.neg]

theorem apply_natCast_le_one (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (n : ℕ) : v (n : S) ≤ 1 := by
  induction n with
  | zero => simp [hv.zero]
  | succ n ih => push_cast; exact (hv.na _ _).trans (max_le ih hv1.le)

theorem apply_nsmul_le (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (n : ℕ) (z : S) : v (n • z) ≤ v z := by
  rw [nsmul_eq_mul, hv.mul]
  exact mul_le_of_le_one_left (hv.nonneg _) (apply_natCast_le_one hv hv1 n)

theorem IsMulUltrametricSeminorm.comp_C (hv : IsMulUltrametricSeminorm v) : IsMulUltrametricSeminorm (fun b : R => v (ι (C b))) where
  zero := by simp [hv.zero]
  nonneg _ := hv.nonneg _
  mul a b := by simp [hv.mul]
  na a b := by simpa using hv.na _ _
  neg a := by simp [hv.neg]

theorem seminormOfRadius_eq_gaussNorm_taylor (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (c : R) (hc : v (ι (X - C c)) ≤ r)
    (f : R[X]) : seminormOfRadius ι v r f = gaussNorm (fun b => v (ι (C b))) r (taylor c f) := by
  have hw := IsMulUltrametricSeminorm.comp_C (ι := ι) hv
  apply le_antisymm
  · conv_lhs => rw [← sum_taylor_eq f c, Polynomial.sum]
    refine seminormOfRadius_sum_le hv hr _ _ (gaussNorm_nonneg hw hr _) fun i _ => ?_
    rw [seminormOfRadius_mul hv hr, seminormOfRadius_pow hv hv1 hr, seminormOfRadius_C hv hr, seminormOfRadius_X_sub_C hv hv1 hr, max_eq_right hc]
    exact le_gaussNorm hw hr _ i
  · refine gaussNorm_le fun i => ?_
    rw [taylor_coeff]
    obtain ⟨j, hj⟩ := exists_eval_le_hasseDeriv_mul_pow (ι := ι) hv hv1 (hasseDeriv i f) c
    have hcomp : hasseDeriv j (hasseDeriv i f) = (j + i).choose j • hasseDeriv (j + i) f := by
      have := congrArg (fun L => L f) (hasseDeriv_comp (R := R) j i)
      simpa using this
    rw [hcomp, map_nsmul] at hj
    have h1 := hj.trans (mul_le_mul_of_nonneg_right (apply_nsmul_le hv hv1 _ _)
      (pow_nonneg (hv.nonneg _) _))
    calc v (ι (C ((hasseDeriv i f).eval c))) * r ^ i
        ≤ v (ι (hasseDeriv (j + i) f)) * v (ι (X - C c)) ^ j * r ^ i :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr _)
      _ ≤ v (ι (hasseDeriv (j + i) f)) * r ^ j * r ^ i := by
          gcongr
          · exact hv.nonneg _
          · exact hv.nonneg _
      _ = v (ι (hasseDeriv (j + i) f)) * r ^ (j + i) := by rw [pow_add]; ring
      _ ≤ seminormOfRadius ι v r f := hasseDeriv_mul_pow_le_seminormOfRadius hv hr f (j + i)

theorem continuous_seminormOfRadius (f : R[X]) : Continuous fun r : ℝ => seminormOfRadius ι v r f := by
  unfold seminormOfRadius gaussNorm
  exact Continuous.finset_sup'_apply _ fun i _ => continuous_const.mul (continuous_pow i)

end
end Desingularization.NonarchimedeanAnalysis.DiscSeminorms

end SeminormOfRadiusContinuous
