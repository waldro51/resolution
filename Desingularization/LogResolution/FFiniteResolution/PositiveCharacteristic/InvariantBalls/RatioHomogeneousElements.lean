module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussNormEvaluation

@[expose] public section

section RatioHomogeneous

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type}

theorem radiusPow_add (c : ι → ℝ) (d e : ι →₀ ℕ) : radiusPow c (d + e) = radiusPow c d * radiusPow c e := by
  unfold radiusPow
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

noncomputable def radiusRatio (c c' : ι → ℝ) (d : ι →₀ ℕ) : ℝ := radiusPow c d / radiusPow c' d

theorem radiusRatio_add (c c' : ι → ℝ) (d e : ι →₀ ℕ) : radiusRatio c c' (d + e) = radiusRatio c c' d * radiusRatio c c' e := by
  unfold radiusRatio
  rw [radiusPow_add, radiusPow_add, mul_div_mul_comm]

theorem coeffsMem_monomial {S : Subalgebra k K} (D : ι →₀ ℕ) {g : K} (hg : g ∈ S) :
    CoeffsMem S (MvPolynomial.monomial D g : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hg
  · exact S.zero_mem

theorem gaussNorm_monomial (c : ι → ℝ) (hc : ∀ a, 0 ≤ c a) (w : SeminormPoint k K) (D : ι →₀ ℕ) (g : K) :
    gaussNorm c w (MvPolynomial.monomial D g : MvPolynomial ι K) = w.v g * radiusPow c D := by
  classical
  apply le_antisymm
  · refine (gaussNorm_le_iff c w _).2 ⟨mul_nonneg (w.nonneg g) (radiusPow_nonneg c hc D), fun d => ?_⟩
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [toFun_zero, zero_mul]
      exact mul_nonneg (w.nonneg g) (radiusPow_nonneg c hc D)
  · have := le_gaussNorm c w (MvPolynomial.monomial D g : MvPolynomial ι K) D
    rwa [MvPolynomial.coeff_monomial, if_pos rfl] at this

theorem gaussNorm_eq_mul_of_radiusRatio_eq (c c' : ι → ℝ) (hc' : ∀ a, 0 < c' a) (w : SeminormPoint k K) (P : MvPolynomial ι K) {r : ℝ} (hr : 0 < r)
    (hρ : ∀ d ∈ P.support, radiusRatio c c' d = r) : gaussNorm c w P = r * gaussNorm c' w P := by
  have key : ∀ d, w.v (P.coeff d) * radiusPow c d = r * (w.v (P.coeff d) * radiusPow c' d) := by
    intro d
    by_cases hd : d ∈ P.support
    · have h1 := hρ d hd
      unfold radiusRatio at h1
      have hp := radiusPow_pos c' hc' d
      rw [div_eq_iff hp.ne'] at h1
      rw [h1]
      ring
    · rw [coeff_eq_zero_of_not_mem_support hd, toFun_zero]
      ring
  apply le_antisymm
  · refine (gaussNorm_le_iff c w P).2 ⟨mul_nonneg hr.le (gaussNorm_nonneg c' w P), fun d => ?_⟩
    rw [key d]
    exact mul_le_mul_of_nonneg_left (le_gaussNorm c' w P d) hr.le
  · rw [← le_div_iff₀' hr]
    refine (gaussNorm_le_iff c' w P).2 ⟨div_nonneg (gaussNorm_nonneg c w P) hr.le, fun d => ?_⟩
    rw [le_div_iff₀' hr, ← key d]
    exact le_gaussNorm c w P d

variable {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint k K}

theorem evalVars_monomial (D : ι →₀ ℕ) (g : K) :
    evalVars i v (MvPolynomial.monomial D g) = i g * evalVars i v (MvPolynomial.monomial D 1) := by
  simp only [evalVars, MvPolynomial.eval₂_monomial, map_one, one_mul]
  rfl

theorem isUnitIn_evalVars_monomial_and_toFun_eq {c : ι → ℝ} (hc : ∀ a, 0 < c a) {ζ : SeminormPoint k K'} (hG : IsGaussExtension i v c η ζ) (D : ι →₀ ℕ) :
    IsUnitIn ζ.R (evalVars i v (MvPolynomial.monomial D 1)) ∧ ζ.v (evalVars i v (MvPolynomial.monomial D 1)) = radiusPow c D := by
  have h := eval₂_mem_and_toFun_eq_gaussNorm hG (coeffsMem_monomial D η.R.one_mem)
  rw [gaussNorm_monomial c (fun a => (hc a).le) η D 1, η.one, one_mul] at h
  exact ⟨isUnitIn_of_toFun_ne_zero ζ h.1 (by rw [h.2]; exact (radiusPow_pos c hc D).ne'), h.2⟩

def IsRatioHomogeneous (i : K →ₐ[k] K') (v : ι → K') (η : SeminormPoint k K) (c c' : ι → ℝ) (x : K') : Prop :=
  ∃ (P : MvPolynomial ι K) (D : ι →₀ ℕ), CoeffsMem η.R P ∧ evalVars i v P = x * evalVars i v (MvPolynomial.monomial D 1) ∧
    ∀ d ∈ P.support, radiusRatio c c' d = radiusRatio c c' D

theorem exists_add_eq_of_mem_support_mul {P Q : MvPolynomial ι K} {d : ι →₀ ℕ} (hd : d ∈ (P * Q).support) :
    ∃ d₁ ∈ P.support, ∃ d₂ ∈ Q.support, d = d₁ + d₂ := by
  classical
  have := MvPolynomial.support_mul P Q hd
  obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.1 this
  exact ⟨d₁, h₁, d₂, h₂, rfl⟩

theorem eq_of_mem_support_monomial {D d : ι →₀ ℕ} {g : K} (hd : d ∈ (MvPolynomial.monomial D g).support) : d = D := by
  classical
  have := MvPolynomial.support_monomial_subset hd
  simpa using this

theorem isRatioHomogeneous_mul {c c' : ι → ℝ} {x y : K'} (hx : IsRatioHomogeneous i v η c c' x) (hy : IsRatioHomogeneous i v η c c' y) : IsRatioHomogeneous i v η c c' (x * y) := by
  obtain ⟨P, D, hP, hE, hs⟩ := hx
  obtain ⟨Q, D', hQ, hE', hs'⟩ := hy
  refine ⟨P * Q, D + D', coeffsMem_mul hP hQ, ?_, fun d hd => ?_⟩
  · have : evalVars i v (MvPolynomial.monomial (D + D') 1) =
        evalVars i v (MvPolynomial.monomial D 1) * evalVars i v (MvPolynomial.monomial D' 1) := by
      simp only [evalVars]
      rw [← MvPolynomial.eval₂_mul, MvPolynomial.monomial_mul, one_mul]
    simp only [evalVars] at hE hE' this ⊢
    rw [MvPolynomial.eval₂_mul, hE, hE', this]
    ring
  · obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := exists_add_eq_of_mem_support_mul hd
    rw [radiusRatio_add, radiusRatio_add, hs d₁ h₁, hs' d₂ h₂]

theorem isRatioHomogeneous_add {c c' : ι → ℝ} {x y : K'} (hx : IsRatioHomogeneous i v η c c' x) (hy : IsRatioHomogeneous i v η c c' y) : IsRatioHomogeneous i v η c c' (x + y) := by
  classical
  obtain ⟨P, D, hP, hE, hs⟩ := hx
  obtain ⟨Q, D', hQ, hE', hs'⟩ := hy
  refine ⟨P * MvPolynomial.monomial D' 1 + Q * MvPolynomial.monomial D 1, D + D',
    coeffsMem_add (coeffsMem_mul hP (coeffsMem_monomial D' η.R.one_mem)) (coeffsMem_mul hQ (coeffsMem_monomial D η.R.one_mem)), ?_, fun d hd => ?_⟩
  · have : evalVars i v (MvPolynomial.monomial (D + D') 1) =
        evalVars i v (MvPolynomial.monomial D 1) * evalVars i v (MvPolynomial.monomial D' 1) := by
      simp only [evalVars]
      rw [← MvPolynomial.eval₂_mul, MvPolynomial.monomial_mul, one_mul]
    simp only [evalVars] at hE hE' this ⊢
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hE, hE', this]
    ring
  · rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
    · obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := exists_add_eq_of_mem_support_mul h
      rw [eq_of_mem_support_monomial h₂, radiusRatio_add, radiusRatio_add, hs d₁ h₁]
    · obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := exists_add_eq_of_mem_support_mul h
      rw [eq_of_mem_support_monomial h₂, radiusRatio_add, radiusRatio_add, hs' d₁ h₁, mul_comm]

theorem isRatioHomogeneous_algebraMap (c c' : ι → ℝ) (r : k) : IsRatioHomogeneous i v η c c' (algebraMap k K' r) := by
  refine ⟨MvPolynomial.monomial 0 (algebraMap k K r), 0, coeffsMem_monomial 0 (η.R.algebraMap_mem r), ?_, fun d hd => ?_⟩
  · rw [evalVars_monomial, AlgHom.commutes]
    try simp [E]
  · rw [eq_of_mem_support_monomial hd]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end RatioHomogeneous

section NormApproximation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (w : SeminormPoint k K')

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h1
  rcases mul_self_eq_one_iff.mp h1.symm with h | h
  · exact h
  · linarith [w.nonneg (-1)]

theorem toFun_neg {x : K'} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [← neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem toFun_sub_le_max {x y : K'} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg]
  have := w.add x hx (-y) (w.R.neg_mem hy)
  rwa [toFun_neg w hy] at this

theorem toFun_lt_one_iff_of_toFun_sub_lt_one {x x₁ : K'} (hx : x ∈ w.R) (hx₁ : x₁ ∈ w.R) (h : w.v (x - x₁) < 1) :
    w.v x < 1 ↔ w.v x₁ < 1 := by
  have hd : x - x₁ ∈ w.R := w.R.sub_mem hx hx₁
  constructor
  · intro hlt
    have e : x₁ = x - (x - x₁) := by ring
    rw [e]
    exact lt_of_le_of_lt (toFun_sub_le_max w hx hd) (max_lt hlt h)
  · intro hlt
    have e : x = x₁ + (x - x₁) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.add _ hx₁ _ hd) (max_lt hlt h)

end

theorem exists_mem_adjoin_toFun_sub_lt_one (w w' : SeminormPoint k K') {T T₁ : Set K'} (hT₁ : T₁ ⊆ T)
    (hT : ∀ t ∈ T, (t ∈ w.R ∧ w.v t ≤ 1) ∧ (t ∈ w'.R ∧ w'.v t ≤ 1))
    (hlt : ∀ t ∈ T, t ∉ T₁ → w.v t < 1 ∧ w'.v t < 1) {x : K'} (hx : x ∈ Algebra.adjoin k T) :
    ∃ x₁ ∈ Algebra.adjoin k T₁, w.v (x - x₁) < 1 ∧ w'.v (x - x₁) < 1 := by
  have hA : ∀ y ∈ Algebra.adjoin k T, (y ∈ w.R ∧ w.v y ≤ 1) ∧ (y ∈ w'.R ∧ w'.v y ≤ 1) := fun y hy =>
    ⟨mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t ht).1) hy, mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t ht).2) hy⟩
  have hA₁ : ∀ y ∈ Algebra.adjoin k T₁, (y ∈ w.R ∧ w.v y ≤ 1) ∧ (y ∈ w'.R ∧ w'.v y ≤ 1) :=
    fun y hy => hA y (Algebra.adjoin_mono hT₁ hy)
  have hv0 : ∀ u : SeminormPoint k K', u.v 0 < 1 := fun u => by rw [toFun_zero]; exact one_pos
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    by_cases h : x ∈ T₁
    · exact ⟨x, Algebra.subset_adjoin h, by rw [sub_self]; exact hv0 w,
        by rw [sub_self]; exact hv0 w'⟩
    · exact ⟨0, Subalgebra.zero_mem _, by rw [sub_zero]; exact (hlt x hx h).1,
        by rw [sub_zero]; exact (hlt x hx h).2⟩
  | algebraMap r =>
    exact ⟨algebraMap k K' r, Subalgebra.algebraMap_mem _ r, by rw [sub_self]; exact hv0 w,
      by rw [sub_self]; exact hv0 w'⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨x₁, hx₁, a1, a2⟩ := ihx
    obtain ⟨y₁, hy₁, b1, b2⟩ := ihy
    refine ⟨x₁ + y₁, Subalgebra.add_mem _ hx₁ hy₁, ?_, ?_⟩
    · have e : x + y - (x₁ + y₁) = (x - x₁) + (y - y₁) := by ring
      rw [e]
      exact lt_of_le_of_lt (w.add _ (w.R.sub_mem (hA x hx).1.1 (hA₁ x₁ hx₁).1.1) _
        (w.R.sub_mem (hA y hy).1.1 (hA₁ y₁ hy₁).1.1)) (max_lt a1 b1)
    · have e : x + y - (x₁ + y₁) = (x - x₁) + (y - y₁) := by ring
      rw [e]
      exact lt_of_le_of_lt (w'.add _ (w'.R.sub_mem (hA x hx).2.1 (hA₁ x₁ hx₁).2.1) _
        (w'.R.sub_mem (hA y hy).2.1 (hA₁ y₁ hy₁).2.1)) (max_lt a2 b2)
  | mul x y hx hy ihx ihy =>
    obtain ⟨x₁, hx₁, a1, a2⟩ := ihx
    obtain ⟨y₁, hy₁, b1, b2⟩ := ihy
    refine ⟨x₁ * y₁, Subalgebra.mul_mem _ hx₁ hy₁, ?_, ?_⟩
    all_goals
      have e : x * y - x₁ * y₁ = x * (y - y₁) + (x - x₁) * y₁ := by ring
      rw [e]
    · have hx' := (hA x hx).1
      have hy' := (hA y hy).1
      have hx₁' := (hA₁ x₁ hx₁).1
      have hy₁' := (hA₁ y₁ hy₁).1
      have m1 : x * (y - y₁) ∈ w.R := w.R.mul_mem hx'.1 (w.R.sub_mem hy'.1 hy₁'.1)
      have m2 : (x - x₁) * y₁ ∈ w.R := w.R.mul_mem (w.R.sub_mem hx'.1 hx₁'.1) hy₁'.1
      refine lt_of_le_of_lt (w.add _ m1 _ m2) (max_lt ?_ ?_)
      · rw [w.mul _ hx'.1 _ (w.R.sub_mem hy'.1 hy₁'.1)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (w.nonneg _) hx'.2) b1
      · rw [w.mul _ (w.R.sub_mem hx'.1 hx₁'.1) _ hy₁'.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) hy₁'.2) a1
    · have hx' := (hA x hx).2
      have hy' := (hA y hy).2
      have hx₁' := (hA₁ x₁ hx₁).2
      have hy₁' := (hA₁ y₁ hy₁).2
      have m1 : x * (y - y₁) ∈ w'.R := w'.R.mul_mem hx'.1 (w'.R.sub_mem hy'.1 hy₁'.1)
      have m2 : (x - x₁) * y₁ ∈ w'.R := w'.R.mul_mem (w'.R.sub_mem hx'.1 hx₁'.1) hy₁'.1
      refine lt_of_le_of_lt (w'.add _ m1 _ m2) (max_lt ?_ ?_)
      · rw [w'.mul _ hx'.1 _ (w'.R.sub_mem hy'.1 hy₁'.1)]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (w'.nonneg _) hx'.2) b2
      · rw [w'.mul _ (w'.R.sub_mem hx'.1 hx₁'.1) _ hy₁'.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (w'.nonneg _) hy₁'.2) a2

theorem toFun_lt_one_iff_of_eqOn_adjoin (w w' : SeminormPoint k K') {T T₁ : Set K'} (hT₁ : T₁ ⊆ T)
    (hT : ∀ t ∈ T, (t ∈ w.R ∧ w.v t ≤ 1) ∧ (t ∈ w'.R ∧ w'.v t ≤ 1))
    (hlt : ∀ t ∈ T, t ∉ T₁ → w.v t < 1 ∧ w'.v t < 1)
    (heq : ∀ y ∈ Algebra.adjoin k T₁, w.v y = w'.v y) {x : K'} (hx : x ∈ Algebra.adjoin k T) :
    w.v x < 1 ↔ w'.v x < 1 := by
  obtain ⟨x₁, hx₁, h1, h2⟩ := exists_mem_adjoin_toFun_sub_lt_one w w' hT₁ hT hlt hx
  have hA := mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t ht).1) hx
  have hA' := mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t ht).2) hx
  have hB := mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t (hT₁ ht)).1) hx₁
  have hB' := mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t (hT₁ ht)).2) hx₁
  rw [toFun_lt_one_iff_of_toFun_sub_lt_one w hA.1 hB.1 h1, toFun_lt_one_iff_of_toFun_sub_lt_one w' hA'.1 hB'.1 h2, heq x₁ hx₁]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end NormApproximation

section RatioHomogeneousElements

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint k K}

theorem zpow_mul_zpow_neg_toNat {x : K'} (hx : x ≠ 0) (n : ℤ) : x ^ n * x ^ ((-n).toNat) = x ^ n.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]
  congr 1
  omega

theorem evalVars_monomial_one_eq_prod [Fintype ι] (D : ι →₀ ℕ) : evalVars i v (MvPolynomial.monomial D 1) = ∏ a, v a ^ D a := by
  simp only [evalVars, MvPolynomial.eval₂_monomial, map_one, one_mul]
  exact Finsupp.prod_fintype _ _ (fun a => pow_zero _)

theorem isRatioHomogeneous_of_toFun_eq_one [Fintype ι] {c c' : ι → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {ζ ζ' : SeminormPoint k K'}
    (hG : IsGaussExtension i v c η ζ) (hG' : IsGaussExtension i v c' η ζ') {g : K} {e : ι → ℤ}
    (ht : i g * ∏ a, v a ^ e a ∈ ζ.R) (h1 : ζ.v (i g * ∏ a, v a ^ e a) = 1)
    (h1' : ζ'.v (i g * ∏ a, v a ^ e a) = 1) : IsRatioHomogeneous i v η c c' (i g * ∏ a, v a ^ e a) := by
  set t := i g * ∏ a, v a ^ e a with ht_def
  have hva : ∀ a, v a ≠ 0 := by
    intro a h
    have := hG.2.2.1 a
    rw [h, toFun_zero] at this
    exact (hc a).ne' this.symm
  let ep : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (e a).toNat
  let em : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => (-e a).toNat
  have hep : ∀ a, ep a = (e a).toNat := fun a => rfl
  have hem : ∀ a, em a = (-e a).toNat := fun a => rfl
  have hid : evalVars i v (MvPolynomial.monomial ep g) = t * evalVars i v (MvPolynomial.monomial em 1) := by
    rw [evalVars_monomial, evalVars_monomial_one_eq_prod, evalVars_monomial_one_eq_prod, ht_def, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hep, hem, zpow_mul_zpow_neg_toNat (hva a)]
  have uep := isUnitIn_evalVars_monomial_and_toFun_eq hc hG ep
  have uem := isUnitIn_evalVars_monomial_and_toFun_eq hc hG em
  have uem' := isUnitIn_evalVars_monomial_and_toFun_eq hc' hG' em
  have hg : g ∈ η.R := by
    have e1 : i g = t * evalVars i v (MvPolynomial.monomial em 1) / evalVars i v (MvPolynomial.monomial ep 1) := by
      rw [← hid, evalVars_monomial, mul_div_assoc, div_self uep.1.2.1, mul_one]
    rw [hG.1.1, Subalgebra.mem_comap, e1, div_eq_mul_inv]
    exact ζ.R.mul_mem (ζ.R.mul_mem ht uem.1.1) uep.1.2.2
  have hP : CoeffsMem η.R (MvPolynomial.monomial ep g) := coeffsMem_monomial ep hg
  have val : ∀ {cc : ι → ℝ} {w : SeminormPoint k K'}, (∀ a, 0 < cc a) → IsGaussExtension i v cc η w → t ∈ w.R → w.v t = 1 →
      η.v g * radiusPow cc ep = radiusPow cc em := by
    intro cc w hcc hw htw h1w
    have a1 := (eval₂_mem_and_toFun_eq_gaussNorm hw hP).2
    change w.v (evalVars i v _) = _ at a1
    rw [gaussNorm_monomial cc (fun a => (hcc a).le) η ep g, hid] at a1
    have um := isUnitIn_evalVars_monomial_and_toFun_eq hcc hw em
    rw [w.mul _ htw _ um.1.1, h1w, one_mul, um.2] at a1
    exact a1.symm
  have ht' : t ∈ ζ'.R := by
    obtain ⟨P, Q, hP, hQ, hd, he⟩ := exists_eq_evalVars_div_of_mem_support hc hG ht
    rw [he]
    exact (isUnitIn_evalVars_and_toFun_div_eq hc' hG' hP hQ hd).2.1
  have v1 := val hc hG ht h1
  have v2 := val hc' hG' ht' h1'
  refine ⟨MvPolynomial.monomial ep g, em, hP, hid, fun d hd => ?_⟩
  rw [eq_of_mem_support_monomial hd]
  have hgne : η.v g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at v1
    exact (radiusPow_pos c hc em).ne' v1.symm
  unfold radiusRatio
  rw [← v1, ← v2, mul_div_mul_left _ _ hgne]

theorem isRatioHomogeneous_of_mem_adjoin {c c' : ι → ℝ} {T : Set K'} (hT : ∀ t ∈ T, IsRatioHomogeneous i v η c c' t) {x : K'}
    (hx : x ∈ Algebra.adjoin k T) : IsRatioHomogeneous i v η c c' x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap r => exact isRatioHomogeneous_algebraMap c c' r
  | add x y _ _ hx hy => exact isRatioHomogeneous_add hx hy
  | mul x y _ _ hx hy => exact isRatioHomogeneous_mul hx hy

theorem toFun_eq_of_isRatioHomogeneous {c c' : ι → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) {ζ ζ' : SeminormPoint k K'}
    (hG : IsGaussExtension i v c η ζ) (hG' : IsGaussExtension i v c' η ζ') {x : K'} (hx : IsRatioHomogeneous i v η c c' x) (hxR : x ∈ ζ.R)
    (hxR' : x ∈ ζ'.R) : ζ.v x = ζ'.v x := by
  obtain ⟨P, D, hP, hE, hs⟩ := hx
  have val : ∀ {cc : ι → ℝ} {w : SeminormPoint k K'}, (∀ a, 0 < cc a) → IsGaussExtension i v cc η w → x ∈ w.R →
      w.v x = gaussNorm cc η P / radiusPow cc D := by
    intro cc w hcc hw hxw
    have a1 := (eval₂_mem_and_toFun_eq_gaussNorm hw hP).2
    change w.v (evalVars i v P) = _ at a1
    have um := isUnitIn_evalVars_monomial_and_toFun_eq hcc hw D
    rw [hE, w.mul _ hxw _ um.1.1, um.2] at a1
    exact eq_div_of_mul_eq (radiusPow_pos cc hcc D).ne' a1
  rw [val hc hG hxR, val hc' hG' hxR']
  have hr : 0 < radiusRatio c c' D := div_pos (radiusPow_pos c hc D) (radiusPow_pos c' hc' D)
  rw [gaussNorm_eq_mul_of_radiusRatio_eq c c' hc' η P hr hs]
  unfold radiusRatio
  have h1 := (radiusPow_pos c hc D).ne'
  have h2 := (radiusPow_pos c' hc' D).ne'
  field_simp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end RatioHomogeneousElements
