module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussNormEvaluation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions

@[expose] public section

section RatioHomogeneousElements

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

end RatioHomogeneousElements

section RadiusBox

section IdealNormContinuity

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem continuousOn_biUnion_of_isClosed {α X : Type*} [TopologicalSpace X] {f : X → ℝ} (s : Set α) (hs : s.Finite)
    (C : α → Set X) (hC : ∀ a ∈ s, IsClosed (C a)) (hf : ∀ a ∈ s, ContinuousOn f (C a)) :
    ContinuousOn f (⋃ a ∈ s, C a) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s ha hs ih =>
    rw [Set.biUnion_insert]
    exact (hf a (Set.mem_insert a s)).union_of_isClosed
      (ih (fun b hb => hC b (Set.mem_insert_of_mem a hb)) (fun b hb => hf b (Set.mem_insert_of_mem a hb)))
      (hC a (Set.mem_insert a s)) (hs.isClosed_biUnion fun b hb => hC b (Set.mem_insert_of_mem a hb))

variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint k K} {ζ : (ι → ℝ) → SeminormPoint k K'} {S : Set (ι → ℝ)}

theorem isClosed_setOf_mem_support_toFun_le_one (hS : IsClosed S) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c)) (g : K') :
    IsClosed {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} := by
  by_cases h : ∃ c₀ ∈ S, g ∈ (ζ c₀).R
  · obtain ⟨c₀, hc₀, hg⟩ := h
    have e : {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} = S ∩ (fun c => (ζ c).v g) ⁻¹' Set.Iic 1 := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_support_of_mem_support_at_radius hpos hG hc₀ h.1 hg, h.2⟩⟩
    rw [e]
    exact (continuousOn_toFun_apply hpos hG g).preimage_isClosed_of_isClosed hS isClosed_Iic
  · push Not at h
    have e : {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} = ∅ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hc hg => absurd hg (h c hc)
    rw [e]
    exact isClosed_empty

theorem exists_isClosed_continuousOn_idealNorm_chart (hB : SubalgebraSpecProperties k) (hPF : ValuativePointProperties k) {W : BirationalSpace k K'} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J)
    (hS : IsClosed S) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c))
    {A : Subalgebra k K'} (hA : GlobalPresentations.IsAffineChart A) (hsub : spec A ⊆ W) :
    ∃ C : Set (ι → ℝ), IsClosed C ∧ C ⊆ S ∧ ContinuousOn (fun c => idealNorm W J (ζ c)) C ∧
      ∀ c ∈ S, (∃ R ∈ spec A, (ζ c).HasCenterOn R) → c ∈ C := by
  classical
  obtain ⟨G, hGA⟩ := hA.1
  obtain ⟨T, hTfin, hTA, ⟨f₀, hf₀T, -⟩, hJT⟩ := hJ A hA hsub
  refine ⟨{c | c ∈ S ∧ ∀ g ∈ G, g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1}, ?_, fun c hc => hc.1, ?_, ?_⟩
  · have e : {c | c ∈ S ∧ ∀ g ∈ G, g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} =
        S ∩ ⋂ g ∈ G, {c | c ∈ S ∧ g ∈ (ζ c).R ∧ (ζ c).v g ≤ 1} := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, fun g hg => ⟨h.1, h.2 g hg⟩⟩, fun h => ⟨h.1, fun g hg => (h.2 g hg).2⟩⟩
    rw [e]
    exact hS.inter (isClosed_biInter fun g _ => isClosed_setOf_mem_support_toFun_le_one hS hpos hG g)
  · have hF : ContinuousOn (fun c => hTfin.toFinset.fold max 0 fun g => (ζ c).v g) S :=
      continuousOn_fold_max _ _ 0 fun g _ => continuousOn_toFun_apply hpos hG g
    refine (hF.mono (Set.sep_subset _ _)).congr fun c hc => ?_
    have hle : ∀ x ∈ A, x ∈ (ζ c).R ∧ (ζ c).v x ≤ 1 := by
      intro x hx
      rw [← hGA] at hx
      exact mem_support_and_le_one_of_mem_adjoin (ζ c) hc.2 hx
    obtain ⟨R, hR, hcen⟩ := hPF.cen_ex (w := ζ c) (fun x hx => (hle x hx).1) (fun x hx => (hle x hx).2)
    have hAR : A ≤ R := ((hB.spec_iff).1 hR).2.1
    have hn := hPF.norm (J := J) hW (hsub hR) hcen hTfin ⟨f₀, hf₀T⟩ (hTA.trans hAR) (hJT R hR)
    obtain ⟨g₀, hg₀, he⟩ := hn.1
    apply le_antisymm
    · rw [he]
      exact (Finset.le_fold_max _).2 (Or.inr ⟨g₀, hTfin.mem_toFinset.2 hg₀, le_rfl⟩)
    · refine (Finset.fold_max_le _).2 ⟨?_, fun g hg => hn.2 g ?_⟩
      · rw [he]
        exact (ζ c).nonneg _
      · rw [hJT R hR]
        exact Submodule.subset_span (hTfin.mem_toFinset.1 hg)
  · rintro c hc ⟨R, hR, hcen⟩
    have hAR : A ≤ R := ((hB.spec_iff).1 hR).2.1
    refine ⟨hc, fun g hg => ?_⟩
    have hgA : g ∈ A := by
      rw [← hGA]
      exact Algebra.subset_adjoin hg
    exact ⟨hcen.1 (hAR hgA), (hcen.2 g (hAR hgA)).1⟩

theorem continuousOn_idealNorm (hB : SubalgebraSpecProperties k) (hPF : ValuativePointProperties k) {W : BirationalSpace k K'} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K'} (hJ : IsCoherentIdeal W J)
    (hS : IsClosed S) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c))
    (hcen : ∀ c ∈ S, ∃ R ∈ W, (ζ c).HasCenterOn R) : ContinuousOn (fun c => idealNorm W J (ζ c)) S := by
  classical
  obtain ⟨s, hsfin, -, hsch, hWeq⟩ := hW.1
  have hsub : ∀ A ∈ s, spec A ⊆ W := fun A hA => by
    rw [hWeq]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  have key : ∀ A : Subalgebra k K', ∃ C : Set (ι → ℝ), IsClosed C ∧ C ⊆ S ∧
      ContinuousOn (fun c => idealNorm W J (ζ c)) C ∧
        (A ∈ s → ∀ c ∈ S, (∃ R ∈ spec A, (ζ c).HasCenterOn R) → c ∈ C) := by
    intro A
    by_cases hA : A ∈ s
    · obtain ⟨C, h1, h2, h3, h4⟩ := exists_isClosed_continuousOn_idealNorm_chart hB hPF hW hJ hS hpos hG (hsch A hA) (hsub A hA)
      exact ⟨C, h1, h2, h3, fun _ => h4⟩
    · exact ⟨∅, isClosed_empty, Set.empty_subset _, continuousOn_empty _, fun h => absurd h hA⟩
  choose C hC1 hC2 hC3 hC4 using key
  have hcov : S ⊆ ⋃ A ∈ s, C A := by
    intro c hc
    obtain ⟨R, hRW, hcen⟩ := hcen c hc
    rw [hWeq] at hRW
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRW
    exact Set.mem_iUnion₂.2 ⟨A, hA, hC4 A hA c hc ⟨R, hRA, hcen⟩⟩
  exact (continuousOn_biUnion_of_isClosed s hsfin C (fun A _ => hC1 A) (fun A _ => hC3 A)).mono hcov

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end IdealNormContinuity

section RadiusBox

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_boundaryIdeal_pos (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {η : A.Point} (hη : η ∈ A.F.tube A.space) : 0 < A.idealNorm A.F.π η := by
  obtain ⟨hmod, hq⟩ := hL.model.self A.F
  have hop : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => hL.var.pt A.F.var hR⟩
  exact hL.model.pos hmod hop hq.1 hq.2.2 hη

def radiusBox {A : LocalizedFrame k} {ι : Type} (η : A.Point) (N : ι → ℕ) : Set (ι → ℝ) :=
  {c | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1}

theorem isClosed_radiusBox {A : LocalizedFrame k} {ι : Type} (η : A.Point) (N : ι → ℕ) : IsClosed (radiusBox η N) := by
  have e : radiusBox η N = ⋂ a, ({c : ι → ℝ | A.idealNorm A.F.π η ^ N a ≤ c a} ∩ {c | c a ≤ 1}) := by
    ext c
    simp only [radiusBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_le (continuous_apply a) continuous_const)

theorem pos_of_mem_radiusBox (hL : BallAppending.CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {ι : Type} {η : A.Point} (hη : η ∈ A.F.tube A.space) (N : ι → ℕ) :
    ∀ c ∈ radiusBox η N, ∀ a, 0 < c a :=
  fun c hc a => lt_of_lt_of_le (pow_pos (idealNorm_boundaryIdeal_pos hL A hη) _) (hc a).1

theorem continuousOn_idealNorm_radiusBox (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGC : GaussPointsOfCubes k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.space) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ radiusBox η N, IsGaussExtension i v c η (ζ c)) (J : IdealSheaf k B.K) (hJ : IsCoherentIdeal B.space J) :
    ContinuousOn (fun c => B.idealNorm J (ζ c)) (radiusBox η N) := by
  refine continuousOn_idealNorm hL.base hL.valuation_point B.F.var hJ (isClosed_radiusBox η N) (pos_of_mem_radiusBox hL hη N) hG fun c hc => ?_
  exact ((hGC A B i ι v N hcube).2 η (ζ c) c hη hc (hG c hc)).1.2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints

end RadiusBox

end RadiusBox

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} [Fintype ι] {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint k K} {ζ : (ι → ℝ) → SeminormPoint k K'}
  {S : Set (ι → ℝ)}

theorem finite_setOf_mem_spec_hasCenter_of_adjoin_monomials (hB : SubalgebraSpecProperties k) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c))
    {A : Subalgebra k K'} {T : Set K'} (hTf : T.Finite) (hAT : A = Algebra.adjoin k T)
    (hom : ∀ t ∈ T, ∃ (g : K) (e : ι → ℤ), t = i g * ∏ a, v a ^ e a) :
    {R | R ∈ spec A ∧ ∃ c ∈ S, (ζ c).HasCenterOn R}.Finite := by
  classical
  let f : Subalgebra k K' → Set K' := fun R => {t | t ∈ T ∧ IsUnitIn R t}
  refine Set.Finite.of_finite_image (f := f) ((hTf.finite_subsets).subset ?_) ?_
  · rintro _ ⟨R, -, rfl⟩; exact fun t ht => ht.1
  rintro R₁ ⟨hR₁, c₁, hc₁, hcen₁⟩ R₂ ⟨hR₂, c₂, hc₂, hcen₂⟩ hf
  have hAR₁ : A ≤ R₁ := ((hB.spec_iff).1 hR₁).2.1
  have hAR₂ : A ≤ R₂ := ((hB.spec_iff).1 hR₂).2.1
  have hTA : T ⊆ A := by rw [hAT]; exact Algebra.subset_adjoin
  set w := ζ c₁
  set w' := ζ c₂
  have hU : ∀ t ∈ T, (IsUnitIn R₁ t ↔ IsUnitIn R₂ t) := by
    intro t ht
    have e := congrArg (fun s : Set K' => t ∈ s) hf
    simp only [f, Set.mem_setOf_eq, eq_iff_iff] at e
    exact ⟨fun h => (e.1 ⟨ht, h⟩).2, fun h => (e.2 ⟨ht, h⟩).2⟩
  have hT : ∀ t ∈ T, (t ∈ w.R ∧ w.v t ≤ 1) ∧ (t ∈ w'.R ∧ w'.v t ≤ 1) := fun t ht =>
    ⟨⟨hcen₁.1 (hAR₁ (hTA ht)), (hcen₁.2 t (hAR₁ (hTA ht))).1⟩,
     ⟨hcen₂.1 (hAR₂ (hTA ht)), (hcen₂.2 t (hAR₂ (hTA ht))).1⟩⟩
  let T₁ : Set K' := {t | t ∈ T ∧ IsUnitIn R₁ t}
  have hT₁ : T₁ ⊆ T := fun t ht => ht.1
  have hlt : ∀ t ∈ T, t ∉ T₁ → w.v t < 1 ∧ w'.v t < 1 := by
    intro t ht hn
    have h1 : ¬ IsUnitIn R₁ t := fun h => hn ⟨ht, h⟩
    have h2 : ¬ IsUnitIn R₂ t := fun h => h1 ((hU t ht).2 h)
    exact ⟨((hcen₁.2 t (hAR₁ (hTA ht))).2).2 h1, ((hcen₂.2 t (hAR₂ (hTA ht))).2).2 h2⟩
  have hone : ∀ t ∈ T₁, w.v t = 1 ∧ w'.v t = 1 := by
    intro t ht
    have h2 : IsUnitIn R₂ t := (hU t ht.1).1 ht.2
    refine ⟨le_antisymm (hT t ht.1).1.2 (not_lt.1 fun h => ?_),
      le_antisymm (hT t ht.1).2.2 (not_lt.1 fun h => ?_)⟩
    · exact ((hcen₁.2 t (hAR₁ (hTA ht.1))).2.1 h) ht.2
    · exact ((hcen₂.2 t (hAR₂ (hTA ht.1))).2.1 h) h2
  have hQ : ∀ t ∈ T₁, IsRatioHomogeneous i v η c₁ c₂ t := by
    intro t ht
    obtain ⟨g, e, rfl⟩ := hom t ht.1
    exact isRatioHomogeneous_of_toFun_eq_one (hpos c₁ hc₁) (hpos c₂ hc₂) (hG c₁ hc₁) (hG c₂ hc₂) (hT _ ht.1).1.1
      (hone _ ht).1 (hone _ ht).2
  have heq : ∀ y ∈ Algebra.adjoin k T₁, w.v y = w'.v y := by
    intro y hy
    have hy1 := mem_support_and_le_one_of_mem_adjoin w (fun t ht => (hT t (hT₁ ht)).1) hy
    have hy2 := mem_support_and_le_one_of_mem_adjoin w' (fun t ht => (hT t (hT₁ ht)).2) hy
    exact toFun_eq_of_isRatioHomogeneous (hpos c₁ hc₁) (hpos c₂ hc₂) (hG c₁ hc₁) (hG c₂ hc₂) (isRatioHomogeneous_of_mem_adjoin hQ hy) hy1.1 hy2.1
  have hsame : ∀ x ∈ A, (IsUnitIn R₁ x ↔ IsUnitIn R₂ x) := by
    intro x hx
    have hl := toFun_lt_one_iff_of_eqOn_adjoin w w' hT₁ hT hlt heq (by rw [← hAT]; exact hx)
    have e1 := (hcen₁.2 x (hAR₁ hx)).2
    have e2 := (hcen₂.2 x (hAR₂ hx)).2
    constructor
    · intro h; by_contra h'; exact (e1.1 (hl.2 (e2.2 h'))) h
    · intro h; by_contra h'; exact (e2.1 (hl.1 (e1.2 h'))) h
  obtain ⟨p₁, _, hp₁, hR₁eq, -⟩ := hB.atPrime hAR₁ hR₁
  obtain ⟨p₂, _, hp₂, hR₂eq, -⟩ := hB.atPrime hAR₂ hR₂
  have hp : p₁ = p₂ := by
    ext a; rw [hp₁, hp₂]; exact not_congr (hsame a a.2)
  rw [hR₁eq, hR₂eq, hp]

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_eq_mul_prod_zpow_of_isHomogeneous (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hcube : IsCube A B i v N) {t : B.K} (ht : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G t) :
    ∃ (g : A.K) (e : ι → ℤ), t = i g * ∏ a, v a ^ e a := by
  obtain ⟨σ, hwt⟩ := hcube.wt
  have hq := (hCubeGradingCharacterization i ι v N A.F.G B.F.G σ ⟨hcube.pos, hcube.indep, hcube.gen⟩ hwt).1
  obtain ⟨l', hl'⟩ := ht
  let l : Fin A.j → ℤ := fun j => l' (σ.symm (Sum.inl j))
  let e : ι → ℤ := fun a => l' (σ.symm (Sum.inr a))
  have hle : (fun b => Sum.elim l e (σ b)) = l' := by
    funext b
    rcases h : σ b with j | a
    · show l' (σ.symm (Sum.inl j)) = l' b; rw [← h, Equiv.symm_apply_apply]
    · show l' (σ.symm (Sum.inr a)) = l' b; rw [← h, Equiv.symm_apply_apply]
  have h2 : t ∈ (B.F.G.pc (fun b => Sum.elim l e (σ b)) : Set B.K) := by rw [hle]; exact hl'
  rw [hq l e] at h2
  obtain ⟨f, -, rfl⟩ := h2
  exact ⟨f, e, rfl⟩

theorem finite_setOf_isCenterOnModel_radiusBox (hL : BallAppending.CommutativeAlgebraHypotheses k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.space) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ radiusBox η N, IsGaussExtension i v c η (ζ c)) (s : IdealSheaf k B.K) (hs : B.F.IsAdmissibleIdeal B.space s) :
    {R | ∃ c ∈ radiusBox η N, IsCenterOnBlowup B.F s (ζ c) R}.Finite := by
  have hnv := hL.normalizedBlowup.var B.F.var hs.1
  obtain ⟨s', hs'f, hs'ch, hWeq⟩ := hL.var.inv_cover hnv.1 (hnv.2.2.2 B.F.G B.F.inv hs.2.1)
  have hfin : ∀ A' ∈ s', {R | R ∈ spec A' ∧ ∃ c ∈ radiusBox η N, (ζ c).HasCenterOn R}.Finite := by
    intro A' hA'
    obtain ⟨T, hTf, hThom, hAT⟩ := hL.grad.gens (hs'ch A' hA').2 (hs'ch A' hA').1.1
    exact finite_setOf_mem_spec_hasCenter_of_adjoin_monomials hL.base (pos_of_mem_radiusBox hL hη N) hG hTf hAT fun t ht => exists_eq_mul_prod_zpow_of_isHomogeneous hCubeGradingCharacterization hcube (hThom t ht)
  refine (hs'f.biUnion hfin).subset ?_
  rintro R ⟨c, hc, hRW, hcen⟩
  rw [hWeq] at hRW
  obtain ⟨A', hA', hRA⟩ := Set.mem_iUnion₂.1 hRW
  exact Set.mem_iUnion₂.2 ⟨A', hA', hRA, c, hc, hcen⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
