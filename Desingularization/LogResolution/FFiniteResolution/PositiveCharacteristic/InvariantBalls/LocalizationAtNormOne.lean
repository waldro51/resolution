module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections

@[expose] public section

section GaussExtensionNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_support_of_support_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) : x ∈ w.R := by
  rw [hw]
  exact Algebra.mem_top

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_mul {w : SeminormPoint k K} (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (mem_support_of_support_eq_top hw x) y (mem_support_of_support_eq_top hw y)

theorem toFun_add_le_max {w : SeminormPoint k K} (hw : w.R = ⊤) (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) :=
  w.add x (mem_support_of_support_eq_top hw x) y (mem_support_of_support_eq_top hw y)

theorem ne_zero_of_toFun_eq_one {w : SeminormPoint k K} {h : K} (h1 : w.v h = 1) : h ≠ 0 := by
  rintro rfl
  rw [toFun_zero] at h1
  exact zero_ne_one h1

theorem toFun_inv_of_toFun_eq_one {w : SeminormPoint k K} (hw : w.R = ⊤) {h : K} (h1 : w.v h = 1) : w.v h⁻¹ = 1 := by
  have key := toFun_mul hw h h⁻¹
  rw [mul_inv_cancel₀ (ne_zero_of_toFun_eq_one h1), w.one, h1, one_mul] at key
  exact key.symm

theorem toFun_div_of_toFun_eq_one {w : SeminormPoint k K} (hw : w.R = ⊤) (g : K) {h : K} (h1 : w.v h = 1) :
    w.v (g / h) = w.v g := by
  rw [div_eq_mul_inv, toFun_mul hw, toFun_inv_of_toFun_eq_one hw h1, mul_one]

theorem toFun_pow {w : SeminormPoint k K} (hw : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, pow_succ, toFun_mul hw, ih]

theorem toFun_prod {w : SeminormPoint k K} (hw : w.R = ⊤) {ι : Type*} (s : Finset ι) (f : ι → K) :
    w.v (∏ a ∈ s, f a) = ∏ a ∈ s, w.v (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w.one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul hw, ih]

theorem toFun_sum_le {w : SeminormPoint k K} (hw : w.R = ⊤) {ι : Type*} (s : Finset ι) (f : ι → K) (t : ℝ)
    (ht : 0 ≤ t) (h : ∀ a ∈ s, w.v (f a) ≤ t) : w.v (∑ a ∈ s, f a) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, toFun_zero]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le_max hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem radiusPow_eq_prod_support {σ : Type} (ρ : σ → ℝ) (d : σ →₀ ℕ) : radiusPow ρ d = ∏ a ∈ d.support, ρ a ^ d a := rfl

theorem radiusPow_nonneg {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d :=
  Finset.prod_nonneg fun a _ => pow_nonneg (h0 a) _

theorem radiusPow_le_one {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (h1 : ∀ a, ρ a ≤ 1)
    (d : σ →₀ ℕ) : radiusPow ρ d ≤ 1 :=
  Finset.prod_le_one (fun a _ => pow_nonneg (h0 a) _) (fun a _ => pow_le_one₀ (h0 a) (h1 a))

theorem radiusPow_le_of_ne_zero {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (h1 : ∀ a, ρ a ≤ 1) (d : σ →₀ ℕ)
    {a : σ} (ha : d a ≠ 0) : radiusPow ρ d ≤ ρ a := by
  classical
  rw [radiusPow_eq_prod_support, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 ha)]
  calc ρ a ^ d a * ∏ b ∈ d.support.erase a, ρ b ^ d b ≤ ρ a ^ d a * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun b _ => pow_nonneg (h0 b) _)
          (fun b _ => pow_le_one₀ (h0 b) (h1 b))) (pow_nonneg (h0 a) _)
    _ ≤ ρ a := by rw [mul_one]; exact pow_le_of_le_one (h0 a) (h1 a) ha

theorem radiusPow_eq_one {σ : Type} {ρ : σ → ℝ} (d : σ →₀ ℕ) (h : ∀ a, d a ≠ 0 → ρ a = 1) :
    radiusPow ρ d = 1 :=
  Finset.prod_eq_one fun a ha => by
    show ρ a ^ d a = 1
    rw [h a (Finsupp.mem_support_iff.1 ha), one_pow]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne

end GaussExtensionNorm

section PureTranscendentalAdjoin

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem exists_eval₂_eq_of_mem_adjoin (i : K →ₐ[k] K') (v : Fin s → K') (R₀ : Subalgebra k K) :
    ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v), ∃ P : MvPolynomial (Fin s) K,
      (∀ d, P.coeff d ∈ R₀) ∧ g = MvPolynomial.eval₂ (i : K →+* K') v P := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C r, fun d => ?_, by rw [MvPolynomial.eval₂_C]; rfl⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hr
      · exact R₀.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by rw [MvPolynomial.eval₂_X]⟩
      rw [MvPolynomial.coeff_X]
      split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k K r), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]
      split_ifs
      · exact R₀.algebraMap_mem r
      · exact R₀.zero_mem
    · rw [MvPolynomial.eval₂_C]
      exact (i.commutes r).symm
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P + Q, fun d => ?_, by rw [MvPolynomial.eval₂_add]⟩
    rw [MvPolynomial.coeff_add]
    exact R₀.add_mem (hP d) (hQ d)
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, by rw [MvPolynomial.eval₂_mul]⟩
    rw [MvPolynomial.coeff_mul]
    exact R₀.sum_mem fun x _ => R₀.mul_mem (hP _) (hQ _)

theorem toFun_eval₂_le {η' : SeminormPoint k K'} (hw : η'.R = ⊤) (i : K →ₐ[k] K') (v : Fin s → K') (P : MvPolynomial (Fin s) K)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ d, η'.v (i (P.coeff d)) * radiusPow (fun a => η'.v (v a)) d ≤ t) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine toFun_sum_le hw _ _ t ht fun d _ => ?_
  rw [toFun_mul hw, toFun_prod hw]
  simp only [toFun_pow hw]
  exact h d

theorem isFractionSubalgebra_adjoin {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {S : Subalgebra k K} (hS : IsFractionSubalgebra S) :
    IsFractionSubalgebra (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) := by
  set S' := Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
      IntermediateField.adjoin k (S' : Set K') := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨x, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨a, ha, c, hc, -, rfl⟩ := hS x
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
        (IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)))
    · exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  rw [hV.2] at hle
  intro x
  obtain ⟨r, hr, q, hq, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hle (IntermediateField.mem_top (x := x)))
  rw [Algebra.adjoin_eq] at hr hq
  by_cases h0 : q = 0
  · exact ⟨0, S'.zero_mem, 1, S'.one_mem, one_ne_zero, by rw [h0, div_zero, zero_div]⟩
  · exact ⟨r, hr, q, hq, h0, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne

end PureTranscendentalAdjoin

section LocalizationAtNormOne

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

def localizationAtNormOne (w : SeminormPoint k K) (hw : w.R = ⊤) (B : Subalgebra k K) : Subalgebra k K where
  carrier := {x | ∃ g ∈ B, ∃ h ∈ B, w.v h = 1 ∧ x = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', by rw [toFun_mul hw, h1, h1', one_mul],
      div_mul_div_comm g h g' h'⟩
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, w.one, (div_one 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h', B.mul_mem hh hh',
      by rw [toFun_mul hw, h1, h1', one_mul], div_add_div g g' (ne_zero_of_toFun_eq_one h1) (ne_zero_of_toFun_eq_one h1')⟩
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, w.one, (zero_div 1).symm⟩
  algebraMap_mem' r := ⟨algebraMap k K r, B.algebraMap_mem r, 1, B.one_mem, w.one, (div_one _).symm⟩

variable {w : SeminormPoint k K} {hw : w.R = ⊤} {B : Subalgebra k K}

theorem le_localizationAtNormOne : B ≤ localizationAtNormOne w hw B := fun g hg => ⟨g, hg, 1, B.one_mem, w.one, (div_one g).symm⟩

theorem hasCenter_localizationAtNormOne (hB : ∀ g ∈ B, w.v g ≤ 1) : w.HasCenterOn (localizationAtNormOne w hw B) := by
  refine ⟨fun x _ => mem_support_of_support_eq_top hw x, fun x hx => ?_⟩
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  rw [toFun_div_of_toFun_eq_one hw g h1]
  refine ⟨hB g hg, ⟨fun hlt hU => ?_, fun hnU => ?_⟩⟩
  · obtain ⟨g', hg', h', hh', h1', he⟩ := hU.2.2
    have e := toFun_mul hw (g / h) (g / h)⁻¹
    rw [mul_inv_cancel₀ hU.2.1, w.one, he, toFun_div_of_toFun_eq_one hw g h1, toFun_div_of_toFun_eq_one hw g' h1'] at e
    have : w.v g * w.v g' ≤ w.v g * 1 := mul_le_mul_of_nonneg_left (hB g' hg') (w.nonneg g)
    linarith
  · by_contra hge
    have hg1 : w.v g = 1 := le_antisymm (hB g hg) (not_lt.1 hge)
    refine hnU ⟨⟨g, hg, h, hh, h1, rfl⟩, div_ne_zero (ne_zero_of_toFun_eq_one hg1) (ne_zero_of_toFun_eq_one h1), ?_⟩
    exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem isLocalSubalgebra_of_hasCenter {R : Subalgebra k K} (hc : w.HasCenterOn R) (hw' : w.R = ⊤) : IsLocalSubalgebra R := by
  intro x hx
  by_cases hU : IsUnitIn R x
  · exact Or.inl hU
  · right
    have hlt : w.v x < 1 := (hc.2 x hx).2.2 hU
    by_contra hn
    have hlt' : w.v (1 - x) < 1 := (hc.2 (1 - x) (R.sub_mem R.one_mem hx)).2.2 hn
    have := toFun_add_le_max hw' (1 - x) x
    rw [sub_add_cancel, w.one] at this
    exact absurd this (not_le.2 (max_lt hlt' hlt))

theorem localizationAtNormOne_le {R : Subalgebra k K} (hc : w.HasCenterOn R) (hBR : B ≤ R) : localizationAtNormOne w hw B ≤ R := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have hU : IsUnitIn R h := by
    by_contra hn
    have := (hc.2 h (hBR hh)).2.2 hn
    rw [h1] at this
    exact lt_irrefl _ this
  rw [div_eq_mul_inv]
  exact R.mul_mem (hBR hg) hU.2.2

theorem maximalIdealNormBounded_localizationAtNormOne (hB : ∀ g ∈ B, w.v g ≤ 1) {c' : ℝ} (hc' : c' < 1) (hb : ∀ g ∈ B, w.v g < 1 → w.v g ≤ c') :
    MaximalIdealNormBounded w (localizationAtNormOne w hw B) := by
  refine ⟨c', hc', fun x hx => ?_⟩
  have hlt : w.v x < 1 := ((hasCenter_localizationAtNormOne hB).2 x hx.1).2.2 hx.2
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx.1
  rw [toFun_div_of_toFun_eq_one hw g h1] at hlt ⊢
  exact hb g hg hlt

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne

end LocalizationAtNormOne
