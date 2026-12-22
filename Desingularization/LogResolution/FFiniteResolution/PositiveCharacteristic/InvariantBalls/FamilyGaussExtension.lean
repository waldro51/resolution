module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MoveAlgebraicity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussBoundRules
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesMapProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesHomExtensionLaws
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold

@[expose] public section

section LocalizationAtNormOne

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
  Finset.prod_le_one₀ (fun a _ => pow_nonneg (h0 a) _) (fun a _ => pow_le_one₀ (h0 a) (h1 a))

theorem radiusPow_le_of_ne_zero {σ : Type} {ρ : σ → ℝ} (h0 : ∀ a, 0 ≤ ρ a) (h1 : ∀ a, ρ a ≤ 1) (d : σ →₀ ℕ)
    {a : σ} (ha : d a ≠ 0) : radiusPow ρ d ≤ ρ a := by
  classical
  rw [radiusPow_eq_prod_support, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 ha)]
  calc ρ a ^ d a * ∏ b ∈ d.support.erase a, ρ b ^ d b ≤ ρ a ^ d a * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun b _ => pow_nonneg (h0 b) _)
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

end LocalizationAtNormOne

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {η : SeminormPoint k K} {η' : SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {R₀ : Subalgebra k K}

theorem algHom_ext_of_isPureTranscendentalBy {A : Type u} [CommRing A] [Algebra (⊥ : Subfield k) A] (hV : IsPureTranscendentalBy i v)
    (φ ψ : K' →ₐ[(⊥ : Subfield k)] A) (h1 : ∀ f, φ (i f) = ψ (i f)) (h2 : ∀ b, φ (v b) = ψ (v b)) : φ = ψ := by
  let S : Subfield K' :=
    { carrier := {y | φ y = ψ y}
      mul_mem' := fun {a b} (ha : φ a = ψ a) (hb : φ b = ψ b) => show φ (a * b) = ψ (a * b) by
        rw [map_mul, map_mul, ha, hb]
      one_mem' := show φ 1 = ψ 1 by rw [map_one, map_one]
      add_mem' := fun {a b} (ha : φ a = ψ a) (hb : φ b = ψ b) => show φ (a + b) = ψ (a + b) by
        rw [map_add, map_add, ha, hb]
      zero_mem' := show φ 0 = ψ 0 by rw [map_zero, map_zero]
      neg_mem' := fun {a} (ha : φ a = ψ a) => show φ (-a) = ψ (-a) by rw [map_neg, map_neg, ha]
      inv_mem' := fun y (hy' : φ y = ψ y) => by
        show φ y⁻¹ = ψ y⁻¹
        by_cases h0 : y = 0
        · rw [h0, inv_zero, map_zero, map_zero]
        have e1 : φ y * φ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        have e2 : ψ y * ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        calc φ y⁻¹ = φ y⁻¹ * (ψ y * ψ y⁻¹) := by rw [e2, mul_one]
          _ = (φ y * φ y⁻¹) * ψ y⁻¹ := by rw [← hy']; ring
          _ = ψ y⁻¹ := by rw [e1, one_mul] }
  let F : IntermediateField k K' := S.toIntermediateField fun x => by
    show φ (algebraMap k K' x) = ψ (algebraMap k K' x)
    rw [← i.commutes x]; exact h1 _
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact h1 f
    · exact h2 b
  rw [hV.2] at hle
  ext x
  exact hle (IntermediateField.mem_top (x := x))

theorem le_one_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR' : η'.R = ⊤) (hcen : η.HasCenterOn R₀) :
    ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v), η'.v g ≤ 1 := by
  intro g hg
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  refine toFun_eval₂_le hR' i v P 1 zero_le_one fun d => ?_
  rw [← hGE.1.2, hvc]
  exact mul_le_one₀ (hcen.2 _ (hP d)).1 (radiusPow_nonneg (fun a => (hc a).1.le) d)
    (radiusPow_le_one (fun a => (hc a).1.le) (fun a => (hc a).2) d)

theorem exists_le_of_lt_one_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hη : η.R = ⊤) (hR' : η'.R = ⊤)
    (hcen : η.HasCenterOn R₀) (hM : MaximalIdealNormBounded η R₀) : ∃ c' < 1, ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v),
      η'.v g < 1 → η'.v g ≤ c' := by
  classical
  obtain ⟨cR, hcR, hcRb⟩ := hM
  have hm : ∃ m, 0 ≤ m ∧ m < 1 ∧ ∀ a, c a < 1 → c a ≤ m := by
    by_cases hne : (Finset.univ.filter fun a => c a < 1).Nonempty
    · obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image _ c hne
      exact ⟨c a0, (hc a0).1.le, (Finset.mem_filter.1 ha0).2,
        fun a ha => hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun a ha => absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ hne⟩
  obtain ⟨m, hm0, hm1, hm⟩ := hm
  refine ⟨max cR m, max_lt hcR hm1, fun g hg hlt => ?_⟩
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  have h0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  refine toFun_eval₂_le hR' i v P _ (le_max_of_le_right hm0) fun d => ?_
  rw [← hGE.1.2, hvc]
  have hgauss := hGE.2.2.2 P (fun d => mem_support_of_support_eq_top hη _) d
  have hPd1 : η.v (P.coeff d) ≤ 1 := (hcen.2 _ (hP d)).1
  by_cases hex : ∃ a, d a ≠ 0 ∧ c a < 1
  · obtain ⟨a, hda, hca⟩ := hex
    calc η.v (P.coeff d) * radiusPow c d ≤ 1 * c a :=
          mul_le_mul hPd1 (radiusPow_le_of_ne_zero h0 (fun a => (hc a).2) d hda) (radiusPow_nonneg h0 d) zero_le_one
      _ ≤ max cR m := by rw [one_mul]; exact le_max_of_le_right (hm a hca)
  · push Not at hex
    have hrp : radiusPow c d = 1 := radiusPow_eq_one d fun a ha => le_antisymm (hc a).2 (hex a ha)
    rw [hrp, mul_one] at hgauss ⊢
    have hlt' : η.v (P.coeff d) < 1 := lt_of_le_of_lt hgauss hlt
    exact le_max_of_le_left (hcRb _ ⟨hP d, (hcen.2 _ (hP d)).2.1 hlt'⟩)

theorem isGroupLaw_mk_of_inducesFixingVariables (hV : IsPureTranscendentalBy i v) (p : LocalPresentation k K) (τ' : PowerSeriesHom k K' (Fin p.N)) (hid : ∀ f, constantCoeff (τ' f) = f)
    (hT : τ' (i p.T) = C (i p.T)) (hE : IsExtensionFixing i v p.τ τ') (p' : LocalPresentation k K') (hI : BallAppending.InducesFixingVariables i v p p') (hg : p'.IsGroupLaw) :
    LocalPresentation.IsGroupLaw (⟨p.N, τ', hid, i p.T, p.ε, hT⟩ : LocalPresentation k K') := by
  obtain ⟨N', τ'', id0'', T'', ε'', fixT''⟩ := p'
  obtain ⟨⟨hN, hε, ⟨hTm, hTe⟩, hc⟩, hv⟩ := hI
  change N' = p.N at hN
  subst hN
  have hε' : ε'' = p.ε := funext fun a => by simpa using hε a
  have hT' : T'' = i p.T := hTe
  have hτ : τ'' = τ' := by
    refine algHom_ext_of_isPureTranscendentalBy hV τ'' τ' (fun f => ?_) (fun b => ?_)
    · refine MvPowerSeries.ext fun d => ?_
      obtain ⟨hf, e⟩ := hc ⟨f, Algebra.mem_top⟩ d
      have e' : coeff d (τ'' (i f)) = i (coeff d (p.τ f)) := by simpa using e
      rw [e', hE.1 f d]
    · exact (hv b).trans (hE.2 b).symm
  subst hε' hT' hτ
  exact hg

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalizationAtNormOne Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension
universe u

theorem familyExtendsToGaussExtension_of_moveAlgebraicity (k : Type u) [Field k] (hG : GaussExtensionProperties k) (hAW : MoveAlgebraicity k) : FamilyExtendsToGaussExtension k := by
  intro K K' _ _ _ _ s η η' i v c R₀ S p τ' hV hGE hc hη hloc hcen hM hFam hE
  have hR' : η'.R = ⊤ := ((hG.top hV hGE fun a => (hc a).1).1).2 hη
  have hid : ∀ f, constantCoeff (τ' f) = f := by
    let φ : K' →ₐ[(⊥ : Subfield k)] K' :=
      { (MvPowerSeries.constantCoeff).comp (τ' : K' →+* MvPowerSeries (Fin p.N) K') with
        commutes' := fun r => by
          show constantCoeff (τ' (algebraMap _ K' r)) = algebraMap _ K' r
          rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, constantCoeff_C] }
    have key : φ = AlgHom.id _ K' := Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer.GroupLawExtension.algHom_ext_of_isPureTranscendentalBy hV φ _ (fun g => by
        show constantCoeff (τ' (i g)) = i g
        rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, p.id0])
      (fun b => by
        show constantCoeff (τ' (v b)) = v b
        rw [hE.2, constantCoeff_C])
    intro f; exact DFunLike.congr_fun key f
  have hT : τ' (i p.T) = C (i p.T) := by
    ext d; rw [hE.1, p.apply_radius, coeff_C, coeff_C]; split_ifs <;> simp
  have hB1 := le_one_of_mem_adjoin hGE hc hR' hcen
  obtain ⟨c', hc'1, hc'b⟩ := exists_le_of_lt_one_of_mem_adjoin hGE hc hη hR' hcen hM
  set B := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) with hBdef
  have hcen' : η'.HasCenterOn (localizationAtNormOne η' hR' B) := hasCenter_localizationAtNormOne hB1
  have hloc' : IsLocalSubalgebra (localizationAtNormOne η' hR' B) := isLocalSubalgebra_of_hasCenter hcen' hR'
  have hiR : i '' (R₀ : Set K) ⊆ localizationAtNormOne η' hR' B := fun x hx => le_localizationAtNormOne (Algebra.subset_adjoin (Or.inl hx))
  have hvR : ∀ a, v a ∈ localizationAtNormOne η' hR' B := fun a => le_localizationAtNormOne (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hDom : Dominates (localizationAtNormOne η' hR' B) (R₀.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hiR ⟨r, hr, rfl⟩
    · obtain ⟨hx1, hnu⟩ := hx
      obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR ⟨r, hr, rfl⟩, fun hU => ?_⟩
      have hrU : ¬ IsUnitIn R₀ r := fun hu => hnu ⟨hx1, (map_ne_zero i).2 hu.2.1, by
        rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨r⁻¹, hu.2.2, rfl⟩⟩
      have hlt : η.v r < 1 := (hcen.2 r hr).2.2 hrU
      rw [hGE.1.2] at hlt
      exact (hcen'.2 (i r) (hiR ⟨r, hr, rfl⟩)).2.1 hlt hU
  obtain ⟨p', hI, hgrp⟩ := (hG.extM hV).2 p
  refine ⟨hid, hT, localizationAtNormOne η' hR' B, hloc', hcen', maximalIdealNormBounded_localizationAtNormOne hB1 hc'1 hc'b,
    ⟨isGroupLaw_mk_of_inducesFixingVariables hV p τ' hid hT hE p' hI (hgrp hFam.grp), ?_, ?_, isFractionSubalgebra_adjoin hV hFam.frac,
      hAW.car_ext i v p.τ τ' hE hV.2 hloc' hDom hvR hFam.car⟩, hiR, hvR, ?_⟩
  · show η'.v (i p.T) ≤ 1
    rw [← hGE.1.2]; exact hFam.T_le
  · exact (hG.fixesRadius_extension_iff p.τ τ' hV hGE (fun a => (hc a).1.le) (fun _ => zero_le_one) p.id0 hE).2 hFam.isInvariantUnderUnitPolydisc
  · intro R hR hiR' hvR'
    refine localizationAtNormOne_le hR (Algebra.adjoin_le ?_)
    rintro x (hx | ⟨a, rfl⟩)
    · exact hiR' hx
    · exact hvR' a

theorem familyExtendsToGaussExtension (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : FamilyExtendsToGaussExtension k :=
  familyExtendsToGaussExtension_of_moveAlgebraicity k
    (gaussExtensionProperties_of_gaussBoundRules k (gaussBoundRules (k := k)) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.powerSeriesMapProperties k)
      (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.powerSeriesHomExtensionLaws_of_powerSeriesMapProperties (k := k) (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.powerSeriesMapProperties k)))
    (moveAlgebraicity_of_subalgebraSpecProperties k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k))

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
