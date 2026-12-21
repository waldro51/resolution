import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionDirections
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FlattenSum

section TorusFractionField

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_of_adjoin_eq_top {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'}
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (Q : Subalgebra k K')
    (hinv : ∀ x ∈ Q, x⁻¹ ∈ Q) (hi : ∀ f, i f ∈ Q) (hv : ∀ b, v b ∈ Q) (x : K') : x ∈ Q := by
  let F : IntermediateField k K' := Q.toIntermediateField hinv
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact hi f
    · exact hv b
  rw [hV] at hle
  exact hle (IntermediateField.mem_top (x := x))

def fractionField (S : Subalgebra k K') : IntermediateField k K' where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, S.mul_mem ha hc, b * d, S.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), b * d, S.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' c := ⟨algebraMap k K' c, S.algebraMap_mem c, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases h : a = 0
    · exact ⟨0, S.zero_mem, 1, S.one_mem, one_ne_zero, by simp [h]⟩
    · exact ⟨b, hb, a, ha, h, by rw [inv_div]⟩

theorem isFractionSubalgebra_of_isPureTranscendentalBy (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hV : IsPureTranscendentalBy i v) (A : Subalgebra k K) (hA : IsFractionSubalgebra A)
    (S : Subalgebra k K') (hAS : ∀ f ∈ A, i f ∈ S) (hvS : ∀ a, v a ∈ S) : IsFractionSubalgebra S := by
  intro x
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ fractionField S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA f
      refine ⟨i a, hAS a ha, i b, hAS b hb, (map_ne_zero_iff i i.toRingHom.injective).2 hb0, ?_⟩
      rw [map_div₀]
    · exact ⟨v a, hvS a, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩
  rw [hV.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

section
variable {w : SeminormPoint k K} (hw : w.R = ⊤)
include hw

theorem toFun_zero : w.v 0 = 0 :=
  (w.supp 0 (by rw [hw]; trivial)).2 (fun h => h.2.1 rfl)

theorem toFun_mul (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem toFun_add_le (x y : K) : w.v (x + y) ≤ max (w.v x) (w.v y) :=
  w.add x (by rw [hw]; trivial) y (by rw [hw]; trivial)

theorem toFun_inv (x : K) : w.v x⁻¹ = (w.v x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, toFun_zero hw, inv_zero]
  · have := toFun_mul hw x x⁻¹
    rw [mul_inv_cancel₀ hx, w.one] at this
    exact eq_inv_of_mul_eq_one_right this.symm

theorem toFun_div (x y : K) : w.v (x / y) = w.v x / w.v y := by
  rw [div_eq_mul_inv, toFun_mul hw, toFun_inv hw, div_eq_mul_inv]

theorem toFun_pow (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w.one]
  | succ n ih => rw [pow_succ, toFun_mul hw, ih, pow_succ]

theorem toFun_sum_le {α : Type*} (s : Finset α) (g : α → K) (t : ℝ) (ht : 0 ≤ t) (h : ∀ a ∈ s, w.v (g a) ≤ t) :
    w.v (∑ a ∈ s, g a) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, toFun_zero hw]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (toFun_add_le hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies

end TorusFractionField

section TorusLocalizationAtNormOne

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (w : SeminormPoint k K') (B : Subalgebra k K')

def localizationAtNormOne (hw : w.R = ⊤) (hB : ∀ x ∈ B, w.v x ≤ 1) : Subalgebra k K' where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, w.v b = 1 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb1, rfl⟩ ⟨c, hc, d, hd, hd1, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, by rw [toFun_mul hw, hb1, hd1, one_mul],
      by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb1, rfl⟩ ⟨c, hc, d, hd, hd1, rfl⟩
    have hb0 : b ≠ 0 := fun h => by rw [h, toFun_zero hw] at hb1; exact zero_ne_one hb1
    have hd0 : d ≠ 0 := fun h => by rw [h, toFun_zero hw] at hd1; exact zero_ne_one hd1
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      by rw [toFun_mul hw, hb1, hd1, one_mul], by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' c := ⟨algebraMap k K' c, B.algebraMap_mem c, 1, B.one_mem, w.one, by rw [div_one]⟩

variable {w B} (hw : w.R = ⊤) (hB : ∀ x ∈ B, w.v x ≤ 1)
include hw hB

theorem le_localizationAtNormOne : B ≤ localizationAtNormOne w B hw hB := fun x hx => ⟨x, hx, 1, B.one_mem, w.one, by rw [div_one]⟩

theorem toFun_le_one_of_mem_localizationAtNormOne {x : K'} (hx : x ∈ localizationAtNormOne w B hw hB) : w.v x ≤ 1 := by
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hx
  rw [toFun_div hw, hb1, div_one]
  exact hB a ha

theorem isUnitIn_localizationAtNormOne_iff {x : K'} (hx : x ∈ localizationAtNormOne w B hw hB) : IsUnitIn (localizationAtNormOne w B hw hB) x ↔ w.v x = 1 := by
  constructor
  · rintro ⟨_, hx0, hxi⟩
    have h1 := toFun_le_one_of_mem_localizationAtNormOne hw hB hx
    have h2 := toFun_le_one_of_mem_localizationAtNormOne hw hB hxi
    have hm : w.v x * w.v x⁻¹ = 1 := by rw [← toFun_mul hw, mul_inv_cancel₀ hx0, w.one]
    have h0 := w.nonneg x
    have h0' := w.nonneg x⁻¹
    nlinarith
  · intro h1
    obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hx
    have ha1 : w.v a = 1 := by rw [toFun_div hw, hb1, div_one] at h1; exact h1
    have ha0 : a ≠ 0 := fun h => by rw [h, toFun_zero hw] at ha1; exact zero_ne_one ha1
    have hb0 : b ≠ 0 := fun h => by rw [h, toFun_zero hw] at hb1; exact zero_ne_one hb1
    exact ⟨⟨a, ha, b, hb, hb1, rfl⟩, div_ne_zero ha0 hb0, ⟨b, hb, a, ha, ha1, by rw [inv_div]⟩⟩

theorem hasCenter_localizationAtNormOne : w.HasCenterOn (localizationAtNormOne w B hw hB) := by
  refine ⟨fun x _ => by rw [hw]; trivial, fun f hf => ⟨toFun_le_one_of_mem_localizationAtNormOne hw hB hf, ?_⟩⟩
  rw [isUnitIn_localizationAtNormOne_iff hw hB hf]
  have := toFun_le_one_of_mem_localizationAtNormOne hw hB hf
  constructor
  · intro h h'
    rw [h'] at h
    exact lt_irrefl _ h
  · intro h
    exact lt_of_le_of_ne this h

theorem isLocalSubalgebra_localizationAtNormOne : IsLocalSubalgebra (localizationAtNormOne w B hw hB) := by
  intro x hx
  by_cases h : w.v x = 1
  · exact Or.inl ((isUnitIn_localizationAtNormOne_iff hw hB hx).2 h)
  · right
    have hx1 : w.v x < 1 := lt_of_le_of_ne (toFun_le_one_of_mem_localizationAtNormOne hw hB hx) h
    have hm : (1 - x) ∈ localizationAtNormOne w B hw hB := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
    refine (isUnitIn_localizationAtNormOne_iff hw hB hm).2 (le_antisymm (toFun_le_one_of_mem_localizationAtNormOne hw hB hm) ?_)
    have := toFun_add_le hw (1 - x) x
    rw [sub_add_cancel, w.one] at this
    by_contra hc
    push_neg at hc
    exact absurd (this.trans (max_le hc.le hx1.le)) (by
      intro h'
      have := max_lt hc hx1
      linarith)

theorem maximalIdealNormBounded_localizationAtNormOne (hc : ∃ c < 1, ∀ a ∈ B, w.v a < 1 → w.v a ≤ c) : LocalCubeCharts.MaximalIdealNormBounded w (localizationAtNormOne w B hw hB) := by
  obtain ⟨c, hc1, hc⟩ := hc
  refine ⟨c, hc1, fun f hf => ?_⟩
  obtain ⟨hfR, hfU⟩ := hf
  have hv : w.v f ≠ 1 := fun h => hfU ((isUnitIn_localizationAtNormOne_iff hw hB hfR).2 h)
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hfR
  rw [toFun_div hw, hb1, div_one] at hv ⊢
  exact hc a ha (lt_of_le_of_ne (hB a ha) hv)

theorem localizationAtNormOne_le {R : Subalgebra k K'} (hR : w.HasCenterOn R) (hBR : B ≤ R) : localizationAtNormOne w B hw hB ≤ R := by
  rintro _ ⟨a, ha, b, hb, hb1, rfl⟩
  have hbR := hBR hb
  have hbU : IsUnitIn R b := by
    by_contra h
    have := ((hR.2 b hbR).2).2 h
    rw [hb1] at this
    exact lt_irrefl _ this
  rw [div_eq_mul_inv]
  exact R.mul_mem (hBR ha) hbU.2.2

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies

end TorusLocalizationAtNormOne

section TorusRadiusBounds

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

theorem exists_mvPolynomial_of_mem_adjoin (i : K →ₐ[k] K') (v : Fin s → K') (R₀ : Subalgebra k K) {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial (Fin s) K, (∀ d, P.coeff d ∈ R₀) ∧ x = MvPolynomial.eval₂ (i : K →+* K') v P := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C r, fun d => ?_, by rw [MvPolynomial.eval₂_C]; rfl⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hr
      · exact R₀.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by rw [MvPolynomial.eval₂_X]⟩
      rw [MvPolynomial.coeff_X']; split_ifs
      · exact R₀.one_mem
      · exact R₀.zero_mem
  | algebraMap r =>
    refine ⟨MvPolynomial.C (algebraMap k K r), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]; split_ifs
      · exact R₀.algebraMap_mem r
      · exact R₀.zero_mem
    · rw [MvPolynomial.eval₂_C]; exact (i.commutes r).symm
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact R₀.add_mem (hP d) (hQ d),
      by rw [MvPolynomial.eval₂_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun d => by
      rw [MvPolynomial.coeff_mul]; exact R₀.sum_mem fun p _ => R₀.mul_mem (hP _) (hQ _),
      by rw [MvPolynomial.eval₂_mul]⟩

section
variable {w : SeminormPoint k K'} (hw : w.R = ⊤)
include hw

theorem toFun_prod {α : Type*} (t : Finset α) (g : α → K') : w.v (∏ a ∈ t, g a) = ∏ a ∈ t, w.v (g a) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, w.one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul hw, ih]
end

variable {η : SeminormPoint k K} {η' : SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem toFun_eval_le (hg : IsGaussExtension i v c η η') (hR' : η'.R = ⊤) (hc0 : ∀ a, 0 ≤ c a)
    (P : MvPolynomial (Fin s) K) (t : ℝ) (ht : 0 ≤ t) (h : ∀ d, η.v (P.coeff d) * radiusPow c d ≤ t) :
    η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) ≤ t := by
  rw [MvPolynomial.eval₂_eq]
  refine toFun_sum_le hR' _ _ t ht fun d _ => ?_
  rw [toFun_mul hR', toFun_prod hR']
  have e1 : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hg.1.2 _).symm
  have e2 : ∏ a ∈ d.support, η'.v (v a ^ d a) = radiusPow c d := by
    unfold radiusPow Finsupp.prod
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [toFun_pow hR', hg.2.2.1]
  rw [e1, e2]; exact h d

theorem radiusPow_nonneg (hc0 : ∀ a, 0 ≤ c a) (d : Fin s →₀ ℕ) : 0 ≤ radiusPow c d :=
  Finset.prod_nonneg fun a _ => pow_nonneg (hc0 a) _

theorem radiusPow_le_one (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∀ a, c a ≤ 1) (d : Fin s →₀ ℕ) : radiusPow c d ≤ 1 :=
  Finset.prod_le_one (fun a _ => pow_nonneg (hc0 a) _) fun a _ => pow_le_one₀ (hc0 a) (hc1 a)

theorem exists_bound_of_lt_one {α : Type*} (t : Finset α) (g : α → ℝ) : ∃ m < 1, 0 ≤ m ∧ ∀ a ∈ t, g a < 1 → g a ≤ m := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, le_rfl, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a t _ ih =>
    obtain ⟨m, hm1, hm0, hm⟩ := ih
    by_cases hga : g a < 1
    · refine ⟨max m (g a), max_lt hm1 hga, le_max_of_le_left hm0, fun b hb hgb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact le_max_right _ _
      · exact le_max_of_le_left (hm b hb hgb)
    · refine ⟨m, hm1, hm0, fun b hb hgb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd hgb hga
      · exact hm b hb hgb

theorem radiusPow_le_of_lt_one {c₁ : ℝ} (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∀ a, c a ≤ 1) (hm : ∀ a, c a < 1 → c a ≤ c₁)
    (d : Fin s →₀ ℕ) (h : radiusPow c d < 1) : radiusPow c d ≤ c₁ := by
  classical
  unfold radiusPow Finsupp.prod at h ⊢
  by_contra hne
  have hall : ∀ a ∈ d.support, c a = 1 := by
    intro a ha
    by_contra hca
    have hlt : c a < 1 := lt_of_le_of_ne (hc1 a) hca
    apply hne
    rw [← Finset.mul_prod_erase _ _ ha]
    have hp : ∏ x ∈ d.support.erase a, c x ^ d x ≤ 1 :=
      Finset.prod_le_one (fun x _ => pow_nonneg (hc0 x) _) fun x _ => pow_le_one₀ (hc0 x) (hc1 x)
    have hda : d a ≠ 0 := Finsupp.mem_support_iff.1 ha
    calc c a ^ d a * ∏ x ∈ d.support.erase a, c x ^ d x ≤ c a ^ d a * 1 :=
          mul_le_mul_of_nonneg_left hp (pow_nonneg (hc0 a) _)
      _ = c a ^ d a := mul_one _
      _ ≤ c a := pow_le_of_le_one (hc0 a) (hc1 a) hda
      _ ≤ c₁ := hm a hlt
  rw [Finset.prod_congr rfl fun a ha => show c a ^ d a = 1 by rw [hall a ha, one_pow],
    Finset.prod_const_one] at h
  exact lt_irrefl _ h

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies

end TorusRadiusBounds

section LeastLocalSubalgebra

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
variable {η : SeminormPoint k K} {η' : SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ}

theorem exists_least_isLocalSubalgebra_of_isGaussExtension (hg : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR : η.R = ⊤) (hR' : η'.R = ⊤)
    (R₀ : Subalgebra k K) (hcen : η.HasCenterOn R₀) (hM : LocalCubeCharts.MaximalIdealNormBounded η R₀) :
    ∃ R₀' : Subalgebra k K', Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v) ≤ R₀' ∧ IsLocalSubalgebra R₀' ∧
      η'.HasCenterOn R₀' ∧ LocalCubeCharts.MaximalIdealNormBounded η' R₀' ∧
      ∀ R : Subalgebra k K', η'.HasCenterOn R → i '' (R₀ : Set K) ⊆ R → (∀ a, v a ∈ R) → R₀' ≤ R := by
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  have hc1 : ∀ a, c a ≤ 1 := fun a => (hc a).2
  set B := Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v)
  have hB : ∀ x ∈ B, η'.v x ≤ 1 := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := exists_mvPolynomial_of_mem_adjoin i v R₀ hx
    refine toFun_eval_le hg hR' hc0 P 1 zero_le_one fun d => ?_
    have h1 := (hcen.2 _ (hP d)).1
    have h2 := radiusPow_le_one hc0 hc1 d
    have h3 := η.nonneg (P.coeff d)
    nlinarith [radiusPow_nonneg hc0 d]
  refine ⟨localizationAtNormOne η' B hR' hB, le_localizationAtNormOne hR' hB, isLocalSubalgebra_localizationAtNormOne hR' hB, hasCenter_localizationAtNormOne hR' hB, ?_, ?_⟩
  · apply maximalIdealNormBounded_localizationAtNormOne hR' hB
    obtain ⟨c₀, hc₀1, hc₀⟩ := hM
    obtain ⟨c₁, hc₁1, hc₁0, hc₁⟩ := exists_bound_of_lt_one (Finset.univ : Finset (Fin s)) c
    refine ⟨max c₀ c₁, max_lt hc₀1 hc₁1, fun x hx hx1 => ?_⟩
    obtain ⟨P, hP, rfl⟩ := exists_mvPolynomial_of_mem_adjoin i v R₀ hx
    refine toFun_eval_le hg hR' hc0 P _ (le_max_of_le_right hc₁0) fun d => ?_
    have hterm := hg.2.2.2 P (fun d => by rw [hR]; trivial) d
    have hlt : η.v (P.coeff d) * radiusPow c d < 1 := lt_of_le_of_lt hterm hx1
    have h1 := (hcen.2 _ (hP d)).1
    have h2 := radiusPow_le_one hc0 hc1 d
    have h3 := η.nonneg (P.coeff d)
    have h4 := radiusPow_nonneg hc0 d
    by_cases hv1 : η.v (P.coeff d) < 1
    · have hnu : P.coeff d ∈ nonUnitsIn R₀ := ⟨hP d, ((hcen.2 _ (hP d)).2).1 hv1⟩
      have := hc₀ _ hnu
      have : η.v (P.coeff d) * radiusPow c d ≤ c₀ := by nlinarith
      exact this.trans (le_max_left _ _)
    · have he : η.v (P.coeff d) = 1 := le_antisymm h1 (not_lt.1 hv1)
      rw [he, one_mul] at hlt ⊢
      exact (radiusPow_le_of_lt_one hc0 hc1 (fun a ha => hc₁ a (Finset.mem_univ a) ha) d hlt).trans (le_max_right _ _)
  · intro R hR hiR hvR
    refine localizationAtNormOne_le hR' hB hR ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ (hx | ⟨a, rfl⟩)
    · exact hiR hx
    · exact hvR a

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies

end LeastLocalSubalgebra

section RenameFinOne

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

section
variable {σ σ' : Type} (e : σ ≃ σ')

theorem coeff_rename_equivMapDomain (F : MvPowerSeries σ K') (d : σ' →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext j
    obtain ⟨a, rfl⟩ := e.surjective j
    rw [show e a = e.toEmbedding a from rfl, Finsupp.embDomain_apply_self]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_rename_iff (S : Set K') (F : MvPowerSeries σ K') :
    HasCoeffsIn S (rename e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    rwa [coeff_rename_equivMapDomain, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm,
      Finsupp.equivMapDomain_refl] at this
  · intro h d
    rw [coeff_rename_equivMapDomain]
    exact h _

theorem constantCoeff_rename (F : MvPowerSeries σ K') :
    constantCoeff (rename e F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rename_equivMapDomain,
    ← coeff_zero_eq_constantCoeff_apply]
  congr 1

theorem rename_symm_rename (F : MvPowerSeries σ K') : rename e.symm (rename e F) = F := by
  show (renameEquiv K' e).symm (renameEquiv K' e F) = F
  exact AlgEquiv.symm_apply_apply _ _

end

noncomputable def renameUnitToFinOne : MvPowerSeries Unit K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin 1) K' :=
  (rename (R := K') (finOneEquiv.symm : Unit → Fin 1)).restrictScalars (⊥ : Subfield k)

theorem renameUnitToFinOne_apply (F : MvPowerSeries Unit K') :
    renameUnitToFinOne (k := k) F = rename (finOneEquiv.symm : Unit → Fin 1) F := rfl

noncomputable def compRenameFinOne (τ' : PowerSeriesHom k K' Unit) : PowerSeriesHom k K' (Fin 1) := renameUnitToFinOne.comp τ'

theorem compRenameFinOne_apply (τ' : PowerSeriesHom k K' Unit) (f : K') :
    compRenameFinOne τ' f = rename (finOneEquiv.symm : Unit → Fin 1) (τ' f) := rfl

theorem compRenameFinOne_eq_C_of_eq_C (τ' : PowerSeriesHom k K' Unit) {x : K'} (h : τ' x = C x) : compRenameFinOne τ' x = C x := by
  rw [compRenameFinOne_apply, h, rename_C]

theorem compRenameFinOne_eq_C_mul_one_add_X (τ' : PowerSeriesHom k K' Unit) {x : K'} (h : τ' x = C x * (1 + X ())) :
    compRenameFinOne τ' x = C x * (1 + X 0) := by
  rw [compRenameFinOne_apply, h, map_mul, map_add, map_one, rename_C, rename_X]
  rfl

theorem preserves_compRenameFinOne_iff (τ' : PowerSeriesHom k K' Unit) (R : Subalgebra k K') :
    Preserves (compRenameFinOne τ') R ↔ Preserves τ' R := by
  unfold Preserves
  simp only [compRenameFinOne_apply, hasCoeffsIn_rename_iff]

theorem isUnitMultiple_compRenameFinOne_iff (τ' : PowerSeriesHom k K' Unit) (R : Subalgebra k K') (m : K') :
    IsUnitMultiple R (compRenameFinOne τ') m ↔ IsUnitMultiple R τ' m := by
  constructor
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv u, (hasCoeffsIn_rename_iff _ _ _).2 hu,
      by rw [constantCoeff_rename, hu1], ?_⟩
    have := congrArg (rename (R := K') finOneEquiv) he
    rw [compRenameFinOne_apply, map_mul, rename_C] at this
    rw [← this]
    exact (rename_symm_rename finOneEquiv.symm (τ' m)).symm
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv.symm u, (hasCoeffsIn_rename_iff _ _ _).2 hu,
      by rw [constantCoeff_rename, hu1], ?_⟩
    rw [compRenameFinOne_apply, he, map_mul, rename_C]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.OneVariableFamilies

end RenameFinOne
