module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RenamePresentation

@[expose] public section

section LogCoordUnitMultiples

section LocalizationOfAdjoin

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isFractionSubalgebra_adjoin_of_adjoin_eq_top {S : Set K} (h : IntermediateField.adjoin k S = ⊤) : IsFractionSubalgebra (Algebra.adjoin k S) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k S := by
    rw [h]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases h0 : s = 0
  · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
    rw [h0, div_zero, zero_div]
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isLocalizationOf_adjoin_image_union {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {A R : Subalgebra k K}
    (h : IsLocalizationOf A R) (E : Set K') :
    IsLocalizationOf (Algebra.adjoin k (i '' (A : Set K) ∪ E)) (Algebra.adjoin k (i '' (R : Set K) ∪ E)) := by
  set A' := Algebra.adjoin k (i '' (A : Set K) ∪ E)
  set B := Algebra.adjoin k (i '' (R : Set K) ∪ E)
  have hAB : A' ≤ B := Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h.1))
  refine ⟨hAB, ?_⟩
  let S : Subalgebra k K' :=
    { carrier := {x | ∃ a ∈ A', ∃ b ∈ A', IsUnitIn B b ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbu, rfl⟩ ⟨a', ha', b', hb', hbu', rfl⟩
        exact ⟨a * a', A'.mul_mem ha ha', b * b', A'.mul_mem hb hb', isUnitIn_mul hbu hbu',
          by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hbu, rfl⟩ ⟨a', ha', b', hb', hbu', rfl⟩
        exact ⟨a * b' + b * a', A'.add_mem (A'.mul_mem ha hb') (A'.mul_mem hb ha'), b * b',
          A'.mul_mem hb hb', isUnitIn_mul hbu hbu', by rw [div_add_div _ _ hbu.2.1 hbu'.2.1]⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap k K' c, A'.algebraMap_mem c, 1, A'.one_mem, isUnitIn_one B, by rw [div_one]⟩ }
  have hBS : B ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro e (⟨r, hr, rfl⟩ | he)
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h.2 r hr
      refine ⟨i a, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), i b,
        Algebra.subset_adjoin (Or.inl ⟨b, hb, rfl⟩),
        ⟨Algebra.subset_adjoin (Or.inl ⟨b, h.1 hb, rfl⟩), by simpa using hbu.2.1, ?_⟩, by rw [map_div₀]⟩
      rw [← map_inv₀]
      exact Algebra.subset_adjoin (Or.inl ⟨b⁻¹, hbu.2.2, rfl⟩)
    · exact ⟨e, Algebra.subset_adjoin (Or.inr he), 1, A'.one_mem, isUnitIn_one B, by rw [div_one]⟩
  intro x hx
  exact hBS hx

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end LocalizationOfAdjoin

section LogCoordUnitMultiples

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem logCoord_mem {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) (i : Fin C₁.r) : C₁.x i ∈ C₁.R := by
  have : C₁.x i ∈ nonUnitsIn C₁.R := by rw [C₁.maxl]; exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  exact this.1

theorem prod_logCoord_mem {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) : ∏ i, C₁.x i ∈ C₁.R :=
  C₁.R.prod_mem fun i _ => logCoord_mem C₁ i

section
variable {K' : Type u} [Field K'] [Algebra k K']

theorem map_mem_of_isLocalizationOf_of_hasCenter {A R : Subalgebra k K} (hA : IsLocalizationOf A R) {η : SeminormPoint k K} {η' : SeminormPoint k K'} (i : K →ₐ[k] K')
    (hcen : η.HasCenterOn R) (hres : ∀ f, η.v f = η'.v (i f)) {S : Subalgebra k K'} (hS : η'.HasCenterOn S)
    (hAS : ∀ a ∈ A, i a ∈ S) : ∀ f ∈ R, i f ∈ S := by
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hA.2 f hf
  have h1 : η'.v (i b) = 1 := by rw [← hres]; exact apply_eq_one_of_isUnitIn hcen hbu
  have h2 := isUnitIn_of_valuation_eq_one hS (hAS b hb) h1
  rw [map_div₀, div_eq_mul_inv]
  exact S.mul_mem (hAS a ha) h2.2.2

theorem isMonomial_map_of_mem_monomials (hRS : RegularChartLogCoord k) {η' : SeminormPoint k K'} (C₁ : LogRegularLocalRing η') {R : Subalgebra k K} (i : K →ₐ[k] K')
    (hiR : ∀ f ∈ R, i f ∈ C₁.R) {p a : K} (hp : C₁.IsMonomial (i p)) (hpR : p ∈ R) (ha : a ∈ monomials (principalIdeal p) R) :
    C₁.IsMonomial (i a) := by
  have hiff := (hRS.mon C₁).2.1
  obtain ⟨haR, ha0, hsub⟩ := ha
  have hp1 : p ∈ radicalIn R {a} := hsub (Submodule.subset_span rfl)
  obtain ⟨n, hn⟩ := hp1.2
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hr' : p ^ n = (r : K) * a := by rw [← hr]; rfl
  have hmp := (hiff (i p) (hiR p hpR)).1 hp
  have hx1 : ∏ j, C₁.x j ∈ radicalIn C₁.R {i p} := hmp.2.2 (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hx1.2
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hN
  have hs' : (∏ j, C₁.x j) ^ N = (s : K') * i p := by rw [← hs]; rfl
  refine (hiff (i a) (hiR a haR)).2 ⟨hiR a haR, by simpa using ha0, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hy
  have ht' : y = (t : K') * ∏ j, C₁.x j := by rw [← ht]; rfl
  refine ⟨by rw [ht']; exact C₁.R.mul_mem t.2 (prod_logCoord_mem C₁), N * n, ?_⟩
  have e : y ^ (N * n) = ((t : K') ^ (N * n) * (s : K') ^ n * i (r : K)) * i a := by
    rw [ht', mul_pow, pow_mul (∏ j, C₁.x j), hs', mul_pow, ← map_pow, hr', map_mul]; ring
  rw [e]
  show _ ∈ (Submodule.span C₁.R {i a} : Set K')
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨_, C₁.R.mul_mem (C₁.R.mul_mem (C₁.R.pow_mem t.2 _) (C₁.R.pow_mem s.2 _)) (hiR _ r.2)⟩, rfl⟩

end

section
variable {S : Subalgebra k K} {τ : PowerSeriesHom k K σ}

theorem isUnitMultiple_mul {x y : K} (hx : IsUnitMultiple (S : Set K) τ x) (hy : IsUnitMultiple (S : Set K) τ y) :
    IsUnitMultiple (S : Set K) τ (x * y) := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  obtain ⟨u', hu', hu1', hux'⟩ := hy
  exact ⟨u * u', hasCoeffsIn_mul hu hu', by rw [map_mul, hu1, hu1', one_mul],
    by rw [map_mul, hux, hux', map_mul]; ring⟩

theorem isUnitMultiple_one : IsUnitMultiple (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs; exact S.one_mem; exact S.zero_mem, map_one _,
    by rw [map_one, map_one, one_mul]⟩

theorem isUnitMultiple_inv (hSA : PowerSeriesMapProperties k) {x : K} (hx0 : x ≠ 0) (hx : IsUnitMultiple (S : Set K) τ x) :
    IsUnitMultiple (S : Set K) τ x⁻¹ := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  have hU : IsUnitIn S (constantCoeff u) := by rw [hu1]; exact isUnitIn_one S
  obtain ⟨hui, huu⟩ := hSA.coefIn_inv hu hU
  refine ⟨u⁻¹, hui, ?_, ?_⟩
  · have := congrArg constantCoeff huu
    rw [map_mul, hu1, one_mul, map_one] at this
    exact this
  · have h1 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h2 : τ x * (C x⁻¹ * u⁻¹) = 1 := by
      rw [hux, show C x * u * (C x⁻¹ * u⁻¹) = C (x * x⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hx0, huu, map_one, one_mul]
    calc τ x⁻¹ = τ x⁻¹ * (τ x * (C x⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = (τ x * τ x⁻¹) * (C x⁻¹ * u⁻¹) := by ring
      _ = C x⁻¹ * u⁻¹ := by rw [h1, one_mul]

theorem isUnitMultiple_pow {x : K} (hx : IsUnitMultiple (S : Set K) τ x) (n : ℕ) : IsUnitMultiple (S : Set K) τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitMultiple_one
  | succ n ih => rw [pow_succ]; exact isUnitMultiple_mul ih hx

theorem isUnitMultiple_zpow (hSA : PowerSeriesMapProperties k) {x : K} (hx0 : x ≠ 0) (hx : IsUnitMultiple (S : Set K) τ x) (n : ℤ) :
    IsUnitMultiple (S : Set K) τ (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitMultiple_pow hx m
  · rw [zpow_neg, zpow_natCast]; exact isUnitMultiple_inv hSA (pow_ne_zero _ hx0) (isUnitMultiple_pow hx m)

theorem isUnitMultiple_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitMultiple (S : Set K) τ (f i)) :
    IsUnitMultiple (S : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitMultiple_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMultiple_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitMultiple_mono {S' : Subalgebra k K} (hSS : S ≤ S') {x : K} (hx : IsUnitMultiple (S : Set K) τ x) :
    IsUnitMultiple (S' : Set K) τ x := by
  obtain ⟨u, hu, hu1, hux⟩ := hx
  exact ⟨u, fun d => hSS (hu d), hu1, hux⟩

theorem hasCoeffsIn_of_isUnitMultiple {x : K} (hxS : x ∈ S) (hx : IsUnitMultiple (S : Set K) τ x) :
    HasCoeffsIn (S : Set K) (τ x) := by
  obtain ⟨u, hu, -, hux⟩ := hx
  intro d
  rw [hux, coeff_C_mul]
  exact S.mul_mem hxS (hu d)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end LogCoordUnitMultiples

end LogCoordUnitMultiples

section ExtensionFixingMaps

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem adjoin_image_union_eq_top {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {A : Subalgebra k K} (hA : IsFractionSubalgebra A) (E : Set K')
    (hE : Set.range v ⊆ E) : IntermediateField.adjoin k (i '' (A : Set K) ∪ E) = ⊤ := by
  rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hA f
    rw [map_div₀]
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, ha, rfl⟩))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨b, hb, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (hE ⟨a, rfl⟩))

theorem fg_adjoin_image_union (i : K →ₐ[k] K') {A : Subalgebra k K} (hA : A.FG) {E : Set K'} (hE : E.Finite) :
    (Algebra.adjoin k (i '' (A : Set K) ∪ E)).FG := by
  obtain ⟨s, rfl⟩ := hA
  have e : Algebra.adjoin k (i '' ((Algebra.adjoin k (s : Set K) : Subalgebra k K) : Set K) ∪ E) =
      Algebra.adjoin k (i '' (s : Set K) ∪ E) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨f, hf, rfl⟩ | he)
      · have : i f ∈ (Algebra.adjoin k (s : Set K)).map i := ⟨f, hf, rfl⟩
        rw [AlgHom.map_adjoin] at this
        exact Algebra.adjoin_mono Set.subset_union_left this
      · exact Algebra.subset_adjoin (Or.inr he)
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono Algebra.subset_adjoin))
  rw [e]
  exact ⟨(s.finite_toSet.image i |>.union hE).toFinset, by rw [Set.Finite.coe_toFinset]⟩

section
variable (i : K →ₐ[k] K') (B : Subalgebra k K') {R : Subalgebra k K} (hiB : ∀ f ∈ R, i f ∈ B)
include hiB

theorem isUnitMultiple_map_of_isExtensionFixing {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom k K' σ} (h : IsExtensionFixing i v τ τ') {a : K}
    (ha : IsUnitMultiple (R : Set K) τ a) : IsUnitMultiple (B : Set K') τ' (i a) := by
  obtain ⟨u, hu, hu1, hua⟩ := ha
  refine ⟨MvPowerSeries.map (i : K →+* K') u, fun d => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact hiB _ (hu d)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  · ext d; rw [h.1, hua, coeff_C_mul, coeff_C_mul, coeff_map, map_mul]; rfl

theorem hasCoeffsIn_map_of_isExtensionFixing {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom k K' σ} (h : IsExtensionFixing i v τ τ')
    (hk : Preserves τ (R : Set K)) : ∀ f ∈ R, HasCoeffsIn (B : Set K') (τ' (i f)) := by
  intro f hf d; rw [h.1]; exact hiB _ (hk f hf d)

theorem hasCoeffsIn_map_of_isTorusOfVariable {s : ℕ} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom k K' Unit} (h : IsTorusOfVariable i v b τ') :
    ∀ f ∈ R, HasCoeffsIn (B : Set K') (τ' (i f)) := by
  classical
  intro f hf d; rw [h.1, coeff_C]; split_ifs
  · exact hiB f hf
  · exact B.zero_mem

theorem isUnitMultiple_map_of_isTorusOfVariable {s : ℕ} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom k K' Unit} (h : IsTorusOfVariable i v b τ') (a : K) :
    IsUnitMultiple (B : Set K') τ' (i a) := ⟨1, fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact B.one_mem
  · exact B.zero_mem, map_one _, by rw [h.1, mul_one]⟩

end

theorem isUnitMultiple_var_of_isExtensionFixing {v : ι → K'} {i : K →ₐ[k] K'} (B : Subalgebra k K') {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom k K' σ}
    (h : IsExtensionFixing i v τ τ') (t : ι) : IsUnitMultiple (B : Set K') τ' (v t) := ⟨1, fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact B.one_mem
  · exact B.zero_mem, map_one _, by rw [h.2, mul_one]⟩

theorem isUnitMultiple_var_of_isTorusOfVariable {s : ℕ} {v : Fin s → K'} {i : K →ₐ[k] K'} (B : Subalgebra k K') {b : Fin s} {τ' : PowerSeriesHom k K' Unit}
    (h : IsTorusOfVariable i v b τ') (t : Fin s) : IsUnitMultiple (B : Set K') τ' (v t) := by
  classical
  by_cases hb : t = b
  · refine ⟨1 + X (), fun d => ?_, by simp, by rw [h.2, if_pos hb]⟩
    rw [map_add, coeff_one, coeff_X]; split_ifs
    · exact B.add_mem B.one_mem B.one_mem
    · exact B.add_mem B.one_mem B.zero_mem
    · exact B.add_mem B.zero_mem B.one_mem
    · exact B.add_mem B.zero_mem B.zero_mem
  · exact ⟨1, fun d => by
      rw [coeff_one]; split_ifs
      · exact B.one_mem
      · exact B.zero_mem, map_one _, by rw [h.2, if_neg hb, mul_one]⟩

theorem preserves_adjoin_image_union (hK : PreservationProperties k) (hSA : PowerSeriesMapProperties k) {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (hv0 : ∀ t, v t ≠ 0)
    {R : Subalgebra k K} {p : K} {E : Set K'}
    (hE : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (τ' : PowerSeriesHom k K' σ) (h1 : ∀ f ∈ R, HasCoeffsIn ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') (τ' (i f)))
    (h2 : ∀ a ∈ monomials (principalIdeal p) R, IsUnitMultiple ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') τ' (i a))
    (h3 : ∀ t, IsUnitMultiple ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') τ' (v t)) :
    Preserves τ' ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') := by
  intro f hf
  refine hK.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) τ' ?_ f hf
  rintro _ (⟨g, hg, rfl⟩ | he)
  · exact h1 g hg
  · rename_i e
    obtain ⟨a, ha, b, hb, n, rfl⟩ := hE e he
    refine hasCoeffsIn_of_isUnitMultiple (Algebra.subset_adjoin (Or.inr he)) ?_
    have hb0 : i b ≠ 0 := by simpa using hb.2.1
    rw [div_eq_mul_inv]
    refine isUnitMultiple_mul (isUnitMultiple_mul (h2 a ha) (isUnitMultiple_inv hSA hb0 (h2 b hb))) ?_
    exact isUnitMultiple_prod _ _ fun t _ => isUnitMultiple_zpow hSA (hv0 t) (h3 t) _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end ExtensionFixingMaps

section MonomialElements

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem isUnitMultiple_rename (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) {S : Set K} {m : K} (h : IsUnitMultiple S τ m) : IsUnitMultiple S (rename e τ) m := by
  obtain ⟨u, hu, hu1, hm⟩ := h
  refine ⟨renameEquiv K e u, (hasCoeffsIn_renameEquiv_iff e u S).2 hu, ?_, ?_⟩
  · rw [renameEquiv_eq_rename, constantCoeff_rename, hu1]
  · rw [rename_apply, hm, map_mul, renameEquiv_C]

theorem preservesRingAndMonomials_rename {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) (e : σ ≃ σ') (τ : PowerSeriesHom k K σ) (h : C₁.PreservesRingAndMonomials τ) : C₁.PreservesRingAndMonomials (rename e τ) :=
  ⟨(preserves_rename_iff e τ _).2 h.1, fun i => isUnitMultiple_rename e τ (h.2 i)⟩

theorem preserves_constMove (S : Subalgebra k K) : Preserves (constMove k σ : K → MvPowerSeries σ K) (S : Set K) := by
  classical
  intro f hf d
  rw [constant_apply_eq_C, coeff_C]
  split_ifs
  · exact hf
  · exact S.zero_mem

theorem isUnitMultiple_constMove (S : Subalgebra k K) (m : K) : IsUnitMultiple (S : Set K) (constMove k σ : K → MvPowerSeries σ K) m := by
  classical
  refine ⟨1, fun d => ?_, map_one _, by rw [constant_apply_eq_C, mul_one]⟩
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem preservesRingAndMonomials_constMove {η : SeminormPoint k K} (C₁ : LogRegularLocalRing η) : C₁.PreservesRingAndMonomials (constMove k σ : K → MvPowerSeries σ K) :=
  ⟨preserves_constMove C₁.R, fun i => isUnitMultiple_constMove C₁.R _⟩

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have : x = algebraMap A K ⟨x, hx⟩ := rfl
  rw [this]
  exact _root_.isIntegral_algebraMap

theorem normalization_le (hB : SubalgebraSpecProperties k) {A S : Subalgebra k K} (hS : IsNormal S) (hAS : A ≤ S) : GlobalPresentations.normalization A ≤ S := by
  rw [GlobalPresentations.normalization, Algebra.adjoin_le_iff]
  intro x hx
  apply hS
  rw [hB.normal_val]
  intro O hO hSO
  exact (hB.normal_val.1 hx) O hO (le_trans hAS hSO)

section
variable {η : SeminormPoint k K} (hRS : RegularChartLogCoord k) (C₁ : LogRegularLocalRing η)
include hRS

theorem isMonomial_one : C₁.IsMonomial 1 := ⟨0, by simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one]; exact isUnitIn_one _⟩

theorem isMonomial_mul {f g : K} (hf : C₁.IsMonomial f) (hg : C₁.IsMonomial g) : C₁.IsMonomial (f * g) := ((hRS.mon C₁).2.2.2.1 f g hf hg).1

theorem isMonomial_inv {f : K} (hf : C₁.IsMonomial f) : C₁.IsMonomial f⁻¹ := ((hRS.mon C₁).2.2.2.1 f f hf hf).2.1

theorem isMonomial_pow {f : K} (hf : C₁.IsMonomial f) (n : ℕ) : C₁.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_one hRS C₁
  | succ n ih => rw [pow_succ]; exact isMonomial_mul hRS C₁ ih hf

theorem isMonomial_zpow {f : K} (hf : C₁.IsMonomial f) (n : ℤ) : C₁.IsMonomial (f ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isMonomial_pow hRS C₁ hf m
  · rw [zpow_neg, zpow_natCast]; exact isMonomial_inv hRS C₁ (isMonomial_pow hRS C₁ hf m)

theorem isMonomial_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C₁.IsMonomial (f i)) : C₁.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_one hRS C₁
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isMonomial_mul hRS C₁ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end MonomialElements

section UnitMultipleOfMonomials

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.DirectionConclusionOfBallInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_radicalIn_of_isUnitMultiple {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {p : K} (hp : p ∈ R)
    (h : IsUnitMultiple (R : Set K) τ p) : HasCoeffsIn (radicalIn R {p}) (τ p) := by
  obtain ⟨u, hu, -, hup⟩ := h
  intro d
  rw [hup, coeff_C_mul]
  refine ⟨R.mul_mem hp (hu d), 1, ?_⟩
  rw [pow_one]
  show _ ∈ (Submodule.span R {p} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨_, hu d⟩, by rw [mul_comm]; rfl⟩

theorem isUnitMultiple_of_mem_monomials_principalIdeal (hK : PreservationProperties k) {R : Subalgebra k K} (hRpt : IsPoint R) {p : K} (hpR : p ∈ R) (hp0 : p ≠ 0)
    (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K) ∧ IsUnitMultiple (R : Set K) q.τ p) {a : K} (ha : a ∈ monomials (principalIdeal p) R) :
    IsUnitMultiple (R : Set K) q.τ a := by
  refine hK.kmono q.τ (πR := {p}) q.id0 hRpt hq.1 (by simpa using hpR) ⟨p, rfl, hp0⟩ ?_ ha.1 ha.2.1 ?_
  · intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact hasCoeffsIn_radicalIn_of_isUnitMultiple hpR hq.2
  · intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact ha.2.2 (Submodule.subset_span rfl)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.DirectionConclusionOfBallInvariant

end UnitMultipleOfMonomials

section LogRegularBlowupChart

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.DirectionConclusionOfBallInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_blowup_chart_logRegular_of_gaussExtension (hB : SubalgebraSpecProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hSA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hGaussBoundRules : GaussBoundRules k) (hRS : RegularChartLogCoord k) (hG : GaussExtensionProperties k)
    (hToricRefinement : ToricRefinement k) (hChartFromBlowup : ChartFromBlowup k) (hKN : KeepsNormalizationOfKeeps k)
    {η : SeminormPoint k K} {R A₀ : Subalgebra k K} (hA₀ : GlobalPresentations.IsAffineChart A₀) (hRA : IsLocalizationOf A₀ R) (hcen : η.HasCenterOn R)
    (hRpt : IsPoint R) (P : List (LocalPresentation k K)) {p : K} (hp : p ∈ nonUnitsIn R) (hp0 : p ≠ 0)
    (hkeeps : ∀ q ∈ P, Preserves q.τ R ∧ IsUnitMultiple R q.τ p) (hηtop : η.R = ⊤)
    {s : ℕ} (c : Fin s → ℝ) (hc : ∀ b, 0 < c b ∧ c b < 1)
    {K' : Type u} [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint k K')
    (hV : IsPureTranscendentalBy i v) (hGE : IsGaussExtension i v c η η')
    (C₁ : LogRegularLocalRing η') (hC₁ch : C₁.IsChart) (hDen : C₁.HasMonomialDenominators (Algebra.adjoin k (i '' (A₀ : Set K) ∪ Set.range v)))
    (hSp : C₁.IsAdaptedMonomial (i p)) (hSv : ∀ b, C₁.IsAdaptedMonomial (v b))
    (hKext : ∀ q ∈ P, ∀ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i v q.τ τ' → C₁.PreservesRingAndMonomials τ')
    (hKtor : ∀ b (τ' : PowerSeriesHom k K' Unit), IsTorusOfVariable i v b τ' → C₁.PreservesRingAndMonomials τ')
    {I : Type} (αI : I → PowerSeriesHom k K Unit) (ℓI : I → Fin s) (Q : I → Prop) (hαmv : ∀ a, IsConstantCoeffSection (αI a))
    (hax : ∀ a (α' : PowerSeriesHom k K' Unit), IsExtensionFixing i v (αI a) α' → C₁.PreservesRingAndMonomials (rescaleFamily (fun _ => v (ℓI a)) α') ∧
      (Q a → MovesVisibly C₁.R (Set.range C₁.x) (rescaleFamily (fun _ => v (ℓI a)) α')))
    (R' : Subalgebra k K') (E : Set K') (hEfin : E.Finite) (hEv : Set.range v ⊆ E)
    (hE : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'spec : R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (i '' (R : Set K) ∪ E))))
    (hR'cen : η'.HasCenterOn R') :
    ∃ (T : Set K') (j : K') (C : LogRegularLocalRing η'), T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧
      C.R ∈ spec (normalizedBlowupChart R' T j) ∧ (∀ m ∈ C.R, m ∈ monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
      (∀ q ∈ P, ∀ τ' : PowerSeriesHom k K' (Fin q.N), IsExtensionFixing i v q.τ τ' → Preserves τ' (spanIn R' T) ∧ C.PreservesRingAndMonomials τ') ∧
      (∀ b (τ' : PowerSeriesHom k K' Unit), IsTorusOfVariable i v b τ' → Preserves τ' (spanIn R' T) ∧ C.PreservesRingAndMonomials τ') ∧
      ∀ a (α' : PowerSeriesHom k K' Unit), IsExtensionFixing i v (αI a) α' → C.PreservesRingAndMonomials (rescaleFamily (fun _ => v (ℓI a)) α') ∧
        (Q a → MovesVisibly C.R {m | C.IsMonomial m} (rescaleFamily (fun _ => v (ℓI a)) α')) := by
  classical
  have htop := hG.top hV hGE (fun a => (hc a).1)
  have hη'top : η'.R = ⊤ := htop.1.2 hηtop
  have hv0 : ∀ t, v t ≠ 0 := fun t => (htop.2 t).2.1
  have hres : ∀ f, η.v f = η'.v (i f) := hGE.1.2
  have hpR : p ∈ R := hp.1
  have hA₀frac : IsFractionSubalgebra A₀ := hA₀.2.1
  have hiC₁ : ∀ f ∈ R, i f ∈ C₁.R := map_mem_of_isLocalizationOf_of_hasCenter hRA i hcen hres C₁.cen
    (fun a ha => hDen.1 (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hMonE : ∀ e ∈ E, C₁.IsMonomial e := by
    intro e he
    obtain ⟨a, ha, b, hb, n, rfl⟩ := hE e he
    have h1 := isMonomial_map_of_mem_monomials hRS C₁ i hiC₁ hSp.1 hpR ha
    have h2 := isMonomial_map_of_mem_monomials hRS C₁ i hiC₁ hSp.1 hpR hb
    rw [div_eq_mul_inv]
    exact isMonomial_mul hRS C₁ (isMonomial_mul hRS C₁ h1 (isMonomial_inv hRS C₁ h2))
      (isMonomial_prod hRS C₁ _ _ fun t _ => isMonomial_zpow hRS C₁ (hSv t).1 _)
  obtain ⟨C₂, -, hC₂S, -, hC₁₂, hMon12, hSees12, hDen12, hKept12⟩ :=
    hToricRefinement η' C₁ hEfin.toFinset hη'top hC₁ch (fun ψ hψ => hMonE ψ (hEfin.mem_toFinset.1 hψ))
  set B0 := Algebra.adjoin k (i '' (R : Set K) ∪ E) with hB0
  have hiB : ∀ f ∈ R, i f ∈ B0 := fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)
  have hlocR' : IsLocalizationOf (GlobalPresentations.normalization B0) R' := (hB.spec_iff.1 hR'spec).2
  have hB0R' : B0 ≤ R' := le_trans (le_normalization B0) hlocR'.1
  have hEC₂ : ∀ e ∈ E, e ∈ C₂.R := fun e he =>
    (hC₂S e (hEfin.mem_toFinset.2 he)).2.1 (hR'cen.2 e (hB0R' (Algebra.subset_adjoin (Or.inr he)))).1
  have hB0C₂ : B0 ≤ C₂.R := by
    rw [hB0, Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | he)
    · exact hC₁₂ (hiC₁ f hf)
    · exact hEC₂ _ he
  have hR'C₂ : R' ≤ C₂.R :=
    le_of_hasCenter_of_isLocalizationOf hR'cen C₂.cen hlocR' (normalization_le hB (hB.pt C₂.pt).2.1 hB0C₂)
  set A₁ := Algebra.adjoin k (i '' (A₀ : Set K) ∪ Set.range v) with hA₁
  have hA₁R' : A₁ ≤ R' := by
    rw [hA₁, Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨t, rfl⟩)
    · exact hB0R' (hiB f (hRA.1 hf))
    · exact hB0R' (Algebra.subset_adjoin (Or.inr (hEv ⟨t, rfl⟩)))
  have hDenR' : C₂.HasMonomialDenominators R' := ⟨hR'C₂, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := (hDen12 _ hDen).2 f hf
    exact ⟨b, hA₁R' hb, hbm, hA₁R' hfb⟩⟩
  have hA₁frac : IsFractionSubalgebra A₁ := isFractionSubalgebra_adjoin_of_adjoin_eq_top (adjoin_image_union_eq_top hV hA₀frac (Set.range v) subset_rfl)
  set A₂ := Algebra.adjoin k (i '' (A₀ : Set K) ∪ E) with hA₂
  have hA₂fg : A₂.FG := fg_adjoin_image_union i hA₀.1 hEfin
  have hA₂frac : IsFractionSubalgebra A₂ := isFractionSubalgebra_adjoin_of_adjoin_eq_top (adjoin_image_union_eq_top hV hA₀frac E hEv)
  have hA₂loc : IsLocalizationOf A₂ B0 := isLocalizationOf_adjoin_image_union i hRA E
  have keepsR' : ∀ {σ : Type} [Finite σ] (τ' : PowerSeriesHom k K' σ), IsConstantCoeffSection τ' →
      (∀ f ∈ R, HasCoeffsIn (B0 : Set K') (τ' (i f))) → (∀ a ∈ monomials (principalIdeal p) R, IsUnitMultiple (B0 : Set K') τ' (i a)) →
      (∀ t, IsUnitMultiple (B0 : Set K') τ' (v t)) → Preserves τ' (R' : Set K') := by
    intro σ _ τ' hmv h1 h2 h3
    exact hKN τ' A₂ B0 R' hmv hA₂fg hA₂frac hA₂loc (preserves_adjoin_image_union hK hSA i v hv0 hE τ' h1 h2 h3) hR'spec
  let τb : Fin s → PowerSeriesHom k K' Unit := fun b => Classical.choose (exists_isTorusOfVariable hPowerSeriesHomExtensionLaws hV b)
  have hτb : ∀ b, IsTorusOfVariable i v b (τb b) := fun b => Classical.choose_spec (exists_isTorusOfVariable hPowerSeriesHomExtensionLaws hV b)
  have hτbmv : ∀ b, IsConstantCoeffSection (τb b) := fun b => isConstantCoeffSection_of_isTorusOfVariable hV (hτb b)
  let P' : List (LocalPresentation k K') := trivialPresentation k :: (P.map (extendPresentation hG hV) ++ List.ofFn (fun b => presentationOfMove (τb b) (hτbmv b)))
  set p' := i p * ∏ t, v t with hp'
  have hp'0 : p' ≠ 0 := mul_ne_zero ((map_ne_zero i).2 hp0) (Finset.prod_ne_zero_iff.2 fun t _ => hv0 t)
  have hp'R' : p' ∈ R' := R'.mul_mem (hB0R' (hiB p hpR))
    (R'.prod_mem fun t _ => hB0R' (Algebra.subset_adjoin (Or.inr (hEv ⟨t, rfl⟩))))
  have hP' : ∀ q ∈ P', Preserves q.τ R' ∧ IsUnitMultiple R' q.τ p' ∧ C₂.PreservesRingAndMonomials q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨preserves_constMove R', isUnitMultiple_constMove R' p', preservesRingAndMonomials_constMove C₂⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
      have hext := isExtensionFixing_extendPresentation hG hV q₀
      have hsc : ∀ a ∈ monomials (principalIdeal p) R, IsUnitMultiple (B0 : Set K') (extendPresentation hG hV q₀).τ (i a) := fun a ha =>
        isUnitMultiple_map_of_isExtensionFixing i B0 hiB hext (isUnitMultiple_of_mem_monomials_principalIdeal hK hRpt hpR hp0 q₀ (hkeeps q₀ hq₀) ha)
      refine ⟨keepsR' _ (extendPresentation hG hV q₀).id0 (hasCoeffsIn_map_of_isExtensionFixing i B0 hiB hext (hkeeps q₀ hq₀).1) hsc
        (isUnitMultiple_var_of_isExtensionFixing B0 hext), ?_, hKept12 _ (extendPresentation hG hV q₀).id0 (hKext q₀ hq₀ _ hext)⟩
      exact isUnitMultiple_mono hB0R' (isUnitMultiple_mul (isUnitMultiple_map_of_isExtensionFixing i B0 hiB hext (hkeeps q₀ hq₀).2)
        (isUnitMultiple_prod _ _ fun t _ => isUnitMultiple_var_of_isExtensionFixing B0 hext t))
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hq
      refine ⟨(preserves_rename_iff _ _ _).2 (keepsR' _ (hτbmv b) (hasCoeffsIn_map_of_isTorusOfVariable i B0 hiB (hτb b))
        (fun a _ => isUnitMultiple_map_of_isTorusOfVariable i B0 hiB (hτb b) a) (isUnitMultiple_var_of_isTorusOfVariable B0 (hτb b))), ?_,
        preservesRingAndMonomials_rename C₂ _ _ (hKept12 _ (hτbmv b) (hKtor b _ (hτb b)))⟩
      exact isUnitMultiple_rename _ _ (isUnitMultiple_mono hB0R' (isUnitMultiple_mul (isUnitMultiple_map_of_isTorusOfVariable i B0 hiB (hτb b) p)
        (isUnitMultiple_prod _ _ fun t _ => isUnitMultiple_var_of_isTorusOfVariable B0 (hτb b) t)))
  have hpu : IsUnitIn η'.R p' := by rw [hη'top]; exact isUnitIn_top hp'0
  have hfrac : ∀ f ∈ η'.R, ∃ b ∈ R', IsUnitIn η'.R b ∧ f * b ∈ R' := by
    intro f _
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₁frac f
    exact ⟨b, hA₁R' hb, by rw [hη'top]; exact isUnitIn_top hb0, by rw [div_mul_cancel₀ a hb0]; exact hA₁R' ha⟩
  have hgauss : ∀ f ∈ R', η'.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η' ((trivialPresentation k).τ f) := fun f _ => by rw [trivialPresentation_expansion, gauss_C]
  have hMp' : C₂.IsMonomial p' := hMon12 _ (isMonomial_mul hRS C₁ hSp.1 (isMonomial_prod hRS C₁ _ _ fun t _ => (hSv t).1))
  have hvp : η'.v (i p) < 1 := by rw [← hres]; exact ((hcen.2 p hpR).2.2 hp.2)
  have hpx : p' / ∏ j, C₂.x j ∈ C₂.R := by
    rw [hp', mul_div_right_comm]
    refine C₂.R.mul_mem ((hSees12 _ hSp).2.2 hvp) (C₂.R.prod_mem fun t _ => ?_)
    exact (hSees12 _ (hSv t)).2.1 (by rw [hGE.2.2.1 t]; exact (hc t).2.le)
  obtain ⟨T, s', z, j, C', hTfin, hTR, hjT, hj0, hpT, hkT, hs', hz, hC'R, hC₂z, hgen, hC'kept, -, ⟨hr, hxr⟩, -, hmono⟩ :=
    hChartFromBlowup η' η' R' P' (trivialPresentation k) C₂ p' hR'pt hR'cen hpu hfrac (List.mem_cons_self) hP' hη'top hgauss hDenR' hp'R' hMp' hpx
  have hgen' : IsGenericTranslate (fun f : K' => (C f : MvPowerSeries (Fin 0) K')) z C₂.R := by
    have e : (⇑(trivialPresentation k).τ : K' → MvPowerSeries (Fin 0) K') = fun f => C f := funext trivialPresentation_expansion
    rw [e] at hgen; exact hgen
  have hRR : C'.R = C₂.R := by rw [hC'R, eq_of_generic_translate_C hB hgen']
  refine ⟨T, j, C', hTfin, hTR, hjT, hj0, hpT, by rw [hC'R, ← hs']; exact hz, ?_, ?_, ?_, ?_⟩
  · intro m hm; rw [hC'R] at hm ⊢; exact hmono m hm
  · intro q hq τ' hτ'
    have hq' : extendPresentation hG hV q ∈ P' := List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hq))
    have e := isExtensionFixing_unique hV hτ' (isExtensionFixing_extendPresentation hG hV q)
    rw [e]; exact ⟨hkT _ hq', hC'kept _ hq'⟩
  · intro b τ' hτ'
    have hq' : presentationOfMove (τb b) (hτbmv b) ∈ P' := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨b, rfl⟩))
    have e := isTorusOfVariable_unique hV hτ' (hτb b)
    rw [e]
    exact ⟨(preserves_rename_iff _ _ _).1 (hkT _ hq'), preservesRingAndMonomials_of_rename C' _ _ (hC'kept _ hq')⟩
  · intro a α' hα'
    have hα'mv := isConstantCoeffSection_of_isExtensionFixing hV (hαmv a) hα'
    obtain ⟨τs, hτsmv, hτs⟩ := hGaussBoundRules.exists_deformation_eq_rescale α' (fun _ => v (ℓI a)) hα'mv
    have e : (⇑τs : K' → MvPowerSeries Unit K') = rescaleFamily (fun _ => v (ℓI a)) α' := funext hτs
    obtain ⟨hk1, hv1⟩ := hax a α' hα'
    rw [← e] at hk1 ⊢
    refine ⟨preservesRingAndMonomials_of_associated hRR hr hxr hτsmv (hKept12 τs hτsmv hk1), fun hQ => ?_⟩
    have hv2 := hv1 hQ
    rw [← e] at hv2
    refine movesVisibly_mono (le_trans hC₁₂ (le_of_eq hRR.symm)) ?_ hv2
    rintro _ ⟨l, rfl⟩
    exact isMonomial_of_associated hRR hr hxr (hMon12 _ (isMonomial_logCoord C₁ l))

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.DirectionConclusionOfBallInvariant

end LogRegularBlowupChart

section ChartsAlongAxesAfterGaussExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.DirectionConclusionOfBallInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
universe u

theorem exists_gt_one_mul_sq_lt_one {D m : ℝ} (hD : 1 ≤ D) (hm : 0 < m) (hlt : m * D ^ 3 < 1) :
    ∃ g cap : ℝ, 1 < g ∧ 0 < cap ∧ cap < 1 ∧ m * g * D ^ 2 = cap ∧ m ≤ 1 := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hD3 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD (by norm_num)
  have ha0 : 0 < m * D ^ 2 := mul_pos hm (by positivity)
  have ha1 : m * D ^ 2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD3 hm.le) hlt
  refine ⟨(1 + m * D ^ 2) / (2 * (m * D ^ 2)), (1 + m * D ^ 2) / 2, ?_, by positivity, by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · field_simp
  · nlinarith

theorem lt_and_mul_le_one_of_lt_mul {X m g D cap : ℝ} (hD : 1 ≤ D) (hm : 0 < m) (hg : 1 < g) (hcap : m * g * D ^ 2 = cap)
    (hcap1 : cap < 1) (hX : X < m * g) (hX0 : 0 < X) :
    X < cap ∧ D * X ≤ 1 ∧ ∀ Y, cap ≤ Y → D ^ 2 * X ≤ Y := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hmg : 0 < m * g := mul_pos hm (by linarith)
  have h1 : D ^ 2 * X < cap := by
    rw [← hcap, mul_comm (m * g)]
    exact mul_lt_mul_of_pos_left hX (by positivity)
  have h2 : D * X ≤ D ^ 2 * X := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ D) hX0.le) (by linarith : (0:ℝ) ≤ D - 1)]
  refine ⟨by nlinarith, by linarith, fun Y hY => by linarith⟩

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem of_chartsAlongAxesAfterGaussExtension (n : ℕ) (hChartsAlongAxes : ChartsAlongAxesAfterGaussExtension k n) (hToricRefinement : ToricRefinement k) (hChartFromBlowup : ChartFromBlowup k) (hKN : KeepsNormalizationOfKeeps k)
    (hRS : RegularChartLogCoord k) (hG : GaussExtensionProperties k) (hGaussBoundRules : GaussBoundRules k) (hB : SubalgebraSpecProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) :
    DirectionConclusionOfBallInvariant k n := by
  intro K _ _ j K₀ χ η R P p Γ _ σ α gen D m τ q hIn htr hr
  obtain ⟨hηtop, hFB⟩ := hr
  have data := hIn.data
  have hp0 : p ≠ 0 := data.p_unit.2.1
  obtain ⟨hτR, -, -, hpx, T₀, jτ, Nτ, -, hjτ, hj0τ, hpNj, hT₀, hloc₀⟩ := hIn.belowτ
  obtain ⟨A₀, hA₀, hspec⟩ := data.pt
  have hRA : IsLocalizationOf A₀ R := (hB.spec_iff.1 hspec).2
  have hpv : η.v p < 1 := (data.cen.2 p data.p_mem.1).2.2 data.p_mem.2
  have hSetup : TorusInvariantData K₀ χ η A₀ R P := ⟨hηtop, ⟨p, hp0, hpv⟩, hA₀.1, hA₀.2.1, hspec, data.cen, data.vars,
    data.exists_torus, data.fam⟩
  obtain ⟨g, cap, hg, hcap0, hcap1, hcap, hm1⟩ := exists_gt_one_mul_sq_lt_one hIn.D_ge hIn.m_pos hIn.m_lt
  let I := Σ γ, (σ γ).CoordinateIndex
  obtain ⟨s, c, ℓ', hc, hcl, hK'⟩ := hChartsAlongAxes K₀ χ η A₀ R P hSetup htr hFB {p} (by simpa using hp0.symm)
    I (fun x => σ x.1) (fun x => x.2) (fun x => α x.1 x.2) cap g (fun x => hIn.axis x.1 x.2) hcap0 hcap1 hg
  have hT : ∀ i, ∃ q' : LocalPresentation k K, IsInvariantUnderUnitPolydisc η q'.τ ∧ IsTorusFamily K₀ χ i q' := fun i => by
    obtain ⟨q', hq', ht⟩ := data.exists_torus i
    obtain ⟨S, hS⟩ := data.fam q' hq'
    exact ⟨q', hS.isInvariantUnderUnitPolydisc, ht⟩
  refine ⟨s, 0, c, fun γ l => ℓ' ⟨γ, l⟩, fun γ l => c (ℓ' ⟨γ, l⟩) < cap, ∅, hc, fun b hb => absurd hb (Set.notMem_empty b),
    ?_, ?_⟩
  · intro γ
    obtain ⟨l, hl⟩ := hIn.wit γ
    have hgen : gen γ l := by
      by_contra hng
      obtain ⟨h0, hχ⟩ := hIn.tor γ l hng
      have hf1 := isInvariantUnderUnitPolydisc_of_isTorusFamily hPowerSeriesHomExtensionLaws hGaussBoundRules K₀ χ data.vars η hT (α γ l) h0 hχ
      exact hl fun f hf => hGaussBoundRules.mono (hf1 f hf) (fun _ => ⟨hIn.m_pos.le, hm1⟩) le_rfl
    have hX := (hcl ⟨γ, l⟩).2 m hIn.m_pos hl
    obtain ⟨h1, h2, h3⟩ := lt_and_mul_le_one_of_lt_mul hIn.D_ge hIn.m_pos hg hcap hcap1 hX (hc _).1
    exact ⟨l, hgen, h1, h2, fun l' hl' => h3 _ (not_lt.1 hl')⟩
  · intro K' _ _ i v η' R' E hV hGE hEfin hEv hE hR'pt hR'spec hR'cen _
    obtain ⟨C₁, hch, hDen, hSees, hSv, hKext, hKtor, hax⟩ := hK' K' i v η' hV hGE
    obtain ⟨T, j', C, hTfin, hTR, hjT, hj0, hpT, hspecC, hmono, hext, htor, haxes⟩ :=
      exists_blowup_chart_logRegular_of_gaussExtension hB hPowerSeriesHomExtensionLaws hSA hK hGaussBoundRules hRS hG hToricRefinement hChartFromBlowup hKN hA₀ hRA data.cen data.pt P data.p_mem hp0 data.keeps hηtop c hc
        i v η' hV hGE C₁ hch hDen (hSees p (Finset.mem_singleton_self p)) hSv hKext
        (fun b τ' h => hKtor b τ' h.1 h.2) (fun x : I => α x.1 x.2) ℓ' (fun x : I => c (ℓ' x) < cap)
        (fun x : I => (hIn.axis x.1 x.2).1) hax R' E hEfin hEv hE hR'pt hR'spec hR'cen
    exact ⟨T, j', C, hTfin, hTR, hjT, hj0, hpT, hspecC, hmono, hext, htor, fun γ l α' h => haxes ⟨γ, l⟩ α' h⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.DirectionConclusionOfBallInvariant

end ChartsAlongAxesAfterGaussExtension
