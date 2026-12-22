module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators

@[expose] public section

section ConstantMove

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℤ) : IsUnitIn R (a ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow ha m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow ha m)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_top {f : K} (hf : f ≠ 0) : IsUnitIn (⊤ : Subalgebra k K) f :=
  ⟨Algebra.mem_top, hf, Algebra.mem_top⟩

theorem movesVisibly_mono {R S : Subalgebra k K} {M M' : Set K} {τ : K → MvPowerSeries σ K} (h : R ≤ S)
    (hM : M ⊆ M') (hv : MovesVisibly R M τ) : MovesVisibly S M' τ := by
  obtain ⟨d, hd, h1 | ⟨m, hm, hu⟩⟩ := hv
  · obtain ⟨f, hf, hu⟩ := h1
    exact ⟨d, hd, Or.inl ⟨f, h hf, isUnitIn_mono h hu⟩⟩
  · exact ⟨d, hd, Or.inr ⟨m, hM hm, isUnitIn_mono h hu⟩⟩

theorem seminormPoint_apply_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem apply_eq_one_of_isUnitIn {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {b : K}
    (hb : IsUnitIn R b) : w.v b = 1 := by
  have h1 := (hc.2 b hb.1).1
  have h2 : ¬ w.v b < 1 := fun h => ((hc.2 b hb.1).2.1 h) hb
  exact le_antisymm h1 (not_lt.1 h2)

theorem isUnitIn_of_valuation_eq_one {w : SeminormPoint k K} {S : Subalgebra k K} (hc : w.HasCenterOn S) {b : K} (hbS : b ∈ S)
    (hb : w.v b = 1) : IsUnitIn S b := by
  by_contra h
  have := (hc.2 b hbS).2.2 h
  linarith

theorem le_of_hasCenter_of_isLocalizationOf {w : SeminormPoint k K} {N R S : Subalgebra k K} (hR : w.HasCenterOn R) (hS : w.HasCenterOn S)
    (hN : IsLocalizationOf N R) (hNS : N ≤ S) : R ≤ S := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hN.2 x hx
  have h2 := isUnitIn_of_valuation_eq_one hS (hNS hb) (apply_eq_one_of_isUnitIn hR hbu)
  rw [div_eq_mul_inv]; exact S.mul_mem (hNS ha) h2.2.2

theorem eq_of_generic_translate_C (hB : SubalgebraSpecProperties k) {z ξ : Subalgebra k K}
    (h : IsGenericTranslate (fun f : K => (C f : MvPowerSeries σ K)) z ξ) :
    ξ = z := by
  classical
  have hsp := (hB.spec_iff.1 h.1).2
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hsp.2 x hx
    have hz : IsUnitIn z b := by
      obtain ⟨d, hd⟩ := (h.2 b hb).1 hbu
      by_cases h0 : d = 0
      · rw [h0, coeff_zero_C] at hd; exact hd
      · rw [coeff_C, if_neg h0] at hd; exact absurd rfl hd.2.1
    rw [div_eq_mul_inv]; exact z.mul_mem ha hz.2.2
  · exact hsp.1

theorem gauss_C (w : SeminormPoint k K) (f : K) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C f : MvPowerSeries σ K) = w.v f := by
  classical
  have hb : ∀ d, w.v (coeff d (C f : MvPowerSeries σ K)) ≤ w.v f := fun d => by
    rw [coeff_C]; split_ifs
    · exact le_rfl
    · rw [seminormPoint_apply_zero]; exact w.nonneg f
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  apply le_antisymm (ciSup_le hb)
  have hbdd : BddAbove (Set.range fun d => w.v (coeff d (C f : MvPowerSeries σ K))) :=
    ⟨w.v f, by rintro _ ⟨d, rfl⟩; exact hb d⟩
  exact le_ciSup_of_le hbdd 0 (by rw [coeff_zero_C])

noncomputable def constMove (k : Type u) [Field k] [Algebra k K] (σ : Type) : PowerSeriesHom k K σ :=
  ((Algebra.ofId K (MvPowerSeries σ K)).restrictScalars k).restrictScalars (⊥ : Subfield k)

theorem constant_apply_eq_C (f : K) : constMove k σ f = C f := by
  simp [constMove, MvPowerSeries.algebraMap_apply]

noncomputable def trivialPresentation (k : Type u) [Field k] [Algebra k K] : LocalPresentation k K where
  N := 0
  τ := constMove k (Fin 0)
  id0 := fun f => by rw [constant_apply_eq_C, constantCoeff_C]
  T := 0
  ε := fun _ => false
  apply_radius := by rw [map_zero, map_zero]

theorem trivialPresentation_expansion (f : K) : (trivialPresentation k).τ f = C f := constant_apply_eq_C f

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations

end ConstantMove

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem isUnitMultiple_mul_isUnitIn {R : Subalgebra k K} {τ : PowerSeriesHom k K σ} (hmv : IsConstantCoeffSection τ) (hk : Preserves τ (R : Set K)) {x u : K}
    (hx : IsUnitMultiple (R : Set K) τ x) (hu : IsUnitIn R u) : IsUnitMultiple (R : Set K) τ (x * u) := by
  obtain ⟨U, hU, hU0, hUx⟩ := hx
  refine ⟨U * (C u⁻¹ * τ u), hasCoeffsIn_mul hU ?_, ?_, ?_⟩
  · intro d
    rw [coeff_C_mul]
    exact R.mul_mem hu.2.2 (hk u hu.1 d)
  · rw [map_mul, hU0, map_mul, constantCoeff_C, hmv u, one_mul, inv_mul_cancel₀ hu.2.1]
  · have e : τ u = C u * (C u⁻¹ * τ u) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu.2.1, map_one, one_mul]
    rw [map_mul, hUx, map_mul,
      show C x * C u * (U * (C u⁻¹ * τ u)) = C x * U * (C u * (C u⁻¹ * τ u)) by ring, ← e]

section
variable {η : SeminormPoint k K}

theorem preservesRingAndMonomials_of_associated {C₁ C₂ : LogRegularLocalRing η} (hR : C₂.R = C₁.R) (h : C₂.r = C₁.r)
    (hx : ∀ i, IsUnitIn C₁.R (C₂.x i / C₁.x (Fin.cast h i))) {τ : PowerSeriesHom k K σ} (hmv : IsConstantCoeffSection τ) (hk : C₁.PreservesRingAndMonomials τ) :
    C₂.PreservesRingAndMonomials τ := by
  refine ⟨by rw [hR]; exact hk.1, fun i => ?_⟩
  have hne := C₁.x_ne (Fin.cast h i)
  have e : C₂.x i = C₁.x (Fin.cast h i) * (C₂.x i / C₁.x (Fin.cast h i)) := by field_simp
  rw [hR, e]
  exact isUnitMultiple_mul_isUnitIn hmv hk.1 (hk.2 _) (hx i)

theorem isMonomial_of_associated {C₁ C₂ : LogRegularLocalRing η} (hR : C₂.R = C₁.R) (h : C₂.r = C₁.r)
    (hx : ∀ i, IsUnitIn C₁.R (C₂.x i / C₁.x (Fin.cast h i))) {f : K} (hf : C₁.IsMonomial f) : C₂.IsMonomial f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => a (Fin.cast h i), ?_⟩
  have e1 : ∏ j, C₁.x j ^ a j = ∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i) :=
    (Fintype.prod_equiv (finCongr h) _ _ (fun i => rfl)).symm
  have hQ : ∏ i, (C₁.x (Fin.cast h i) / C₂.x i) ^ a (Fin.cast h i) =
      (∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) / ∏ i, C₂.x i ^ a (Fin.cast h i) := by
    rw [← Finset.prod_div_distrib]
    simp_rw [div_zpow]
  have hP1 : (∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C₁.x_ne _)
  have hP2 : (∏ i, C₂.x i ^ a (Fin.cast h i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C₂.x_ne _)
  have key : f / ∏ i, C₂.x i ^ a (Fin.cast h i) =
      f / (∏ i, C₁.x (Fin.cast h i) ^ a (Fin.cast h i)) *
        ∏ i, (C₁.x (Fin.cast h i) / C₂.x i) ^ a (Fin.cast h i) := by
    rw [hQ]
    field_simp
  rw [key, ← e1, hR]
  refine isUnitIn_mul ha (isUnitIn_prod _ _ fun i _ => isUnitIn_zpow ?_ _)
  rw [← inv_div]
  exact isUnitIn_inv (hx i)

theorem isMonomial_logCoord (C₁ : LogRegularLocalRing η) (i : Fin C₁.r) : C₁.IsMonomial (C₁.x i) := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  have e : ∏ j, C₁.x j ^ (Pi.single i 1 : Fin C₁.r → ℤ) j = C₁.x i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp)]
    rw [Pi.single_eq_same, zpow_one]
  rw [e, div_self (C₁.x_ne i)]
  exact isUnitIn_one _

end

theorem isConstantCoeffSection_of_adjoin_eq_top (S : Set K) (hS : IntermediateField.adjoin k S = ⊤) (τ : PowerSeriesHom k K σ)
    (hk : ∀ c : k, constantCoeff (τ (algebraMap k K c)) = algebraMap k K c)
    (h : ∀ f ∈ S, constantCoeff (τ f) = f) : IsConstantCoeffSection τ := by
  intro f
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension.ringHom_eqOn_adjoin S ((constantCoeff : MvPowerSeries σ K →+* K).comp τ.toRingHom)
    (RingHom.id K) hk h f (by rw [hS]; trivial)

theorem powerSeriesHom_ext_of_adjoin_eq_top {K₀ : Type u} [Field K₀] [Algebra k K₀] (i : K₀ →ₐ[k] K) (S : Set K)
    (hS : IntermediateField.adjoin k S = ⊤) (hiS : Set.range i ⊆ S) (φ ψ : PowerSeriesHom k K σ)
    (h : ∀ f ∈ S, φ f = ψ f) : φ = ψ := by
  ext1 f
  refine Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension.ringHom_eqOn_adjoin S φ.toRingHom ψ.toRingHom (fun c => ?_) h f (by rw [hS]; trivial)
  rw [← i.commutes c]
  exact h _ (hiS ⟨_, rfl⟩)

section
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem isExtensionFixing_unique {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {τ : K → MvPowerSeries σ K}
    {τ₁ τ₂ : PowerSeriesHom k K' σ} (h₁ : IsExtensionFixing i v τ τ₁) (h₂ : IsExtensionFixing i v τ τ₂) : τ₁ = τ₂ := by
  refine powerSeriesHom_ext_of_adjoin_eq_top i _ hV.2 Set.subset_union_left τ₁ τ₂ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · ext d
    rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

theorem isConstantCoeffSection_of_isExtensionFixing {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {τ : K → MvPowerSeries σ K}
    (hτ : IsConstantCoeffSection τ) {τ₁ : PowerSeriesHom k K' σ} (h₁ : IsExtensionFixing i v τ τ₁) : IsConstantCoeffSection τ₁ := by
  have hi : ∀ f, constantCoeff (τ₁ (i f)) = i f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, h₁.1, coeff_zero_eq_constantCoeff_apply, hτ]
  refine isConstantCoeffSection_of_adjoin_eq_top _ hV.2 τ₁ (fun c => by rw [← i.commutes c]; exact hi _) ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · exact hi f
  · rw [h₁.2, constantCoeff_C]

theorem isTorusOfVariable_unique {s : ℕ} {i : K →ₐ[k] K'} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {b : Fin s}
    {τ₁ τ₂ : PowerSeriesHom k K' Unit} (h₁ : IsTorusOfVariable i v b τ₁) (h₂ : IsTorusOfVariable i v b τ₂) : τ₁ = τ₂ := by
  refine powerSeriesHom_ext_of_adjoin_eq_top i _ hV.2 Set.subset_union_left τ₁ τ₂ ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [h₁.1, h₂.1]
  · rw [h₁.2, h₂.2]

theorem isConstantCoeffSection_of_isTorusOfVariable {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} (hV : IsPureTranscendentalBy i v) {b : Fin s}
    {τ₁ : PowerSeriesHom k K' Unit} (h₁ : IsTorusOfVariable i v b τ₁) : IsConstantCoeffSection τ₁ := by
  refine isConstantCoeffSection_of_adjoin_eq_top _ hV.2 τ₁ (fun c => by rw [← i.commutes c, h₁.1, constantCoeff_C]) ?_
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · rw [h₁.1, constantCoeff_C]
  · rw [h₁.2]
    split_ifs <;> simp

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExtensionFixingPresentations
