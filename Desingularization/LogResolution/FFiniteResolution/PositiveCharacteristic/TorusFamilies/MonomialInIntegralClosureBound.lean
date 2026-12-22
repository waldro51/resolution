module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialIntegralClosure

@[expose] public section

section UnitsWithCoefficients

section CoefficientSubmodule

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_submodule_mul (z : Subalgebra k K) (M : Submodule z K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (M : Set K) G) : HasCoeffsIn (M : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro p _
  have : coeff p.1 F * coeff p.2 G = (⟨coeff p.1 F, hF p.1⟩ : z) • coeff p.2 G := rfl
  rw [this]
  exact M.smul_mem _ (hG p.2)

theorem hasCoeffsIn_mul (z : Subalgebra k K) {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => z.mul_mem (hF p.1) (hG p.2)

theorem hasCoeffsIn_C_mul (z : Subalgebra k K) {F : MvPowerSeries σ K} {a : K} (ha : a ∈ z)
    (hF : HasCoeffsIn (z : Set K) F) : HasCoeffsIn (z : Set K) (C a * F) := by
  intro d
  rw [coeff_C_mul]
  exact z.mul_mem ha (hF d)

theorem hasCoeffsIn_iff_exists_map (z : Subalgebra k K) (F : MvPowerSeries σ K) :
    HasCoeffsIn (z : Set K) F ↔ ∃ F' : MvPowerSeries σ z, map (z.val : z →+* K) F' = F := by
  constructor
  · intro h
    let F' : MvPowerSeries σ z := fun d => ⟨coeff d F, h d⟩
    refine ⟨F', ?_⟩
    ext d
    rw [coeff_map]
    rfl
  · rintro ⟨F', rfl⟩ d
    rw [coeff_map]
    exact (coeff d F').2

theorem exists_hasCoeffsIn_mul_eq_one (z : Subalgebra k K) {u : MvPowerSeries σ K} (hu : HasCoeffsIn (z : Set K) u)
    (h1 : constantCoeff u = 1) : ∃ v, HasCoeffsIn (z : Set K) v ∧ u * v = 1 := by
  obtain ⟨u', rfl⟩ := (hasCoeffsIn_iff_exists_map z u).1 hu
  have hc : constantCoeff u' = 1 := by
    apply Subtype.ext
    have : (z.val : z →+* K) (constantCoeff u') = 1 := by
      rw [← h1]
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    simpa using this
  have hU : IsUnit u' := by
    rw [isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  obtain ⟨v', hv'⟩ := hU.exists_right_inv
  refine ⟨map (z.val : z →+* K) v', (hasCoeffsIn_iff_exists_map z _).2 ⟨v', rfl⟩, ?_⟩
  rw [← map_mul, hv', map_one]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn

end CoefficientSubmodule

section UnitsWithCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_one (z : Subalgebra k K) {σ : Type} : HasCoeffsIn (z : Set K) (1 : MvPowerSeries σ K) :=
  (hasCoeffsIn_iff_exists_map z _).2 ⟨1, map_one _⟩

def unitsWithCoeffsIn (z : Subalgebra k K) (σ : Type) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {x | HasCoeffsIn (z : Set K) (x : MvPowerSeries σ K) ∧
    HasCoeffsIn (z : Set K) ((x⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact hasCoeffsIn_mul z hx hy
    · rw [mul_inv_rev, Units.val_mul]; exact hasCoeffsIn_mul z hy' hx'
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]; exact hasCoeffsIn_one z
    · rw [inv_one, Units.val_one]; exact hasCoeffsIn_one z
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨hx', by rw [inv_inv]; exact hx⟩

theorem hasCoeffsIn_of_isLogTaylorTranslation (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {z : Subalgebra k K} (hz : IsPoint z)
    (c : LogCoordinates z (π z)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hT : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ z, HasCoeffsIn (z : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π z hz c).1 1
  have he := (hTP K π z hz c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  rw [he]
  exact hk z.one_mem

theorem exists_eq_C_mul_of_mem_monomials (hMonomialDivisorEqUnitMulMonomial : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {z : Subalgebra k K}
    (hz : IsPoint z) (c : LogCoordinates z (π z)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hT : IsLogTaylorTranslation c 1 τ) {μ : K} (hμ : μ ∈ monomials π z) :
    ∃ u, HasCoeffsIn (z : Set K) u ∧ τ μ = C μ * u := by
  have hkeep := hasCoeffsIn_of_isLogTaylorTranslation hTP hz c τ h0 hT
  let σ := Fin c.r ⊕ Fin c.c ⊕ Fin c.d
  let H := unitsWithCoeffsIn z σ
  let φ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map (τ.toRingHom : K →* MvPowerSeries σ K) *
    (Units.map ((C : K →+* MvPowerSeries σ K) : K →* MvPowerSeries σ K))⁻¹
  have hφ : ∀ x : Kˣ, ((φ x : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = τ x * C ((x⁻¹ : Kˣ) : K) := by
    intro x
    simp [φ]
  have hCC : ∀ x : Kˣ, (C (x : K) : MvPowerSeries σ K) * C ((x⁻¹ : Kˣ) : K) = 1 := by
    intro x
    rw [← map_mul, Units.mul_inv, map_one]
  have he : ∀ i, φ (c.e i) ∈ H := by
    intro i
    have hv : ((φ (c.e i) : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) =
        1 + C 1 * X (Sum.inl i) := by
      rw [hφ, hT.1 i]
      calc (C (c.e i : K) * (1 + C 1 * X (Sum.inl i)) * C ((c.e i)⁻¹ : Kˣ).1 : MvPowerSeries σ K)
          = (1 + C 1 * X (Sum.inl i)) * (C (c.e i : K) * C ((c.e i)⁻¹ : Kˣ).1) := by ring
        _ = 1 + C 1 * X (Sum.inl i) := by rw [hCC, mul_one]
    have hc1 : HasCoeffsIn (z : Set K) (1 + C 1 * X (Sum.inl i) : MvPowerSeries σ K) :=
      (hasCoeffsIn_iff_exists_map z _).2 ⟨1 + C 1 * X (Sum.inl i), by simp⟩
    refine ⟨by rw [hv]; exact hc1, ?_⟩
    obtain ⟨w, hw, hw1⟩ := exists_hasCoeffsIn_mul_eq_one z hc1 (by simp)
    rw [← hv] at hw1
    rw [Units.inv_eq_of_mul_eq_one_right hw1]
    exact hw
  obtain ⟨a, -, hu⟩ := hMonomialDivisorEqUnitMulMonomial K π z hz c μ hμ
  let E : Kˣ := ∏ i, c.e i ^ a i
  have hEm : BirationalSubalgebras.LogCharts.laurentMonomial c.e a = (E : K) := rfl
  have hE : φ E ∈ H := by
    show φ (∏ i, c.e i ^ a i) ∈ H
    rw [map_prod]
    exact Subgroup.prod_mem _ fun i _ => by rw [map_zpow]; exact Subgroup.zpow_mem _ (he i) _
  set P : MvPowerSeries σ K := ((φ E : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) with hP
  have hτE : τ (E : K) = C (E : K) * P := by
    rw [hP, hφ]
    calc τ (E : K) = τ (E : K) * (C (E : K) * C ((E⁻¹ : Kˣ) : K)) := by rw [hCC, mul_one]
      _ = C (E : K) * (τ (E : K) * C ((E⁻¹ : Kˣ) : K)) := by ring
  rw [hEm] at hu
  set u0 := μ / (E : K) with hu0
  have hμe : μ = u0 * (E : K) := by rw [hu0, div_mul_cancel₀ _ (Units.ne_zero E)]
  have hinv : (C u0 : MvPowerSeries σ K) * C u0⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one]
  refine ⟨(C u0⁻¹ * τ u0) * P, hasCoeffsIn_mul z (hasCoeffsIn_C_mul z hu.2.2 (hkeep u0 hu.1)) hE.1, ?_⟩
  rw [hμe, map_mul, hτE, map_mul]
  linear_combination (-(C (E : K) * τ u0 * P)) * hinv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn

end UnitsWithCoefficients

end UnitsWithCoefficients

section IntegralClosureColon

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radicalIn_mono {R : Subalgebra k K} {I I' : Set K} (h : I ⊆ I') : radicalIn R I ⊆ radicalIn R I' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

theorem mem_integralClosureIdeal_iff_mem_span (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (z : Subalgebra k K) (I : Set K) (x : K) :
    x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I ↔ x ∈ Submodule.span z (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I) := by
  have h := (hIcl.span (R := z) (I := I)).1
  refine ⟨fun hx => Submodule.subset_span hx, fun hx => ?_⟩
  rw [← h]
  exact hx

theorem spanIn_colon_integralClosureIdeal_eq (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (z : Subalgebra k K) (I : Set K) (μ : K) :
    spanIn z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I} = {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I} := by
  ext g
  constructor
  · intro hg
    change g ∈ Submodule.span z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I} at hg
    show g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I
    rw [mem_integralClosureIdeal_iff_mem_span hIcl]
    induction hg using Submodule.span_induction with
    | mem x hx => exact (mem_integralClosureIdeal_iff_mem_span hIcl z I _).1 hx
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  · intro hg
    exact Submodule.subset_span hg

theorem preserves_spanIn_colon_integralClosureIdeal (hIcl : BirationalSubalgebras.IntegralClosureProperties k) {σ : Type} (z : Subalgebra k K) (I : Set K) {μ : K}
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hs : BallFamilies.IsUnitMultiple (z : Set K) τ μ)
    (hk : ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I) (τ f)) : BallFamilies.Preserves τ (spanIn z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I}) := by
  rw [spanIn_colon_integralClosureIdeal_eq hIcl]
  intro f hf d
  obtain ⟨u, hu, hu1, hτμ⟩ := hs
  obtain ⟨v, hv, huv⟩ := exists_hasCoeffsIn_mul_eq_one z hu hu1
  have heq : v * τ (f * μ) = τ f * C μ := by
    rw [map_mul, hτμ]
    linear_combination (τ f * C μ) * huv
  have hc := hasCoeffsIn_submodule_mul z (Submodule.span z (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I)) hv
    (G := τ (f * μ)) (fun d' => Submodule.subset_span (hk _ hf d')) d
  rw [heq, coeff_mul_C] at hc
  show coeff d (τ f) * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z I
  exact (mem_integralClosureIdeal_iff_mem_span hIcl z I _).2 hc

theorem one_mem_spanIn_coeff_of_div {σ : Type} (z : Subalgebra k K) (JJ Jz : Set K) {μ : K} (hμ0 : μ ≠ 0)
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {u : MvPowerSeries σ K} (hu : HasCoeffsIn (z : Set K) u) (hτμ : τ μ = C μ * u)
    (hdiv : ∀ f ∈ JJ, f / μ ∈ Jz)
    (h1 : (1 : K) ∈ spanIn z {g | ∃ f ∈ JJ, ∃ d, g = coeff d (τ f) / μ}) :
    (1 : K) ∈ spanIn z {g | ∃ f ∈ Jz, ∃ d, g = coeff d (τ f)} := by
  have hsub : {g | ∃ f ∈ JJ, ∃ d, g = coeff d (τ f) / μ} ⊆
      (Submodule.span z {g | ∃ f ∈ Jz, ∃ d, g = coeff d (τ f)} : Set K) := by
    rintro g ⟨f, hf, d, rfl⟩
    have hfe : τ f = C μ * (u * τ (f / μ)) := by
      rw [← mul_assoc, ← hτμ, ← map_mul, mul_div_cancel₀ _ hμ0]
    have hc := hasCoeffsIn_submodule_mul z (Submodule.span z {g | ∃ f ∈ Jz, ∃ d, g = coeff d (τ f)}) hu
      (G := τ (f / μ)) (fun d' => Submodule.subset_span ⟨f / μ, hdiv f hf, d', rfl⟩) d
    rw [hfe, coeff_C_mul, mul_div_cancel_left₀ _ hμ0]
    exact hc
  exact Submodule.span_le.2 hsub h1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn

end IntegralClosureColon

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem monomialMemIntegralClosure (hUnitMemOfCodimZero : UnitMemOfCodimZero k) (hLE : BallAppending.ExistsLocalization k) (hLF : BallAppending.LocalizationProperties k) (hSt : StabilityProperties k)
    (hCh : ChainProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hId : BirationalSubalgebras.IdealSheafProperties k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (hNV : GlobalPresentations.NormalizedBlowupIsVariety k)
    (hSpaceIsNormalizedBlowup : CubeVariables.ResolutionPredicates.SpaceIsNormalizedBlowup k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialDivisorEqUnitMulMonomial : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) : MonomialMemIntegralClosure k := by
  intro A hcod I J hI hJ w hw z hCn hgood μ hμ hdiv hTay
  obtain ⟨hzI, hwz⟩ := hCn
  obtain ⟨-, hInvN, -⟩ := hNV A.K A.j A.F A.space I A.F.var A.F.inv hI.1.1 hI.1.2.1
  obtain ⟨affineChart, hA0c, hA0i, hzA0, hA0N⟩ := hInvN z hzI
  have hUopen : IsOpenIn (spec affineChart) (normalizedBlowup A.space I) := ⟨hA0N, fun R hR => ⟨affineChart, hA0c, hR, subset_rfl⟩⟩
  have hUinv : A.F.G.IsCoveredByGradedCharts (spec affineChart) := fun R hR => ⟨affineChart, hA0c, hA0i, hR, subset_rfl⟩
  obtain ⟨F', c', hX', hloc, -⟩ := hLE A I (spec affineChart) hI hUopen ⟨z, hzA0⟩ hUinv
  obtain ⟨htube, -, -, hpull, hcodF, hQI, -⟩ := hLF A I F' c' hloc
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := (hB.spec_iff.1 hzA0).1
  have hzlo : BirationalSubalgebras.IsLocalizationOf affineChart z := (hB.spec_iff.1 hzA0).2
  have hzX : z ∈ F'.X := by rw [hX']; exact hzA0
  have hπz : pullback F'.X F'.π z = A.boundaryIdeal z := (hpull z hzl ⟨z, hzX, le_rfl, subset_rfl⟩).1
  have hopen : IsOpenIn F'.X F'.X := by
    rw [hX']; exact ⟨subset_rfl, fun R hR => ⟨affineChart, hA0c, hR, subset_rfl⟩⟩
  have hμ0 : μ ≠ 0 := hμ.2.1
  have hμ' : μ ∈ monomials (pullback F'.X F'.π) z := by
    simp only [monomials, Set.mem_ofPred_eq, hπz]; exact hμ
  have hJst' : c'.IsStableIdeal F'.X (pullback A.space J) := (hQI J hJ.1).2.1 hJ
  obtain ⟨S, -, hSA, ⟨s0, hs0S, hs0⟩, hSgen⟩ := hJst'.1.1 affineChart hA0c (by rw [hX'])
  have hJz : pullback A.space J z = spanIn z S := hSgen z hzA0
  have hSJ : S ⊆ pullback A.space J z := by rw [hJz]; exact Submodule.subset_span
  let T : Set A.K := {t | t ∈ affineChart ∧ ∃ s ∈ S, ∃ b, IsUnitIn z b ∧ t = b * (s / μ)}
  let Q : IdealSheaf k A.K := fun R => spanIn R (S ∪ T)
  have hQidl : IsCoherentIdeal F'.X Q := by
    apply hId.loc
    intro R hR
    refine ⟨affineChart, S ∪ T, hA0c, by rw [← hX']; exact hR, ⟨Set.union_subset hSA fun t ht => ht.1, fun R _ => rfl⟩,
      s0, Or.inl hs0S, hs0⟩
  obtain ⟨Jst, hJsI, hJsub, hJmin⟩ := hSt.stab c' F'.var F'.inv hQidl
  have hJsInv := ((hSt.sinv c' F'.var F'.inv).1 hJsI).1
  have hJQ : ∀ R ∈ F'.X, pullback A.space J R ⊆ Jst R := by
    intro R hR
    have hR' : R ∈ spec affineChart := by rw [← hX']; exact hR
    rw [hSgen R hR']
    exact Set.Subset.trans (show spanIn R S ⊆ Q R from Submodule.span_mono Set.subset_union_left) (hJsub R hR).1
  have hJstab : c'.IsStableIdeal F'.X Jst :=
    ⟨⟨hJsInv.1, hJsInv.2.1, fun R hR => (hJst'.1.2.2 R hR).trans (radicalIn_mono (hJQ R hR))⟩, hJsInv.2.2⟩
  have hInvJ : IsStable c' F'.X (pullback A.space J) := ⟨hJst'.1.1, hJst'.1.2.1, hJst'.2⟩
  have hEqv := (hCh.isEquivariant_and_blowup_of_isStable c' F'.var F'.inv hInvJ).1
  have hSicl := (hSt.icl_rad c' F'.var F'.inv hEqv hInvJ).1
  have hkeeps : ∀ p, IsMember c' z p → Preserves p.τ (spanIn z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)}) := by
    intro p hp
    have hsc := ((hCh.pi c' (hSpaceIsNormalizedBlowup A.K A.j F') hopen F'.inv).2 z hzX p hp).2 μ hμ'
    exact preserves_spanIn_colon_integralClosureIdeal hIcl z _ p.τ hsc (hSicl.2 z hzX p hp)
  have hJicl : pullback A.space J z ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z) := fun f hf =>
    (hIcl.span (R := z)).2.2.1 (Submodule.subset_span hf)
  have hJmul : ∀ f ∈ pullback A.space J z, ∀ b ∈ z, b * f ∈ pullback A.space J z := by
    intro f hf b hb
    rw [hJz] at hf ⊢
    exact Submodule.smul_mem _ (⟨b, hb⟩ : z) hf
  have hQsub : Q z ⊆ spanIn z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)} := by
    apply Submodule.span_mono
    rintro g (hg | ⟨-, s, hs, b, hb, rfl⟩)
    · show g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)
      rw [mul_comm]; exact hJicl (hJmul g (hSJ hg) μ hμ.1)
    · show b * (s / μ) * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)
      rw [mul_assoc, div_mul_cancel₀ _ hμ0]
      exact hJicl (hJmul s (hSJ hs) b hb.1)
  have hmin := hJmin z hzX z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)} hzl ⟨le_rfl, subset_rfl⟩ hkeeps
    hQsub
  have hdivQ : ∀ f ∈ pullback A.space J z, f / μ ∈ Q z := by
    intro f hf
    rw [hJz] at hf
    change f ∈ Submodule.span z S at hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨a, ha, b, hb, hbu, hab⟩ := hzlo.2 (s / μ) (hdiv s (hSJ hs))
      have hb0 : b ≠ 0 := hbu.2.1
      have haT : a ∈ T := ⟨ha, s, hs, b, hbu, by rw [hab, mul_div_cancel₀ _ hb0]⟩
      have : s / μ = (⟨b⁻¹, hbu.2.2⟩ : z) • a := by
        show s / μ = b⁻¹ * a
        rw [hab, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr haT))
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : a • x / μ = a • (x / μ) := by
        show (a : A.K) * x / μ = (a : A.K) * (x / μ)
        rw [mul_div_assoc]
      rw [this]; exact Submodule.smul_mem _ a hx
  have hdivJ : ∀ f ∈ pullback A.space J z, f / μ ∈ Jst z := fun f hf => (hJsub z hzX).1 (hdivQ f hf)
  obtain ⟨cc, τ, h0, hT, hP⟩ := hTay
  let MI : IdealSheaf k A.K := fun R => spanIn R {g | ∃ f ∈ Jst R, ∃ d, g = coeff d (τ f)}
  have hMOf : IsTaylorCoeffIdeal (pullback F'.X F'.π) Jst MI z := by
    unfold IsTaylorCoeffIdeal HasTaylorFamily
    rw [hπz]
    exact ⟨cc, τ, h0, hT, rfl⟩
  have hzpt : BirationalSubalgebras.IsPoint z := ⟨affineChart, hA0c, hzA0⟩
  obtain ⟨u, hu, hτμ⟩ := exists_eq_C_mul_of_mem_monomials hMonomialDivisorEqUnitMulMonomial hTP hzpt cc τ h0 hT hμ
  have h1 : (1 : A.K) ∈ MI z := one_mem_spanIn_coeff_of_div z _ _ hμ0 τ hu hτμ hdivJ hP
  have hwt : w ∈ F'.tube F'.X := by
    rw [htube]; exact ⟨hw.1, hw.2.1, z, hzX, hwz⟩
  have hgood' : IsLogRegular (pullback F'.X F'.π) z := by
    unfold IsLogRegular; rw [hπz]; exact hgood
  have h1J := hUnitMemOfCodimZero A.K A.j F' F'.X F'.X c' (hSpaceIsNormalizedBlowup A.K A.j F') hopen F'.inv w hwt z hzX hwz hgood'
    (hcodF 0 hcod w hwt) Jst MI hJstab hMOf h1
  have h1I := hmin h1J
  rw [spanIn_colon_integralClosureIdeal_eq hIcl] at h1I
  simpa using h1I

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
