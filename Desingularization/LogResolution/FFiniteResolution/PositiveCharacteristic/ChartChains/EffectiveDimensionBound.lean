module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.HasCoeffsInPreservation
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section HomogeneousComponentMap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isLocalizationOf_mono {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K} (h : IsLocalizationOf A R) (hAB : A ≤ B)
    (hBR : B ≤ R) : IsLocalizationOf B R :=
  ⟨hBR, fun x hx => by
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := h.2 x hx
    exact ⟨a, hAB ha, b, hAB hb, hu, rfl⟩⟩

theorem prod_pow_ite_fst_eq {Γ ι : Type} [Fintype Γ] [Fintype ι] [DecidableEq Γ] {K : Type u} [Field K]
    (v : Γ × ι → K) (γ : Γ) (e : ι → ℤ) :
    ∏ x : Γ × ι, v x ^ (if x.1 = γ then e x.2 else 0) = ∏ b, v (γ, b) ^ e b := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single γ]
  · simp
  · intro γ' _ h
    simp [h]
  · simp

theorem isHomogeneous_map_of_mem_component {A₀ Ac A₁ : BallAppending.LocalizedFrame k} {ι Γ : Type} [Fintype ι] [Fintype Γ] [DecidableEq ι] [DecidableEq Γ]
    {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {i₁ : A₀.K →ₐ[k] A₁.K} {v : Γ × ι → A₁.K}
    (hc : IsCube A₀ Ac ic μ (fun _ => 1)) (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1)) (κ : Ac.K →ₐ[k] A₁.K) (γ : Γ)
    (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (γ, b)) :
    ∀ y l, y ∈ Ac.F.G.pc l → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (κ y) := by
  intro y l hy
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, map_zero]; exact zero_mem _⟩
  obtain ⟨σc, hwc⟩ := hc.wt
  have hμ : ∀ b, μ b ≠ 0 := fun b => hc.indep.ne_zero b
  obtain ⟨l', e, g, hg, rfl, -⟩ := exists_eq_mul_monomial_of_mem_component A₀.F.G Ac.F.G σc ic μ hμ ⟨hc.indep, hc.gen⟩ hwc hy hy0
  obtain ⟨σ₁, hw₁⟩ := h1.wt
  have := hw₁ l' (fun x => if x.1 = γ then e x.2 else 0) g hg
  have e1 : κ (ic g * monomial μ e) = i₁ g * ∏ a, v a ^ (if a.1 = γ then e a.2 else 0) := by
    rw [map_mul, hκ1, prod_pow_ite_fst_eq]
    congr 1
    simp only [monomial, map_prod, map_zpow₀, hκ2]
  rw [e1]
  exact ⟨_, this⟩

theorem preserves_adjoin_image_union_range (hA : PowerSeriesMapProperties k) (hGrad : GradedSubalgebraProperties k) (hBase : SubalgebraSpecProperties k) (hKeep : PreservationProperties k) {Kc K' : Type u} [Field Kc]
    [Algebra k Kc] [Field K'] [Algebra k K'] {jc j₁ : ℕ} {σ : Type} (Gc : TorusGrading k Kc jc) (G₁ : TorusGrading k K' j₁)
    (κ : Kc →ₐ[k] K') (hκhom : ∀ y l, y ∈ Gc.pc l → Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G₁ (κ y)) (t : PowerSeriesHom k K' σ) (hmove : IsConstantCoeffSection t)
    (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G₁ f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') t f) (Ac Rc : Subalgebra k Kc) (hAc : Gc.IsGradedSubalgebra Ac)
    (hRc : Rc ∈ spec Ac) {ιv : Type} (v : ιv → K') (hv : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G₁ (v a)) :
    Preserves t (Algebra.adjoin k (κ '' (Rc : Set Kc) ∪ Set.range v)) := by
  set E := Algebra.adjoin k (κ '' (Rc : Set Kc) ∪ Set.range v)
  have hloc := (hBase.spec_iff.1 hRc).2
  have hκE : ∀ y ∈ Rc, κ y ∈ E := fun y hy => Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩)
  have hAcE : ∀ a ∈ Ac, HasCoeffsIn (E : Set K') (t (κ a)) := by
    intro a ha
    obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hAc ha
    rw [map_sum, map_sum]
    exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_isUnitMultiple_bot (hκE _ (hloc.1 (hc l).2))
      (hsc _ (hκhom _ _ (hc l).1))
  refine hKeep.hasCoeffsIn_of_mem_adjoin (by (intro c; first | exact Subalgebra.algebraMap_mem _ c | exact Or.inl (Subalgebra.algebraMap_mem _ c) | exact Or.inl (Or.inl (Subalgebra.algebraMap_mem _ c)) | exact ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩ | exact Or.inl (Or.inl ⟨_, Subalgebra.algebraMap_mem _ c, AlgHom.commutes _ c⟩) | exact _root_.Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.isIntegral_algebraMap _ c)) t fun f hf => ?_
  rcases hf with ⟨y, hy, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc.2 y hy
    have hb0 : b ≠ 0 := hu.2.1
    have hU : IsUnitIn E (constantCoeff (t (κ b))) := by
      rw [hmove]
      refine ⟨hκE _ (hloc.1 hb), by simpa using hb0, ?_⟩
      rw [← map_inv₀]
      exact hκE _ hu.2.2
    refine hasCoeffsIn_of_mul_eq hA (hAcE a ha) (hAcE b hb) hU ?_
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hb0]
  · exact hasCoeffsIn_apply_of_isUnitMultiple_bot (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)) (hsc _ (hv a))
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end HomogeneousComponentMap

section EffectiveDimensionBound

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem trdeg_finite_of_isAffineChart {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (hA : GlobalPresentations.IsAffineChart A) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  have hfg : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  have h1 : Algebra.trdeg k A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  haveI : Algebra.IsAlgebraic A K := ⟨fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have := congrArg (fun p => Polynomial.coeff p 1) h
      simp at this
      exact hb0 (by simpa using congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show b * (a / b) - a = 0
      field_simp; ring⟩
  have h2 := trdeg_add_eq k A (A := K)
  rw [trdeg_eq_zero (R := A) (A := K), add_zero] at h2
  rw [← h2]; exact h1

theorem coe_adjoin_component_zero {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) :
    ((IntermediateField.adjoin k (G.pc 0 : Set K) : IntermediateField k K) : Set K) = G.pc 0 := by
  let L : IntermediateField k K :=
    { carrier := G.pc 0
      mul_mem' := fun {a b} ha hb => by simpa using G.mul 0 0 a b ha hb
      one_mem' := G.one
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
      inv_mem' := fun a ha => by simpa using G.inv 0 a ha }
  apply le_antisymm
  · have : IntermediateField.adjoin k (G.pc 0 : Set K) ≤ L :=
      IntermediateField.adjoin_le_iff.2 (fun x hx => hx)
    exact this
  · exact IntermediateField.subset_adjoin _ _

theorem trdeg_adjoin_component_zero_le_effectiveDim {A₀ A₁ : BallAppending.LocalizedFrame k} {ι : Type} [Fintype ι] [DecidableEq ι] {i₁ : A₀.K →ₐ[k] A₁.K} {v : ι → A₁.K}
    (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1)) :
    Algebra.trdeg k (IntermediateField.adjoin k (A₁.F.G.pc 0 : Set A₁.K)) ≤ (A₀.effectiveDim : Cardinal) := by
  obtain ⟨σ₁, hw⟩ := h1.wt
  have hv : ∀ a, v a ≠ 0 := fun a => h1.indep.ne_zero a
  rw [trdeg_adjoin_component_zero_eq_effectiveDimension A₀.F.G A₁.F.G σ₁ i₁ v hv ⟨h1.indep, h1.gen⟩ hw, LocalizedFrame.effectiveDim, TorusGrading.effectiveDimension]
  obtain ⟨s, -, ⟨A, hA⟩, hch, -⟩ := A₀.F.var.1
  have hK := trdeg_finite_of_isAffineChart A (hch A hA)
  have hle : Algebra.trdeg k (IntermediateField.adjoin k (A₀.F.G.pc 0 : Set A₀.K)) ≤ Algebra.trdeg k A₀.K :=
    trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective
  rw [Cardinal.cast_toNat_of_lt_aleph0 (lt_of_le_of_lt hle hK)]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end EffectiveDimensionBound
