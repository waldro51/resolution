module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInAdjoin
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.HasCoeffsInPreservation
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitMultiples

@[expose] public section

section EffectiveDimensionBound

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
      have := congrArg (fun p => AddMonoidAlgebra.coeff p 1) h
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

end EffectiveDimensionBound

section LocalizationPreservesMonomials

section LogRegularLocalRingOverChart

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem prod_eq_mul_prod_fst_ne {Γ ι : Type} [Fintype Γ] [Fintype ι] [DecidableEq Γ] {M : Type u} [CommMonoid M]
    (v : Γ × ι → M) (γ : Γ) {s : ℕ} (e : {x : Γ × ι // x.1 ≠ γ} ≃ Fin s) :
    ∏ x, v x = (∏ b, v (γ, b)) * ∏ b, v (e.symm b) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun x : Γ × ι => x.1 = γ)]
  congr 1
  · exact Fintype.prod_equiv
      { toFun := fun x => x.1.2, invFun := fun b => ⟨(γ, b), rfl⟩,
        left_inv := fun x => by obtain ⟨⟨g, b⟩, h⟩ := x; simp only at h; subst h; rfl,
        right_inv := fun b => rfl } _ _ (fun x => by obtain ⟨⟨g, b⟩, h⟩ := x; simp only at h; subst h; rfl)
  · exact Fintype.prod_equiv e _ _ (fun x => by simp)

theorem isUnitIn_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (κ : K →ₐ[k] K')
    {R : Subalgebra k K} {S : Subalgebra k K'} (hRS : ∀ f ∈ R, κ f ∈ S) {u : K} (hu : IsUnitIn R u) : IsUnitIn S (κ u) :=
  ⟨hRS _ hu.1, by simpa using hu.2.1, by rw [← map_inv₀]; exact hRS _ hu.2.2⟩

theorem isUnitIn_of_hasCenter {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R S : Subalgebra k K}
    (hR : w.HasCenterOn R) (hS : w.HasCenterOn S) {b : K} (hbR : b ∈ R) (hb : IsUnitIn S b) : IsUnitIn R b := by
  have h1 := (hS.2 b hb.1)
  have h2 : ¬ w.v b < 1 := fun h => h1.2.1 h hb
  by_contra hn
  exact h2 ((hR.2 b hbR).2.2 hn)

theorem isMonomial_prod (hRS : RegularChartLogCoord k) {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} (C : LogRegularLocalRing w) {β : Type}
    (s : Finset β) (f : β → K) (h : ∀ b ∈ s, C.IsMonomial (f b)) : C.IsMonomial (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [IsUnitIn, C.R.one_mem]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hRS.mon C).2.2.2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

theorem exists_logRegularLocalRing_liesOverRegularChart (hRS : RegularChartLogCoord k) (hGE : GaussExtensionProperties k) (hB : PowerSeriesHomExtensionLaws k) (hRM : MonomialOfRadicalEqBoundary k)
    {A₀ Ac A₁ : LocalizedFrame k} {ι : Type} [Fintype ι] [DecidableEq ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
    {Ξ : IdealSheaf k Ac.K} {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) [DecidableEq X.Γ] {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point}
    (hc : IsCube A₀ Ac ic μ (fun _ => 1)) (h1 : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hG : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) (hrng : ∀ γ b, 0 < X.r γ b ∧ X.r γ b < 1)
    (γ : X.Γ) (κ : Ac.K →ₐ[k] A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (γ, b))
    (R : Subalgebra k A₁.K) (px : A₀.K) (hcen : η₁.HasCenterOn R) (hκR : ∀ f ∈ (X.C γ).R, κ f ∈ R) (hvR : ∀ a, v a ∈ R)
    (hpxC : ic px ∈ (X.C γ).R) (hμC : ∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R)
    (hrad : radicalIn (X.C γ).R {ic px} = radicalIn (X.C γ).R {∏ i, (X.C γ).x i}) (hpx0 : px ≠ 0)
    (hT : ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R) :
    ∃ (σ : LogRegularLocalRing η₁) (α : σ.CoordinateIndex → PowerSeriesHom k A₁.K Unit) (em : (X.C γ).CoordinateIndex ↪ σ.CoordinateIndex),
      LiesOverRegularChart σ R (i₁ px * ∏ a, v a) ∧ (∀ l, σ.IsCoordinateTranslation l (α l)) ∧
      (∀ l, l ∉ Set.range em → (∀ f, α l (i₁ f) = MvPowerSeries.C (i₁ f)) ∧
        ∀ x, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) A₁.K) : Set A₁.K) (α l) (v x)) ∧
      (∃ l, ¬ IsInvariantUnderPolydisc η₁ (fun _ => X.m) (α l)) ∧
      (∀ a (αc : PowerSeriesHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc → IsExtensionFixing κ (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α (em a))) ∧
      IsLocalizationOf (Algebra.adjoin k (κ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) σ.R ∧
      (∀ i, (∃ j, σ.x i = κ ((X.C γ).x j)) ∨ ∃ x, σ.x i = v x) ∧
      (∀ j, κ (ic px) / κ ((X.C γ).x j) ∈ σ.R) := by
  classical
  set C := X.C γ with hCdef
  let e := Fintype.equivFin {x : X.Γ × ι // x.1 ≠ γ}
  let w' : {x : X.Γ × ι // x.1 ≠ γ} → A₁.K := fun x => v x
  let w : Fin (Fintype.card {x : X.Γ × ι // x.1 ≠ γ}) → A₁.K := fun b => v (e.symm b)
  have hvc : IsPureTranscendentalBy ic μ := ⟨hc.indep, hc.gen⟩
  let E0 : {x : X.Γ × ι // x.1 ≠ γ} ⊕ ι ≃ X.Γ × ι :=
    { toFun := fun a => Sum.elim (fun x => x.1) (fun b => (γ, b)) a
      invFun := fun x => if h : x.1 = γ then Sum.inr x.2 else Sum.inl ⟨x, h⟩
      left_inv := fun a => by
        rcases a with x | b
        · simp [x.2]
        · simp
      right_inv := fun x => by
        by_cases h : x.1 = γ
        · simp only [h, dite_true, Sum.elim_inr]; ext <;> simp [h]
        · simp [h] }
  have hall : IsPureTranscendentalBy i₁ (Sum.elim w' (fun b => v (γ, b))) := by
    have := isPureTranscendentalBy_comp_equiv i₁ v E0 ⟨h1.indep, h1.gen⟩
    convert this using 1
    funext a; rcases a with x | b <;> rfl
  have hw' : IsPureTranscendentalBy κ w' := isPureTranscendentalBy_of_sumElim ic μ i₁ κ (fun b => v (γ, b)) w' hvc hκ1 hκ2 hall
  have hw : IsPureTranscendentalBy κ w := isPureTranscendentalBy_comp_equiv κ w' e.symm hw'
  let e2 : ι ⊕ {x : X.Γ × ι // x.1 ≠ γ} ≃ X.Γ × ι := (Equiv.sumComm _ _).trans E0
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 := fun a => (hrng a.1 a.2).1
  have hgk : IsGaussExtension κ w' (fun a => X.r a.1.1 a.1.2) (X.ζ γ) η₁ :=
    isGaussExtension_of_isGaussExtension_comp hGE e2 ic μ i₁ κ v (fun a => X.r a.1 a.2) η (X.ζ γ) η₁ hvc hκ1 hκ2 hw' hpos (X.cell γ).2.1 hG
  have hunit : ∀ a, IsUnitIn η₁.R (v a) := (hGE.top ⟨h1.indep, h1.gen⟩ hG hpos).2
  obtain ⟨σ, em, nv, hloc, hem, hnv, hnvinj, hdis, hcov, hxc, hprodx, hmonx⟩ :=
    exists_logRegularLocalRing_adjoin hRS C κ w hw hgk.1 (fun b => ⟨hunit _, by rw [hG.2.2.1]; exact (hrng _ _).2⟩)
  obtain ⟨⟨q, hq, -⟩, hax, -⟩ := hRS.ball C
  have hsep : GeneratesOverPthPowers k C.coord := hq.2.1
  have hαex : ∀ l, ∃ α' : PowerSeriesHom k A₁.K Unit, σ.IsCoordinateTranslation l α' ∧
      (∀ a, l = em a → ∀ αc : PowerSeriesHom k Ac.K Unit, C.IsCoordinateTranslation a αc → IsExtensionFixing κ w' αc α') ∧
      (∀ b, l = nv b → (∀ f, α' (κ f) = MvPowerSeries.C (κ f)) ∧
        ∀ b', α' (w b') = if b' = b then MvPowerSeries.C (w b') * (1 + MvPowerSeries.X ()) else MvPowerSeries.C (w b')) := by
    intro l
    rcases hcov l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨αc₀, hαc₀, -⟩ := hax a
      obtain ⟨α', -, hext, hαx⟩ := exists_isCoordinateTranslation_extension hGE C σ em nv κ w w' hw' (fun b => ⟨e.symm b, rfl⟩) hem
        (fun b => (hnv b).1) hdis hcov a αc₀ hαc₀
      refine ⟨α', hαx, fun a' ha' αc hαc => ?_, fun b hb => absurd hb (hdis a b)⟩
      obtain rfl := em.injective ha'
      have : αc = αc₀ := hB.uniq C.coord αc αc₀ hsep (fun f => by rw [hαc.1 f, hαc₀.1 f])
        (fun i => by rw [hαc.2 i, hαc₀.2 i])
      rw [this]; exact hext
    · obtain ⟨τ, -, h1τ, h2τ, haxτ⟩ := exists_isCoordinateTranslation_one_add_X hB C σ em nv κ w hw (fun a => (hem a).1) hnv hnvinj hdis hcov b
      refine ⟨τ, haxτ, fun a ha => absurd ha.symm (hdis a b), fun b' hb' => ?_⟩
      obtain rfl := hnvinj hb'
      exact ⟨h1τ, h2τ⟩
  choose α hα using hαex
  have hCx : ∀ i, C.x i ∈ C.R := fun i => ((hRS.mon C).1 i).1
  have hκσ : ∀ f ∈ C.R, κ f ∈ σ.R := fun f hf => hloc.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hwσ : ∀ b, w b ∈ σ.R := fun b => hloc.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hvγ : ∀ b, v (γ, b) = κ (μ b) := fun b => (hκ2 b).symm
  have hvσ : ∀ x, v x ∈ σ.R := by
    intro x
    by_cases h : x.1 = γ
    · obtain ⟨g, b⟩ := x; simp only at h; subst h
      rw [hvγ]; exact hκσ _ (hμC b).1
    · have : v x = w (e ⟨x, h⟩) := by simp [w]
      rw [this]; exact hwσ _
  have hEσ : Algebra.adjoin k (κ '' (C.R : Set Ac.K) ∪ Set.range v) ≤ σ.R :=
    Algebra.adjoin_le (by rintro _ (⟨f, hf, rfl⟩ | ⟨x, rfl⟩); exacts [hκσ f hf, hvσ x])
  have hσR : σ.R ≤ R := by
    intro z hz
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc.2 z hz
    have hAR : Algebra.adjoin k (κ '' (C.R : Set Ac.K) ∪ Set.range w) ≤ R :=
      Algebra.adjoin_le (by rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩); exacts [hκR f hf, hvR _])
    have hbR := isUnitIn_of_hasCenter hcen σ.cen (hAR hb) hu
    rw [div_eq_mul_inv]; exact R.mul_mem (hAR ha) hbR.2.2
  have hpx0' : ic px ≠ 0 := by simpa using hpx0
  obtain ⟨hMonpx, hdivx, -⟩ := hRM C (ic px) (ic px) hpxC hpx0' hrad hpxC hpx0' (by rw [div_self hpx0']; exact C.R.one_mem)
  have hMonμ : ∀ b, C.IsMonomial (μ b) := fun b =>
    (hRM C (ic px) (μ b) hpxC hpx0' hrad (hμC b).1 (hc.indep.ne_zero b) (hμC b).2).2.2
  have hw0 : ∏ b, w b ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => (hunit _).2.1
  have hx0 : κ (∏ i, C.x i) ≠ 0 := by
    exact (map_ne_zero κ).2 (Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i)
  have hpeq : i₁ px * ∏ a, v a = κ (ic px * ∏ b, μ b) * ∏ b, w b := by
    rw [prod_eq_mul_prod_fst_ne v γ e, map_mul, map_prod, hκ1]
    simp only [hvγ, w]; ring
  have hdivj : ∀ j, ic px / C.x j ∈ C.R := by
    intro j
    have h := Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ j)
    have hP : ∏ i ∈ Finset.univ.erase j, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
    have : ic px / C.x j = (ic px / ∏ i, C.x i) * ∏ i ∈ Finset.univ.erase j, C.x i := by
      rw [← h]; field_simp [C.x_ne j, hP]
    rw [this]; exact C.R.mul_mem hdivx (Subalgebra.prod_mem _ fun i _ => hCx i)
  have hμprod : ∏ b, μ b ∈ C.R := Subalgebra.prod_mem _ fun b _ => (hμC b).1
  have hpσ : i₁ px * ∏ a, v a ∈ σ.R :=
    σ.R.mul_mem (by rw [← hκ1]; exact hκσ _ hpxC) (Subalgebra.prod_mem _ fun x _ => hvσ x)
  have hMonp : σ.IsMonomial (i₁ px * ∏ a, v a) := by
    obtain ⟨a, hua⟩ := ((hRS.mon C).2.2.2.1 _ _ hMonpx (isMonomial_prod hRS C _ _ fun b _ => hMonμ b)).1
    obtain ⟨a', ha'⟩ := hmonx a (fun _ => 1)
    refine ⟨a', ?_⟩
    have : (i₁ px * ∏ a, v a) / ∏ i, σ.x i ^ a' i = κ ((ic px * ∏ b, μ b) / ∏ j, C.x j ^ a j) := by
      rw [ha', hpeq, map_div₀]; simp only [zpow_one]; exact mul_div_mul_right _ _ hw0
    rw [this]; exact isUnitIn_map κ hκσ hua
  have hdivp : (i₁ px * ∏ a, v a) / ∏ i, σ.x i ∈ σ.R := by
    rw [hpeq, hprodx, mul_div_mul_right _ _ hw0, map_mul, mul_div_right_comm, ← map_div₀]
    exact σ.R.mul_mem (hκσ _ hdivx) (hκσ _ hμprod)
  obtain ⟨T, j, N, hTf, hjE, hj0, hN, hTj, hTloc⟩ := hT
  refine ⟨σ, α, em, ⟨hσR, hpσ, hMonp, hdivp, T, j, N, hTf, hEσ hjE, hj0, hN, fun g hg => ?_, ?_⟩,
    fun l => (hα l).1, ?_, ?_, fun a αc hαc => (hα (em a)).2.1 a rfl αc hαc, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hTj g hg; exact ⟨n, hEσ hn⟩
  · refine isLocalizationOf_mono hTloc (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
    · rintro z ((hz | hz) | hz)
      · exact Or.inl (hEσ (Algebra.subset_adjoin (Or.inl hz)))
      · exact Or.inl (hEσ (Algebra.subset_adjoin (Or.inr hz)))
      · exact Or.inr hz
    · rintro z (hz | hz)
      · exact hσR hz
      · exact hTloc.1 (Algebra.subset_adjoin (Or.inr hz))
  · intro l hl
    rcases hcov l with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact absurd ⟨a, rfl⟩ hl
    obtain ⟨hf, hwb⟩ := (hα (nv b)).2.2 b rfl
    refine ⟨fun f => by rw [← hκ1]; exact hf _, fun x => ?_⟩
    by_cases h : x.1 = γ
    · obtain ⟨g, b'⟩ := x; simp only at h; subst h
      rw [hvγ]; exact isUnitMultiple_bot_of_eq_C (hf _)
    · have : v x = w (e ⟨x, h⟩) := by simp [w]
      rw [this]
      have h2 := hwb (e ⟨x, h⟩)
      split_ifs at h2
      · exact isUnitMultiple_bot_of_eq_C_mul_one_add_X h2
      · exact isUnitMultiple_bot_of_eq_C h2
  · obtain ⟨l, hl⟩ := (X.cell γ).2.2.2.2.2.2
    obtain ⟨αc₀, hαc₀, -⟩ := hax l
    have hext := (hα (em l)).2.1 l rfl αc₀ hαc₀
    have hfix := hGE.fixesRadius_extension_iff αc₀ (α (em l)) (ρ := fun _ => X.m) hw' hgk (fun a => (hpos _).le)
      (fun _ => X.m_pos.le) hαc₀.1 hext
    exact ⟨em l, fun h => hl αc₀ hαc₀ (hfix.1 h)⟩
  · refine isLocalizationOf_mono hloc (Algebra.adjoin_mono ?_) hEσ
    rintro z (hz | ⟨b, rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_, rfl⟩
  · intro i
    rcases hxc i with ⟨j, hj⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨j, hj⟩
    · exact Or.inr ⟨_, hb⟩
  · intro j
    rw [← map_div₀]; exact hκσ _ (hdivj j)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end LogRegularLocalRingOverChart

section LocalizationPreservesMonomials

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isUnitMultiple_mono {K : Type u} [Field K] [Algebra k K] {σ : Type} {S T : Set K} {τ : K → MvPowerSeries σ K} {m : K}
    (hST : S ⊆ T) (h : IsUnitMultiple S τ m) : IsUnitMultiple T τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => hST (hu d), hu1, hτ⟩

theorem preservesRingAndMonomials_of_isLocalizationOf {K : Type u} [Field K] [Algebra k K] (hKeep : PreservationProperties k) {η : SeminormPoint k K} (σ : LogRegularLocalRing η) {τs : Type}
    (τ : PowerSeriesHom k K τs) (hmove : IsConstantCoeffSection τ) (E : Subalgebra k K) (hloc : IsLocalizationOf E σ.R) (hkE : Preserves τ E)
    (hsc : ∀ i, IsUnitMultiple (σ.R : Set K) τ (σ.x i)) : σ.PreservesRingAndMonomials τ :=
  ⟨hKeep.kloc τ hmove hkE hloc, hsc⟩

theorem isUnitMultiple_of_dvd_of_isUnitMultiple {K : Type u} [Field K] [Algebra k K] (hKeep : PreservationProperties k) {η : SeminormPoint k K} (σ : LogRegularLocalRing η) {τs : Type}
    (τ : PowerSeriesHom k K τs) (hmove : IsConstantCoeffSection τ) (hk : Preserves τ σ.R) {p₀ m : K} (hp₀ : p₀ ∈ σ.R) (hp0 : p₀ ≠ 0)
    (hsc : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ p₀) (hm : m ∈ σ.R) (hm0 : m ≠ 0) (hdiv : p₀ / m ∈ σ.R) :
    IsUnitMultiple (σ.R : Set K) τ m := by
  refine hKeep.kmono τ (πR := {p₀}) hmove σ.pt hk (by simpa using hp₀) ⟨p₀, rfl, hp0⟩ ?_ hm hm0 ?_
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    obtain ⟨u, hu, -, hτ⟩ := hsc
    intro d
    rw [hτ, coeff_C_mul]
    refine ⟨σ.R.mul_mem hp₀ (GlobalPresentations.mem_of_mem_primeSubfield_bot σ.R (hu d)), 1, ?_⟩
    rw [pow_one, mul_comm]
    exact Submodule.smul_mem _ (⟨_, GlobalPresentations.mem_of_mem_primeSubfield_bot σ.R (hu d)⟩ : σ.R)
      (Submodule.subset_span rfl)
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    refine ⟨hp₀, 1, ?_⟩
    rw [pow_one, show f = (⟨f / m, hdiv⟩ : σ.R) • m by
      show f = f / m * m
      rw [div_mul_cancel₀ _ hm0]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isUnitIn_mul {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_prod {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {β : Type} (s : Finset β) (f : β → K)
    (h : ∀ b ∈ s, IsUnitIn R (f b)) : IsUnitIn R (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsUnitIn, R.one_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end LocalizationPreservesMonomials

end LocalizationPreservesMonomials

section UnitMultipleBot

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitMultiple_bot_one (τ : PowerSeriesHom k K σ) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ 1 :=
  isUnitMultiple_bot_of_eq_C (by rw [map_one, map_one])

theorem isUnitMultiple_bot_mul {τ : PowerSeriesHom k K σ} {f g : K} (hf : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f)
    (hg : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ g) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (f * g) := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  obtain ⟨w, hw, hw1, hgw⟩ := hg
  refine ⟨u * w, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.hasCoeffsIn_mul hu hw, by rw [map_mul, hu1, hw1, mul_one], ?_⟩
  rw [map_mul, hfu, hgw, map_mul]
  ring

theorem isUnitMultiple_bot_inv {τ : PowerSeriesHom k K σ} {f : K} (hf0 : f ≠ 0)
    (hf : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f⁻¹ := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  have h1 : τ f⁻¹ * τ f = 1 := by rw [← map_mul, inv_mul_cancel₀ hf0, map_one]
  have hwu : (C f * τ f⁻¹) * u = 1 := by
    rw [← h1, hfu]
    ring
  refine ⟨C f * τ f⁻¹, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.hasCoeffsIn_inv_of_constantCoeff_eq_one hu hu1 hwu, ?_, ?_⟩
  · have h2 := congrArg constantCoeff hwu
    rw [map_mul, hu1, mul_one, map_one] at h2
    exact h2
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hf0, map_one, one_mul]

theorem isUnitMultiple_bot_zpow {τ : PowerSeriesHom k K σ} {f : K} (hf0 : f ≠ 0)
    (hf : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f)
    (n : ℤ) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (f ^ n) := by
  have hpow : ∀ m : ℕ, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (f ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact isUnitMultiple_bot_one τ
    | succ m ih => rw [pow_succ]; exact isUnitMultiple_bot_mul ih hf
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m => rw [zpow_negSucc]; exact isUnitMultiple_bot_inv (pow_ne_zero _ hf0) (hpow _)

theorem isUnitMultiple_bot_prod {τ : PowerSeriesHom k K σ} {ι : Type*} (s : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ s, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (g i)) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (∏ i ∈ s, g i) :=
  Finset.prod_induction g (IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ)
    (fun _ _ => isUnitMultiple_bot_mul) (isUnitMultiple_bot_one τ) hg

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end UnitMultipleBot

section CubeCoordinateData

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeCoordinateDataExists_of_existsCenterOfGaussPointOnCube (hRS : RegularChartLogCoord k) (hGE : GaussExtensionProperties k) (hB : PowerSeriesHomExtensionLaws k) (hA : PowerSeriesMapProperties k) (hGrad : GradedSubalgebraProperties k) (hBase : SubalgebraSpecProperties k)
    (hKeep : PreservationProperties k) (hVar : VarietyProperties k) (hTS : TorusSplitsHomogeneousCharacters k) (hChainMembersAtGaussPoint : ChainMembersAtGaussPoint k) (hScalingFixesTorus : ScalingMoveFixesTorusSeminorm k) (hRM : MonomialOfRadicalEqBoundary k)
    (hPt : ExistsCenterOfGaussPointOnCube k) (hCK : ChainPreservesChartAdjoin k) : CubeCoordinateDataExists k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hLC hns X A₁ i₁ v η₁ h1 hG
  classical
  have hvc : IsPureTranscendentalBy ic μ := ⟨hLC.cube.indep, hLC.cube.gen⟩
  have hsub : ∀ γ, AlgebraicIndependent i₁.fieldRange (fun b => v (γ, b)) := fun γ =>
    h1.indep.comp _ (fun b b' h => by simpa using h)
  choose κ hκ1 hκ2 using fun γ => exists_algHom_apply_eq_of_isPureTranscendentalBy ic μ i₁ (fun b => v (γ, b)) hvc (hsub γ)
  obtain ⟨s, R, px, l, hs, hCn, hπ, hword, hJ0, hJd, hIsG, hnm, hlT, hpxhom, hvR, ⟨Ainv, -, hAinv, hRA⟩, hγ⟩ :=
    hPt A₀ Ac ι ic μ η Ξ J₀ Q hLC hns X A₁ i₁ v η₁ κ h1 hG hκ1 hκ2
  obtain ⟨hRpt, hRloc, hp0nu, hp0u, ⟨hfixtor, -, S, hSR, hSinv, hSfrac⟩, hlfam⟩ :=
    hChainMembersAtGaussPoint A₁ s η₁ R l (i₁ px) hs hIsG hnm hCn hword hπ (fun q hq => (hlT q hq).1)
  obtain ⟨r, χ, t, hχvars, hχhom, ht, -⟩ := hTS A₁.F.G A₁.c.tor A₁.c.isTor
  have hrng : ∀ γ b, 0 < X.r γ b ∧ X.r γ b < 1 := fun γ b =>
    ⟨(Real.exp_pos _).trans (hLC.rng _ (X.cell γ).1 b).1, (hLC.rng _ (X.cell γ).1 b).2⟩
  have hpx0 : px ≠ 0 := by
    intro h; apply hp0u.2.1; rw [h, map_zero]
  have hgd := fun γ => exists_logRegularLocalRing_liesOverRegularChart hRS hGE hB hRM X hLC.cube h1 hG hrng γ (κ γ) (hκ1 γ) (hκ2 γ) R px hCn.2
    (hγ γ).1 hvR (hγ γ).2.2.1 (hγ γ).2.2.2.1 (hγ γ).2.2.2.2.1 hpx0 (hγ γ).2.2.2.2.2
  choose σ α em hbelow haxis hnon hwit hext hlocσ hxc hdiv using hgd
  obtain ⟨γ₀⟩ : Nonempty X.Γ := by
    obtain ⟨r', hr'⟩ := hLC.ne
    have hηR : IsFractionSubalgebra η.R := by
      obtain ⟨A, hA, hRA', -⟩ := hVar.pt A₀.F.var hLC.mem.1.1
      exact (hBase.pt ⟨A, hA, hRA'⟩).2.2.1
    obtain ⟨ζ', hζ', -⟩ := hGE.ex ic μ r' η hvc hηR (fun b => (Real.exp_pos _).trans (hLC.rng _ hr' b).1)
    obtain ⟨γ, -⟩ := X.cover r' hr' ζ' hζ'
    exact ⟨γ⟩
  obtain ⟨⟨qb, hqb, -⟩, -, -⟩ := hRS.ball (σ γ₀)
  set K₀ := IntermediateField.adjoin k (A₁.F.G.pc 0 : Set A₁.K) with hK₀
  refine ⟨s, R, i₁ px, r, K₀, χ, l, List.ofFn (fun a => t a) ++ l, σ, α, em, κ, σ γ₀, qb, hs, hCn, hπ, hword,
    fun x hx => List.mem_append_right _ hx, hJ0, hJd, trdeg_adjoin_component_zero_le_effectiveDim h1, ?_, hχhom, coe_adjoin_component_zero _,
    fun γ => ⟨hκ1 γ, hκ2 γ, hext γ⟩⟩
  obtain ⟨σ₁, hw₁⟩ := h1.wt
  have hv0 : ∀ a, v a ≠ 0 := fun a => h1.indep.ne_zero a
  have hvhom : ∀ x, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (v x) := by
    intro x
    have := hw₁ 0 (Pi.single x 1) 1 A₀.F.G.one
    rw [map_one, one_mul, Finset.prod_eq_single x (fun b _ hb => by simp [hb]) (by simp)] at this
    simp only [Pi.single_eq_same, zpow_one] at this
    exact ⟨_, this⟩
  obtain ⟨l0, hl0⟩ := hpxhom
  have hp0hom : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (i₁ px) := by
    have := hw₁ l0 0 px hl0
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    exact ⟨_, this⟩
  have hphom : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G (i₁ px * ∏ a, v a) := by
    have := hw₁ l0 (fun _ => 1) px hl0
    simp only [zpow_one] at this
    exact ⟨_, this⟩
  have htsc : ∀ a f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₁.F.G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) A₁.K) : Set A₁.K) (t a).τ f :=
    fun a => (ht a).2.2.2.2.2
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 := fun a => (hrng a.1 a.2).1
  have hunit : ∀ a, IsUnitIn η₁.R (v a) := (hGE.top ⟨h1.indep, h1.gen⟩ hG hpos).2
  have hp0R : i₁ px ∈ R := hp0nu.1
  have hpR : i₁ px * ∏ a, v a ∈ R := R.mul_mem hp0R (Subalgebra.prod_mem _ fun x _ => hvR x)
  have hdivR : ∀ x, i₁ px / v x ∈ R := by
    intro x
    have h := (hγ x.1).1 _ ((hγ x.1).2.2.2.1 x.2).2
    rwa [map_div₀, hκ1, hκ2] at h
  have hp0 : i₁ px * ∏ a, v a ≠ 0 :=
    mul_ne_zero hp0u.2.1 (Finset.prod_ne_zero_iff.2 fun x _ => hv0 x)
  have hpMono : i₁ px * ∏ a, v a ∈ monomials A₁.boundaryIdeal R := by
    refine ⟨hpR, hp0, ?_⟩
    rw [hπ]
    intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R.mul_mem a.2 hp0R, Fintype.card (X.Γ × ι) + 1, ?_⟩
    have e1 : (a • i₁ px) ^ (Fintype.card (X.Γ × ι) + 1) =
        ((a : A₁.K) ^ (Fintype.card (X.Γ × ι) + 1) * ∏ x, (i₁ px / v x)) * (i₁ px * ∏ x, v x) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
      show ((a : A₁.K) * i₁ px) ^ _ = _
      field_simp [Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ Finset.univ) => hv0 x]
      ring
    rw [e1]
    exact Submodule.smul_mem _ (⟨_, R.mul_mem (R.pow_mem a.2 _) (Subalgebra.prod_mem _ fun x _ => hdivR x)⟩ : R)
      (Submodule.subset_span rfl)
  have hmemP : ∀ q ∈ List.ofFn (fun a => t a) ++ l, (∃ a, q = t a) ∨ q ∈ l := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hq; exact Or.inl ⟨a, rfl⟩
    · exact Or.inr hq
  obtain ⟨Acinv, -, hAcinv, hCA⟩ := (hγ γ₀).2.1
  set E := Algebra.adjoin k (κ γ₀ '' ((X.C γ₀).R : Set Ac.K) ∪ Set.range v) with hE
  have hEσ : (E : Set A₁.K) ⊆ ((σ γ₀).R : Set A₁.K) := fun z hz => (hlocσ γ₀).1 hz
  have hp0σ : i₁ px ∈ (σ γ₀).R := hEσ (Algebra.subset_adjoin (Or.inl ⟨ic px, (hγ γ₀).2.2.1, hκ1 γ₀ px⟩))
  have hxσ : ∀ i, (σ γ₀).x i ∈ (σ γ₀).R := fun i => ((hRS.mon (σ γ₀)).1 i).1
  have hkept : ∀ q ∈ List.ofFn (fun a => t a) ++ l, (σ γ₀).PreservesRingAndMonomials q.τ := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · have hkE := preserves_adjoin_image_union_range hA hGrad hBase hKeep Ac.F.G A₁.F.G (κ γ₀)
        (isHomogeneous_map_of_mem_component hLC.cube h1 (κ γ₀) γ₀ (hκ1 γ₀) (hκ2 γ₀)) (t a).τ (t a).id0 (htsc a) Acinv (X.C γ₀).R
        hAcinv hCA v hvhom
      have hkσ : Preserves (t a).τ (σ γ₀).R := hKeep.kloc (t a).τ (t a).id0 hkE (hlocσ γ₀)
      refine preservesRingAndMonomials_of_isLocalizationOf hKeep (σ γ₀) (t a).τ (t a).id0 E (hlocσ γ₀) hkE fun i => ?_
      rcases hxc γ₀ i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]
        have hm := hxσ i; rw [hj] at hm
        have hm0 := (σ γ₀).x_ne i; rw [hj] at hm0
        have hd := hdiv γ₀ j; rw [hκ1] at hd
        exact isUnitMultiple_of_dvd_of_isUnitMultiple hKeep (σ γ₀) (t a).τ (t a).id0 hkσ hp0σ hp0u.2.1 (htsc a _ hp0hom) hm hm0 hd
      · rw [hx]; exact isUnitMultiple_of_isUnitMultiple_bot (htsc a _ (hvhom x))
    · obtain ⟨hkE, hscE, hfixv⟩ := hCK A₀ Ac ι ic μ η Ξ J₀ Q hLC X A₁ i₁ v η₁ κ h1 hG hκ1 hκ2 s R l hs hCn hword
        (fun γ => (hγ γ).1) γ₀ q hq
      refine preservesRingAndMonomials_of_isLocalizationOf hKeep (σ γ₀) q.τ q.id0 E (hlocσ γ₀) hkE fun i => ?_
      rcases hxc γ₀ i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]; exact isUnitMultiple_mono (k := k) hEσ (hscE j)
      · rw [hx]; exact isUnitMultiple_of_eq_C (hfixv x)
  have hpU : ¬ IsUnitIn R (i₁ px * ∏ a, v a) := by
    intro hU
    apply hp0nu.2
    refine ⟨hp0R, hp0u.2.1, ?_⟩
    have : (i₁ px)⁻¹ = (∏ a, v a) * (i₁ px * ∏ a, v a)⁻¹ := by
      field_simp [hp0u.2.1, Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ Finset.univ) => hv0 x]
    rw [this]; exact R.mul_mem (Subalgebra.prod_mem _ fun x _ => hvR x) hU.2.2
  have hfam : ∀ q ∈ List.ofFn (fun a => t a) ++ l, ∃ S, IsFamily η₁ R S q := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · have hT : η₁.v (t a).T ≤ 1 := by rw [(ht a).2.2.1, η₁.one]
      exact ⟨S, IsFamily.mk (ht a).2.1 hT
        (hScalingFixesTorus A₁.F.G A₁.c.tor (t a).τ η₁ Ainv R A₁.c.isTor (t a).id0 (htsc a) hfixtor hAinv hRA hCn.2 hRloc)
        hSfrac ((ht a).2.2.2.2.1 S R hSinv hSR (hBase.pt hRpt).1)⟩
    · exact (hlfam q hq).1
  have hkeeps : ∀ q ∈ List.ofFn (fun a => t a) ++ l, Preserves q.τ R ∧ IsUnitMultiple (R : Set A₁.K) q.τ (i₁ px * ∏ a, v a) := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · exact ⟨preserves_of_mem_spec hGrad hBase hKeep A₁.F.G (t a).τ (t a).id0 (htsc a) hAinv hRA,
        isUnitMultiple_of_isUnitMultiple_bot (htsc a _ hphom)⟩
    · exact ⟨(hlfam q hq).2.1, (hlfam q hq).2.2 _ hpMono⟩
  have hdata : CentredPointData K₀ χ η₁ R (List.ofFn (fun a => t a) ++ l) (i₁ px * ∏ a, v a) :=
    { pt := hRpt, cen := hCn.2, loc := hRloc, p_mem := ⟨hpR, hpU⟩,
      p_unit := isUnitIn_mul hp0u (isUnitIn_prod _ _ fun x _ => hunit x), vars := hχvars,
      exists_torus := fun i => ⟨t i, List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩), (ht i).1⟩,
      fam := hfam, keeps := hkeeps }
  have htor : ∀ γ l, ¬ (l ∈ Set.range (em γ)) → (∀ f ∈ K₀, α γ l f = C f) ∧
      ∀ i, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) A₁.K) : Set A₁.K) (α γ l) (χ i) := by
    intro γ l hl
    refine ⟨fun f hf => ?_, fun i => ?_⟩
    · have hf' : f ∈ A₁.F.G.pc 0 := by
        rw [← SetLike.mem_coe, ← coe_adjoin_component_zero A₁.F.G]; exact hf
      obtain ⟨g, -, rfl⟩ := exists_eq_of_mem_component_zero A₀.F.G A₁.F.G σ₁ i₁ v hv0 ⟨h1.indep, h1.gen⟩ hw₁ hf'
      exact (hnon γ l hl).1 g
    · obtain ⟨w, hwχ⟩ := hχhom i
      by_cases h0 : χ i = 0
      · rw [h0]; exact isUnitMultiple_bot_of_eq_C (by rw [map_zero, map_zero])
      obtain ⟨l', e, g, -, heq, -⟩ := exists_eq_mul_monomial_of_mem_component A₀.F.G A₁.F.G σ₁ i₁ v hv0 ⟨h1.indep, h1.gen⟩ hw₁ hwχ h0
      rw [heq]
      exact isUnitMultiple_bot_mul (isUnitMultiple_bot_of_eq_C ((hnon γ l hl).1 g))
        (isUnitMultiple_bot_prod _ _ fun x _ => isUnitMultiple_bot_zpow (hv0 x) ((hnon γ l hl).2 x) (e x))
  have hTmem : ∀ q ∈ List.ofFn (fun a => t a) ++ l, q.T ∈ R := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · rw [(ht a).2.2.1]; exact R.one_mem
    · exact (hlT q hq).2
  exact
    { data := hdata, below := hbelow, axis := haxis, tor := htor,
      D_ge := X.D_ge, m_pos := X.m_pos, m_lt := X.m_lt, wit := hwit, belowτ := hbelow γ₀, ball := hqb,
      kept := hkept, T_mem := hTmem }
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end CubeCoordinateData
