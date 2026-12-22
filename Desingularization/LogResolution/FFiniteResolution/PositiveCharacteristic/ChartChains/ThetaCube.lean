module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallInvariance
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ExtensionFixingVariables
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition

@[expose] public section

section ExpNegRadius

section CubePrincipalPullback

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem dominates_trans {K : Type u} [Field K] [Algebra k K] {R S T : Subalgebra k K} (h1 : Dominates S R)
    (h2 : Dominates T S) : Dominates T R :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem exists_dominated_hasCenter_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') :
    ∃ R ∈ A.space, Dominates R' (R.map i) ∧ IsLocalSubalgebra (R'.comap i) ∧ Dominates (R'.comap i) R ∧ w.HasCenterOn R ∧
      (∀ J : IdealSheaf k A.K, pullbackIdeal i A.space J R' = spanIn R' (i '' J R)) ∧
      (∀ g, A.F.π R = spanIn R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R') := by
  have hR'm : R' ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, hloc, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π ⟨hc.pos, hc.indep, hc.gen⟩ A.F.var A.F.idl A.pp R' hR'm
  refine ⟨R, hR, hd, hloc, hdom, hasCenter_of_dominates (hasCenter_comap i hr hc') hdom, hpull, fun g hπ a => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := (hg g hπ).2 a
  exact ⟨h1, h2, h3⟩

theorem pullbackIdeal_eq_spanIn_image (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra k A.K} (hR₃ : R₃ ∈ A.space) (hc₃ : w.HasCenterOn R₃)
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R')
    (J : IdealSheaf k A.K) : pullback B.space (pullbackIdeal i A.space J) S = spanIn S (i '' J R₃) := by
  obtain ⟨R, hR, -, -, -, hcR, hpull, -⟩ := exists_dominated_hasCenter_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, spanIn_spanIn_of_le hSR'.1]

theorem principal_pullback_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A₀ A₁ AU : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {iU : A₀.K →ₐ[k] AU.K} {i : A₁.K →ₐ[k] AU.K} (hi : ∀ f, i (i₁ f) = iU f) {ι₁ ιU : Type} [Fintype ι₁]
    [Fintype ιU] {v : ι₁ → A₁.K} {u : ιU → AU.K} {N₁ : ι₁ → ℕ} {NU : ιU → ℕ} (hc₁ : IsCube A₀ A₁ i₁ v N₁)
    (hcU : IsCube A₀ AU iU u NU) {η : A₀.Point} {η₁ : A₁.Point} {η' : AU.Point} (hr₁ : IsRestriction i₁ η₁ η)
    (hrU : IsRestriction iU η' η) {R R₁ : Subalgebra k A₁.K} {z R₀ : Subalgebra k AU.K} (hR₁ : R₁ ∈ A₁.space)
    (hRR₁ : Dominates R R₁) (hRc : η₁.HasCenterOn R) (hR₀ : R₀ ∈ AU.space) (hzR₀ : Dominates z R₀) (hzc : η'.HasCenterOn z)
    (hRz : ∀ x ∈ R, i x ∈ z) (J : IdealSheaf k A₀.K) (hP : IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space J)) R) :
    IsPrincipalAt (pullback AU.space (pullbackIdeal iU A₀.space J)) z := by
  have hc₁' : η₁.HasCenterOn R₁ := hasCenter_of_dominates hRc hRR₁
  have hc₀ : η'.HasCenterOn R₀ := hasCenter_of_dominates hzc hzR₀
  obtain ⟨R₃, hR₃, -, -, -, hc₃, -, -⟩ := exists_dominated_hasCenter_of_isCube hL hQ hc₁ hr₁ hR₁ hc₁'
  have e1 := pullbackIdeal_eq_spanIn_image hL hQ hc₁ hr₁ hR₃ hc₃ hR₁ hc₁' (hL.valuation_point.cen_loc hRc) hRR₁ J
  have e2 := pullbackIdeal_eq_spanIn_image hL hQ hcU hrU hR₃ hc₃ hR₀ hc₀ (hL.valuation_point.cen_loc hzc) hzR₀ J
  obtain ⟨g, hg⟩ := hP
  refine ⟨i g, ?_⟩
  rw [e2]
  have e3 : iU '' J R₃ = i '' (i₁ '' J R₃) := by
    rw [Set.image_image]; exact Set.image_congr (fun x _ => (hi x).symm)
  rw [e3, ← spanIn_image_spanIn i hRz, ← e1, hg, spanIn_image_spanIn i hRz, Set.image_singleton]

theorem isConstantCoeffSection_scale {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : σ → K) {τ : K → MvPowerSeries σ K}
    (h : IsConstantCoeffSection τ) : IsConstantCoeffSection (rescaleFamily w τ) := by
  intro f
  show constantCoeff (rescale w (τ f)) = f
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, h f]
  simp

noncomputable def rescaleCompAlgHom {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : σ → K) (τ : PowerSeriesHom k K σ) : PowerSeriesHom k K σ :=
  { (MvPowerSeries.rescale w).comp τ.toRingHom with
    commutes' := fun c => by
      classical
      ext d
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        MvPowerSeries.algebraMap_apply, coeff_rescale, coeff_C]
      split_ifs with h
      · subst h; simp
      · simp }

theorem preservesRingAndMonomials_scaled_of_cellData (hS : PowerSeriesHomExtensionLaws k) (hR : RegularChartLogCoord k) {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf k Ac.K} {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ AU : LocalizedFrame k}
    (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K)
    (hgen₁ : IntermediateField.adjoin k (Set.range i₁ ∪ Set.range v) = ⊤) (iU : A₀.K →ₐ[k] AU.K) {sN : ℕ}
    (u : (X.Γ × ι) ⊕ Fin sN → AU.K) (hgenU : IntermediateField.adjoin k (Set.range iU ∪ Set.range u) = ⊤)
    (i : A₁.K →ₐ[k] AU.K) (hi1 : ∀ f, i (i₁ f) = iU f) (hiv : ∀ a, i (v a) = u (Sum.inl a)) (cs : Fin sN → ℝ)
    {η₁ : A₁.Point} (σ : X.Γ → LogRegularLocalRing η₁) (α : ∀ γ, (σ γ).CoordinateIndex → PowerSeriesHom k A₁.K Unit) (em : ∀ γ, (X.C γ).CoordinateIndex ↪ (σ γ).CoordinateIndex)
    (κ : X.Γ → (Ac.K →ₐ[k] A₁.K))
    (hκ : ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : PowerSeriesHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        IsExtensionFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a)))
    (ℓ : ∀ γ, (σ γ).CoordinateIndex → Fin sN) (Fz : ∀ γ, (σ γ).CoordinateIndex → Prop)
    (hFz : ∀ γ, ∃ l, (fun γ a => a ∈ Set.range (em γ)) γ l ∧ Fz γ l ∧ X.D * cs (ℓ γ l) ≤ 1 ∧
      ∀ l', ¬ Fz γ l' → X.D ^ 2 * cs (ℓ γ l) ≤ cs (ℓ γ l'))
    {η' : AU.Point} (C : LogRegularLocalRing η') (g : AU.K) (hπ : AU.boundaryIdeal C.R = spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g})
    (hax : ∀ γ l (α' : PowerSeriesHom k AU.K Unit), IsExtensionFixing i (fun b => u (Sum.inr b)) (α γ l) α' →
      C.PreservesRingAndMonomials (rescaleFamily (fun _ => u (Sum.inr (ℓ γ l))) α') ∧
        (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleFamily (fun _ => u (Sum.inr (ℓ γ l))) α')))
    (γ : X.Γ) :
    let c : (X.Γ × ι) ⊕ Fin sN → ℝ := Sum.elim (fun a => X.r a.1 a.2) cs
    ∃ (cp : ι ↪ (X.Γ × ι) ⊕ Fin sN) (κ' : Ac.K →ₐ[k] AU.K) (ℓ' : (X.C γ).CoordinateIndex → (X.Γ × ι) ⊕ Fin sN)
      (Fz' : (X.C γ).CoordinateIndex → Prop),
      (∀ f, κ' (ic f) = iU f) ∧ (∀ b, κ' (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ' l ∉ Set.range cp) ∧
      (∃ l, Fz' l ∧ X.D * c (ℓ' l) ≤ 1 ∧ ∀ l', ¬ Fz' l' → X.D ^ 2 * c (ℓ' l) ≤ c (ℓ' l')) ∧
      ∀ l (αc : PowerSeriesHom k Ac.K Unit) (αU : PowerSeriesHom k AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        IsExtensionFixing κ' (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        Preserves (rescaleFamily (fun _ => u (ℓ' l)) αU) C.R ∧ (∀ m ∈ monomials AU.boundaryIdeal C.R, IsUnitMultiple C.R (rescaleFamily (fun _ => u (ℓ' l)) αU) m) ∧
        (Fz' l → MovesVisibly C.R {m | ∃ a ∈ monomials AU.boundaryIdeal C.R, ∃ b ∈ monomials AU.boundaryIdeal C.R, m = a / b} (rescaleFamily (fun _ => u (ℓ' l)) αU)) := by
  intro c
  let cp : ι ↪ (X.Γ × ι) ⊕ Fin sN := ⟨fun b => Sum.inl (γ, b), fun b b' h => by simpa using h⟩
  have hcp : ∀ a, a ∈ Set.range cp ↔ ∃ b, a = Sum.inl (γ, b) := fun a => by
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
  obtain ⟨hκ1, hκ2, hκ3⟩ := hκ γ
  refine ⟨cp, i.comp (κ γ), fun a => Sum.inr (ℓ γ (em γ a)), fun a => Fz γ (em γ a), fun f => ?_,
    fun b => ⟨?_, rfl⟩, fun l => ?_, ?_, ?_⟩
  · simp [hκ1, hi1]
  · show (i.comp (κ γ)) (μ b) = u (Sum.inl (γ, b)); rw [AlgHom.comp_apply, hκ2, hiv]
  · rw [hcp]; rintro ⟨b, hb⟩; cases hb
  · obtain ⟨l, ⟨a, rfl⟩, hz, h1, h2⟩ := hFz γ
    exact ⟨a, hz, h1, fun l' hl' => h2 _ hl'⟩
  · intro l αc αU hax' hU
    have hgenγ : IntermediateField.adjoin k (Set.range (κ γ) ∪
        Set.range (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x)) = ⊤ := by
      refine le_antisymm le_top (hgen₁ ▸ IntermediateField.adjoin_le_iff.2 ?_)
      rintro _ (⟨f, rfl⟩ | ⟨x, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨ic f, hκ1 f⟩)
      · by_cases hx : x.1 = γ
        · refine IntermediateField.subset_adjoin _ _ (Or.inl ⟨μ x.2, ?_⟩)
          rw [hκ2]; congr 1; ext <;> simp [hx]
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨x, hx⟩, rfl⟩)
    have hgenU' : IntermediateField.adjoin k (Set.range (i.comp (κ γ)) ∪
        Set.range (fun a : {a // a ∉ Set.range cp} => u a)) = ⊤ := by
      refine le_antisymm le_top (hgenU ▸ IntermediateField.adjoin_le_iff.2 ?_)
      rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨ic f, by simp [hκ1, hi1]⟩)
      · by_cases ha : a ∈ Set.range cp
        · obtain ⟨b, rfl⟩ := ha
          exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨μ b, by
            show (i.comp (κ γ)) (μ b) = u (Sum.inl (γ, b)); rw [AlgHom.comp_apply, hκ2, hiv]⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨a, ha⟩, rfl⟩)
    have hnl : ∀ x : {x : X.Γ × ι // x.1 ≠ γ}, Sum.inl x.1 ∉ Set.range cp := by
      intro x; rw [hcp]; rintro ⟨b, hb⟩; exact x.2 (congrArg Prod.fst (Sum.inl_injective hb))
    have hnr : ∀ b : Fin sN, (Sum.inr b : (X.Γ × ι) ⊕ Fin sN) ∉ Set.range cp := by
      intro b; rw [hcp]; rintro ⟨b', hb⟩; cases hb
    have hext : IsExtensionFixing i (fun b => u (Sum.inr b)) (α γ (em γ l)) αU :=
      isExtensionFixing_of_comp hS (κ γ) _ i (fun a : {a // a ∉ Set.range cp} => u a) (fun b => u (Sum.inr b)) hgenγ
        (fun x => ⟨⟨Sum.inl x.1, hnl x⟩, hiv x.1⟩) (fun b => ⟨⟨Sum.inr b, hnr b⟩, rfl⟩) αc _ αU (hκ3 l αc hax') hU
    have hmv : IsConstantCoeffSection αU := isConstantCoeffSection_of_isExtensionFixing hS _ _ hgenU' αc αU hax'.1 hU
    obtain ⟨hk1, hk2⟩ := hax γ (em γ l) αU hext
    obtain ⟨o1, o2, o3⟩ := preserves_of_preservesRingAndMonomials_of_eq_spanIn hR C hπ hg hg1 hg2 (rescaleCompAlgHom (k := k) (fun _ => u (Sum.inr (ℓ γ (em γ l)))) αU)
      (isConstantCoeffSection_scale (k := k) _ hmv) hk1
    exact ⟨o1, o2, fun hz => o3 (hk2 hz)⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end CubePrincipalPullback

section ExpNegRadius

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b := by
  intro l l' h
  induction h with
  | nil =>
    intro b hb
    cases hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem prod_zpow_single {K' : Type u} [Field K'] {s : ℕ} (v : Fin s → K') (b : Fin s) (n : ℤ) :
    ∏ a, v a ^ ((Pi.single b n : Fin s → ℤ) a) = v b ^ n := by
  rw [Finset.prod_eq_single b]
  · rw [Pi.single_eq_same]
  · intro a _ hab
    rw [Pi.single_eq_of_ne hab, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem spanIn_subset_of_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K}
    (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => h hy) R.zero_mem
    (fun _ _ _ _ ha hb => R.add_mem ha hb) (fun a y _ hy => ?_) hx
  exact R.mul_mem a.2 hy

theorem exists_pos_exp_neg_lt {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, 0 < N ∧ Real.exp (-(N : ℝ)) < c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log c)
  refine ⟨n + 1, n.succ_pos, ?_⟩
  rw [← Real.exp_log hc]
  apply Real.exp_lt_exp.2
  push_cast
  linarith
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end ExpNegRadius

end ExpNegRadius

section GaussPointModelRadii

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_radii_gaussPointModel_of_isCube (hL : CommutativeAlgebraHypotheses k) (hC : OrderCalculus k) (hFC : FamilyHypotheses k) (hFL : FamilyProperties k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) (hG : GaussExtensionProperties k)
    (hR : RegularChartLogCoord k) (hCC : CentersOnCubesAndBlowups k) (hMA : ExistsStableIdealOfDominatedBlowupChartPoint k) (hTK : TorusPreservesSpanOfWeightBasis k) (hGC : GaussPointsOfCubes k)
    (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinTrans k) (hVA : IndependentVarsAppend k) (hCancel : CubeCancellation k) {n : ℕ} (hDirectionConclusion : DirectionConclusionOfBallInvariant k n) (hGaussExtInvariantUnderBall : GaussExtensionInvariantUnderBall k)
    {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf k Ac.K}
    {J₀ : IdealSheaf k A₀.K} {Q : Set (ι → ℝ)} (hn : A₀.effectiveDim ≤ n) (hIn : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point)
    (hc₁ : IsCube A₀ A₁ i₁ v (fun _ => 1)) (hg₁ : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁)
    (hD : CubeCoordinateData X J₀ A₁ i₁ v η₁)
    (hlift : ∀ (K' : Type u) [Field K'] [Algebra k K'] (j : A₀.K →ₐ[k] K') (w : X.Γ × ι → K'),
      AlgebraicIndependent j.fieldRange w → ∃ i : A₁.K →ₐ[k] K', (∀ f, i (i₁ f) = j f) ∧ ∀ a, i (v a) = w a) :
    ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ),
      (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
      ∀ (AU : LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (η' : AU.Point), IsCube A₀ AU iU u N →
        IsGaussExtension iU u c η η' → GaussPointModel X J₀ AU iU u c η' := by
  classical
  obtain ⟨s, R, p₀, j, K₀, χ, l, P, σ, α, em, κ, τ, q, hs, hRcn, hπR, hw, hlP, hJ₀, hJd, htr, hAxIn, hχ, hK₀, hκ⟩ := hD
  have hOut : DirectionConclusion η₁ R P (p₀ * ∏ a, v a) σ α (fun γ a => a ∈ Set.range (em γ)) X.D := by
    have htr' : Algebra.trdeg k K₀ ≤ n := htr.trans (by exact_mod_cast hn)
    exact hDirectionConclusion K₀ χ η₁ R P _ X.Γ σ α _ X.D X.m τ q hAxIn htr' (hGaussExtInvariantUnderBall i₁ v _ η η₁ ⟨hc₁.indep, hc₁.gen⟩
      (fun a => lt_trans (Real.exp_pos _) (hIn.rng _ (X.cell a.1).1 a.2).1) hg₁ hIn.thk.1 hIn.thk.2)
  obtain ⟨sN, M, cs, ℓ, Fz, B₀, hcs, hB₀, hFz, hAx⟩ := hOut
  choose Nr hNr using fun b => exists_pos_exp_neg_lt (hcs b).1
  have hr : ∀ a : X.Γ × ι, Real.exp (-1) < X.r a.1 a.2 ∧ X.r a.1 a.2 < 1 := fun a =>
    hIn.rng _ (X.cell a.1).1 a.2
  refine ⟨(X.Γ × ι) ⊕ Fin sN, inferInstance, Sum.elim (fun _ => 1) Nr, Sum.elim (fun a => X.r a.1 a.2) cs, ?_, ?_⟩
  · rintro (a | b)
    · exact ⟨one_pos, by simpa using (hr a).1, (hr a).2⟩
    · exact ⟨(hNr b).1, (hNr b).2, (hcs b).2⟩
  intro AU iU u η' hcU hgU
  set cU : (X.Γ × ι) ⊕ Fin sN → ℝ := Sum.elim (fun a => X.r a.1 a.2) cs with hcU_def
  set NU : (X.Γ × ι) ⊕ Fin sN → ℕ := Sum.elim (fun _ => 1) Nr with hNU_def
  set v' : Fin sN → AU.K := fun b => u (Sum.inr b) with hv'_def
  obtain ⟨i, hi1, hiv⟩ := hlift AU.K iU (fun a => u (Sum.inl a)) (hcU.indep.comp Sum.inl Sum.inl_injective)
  have hiU : i.comp i₁ = iU := AlgHom.ext hi1
  have hcU' : IsCube A₀ AU (i.comp i₁) u NU := by rw [hiU]; exact hcU
  have hc' : IsCube A₁ AU i v' Nr := hCancel A₀ A₁ AU i₁ i (X.Γ × ι) (Fin sN) _ (Equiv.refl _) v u NU hc₁ hcU' hiv
  have hv₁ : IsPureTranscendentalBy i₁ v := ⟨hc₁.indep, hc₁.gen⟩
  have hv' : IsPureTranscendentalBy i v' := ⟨hc'.indep, hc'.gen⟩
  have hpos : ∀ a, 0 < cU a := by
    rintro (a | b)
    · exact lt_trans (Real.exp_pos _) (hr a).1
    · exact (hcs b).1
  have hg' : IsGaussExtension i v' cs η₁ η' :=
    ((hG.trans (Equiv.refl _) hv₁ hv' (fun a => (hiv a).symm) (fun a => rfl) hpos).2 hg₁).2
      (by rw [hiU]; exact hgU)
  have hη't : η' ∈ AU.F.tube AU.space := by
    refine ((hGC A₀ AU iU _ u NU hcU).2 η η' cU hIn.mem.1 (fun a => ⟨?_, ?_⟩) hgU).1
    · have hnm : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hIn.mem.2
      rw [hnm, ← Real.exp_nat_mul]
      rcases a with a | b
      · show Real.exp (((1 : ℕ) : ℝ) * -1) ≤ X.r a.1 a.2
        simpa using (hr a).1.le
      · show Real.exp (((Nr b : ℕ) : ℝ) * -1) ≤ cs b
        rw [mul_neg_one]; exact (hNr b).2.le
    · rcases a with a | b
      · exact (hr a).2.le
      · exact (hcs b).2.le
  have hCF' := hFL.cubeProperties A₁ AU i (Fin sN) v' Nr hc'
  have hCFU := hFL.cubeProperties A₀ AU iU _ u NU hcU
  have hst₁ : AU.IsStable (pullbackIdeal i A₁.space s) := hCF'.2.2.2.1 s hs
  obtain ⟨y', hy'cn, -⟩ := hC.cn.ex hst₁.1 hη't
  obtain ⟨hπy', hy'sp⟩ := hCC.1 A₁ AU i (Fin sN) v' Nr hc' s hs.1 η' hη't η₁ R y' p₀ hg'.1 hRcn hy'cn hπR
  obtain ⟨R₀, hR₀, hy'R₀, hcR₀⟩ := exists_dominated_hasCenter_of_mem_normalizedBlowup hy'cn.1 hy'cn.2
  obtain ⟨R₁, hR₁, hRR₁, hcR₁⟩ := exists_dominated_hasCenter_of_mem_normalizedBlowup hRcn.1 hRcn.2
  obtain ⟨R₁', hR₁', -, hloc₀, hdom₀, hc₁', -, -⟩ := exists_dominated_hasCenter_of_isCube hL hQ hc' hg'.1 hR₀ hcR₀
  obtain rfl : R₁ = R₁' := (hL.valuation_point.cen_uniq A₁.F.var hR₁' hR₁ hc₁' hcR₁).symm
  obtain ⟨R₃, hR₃, hd₃, -, -, hc₃, hpull₃, hdiv₃⟩ := exists_dominated_hasCenter_of_isCube hL hQ hc₁ hg₁.1 hR₁ hcR₁
  obtain ⟨g₀, hg₀⟩ := A₀.pp R₃ hR₃
  set P₁ : A₁.K := p₀ * ∏ a, v a with hP₁
  have hPR : P₁ ∈ R := hAxIn.data.p_mem.1
  have hPne : P₁ ≠ 0 := hAxIn.data.p_unit.2.1
  have hp₀ne : p₀ ≠ 0 := left_ne_zero_of_mul hPne
  have hvR : ∀ a, v a ∈ R := fun a => hRR₁.1 (hdiv₃ g₀ hg₀ a).1
  have hvne : ∀ a, v a ≠ 0 := fun a => (hdiv₃ g₀ hg₀ a).2.1
  have hRloc : BirationalSubalgebras.IsLocalSubalgebra R := hL.valuation_point.cen_loc hRcn.2
  have hπR1 : A₁.boundaryIdeal R = spanIn R {i₁ g₀} := by
    show pullback A₁.F.X A₁.F.π R = _
    rw [hL.idls.pull_at A₁.F.var hR₁ hRloc hRR₁, hc₁.π_eq R₁ hR₁, hpull₃, hg₀, spanIn_spanIn_of_le hRR₁.1,
      spanIn_image_spanIn i₁ (fun x hx => hRR₁.1 (hd₃.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))), Set.image_singleton]
  have hRcn_p₀ : p₀ ∈ R := by
    have : p₀ ∈ spanIn R {p₀} := mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩
    rw [← hπR] at this
    have hπsub : A₁.F.π R₁ ⊆ R := fun x hx =>
      hRR₁.1 ((hL.idls.at_pt ⟨subset_rfl, fun R hR => hL.var.pt A₁.F.var hR⟩ A₁.F.idl hR₁).1 hx)
    have e : A₁.boundaryIdeal R = spanIn R (A₁.F.π R₁) := hL.idls.pull_at A₁.F.var hR₁ (hL.valuation_point.cen_loc hRcn.2) hRR₁
    rw [e] at this
    exact spanIn_subset_of_subset hπsub this
  have hp₀div : ∀ a, p₀ / v a ∈ R := by
    intro a
    have h1 : p₀ ∈ spanIn R {i₁ g₀} := by
      rw [← hπR1, hπR]; exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩
    obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 h1
    have h2 := (hdiv₃ g₀ hg₀ a).2.2
    rw [pow_one] at h2
    rw [hre, mul_div_assoc]
    exact R.mul_mem hr (hRR₁.1 h2)
  have hy'sub := subset_of_mem_spec_normalization_adjoin hL.base hy'sp
  have hy'loc : BirationalSubalgebras.IsLocalSubalgebra y' := hL.valuation_point.cen_loc hy'cn.2
  have hv'ne : ∀ b, v' b ≠ 0 := fun b => ((hCF'.2.2.2.2.2.1 b).2 R₀ hR₀).2.1
  set W : AU.K := ∏ a : X.Γ × ι, u (Sum.inl a) with hW
  have hiP : i P₁ = i p₀ * W := by
    rw [hP₁, map_mul, map_prod]; simp only [hiv]; rfl
  set bI : IdealSheaf k AU.K := powIdeal (mulIdeal AU.F.π (principalIdeal (k := k) W)) M with hbI_def
  have hbI : AU.IsStable bI := by
    have h1 : AU.IsStable (principalIdeal (k := k) W) := isStable_principalIdeal_prod hC AU Finset.univ (fun a => u (Sum.inl a))
      (fun a => (hCFU.2.2.2.2.2.1 (Sum.inl a)).1)
    exact ((hC.see.st AU).2.2 _ _ ((hC.see.st AU).2.2 _ _ (hC.see.st AU).2.1 h1).1 (hC.see.st AU).2.1).2.2 M
  have hbg : ∀ S : Subalgebra k AU.K, BirationalSubalgebras.IsLocalSubalgebra S → Dominates S R₀ → y' ≤ S → pullback AU.space bI S = spanIn S {(i P₁) ^ M} := by
    intro S hS hd hle
    have hops := hL.idls.pull_ops (I := mulIdeal AU.F.π (principalIdeal (k := k) W)) (J := AU.F.π) AU.F.var hS ⟨R₀, hR₀, hd⟩
    have hops2 := hL.idls.pull_ops (I := AU.F.π) (J := principalIdeal W) AU.F.var hS ⟨R₀, hR₀, hd⟩
    have hpπ : pullback AU.space AU.F.π S = spanIn S {i p₀} := by
      rw [pullback_eq_spanIn_pullback_of_le hL.idls AU.F.var AU.F.π hR₀ hy'loc hS hy'R₀ hd hle]
      have : pullback AU.space AU.F.π y' = spanIn y' {i p₀} := hπy'
      rw [this, spanIn_spanIn_of_le hle]
    have hpW : pullback AU.space (principalIdeal (k := k) W) S = spanIn S {W} := pullback_principalIdeal hL.idls AU.F.var W hR₀ hS hd
    have hPi : pullback AU.space (mulIdeal AU.F.π (principalIdeal (k := k) W)) S = spanIn S {i P₁} := by
      rw [hops2.1]
      have e : mulIdeal (pullback AU.space AU.F.π) (pullback AU.space (principalIdeal (k := k) W)) S =
          spanIn S {f | ∃ a ∈ pullback AU.space AU.F.π S, ∃ b ∈ pullback AU.space (principalIdeal (k := k) W) S, f = a * b} := rfl
      rw [e, hpπ, hpW, spanIn_mul_spanIn_singleton, ← hiP]
    rw [hbI_def, hops.2.2 M]
    have e : powIdeal (pullback AU.space (mulIdeal AU.F.π (principalIdeal (k := k) W))) M S =
        ((Submodule.span S (pullback AU.space (mulIdeal AU.F.π (principalIdeal (k := k) W)) S) ^ M : Submodule S AU.K) : Set AU.K) := rfl
    rw [e, hPi, span_spanIn_singleton_pow]
  have hiPη : i P₁ ∈ η'.R := by
    have : P₁ ∈ η₁.R := hRcn.2.1 hPR
    rw [hg'.1.1] at this; exact this
  have hvle : ∀ b : {b // b ∈ B₀}, η'.v (v' b.1) ≤ η'.v ((i P₁) ^ M) := by
    rintro ⟨b, hb⟩
    rw [hg'.2.2.1 b, toFun_pow η' hiPη M, ← hg'.1.2]
    exact hB₀ b hb
  obtain ⟨s', R', hs', hR'cn, hy'R', hR'sp⟩ := exists_isCenterOnModel_mem_spec_normalization_adjoin_div hC hL hCC hLocalNormAdjoin AU hη't hR₀ hcR₀ bI _ hbI hbg
    (fun b : {b // b ∈ B₀} => principalIdeal (v' b.1)) (fun b => v' b.1) (fun b => (hCF'.2.2.2.2.2.1 b.1).1)
    (fun b S hS hd => pullback_principalIdeal hL.idls AU.F.var _ hR₀ hS hd) hvle
    (Finset.univ : Finset {b // b ∈ B₀}).toList _ y' _ hst₁ hy'cn le_rfl hy'sp
  set L := (Finset.univ : Finset {b // b ∈ B₀}).toList with hL_def
  set E : Set AU.K := (Set.range v' ∪ Set.range fun b => i p₀ ^ Nr b / v' b) ∪
    {x | ∃ b ∈ L, x = v' b.1 / (i P₁) ^ M} with hE_def
  have hR'sp' : R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (i '' (R : Set A₁.K) ∪ E))) := by
    rw [hE_def, ← Set.union_assoc]; exact hR'sp
  have hR'sub := subset_of_mem_spec_normalization_adjoin hL.base hR'sp'
  have hEfin : E.Finite := by
    refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
    refine (Set.finite_range fun b : {b // b ∈ B₀} => v' b.1 / (i P₁) ^ M).subset ?_
    rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
  have hmono1 : (1 : A₁.K) ∈ monomials (principalIdeal P₁) R :=
    (mem_monomials_principalIdeal_iff hPR).2 ⟨R.one_mem, one_ne_zero, mem_radicalIn_singleton_iff.2 ⟨hPR, 1, P₁, hPR, by simp⟩⟩
  have hform : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal P₁) R, ∃ b ∈ monomials (principalIdeal P₁) R, ∃ n : Fin sN → ℤ,
      e = i a / i b * ∏ t, v' t ^ n t := by
    rintro e ((⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, -, rfl⟩)
    · exact ⟨1, hmono1, 1, hmono1, Pi.single b 1, by rw [prod_zpow_single]; simp⟩
    · refine ⟨p₀ ^ Nr b, (mem_monomials_principalIdeal_iff hPR).2 ⟨R.pow_mem hRcn_p₀ _, pow_ne_zero _ hp₀ne, ?_⟩, 1, hmono1,
        Pi.single b (-1), by rw [prod_zpow_single]; simp [div_eq_mul_inv]⟩
      refine mem_radicalIn_singleton_iff.2 ⟨hPR, Nr b, (∏ a, v a) ^ Nr b, R.pow_mem (R.prod_mem fun a _ => hvR a) _, ?_⟩
      rw [hP₁, mul_pow, mul_comm]
    · refine ⟨1, hmono1, P₁ ^ M, (mem_monomials_principalIdeal_iff hPR).2 ⟨R.pow_mem hPR _, pow_ne_zero _ hPne, ?_⟩,
        Pi.single b.1 1, by rw [prod_zpow_single]; simp [map_pow, div_eq_mul_inv, mul_comm]⟩
      exact mem_radicalIn_singleton_iff.2 ⟨hPR, M, 1, R.one_mem, by simp⟩
  have hR'pt : IsPoint R' := by
    obtain ⟨A, hA, hRA, -⟩ := hL.var.pt (hL.normalizedBlowup.var AU.F.var hs'.1.1).1 hR'cn.1
    exact ⟨A, hA, hRA⟩
  have hB₀R' : ∀ b ∈ B₀, v' b / i P₁ ^ M ∈ R' := fun b hb =>
    hR'sub (Or.inr (Or.inr ⟨⟨b, hb⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))
  obtain ⟨T, jj, C, hTfin, hTR', hjT, hj0, ⟨nP, hnP⟩, hCsp, hmono, hkP, hkV, hax⟩ :=
    hAx AU.K i v' η' R' E hv' hg' hEfin (Set.subset_union_left.trans Set.subset_union_left) hform hR'pt hR'sp'
      hR'cn.2 hB₀R'
  have hR'loc : BirationalSubalgebras.IsLocalSubalgebra R' := hL.valuation_point.cen_loc hR'cn.2
  have hR'z : R' ≤ C.R := fun x hx =>
    le_of_mem_spec hL.base hCsp (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
  have hzR' : Dominates C.R R' := dominates_of_hasCenter_of_le hR'cn.2 C.cen hR'z
  obtain ⟨R₀'', hR₀'', hR'R₀, hc₀''⟩ := exists_dominated_hasCenter_of_mem_normalizedBlowup hR'cn.1 hR'cn.2
  obtain rfl : R₀ = R₀'' := hL.valuation_point.cen_uniq AU.F.var hR₀ hR₀'' hcR₀ hc₀''
  have hzR₀ : Dominates C.R R₀ := dominates_trans hR'R₀ hzR'
  have hzloc : BirationalSubalgebras.IsLocalSubalgebra C.R := hL.valuation_point.cen_loc C.cen
  have hy'z : y' ≤ C.R := hy'R'.trans hR'z
  have hπ_at : ∀ S : Subalgebra k AU.K, BirationalSubalgebras.IsLocalSubalgebra S → Dominates S R₀ → y' ≤ S → AU.boundaryIdeal S = spanIn S {i p₀} := by
    intro S hS hd hle
    show pullback AU.space AU.F.π S = _
    rw [pullback_eq_spanIn_pullback_of_le hL.idls AU.F.var AU.F.π hR₀ hy'loc hS hy'R₀ hd hle]
    have : pullback AU.space AU.F.π y' = spanIn y' {i p₀} := hπy'
    rw [this, spanIn_spanIn_of_le hle]
  have hπR' := hπ_at R' hR'loc hR'R₀ hy'R'
  have hπz := hπ_at C.R hzloc hzR₀ hy'z
  set Pf : AU.K := i P₁ * ∏ t, v' t with hPf
  have hiR : ∀ x ∈ R, i x ∈ R' := fun x hx => hR'sub (Or.inl ⟨x, hx, rfl⟩)
  have hv'R' : ∀ b, v' b ∈ R' := fun b => hR'sub (Or.inr (Or.inl (Or.inl ⟨b, rfl⟩)))
  have hdivR' : ∀ b, i p₀ ^ Nr b / v' b ∈ R' := fun b => hR'sub (Or.inr (Or.inl (Or.inr ⟨b, rfl⟩)))
  have hPfR' : Pf ∈ R' := R'.mul_mem (hiR _ hPR) (R'.prod_mem fun b _ => hv'R' b)
  have hivne : ∀ a, i (v a) ≠ 0 := fun a => (map_ne_zero i).2 (hvne a)
  set r₀ : AU.K := (∏ a, i (p₀ / v a)) * ∏ b, (i p₀ ^ Nr b / v' b) with hr₀
  have hr₀R' : r₀ ∈ R' :=
    R'.mul_mem (R'.prod_mem fun a _ => hiR _ (hp₀div a)) (R'.prod_mem fun b _ => hdivR' b)
  set mm : ℕ := 1 + Fintype.card (X.Γ × ι) + ∑ b, Nr b with hmm
  have hpow : i p₀ ^ mm = r₀ * Pf := by
    have h1 : (∏ a, i (p₀ / v a)) * ∏ a, i (v a) = i p₀ ^ Fintype.card (X.Γ × ι) := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [map_div₀, div_mul_cancel₀ _ (hivne _)]
      rw [Finset.prod_const, Finset.card_univ]
    have h2 : (∏ b, (i p₀ ^ Nr b / v' b)) * ∏ b, v' b = i p₀ ^ ∑ b, Nr b := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [div_mul_cancel₀ _ (hv'ne _)]
      rw [Finset.prod_pow_eq_pow_sum]
    have h3 : i P₁ = i p₀ * ∏ a, i (v a) := by rw [hP₁, map_mul, map_prod]
    rw [hr₀, hPf, h3, hmm, pow_add, pow_add, pow_one, ← h1, ← h2]
    ring
  have hPfz : Pf ∈ C.R := hR'z hPfR'
  have hPfne : Pf ≠ 0 := mul_ne_zero ((map_ne_zero i).2 hPne) (Finset.prod_ne_zero_iff.2 fun b _ => hv'ne b)
  have hgz : i p₀ ∈ C.R := hR'z (hiR _ hRcn_p₀)
  have hxR := prod_logCoord_mem hR C
  have hg1 : i p₀ ∈ radicalIn C.R {∏ t, C.x t} := by
    have hxm : ∏ t, C.x t ∈ monomials (principalIdeal Pf) C.R := (hmono _ hxR).2 (by simpa using isMonomial_prod_logCoord_pow hR C (fun _ => 1))
    have h1 := ((mem_monomials_principalIdeal_iff hPfz).1 hxm).2.2
    exact mem_radicalIn_singleton_trans (mem_radicalIn_singleton_iff.2 ⟨hgz, mm, r₀, hR'z hr₀R', hpow⟩) h1
  have hg2 : ∏ t, C.x t ∈ radicalIn C.R {i p₀} := by
    have hPm : Pf ∈ monomials (principalIdeal Pf) C.R := (mem_monomials_principalIdeal_iff hPfz).2 ⟨hPfz, hPfne, mem_radicalIn_singleton_self hPfz⟩
    have h1 := ((hR.mon C).2.1 _ hPfz).1 ((hmono _ hPfz).1 hPm)
    have h2 := ((mem_monomials_principalIdeal_iff hxR).1 h1).2.2
    refine mem_radicalIn_singleton_trans h2 (mem_radicalIn_singleton_iff.2 ⟨hPfz, 1, (∏ a, i (v a)) * ∏ t, v' t, ?_, ?_⟩)
    · exact hR'z (R'.mul_mem (R'.prod_mem fun a _ => hiR _ (hvR a)) (R'.prod_mem fun b _ => hv'R' b))
    · rw [pow_one, hPf, hP₁, map_mul, map_prod]; ring
  obtain ⟨l', hw', hind⟩ := exists_wordAt_forall₂_inducesFixingVariables hFC.chainProperties hc' hw hR₁ hRloc hRR₁ hR₀ hloc₀ hdom₀ hR'loc hR'R₀
  have hkeeps : ∀ q' ∈ AU.c.tor :: l', Preserves q'.τ (spanIn R' T) := by
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact preserves_torusExpansion_spanIn hTK hVA hG hFC.hSeriesHomExtension hc' K₀ χ hAxIn.data.vars hK₀ hχ P hAxIn.data.exists_torus R' T
        (fun q hq τ' h => (hkP q hq τ' h).1) (fun b τ' h => (hkV b τ' h).1)
    · obtain ⟨q, hq, hi⟩ := exists_mem_of_forall₂_of_mem_right hind hq'
      obtain ⟨τ', hext, hk⟩ := exists_isExtensionFixing_of_inducesFixingVariables hi
      exact hk _ (hkP q (hlP q hq) τ' hext).1
  have hpowT : ∃ n : ℕ, i p₀ ^ n ∈ spanIn R' T := by
    refine ⟨mm * nP, ?_⟩
    rw [pow_mul, hpow, mul_pow]
    exact Submodule.smul_mem (Submodule.span R' T) (⟨r₀ ^ nP, R'.pow_mem hr₀R' nP⟩ : R')
      (Submodule.subset_span hnP)
  obtain ⟨I, hI, hzI⟩ := hMA AU s' R' C.R (AU.c.tor :: l') T jj (i p₀) hs' hR'cn.1 hw' hTfin hTR' hπR' hpowT
    hkeeps hjT hj0 hCsp hzR'
  have hRz : ∀ x ∈ R, i x ∈ C.R := fun x hx => hR'z (hiR x hx)
  unfold GaussPointModel
  refine ⟨I, C.R, hI, ⟨hzI, C.cen⟩, isLogRegular_of_eq_spanIn_singleton hR C hπz hg1 hg2,
    principal_pullback_of_isCube hL hQ hi1 hc₁ hcU hg₁.1 hgU.1 hR₁ hRR₁ hRcn.2 hR₀ hzR₀ C.cen hRz J₀ hJ₀,
    fun d hd => principal_pullback_of_isCube hL hQ hi1 hc₁ hcU hg₁.1 hgU.1 hR₁ hRR₁ hRcn.2 hR₀ hzR₀ C.cen hRz _ (hJd d hd),
    fun γ => ?_⟩
  exact preservesRingAndMonomials_scaled_of_cellData hFC.hSeriesHomExtension hR X i₁ v hc₁.gen iU u hcU.gen i hi1 hiv cs σ α em κ hκ ℓ Fz hFz C (i p₀) hπz hgz
    hg1 hg2 hax γ
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

end GaussPointModelRadii

section ThetaCubeFromCells

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace ThetaCubeExists
variable {k}
theorem isFrac_of_mem_space {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : IsFractionSubalgebra R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  rw [hX] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, p, -, rfl⟩ := hR
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hs A hA).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩
end ThetaCubeExists

theorem of_thetaCubeExists_of_cells (n : ℕ) (hC : ExistsCellDecomposition k) (hH : HomogeneousComponentsOfStableIdeal k) (hT : ThetaCubeExists k n) (hF : GoodIdealOnSquareExists k) (hG : GaussExtensionProperties k) :
    LocalConclusionNonMonomial k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS
  obtain ⟨Ξ₁, Γ, hΓ, r, ζ, C, e, D, m, hst, href, hD, hm, hmD, hcell, hcov⟩ :=
    hC A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS
  obtain ⟨S, J, n', hS, hJ, hhom⟩ := hH A₀ Ac ic ι μ (fun _ => 1) hIn.cube Ξ₁ hst
  let X : CellDecomposition A₀ Ac ic μ η Ξ Q :=
    { Ξ₁ := Ξ₁, Γ := Γ, instFintypeCells := hΓ, r := r, ζ := ζ, C := C, e := e, D := D, m := m, st := hst, ref := href,
      D_ge := hD, m_pos := hm, m_lt := hmD, cell := hcell, cover := hcov, S := S, J := J, n := n',
      S_ne := hS, J_st := hJ, hom := hhom }
  obtain ⟨υ, hυ, N, c, hc, hΘ⟩ := hT A₀ Ac ι ic μ η Ξ J₀ Q hn hIn hNS X
  refine ⟨υ, hυ, N, c, hc, ?_⟩
  intro AU B iU u jc jU hSq
  have hfr : IsFractionSubalgebra η.R := ThetaCubeExists.isFrac_of_mem_space A₀.F hIn.mem.1.1
  obtain ⟨η', hη', -⟩ := hG.ex iU u c η ⟨hSq.cU.indep, hSq.cU.gen⟩ hfr
    (fun a => lt_trans (Real.exp_pos _) (hc a).2.1)
  exact hF A₀ Ac ι ic μ η Ξ J₀ Q hIn X υ N c AU B iU u jc jU η' (fun a => (hc a).2) hSq hη'
    (hΘ AU iU u η' hSq.cU hη')
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end ThetaCubeFromCells

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem thetaCubeExists_of_cubeCoordinateDataExists (n : ℕ) (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k)
    (hQ : BallFamilies.ExistsUniqueCenterOfMemMonomialCube k) (hG : GaussExtensionProperties k) (hR : RegularChartLogCoord k) (hCC : CentersOnCubesAndBlowups k) (hMA : ExistsStableIdealOfDominatedBlowupChartPoint k) (hTK : TorusPreservesSpanOfWeightBasis k)
    (hGC : GaussPointsOfCubes k) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinTrans k) (hVA : IndependentVarsAppend k) (hCancel : BallAppending.CubeCancellation k)
    (hDirectionConclusion : DirectionConclusionOfBallInvariant k n) (hGaussExtInvariantUnderBall : GaussExtensionInvariantUnderBall k) (hAS : CubeCoordinateDataExists k) : ThetaCubeExists k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS X
  obtain ⟨j', F', c', pp, hcube⟩ := hFL.cubeEx A₀ (ThetaCubeExists.MvRationalFunctionField A₀.K (X.Γ × ι))
    (ThetaCubeExists.constantsEmbedding (k := k) (K := A₀.K) (X.Γ × ι)) (X.Γ × ι) (ThetaCubeExists.var (X.Γ × ι)) (fun _ => 1)
    (fun _ => one_pos) (ThetaCubeExists.algebraicIndependent_var _) (ThetaCubeExists.adjoin_constantsEmbedding_union_var_eq_top _)
  obtain ⟨η₁, hg₁, -⟩ := hG.ex (ThetaCubeExists.constantsEmbedding (k := k) (K := A₀.K) (X.Γ × ι)) (ThetaCubeExists.var (X.Γ × ι))
    (fun a => X.r a.1 a.2) η ⟨ThetaCubeExists.algebraicIndependent_var _, ThetaCubeExists.adjoin_constantsEmbedding_union_var_eq_top _⟩ (ThetaCubeExists.isFrac_of_mem_space A₀.F hIn.mem.1.1)
    (fun a => lt_trans (Real.exp_pos _) (hIn.rng _ (X.cell a.1).1 a.2).1)
  have hD := hAS A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS X ⟨_, j', F', c', pp⟩ _ _ η₁ hcube hg₁
  exact ThetaCubeExists.exists_radii_gaussPointModel_of_isCube hL hC hFC hFL hQ hG hR hCC hMA hTK hGC hLocalNormAdjoin hVA hCancel hDirectionConclusion hGaussExtInvariantUnderBall hn hIn X _ _ η₁
    hcube hg₁ hD (fun K' _ _ j w hw => ⟨ThetaCubeExists.lift j w hw, ThetaCubeExists.lift_constantsEmbedding j w hw, ThetaCubeExists.lift_var j w hw⟩)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
