module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions

@[expose] public section

section GaussPointTube

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem seminormPoint_ext {w w' : GlobalPresentations.SeminormPoint k K} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w; cases w'; cases hR; cases hv; rfl

theorem isRestriction_unique {i : K →ₐ[k] K'} {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w)
    (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) (funext fun f => (h.2 f).trans (h'.2 f).symm)

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra k K) : Dominates a a := ⟨le_rfl, subset_rfl⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasCenter_of_dominates {w : GlobalPresentations.SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x y) :
    w.HasCenterOn y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hfx : f ∈ x := hd.1 hf
  refine ⟨(hw.2 f hfx).1, ?_⟩
  rw [(hw.2 f hfx).2]
  constructor
  · intro h hu; exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu; exact (hd.2 ⟨hf, h⟩).2 hu

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {S : Subalgebra k K'} {f : K} :
    IsUnitIn (S.comap i) f ↔ IsUnitIn S (i f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero i).2 h2, by simpa [map_inv₀] using h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show i f⁻¹ ∈ S
    rw [map_inv₀]; exact h3

theorem hasCenter_comap (i : K →ₐ[k] K') {w' : GlobalPresentations.SeminormPoint k K'} {w : GlobalPresentations.SeminormPoint k K} (hr : IsRestriction i w' w)
    {S : Subalgebra k K'} (hS : w'.HasCenterOn S) : w.HasCenterOn (S.comap i) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hS.1 hf
  · rw [hr.2 f, isUnitIn_comap_iff]
    exact hS.2 (i f) hf

theorem isUnitIn_of_toFun_eq_one {w : GlobalPresentations.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hf : f ∈ R)
    (h1 : w.v f = 1) : IsUnitIn R f := by
  by_contra hn
  have := ((hc.2 f hf).2).2 hn
  linarith

theorem toFun_eq_one_of_isUnitIn {w : GlobalPresentations.SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {f : K} (hu : IsUnitIn R f) :
    w.v f = 1 := by
  have h1 := (hc.2 f hu.1).1
  have h2 : ¬ w.v f < 1 := fun h => ((hc.2 f hu.1).2).1 h hu
  linarith
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf k Ac.K} {J₀ : IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem cellRadius_mem_Ioo (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (γ : X.Γ) (b : ι) :
    Real.exp (-1) < X.r γ b ∧ X.r γ b < 1 :=
  hin.rng _ (X.cell γ).1 b

theorem idealNorm_boundaryIdeal_eq_exp_neg_one (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hin.mem.2

theorem cubeGaussExtension_mem_tube_idealNorm_eq_exp (hFL : FamilyProperties k) (hGC : GaussPointsOfCubes k) (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point}
    (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1)) (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    η₁ ∈ A₁.F.tube A₁.space ∧ IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ = Real.exp (-1) := by
  have hr : ∀ a : X.Γ × ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) a ≤ X.r a.1 a.2 ∧ X.r a.1 a.2 ≤ 1 := by
    intro a
    have := cellRadius_mem_Ioo hin X a.1 a.2
    rw [idealNorm_boundaryIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨ht, hG, -⟩ := (hGC A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube).2 η η₁ _ hin.mem.1 hr hg
  refine ⟨ht, hG hin.isG, ?_⟩
  obtain ⟨w, -, hw, hn, -⟩ := (hFL.cubeProperties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube).2.2.2.2.2.2.1 η₁ ht
  rw [hn, isRestriction_unique hw hg.1, idealNorm_boundaryIdeal_eq_exp_neg_one hin]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end GaussPointTube

section CubeBoundaryIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn S (spanIn R T) = spanIn S T := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {S : Subalgebra k K'} (h : ∀ x ∈ R, i x ∈ S)
    (T : Set K) : spanIn S (i '' spanIn R T) = spanIn S (i '' T) := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun x _ => i x ∈ Submodule.span S (i '' T))
      (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : i (a • y) = (⟨i a, h a a.2⟩ : S) • i y := by
      show i ((a : K) * y) = i a * i y
      rw [map_mul]
    rw [this]
    exact Submodule.smul_mem _ _ hy
  · unfold spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

theorem pullback_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) : pullback W J = pullback W J' := by
  funext S
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR) ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isCubeVariables_of_isCube {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩

theorem exists_hasCenter_under_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') :
    ∃ R ∈ A.space, Dominates R' (R.map i) ∧ Dominates (R'.comap i) R ∧ w.HasCenterOn R ∧
      (∀ J : IdealSheaf k A.K, pullbackIdeal i A.space J R' = spanIn R' (i '' J R)) ∧
      (∀ g, A.F.π R = spanIn R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ radicalIn R' {v a}) := by
  have hR'm : R' ∈ monomialCube i A.F.X A.F.π v N := by
    rw [← hc.X_eq]
    exact hR'
  obtain ⟨R, hR, hd, -, -, -, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π (isCubeVariables_of_isCube hc) A.F.var A.F.idl A.pp R' hR'm
  exact ⟨R, hR, hd, hdom, hasCenter_of_dominates (hasCenter_comap i hr hc') hdom, hpull, fun g hπ => (hg g hπ).2⟩

theorem pullback_pullbackIdeal_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra k A.K} (hR₃ : R₃ ∈ A.space) (hc₃ : w.HasCenterOn R₃)
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R')
    (J : IdealSheaf k A.K) : pullback B.space (pullbackIdeal i A.space J) S = spanIn S (i '' J R₃) ∧ ∀ x ∈ R₃, i x ∈ S := by
  obtain ⟨R, hR, hd, -, hcR, hpull, -⟩ := exists_hasCenter_under_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  refine ⟨?_, fun x hx => hSR'.1 (hd.1 ⟨x, hx, rfl⟩)⟩
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, spanIn_spanIn_of_le hSR'.1]

theorem exists_homogeneous_generator_boundaryIdeal (hL : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    ∃ RX px, RX ∈ A.space ∧ w.HasCenterOn RX ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A.F.G px ∧ px ≠ 0 ∧ A.F.π RX = spanIn RX {px} := by
  obtain ⟨RX, hRX, hc⟩ := hw.2.2
  obtain ⟨Ach, hch, hinv, hspec, hsub⟩ := A.F.inv RX hRX
  obtain ⟨S, -, hhom, hS⟩ := A.F.πinv Ach hch hinv hsub
  obtain ⟨S', -, -, ⟨f, hfS, hf0⟩, hS'⟩ := A.F.idl Ach hch hsub
  obtain ⟨g, hg⟩ := A.pp RX hRX
  have hloc : IsLocalSubalgebra RX := hL.valuation_point.cen_loc hc
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f ∈ A.F.π RX := by
      rw [hS' RX hspec]
      exact Submodule.subset_span hfS
    rw [hg] at this
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 this
    exact hf0 (by simpa using hr)
  obtain ⟨t, htS, ht0, ht⟩ := hL.base.gen_of_princ hloc hg0 (by rw [← hS RX hspec, hg])
  exact ⟨RX, t, hRX, hc, hhom t htS, ht0, by rw [hS RX hspec, ht]⟩

theorem boundaryIdeal_eq_spanIn_singleton_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {RX : Subalgebra k A.K} (hRX : RX ∈ A.space) (hcX : w.HasCenterOn RX) {px : A.K} (hpx : A.F.π RX = spanIn RX {px})
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R') :
    B.boundaryIdeal S = spanIn S {i px} := by
  have e : pullback B.space B.F.π = pullback B.space (pullbackIdeal i A.space A.F.π) := pullback_congr hc.π_eq
  obtain ⟨h1, h2⟩ := pullback_pullbackIdeal_of_isCube hL hQ hc hr hRX hcX hR' hc' hS hSR' A.F.π
  show pullback B.space B.F.π S = _
  rw [e, h1, hpx, spanIn_image_spanIn i h2, Set.image_singleton]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end CubeBoundaryIdeal

section StableMonomialIdeals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem spanIn_mul_spanIn_singleton (S : Subalgebra k K) (x y : K) :
    spanIn S {f | ∃ a ∈ spanIn S {x}, ∃ b ∈ spanIn S {y}, f = a * b} = spanIn S {x * y} := by
  apply le_antisymm
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 ha
    obtain ⟨r', hr', rfl⟩ := mem_spanIn_singleton.1 hb
    have e : r * x * (r' * y) = r * r' * (x * y) := by ring
    rw [e]
    exact mem_spanIn_singleton.2 ⟨r * r', S.mul_mem hr hr', rfl⟩
  · unfold spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_spanIn_singleton.2 ⟨1, S.one_mem, by simp⟩, y,
      mem_spanIn_singleton.2 ⟨1, S.one_mem, by simp⟩, rfl⟩

theorem mulIdeal_principalIdeal_principalIdeal (f g : K) : mulIdeal (principalIdeal (k := k) f) (principalIdeal g) = principalIdeal (f * g) := by
  funext R
  exact spanIn_mul_spanIn_singleton R f g

theorem spanIn_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  rw [mem_spanIn_singleton]
  simp

theorem mulIdeal_principalIdeal_apply (I : IdealSheaf k K) (m : K) (R : Subalgebra k K) :
    mulIdeal I (principalIdeal m) R = spanIn R ((fun g => g * m) '' I R) := by
  apply le_antisymm
  · unfold mulIdeal spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hb
    have e : a * (r * m) = (⟨r, hr⟩ : R) • (a * m) := by
      show _ = r * (a * m)
      ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · unfold mulIdeal spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨a, ha, m, mem_spanIn_singleton.2 ⟨1, R.one_mem, by simp⟩, rfl⟩

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R (spanIn R S ∪ spanIn R T) = spanIn R (S ∪ T) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_span, Submodule.span_span]

def prodIdeal : List (IdealSheaf k K) → IdealSheaf k K
  | [] => fun R => (R : Set K)
  | I :: l => mulIdeal I (prodIdeal l)
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_principalIdeal_prod (C : OrderCalculus k) (A : LocalizedFrame k) {α : Type} (s : Finset α) (w : α → A.K) (h : ∀ a, A.IsStable (principalIdeal (w a))) :
    A.IsStable (principalIdeal (∏ a ∈ s, w a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : principalIdeal (k := k) (∏ a ∈ (∅ : Finset α), w a) = A.oneIdeal := by
      funext R
      simp [principalIdeal, spanIn_one]
    rw [e]
    exact (C.see.st A).1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mulIdeal_principalIdeal_principalIdeal]
    exact ((C.see.st A).2.2 _ _ (h a) ih).1

theorem isStable_principalIdeal_pow (C : OrderCalculus k) (A : LocalizedFrame k) (x : A.K) (h : A.IsStable (principalIdeal x)) (n : ℕ) : A.IsStable (principalIdeal (x ^ n)) := by
  have hh := isStable_principalIdeal_prod C A (Finset.range n) (fun _ => x) (fun _ => h)
  simpa using hh

theorem isStable_prodIdeal (hC : OrderCalculus k) (A : LocalizedFrame k) (l : List (IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I) :
    A.IsStable (prodIdeal l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (prodIdeal l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem isPrincipalAt_of_isPrincipalAt_prodIdeal (hC : OrderCalculus k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R : Subalgebra k A.K}
    (hR : R ∈ normalizedBlowup A.space s) (l : List (IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I)
    (hp : IsPrincipalAt (pullback A.space (prodIdeal l)) R) : ∀ I ∈ l, IsPrincipalAt (pullback A.space I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStable J := fun J hJ => h J (by simp [hJ])
    have hh := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (isStable_prodIdeal hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hh.1
    · exact ih hl hh.2 J hJ

noncomputable def monomial {B : LocalizedFrame k} {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem monomialIdealSum_singleton (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (J : (ι → ℕ) → IdealSheaf k A.K) :
    monomialIdealSum A B i v {d} J = mulIdeal (pullbackIdeal i A.space (J d)) (principalIdeal (monomial v d)) := by
  funext R
  rw [mulIdeal_principalIdeal_apply]
  unfold monomialIdealSum monomial
  simp

theorem monomialIdealSum_insert (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (d : ι → ℕ)
    (D : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A.K) [DecidableEq (ι → ℕ)] :
    monomialIdealSum A B i v (insert d D) J = addIdeal (mulIdeal (pullbackIdeal i A.space (J d)) (principalIdeal (monomial v d))) (monomialIdealSum A B i v D J) := by
  funext R
  unfold addIdeal
  rw [mulIdeal_principalIdeal_apply]
  unfold monomialIdealSum monomial
  rw [spanIn_union_spanIn]
  congr 1
  ext x
  simp only [Finset.mem_insert, Set.mem_iUnion, Set.mem_union, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨d', hd' | hd', h⟩
    · subst hd'
      exact Or.inl h
    · exact Or.inr ⟨d', hd', h⟩
  · rintro (h | ⟨d', hd', h⟩)
    · exact ⟨d, Or.inl rfl, h⟩
    · exact ⟨d', Or.inr hd', h⟩

theorem isStable_monomialIdealSum (hFL : FamilyProperties k) (hC : OrderCalculus k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι κ : Type} [Fintype ι] [Fintype κ]
    {w : κ → B.K} {N : κ → ℕ} (hc : IsCube A B i w N) (v : ι → B.K) (hv : ∀ b, ∃ a, v b = w a)
    (D : Finset (ι → ℕ)) (hD : D.Nonempty) (J : (ι → ℕ) → IdealSheaf k A.K) (hJ : ∀ d, A.IsStable (J d)) :
    B.IsStable (monomialIdealSum A B i v D J) := by
  classical
  have hCF := hFL.cubeProperties A B i κ w N hc
  have hm : ∀ d, B.IsStable (mulIdeal (pullbackIdeal i A.space (J d)) (principalIdeal (monomial v d))) := by
    intro d
    refine ((hC.see.st B).2.2 _ _ (hCF.2.2.2.1 _ (hJ d)) ?_).1
    unfold monomial
    refine isStable_principalIdeal_prod hC B _ _ (fun b => isStable_principalIdeal_pow hC B _ ?_ _)
    obtain ⟨a, ha⟩ := hv b
    rw [ha]
    exact (hCF.2.2.2.2.2.1 a).1
  induction D using Finset.induction_on with
  | empty => exact absurd hD Finset.not_nonempty_empty
  | insert d D hd ih =>
    rcases D.eq_empty_or_nonempty with rfl | hne
    · rw [show (insert d (∅ : Finset (ι → ℕ))) = {d} from rfl, monomialIdealSum_singleton]
      exact hm d
    · rw [monomialIdealSum_insert]
      exact ((hC.see.st B).2.2 _ _ (hm d) (ih hne)).2.1
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end StableMonomialIdeals

section FactorIdeals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf k Ac.K} {Q : Set (ι → ℝ)}

def homIdealAt (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (γ : X.Γ) :
    IdealSheaf k A₁.K := monomialIdealSum A₀ A₁ i₁ (fun b => v (γ, b)) X.S X.J

noncomputable def factorIdeals (X : CellDecomposition A₀ Ac ic μ η Ξ Q) (J₀ : IdealSheaf k A₀.K) {A₁ : LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K)
    (v : X.Γ × ι → A₁.K) : List (IdealSheaf k A₁.K) :=
  pullbackIdeal i₁ A₀.space J₀ :: ((X.S.toList.map fun d => pullbackIdeal i₁ A₀.space (X.J d)) ++
    (Finset.univ.toList.map fun γ => homIdealAt X i₁ v γ))

theorem isStable_of_mem_factorIdeals (hFL : FamilyProperties k) (hC : OrderCalculus k) {J₀ : IdealSheaf k A₀.K} (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {v : X.Γ × ι → A₁.K}
    (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1)) : ∀ I ∈ factorIdeals X J₀ i₁ v, A₁.IsStable I := by
  have hCF := hFL.cubeProperties A₀ A₁ i₁ (X.Γ × ι) v (fun _ => 1) hcube
  intro I hI
  simp only [factorIdeals, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hI
  rcases hI with rfl | ⟨d, -, rfl⟩ | ⟨γ, -, rfl⟩
  · exact hCF.2.2.2.1 _ hin.stJ
  · exact hCF.2.2.2.1 _ (X.J_st d)
  · exact isStable_monomialIdealSum hFL hC hcube (fun b => v (γ, b)) (fun b => ⟨(γ, b), rfl⟩) X.S X.S_ne X.J X.J_st

theorem exists_isCenterOnModel_isPrincipalAt (hL : CommutativeAlgebraHypotheses k) (hFL : FamilyProperties k) (hC : OrderCalculus k) (hGC : GaussPointsOfCubes k) {J₀ : IdealSheaf k A₀.K}
    (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {v : X.Γ × ι → A₁.K} {η₁ : A₁.Point} (hcube : IsCube A₀ A₁ i₁ v (fun _ => 1))
    (hg : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁) :
    ∃ (s : IdealSheaf k A₁.K) (R : Subalgebra k A₁.K), A₁.IsStable s ∧ IsCenterOnBlowup A₁.F s η₁ R ∧
      IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space (X.J d))) R) ∧
      ∀ γ, IsPrincipalAt (pullback A₁.space (homIdealAt X i₁ v γ)) R := by
  have hst := isStable_of_mem_factorIdeals hFL hC hin X hcube
  have hs := isStable_prodIdeal hC A₁ _ hst
  have ht := (cubeGaussExtension_mem_tube_idealNorm_eq_exp hFL hGC hin X hcube hg).1
  obtain ⟨R, hR, -⟩ := hC.cn.ex (F := A₁.F) hs.1 ht
  have hp : IsPrincipalAt (pullback A₁.space (prodIdeal (factorIdeals X J₀ i₁ v))) R :=
    (hL.normalizedBlowup.var A₁.F.var hs.1.1).2.2.1 R hR.1
  have hall := isPrincipalAt_of_isPrincipalAt_prodIdeal hC A₁ hs.1 hR.1 _ hst hp
  refine ⟨_, R, hs, hR, hall _ (by simp [factorIdeals]), fun d hd => hall _ ?_, fun γ => hall _ ?_⟩
  · simp only [factorIdeals, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inl ⟨d, hd, rfl⟩)
  · simp only [factorIdeals, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList]
    exact Or.inr (Or.inr ⟨γ, Finset.mem_univ _, rfl⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end FactorIdeals

section DominatedBoundaryIdeal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_dominates_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {S : Subalgebra k K}
    (hS : S ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hS
  exact ⟨R, hR, hd⟩

theorem le_of_mem_spec {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem exists_dominated_boundaryIdeal_of_isCenterOnModel (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    (hw : w ∈ A.F.tube A.space) {s : IdealSheaf k B.K} {R : Subalgebra k B.K} (hR : IsCenterOnBlowup B.F s w' R) :
    ∃ R₁ RX px, R₁ ∈ B.space ∧ Dominates R R₁ ∧ w'.HasCenterOn R₁ ∧ RX ∈ A.space ∧ w.HasCenterOn RX ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A.F.G px ∧
      px ≠ 0 ∧ A.F.π RX = spanIn RX {px} ∧ B.boundaryIdeal R = spanIn R {i px} ∧ (∀ x ∈ RX, i x ∈ R₁) ∧
      (∀ a, v a ∈ R₁ ∧ v a ≠ 0 ∧ i px ^ N a / v a ∈ R₁) ∧ IsLocalSubalgebra R := by
  obtain ⟨R₁, hR₁, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR.1
  have hc₁ : w'.HasCenterOn R₁ := hasCenter_of_dominates hR.2 hd
  obtain ⟨RX, px, hRX, hcX, hpx, hpx0, hπ⟩ := exists_homogeneous_generator_boundaryIdeal hL A hw
  have hloc : IsLocalSubalgebra R := hL.valuation_point.cen_loc hR.2
  obtain ⟨R₃, hR₃, hd₃, -, hc₃, -, hg⟩ := exists_hasCenter_under_of_isCube hL hQ hc hr hR₁ hc₁
  have e := hL.valuation_point.cen_uniq A.F.var hR₃ hRX hc₃ hcX
  subst e
  refine ⟨R₁, R₃, px, hR₁, hd, hc₁, hR₃, hcX, hpx, hpx0, hπ,
    boundaryIdeal_eq_spanIn_singleton_of_isCube hL hQ hc hr hR₃ hcX hπ hR₁ hc₁ hloc hd, fun x hx => hd₃.1 ⟨x, hx, rfl⟩, fun a => ?_, hloc⟩
  obtain ⟨h1, h2, h3, -⟩ := hg px hπ a
  exact ⟨h1, h2, h3⟩

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem exists_mem_of_forall₂_of_mem_left {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem exists_wordAt_cons_tor (A : LocalizedFrame k) {R R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ A.space) (hd : Dominates R R₁) :
    ∃ l, A.c.IsPresentationWordAt R (A.c.tor :: l) ∧ ∀ q ∈ l, q.T ∈ R := by
  classical
  let f : PresentationFamily A.F.X → LocalPresentation k A.K := fun m => m.p (Classical.choose (m.cover R₁ hR₁))
  have hf : ∀ m : PresentationFamily A.F.X, f m ∈ m.presentationsAt R ∧ (f m).T ∈ R := by
    intro m
    have h := Classical.choose_spec (m.cover R₁ hR₁)
    refine ⟨⟨_, rfl, R₁, h, hd⟩, hd.1 (le_of_mem_spec h ((m.chart _).2.2.1.1))⟩
  refine ⟨A.c.M.map f, ⟨_, rfl, ?_⟩, ?_⟩
  · rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun m _ => (hf m).1
  · intro q hq
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hq
    exact (hf m).2

theorem T_mem_of_mem_at {K : Type u} [Field K] [Algebra k K] {V : BirationalSpace k K} (m : PresentationFamily V) {R : Subalgebra k K} {q : LocalPresentation k K}
    (hq : q ∈ m.presentationsAt R) : q.T ∈ R := by
  obtain ⟨i, rfl, R₀, h, hd⟩ := hq
  exact hd.1 (le_of_mem_spec h ((m.chart i).2.2.1.1))
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end DominatedBoundaryIdeal

section GaussExtensionTube

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}
  {Ξ : IdealSheaf k Ac.K} {J₀ : IdealSheaf k A₀.K} {Q : Set (ι → ℝ)}

theorem T_eq_apply_T_of_ind {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι' : Type} {i : K →ₐ[k] K'}
    {v : ι' → K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') : p'.T = i p.T := by
  obtain ⟨-, -, ⟨hT, e⟩, -⟩ := h.1
  exact e

theorem isGaussExtension_mem_tube_isGaussPoint (hGC : GaussPointsOfCubes k) (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point}
    (hζ : IsGaussExtension ic μ r η ζ) : ζ ∈ Ac.F.tube Ac.space ∧ IsGaussPoint Ac ζ := by
  have hr' : ∀ b : ι, A₀.idealNorm A₀.F.π η ^ (fun _ => 1) b ≤ r b ∧ r b ≤ 1 := by
    intro b
    have hb := hin.rng r hr b
    rw [idealNorm_boundaryIdeal_eq_exp_neg_one hin, pow_one]
    exact ⟨hb.1.le, hb.2.le⟩
  obtain ⟨ht, hG, -⟩ := (hGC A₀ Ac ic ι μ (fun _ => 1) hin.cube).2 η ζ _ hin.mem.1 hr' hζ
  exact ⟨ht, hG hin.isG⟩

theorem not_isUnitIn_T_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) (hC : OrderCalculus k) (hUM : UnitRadiusInvariantUnderUnitBall k) (hGC : GaussPointsOfCubes k)
    (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) (hns : ∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ)
    {r : ι → ℝ} (hr : r ∈ Q) {ζ : Ac.Point} (hζ : IsGaussExtension ic μ r η ζ)
    {A₁ : LocalizedFrame k} {κ : Type} [Fintype κ] {i₁ : A₀.K →ₐ[k] A₁.K} {v : κ → A₁.K} {N : κ → ℕ}
    (hcube : IsCube A₀ A₁ i₁ v N) {η₁ : A₁.Point} (hr₁ : IsRestriction i₁ η₁ η) {R : Subalgebra k A₁.K}
    (hcR : η₁.HasCenterOn R) {m' : PresentationFamily A₁.F.X} (hm' : m' ∈ A₁.c.M) {q : LocalPresentation k A₁.K} (hq : q ∈ m'.presentationsAt R) :
    ¬ IsUnitIn R q.T := by
  intro hu
  obtain ⟨i', rfl, R₀', hR₀', hdR⟩ := hq
  have hR₀'X : R₀' ∈ A₁.space := (m'.chart i').2.1 hR₀'
  have hc₀' : η₁.HasCenterOn R₀' := hasCenter_of_dominates hcR hdR
  obtain ⟨m, hm, hlift⟩ := exists_mem_of_forall₂_of_mem_right hcube.lifts hm'
  obtain ⟨p, hp, hind⟩ := (hlift R₀' hR₀'X).1 _ ⟨i', rfl, R₀', hR₀', dominates_refl _⟩
  have hT : (m'.p i').T = i₁ p.T := T_eq_apply_T_of_ind hind
  have hv1 : η.v p.T = 1 := by
    rw [hr₁.2, ← hT]; exact toFun_eq_one_of_isUnitIn hcR hu
  obtain ⟨i₀, rfl, S₀, hS₀, hdS₀⟩ := hp
  have hS₀X : S₀ ∈ A₀.space := (m.chart i₀).2.1 hS₀
  have hcS₀ : η.HasCenterOn S₀ := hasCenter_of_dominates (hasCenter_comap i₁ hr₁ hc₀') hdS₀
  obtain ⟨hζt, hζG⟩ := isGaussExtension_mem_tube_isGaussPoint hGC hin hr hζ
  obtain ⟨Rc, hRc, -⟩ := hC.cn.ex (F := Ac.F) hin.stΞ.1 hζt
  obtain ⟨Rc₀, hRc₀, hdc⟩ := exists_dominates_of_mem_normalizedBlowup hRc.1
  have hcc₀ : ζ.HasCenterOn Rc₀ := hasCenter_of_dominates hRc.2 hdc
  obtain ⟨R₃, hR₃, -, hd₃, hc₃, -⟩ := exists_hasCenter_under_of_isCube hL hQ hin.cube hζ.1 hRc₀ hcc₀
  have e := hL.valuation_point.cen_uniq A₀.F.var hR₃ hS₀X hc₃ hcS₀
  subst e
  obtain ⟨m'', hm'', hlift'⟩ := exists_mem_of_forall₂_of_mem_left hin.cube.lifts hm
  obtain ⟨p'', hp'', hind''⟩ := (hlift' Rc₀ hRc₀).2 _ ⟨i₀, rfl, R₃, hS₀, hd₃⟩
  have hT'' : p''.T = ic (m.p i₀).T := T_eq_apply_T_of_ind hind''
  obtain ⟨i'', rfl, R'', hR'', hd''⟩ := hp''
  have hp''c : m''.p i'' ∈ m''.presentationsAt Rc := ⟨i'', rfl, R'', hR'', dominates_trans hdc hd''⟩
  have hTc : (m''.p i'').T ∈ Rc := T_mem_of_mem_at m'' hp''c
  have hv : ζ.v (m''.p i'').T = 1 := by rw [hT'', ← hζ.1.2]; exact hv1
  exact hns r hr ζ hζ (hUM Ac Ξ ζ Rc hin.stΞ hζG hRc ⟨m'', hm'', _, hp''c, isUnitIn_of_toFun_eq_one hRc.2 hTc hv⟩)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube

end GaussExtensionTube
