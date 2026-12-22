module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarIdealMonomial

@[expose] public section

section BaseFrame

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasTaylorFamily_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R)
    (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : HasTaylorFamily π R P ↔ HasTaylorFamily π' R P := by
  unfold HasTaylorFamily; rw [h]

theorem isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : IsLogRegular π R ↔ IsLogRegular π' R := by
  unfold IsLogRegular; rw [h]

theorem monomials_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : monomials π R = monomials π' R := by
  unfold monomials; rw [h]

theorem isLogBlowupPoint_congr {π π' : IdealSheaf k K} {R S : Subalgebra k K} (h : π R = π' R) : IsLogBlowupPoint π R S ↔ IsLogBlowupPoint π' R S := by
  unfold IsLogBlowupPoint; rw [monomials_congr h]

variable {j j' : ℕ}
theorem maxDerivNorm_congr {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K j'} {s s' J J' : IdealSheaf k K} {w : SeminormPoint k K} (n : ℕ)
    (hc : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F' s' w R) (hp : ∀ R, IsCenterOnBlowup F s w R → pullback F.X F.π R = pullback F'.X F'.π R)
    (hJ : ∀ R, IsCenterOnBlowup F s w R → pullback F.X J R = pullback F'.X J' R) : maxDerivNorm F s J n w = maxDerivNorm F' s' J' n w := by
  unfold maxDerivNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, h, ht⟩
    refine ⟨R, (hc R).1 h, ?_⟩
    rw [← hasTaylorFamily_congr (hp R h), ← hJ R h]; exact ht
  · rintro ⟨R, h, ht⟩
    have h' := (hc R).2 h
    refine ⟨R, h', ?_⟩
    rw [hasTaylorFamily_congr (hp R h'), hJ R h']; exact ht

theorem isLogRegularAtCenter_congr {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K j'} {s s' : IdealSheaf k K} {w : SeminormPoint k K}
    (hc : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F' s' w R) (hp : ∀ R, IsCenterOnBlowup F s w R → pullback F.X F.π R = pullback F'.X F'.π R) :
    IsLogRegularAtCenter F s w ↔ IsLogRegularAtCenter F' s' w := by
  constructor
  · rintro ⟨R, h, g⟩; exact ⟨R, (hc R).1 h, (isLogRegular_congr (hp R h)).1 g⟩
  · rintro ⟨R, h, g⟩; have h' := (hc R).2 h; exact ⟨R, h', (isLogRegular_congr (hp R h')).2 g⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) : ∃ z ∈ W, Dominates R z := by
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := h
  exact ⟨z, hz, hd⟩

end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isStableIdeal_of_appendsBallFamily (h : AppendsBallFamily (A := A) i T V c₀ c₁) {σ : IdealSheaf k B.K} (hσ : c₁.IsStableIdeal C.X σ) : c₀.IsStableIdeal C.X σ := by
  obtain ⟨m, hm, -⟩ := h
  exact ⟨hσ.1, fun m' hm' => hσ.2 m' (by rw [hm]; exact List.mem_append_left _ hm')⟩

def baseFrame (C : TorusVarietyWithBoundary k B.K B.j) (c₀ : PresentationChain C C.X) (pp : BoundaryIdealPrincipal C) : LocalizedFrame k :=
  { K := B.K, j := B.j, F := C, c := c₀, pp := pp }

theorem exists_isStable_isCenterOnModel_iff (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf k B.K} (hσ : c₀.IsStableIdeal C.X σ) :
    ∃ σ', B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R := by
  obtain ⟨I, d, hI, h⟩ := (Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.2.2.2 σ hσ
  exact ⟨I, hI, fun u hu R => (h u hu).2 R⟩

theorem tube_subset_frame_tube (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X ⊆ B.F.tube B.space :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).2.1

theorem tube_eq_frame_tube (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X = B.F.tube C.X :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).1

theorem pullback_boundaryIdeal_eq_of_dominates (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Dominates R z) : pullback C.X C.π R = B.boundaryIdeal R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).1

theorem pullback_pullback_eq_of_dominates (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Dominates R z) (J : IdealSheaf k B.K) : pullback C.X (pullback B.space J) R = pullback B.space J R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).2 J

theorem pullback_boundaryIdeal_eq_of_isCenterOnModel (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnBlowup C σ u R) : pullback C.X C.π R = B.boundaryIdeal R :=
  pullback_boundaryIdeal_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1)

theorem pullback_pullback_eq_of_isCenterOnModel (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnBlowup C σ u R) (J : IdealSheaf k B.K) : pullback C.X (pullback B.space J) R = pullback B.space J R :=
  pullback_pullback_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1) J

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end BaseFrame

section OneVariableCubePullback

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem dominates_trans {R S T : Subalgebra k K'} (h : Dominates R S) (h' : Dominates S T) : Dominates R T :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem dominates_comap_of_dominates_map {R' : Subalgebra k K'} {R₁ : Subalgebra k K} (h : Dominates R' (R₁.map i)) :
    Dominates (R'.comap i) R₁ := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x hx => ⟨h.1 ⟨x, hx.1, rfl⟩, fun hu => ?_⟩⟩
  have hn : i x ∈ nonUnitsIn (R₁.map i) := by
    refine ⟨⟨x, hx.1, rfl⟩, fun hu' => hx.2 ⟨hx.1, hu.2.1, ?_⟩⟩
    obtain ⟨y, hy, e⟩ := hu'.2.2
    rw [← map_inv₀] at e
    rw [← i.toRingHom.injective e]
    exact hy
  refine (h.2 hn).2 ⟨hu.1, fun h0 => hu.2.1 (i.toRingHom.injective (by rw [map_zero]; exact h0)), ?_⟩
  rw [← map_inv₀]
  exact hu.2.2

theorem isLocalSubalgebra_comap {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra R') : BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · left
    refine ⟨hx, fun h0 => h1.2.1 (by rw [h0, map_zero]), ?_⟩
    show i x⁻¹ ∈ R'
    rw [map_inv₀]
    exact h1.2.2
  · right
    have e : i (1 - x) = 1 - i x := by rw [map_sub, map_one]
    refine ⟨show i (1 - x) ∈ R' by rw [e]; exact h1.1,
      fun h0 => h1.2.1 (by rw [← e, h0, map_zero]), ?_⟩
    show i (1 - x)⁻¹ ∈ R'
    rw [map_inv₀, e]
    exact h1.2.2

theorem principalIdeal_pow (T : K') (M : ℕ) : (principalIdeal (T ^ M) : IdealSheaf k K') = powIdeal (principalIdeal T) M := by
  funext R
  unfold principalIdeal powIdeal spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem pullbackIdeal_eq_spanIn_image (hVar : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K} (h0 : R₀ ∈ X)
    {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (hd : Dominates R' (R₀.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J R' = spanIn R' (i '' J R₀) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R, hR, d, f, hf, rfl⟩
    have := hVar.dom_eq hX hR h0 (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i d) (dominates_comap_of_dominates_map i hd)
    subst this
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, h0, hd, f, hf, rfl⟩

theorem isLocalSubalgebra_of_isNormalSeparatedVariety (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) {Y : BirationalSpace k K'} (hY : IsNormalSeparatedVariety Y) {R : Subalgebra k K'}
    (h : R ∈ Y) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hVar.pt hY h
  exact (hB.spec_iff.1 hRA).1

theorem pullback_pullbackIdeal_eq (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} {Y : BirationalSpace k K'}
    (hX : IsNormalSeparatedVariety X) (hY : IsNormalSeparatedVariety Y) {R₀ : Subalgebra k K} {R'' R' : Subalgebra k K'} (h0 : R₀ ∈ X)
    (h'' : R'' ∈ Y) (d'' : Dominates R'' (R₀.map i)) (hl : BirationalSubalgebras.IsLocalSubalgebra R') (hd : Dominates R' R'') (J : IdealSheaf k K) :
    pullback Y (pullbackIdeal i X J) R' = pullbackIdeal i X J R' := by
  rw [hI.pull_at hY h'' hl hd, pullbackIdeal_eq_spanIn_image i hVar hX h0 (isLocalSubalgebra_of_isNormalSeparatedVariety hB hVar hY h'') d'' J,
    pullbackIdeal_eq_spanIn_image i hVar hX h0 hl (dominates_trans hd d'') J]
  unfold spanIn
  rw [span_span_of_le hd.1]

end

section
variable [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isCubeOneVariable (hc : IsCubeOneVariable A B i T N) {R'' : Subalgebra k B.K} (h : R'' ∈ B.space) :
    ∃ R₀ ∈ A.space, Dominates R'' (R₀.map i) := by
  have h' := h
  change R'' ∈ B.F.X at h'
  rw [hc.X_eq] at h'
  obtain ⟨R₀, h0, d, -⟩ := h'
  exact ⟨R₀, h0, d⟩

theorem pullback_pullbackIdeal_eq_of_isCubeOneVariable (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i T N) {R' : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Dominates R' R'') (J : IdealSheaf k A.K) : pullback B.space (pullbackIdeal i A.space J) R' = pullbackIdeal i A.space J R' := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_isCubeOneVariable hc h''
  exact pullback_pullbackIdeal_eq i L.base L.idls L.var A.F.var B.F.var h0 h'' d'' hl d J

theorem exists_pullbackIdeal_eq_spanIn_image_of_isCubeOneVariable (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i T N) {R' : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R')
    (hd : ∃ R'' ∈ B.space, Dominates R' R'') : ∃ R₀ ∈ A.space, Dominates R' (R₀.map i) ∧
      ∀ J : IdealSheaf k A.K, pullbackIdeal i A.space J R' = spanIn R' (i '' J R₀) := by
  obtain ⟨R'', h'', d⟩ := hd
  obtain ⟨R₀, h0, d''⟩ := exists_dominates_map_of_isCubeOneVariable hc h''
  exact ⟨R₀, h0, dominates_trans d d'', fun J => pullbackIdeal_eq_spanIn_image i L.var A.F.var h0 hl (dominates_trans d d'') J⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end OneVariableCubePullback

section CenterOnModel

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isStable_pullbackIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {J : IdealSheaf k A.K} (h : A.IsStable J) : B.IsStable (pullbackIdeal i A.space J) :=
  (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.1 J h

theorem isStable_principalIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) : B.IsStable (principalIdeal T) :=
  ((Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.1 ()).1

theorem isStable_wallIdeal (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hc : IsCubeOneVariable A B i T N) (ha : A.IsStable a) (hb : A.IsStable b) :
    B.IsStable (wallIdeal i A.space T M a b) := by
  unfold wallIdeal
  rw [principalIdeal_pow]
  have hT := isStable_principalIdeal Fm hc
  have st := (Cc.see.st B).2.2
  exact (st _ _ (st _ _ ((st _ _ hT hT).2.2 M) (isStable_pullbackIdeal Fm hc hb)).1 (isStable_pullbackIdeal Fm hc ha)).2.1

theorem isStable_mulIdeal_mulIdeal (Cc : OrderCalculus k) (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) : A.IsStable (mulIdeal a (mulIdeal b c)) :=
  ((Cc.see.st A).2.2 _ _ ha ((Cc.see.st A).2.2 _ _ hb hc).1).1

theorem mem_space_hasCenter_iff_isCenterOnModel (h4 : RoundTubeProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {u : B.Point}
    (hu : u ∈ C.tube C.X) (z : Subalgebra k B.K) :
    (z ∈ C.X ∧ u.HasCenterOn z ↔ IsCenterOnBlowup B.F (roundIdeal A B i T s a b c M) u z) ∧
    (z ∈ C.X ∧ u.HasCenterOn z ↔ IsCenterOnBlowup C (fun R => (R : Set B.K)) u z) :=
  (h4 A B i T N s V H a b c M e C c₀ c₁ hR).2.2.2.2.2.2 u hu z

theorem exists_center_isPrincipalAt_pullback (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {u : B.Point} (hu : u ∈ C.tube C.X) :
    ∃ z, z ∈ C.X ∧ u.HasCenterOn z ∧ IsCenterOnBlowup B.F (roundIdeal A B i T s a b c M) u z ∧
      IsPrincipalAt (pullback B.space (pullbackIdeal i A.space s)) z ∧ IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a)) z ∧
      IsPrincipalAt (pullback B.space (pullbackIdeal i A.space b)) z ∧ IsPrincipalAt (pullback B.space (pullbackIdeal i A.space (mulIdeal a (mulIdeal b c)))) z := by
  obtain ⟨z, hz, hcz⟩ := hu.2.2
  have hcn := (mem_space_hasCenter_iff_isCenterOnModel h4 hR hu z).1.1 ⟨hz, hcz⟩
  have hq : B.F.IsAdmissibleIdeal B.space (roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  have hpr : IsPrincipalAt (pullback B.space (roundIdeal A B i T s a b c M)) z :=
    (Cc.cn.dom hq hq (tube_subset_frame_tube Fm hR hu) hcn hcn).1 ⟨le_rfl, subset_rfl⟩
  have hs := hR.rad.st
  have hst := (Cc.see.st B).2.2
  have qs := isStable_pullbackIdeal Fm hR.set.cube hs.1
  have qabc := isStable_pullbackIdeal Fm hR.set.cube (isStable_mulIdeal_mulIdeal Cc hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2)
  have qw := isStable_wallIdeal (M := M) Fm Cc hR.set.cube hs.2.2.1 hs.2.2.2.1
  have qY := (hst _ _ qabc qw).1
  obtain ⟨ps, pY⟩ := (Cc.cn.pr_mul hq qs.1 qY.1 hcn.1).1 hpr
  obtain ⟨pabc, -⟩ := (Cc.cn.pr_mul hq qabc.1 qw.1 hcn.1).1 pY
  have hzX := hz
  rw [hR.X_eq] at hzX
  obtain ⟨f, g, hf, hg, -⟩ := hzX.2.2
  have hl := isLocalSubalgebra_of_isNormalSeparatedVariety L.base L.var C.var hz
  have hd := exists_dominates_of_mem_normalizedBlowup hcn.1
  refine ⟨z, hz, hcz, hcn, ps, ?_, ?_, pabc⟩
  · unfold IsPrincipalAt
    rw [pullback_pullbackIdeal_eq_of_isCubeOneVariable L hR.set.cube hl hd]
    exact ⟨f, hf⟩
  · unfold IsPrincipalAt
    rw [pullback_pullbackIdeal_eq_of_isCubeOneVariable L hR.set.cube hl hd]
    exact ⟨g, hg⟩

theorem dominates_of_isCenterOnModel (L : CommutativeAlgebraHypotheses k) {σ : IdealSheaf k B.K} {u : B.Point} {S z : Subalgebra k B.K} (h : IsCenterOnBlowup C σ u S) (hz : z ∈ C.X)
    (hcz : u.HasCenterOn z) : Dominates S z := by
  obtain ⟨z', hz', d⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  have := L.valuation_point.cen_uniq C.var hz' hz (hasCenter_of_dominates h.2 d) hcz
  subst this
  exact d

theorem isDominatedAt_of_isPrincipalAt (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf k B.K} (hσ' : B.IsStable σ') {u : B.Point}
    (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) (hg : IsLogRegularAtCenter B.F σ' u) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) (hcz : u.HasCenterOn z) {J : IdealSheaf k B.K} (hJ : B.IsStable J) (hp : IsPrincipalAt (pullback B.space J) z) :
    B.IsDominatedAt σ' J u := by
  obtain ⟨S, hS, hgood⟩ := hg
  have hcn := (mem_space_hasCenter_iff_isCenterOnModel h4 hR hu z).1.1 ⟨hz, hcz⟩
  have hq : B.F.IsAdmissibleIdeal B.space (roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  have d := dominates_of_isCenterOnModel L ((hc S).2 hS) hz hcz
  have pS := Cc.cn.pr_up hq hσ'.1 hcn.1 hS.1 d hp
  exact Cc.cn.pr_see B.pp hσ'.1 hJ.1 (tube_subset_frame_tube Fm hR hu) ⟨S, hS, hgood⟩ ⟨S, hS, pS⟩

theorem isEquivalentAt_of_seeEachOther (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁)
    {σ σ' : IdealSheaf k B.K} (hσ : c₀.IsStableIdeal C.X σ) (hσ' : B.IsStable σ') {u : B.Point} (hu : u ∈ C.tube C.X)
    (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) {σ₂ : IdealSheaf k B.K} (h₂ : c₀.IsStableIdeal C.X σ₂) (hpe : SeeEachOther C σ σ₂ u)
    {σ₂' : IdealSheaf k B.K} (h₂' : B.IsStable σ₂') (hc₂ : ∀ R, IsCenterOnBlowup C σ₂ u R ↔ IsCenterOnBlowup B.F σ₂' u R) : B.IsEquivalentAt σ' σ₂' u := by
  let A' : LocalizedFrame k := baseFrame C c₀ hR.pp
  obtain ⟨s₀', s', hs₀', hL₀, hl⟩ := Cc.see.characterDegree A' 1 σ ![σ₂] hσ (fun l => by fin_cases l; exact h₂)
  obtain ⟨-, hL1, hcomm⟩ := hl 0
  obtain ⟨R, hR1, hR0⟩ := hcomm u hu ⟨hpe.2, hpe.1⟩
  obtain ⟨ρ', hρ', hcρ⟩ := exists_isStable_isCenterOnModel_iff Fm hR hs₀'
  obtain ⟨S, hSn, hSc, cS, -⟩ := hpe.1
  obtain ⟨S₂, hS₂n, hS₂c, cS₂, -⟩ := hpe.2
  have tB := tube_subset_frame_tube Fm hR hu
  have cnS : IsCenterOnBlowup C σ u S := ⟨hSn, hSc⟩
  have cnS₂ : IsCenterOnBlowup C σ₂ u S₂ := ⟨hS₂n, hS₂c⟩
  have pe := pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR cnS
  have pe₂ := pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR cnS₂
  have lb1 := (isLogBlowupPoint_congr pe).1 ((hL₀ u hu S R cnS hR0).2 ⟨cS⟩)
  have lb2 := (isLogBlowupPoint_congr pe₂).1 ((hL1 u hu S₂ R cnS₂ hR1).2 ⟨cS₂⟩)
  have P1 := (Cc.lb.good B.pp hσ'.1 hρ'.1 tB ((hc S).1 cnS) ((hcρ u hu R).1 hR0)
    ((isLogRegular_congr pe).1 ⟨cS⟩) lb1).2.1
  have P2 := (Cc.lb.good B.pp h₂'.1 hρ'.1 tB ((hc₂ S₂).1 cnS₂) ((hcρ u hu R).1 hR0)
    ((isLogRegular_congr pe₂).1 ⟨cS₂⟩) lb2).2.1
  exact ⟨Cc.see.trans B σ' ρ' σ₂' hσ' hρ' h₂' u tB P1.1 P2.2,
    Cc.see.trans B σ₂' ρ' σ' h₂' hρ' hσ' u tB P2.1 P1.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end CenterOnModel

section MonomialsOfSpace

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : SeminormPoint k K'} {w w' : SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  cases w; cases w'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  have e1 := h1.trans h1'.symm
  have e2 : _ = _ := funext fun f => (h2 f).trans (h2' f).symm
  subst e1; subst e2; rfl

theorem idealNorm_pullbackIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {u : B.Point} (hu : u ∈ B.F.tube B.space) {w : A.Point}
    (hw : IsRestriction i u w) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) : B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w := by
  obtain ⟨w₀, -, h0, -, hn, -⟩ := (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.2.1 u hu
  rw [isRestriction_unique h0 hw] at hn
  exact hn J hJ

theorem monomials_subset_of_dominates (L : CommutativeAlgebraHypotheses k) {z S R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space) (hlz : BirationalSubalgebras.IsLocalSubalgebra z) (hlS : BirationalSubalgebras.IsLocalSubalgebra S)
    (dz : Dominates z R'') (dS : Dominates S z) : monomials B.boundaryIdeal z ⊆ monomials B.boundaryIdeal S := by
  apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.monomials_subset_of_le dS.1
  show pullback B.F.X B.F.π S = spanIn S (pullback B.F.X B.F.π z)
  rw [L.idls.pull_at B.F.var h'' hlS (dominates_trans dS dz), L.idls.pull_at B.F.var h'' hlz dz]
  unfold spanIn
  rw [span_span_of_le dS.1]

theorem mem_monomials_of_mem_space (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space) :
    T ∈ monomials B.boundaryIdeal R'' := by
  have h := ((Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.1 ()).2 R'' h''
  rw [monomials_congr (L.idls.pull_self B.F.var B.F.idl h'')]
  exact h

theorem idealNorm_eq_of_isPrincipalAt (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁)
    {z S : Subalgebra k B.K} (hcnz : z ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M)) (hZS : monomials B.boundaryIdeal z ⊆ monomials B.boundaryIdeal S)
    {u η : B.Point} (hu : u ∈ B.F.tube B.space) (hη : η ∈ B.F.tube B.space) (hcu : u.HasCenterOn z) (hcη : η.HasCenterOn z)
    (hm : ∀ m ∈ monomials B.boundaryIdeal S, η.v m = u.v m) {w w' : A.Point} (hw : IsRestriction i u w) (hw' : IsRestriction i η w')
    {J : IdealSheaf k A.K} (hJ : A.IsStable J) (hp : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space J)) z) : A.idealNorm J w' = A.idealNorm J w := by
  have hq : B.F.IsAdmissibleIdeal B.space (roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  obtain ⟨m, hmM, -, hv⟩ := Cc.cn.pr_mono hq (isStable_pullbackIdeal Fm hR.set.cube hJ).1 hcnz hp
  rw [← idealNorm_pullbackIdeal Fm hR.set.cube hu hw hJ.1.1, ← idealNorm_pullbackIdeal Fm hR.set.cube hη hw' hJ.1.1]
  show idealNorm B.space (pullbackIdeal i A.space J) η = idealNorm B.space (pullbackIdeal i A.space J) u
  rw [hv η ⟨hη.1, hη.2.1, z, rfl, hcη⟩, hv u ⟨hu.1, hu.2.1, z, rfl, hcu⟩]
  exact hm m (hZS hmM)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end MonomialsOfSpace

section TubeLogRegularity

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem mem_monomials_of_dominates (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {R'' S : Subalgebra k B.K} (h'' : R'' ∈ B.space)
    (hlS : BirationalSubalgebras.IsLocalSubalgebra S) (dS : Dominates S R'') : T ∈ monomials B.boundaryIdeal S := by
  refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.monomials_subset_of_le dS.1 ?_ (mem_monomials_of_mem_space L Fm hc h'')
  show pullback B.F.X B.F.π S = spanIn S (pullback B.F.X B.F.π R'')
  rw [L.idls.pull_at B.F.var h'' hlS dS, L.idls.pull_self B.F.var B.F.idl h'']

theorem isLogRegularAtCenter_of_mem_tube (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {x : A.Point} (hx : x ∈ A.F.tube V) : IsLogRegularAtCenter A.F s x := by
  obtain ⟨y, hyV, hcy⟩ := hx.2.2
  exact ⟨y, ⟨hR.rad.op.1 hyV, hcy⟩, hR.rad.good y hyV⟩

theorem ballSup_pullbackIdeal_le (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf k B.K} (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) (hg : IsLogRegularAtCenter C σ u)
    {w : A.Point} (hw : IsRestriction i u w) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ballSup B.F σ' (pullbackIdeal i A.space H) r u ≤ A.idealNorm c w * u.v T ^ e := by
  have tB := tube_subset_frame_tube Fm hR hu
  have rt := h4 A B i T N s V H a b c M e C c₀ c₁ hR
  have st := hR.rad.st
  have hJ := isStable_pullbackIdeal Fm hR.set.cube st.2.1
  obtain ⟨z, hz, hcz, hcn, -, pa, pb, pabc⟩ := exists_center_isPrincipalAt_pullback L Fm Cc h4 hR hu
  obtain ⟨S, hS, gS⟩ := (isLogRegularAtCenter_congr hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
  have dSz := dominates_of_isCenterOnModel L ((hc S).2 hS) hz hcz
  obtain ⟨R'', h'', dz⟩ := exists_dominates_of_mem_normalizedBlowup hcn.1
  have hlz := isLocalSubalgebra_of_isNormalSeparatedVariety L.base L.var C.var hz
  have hlS := L.valuation_point.cen_loc hS.2
  have hZS := monomials_subset_of_dominates L h'' hlz hlS dz dSz
  obtain ⟨η, hηt, R', hcR', -, -, hR'eq, hm, hnorm⟩ :=
    Cc.ballPt B.K B.j B.F σ' B.pp hσ'.1 u tB S hS gS r hr0 hr1.le
  rw [hR'eq hr1] at hcR'
  have hηz : η.HasCenterOn z := hasCenter_of_dominates hcR'.2 dSz
  have hηC : η ∈ C.tube C.X := by rw [tube_eq_frame_tube Fm hR]; exact ⟨hηt.1, hηt.2.1, z, hz, hηz⟩
  obtain ⟨w', hw'V, hwall'⟩ := (rt.2.2.1 η).1 hηC
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (rt.2.2.1 u).1 hu
  obtain rfl := isRestriction_unique hwall₀.2.2.1 hw
  have hnumA := hR.rad.num w' hw'V (η.v T) (η.nonneg T) hwall'.2.2.2
  obtain ⟨-, -, -, -, -, hbs0, -, hmonoA, -, -⟩ :=
    (Cc.num A.K A.j A.F s H st.1.1 st.2.1.1 w' hwall'.2.1).2 (isLogRegularAtCenter_of_mem_tube hR hw'V)
  have hT : η.v T = u.v T := hm T (mem_monomials_of_dominates L Fm hR.set.cube h'' hlS (dominates_trans dSz dz))
  have e_a := idealNorm_eq_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.1 pa
  have e_b := idealNorm_eq_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.2.1 pb
  have e_abc := idealNorm_eq_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1
    (isStable_mulIdeal_mulIdeal Cc st.2.2.1 st.2.2.2.1 st.2.2.2.2) pabc
  have stbc := ((Cc.see.st A).2.2 _ _ st.2.2.2.1 st.2.2.2.2).1
  have mul_w : ∀ x : A.Point, (∃ R ∈ A.space, x.HasCenterOn R) →
      A.idealNorm (mulIdeal a (mulIdeal b c)) x = A.idealNorm a x * (A.idealNorm b x * A.idealNorm c x) := fun x hx => by
    show idealNorm A.space _ x = idealNorm A.space a x * (idealNorm A.space b x * idealNorm A.space c x)
    rw [(L.valuation_point.norm_ops A.F.var st.2.2.1.1.1 stbc.1.1 hx).1, (L.valuation_point.norm_ops A.F.var st.2.2.2.1.1.1 st.2.2.2.2.1.1 hx).1]
  have h1 := mul_w w' hwall'.2.1.2.2
  have h2 := mul_w w₀ hwall₀.2.1.2.2
  rw [e_abc, e_a, e_b] at h1
  have numw := (Cc.num A.K A.j A.F s a st.1.1 st.2.2.1.1 w₀ hwall₀.2.1).2 (isLogRegularAtCenter_of_mem_tube hR hw₀V)
  have numb := (Cc.num A.K A.j A.F s b st.1.1 st.2.2.2.1.1 w₀ hwall₀.2.1).2 (isLogRegularAtCenter_of_mem_tube hR hw₀V)
  have ec : A.idealNorm c w' = A.idealNorm c w₀ :=
    mul_left_cancel₀ (ne_of_gt numb.2.1) (mul_left_cancel₀ (ne_of_gt numw.2.1) (h1.symm.trans h2))
  calc ballSup B.F σ' (pullbackIdeal i A.space H) r u = idealNorm B.space (pullbackIdeal i A.space H) η := ((hnorm _ hJ.1).1).symm
    _ = A.idealNorm H w' := idealNorm_pullbackIdeal Fm hR.set.cube hηt hwall'.2.2.1 st.2.1.1.1
    _ ≤ ballSup A.F s H (η.v T) w' := by
      show idealNorm A.F.X H w' ≤ _
      rw [← hbs0]
      exact hmonoA 0 _ le_rfl (η.nonneg T) hnumA.1
    _ = A.idealNorm c w' * (η.v T) ^ e := hnumA.2.2.2.2.1
    _ = A.idealNorm c w₀ * u.v T ^ e := by rw [ec, hT]

theorem maxDerivNorm_pred_eq_ballSup_one (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf k B.K} (hσ : c₁.IsStableIdeal C.X σ) (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) (hg : IsLogRegularAtCenter C σ u) :
    ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
      maxDerivNorm B.F σ' (pullbackIdeal i A.space H) (e - 1) u = ballSup B.F σ' (pullbackIdeal i A.space H) 1 u := by
  intro w hw n hn hEq
  have tB := tube_subset_frame_tube Fm hR hu
  have st := hR.rad.st
  have hJ := isStable_pullbackIdeal Fm hR.set.cube st.2.1
  have hlow := Fm.ballDn A B i T N s V C c₀ _ c₁ hR.set hR.app σ hσ u hu hg w hw H st.2.1.1 n
  rw [maxDerivNorm_congr n hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h) (fun R h => pullback_pullback_eq_of_isCenterOnModel L Fm hR h _)] at hlow
  have hg' := (isLogRegularAtCenter_congr hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
  obtain ⟨-, -, hmon, hle, -, -, -, -, hsup, -⟩ := (Cc.num B.K B.j B.F σ' (pullbackIdeal i A.space H) hσ'.1 hJ.1 u tB).2 hg'
  have hup : ballSup B.F σ' (pullbackIdeal i A.space H) 1 u ≤ A.idealNorm c w * u.v T ^ e :=
    hsup _ (fun r hr0 hr1 => ballSup_pullbackIdeal_le L Fm Cc h4 hR hσ' hu hc hg hw hr0 hr1)
  have hm : maxDerivNorm B.F σ' (pullbackIdeal i A.space H) n u ≤ maxDerivNorm B.F σ' (pullbackIdeal i A.space H) (e - 1) u := hmon (by omega)
  apply le_antisymm (hle _)
  calc ballSup B.F σ' (pullbackIdeal i A.space H) 1 u ≤ A.idealNorm c w * u.v T ^ e := hup
    _ = maxDerivNorm A.F s H n w * u.v T ^ n := hEq.symm
    _ ≤ maxDerivNorm B.F σ' (pullbackIdeal i A.space H) n u := hlow
    _ ≤ _ := hm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end TubeLogRegularity

section IdealOperationsSpan

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem mulIdeal_eq_mul_span (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = ((Submodule.span R (I R) * Submodule.span R (J R) : Submodule R K) : Set K) := by
  rw [← span_mulIdeal le_rfl I J]; unfold mulIdeal spanIn; rw [Submodule.span_eq]

theorem addIdeal_eq_sup_span (I J : IdealSheaf k K) (R : Subalgebra k K) :
    addIdeal I J R = ((Submodule.span R (I R) ⊔ Submodule.span R (J R) : Submodule R K) : Set K) := by
  unfold addIdeal spanIn; rw [Submodule.span_union]

theorem image_spanIn_subset {y : Subalgebra k K} {y' : Subalgebra k K'} (h : ∀ x ∈ y, i x ∈ y') (P : Set K) :
    i '' spanIn y P ⊆ spanIn y' (i '' P) := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Submodule.span y P at hx
  change i x ∈ Submodule.span y' (i '' P)
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul r x _ a =>
    have e : i (r • x) = (⟨i r, h r r.2⟩ : y') • i x := by
      change i ((r : K) * x) = i r * i x; rw [map_mul]
    rw [e]; exact Submodule.smul_mem _ _ a

theorem spanIn_image_eq_singleton_of_spanIn_eq {y : Subalgebra k K} {y' : Subalgebra k K'} (h : ∀ x ∈ y, i x ∈ y') {P : Set K} {f : K}
    (hp : spanIn y P = spanIn y {f}) : spanIn y' (i '' P) = spanIn y' {i f} := by
  have h1 : i '' P ⊆ spanIn y' {i f} := by
    rintro _ ⟨x, hx, rfl⟩
    have : x ∈ spanIn y {f} := hp ▸ (Submodule.subset_span hx : x ∈ Submodule.span y P)
    have := image_spanIn_subset i h {f} ⟨x, this, rfl⟩
    rwa [Set.image_singleton] at this
  have h2 : i f ∈ spanIn y' (i '' P) := by
    have : f ∈ spanIn y P := hp ▸ (Submodule.subset_span rfl : f ∈ Submodule.span y {f})
    exact image_spanIn_subset i h P ⟨f, this, rfl⟩
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]; exact h1
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact h2

end

section
variable [Desingularization.LogResolution.FFiniteCharPos k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isPrincipalAt_pullback_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i T N) {y : Subalgebra k A.K} {y' : Subalgebra k B.K}
    (hly : BirationalSubalgebras.IsLocalSubalgebra y) (hy : ∃ R ∈ A.space, Dominates y R) (hly' : BirationalSubalgebras.IsLocalSubalgebra y') (hy' : ∃ R'' ∈ B.space, Dominates y' R'')
    (hd : Dominates y' (y.map i)) {J : IdealSheaf k A.K} (hp : IsPrincipalAt (pullback A.space J) y) :
    IsPrincipalAt (pullback B.space (pullbackIdeal i A.space J)) y' := by
  obtain ⟨R₀, h0, d0, hF⟩ := exists_pullbackIdeal_eq_spanIn_image_of_isCubeOneVariable L hc hly' hy'
  obtain ⟨R₁, h1, d1⟩ := hy
  have e : R₁ = R₀ :=
    L.var.dom_eq A.F.var h1 h0 (isLocalSubalgebra_comap i hly') (dominates_trans (dominates_comap_of_dominates_map i hd) d1) (dominates_comap_of_dominates_map i d0)
  subst e
  obtain ⟨f, hf⟩ := hp
  rw [L.idls.pull_at A.F.var h1 hly d1] at hf
  refine ⟨i f, ?_⟩
  rw [pullback_pullbackIdeal_eq_of_isCubeOneVariable L hc hly' hy', hF J]
  exact spanIn_image_eq_singleton_of_spanIn_eq i (fun x hx => hd.1 ⟨x, hx, rfl⟩) hf

theorem isPrincipalAt_pullback_principalIdeal_pow (L : CommutativeAlgebraHypotheses k) {y' : Subalgebra k B.K} (hly' : BirationalSubalgebras.IsLocalSubalgebra y') {R'' : Subalgebra k B.K} (h'' : R'' ∈ B.space)
    (d : Dominates y' R'') (M : ℕ) : IsPrincipalAt (pullback B.space (principalIdeal (T ^ M))) y' := by
  refine ⟨T ^ M, ?_⟩
  rw [L.idls.pull_at B.F.var h'' hly' d]
  unfold principalIdeal spanIn; rw [span_span_of_le d.1]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end IdealOperationsSpan

section RoundIdealPullback

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem pullback_roundIdeal_eq_spanIn (L : CommutativeAlgebraHypotheses k) {y' : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra y') (hd : ∃ R ∈ B.space, Dominates y' R)
    {ms mc m1 ma : B.K} (hS : pullback B.space (pullbackIdeal i A.space s) y' = spanIn y' {ms})
    (hC : pullback B.space (pullbackIdeal i A.space (mulIdeal a (mulIdeal b c))) y' = spanIn y' {mc})
    (h1 : pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b)) y' = spanIn y' {m1})
    (hA : pullback B.space (pullbackIdeal i A.space a) y' = spanIn y' {ma}) :
    pullback B.space (roundIdeal A B i T s a b c M) y' = spanIn y' {ms * (mc * m1), ms * (mc * ma)} := by
  have ops := fun I J : IdealSheaf k B.K => L.idls.pull_ops (W := B.space) (I := I) (J := J) B.F.var hl hd
  unfold roundIdeal wallIdeal
  rw [(ops _ _).1, mulIdeal_eq_mul_span, hS, (ops _ _).1, mulIdeal_eq_mul_span, hC, (ops _ _).2.1, addIdeal_eq_sup_span, h1, hA]
  simp only [spanIn, Submodule.span_eq]
  congr 1
  rw [← Submodule.span_union, Submodule.span_mul_span, Submodule.span_mul_span]
  congr 1
  simp [Set.singleton_mul, Set.image_insert_eq]
  exact Set.pair_comm _ _

theorem isDominatedAt_pullbackIdeal_of_toFun_eq_one (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf k B.K} (hσ : c₁.IsStableIdeal C.X σ) (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) (hg : IsLogRegularAtCenter C σ u) (hT : u.v T = 1) :
    B.IsDominatedAt (pullbackIdeal i A.space s) σ' u := by
  have tB := tube_subset_frame_tube Fm hR hu
  have rt := h4 A B i T N s V H a b c M e C c₀ c₁ hR
  have st := hR.rad.st
  have hc1 := hR.set.cube
  have stA := (Cc.see.st A).2.2
  have stB := (Cc.see.st B).2.2
  obtain ⟨z, hz, hcz, hcn, ps, -, -, -⟩ := exists_center_isPrincipalAt_pullback L Fm Cc h4 hR hu
  obtain ⟨S, hSC, -⟩ := hg
  have dSz := dominates_of_isCenterOnModel L hSC hz hcz
  obtain ⟨R'', h'', dz⟩ := exists_dominates_of_mem_normalizedBlowup hcn.1
  have hlz := isLocalSubalgebra_of_isNormalSeparatedVariety L.base L.var C.var hz
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (rt.2.2.1 u).1 hu
  have hwq : (1 : ℝ) ^ M * A.idealNorm b w₀ = A.idealNorm a w₀ := by rw [← hT]; exact hwall₀.2.2.2
  obtain ⟨⟨y, hcy, pya⟩, ⟨yb, hcyb, pyb⟩, ⟨yc, hcyc, pyc⟩⟩ :=
    (hR.rad.num w₀ hw₀V 1 zero_le_one hwq).2.2.2.2.2.2 rfl
  have uq := Cc.cn.ex st.1.1 hwall₀.2.1
  obtain rfl : yb = y := uq.unique hcyb hcy
  obtain rfl : yc = yb := uq.unique hcyc hcy
  have stbc := (stA _ _ st.2.2.2.1 st.2.2.2.2).1
  have pybc := (Cc.cn.pr_mul st.1.1 st.2.2.2.1.1 st.2.2.2.2.1 hcy.1).2 ⟨pyb, pyc⟩
  have pyabc := (Cc.cn.pr_mul st.1.1 st.2.2.1.1 stbc.1 hcy.1).2 ⟨pya, pybc⟩
  have qs := isStable_pullbackIdeal Fm hc1 st.1
  obtain ⟨y', hcy', gy'⟩ := (Fm.cubeGood A B i Unit (fun _ => T) (fun _ => N) hc1 s st.1.1 u tB w₀
    hwall₀.2.2.1 (isLogRegularAtCenter_of_mem_tube hR hw₀V)).1
  obtain ⟨w₁, -, hr1, -, -, hdom⟩ :=
    (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc1).2.2.2.2.2.2.1 u tB
  have ew := isRestriction_unique hr1 hwall₀.2.2.1
  subst ew
  have dyy := hdom s st.1.1 yc y' hcy hcy'
  have hly := L.valuation_point.cen_loc hcy.2
  have hly' := L.valuation_point.cen_loc hcy'.2
  have hy := exists_dominates_of_mem_normalizedBlowup hcy.1
  have hy' := exists_dominates_of_mem_normalizedBlowup hcy'.1
  obtain ⟨R3, h3, d3⟩ := hy'
  have qa := isStable_pullbackIdeal Fm hc1 st.2.2.1
  have qb := isStable_pullbackIdeal Fm hc1 st.2.2.2.1
  have qabc := isStable_pullbackIdeal Fm hc1 (isStable_mulIdeal_mulIdeal Cc st.2.2.1 st.2.2.2.1 st.2.2.2.2)
  have qT : B.IsStable (principalIdeal (T ^ M)) := by
    rw [principalIdeal_pow]; have hT' := isStable_principalIdeal Fm hc1; exact (stB _ _ hT' hT').2.2 M
  have q1 := (stB _ _ qT qb).1
  have pa' := isPrincipalAt_pullback_pullbackIdeal L hc1 hly hy hly' ⟨R3, h3, d3⟩ dyy pya
  have pb' := isPrincipalAt_pullback_pullbackIdeal L hc1 hly hy hly' ⟨R3, h3, d3⟩ dyy pyb
  have pabc' := isPrincipalAt_pullback_pullbackIdeal L hc1 hly hy hly' ⟨R3, h3, d3⟩ dyy pyabc
  have pT' := isPrincipalAt_pullback_principalIdeal_pow (T := T) L hly' h3 d3 M
  have p1' := (Cc.cn.pr_mul qs.1 qT.1 qb.1 hcy'.1).2 ⟨pT', pb'⟩
  have ps' : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space s)) y' :=
    (Cc.cn.dom qs.1 qs.1 tB hcy' hcy').1 ⟨le_rfl, subset_rfl⟩
  obtain ⟨ms, hms, hS, -⟩ := Cc.cn.pr_mono qs.1 qs.1 hcy'.1 ps'
  obtain ⟨mc, hmc, hC, -⟩ := Cc.cn.pr_mono qs.1 qabc.1 hcy'.1 pabc'
  obtain ⟨m1, hm1, h1, -⟩ := Cc.cn.pr_mono qs.1 q1.1 hcy'.1 p1'
  obtain ⟨ma, hma, hA, -⟩ := Cc.cn.pr_mono qs.1 qa.1 hcy'.1 pa'
  have hround := pullback_roundIdeal_eq_spanIn L hly' ⟨R3, h3, d3⟩ hS hC h1 hA
  have hq : B.F.IsAdmissibleIdeal B.space (roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  have dzy' : Dominates z y' := (Cc.cn.dom qs.1 hq tB hcy' hcn).2 ps
  have lb1 : IsLogBlowupPoint B.boundaryIdeal y' z := by
    refine Cc.lb.mono (T := {ms * (mc * m1), ms * (mc * ma)}) qs.1 hq tB hcy' hcn dzy' ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hms (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hmc hm1)
      · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hms (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hmc hma)
    · rw [hround]; exact L.icl.span.2.1
  let A' : LocalizedFrame k := baseFrame C c₀ hR.pp
  have qone : C.IsAdmissibleIdeal C.X (fun R => (R : Set B.K)) := (Cc.see.st A').1.1
  have cnone := (mem_space_hasCenter_iff_isCenterOnModel h4 hR hu z).2.1 ⟨hz, hcz⟩
  obtain ⟨m, hm, hball⟩ := hR.app
  obtain ⟨idx, hidx⟩ := m.cover z hz
  have hpAt : m.p idx ∈ m.presentationsAt z := ⟨idx, rfl, z, hidx, le_rfl, subset_rfl⟩
  have hpT : (m.p idx).T = T := by
    obtain ⟨⟨R₁, -, hb⟩, -⟩ := hball z hz _ hpAt; exact hb.1
  have hTz : T ∈ monomials B.boundaryIdeal z := mem_monomials_of_dominates L Fm hc1 h'' hlz dz
  have hUz : IsUnitIn z T := by
    have h' := (hcz.2 T hTz.1).2
    by_contra hn
    have := h'.2 hn
    rw [hT] at this; exact lt_irrefl _ this
  have cod := (L.codimLEStableBlowup B.K B.j C C.X C.X c₁ (L.model.self C).1
    ⟨subset_rfl, fun _ hR' => L.var.pt C.var hR'⟩ C.inv u hu).2.2 z hz hcz
    ⟨m, by rw [hm]; exact List.mem_append_right _ (List.mem_singleton_self _), m.p idx, hpAt,
      by rw [hpT]; exact hUz⟩
  have hmono : integralClosureIdeal z (σ z) = spanIn z (integralClosureIdeal z (σ z) ∩ monomials (pullback C.X C.π) z) := cod.2 σ hσ
  have hicl : integralClosureIdeal z (pullback C.X σ z) = integralClosureIdeal z (integralClosureIdeal z (σ z) ∩ monomials (pullback C.X C.π) z) := by
    rw [L.idls.pull_self C.var hσ.1.1 hz]
    calc integralClosureIdeal z (σ z) = integralClosureIdeal z (integralClosureIdeal z (σ z)) := L.icl.span.2.2.2.symm
      _ = integralClosureIdeal z (spanIn z (integralClosureIdeal z (σ z) ∩ monomials (pullback C.X C.π) z)) := congrArg (integralClosureIdeal z) hmono
      _ = _ := L.icl.span.2.1
  have lb2C : IsLogBlowupPoint (pullback C.X C.π) z S :=
    Cc.lb.mono (F := C) qone hσ.1 hu cnone hSC dSz Set.inter_subset_right hicl
  have pez : pullback C.X C.π z = B.boundaryIdeal z := pullback_boundaryIdeal_eq_of_dominates Fm hR hlz ⟨z, hz, le_rfl, subset_rfl⟩
  have lb2 := (isLogBlowupPoint_congr pez).1 lb2C
  have lb3 := Cc.lb.trans B.pp qs.1 hcy'.1 gy' lb1 lb2
  exact (Cc.lb.good B.pp qs.1 hσ'.1 tB hcy' ((hc S).1 hSC) gy' lb3).2.1.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube

end RoundIdealPullback
