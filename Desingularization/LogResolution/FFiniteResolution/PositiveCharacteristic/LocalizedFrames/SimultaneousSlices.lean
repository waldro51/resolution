module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsIntegralClosure
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction

@[expose] public section

section WallPrincipalIdeals

section WallIdealStability

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_dominates_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ normalizedBlowup W J) : ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, h0, hd⟩

theorem toFun_pow {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {u : SeminormPoint k K'}
    {w w' : SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  have e1 : w.R = w'.R := h.1.trans h'.1.symm
  have e2 : w.v = w'.v := funext fun f => (h.2 f).trans (h'.2 f).symm
  cases w; cases w'; simp only at e1 e2; subst e1; subst e2; rfl

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem isStable_pullbackIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {J : IdealSheaf k A.K} (hJ : A.IsStable J) : B.IsStable (pullbackIdeal i A.space J) :=
  (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.1 J hJ

theorem isStable_principalIdeal_of_isCubeOneVariable (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) : B.IsStable (principalIdeal μ) :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).1

theorem mem_monomials_of_isCubeOneVariable (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) : ∀ R' ∈ B.space, μ ∈ monomials B.F.π R' :=
  ((Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.1 ()).2

theorem isStable_mulIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {a b : IdealSheaf k F.K} (ha : F.IsStable a) (hb : F.IsStable b) : F.IsStable (mulIdeal a b) :=
  ((C.see.st F).2.2 a b ha hb).1
theorem isStable_addIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {a b : IdealSheaf k F.K} (ha : F.IsStable a) (hb : F.IsStable b) : F.IsStable (addIdeal a b) :=
  ((C.see.st F).2.2 a b ha hb).2.1
theorem isStable_powIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {a : IdealSheaf k F.K} (ha : F.IsStable a) (n : ℕ) : F.IsStable (powIdeal a n) :=
  ((C.see.st F).2.2 a a ha ha).2.2 n

theorem isStable_principalIdeal_pow_of_isCubeOneVariable (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (M : ℕ) : B.IsStable (principalIdeal (μ ^ M)) := by
  rw [principalIdeal_pow]; exact isStable_powIdeal C (isStable_principalIdeal_of_isCubeOneVariable Fm hc) M

theorem isStable_wallIdeal (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (M : ℕ) {a b : IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) : B.IsStable (wallIdeal i A.space μ M a b) :=
  isStable_addIdeal C (isStable_mulIdeal C (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M) (isStable_pullbackIdeal Fm hc hb)) (isStable_pullbackIdeal Fm hc ha)

theorem idealNorm_pullbackIdeal (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.space)
    (hr : IsRestriction i u w) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) : B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w := by
  obtain ⟨w', -, hr', -, hn, -⟩ := (Fm.cubeProperties A B i Unit _ _ hc).2.2.2.2.2.2.1 u hu
  obtain rfl := isRestriction_unique hr hr'
  exact hn J hJ

theorem isPrincipalAtCenter_principalIdeal {F : LocalizedFrame k} {s : IdealSheaf k F.K} {u : F.Point} {R : Subalgebra k F.K} (h : IsCenterOnBlowup F.F s u R) (f : F.K) :
    IsPrincipalAtCenter F.F s (principalIdeal f) u := by
  obtain ⟨R₀, h0, hd⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  exact ⟨R, h, f, pullback_principalIdeal h0 hd f⟩

theorem isDominatedAt_principalIdeal (C : OrderCalculus k) {F : LocalizedFrame k} {s : IdealSheaf k F.K} (hs : F.IsStable s) {f : F.K} (hf : F.IsStable (principalIdeal f)) {u : F.Point}
    (hu : u ∈ F.F.tube F.space) (hg : IsLogRegularAtCenter F.F s u) : F.IsDominatedAt s (principalIdeal f) u := by
  obtain ⟨R, hR, -⟩ := id hg
  exact C.cn.pr_see F.pp hs.1 hf.1 hu hg (isPrincipalAtCenter_principalIdeal hR f)

theorem isDominatedAt_principalIdeal_pow_of_isCubeOneVariable (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {M : ℕ} (hM : 0 < M) {s : IdealSheaf k B.K}
    (hs : B.IsStable s) {u : B.Point} (hu : u ∈ B.F.tube B.space) (hg : IsLogRegularAtCenter B.F s u) : B.IsDominatedAt s (principalIdeal (μ ^ M)) u := by
  rw [principalIdeal_pow]
  exact ((C.see.ops B s _ _ hs.1 (isStable_principalIdeal_of_isCubeOneVariable Fm hc).1 (isStable_principalIdeal_of_isCubeOneVariable Fm hc).1 u hu).2.2.1 M hM).2 (isDominatedAt_principalIdeal C hs (isStable_principalIdeal_of_isCubeOneVariable Fm hc) hu hg)

theorem isDominatedAt_wallIdeal_of_isDominatedAt_pullbackIdeal (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {M : ℕ} (hM : 0 < M) {a b : IdealSheaf k A.K}
    (ha : A.IsStable a) (hb : A.IsStable b) {s : IdealSheaf k B.K} (hs : B.IsStable s) {u : B.Point} (hu : u ∈ B.F.tube B.space)
    (h1 : B.IsDominatedAt s (pullbackIdeal i A.space a) u) (h2 : B.IsDominatedAt s (pullbackIdeal i A.space b) u) :
    B.IsDominatedAt s (wallIdeal i A.space μ M a b) u ∧
      B.IsDominatedAt s (mulIdeal (pullbackIdeal i A.space a) (mulIdeal (pullbackIdeal i A.space b) (wallIdeal i A.space μ M a b))) u := by
  have qa := (isStable_pullbackIdeal Fm hc ha).1
  have qb := (isStable_pullbackIdeal Fm hc hb).1
  have qm := (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M).1
  have qw := (isStable_wallIdeal C Fm hc M ha hb).1
  have qmb := (isStable_mulIdeal C (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M) (isStable_pullbackIdeal Fm hc hb)).1
  have hg : IsLogRegularAtCenter B.F s u := (C.see.ops B s _ _ hs.1 qa qa u hu).2.2.2.2.1 h1
  have hm := isDominatedAt_principalIdeal_pow_of_isCubeOneVariable C Fm hc hM hs hu hg
  have hmb : B.IsDominatedAt s (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)) u := (C.see.ops B s _ _ hs.1 qm qb u hu).1.2 ⟨hm, h2⟩
  have hw : B.IsDominatedAt s (wallIdeal i A.space μ M a b) u := (C.see.ops B s _ _ hs.1 qmb qa u hu).2.1 hmb h1
  refine ⟨hw, (C.see.ops B s _ _ hs.1 qa (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc hb) (isStable_wallIdeal C Fm hc M ha hb)).1 u hu).1.2
    ⟨h1, (C.see.ops B s _ _ hs.1 qb qw u hu).1.2 ⟨h2, hw⟩⟩⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices

end WallIdealStability

section WallPrincipalIdeals

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem mulIdeal_eq_spanIn_mul {R : Subalgebra k K} {I J : IdealSheaf k K} {x y : K} (hI : I R = spanIn R {x}) (hJ : J R = spanIn R {y}) :
    mulIdeal I J R = spanIn R {x * y} := by
  have e := span_mulIdeal (le_refl R) I J
  rw [hI, hJ] at e
  have e2 : mulIdeal I J R = ((span R (mulIdeal I J R) : Submodule R K) : Set K) := by
    unfold mulIdeal spanIn
    rw [span_span]
  rw [e2, e]
  unfold spanIn
  rw [span_span, span_span, span_mul_span, Set.singleton_mul_singleton]

theorem powIdeal_eq_spanIn_pow {R : Subalgebra k K} {I : IdealSheaf k K} {g : K} (hI : I R = spanIn R {g}) (n : ℕ) :
    powIdeal I n R = spanIn R {g ^ n} := by
  unfold powIdeal
  rw [hI]
  unfold spanIn
  rw [span_span, span_pow, Set.singleton_pow]

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {f p : K} (e : spanIn R {f} = spanIn R {p}) (hf : f ≠ 0) (hp : p ≠ 0) :
    IsUnitIn R (p / f) := by
  have h1 : p ∈ spanIn R {f} := by
    rw [e]
    exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul p).symm⟩
  have h2 : f ∈ spanIn R {p} := by
    rw [← e]
    exact mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul f).symm⟩
  obtain ⟨r, hr, er⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨s, hs, es⟩ := mem_spanIn_singleton_iff.1 h2
  refine ⟨?_, div_ne_zero hp hf, ?_⟩
  · rw [er, mul_div_assoc, div_self hf, mul_one]
    exact hr
  · rw [inv_div, es, mul_div_assoc, div_self hp, mul_one]
    exact hs

theorem idealNorm_principalIdeal (L : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R₀ : Subalgebra k K} (h0 : R₀ ∈ W) {w : SeminormPoint k K}
    (hc : w.HasCenterOn R₀) {x : K} (hx : x ∈ R₀) : idealNorm W (principalIdeal x) w = w.v x := by
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal x) hW h0 hc (Set.finite_singleton x) (Set.singleton_nonempty x)
    (Set.singleton_subset_iff.2 hx) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}

theorem isOnWall_of_isPrincipalAt (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) {M : ℕ} {a b : IdealSheaf k A.K}
    (ha : A.IsStable a) (hb : A.IsStable b) {X : IdealSheaf k B.K} (hX : B.IsStable X) {u : B.Point} {w : A.Point} (hu : u ∈ B.F.tube B.space)
    (hr : IsRestriction i u w) (hwall : u.v μ ^ M * A.idealNorm b w = A.idealNorm a w) {R' : Subalgebra k B.K} (hc' : IsCenterOnBlowup B.F X u R')
    (pa : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space a)) R') (pb : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space b)) R')
    (pw : IsPrincipalAt (pullback B.space (wallIdeal i A.space μ M a b)) R') : IsOnWall i A.space μ M a b R' := by
  obtain ⟨R₀, h0, hd0⟩ := exists_dominates_of_mem_normalizedBlowup hc'.1
  have hl' : BirationalSubalgebras.IsLocalSubalgebra R' := L.valuation_point.cen_loc hc'.2
  have qa := (isStable_pullbackIdeal Fm hc ha).1
  have qb := (isStable_pullbackIdeal Fm hc hb).1
  have qm := (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M).1
  have qP := (isStable_mulIdeal C (isStable_principalIdeal_pow_of_isCubeOneVariable C Fm hc M) (isStable_pullbackIdeal Fm hc hb)).1
  obtain ⟨f, hfm, ef, -⟩ := C.cn.pr_mono hX.1 qa hc'.1 pa
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono hX.1 qb hc'.1 pb
  have ops := L.idls.pull_ops (I := principalIdeal (μ ^ M)) (J := pullbackIdeal i A.space b) B.F.var hl' ⟨R₀, h0, hd0⟩
  have eP : pullback B.space (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)) R' = spanIn R' {μ ^ M * g} := by
    rw [ops.1]
    exact mulIdeal_eq_spanIn_mul (pullback_principalIdeal h0 hd0 _) eg
  have hut : u ∈ B.F.tube {R'} := ⟨hu.1, hu.2.1, R', Set.mem_singleton _, hc'.2⟩
  obtain ⟨Rc, hRc, hcc⟩ := hu.2.2
  have hμ : μ ∈ Rc := (mem_monomials_of_isCubeOneVariable Fm hc Rc hRc).1
  have nP : B.idealNorm (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)) u = B.idealNorm (pullbackIdeal i A.space a) u := by
    show idealNorm B.space _ u = idealNorm B.space _ u
    rw [(L.valuation_point.norm_ops B.F.var qm.1 qb.1 ⟨Rc, hRc, hcc⟩).1, idealNorm_principalIdeal L B.F.var hRc hcc (pow_mem hμ M),
      toFun_pow u (hcc.1 hμ)]
    have e1 := idealNorm_pullbackIdeal Fm hc hu hr hb.1.1
    have e2 := idealNorm_pullbackIdeal Fm hc hu hr ha.1.1
    simp only [LocalizedFrame.idealNorm] at e1 e2
    rw [e1, e2, hwall]
  have pw' : IsPrincipalAt (pullback B.space (addIdeal (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)) (pullbackIdeal i A.space a))) R' := pw
  have pw'' : IsPrincipalAt (pullback B.space (addIdeal (pullbackIdeal i A.space a) (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)))) R' := by
    rw [addIdeal_comm]
    exact pw'
  have l1 := C.cn.level hX.1 qP qa hc'.1 pw' hut
  have l2 := C.cn.level hX.1 qa qP hc'.1 pw'' hut
  have eq : pullback B.space (pullbackIdeal i A.space a) R' = pullback B.space (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i A.space b)) R' :=
    Set.Subset.antisymm (l1.2 nP.ge) (l2.2 nP.le)
  rw [ef, eP] at eq
  have hμ0 : μ ≠ 0 := (mem_monomials_of_isCubeOneVariable Fm hc Rc hRc).2.1
  refine ⟨f, g, ?_, ?_, isUnitIn_div_of_spanIn_eq eq hfm.2.1 (mul_ne_zero (pow_ne_zero _ hμ0) hgm.2.1)⟩
  · rw [← (pullback_pullbackIdeal_of_isCube L hc h0 hl' hd0 a).1, ef]
  · rw [← (pullback_pullbackIdeal_of_isCube L hc h0 hl' hd0 b).1, eg]

theorem isOnWall_of_dominates (L : CommutativeAlgebraHypotheses k) (hc : IsCubeOneVariable A B i μ N) {M : ℕ} {a b : IdealSheaf k A.K} {R₀ R' R'' : Subalgebra k B.K}
    (h0 : R₀ ∈ B.space) (hl' : BirationalSubalgebras.IsLocalSubalgebra R') (hl'' : BirationalSubalgebras.IsLocalSubalgebra R'') (hd0 : Dominates R' R₀) (hd : Dominates R'' R')
    (ow : IsOnWall i A.space μ M a b R') : IsOnWall i A.space μ M a b R'' := by
  obtain ⟨f, g, ef, eg, hu⟩ := ow
  have tr : ∀ J : IdealSheaf k A.K, pullbackIdeal i A.space J R'' = spanIn R'' (pullbackIdeal i A.space J R') := fun J => by
    rw [← (pullback_pullbackIdeal_of_isCube L hc h0 hl'' (dominates_trans hd hd0) J).1, ← (pullback_pullbackIdeal_of_isCube L hc h0 hl' hd0 J).1]
    exact pullback_eq_spanIn_pullback_of_dominates L B.F.var h0 hl' hl'' hd0 hd _
  refine ⟨f, g, ?_, ?_, hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · rw [tr, ef, spanIn_spanIn_of_le hd.1]
  · rw [tr, eg, spanIn_spanIn_of_le hd.1]
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices

end WallPrincipalIdeals

end WallPrincipalIdeals

section WallPointCenters

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

abbrev wallProductIdeal (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) : IdealSheaf k B.K :=
  mulIdeal (pullbackIdeal i A.space a) (mulIdeal (pullbackIdeal i A.space b) (wallIdeal i A.space μ M a b))

structure MemberModels (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ X₁ X₂ X₃ : IdealSheaf k B.K)
    (d : ℕ) (r : IdealSheaf k A.K) : Prop where
  sa : A.IsStable a
  sb : A.IsStable b
  sΞ : B.IsStable Ξ
  s1 : B.IsStable X₁
  s2 : B.IsStable X₂
  s3 : B.IsStable X₃
  sr : A.IsStable r
  ref1 : IsLogRefinement B.F Ξ X₁
  step : ∀ u ∈ B.F.tube B.space, B.IsDominatedAt Ξ (wallProductIdeal A B i μ M a b) u → IsPrincipalAtCenter B.F X₁ (wallProductIdeal A B i μ M a b) u
  ref2 : IsLogRefinement B.F X₁ X₂
  up3 : ∀ R'' ∈ normalizedBlowup B.space X₃, ∃ R' ∈ normalizedBlowup B.space X₂, Dominates R'' R'
  tor : ∀ R' ∈ normalizedBlowup B.space X₂, IsOnWall i A.space μ M a b R' →
      integralClosureIdeal R' (pullback B.space X₃ R') = integralClosureIdeal R' (mulIdeal (powIdeal (pullback B.space X₂) d) (torificIdeal i μ M) R') ∧
      (IsLogRegular B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.space X₃, Dominates R'' R' → IsLogRegular B.boundaryIdeal R'' ∧ IsLogRegular A.boundaryIdeal (R''.comap i))
  quot : ∀ R' ∈ normalizedBlowup B.space X₃, IsOnWall i A.space μ M a b R' → R'.comap i ∈ normalizedBlowup A.space r ∧
      IsPrincipalAt (pullback A.space a) (R'.comap i) ∧ IsPrincipalAt (pullback A.space b) (R'.comap i) ∧
      R' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b))

structure WallPointCenters (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ X₁ X₂ X₃ : IdealSheaf k B.K)
    (r : IdealSheaf k A.K) (u : B.Point) (w : A.Point) (R₀ R₁ R' R'' : Subalgebra k B.K) : Prop where
  hu : u ∈ B.F.tube B.space
  hw : w ∈ A.F.tube A.space
  hr : IsRestriction i u w
  c0 : IsCenterOnBlowup B.F Ξ u R₀
  c1 : IsCenterOnBlowup B.F X₁ u R₁
  c2 : IsCenterOnBlowup B.F X₂ u R'
  c3 : IsCenterOnBlowup B.F X₃ u R''
  g0 : IsLogRegular B.boundaryIdeal R₀
  g1 : IsLogRegular B.boundaryIdeal R₁
  g2 : IsLogRegular B.boundaryIdeal R'
  g3 : IsLogRegular B.boundaryIdeal R''
  gq : IsLogRegular A.boundaryIdeal (R''.comap i)
  lb1 : IsLogBlowupPoint B.boundaryIdeal R₀ R₁
  lb2 : IsLogBlowupPoint B.boundaryIdeal R₁ R'
  d32 : Dominates R'' R'
  ow2 : IsOnWall i A.space μ M a b R'
  e1 : B.IsEquivalentAt Ξ X₁ u
  e2 : B.IsEquivalentAt X₁ X₂ u
  cr : IsCenterOnBlowup A.F r w (R''.comap i)
  pa : IsPrincipalAt (pullback A.space a) (R''.comap i)
  pb : IsPrincipalAt (pullback A.space b) (R''.comap i)
  nw : R'' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b))
  pΞ : IsPrincipalAt (pullback B.space Ξ) R''

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b r : IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d : ℕ}

theorem exists_wallPointCenters (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} (ws : IsWallSeen A B i μ M a b Ξ u w) :
    ∃ R₀ R₁ R' R'', WallPointCenters A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'' := by
  obtain ⟨⟨hu, hw, hr, hwall⟩, h1, h2⟩ := ws
  have qa := (isStable_pullbackIdeal Fm hc m.sa).1
  have qb := (isStable_pullbackIdeal Fm hc m.sb).1
  have qw := (isStable_wallIdeal C Fm hc M m.sa m.sb).1
  have qbw := (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc m.sb) (isStable_wallIdeal C Fm hc M m.sa m.sb)).1
  obtain ⟨-, hJ⟩ := isDominatedAt_wallIdeal_of_isDominatedAt_pullbackIdeal C Fm hc hM m.sa m.sb m.sΞ hu h1 h2
  obtain ⟨R₁, hc1, hp1⟩ := m.step u hu hJ
  have hg0 : IsLogRegularAtCenter B.F Ξ u := (C.see.ops B Ξ _ _ m.sΞ.1 qa qa u hu).2.2.2.2.1 h1
  obtain ⟨R₀, hc0, hgood0⟩ := hg0
  obtain ⟨hd10, hlb10⟩ := m.ref1 u hu R₀ R₁ hc0 hc1
  obtain ⟨hg1, he1, -⟩ := C.lb.good B.pp m.sΞ.1 m.s1.1 hu hc0 hc1 hgood0 (hlb10 hgood0)
  obtain ⟨R', hc2, hu2⟩ := C.cn.ex m.s2.1 hu
  obtain ⟨hd21, hlb21⟩ := m.ref2 u hu R₁ R' hc1 hc2
  obtain ⟨hg2, he2, -⟩ := C.lb.good B.pp m.s1.1 m.s2.1 hu hc1 hc2 hg1 (hlb21 hg1)
  have pr1 := (C.cn.pr_mul m.s1.1 qa qbw hc1.1).1 hp1
  have pr2 := (C.cn.pr_mul m.s1.1 qb qw hc1.1).1 pr1.2
  have up : ∀ {J' : IdealSheaf k B.K}, IsPrincipalAt (pullback B.space J') R₁ → IsPrincipalAt (pullback B.space J') R' :=
    fun h => C.cn.pr_up m.s1.1 m.s2.1 hc1.1 hc2.1 hd21 h
  have ow2 := isOnWall_of_isPrincipalAt L C Fm hc m.sa m.sb m.s2 hu hr hwall hc2 (up pr1.1) (up pr2.1) (up pr2.2)
  obtain ⟨R'', hc3, -⟩ := C.cn.ex m.s3.1 hu
  obtain ⟨R'₀, h'0, hd'⟩ := m.up3 R'' hc3.1
  obtain rfl : R'₀ = R' := hu2 R'₀ ⟨h'0, hasCenter_of_dominates hc3.2 hd'⟩
  obtain ⟨-, htor⟩ := m.tor R'₀ hc2.1 ow2
  obtain ⟨hg3, hgq⟩ := htor hg2 R'' hc3.1 hd'
  obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup hc2.1
  have ow3 := isOnWall_of_dominates L hc hb0 (L.valuation_point.cen_loc hc2.2) (L.valuation_point.cen_loc hc3.2) hdb hd' ow2
  obtain ⟨hq1, hq2, hq3, hq4⟩ := m.quot R'' hc3.1 ow3
  have pΞ0 : IsPrincipalAt (pullback B.space Ξ) R₀ := (L.normalizedBlowup.var B.F.var m.sΞ.1.1).2.2.1 R₀ hc0.1
  have pΞ : IsPrincipalAt (pullback B.space Ξ) R'' :=
    C.cn.pr_up m.s2.1 m.s3.1 hc2.1 hc3.1 hd'
      (C.cn.pr_up m.s1.1 m.s2.1 hc1.1 hc2.1 hd21 (C.cn.pr_up m.sΞ.1 m.s1.1 hc0.1 hc1.1 hd10 pΞ0))
  exact ⟨R₀, R₁, R'₀, R'', hu, hw, hr, hc0, hc1, hc2, hc3, hgood0, hg1, hg2, hg3, hgq, hlb10 hgood0, hlb21 hg1,
    hd', ow2, he1, he2, ⟨hq1, hasCenter_comap i hc3.2 hr⟩, hq2, hq3, hq4, pΞ⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices

end WallPointCenters

section TorificIdealMonomials

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b r : IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d : ℕ}

theorem weightIdeal_subset (R : Subalgebra k B.K) (l : ℕ) : weightIdeal i μ l R ⊆ R :=
  fun f hf => mem_of_mem_span_of_subset (Set.sep_subset _ _) f hf

theorem torificIdeal_subset (R : Subalgebra k B.K) : torificIdeal i μ M R ⊆ R := fun f hf =>
  mem_of_mem_span_of_subset (by rintro _ ⟨a, ha, rfl⟩; exact prod_mem fun l _ => weightIdeal_subset R _ (ha l)) f hf

theorem exists_span_torificIdeal_eq_span_monomials (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N)
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : WallPointCenters A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'')
    (hcond : u.v μ = 1 ∨ ∃ s, A.IsStable s ∧ Ξ = pullbackIdeal i A.space s ∧ IsLogRegularAtCenter A.F s w) :
    ∃ T₀ ⊆ monomials B.boundaryIdeal R', span R' (torificIdeal i μ M R') = span R' T₀ := by
  have h1m : (1 : B.K) ∈ monomials B.boundaryIdeal R' := one_mem_monomials (pullback_subset B.F B.F.idl R')
  rcases hcond with hv | ⟨s, hs, rfl, hgs⟩
  · obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup t.c2.1
    have hμ : μ ∈ R' := hdb.1 (mem_monomials_of_isCubeOneVariable Fm hc Rb hb0).1
    have hU : IsUnitIn R' μ := by
      by_contra hn
      have := ((t.c2.2.2 μ hμ).2).2 hn
      rw [hv] at this; exact lt_irrefl _ this
    set p : B.K := ∏ l : Fin M, μ ^ (l : ℕ)
    have hp : p ∈ torificIdeal i μ M R' :=
      subset_span ⟨fun l => μ ^ (l : ℕ), fun l => subset_span ⟨pow_mem hμ _, 1, by simp⟩, rfl⟩
    have hpi : p⁻¹ ∈ R' := by
      simp only [p, ← Finset.prod_inv_distrib, ← inv_pow]
      exact prod_mem fun l _ => pow_mem hU.2.2 _
    refine ⟨{1}, Set.singleton_subset_iff.2 h1m, le_antisymm ?_ ?_⟩
    · rw [span_le]; intro x hx
      exact mem_span_singleton.2 ⟨⟨x, torificIdeal_subset R' hx⟩, mul_one x⟩
    · rw [span_le, Set.singleton_subset_iff]
      have : (⟨p⁻¹, hpi⟩ : R') • p ∈ span R' (torificIdeal i μ M R') := smul_mem _ _ (subset_span hp)
      have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ hU.2.1
      have e : (⟨p⁻¹, hpi⟩ : R') • p = 1 := inv_mul_cancel₀ hp0
      rw [e] at this; exact this
  · have lbt : IsLogBlowupPoint B.boundaryIdeal R₀ R' := C.lb.trans B.pp m.sΞ.1 t.c0.1 t.g0 t.lb1 t.lb2
    have hmono := Fm.torMono A B i μ N hc s hs.1 u t.hu w t.hr hgs R₀ R' t.c0 lbt
    let T₀ : Set B.K := {x | ∃ q : Fin M → B.K, (∀ l ∈ (Finset.univ : Finset (Fin M)),
      q l ∈ weightIdeal i μ (l : ℕ) R' ∩ monomials B.boundaryIdeal R') ∧ x = ∏ l ∈ Finset.univ, q l}
    refine ⟨T₀, ?_, le_antisymm ?_ ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact prod_mem_monomials h1m _ _ fun l hl => (hq l hl).2
    · rw [span_le]; intro x hx
      have hG : {f | ∃ q : Fin M → B.K, (∀ l : Fin M, q l ∈ weightIdeal i μ (l : ℕ) R') ∧ f = ∏ l, q l} ⊆
          (span R' T₀ : Set B.K) := by
        rintro _ ⟨q, hq, rfl⟩
        exact prod_mem_spanIn_prod Finset.univ q (fun l : Fin M => weightIdeal i μ (l : ℕ) R' ∩ monomials B.boundaryIdeal R')
          (fun l _ => (hmono l) ▸ hq l)
      exact span_le.2 hG hx
    · rw [span_le]; rintro _ ⟨q, hq, rfl⟩
      exact subset_span (subset_span ⟨q, fun l => (hq l (Finset.mem_univ _)).1, rfl⟩)

theorem isLogBlowupPoint_of_wallPointCenters (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N)
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : WallPointCenters A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'')
    (hcond : u.v μ = 1 ∨ ∃ s, A.IsStable s ∧ Ξ = pullbackIdeal i A.space s ∧ IsLogRegularAtCenter A.F s w) : IsLogBlowupPoint B.boundaryIdeal R' R'' := by
  obtain ⟨T₀, hT₀, eT⟩ := exists_span_torificIdeal_eq_span_monomials L C Fm hc m t hcond
  obtain ⟨hicl, -⟩ := m.tor R' t.c2.1 t.ow2
  have pX2 : IsPrincipalAt (pullback B.space X₂) R' := (L.normalizedBlowup.var B.F.var m.s2.1.1).2.2.1 R' t.c2.1
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono m.s2.1 m.s2.1 t.c2.1 pX2
  have h1m : (1 : B.K) ∈ monomials B.boundaryIdeal R' := one_mem_monomials (pullback_subset B.F B.F.idl R')
  have eQ : span R' (mulIdeal (powIdeal (pullback B.space X₂) d) (torificIdeal i μ M) R') = span R' (({g ^ d} : Set B.K) * T₀) := by
    rw [span_mulIdeal le_rfl, powIdeal_eq_spanIn_pow eg d, eT]
    unfold spanIn; rw [span_span, span_mul_span]
  have hic : integralClosureIdeal R' (pullback B.space X₃ R') = integralClosureIdeal R' (({g ^ d} : Set B.K) * T₀) := by
    rw [hicl, ← integralClosureIdeal_spanIn L (mulIdeal (powIdeal (pullback B.space X₂) d) (torificIdeal i μ M) R'), ← integralClosureIdeal_spanIn L (({g ^ d} : Set B.K) * T₀)]
    unfold spanIn; rw [eQ]
  have hTm : ({g ^ d} : Set B.K) * T₀ ⊆ monomials B.boundaryIdeal R' := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hx]
    exact mul_mem_monomials (pow_mem_monomials h1m hgm d) (hT₀ hy)
  exact C.lb.mono m.s2.1 m.s3.1 t.hu t.c2 t.c3 t.d32 hTm hic

theorem isSlice_of_memberModels (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) : IsSlice A B i μ M a b Ξ r := by
  refine ⟨m.sr, fun u w ws => ?_⟩
  obtain ⟨R₀, R₁, R', R'', t⟩ := exists_wallPointCenters L C Fm hc hM m ws
  have gdr : IsLogRegularAtCenter A.F r w := ⟨_, t.cr, t.gq⟩
  have sa : A.IsDominatedAt r a w := C.cn.pr_see A.pp m.sr.1 m.sa.1 t.hw gdr ⟨_, t.cr, t.pa⟩
  have sb : A.IsDominatedAt r b w := C.cn.pr_see A.pp m.sr.1 m.sb.1 t.hw gdr ⟨_, t.cr, t.pb⟩
  have sr' := isStable_pullbackIdeal Fm hc m.sr
  have sW := isStable_wallIdeal C Fm hc M m.sa m.sb
  have sY := isStable_mulIdeal C sr' sW
  have gdY : IsLogRegularAtCenter B.F (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b)) u := ⟨R'', ⟨t.nw, t.c3.2⟩, t.g3⟩
  have seeYΞ := C.cn.pr_see B.pp sY.1 m.sΞ.1 t.hu gdY ⟨R'', ⟨t.nw, t.c3.2⟩, t.pΞ⟩
  have gdpr : IsLogRegularAtCenter B.F (pullbackIdeal i A.space r) u := (Fm.cubeGood A B i Unit _ _ hc r m.sr.1 u t.hu w t.hr gdr).1
  have upa := (C.see.up A B i Unit _ _ hc r a m.sr.1 m.sa.1 u t.hu w t.hr gdr).2 sa
  have upb := (C.see.up A B i Unit _ _ hc r b m.sr.1 m.sb.1 u t.hu w t.hr gdr).2 sb
  have hw' := isDominatedAt_wallIdeal_of_isDominatedAt_pullbackIdeal C Fm hc hM m.sa m.sb sr' t.hu upa upb
  have srr := ((C.see.ops B _ _ _ sr'.1 sr'.1 sr'.1 u t.hu).2.2.2.2.2 gdpr).1
  have sY' := (C.see.ops B _ _ _ sr'.1 sr'.1 sW.1 u t.hu).1.2 ⟨srr, hw'.1⟩
  refine ⟨sa, sb, C.see.trans B _ _ _ sr' sY m.sΞ u t.hu sY' seeYΞ, fun hcond => ?_⟩
  have lb := isLogBlowupPoint_of_wallPointCenters L C Fm hc m t hcond
  obtain ⟨-, he3, -⟩ := C.lb.good B.pp m.s2.1 m.s3.1 t.hu t.c2 t.c3 t.g2 lb
  have pY := (L.normalizedBlowup.var B.F.var sY.1.1).2.2.1 R'' t.nw
  have pr := ((C.cn.pr_mul m.s3.1 sr'.1 sW.1 t.c3.1).1 pY).1
  have s3r := C.cn.pr_see B.pp m.s3.1 sr'.1 t.hu ⟨R'', t.c3, t.g3⟩ ⟨R'', t.c3, pr⟩
  exact C.see.trans B _ _ _ m.sΞ m.s1 sr' u t.hu t.e1.1 (C.see.trans B _ _ _ m.s1 m.s2 sr' u t.hu t.e2.1
    (C.see.trans B _ _ _ m.s2 m.s3 sr' u t.hu he3.1 s3r))
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices

end TorificIdealMonomials

section TorificIdealPullback

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}

theorem isNormal_and_isLocal_of_mem_normalizedBlowup (L : CommutativeAlgebraHypotheses k) {F : LocalizedFrame k} {J : IdealSheaf k F.K} (hJ : IsCoherentIdeal F.space J) {R : Subalgebra k F.K} (hR : R ∈ normalizedBlowup F.space J) :
    BirationalSubalgebras.IsNormal R ∧ BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A', hA, hs, -⟩ := L.var.pt (L.normalizedBlowup.var F.F.var hJ).1 hR
  obtain ⟨h1, h2, -⟩ := L.base.pt ⟨A', hA, hs⟩
  exact ⟨h2, h1⟩

theorem isPrincipalAt_pullback_iff_torificIdeal (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {a b r : IdealSheaf k A.K} {Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d : ℕ}
    (m : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r) {u : B.Point} {w : A.Point} {R₀ R₁ R' R'' : Subalgebra k B.K}
    (t : WallPointCenters A B i μ M a b Ξ X₁ X₂ X₃ r u w R₀ R₁ R' R'') {S : Subalgebra k B.K} (hN : BirationalSubalgebras.IsNormal S)
    (hL : BirationalSubalgebras.IsLocalSubalgebra S) (hd : Dominates S R') :
    IsPrincipalAt (pullback B.space X₃) S ↔ ∃ n, spanIn S (torificIdeal i μ M R') = spanIn S {n} := by
  obtain ⟨hicl, -⟩ := m.tor R' t.c2.1 t.ow2
  have pX2 : IsPrincipalAt (pullback B.space X₂) R' := (L.normalizedBlowup.var B.F.var m.s2.1.1).2.2.1 R' t.c2.1
  obtain ⟨g, hgm, eg, -⟩ := C.cn.pr_mono m.s2.1 m.s2.1 t.c2.1 pX2
  obtain ⟨Rb, hb0, hdb⟩ := exists_dominates_of_mem_normalizedBlowup t.c2.1
  have eS : pullback B.space X₃ S = spanIn S (pullback B.space X₃ R') :=
    pullback_eq_spanIn_pullback_of_dominates L B.F.var hb0 (L.valuation_point.cen_loc t.c2.2) hL hdb hd X₃
  have hPQ : integralClosureIdeal S (pullback B.space X₃ R') = integralClosureIdeal S ((span S {g ^ d} * span S (torificIdeal i μ M R') : Submodule S B.K) : Set B.K) := by
    rw [integralClosureIdeal_eq_of_le L hd.1 hicl, ← integralClosureIdeal_spanIn L (mulIdeal (powIdeal (pullback B.space X₂) d) (torificIdeal i μ M) R')]
    unfold spanIn
    rw [span_mulIdeal hd.1, powIdeal_eq_spanIn_pow eg d]
    unfold spanIn; rw [span_span_of_le hd.1]
  have e := exists_spanIn_eq_singleton_iff_of_pow_mul L hN hL hgm.2.1 d hPQ
  unfold IsPrincipalAt; rw [eS]; exact e

theorem isEquivalentAt_of_memberModels (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M)
    {a₀ b₀ r₀ a b r : IdealSheaf k A.K} {Ξ₀ Y₁ Y₂ Y₃ Ξ X₁ X₂ X₃ : IdealSheaf k B.K} {d₀ d : ℕ}
    (m0 : MemberModels A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀) (ml : MemberModels A B i μ M a b Ξ X₁ X₂ X₃ d r)
    (hMaxContactCover : ∀ u ∈ B.F.tube B.space, B.IsEquivalentAt X₁ Y₁ u → ∃ R, IsCenterOnBlowup B.F X₂ u R ∧ IsCenterOnBlowup B.F Y₂ u R) {u : B.Point} {w : A.Point}
    (ws0 : IsWallSeen A B i μ M a₀ b₀ Ξ₀ u w) (wsl : IsWallSeen A B i μ M a b Ξ u w) (he : B.IsEquivalentAt Ξ Ξ₀ u) :
    A.IsEquivalentAt r r₀ w := by
  obtain ⟨R₀0, R₁0, R'0, R''0, t0⟩ := exists_wallPointCenters L C Fm hc hM m0 ws0
  obtain ⟨R₀l, R₁l, R'l, R''l, tl⟩ := exists_wallPointCenters L C Fm hc hM ml wsl
  have hu := tl.hu
  have e1 : B.IsEquivalentAt X₁ Y₁ u :=
    ⟨C.see.trans B _ _ _ ml.s1 ml.sΞ m0.s1 u hu tl.e1.2 (C.see.trans B _ _ _ ml.sΞ m0.sΞ m0.s1 u hu he.1 t0.e1.1),
     C.see.trans B _ _ _ m0.s1 m0.sΞ ml.s1 u hu t0.e1.2 (C.see.trans B _ _ _ m0.sΞ ml.sΞ ml.s1 u hu he.2 tl.e1.1)⟩
  obtain ⟨R, hRl, hR0⟩ := hMaxContactCover u hu e1
  obtain rfl : R = R'l := (C.cn.ex ml.s2.1 hu).unique hRl tl.c2
  obtain rfl : R = R'0 := (C.cn.ex m0.s2.1 hu).unique hR0 t0.c2
  obtain ⟨nl, ll⟩ := isNormal_and_isLocal_of_mem_normalizedBlowup L ml.s3.1.1 tl.c3.1
  obtain ⟨n0, l0⟩ := isNormal_and_isLocal_of_mem_normalizedBlowup L m0.s3.1.1 t0.c3.1
  have pl : IsPrincipalAt (pullback B.space X₃) R''l := (L.normalizedBlowup.var B.F.var ml.s3.1.1).2.2.1 _ tl.c3.1
  have p0 : IsPrincipalAt (pullback B.space Y₃) R''0 := (L.normalizedBlowup.var B.F.var m0.s3.1.1).2.2.1 _ t0.c3.1
  have q0l : IsPrincipalAt (pullback B.space Y₃) R''l :=
    (isPrincipalAt_pullback_iff_torificIdeal L C m0 t0 nl ll tl.d32).2 ((isPrincipalAt_pullback_iff_torificIdeal L C ml tl nl ll tl.d32).1 pl)
  have ql0 : IsPrincipalAt (pullback B.space X₃) R''0 :=
    (isPrincipalAt_pullback_iff_torificIdeal L C ml tl n0 l0 t0.d32).2 ((isPrincipalAt_pullback_iff_torificIdeal L C m0 t0 n0 l0 t0.d32).1 p0)
  have d1 := (C.cn.dom m0.s3.1 ml.s3.1 hu t0.c3 tl.c3).2 q0l
  have d2 := (C.cn.dom ml.s3.1 m0.s3.1 hu tl.c3 t0.c3).2 ql0
  obtain rfl : R''l = R''0 := dominates_antisymm d1 d2
  have pr0 : IsPrincipalAt (pullback A.space r₀) (R''l.comap i) := (L.normalizedBlowup.var A.F.var m0.sr.1.1).2.2.1 _ t0.cr.1
  have prl : IsPrincipalAt (pullback A.space r) (R''l.comap i) := (L.normalizedBlowup.var A.F.var ml.sr.1.1).2.2.1 _ tl.cr.1
  exact ⟨C.cn.pr_see A.pp ml.sr.1 m0.sr.1 tl.hw ⟨_, tl.cr, tl.gq⟩ ⟨_, tl.cr, pr0⟩,
    C.cn.pr_see A.pp m0.sr.1 ml.sr.1 tl.hw ⟨_, t0.cr, t0.gq⟩ ⟨_, t0.cr, prl⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices

end TorificIdealPullback

section SimultaneousSlices

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsSimultaneousSlices_of_orderCalculus (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) : ExistsSimultaneousSlices k := by
  intro A B i μ N M n a₀ b₀ Ξ₀ a b Ξ hc hM ha₀ hb₀ hΞ₀ hst
  have step : ∀ (a' b' : IdealSheaf k A.K) (Ξ' : IdealSheaf k B.K), A.IsStable a' → A.IsStable b' → B.IsStable Ξ' → ∃ X₁, B.IsStable X₁ ∧
      IsLogRefinement B.F Ξ' X₁ ∧ ∀ u ∈ B.F.tube B.space, B.IsDominatedAt Ξ' (wallProductIdeal A B i μ M a' b') u → IsPrincipalAtCenter B.F X₁ (wallProductIdeal A B i μ M a' b') u :=
    fun a' b' Ξ' ha hb hΞ => C.see.step B Ξ' _ hΞ
      (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc ha) (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc hb) (isStable_wallIdeal C Fm hc M ha hb)))
  have tq : ∀ (a' b' : IdealSheaf k A.K) (X : IdealSheaf k B.K), A.IsStable a' → A.IsStable b' → B.IsStable X → ∃ (X₃ : IdealSheaf k B.K) (d : ℕ)
      (r : IdealSheaf k A.K), B.IsStable X₃ ∧ A.IsStable r ∧ (∀ R'' ∈ normalizedBlowup B.space X₃, ∃ R' ∈ normalizedBlowup B.space X, Dominates R'' R') ∧
      (∀ R' ∈ normalizedBlowup B.space X, IsOnWall i A.space μ M a' b' R' →
        integralClosureIdeal R' (pullback B.space X₃ R') = integralClosureIdeal R' (mulIdeal (powIdeal (pullback B.space X) d) (torificIdeal i μ M) R') ∧
        (IsLogRegular B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.space X₃, Dominates R'' R' → IsLogRegular B.boundaryIdeal R'' ∧ IsLogRegular A.boundaryIdeal (R''.comap i))) ∧
      ∀ R' ∈ normalizedBlowup B.space X₃, IsOnWall i A.space μ M a' b' R' → R'.comap i ∈ normalizedBlowup A.space r ∧
        IsPrincipalAt (pullback A.space a') (R'.comap i) ∧ IsPrincipalAt (pullback A.space b') (R'.comap i) ∧
        R' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a' b')) := by
    intro a' b' X ha hb hX
    obtain ⟨X₃, d, -, hs3, hup, htor⟩ := Fm.torify A B i μ N M a' b' X hc hM ha hb hX
    obtain ⟨r, hr, hq⟩ := Fm.quot A B i μ N M a' b' X₃ hc hM ha hb hs3
    exact ⟨X₃, d, r, hs3, hr, hup, htor, hq⟩
  obtain ⟨Y₁, s1₀, rf1₀, st1₀⟩ := step a₀ b₀ Ξ₀ ha₀ hb₀ hΞ₀
  choose X₁ s1 rf1 st1 using fun l => step (a l) (b l) (Ξ l) (hst l).1 (hst l).2.1 (hst l).2.2
  obtain ⟨Y₂, X₂, s2₀, rf2₀, h2⟩ := C.see.characterDegree B n Y₁ X₁ s1₀ s1
  obtain ⟨Y₃, d₀, r₀, s3₀, sr₀, up₀, tor₀, q₀⟩ := tq a₀ b₀ Y₂ ha₀ hb₀ s2₀
  choose X₃ d r s3 sr up tor q using fun l => tq (a l) (b l) (X₂ l) (hst l).1 (hst l).2.1 (h2 l).1
  have m0 : MemberModels A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀ :=
    ⟨ha₀, hb₀, hΞ₀, s1₀, s2₀, s3₀, sr₀, rf1₀, st1₀, rf2₀, up₀, tor₀, q₀⟩
  have ml : ∀ l, MemberModels A B i μ M (a l) (b l) (Ξ l) (X₁ l) (X₂ l) (X₃ l) (d l) (r l) := fun l =>
    ⟨(hst l).1, (hst l).2.1, (hst l).2.2, s1 l, (h2 l).1, s3 l, sr l, rf1 l, st1 l, (h2 l).2.1, up l, tor l, q l⟩
  refine ⟨r₀, r, isSlice_of_memberModels L C Fm hc hM m0, fun l => ⟨isSlice_of_memberModels L C Fm hc hM (ml l), fun u w ws0 wsl he =>
    isEquivalentAt_of_memberModels L C Fm hc hM m0 (ml l) (fun u hu e => (h2 l).2.2 u hu e) ws0 wsl he⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end SimultaneousSlices
