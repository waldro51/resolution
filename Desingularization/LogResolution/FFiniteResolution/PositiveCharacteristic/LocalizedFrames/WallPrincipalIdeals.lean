module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsIntegralClosure

@[expose] public section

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
