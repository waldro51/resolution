module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions

@[expose] public section

section CubeReindex

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem monomialCube_reindex {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι ι' : Type}
    (i : K →ₐ[k] K') (V : BirationalSpace k K) (π : IdealSheaf k K) (v : ι → K') (N : ι → ℕ) (e : ι' ≃ ι) :
    monomialCube i V π (fun a => v (e a)) (fun a => N (e a)) = monomialCube i V π v N := by
  have hr : Set.range (fun a => v (e a)) = Set.range v := e.surjective.range_comp v
  have hu : ∀ R : Subalgebra k K, (⋃ a, (fun f => i f / v (e a)) '' powIdeal π (N (e a)) R) =
      ⋃ a, (fun f => i f / v a) '' powIdeal π (N a) R := fun R =>
    e.surjective.iUnion_comp (fun a => (fun f => i f / v a) '' powIdeal π (N a) R)
  unfold monomialCube
  simp only [hr, hu]

theorem isCube_reindex {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {v : ι → B.K} {N : ι → ℕ} (h : IsCube A B i v N) (e : ι' ≃ ι) (v' : ι' → B.K) (N' : ι' → ℕ)
    (hv : ∀ a, v' a = v (e a)) (hN : ∀ a, N' a = N (e a)) : IsCube A B i v' N' := by
  have hv' : v' = v ∘ e := funext hv
  have hN' : N' = N ∘ e := funext hN
  subst hv' hN'
  refine ⟨fun a => h.pos (e a), h.indep.comp e e.injective, ?_, ?_, h.π_eq, ?_, ?_⟩
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]; exact h.gen
  · rw [h.X_eq]; exact (monomialCube_reindex i A.F.X A.F.π v N e).symm
  · obtain ⟨σ, hσ⟩ := h.wt
    refine ⟨σ.trans (Equiv.sumCongr (Equiv.refl _) e.symm), fun l e' f hf => ?_⟩
    have hp : (∏ a, (v ∘ e) a ^ e' a) = ∏ a, v a ^ (e' (e.symm a)) := by
      rw [← e.prod_comp (fun a => v a ^ e' (e.symm a))]
      simp
    rw [hp]
    convert hσ l (fun a => e' (e.symm a)) f hf using 2
    funext b
    simp only [Equiv.trans_apply]
    rcases σ b with x | x <;> simp
  · have hl := h.lifts
    unfold LiftsFamilies at hl ⊢
    refine hl.imp fun m m' hmm R' hR' => ⟨fun p' hp' => ?_, fun p hp => ?_⟩
    · obtain ⟨p, hp, hi⟩ := (hmm R' hR').1 p' hp'
      exact ⟨p, hp, hi.1, fun a => hi.2 (e a)⟩
    · obtain ⟨p', hp', hi⟩ := (hmm R' hR').2 p hp
      exact ⟨p', hp', hi.1, fun a => hi.2 (e a)⟩

theorem isCube_inclusion_of_relabel (Y : CubeSystem k) {S T : Finset CubeVariables.Variable} (h : S ⊆ T) {ι' : Type} [Fintype ι'] (f : ι' → CubeVariables.Variable)
    (hfT : ∀ x, f x ∈ T) (hfS : ∀ x, f x ∉ S) (hinj : Function.Injective f)
    (hsurj : ∀ y ∈ T, y ∉ S → ∃ x, f x = y) (v' : ι' → (Y.A T).K) (N' : ι' → ℕ)
    (hv : ∀ x, v' x = Y.μ (f x) (hfT x)) (hN : ∀ x, N' x = variableExponent (f x)) : IsCube (Y.A S) (Y.A T) (Y.i h) v' N' := by
  let g : ι' → ↥(T \ S) := fun x => ⟨f x, Finset.mem_sdiff.2 ⟨hfT x, hfS x⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y.1 (Finset.mem_sdiff.1 y.2).1 (Finset.mem_sdiff.1 y.2).2
    exact ⟨x, Subtype.ext hx⟩
  exact isCube_reindex (Y.cube h) (Equiv.ofBijective g hg) v' N' (fun x => hv x) (fun x => hN x)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables

end CubeReindex

section CubeInclusion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) : IsOpenIn F.X F.X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := F.var
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hch A hA, hRA, fun x hx => ?_⟩
  rw [hX]
  exact Set.mem_biUnion hA hx

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  have hR : R = R' := h.1.trans h'.1.symm
  have hv : v = v' := funext fun f => (h.2 f).trans (h'.2 f).symm
  subst hR hv
  rfl

theorem exists_isGaussPoint (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (A : LocalizedFrame k) (w : A.Point) (hw : w ∈ A.F.tube A.space) :
    ∃ η, A.c.IsGaussPoint w η :=
  (hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c (hL.localResolutionHypotheses.sm A.K A.j A.F) (isOpenIn_self A.F) A.F.inv w hw).1.exists

theorem isGaussPoint_mem_normalizedTube_and_levelSet (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFC : BallAppending.FamilyHypotheses k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) (A : LocalizedFrame k)
    (w : A.Point) (hw : w ∈ A.F.normalizedTube) (η : A.Point) (hη : A.c.IsGaussPoint w η) :
    η ∈ A.F.normalizedTube ∧ IsGaussPoint A η ∧ η ∈ A.levelSet w ∧ ∀ w' ∈ A.levelSet w, A.c.IsGaussPoint w' η := by
  have hm : A.F.IsNormalizedBlowup A.F.X := hL.localResolutionHypotheses.sm A.K A.j A.F
  have hop := isOpenIn_self A.F
  have t27 := (hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w hw.1).2 η hη
  have hηL : η ∈ A.F.normalizedTube := ⟨t27.1, t27.2.1.trans hw.2⟩
  have ginv := (hFC.gaussPointProperties.inv A.c hm hop A.F.inv w hw.1 η hη).2.1
  have t28 := (hGaussPointSeparation A.K A.j A.F A.F.X A.F.X A.c hm hop A.F.inv w ⟨hw, hw.1⟩ η hη).1
  refine ⟨hηL, ⟨t27.1, ginv⟩, ⟨hηL, fun J hJ => (t28 η ⟨hηL, t27.1⟩).1 ginv J hJ⟩, fun w' hw' => ?_⟩
  exact (t28 w' ⟨hw'.1, hw'.1.1⟩).2 hw'.2

theorem exists_eq_inl_of_mem_cubeVariables (i : ℕ) (x : CubeVariables.Variable) (hx : x ∈ CubeVariables.cubeVariables i) : ∃ l, x = Sum.inl l := by
  induction i with
  | zero => simp [CubeVariables.cubeVariables] at hx
  | succ i ih =>
    simp only [CubeVariables.cubeVariables, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨i, rfl⟩
    · exact ih hx

theorem isCube_inclusion_empty_cubeVariables (Y : CubeSystem k) (i : ℕ) : IsCube (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.i (Finset.empty_subset _))
    (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) (fun _ => 1) :=
  isCube_inclusion_of_relabel Y (Finset.empty_subset _) Subtype.val (fun b => b.2) (fun b => Finset.notMem_empty _)
    Subtype.val_injective (fun y hy _ => ⟨⟨y, hy⟩, rfl⟩) _ _ (fun _ => rfl)
    (fun b => by obtain ⟨l, hl⟩ := exists_eq_inl_of_mem_cubeVariables i b.1 b.2; rw [hl]; rfl)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables

end CubeInclusion

section ExtraVariables

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem localHypotheses_of_isDominatedAt_near (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hG : GaussPointsOfCubes k)
    (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) (Y : CubeSystem k) (i : ℕ) (w : (Y.A ∅).Point)
    (Ξ : IdealSheaf k (Y.A (CubeVariables.cubeVariables i)).K) (J₀ : IdealSheaf k (Y.A ∅).K) (Q : Set (↥(CubeVariables.cubeVariables i) → ℝ))
    (hw : w ∈ (Y.A ∅).F.normalizedTube) (hΞ : (Y.A _).IsStable Ξ) (hJ : (Y.A _).IsStable J₀) (hQc : IsCompact Q) (hQn : Q.Nonempty)
    (hQr : ∀ r ∈ Q, ∀ v, -1 < r v ∧ r v < 0)
    (hyp : ∀ z : (Y.A (CubeVariables.cubeVariables i)).Point, Y.LiesOverClass w z → (fun v : ↥(CubeVariables.cubeVariables i) => Y.logCoord v.1 v.2 z) ∈ Q →
      IsEventuallyOnNormalizedTube (Y.A _).F ((Y.A _).IsDominatedAt Ξ (Y.A _).oneIdeal) z)
    (η : (Y.A ∅).Point) (hη : (Y.A ∅).c.IsGaussPoint w η) (hA : (Y.A ∅).IsAdmissible) :
    LocalHypotheses (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.i (Finset.empty_subset _)) (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(CubeVariables.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
  have E := isGaussPoint_mem_normalizedTube_and_levelSet hL hFC hGaussPointExistsUnique hGaussPointSeparation _ w hw η hη
  refine ⟨isCube_inclusion_empty_cubeVariables Y i, E.1, E.2.1, hΞ, hJ, ?_, hQn.image _, ?_, ?_, hA w hw.1 η hη⟩
  · exact hQc.image (continuous_pi fun b => Real.continuous_exp.comp (continuous_apply b))
  · rintro r ⟨q, hq, rfl⟩ b
    exact ⟨Real.exp_lt_exp.2 (hQr q hq b).1, Real.exp_lt_one_iff.2 (hQr q hq b).2⟩
  · rintro r ⟨q, hq, rfl⟩ ζ hζ
    have hnm : (Y.A ∅).idealNorm (Y.A ∅).F.π η = Real.exp (-1) := E.1.2
    have hζt := ((hG _ _ _ _ _ _ (isCube_inclusion_empty_cubeVariables Y i)).2 η ζ _ E.1.1 (fun b => ⟨by
      simp only [pow_one, hnm]; exact (Real.exp_lt_exp.2 (hQr q hq b).1).le,
      (Real.exp_lt_one_iff.2 (hQr q hq b).2).le⟩) hζ).1
    obtain ⟨w₂, -, hr₂, hnm₂, -⟩ := (hFL.cubeProperties _ _ _ _ _ _ (isCube_inclusion_empty_cubeVariables Y i)).2.2.2.2.2.2.1 ζ hζt
    obtain rfl := isRestriction_unique hr₂ hζ.1
    have hζL : ζ ∈ (Y.A (CubeVariables.cubeVariables i)).F.normalizedTube := ⟨hζt, hnm₂.trans hnm⟩
    have hover : Y.LiesOverClass w ζ := ⟨hζL, w₂, E.2.2.1, hζ.1⟩
    have hlq : (fun v : ↥(CubeVariables.cubeVariables i) => Y.logCoord v.1 v.2 ζ) = q := funext fun b => by
      show Real.log (ζ.v (Y.μ b.1 b.2)) = q b
      rw [hζ.2.2.1 b]
      exact Real.log_exp _
    obtain ⟨N, -, hN, hP⟩ := hyp ζ hover (hlq ▸ hq)
    have hsee := hP ζ ⟨hN, hζL⟩
    have hst := hC.see.st (Y.A (CubeVariables.cubeVariables i))
    exact ((hC.see.ops _ Ξ _ _ hΞ.1 hst.1.1 hst.1.1 ζ hζt).2.2.2.1).1 hsee

noncomputable def extraVar {υ : Type} [Fintype υ] (N : υ → ℕ) (a : υ) : CubeVariables.Variable :=
  Sum.inr (((Fintype.equivFin υ a : Fin _) : ℕ), N a - 1)
noncomputable def extraVars {υ : Type} [Fintype υ] (N : υ → ℕ) : Finset CubeVariables.Variable :=
  Finset.univ.image (extraVar N)

theorem extraVar_mem_extraVars {υ : Type} [Fintype υ] (N : υ → ℕ) (a : υ) : extraVar N a ∈ extraVars N :=
  Finset.mem_image_of_mem _ (Finset.mem_univ a)
theorem extraVar_injective {υ : Type} [Fintype υ] (N : υ → ℕ) : Function.Injective (extraVar N) := by
  intro a b h
  simp only [extraVar, Sum.inr.injEq, Prod.mk.injEq] at h
  exact (Fintype.equivFin υ).injective (Fin.ext h.1)
theorem exists_extraVar_eq_of_mem_extraVars {υ : Type} [Fintype υ] (N : υ → ℕ) (x : CubeVariables.Variable) (hx : x ∈ extraVars N) : ∃ a, extraVar N a = x := by
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
  exact ⟨a, ha⟩
theorem extraVar_notMem_cubeVariables {υ : Type} [Fintype υ] (N : υ → ℕ) (i : ℕ) (a : υ) : extraVar N a ∉ CubeVariables.cubeVariables i := by
  intro h
  obtain ⟨l, hl⟩ := exists_eq_inl_of_mem_cubeVariables i _ h
  simp [extraVar] at hl
theorem notMem_extraVars_of_mem_cubeVariables {υ : Type} [Fintype υ] (N : υ → ℕ) (i : ℕ) (x : CubeVariables.Variable) (hx : x ∈ CubeVariables.cubeVariables i) :
    x ∉ extraVars N := by
  intro h
  obtain ⟨a, rfl⟩ := exists_extraVar_eq_of_mem_extraVars N x h
  exact extraVar_notMem_cubeVariables N i a hx
theorem variableExponent_extraVar {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) (a : υ) : variableExponent (extraVar N a) = N a := by
  simp only [extraVar, variableExponent]
  exact Nat.sub_add_cancel (hN a)
theorem variableExponent_eq_one_of_mem_cubeVariables (i : ℕ) (x : CubeVariables.Variable) (hx : x ∈ CubeVariables.cubeVariables i) : variableExponent x = 1 := by
  obtain ⟨l, rfl⟩ := exists_eq_inl_of_mem_cubeVariables i x hx
  rfl

theorem inclusion_comp_inclusion (Y : CubeSystem k) {R S T : Finset CubeVariables.Variable} (h : R ⊆ S) (h' : S ⊆ T) (h'' : R ⊆ T) :
    (Y.i h').comp (Y.i h) = Y.i h'' :=
  AlgHom.ext fun f => Y.i_i h h' f

theorem cubeSquare_cubeVariables_extraVars (Y : CubeSystem k) (i : ℕ) {υ : Type} [Fintype υ] (N : υ → ℕ) (hN : ∀ a, 0 < N a) :
    CubeSquare (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.A (extraVars N)) (Y.A (CubeVariables.cubeVariables i ∪ extraVars N)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) (Y.i (Finset.empty_subset _)) (fun a => Y.μ (extraVar N a) (extraVar_mem_extraVars N a)) N
      (Y.i Finset.subset_union_left) (Y.i Finset.subset_union_right) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isCube_inclusion_of_relabel Y (Finset.empty_subset _) (extraVar N) (extraVar_mem_extraVars N) (fun a => Finset.notMem_empty _) (extraVar_injective N)
      (fun y hy _ => exists_extraVar_eq_of_mem_extraVars N y hy) _ _ (fun _ => rfl) (fun a => (variableExponent_extraVar N hN a).symm)
  · exact isCube_inclusion_of_relabel Y Finset.subset_union_left (extraVar N) (fun a => Finset.mem_union_right _ (extraVar_mem_extraVars N a))
      (extraVar_notMem_cubeVariables N i) (extraVar_injective N)
      (fun y hy hy' => exists_extraVar_eq_of_mem_extraVars N y ((Finset.mem_union.1 hy).resolve_left hy')) _ _
      (fun a => Y.i_μ _ _ _) (fun a => (variableExponent_extraVar N hN a).symm)
  · exact isCube_inclusion_of_relabel Y Finset.subset_union_right (Subtype.val : ↥(CubeVariables.cubeVariables i) → CubeVariables.Variable)
      (fun b => Finset.mem_union_left _ b.2) (fun b => notMem_extraVars_of_mem_cubeVariables N i b.1 b.2) Subtype.val_injective
      (fun y hy hy' => ⟨⟨y, (Finset.mem_union.1 hy).resolve_right hy'⟩, rfl⟩) _ _
      (fun b => Y.i_μ _ _ _) (fun b => (variableExponent_eq_one_of_mem_cubeVariables i b.1 b.2).symm)
  · rw [inclusion_comp_inclusion Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
    refine isCube_inclusion_of_relabel Y (Finset.empty_subset _) (Sum.elim (Subtype.val : ↥(CubeVariables.cubeVariables i) → CubeVariables.Variable) (extraVar N))
      (fun x => ?_) (fun x => Finset.notMem_empty _) ?_ ?_ _ _ (fun x => ?_) (fun x => ?_)
    · rcases x with b | a
      · exact Finset.mem_union_left _ b.2
      · exact Finset.mem_union_right _ (extraVar_mem_extraVars N a)
    · rintro (b | a) (b' | a') h
      · exact congrArg Sum.inl (Subtype.val_injective h)
      · have h' : b.1 = extraVar N a' := h
        exact absurd (h' ▸ b.2) (extraVar_notMem_cubeVariables N i a')
      · have h' : extraVar N a = b'.1 := h
        exact absurd (h' ▸ b'.2) (extraVar_notMem_cubeVariables N i a)
      · exact congrArg Sum.inr (extraVar_injective N h)
    · intro y hy _
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
      · obtain ⟨a, rfl⟩ := exists_extraVar_eq_of_mem_extraVars N y hy
        exact ⟨Sum.inr a, rfl⟩
    · rcases x with b | a
      · exact Y.i_μ _ _ _
      · exact Y.i_μ _ _ _
    · rcases x with b | a
      · exact (variableExponent_eq_one_of_mem_cubeVariables i b.1 b.2).symm
      · exact (variableExponent_extraVar N hN a).symm
  · intro f
    rw [Y.i_i, Y.i_i]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables

end ExtraVariables

section LocalCubeCovering

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace CubeExtraVariables
variable {k : Type u} [Field k]

noncomputable def logRadius {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (x : CubeVariables.Variable) : ℝ :=
  if h : ∃ a, extraVar N a = x then Real.log (c h.choose) else 0

theorem logRadius_extraVar {υ : Type} [Fintype υ] (N : υ → ℕ) (c : υ → ℝ) (a : υ) :
    logRadius N c (extraVar N a) = Real.log (c a) := by
  have h : ∃ b, extraVar N b = extraVar N a := ⟨a, rfl⟩
  simp only [logRadius, dif_pos h]
  rw [extraVar_injective N h.choose_spec]

theorem eq_of_log_eq_of_lt_one (x y : ℝ) (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1) (h : Real.log x = Real.log y) : x = y := by
  rcases hx.lt_or_eq with hx | hx
  · exact Real.log_injOn_pos (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy0) h
  · subst hx
    rw [Real.log_zero] at h
    exact absurd h.symm (Real.log_neg hy0 hy1).ne

theorem exp_neg_one_lt_and_lt_one_of_log_lt_zero (x : ℝ) (hx : 0 ≤ x) (h1 : -1 < Real.log x) (h2 : Real.log x < 0) :
    Real.exp (-1) < x ∧ x < 1 ∧ Real.exp (Real.log x) = x := by
  have hpos : 0 < x := by
    rcases hx.lt_or_eq with hx | hx
    · exact hx
    · subst hx; rw [Real.log_zero] at h2; exact absurd h2 (lt_irrefl 0)
  have he := Real.exp_log hpos
  refine ⟨?_, ?_, he⟩
  · rw [← he]; exact Real.exp_lt_exp.2 h1
  · rw [← he]; exact Real.exp_lt_one_iff.2 h2

end CubeExtraVariables

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeExtraVariables
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasLocalCubeCoveringOfDimLE_of_localConclusionMonomial (n : ℕ) (h1 : LocalConclusionMonomial k) (h2 : LocalConclusionNonMonomial k n) (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k)
    (hC : BallAppending.OrderCalculus k) (hG : GaussPointsOfCubes k) (hRho : RhoCriteria k) (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hGaussPointSeparation : GlobalPresentations.GaussPointSeparation k) :
    BallAppending.HasLocalCubeCoveringOfDimLE k n := by
  intro Y hn hA i w Ξ J₀ Q Bx hw hΞ hJ hQc hQn hQr hyp
  obtain ⟨η, hη⟩ := exists_isGaussPoint hL hGaussPointExistsUnique _ w hw.1
  have E := isGaussPoint_mem_normalizedTube_and_levelSet hL hFC hGaussPointExistsUnique hGaussPointSeparation _ w hw η hη
  have hin := localHypotheses_of_isDominatedAt_near hL hFL hFC hC hG hGaussPointExistsUnique hGaussPointSeparation Y i w Ξ J₀ Q hw hΞ hJ hQc hQn hQr hyp η hη hA
  have hout : LocalConclusion (Y.A ∅) (Y.A (CubeVariables.cubeVariables i)) (Y.i (Finset.empty_subset _))
      (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) η Ξ J₀
      ((fun q : ↥(CubeVariables.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q) := by
    by_cases hc : ∃ r ∈ (fun q : ↥(CubeVariables.cubeVariables i) → ℝ => fun b => Real.exp (q b)) '' Q, ∃ ζ,
        IsGaussExtension (Y.i (Finset.empty_subset _)) (fun b : ↥(CubeVariables.cubeVariables i) => Y.μ b.1 b.2) r η ζ ∧
          IsInvariantUnderUnitBall (Y.A (CubeVariables.cubeVariables i)) Ξ ζ
    · exact h1 _ _ _ _ _ _ _ _ _ hin hc
    · exact h2 _ _ _ _ _ _ _ _ _ hn hin fun r hr ζ hζ hs => hc ⟨r, hr, ζ, hζ, hs⟩
  obtain ⟨υ, _, N, c, hNc, hsq⟩ := hout
  have hNpos : ∀ a, 0 < N a := fun a => (hNc a).1
  have sq := cubeSquare_cubeVariables_extraVars Y i N hNpos
  obtain ⟨W, hW, hWp⟩ := hsq _ _ _ _ _ _ sq
  refine ⟨extraVars N, logRadius N c, W, hW, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := exists_extraVar_eq_of_mem_extraVars N x hx
    have hc0 : 0 < c a := lt_trans (Real.exp_pos _) (hNc a).2.1
    have hbd : CubeVariables.logBound (extraVar N a) = (N a : ℝ) := by
      simp only [extraVar, CubeVariables.logBound]
      exact_mod_cast Nat.sub_add_cancel (hNc a).1
    refine ⟨rfl, ?_, ?_⟩
    · rw [hbd, logRadius_extraVar]
      have := Real.log_lt_log (Real.exp_pos _) (hNc a).2.1
      rwa [Real.log_exp] at this
    · rw [logRadius_extraVar]
      exact Real.log_neg hc0 (hNc a).2.2
  · intro z hz hzU hbox
    obtain ⟨w', hw'cls, hr⟩ := hz.2
    have hg' := E.2.2.2 w' hw'cls
    have hzt := hz.1.1
    obtain ⟨ζ, hζ⟩ := exists_isGaussPoint hL hGaussPointExistsUnique _ z hzt
    have hrest : IsRestriction ((Y.i (Finset.subset_union_left (s₂ := extraVars N))).comp
        (Y.i (Finset.empty_subset (CubeVariables.cubeVariables i)))) z w' := by
      rw [inclusion_comp_inclusion Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)]
      exact hr
    have hgext := (hG _ _ _ _ _ _ sq.B0).1 z hzt w' η ζ hrest hg' hζ
    have hzb : ∀ b : ↥(CubeVariables.cubeVariables i),
        Real.exp (-1) < z.v (Y.μ b.1 (Finset.mem_union_left (extraVars N) b.2)) ∧
        z.v (Y.μ b.1 (Finset.mem_union_left (extraVars N) b.2)) < 1 ∧
        Real.exp (Y.logCoord b.1 (Finset.mem_union_left (extraVars N) b.2) z) =
          z.v (Y.μ b.1 (Finset.mem_union_left (extraVars N) b.2)) := by
      rintro ⟨x, hx⟩
      obtain ⟨l, rfl⟩ := exists_eq_inl_of_mem_cubeVariables i x hx
      have hb := hbox l hx
      have hh := Bx.h l
      exact exp_neg_one_lt_and_lt_one_of_log_lt_zero _ (z.nonneg _) (lt_of_lt_of_le hh.1 hb.1) (lt_of_le_of_lt hb.2 hh.2.2)
    have hcz : ∀ a, z.v (Y.i (Finset.subset_union_right (s₁ := CubeVariables.cubeVariables i)) (Y.μ (extraVar N a) (extraVar_mem_extraVars N a))) = c a := by
      intro a
      rw [Y.i_μ]
      have := hzU (extraVar N a) (extraVar_mem_extraVars N a)
      rw [logRadius_extraVar] at this
      exact eq_of_log_eq_of_lt_one _ _ (z.nonneg _) (lt_trans (Real.exp_pos _) (hNc a).2.1) (hNc a).2.2 this
    have hrb : ∀ b : ↥(CubeVariables.cubeVariables i), Real.exp (-1) < z.v (Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2)) ∧
        z.v (Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2)) < 1 := by
      intro b
      rw [Y.i_μ]
      exact ⟨(hzb b).1, (hzb b).2.1⟩
    have hfun : (fun a => z.v (Sum.elim (fun b : ↥(CubeVariables.cubeVariables i) => Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2))
        (fun a => Y.i (Finset.subset_union_right (s₁ := CubeVariables.cubeVariables i)) (Y.μ (extraVar N a) (extraVar_mem_extraVars N a))) a)) =
        Sum.elim (fun b : ↥(CubeVariables.cubeVariables i) => z.v (Y.i (Finset.subset_union_left (s₂ := extraVars N)) (Y.μ b.1 b.2))) c := by
      funext x
      rcases x with b | a
      · rfl
      · exact hcz a
    rw [hfun] at hgext
    obtain ⟨hGd, hPr, hRh⟩ := hWp _ hrb ζ hgext
    have hSt := (hFL.cubeProperties _ _ _ _ _ _ sq.Bc).2.2.2.1 Ξ hΞ
    have hSJ := (hFL.cubeProperties _ _ _ _ _ _ sq.B0).2.2.2.1 J₀ hJ
    have T := hRho.trans _ _ W _ z ζ hSt hW hSJ hzt hζ
    refine ⟨?_, fun hq => T.2 (hRh ⟨_, hq, ?_⟩)⟩
    · have := T.1 hGd hPr
      rwa [inclusion_comp_inclusion Y (Finset.empty_subset _) Finset.subset_union_left (Finset.empty_subset _)] at this
    · funext b
      rw [Y.i_μ]
      exact (hzb b).2.2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end LocalCubeCovering
