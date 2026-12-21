module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation

@[expose] public section

section UnitBallInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem seminormPoint_ext {w w' : GlobalPresentations.SeminormPoint k K} (hR : w.R = w'.R) (hv : w.v = w'.v) : w = w' := by
  cases w
  cases w'
  cases hR
  cases hv
  rfl

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_dominates {w : GlobalPresentations.SeminormPoint k K} {x y : Subalgebra k K} (hw : w.HasCenterOn x) (hd : Dominates x y) :
    w.HasCenterOn y := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hfx : f ∈ x := hd.1 hf
  refine ⟨(hw.2 f hfx).1, ?_⟩
  rw [(hw.2 f hfx).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isInvariantUnderUnitBall_of_isLogRefinement (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s s' : IdealSheaf k A.K} {ζ : A.Point} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hs' : A.F.IsAdmissibleIdeal A.space s') (hz : ζ ∈ A.F.tube A.space) (href : IsLogRefinement A.F s s') (h : IsInvariantUnderUnitBall A s ζ) :
    IsInvariantUnderUnitBall A s' ζ := by
  obtain ⟨R, hRc, hRg⟩ := h.1
  obtain ⟨S, hS, -⟩ := hC.cn.ex (F := A.F) hs' hz
  have hLogBlowupPoint := (href ζ hz R S hRc hS).2 hRg
  have hg := hC.lb.good A.pp hs hs' hz hRc hS hRg hLogBlowupPoint
  have gd' : IsLogRegularAtCenter A.F s' ζ := ⟨S, hS, hg.1⟩
  refine ⟨gd', fun J hJ => ?_⟩
  have h1 := (hC.num A.K A.j A.F s J hs hJ ζ hz).1.mp (h.2 J hJ)
  refine (hC.num A.K A.j A.F s' J hs' hJ ζ hz).1.mpr ⟨gd', ?_⟩
  rw [(hg.2.2 J hJ).2 1 zero_le_one le_rfl]
  exact h1.2

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial

end UnitBallInvariance

section EquivTransport

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_map_equiv_iff (κ : K ≃ₐ[k] K') (R : Subalgebra k K) (x : K') :
    x ∈ R.map (κ : K →ₐ[k] K') ↔ κ.symm x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

theorem isUnitIn_map_equiv_iff (κ : K ≃ₐ[k] K') (R : Subalgebra k K) (x : K') :
    IsUnitIn (R.map (κ : K →ₐ[k] K')) x ↔ IsUnitIn R (κ.symm x) := by
  unfold IsUnitIn
  simp only [mem_map_equiv_iff, map_inv₀, ne_eq, map_eq_zero_iff _ κ.symm.injective]

noncomputable def mapEquiv (κ : K ≃ₐ[k] K') (w : GlobalPresentations.SeminormPoint k K) : GlobalPresentations.SeminormPoint k K' where
  R := w.R.map (κ : K →ₐ[k] K')
  v := fun x => w.v (κ.symm x)
  junk := fun x hx => w.junk _ (fun h => hx ((mem_map_equiv_iff κ w.R x).2 h))
  nonneg := fun x => w.nonneg _
  one := by simp [w.one]
  mul := fun x hx y hy => by
    rw [map_mul]; exact w.mul _ ((mem_map_equiv_iff κ _ _).1 hx) _ ((mem_map_equiv_iff κ _ _).1 hy)
  add := fun x hx y hy => by
    rw [map_add]; exact w.add _ ((mem_map_equiv_iff κ _ _).1 hx) _ ((mem_map_equiv_iff κ _ _).1 hy)
  triv := fun c => by rw [AlgEquiv.commutes]; exact w.triv c
  supp := fun x hx => by
    rw [isUnitIn_map_equiv_iff]; exact w.supp _ ((mem_map_equiv_iff κ _ _).1 hx)

theorem isRestriction_mapEquiv (κ : K ≃ₐ[k] K') (w : GlobalPresentations.SeminormPoint k K) : IsRestriction (κ : K →ₐ[k] K') (mapEquiv κ w) w := by
  refine ⟨?_, fun f => ?_⟩
  · ext x
    simp only [Subalgebra.mem_comap]
    rw [show ((κ : K →ₐ[k] K') x) = κ x from rfl]
    simp [mapEquiv]
  · simp [mapEquiv]

theorem isLocalizationOf_map (κ : K ≃ₐ[k] K') {A R : Subalgebra k K} (h : IsLocalizationOf A R) :
    IsLocalizationOf (A.map (κ : K →ₐ[k] K')) (R.map (κ : K →ₐ[k] K')) := by
  refine ⟨Subalgebra.map_mono h.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, he⟩ := h.2 _ ((mem_map_equiv_iff κ R x).1 hx)
  refine ⟨κ a, (mem_map_equiv_iff κ A _).2 (by simpa using ha), κ b,
    (mem_map_equiv_iff κ A _).2 (by simpa using hb),
    (isUnitIn_map_equiv_iff κ R _).2 (by simpa using hu), ?_⟩
  rw [← map_div₀, ← he]
  simp

theorem isGaussExtension_mapEquiv (κ : K ≃ₐ[k] K') {K₀ : Type u} [Field K₀] [Algebra k K₀] {ι : Type} {i : K₀ →ₐ[k] K}
    {v : ι → K} {c : ι → ℝ} {η : GlobalPresentations.SeminormPoint k K₀} {ζ : GlobalPresentations.SeminormPoint k K} (h : IsGaussExtension i v c η ζ) :
    IsGaussExtension ((κ : K →ₐ[k] K').comp i) (fun a => κ (v a)) c η (mapEquiv κ ζ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, fun f => ?_⟩, ?_, fun a => ?_, fun P hP d => ?_⟩
  · rw [h1.1]
    ext x
    simp [mapEquiv, mem_map_equiv_iff]
  · rw [h1.2]
    simp [mapEquiv]
  · have := isLocalizationOf_map κ h2
    rw [AlgHom.map_adjoin, Set.image_union, Set.image_image, ← Set.range_comp] at this
    exact this
  · simp [mapEquiv, h3]
  · have e : MvPolynomial.eval₂ (((κ : K →ₐ[k] K').comp i : K₀ →ₐ[k] K') : K₀ →+* K')
        (fun a => κ (v a)) P = κ (MvPolynomial.eval₂ (i : K₀ →+* K) v P) := by
      rw [show (κ (MvPolynomial.eval₂ (i : K₀ →+* K) v P))
          = ((κ : K →+* K') (MvPolynomial.eval₂ (i : K₀ →+* K) v P)) from rfl,
        MvPolynomial.eval₂_comp_left]
      rfl
    simp only [mapEquiv, e, AlgEquiv.symm_apply_apply]
    exact h4 P hP d
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial

end EquivTransport

section GaussExtensionInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {w' : GlobalPresentations.SeminormPoint k K'} {w₁ w₂ : GlobalPresentations.SeminormPoint k K} (h1 : IsRestriction i w' w₁) (h2 : IsRestriction i w' w₂) : w₁ = w₂ :=
  seminormPoint_ext (h1.1.trans h2.1.symm) (funext fun f => (h1.2 f).trans (h2.2 f).symm)

theorem exists_isInvariantUnderUnitBall_of_isGaussExtension (hFL : BallAppending.FamilyProperties k) (hG : GaussExtensionProperties k) (hGC : GaussPointsOfCubes k) (hCubeUniqueUpToRelabelling : CubeUniqueUpToRelabelling k)
    {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf k Ac.K}
    {J₀ : IdealSheaf k A₀.K} {Q : Set (ι → ℝ)} (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r₀ : ι → ℝ} (hr₀ : r₀ ∈ Q)
    {ζ₀ : Ac.Point} (h₀ : IsGaussExtension ic μ r₀ η ζ₀) (hSA : IsInvariantUnderUnitBall Ac Ξ ζ₀)
    {AU B : LocalizedFrame k} {iU : A₀.K →ₐ[k] AU.K} {u : ι → AU.K} {jc : Ac.K →ₐ[k] B.K} {jU : AU.K →ₐ[k] B.K}
    (hsq : CubeSquare A₀ Ac AU B ic μ iU u (fun _ => 1) jc jU) :
    ∃ W₀, B.IsStable W₀ ∧ ∀ r : ι → ℝ, (∀ b, Real.exp (-1) < r b ∧ r b < 1) → ∀ ζ,
      IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r r₀) η ζ →
      ζ ∈ B.F.tube B.space ∧ IsInvariantUnderUnitBall B W₀ ζ := by
  obtain ⟨κ, hκi, hκv, hs⟩ := hCubeUniqueUpToRelabelling A₀ Ac ic ι μ (fun _ => 1) hin.cube AU iU ι u (Equiv.refl ι) hsq.cU
  obtain ⟨s', hs'St, hsee⟩ := hs Ξ hin.stΞ
  set η' := mapEquiv κ ζ₀ with hη'
  have hSA' : IsInvariantUnderUnitBall AU s' η' := hsee ζ₀ η' (isRestriction_mapEquiv κ ζ₀) hSA
  have hκc : (κ : Ac.K →ₐ[k] AU.K).comp ic = iU := AlgHom.ext fun f => hκi f
  have hκu : (fun a => κ (μ a)) = u := funext fun a => hκv a
  have hg' : IsGaussExtension iU u r₀ η η' := by
    have := isGaussExtension_mapEquiv κ h₀
    rw [hκc, hκu] at this
    exact this
  have hL := hin.mem
  have hηt : η ∈ A₀.F.tube A₀.space := hL.1
  have hπη : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hL.2
  have hc1 := hGC A₀ AU iU ι u (fun _ => 1) hsq.cU
  have hη't : η' ∈ AU.F.tube AU.space := (hc1.2 η η' r₀ hηt (fun a => by
    rw [pow_one, hπη]; exact ⟨(hin.rng r₀ hr₀ a).1.le, (hin.rng r₀ hr₀ a).2.le⟩) hg').1
  have hπη' : AU.idealNorm AU.F.π η' = Real.exp (-1) := by
    obtain ⟨w, -, hw, hwπ, -⟩ :=
      (hFL.cubeProperties A₀ AU iU ι u (fun _ => 1) hsq.cU).2.2.2.2.2.2.1 η' hη't
    rw [hwπ, isRestriction_unique hw hg'.1, hπη]
  have hcB := hGC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU
  refine ⟨pullbackIdeal jU AU.space s', (hFL.cubeProperties AU B jU ι _ _ hsq.BU).2.2.2.1 s' hs'St, fun r hr ζ hζ => ?_⟩
  have hjj : jc.comp ic = jU.comp iU := AlgHom.ext fun f => (hsq.comm f).symm
  rw [hjj] at hζ
  have htr := (hG.trans (i := iU) (i' := jU) (v := u) (v' := fun b => jc (μ b))
    (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r r₀) (Equiv.sumComm ι ι)
    (η := η) (η' := η') (η'' := ζ) ⟨hsq.cU.indep, hsq.cU.gen⟩ ⟨hsq.BU.indep, hsq.BU.gen⟩
    (fun a => rfl) (fun a => rfl) (fun a => by
      rcases a with a | a
      · exact lt_trans (Real.exp_pos _) (hr a).1
      · exact lt_trans (Real.exp_pos _) (hin.rng r₀ hr₀ a).1)).2 hg'
  have hζ' : IsGaussExtension jU (fun b => jc (μ b)) r η' ζ := htr.mpr hζ
  have := hcB.2 η' ζ r hη't (fun b => by
    rw [pow_one, hπη']; exact ⟨(hr b).1.le, (hr b).2.le⟩) hζ'
  exact ⟨this.1, this.2.2 s' hs'St.1 hSA'⟩

theorem isPoint_of_mem {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem isLogRegularAtCenter_pullbackIdeal_of_isGaussExtension (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hG : GaussExtensionProperties k)
    {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf k Ac.K}
    {J₀ : IdealSheaf k A₀.K} {Q : Set (ι → ℝ)} (hin : LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q) {r₀ : ι → ℝ} (hr₀ : r₀ ∈ Q)
    {AU B : LocalizedFrame k} {iU : A₀.K →ₐ[k] AU.K} {u : ι → AU.K} {jc : Ac.K →ₐ[k] B.K} {jU : AU.K →ₐ[k] B.K}
    (hsq : CubeSquare A₀ Ac AU B ic μ iU u (fun _ => 1) jc jU) {r : ι → ℝ} (hr : r ∈ Q) {ζ : B.Point}
    (hζt : ζ ∈ B.F.tube B.space)
    (hζ : IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r r₀) η ζ) :
    IsLogRegularAtCenter B.F (pullbackIdeal jc Ac.space Ξ) ζ := by
  have hfr : IsFractionSubalgebra η.R := (hL.base.pt (isPoint_of_mem A₀.F.var hin.mem.1.1)).2.2.1
  obtain ⟨ζc, hζc, -⟩ := hG.ex ic μ r η ⟨hin.cube.indep, hin.cube.gen⟩ hfr
    (fun b => lt_trans (Real.exp_pos _) (hin.rng r hr b).1)
  have htr := (hG.trans (i := ic) (i' := jc) (v := μ) (v' := fun a => jU (u a))
    (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r r₀) (Equiv.refl (ι ⊕ ι))
    (η := η) (η' := ζc) (η'' := ζ) ⟨hin.cube.indep, hin.cube.gen⟩ ⟨hsq.Bc.indep, hsq.Bc.gen⟩
    (fun a => rfl) (fun a => rfl) (fun a => by
      rcases a with a | a
      · exact lt_trans (Real.exp_pos _) (hin.rng r hr a).1
      · exact lt_trans (Real.exp_pos _) (hin.rng r₀ hr₀ a).1)).2 hζc
  have hζ' := htr.mpr hζ
  exact (hFL.cubeGood Ac B jc ι (fun a => jU (u a)) (fun _ => 1) hsq.Bc Ξ hin.stΞ.1 ζ hζt ζc hζ'.1
    (hin.good r hr ζc hζc)).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial

end GaussExtensionInvariance

section IdealNormProducts

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_mem_hasCenter_of_mem_tube {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {w : GlobalPresentations.SeminormPoint k K}
    (hw : w ∈ F.tube F.X) : ∃ R ∈ F.X, w.HasCenterOn R := hw.2.2

theorem idealNorm_mulIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {I J : IdealSheaf k A.K} (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) : A.idealNorm (mulIdeal I J) w = A.idealNorm I w * A.idealNorm J w :=
  (hL.valuation_point.norm_ops A.F.var hI.1 hJ.1 (exists_mem_hasCenter_of_mem_tube hw)).1

theorem idealNorm_powIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.F.IsAdmissibleIdeal A.space I) (n : ℕ)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) : A.idealNorm (powIdeal I n) w = A.idealNorm I w ^ n :=
  (hL.valuation_point.norm_ops A.F.var hI.1 hI.1 (exists_mem_hasCenter_of_mem_tube hw)).2.2.1 n

def prodIdeal {K : Type u} [Field K] [Algebra k K] : List (IdealSheaf k K) → IdealSheaf k K
  | [] => fun R => (R : Set K)
  | I :: l => mulIdeal I (prodIdeal l)

theorem isStable_prodIdeal (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) (l : List (IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I) :
    A.IsStable (prodIdeal l) := by
  induction l with
  | nil => exact (hC.see.st A).1
  | cons I l ih =>
    exact (((hC.see.st A).2.2 I (prodIdeal l) (h I (by simp)) (ih fun J hJ => h J (by simp [hJ])))).1

theorem isPrincipalAt_of_isPrincipalAt_prodIdeal (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {R : Subalgebra k A.K}
    (hR : R ∈ normalizedBlowup A.space s) (l : List (IdealSheaf k A.K)) (h : ∀ I ∈ l, A.IsStable I)
    (hp : IsPrincipalAt (pullback A.space (prodIdeal l)) R) : ∀ I ∈ l, IsPrincipalAt (pullback A.space I) R := by
  induction l with
  | nil => simp
  | cons I l ih =>
    have hl : ∀ J ∈ l, A.IsStable J := fun J hJ => h J (by simp [hJ])
    have := (hC.cn.pr_mul (F := A.F) hs (h I (by simp)).1 (isStable_prodIdeal hC A l hl).1 hR).1 hp
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact this.1
    · exact ih hl this.2 J hJ

theorem ballSup_le_idealNorm_iff (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (hJ : A.F.IsAdmissibleIdeal A.space J)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w) {ν : ℕ} (hν : maxDerivNorm A.F s J ν w = ballSup A.F s J 1 w)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ballSup A.F s J r w ≤ A.idealNorm J w ↔ ∀ n ≤ ν, maxDerivNorm A.F s J n w * r ^ n ≤ A.idealNorm J w := by
  have h := (hC.num A.K A.j A.F s J hs hJ w hw).2 hg
  have hrs := h.2.2.2.2.2.2.1 r hr0 hr1
  have hnn : ∀ n, 0 ≤ maxDerivNorm A.F s J n w := fun n => by
    have := h.2.2.1 (Nat.zero_le n); simp only at this; rw [h.1] at this; exact h.2.1.le.trans this
  constructor
  · intro hb n _; exact (hrs.1 n).trans hb
  · intro hd
    obtain ⟨n₀, hn₀⟩ := hrs.2
    rw [← hn₀]
    by_cases hle : n₀ ≤ ν
    · exact hd n₀ hle
    · have h1 : maxDerivNorm A.F s J n₀ w ≤ maxDerivNorm A.F s J ν w := by rw [hν]; exact h.2.2.2.1 n₀
      have h2 : r ^ n₀ ≤ r ^ ν := pow_le_pow_of_le_one hr0 hr1 (by omega)
      exact (mul_le_mul h1 h2 (pow_nonneg hr0 _) (hnn ν)).trans (hd ν le_rfl)

theorem mul_pow_le_iff_pow_mul_pow_le {a b T r : ℝ} {n d L : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 < T) (hr : 0 ≤ r) (hn : 0 < n)
    (hL0 : 0 < L) (hnL : n ∣ L) : b * r ^ n ≤ a ↔ r ^ L * (T ^ d * b) ^ (L / n) ≤ (a * T ^ d) ^ (L / n) := by
  have hm : 0 < L / n := Nat.div_pos (Nat.le_of_dvd hL0 hnL) hn
  have hL : r ^ L = (r ^ n) ^ (L / n) := by rw [← pow_mul, Nat.mul_div_cancel' hnL]
  have hTd : 0 < T ^ d := pow_pos hT d
  rw [hL, ← mul_pow, pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne']
  rw [show r ^ n * (T ^ d * b) = T ^ d * (b * r ^ n) by ring, mul_comm a]
  exact (mul_le_mul_iff_right₀ hTd).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial

end IdealNormProducts

section PrincipalizedIdeals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

def weightedPowIdeal (t W₁ : IdealSheaf k K) (d : ℕ → ℕ) (L n : ℕ) : IdealSheaf k K := powIdeal (mulIdeal W₁ (powIdeal t (d n))) (L / n)

def powDivIdeal (D : ℕ → IdealSheaf k K) (L n : ℕ) : IdealSheaf k K := powIdeal (D n) (L / n)

def crossSumIdeal (t W₁ : IdealSheaf k K) (D : ℕ → IdealSheaf k K) (d : ℕ → ℕ) (L n m : ℕ) : IdealSheaf k K :=
  addIdeal (mulIdeal (weightedPowIdeal t W₁ d L m) (powDivIdeal D L n)) (mulIdeal (weightedPowIdeal t W₁ d L n) (powDivIdeal D L m))

def principalizedIdeals (t W₁ J : IdealSheaf k K) (D : ℕ → IdealSheaf k K) (d : ℕ → ℕ) (ν : ℕ) : List (IdealSheaf k K) :=
  J :: ((List.range (ν + 1)).flatMap (fun n => [weightedPowIdeal t W₁ d ν.factorial n, powDivIdeal D ν.factorial n]) ++
    (List.range (ν + 1)).flatMap fun n => (List.range (ν + 1)).map fun m => crossSumIdeal t W₁ D d ν.factorial n m)
end

section
variable (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {t W₁ J : IdealSheaf k A.K} {D : ℕ → IdealSheaf k A.K} (d : ℕ → ℕ)
include hC

theorem isStable_weightedPowIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (L n : ℕ) : A.IsStable (weightedPowIdeal t W₁ d L n) := by
  have h := (hC.see.st A).2.2
  exact (h _ _ (h W₁ _ hW₁ ((h t t ht ht).2.2 (d n))).1 (h W₁ _ hW₁ ((h t t ht ht).2.2 (d n))).1).2.2 _

theorem isStable_powDivIdeal (hD : ∀ n, A.IsStable (D n)) (L n : ℕ) : A.IsStable (powDivIdeal D L n) :=
  ((hC.see.st A).2.2 _ _ (hD n) (hD n)).2.2 _

theorem isStable_pairIdeal (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hD : ∀ n, A.IsStable (D n)) (L n m : ℕ) :
    A.IsStable (crossSumIdeal t W₁ D d L n m) := by
  have h := (hC.see.st A).2.2
  exact (h _ _ (h _ _ (isStable_weightedPowIdeal hC A d ht hW₁ L m) (isStable_powDivIdeal hC A hD L n)).1
    (h _ _ (isStable_weightedPowIdeal hC A d ht hW₁ L n) (isStable_powDivIdeal hC A hD L m)).1).2.1

theorem isStable_of_mem_principalizedIdeals (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hJ : A.IsStable J) (hD : ∀ n, A.IsStable (D n)) (ν : ℕ) :
    ∀ I ∈ principalizedIdeals t W₁ J D d ν, A.IsStable I := by
  intro I hI
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hI
  rcases hI with rfl | ⟨n, -, hn⟩ | ⟨n, -, m, -, rfl⟩
  · exact hJ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact isStable_weightedPowIdeal hC A d ht hW₁ _ _
    · exact isStable_powDivIdeal hC A hD _ _
  · exact isStable_pairIdeal hC A d ht hW₁ hD _ _ _

theorem weightedPowIdeal_mem_principalizedIdeals (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : weightedPowIdeal t W₁ d ν.factorial n ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem powDivIdeal_mem_principalizedIdeals (ν : ℕ) {n : ℕ} (hn : n ≤ ν) : powDivIdeal D ν.factorial n ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr (Or.inl ⟨n, by omega, by simp⟩)

theorem pairIdeal_mem_principalizedIdeals (ν : ℕ) {n m : ℕ} (hn : n ≤ ν) (hm : m ≤ ν) :
    crossSumIdeal t W₁ D d ν.factorial n m ∈ principalizedIdeals t W₁ J D d ν := by
  simp only [principalizedIdeals, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inr (Or.inr ⟨n, by omega, m, by omega, rfl⟩)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial

end PrincipalizedIdeals

section BallRadiusPrincipal

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem maxDerivNorm_mul_pow_le_iff (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {t W₁ : IdealSheaf k A.K} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}
    (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hD : ∀ n, A.IsStable (D n))
    (hDd : ∀ n, ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F t w → A.idealNorm (D n) w = A.idealNorm t w ^ d n * maxDerivNorm A.F t W₁ n w)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F t w) {ν n : ℕ} (hn : n ≤ ν) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    maxDerivNorm A.F t W₁ n w * r ^ n ≤ A.idealNorm W₁ w ↔
      r ^ ν.factorial * A.idealNorm (powDivIdeal D ν.factorial n) w ≤ A.idealNorm (weightedPowIdeal t W₁ d ν.factorial n) w := by
  have h1 := (hC.num A.K A.j A.F t W₁ ht.1 hW₁.1 w hw).2 hg
  have ht' := (hC.num A.K A.j A.F t t ht.1 ht.1 w hw).2 hg
  have hst := (hC.see.st A).2.2
  have hQp : A.F.IsAdmissibleIdeal A.space (powIdeal t (d n)) := ((hst t t ht ht).2.2 (d n)).1
  have hQm : A.F.IsAdmissibleIdeal A.space (mulIdeal W₁ (powIdeal t (d n))) := (hst W₁ _ hW₁ ((hst t t ht ht).2.2 (d n))).1.1
  unfold weightedPowIdeal powDivIdeal
  rw [idealNorm_powIdeal hL A hQm _ hw, idealNorm_mulIdeal hL A hW₁.1 hQp hw, idealNorm_powIdeal hL A ht.1 _ hw, idealNorm_powIdeal hL A (hD n).1 _ hw,
    hDd n w hw hg]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.div_zero, pow_zero, pow_zero, pow_zero, mul_one, mul_one, h1.1]
    exact ⟨fun _ => pow_le_one₀ hr0 hr1, fun _ => le_rfl⟩
  · have hDn : 0 ≤ maxDerivNorm A.F t W₁ n w := by
      have := h1.2.2.1 (Nat.zero_le n); simp only at this; rw [h1.1] at this; exact h1.2.1.le.trans this
    exact mul_pow_le_iff_pow_mul_pow_le h1.2.1.le hDn ht'.2.1 hr0 hn0 (Nat.factorial_pos ν) (Nat.dvd_factorial hn0 hn)

theorem hasCenter_and_mem_tube_of_mem_normalizedBlowup (hL : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {W : IdealSheaf k A.K} (hW : A.F.IsAdmissibleIdeal A.space W) {x : Subalgebra k A.K}
    (hx : x ∈ normalizedBlowup A.space W) {w : A.Point} (hw : w ∈ A.F.tube {x}) : w.HasCenterOn x ∧ w ∈ A.F.tube A.space := by
  have hwx : w.HasCenterOn x := by
    obtain ⟨-, -, R, hR, hc⟩ := hw; rw [Set.mem_singleton_iff.1 hR] at hc; exact hc
  refine ⟨hwx, ?_⟩
  have hm := (hL.model.var (hL.model.isModel_normalizedBlowup (hL.model.self A.F).1 hW)).2.2.2.2.1
  rw [← hm]; exact ⟨hw.1, hw.2.1, x, hx, hwx⟩

theorem hasBallRadius_of_isPrincipalAtCenter (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (hCB : NormConstantOnBallIff k) (hRF : RhoCriteria k) (A : LocalizedFrame k)
    {t W₁ W J : IdealSheaf k A.K} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ} {ν : ℕ}
    (ht : A.IsStable t) (hW₁ : A.IsStable W₁) (hW : A.IsStable W) (hJ : A.IsStable J) (hD : ∀ n, A.IsStable (D n))
    (hν : ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F t w → maxDerivNorm A.F t W₁ ν w = ballSup A.F t W₁ 1 w)
    (hDd : ∀ n, ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F t w → A.idealNorm (D n) w = A.idealNorm t w ^ d n * maxDerivNorm A.F t W₁ n w)
    (href : IsLogRefinement A.F W₁ W) {ζ : A.Point} (hζ : ζ ∈ A.F.tube A.space) (hgt : IsLogRegularAtCenter A.F t ζ) (hg1 : IsLogRegularAtCenter A.F W₁ ζ)
    (hpt : IsPrincipalAtCenter A.F W₁ t ζ) (hpr : IsPrincipalAtCenter A.F W (prodIdeal (principalizedIdeals t W₁ J D d ν)) ζ) : A.HasBallRadius t W ζ := by
  set L := ν.factorial with hLdef
  obtain ⟨x, hxc, -⟩ := hC.cn.ex (F := A.F) hW.1 hζ
  obtain ⟨y, hyc, hyg⟩ := hgt
  obtain ⟨y₁, hy₁c, hy₁g⟩ := hg1
  have hr := href ζ hζ y₁ x hy₁c hxc
  have hLogBlowupPoint := hr.2 hy₁g
  have hxg := (hC.lb.good A.pp hW₁.1 hW.1 hζ hy₁c hxc hy₁g hLogBlowupPoint).1
  obtain ⟨R, hRc, hRp⟩ := hpt
  have hRy : R = y₁ := (hC.cn.ex (F := A.F) hW₁.1 hζ).unique hRc hy₁c
  rw [hRy] at hRp
  have hdy : Dominates y₁ y := (hC.cn.dom (F := A.F) ht.1 hW₁.1 hζ hyc hy₁c).2 hRp
  have hdxy := dominates_trans hr.1 hdy
  obtain ⟨R', hR'c, hR'p⟩ := hpr
  have hR'x : R' = x := (hC.cn.ex (F := A.F) hW.1 hζ).unique hR'c hxc
  rw [hR'x] at hR'p
  have hprin := isPrincipalAt_of_isPrincipalAt_prodIdeal hC A hW.1 hxc.1 _ (isStable_of_mem_principalizedIdeals hC A d ht hW₁ hJ hD ν) hR'p
  have hζx : ζ ∈ A.F.tube {x} := ⟨hζ.1, hζ.2.1, x, rfl, hxc.2⟩
  have hpos : ∀ I, A.F.IsAdmissibleIdeal A.space I → ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F t w → 0 < A.idealNorm I w :=
    fun I hI w hw hg => ((hC.num A.K A.j A.F t I ht.1 hI w hw).2 hg).2.1
  have hgζ : IsLogRegularAtCenter A.F t ζ := ⟨y, hyc, hyg⟩
  obtain ⟨ns, hns, hmin⟩ := Finset.exists_min_image (Finset.range (ν + 1))
    (fun n => A.idealNorm (weightedPowIdeal t W₁ d L n) ζ / A.idealNorm (powDivIdeal D L n) ζ) ⟨0, by simp⟩
  have hnsν : ns ≤ ν := by simp only [Finset.mem_range] at hns; omega
  have hQa := fun n => (isStable_weightedPowIdeal hC A d ht hW₁ L n).1
  have hQb := fun n => (isStable_powDivIdeal hC A hD L n).1
  have hstm := (hC.see.st A).2.2
  have hunif : ∀ n ≤ ν, ∀ w ∈ A.F.tube {x},
      A.idealNorm (weightedPowIdeal t W₁ d L ns) w * A.idealNorm (powDivIdeal D L n) w ≤ A.idealNorm (weightedPowIdeal t W₁ d L n) w * A.idealNorm (powDivIdeal D L ns) w := by
    intro n hn w hw
    have hQ1 := (hstm _ _ (isStable_weightedPowIdeal hC A d ht hW₁ L n) (isStable_powDivIdeal hC A hD L ns)).1.1
    have hQ2 := (hstm _ _ (isStable_weightedPowIdeal hC A d ht hW₁ L ns) (isStable_powDivIdeal hC A hD L n)).1.1
    have hlev := fun (w' : A.Point) (hw' : w' ∈ A.F.tube {x}) => hC.cn.level (F := A.F) (s := W)
      (a := mulIdeal (weightedPowIdeal t W₁ d L n) (powDivIdeal D L ns)) (b := mulIdeal (weightedPowIdeal t W₁ d L ns) (powDivIdeal D L n)) hW.1 hQ1 hQ2 hxc.1
      (hprin _ (pairIdeal_mem_principalizedIdeals hC A d ν hnsν hn)) hw'
    have hζle : A.idealNorm (mulIdeal (weightedPowIdeal t W₁ d L ns) (powDivIdeal D L n)) ζ ≤ A.idealNorm (mulIdeal (weightedPowIdeal t W₁ d L n) (powDivIdeal D L ns)) ζ := by
      rw [idealNorm_mulIdeal hL A (hQa ns) (hQb n) hζ, idealNorm_mulIdeal hL A (hQa n) (hQb ns) hζ]
      have := hmin n (by simp only [Finset.mem_range]; omega)
      rwa [div_le_div_iff₀ (hpos _ (hQb ns) ζ hζ hgζ) (hpos _ (hQb n) ζ hζ hgζ)] at this
    have := (hlev w hw).1 ((hlev ζ hζx).2 hζle)
    have hwX := (hasCenter_and_mem_tube_of_mem_normalizedBlowup hL A hW.1 hxc.1 hw).2
    exact (idealNorm_mulIdeal hL A (hQa ns) (hQb n) hwX).symm.trans_le (this.trans_eq (idealNorm_mulIdeal hL A (hQa n) (hQb ns) hwX))
  obtain ⟨m₁, hm₁, -, hm₁n⟩ := hC.cn.pr_mono (F := A.F) hW.1 (hQa ns) hxc.1 (hprin _ (weightedPowIdeal_mem_principalizedIdeals hC A d ν hnsν))
  obtain ⟨m₂, hm₂, -, hm₂n⟩ := hC.cn.pr_mono (F := A.F) hW.1 (hQb ns) hxc.1 (hprin _ (powDivIdeal_mem_principalizedIdeals hC A d ν hnsν))
  have hyPt : IsPoint y := isPoint_of_mem (hL.normalizedBlowup.var A.F.var ht.1.1).1 hyc.1
  have c : LogCoordinates y (A.boundaryIdeal y) := Classical.choice hyg
  obtain ⟨τ, hτ0, hτT, -⟩ := (hL.taylorPt A.K A.boundaryIdeal y hyPt c).1 1
  refine (hRF.iff A t W ζ ht.1 hW.1 hζ).2 ⟨x, y, hxc, hyc, hxg, hyg, hdxy, m₁, hm₁, m₂, hm₂, L,
    Nat.factorial_pos ν, fun w hw => ?_⟩
  obtain ⟨hwx, hwX⟩ := hasCenter_and_mem_tube_of_mem_normalizedBlowup hL A hW.1 hxc.1 hw
  have hwy₁ := hasCenter_of_dominates hwx hr.1
  have hwy := hasCenter_of_dominates hwy₁ hdy
  have hgw : IsLogRegularAtCenter A.F t w := ⟨y, ⟨hyc.1, hwy⟩, hyg⟩
  rw [← hm₁n w hw, ← hm₂n w hw]
  refine ⟨?_, fun r hr0 hr1 => ?_⟩
  · have ha0 : A.idealNorm (weightedPowIdeal t W₁ d L 0) w = 1 := by
      unfold weightedPowIdeal; rw [Nat.div_zero, idealNorm_powIdeal hL A (hstm W₁ _ hW₁ ((hstm t t ht ht).2.2 (d 0))).1.1 0 hwX, pow_zero]
    have hb0 : A.idealNorm (powDivIdeal D L 0) w = 1 := by
      unfold powDivIdeal; rw [Nat.div_zero, idealNorm_powIdeal hL A (hD 0).1 0 hwX, pow_zero]
    have := hunif 0 (Nat.zero_le _) w hw
    rwa [ha0, hb0, mul_one, one_mul] at this
  · have cb1 := hCB A t W₁ w y₁ y c τ r ht.1 hW₁.1 hwX ⟨hy₁c.1, hwy₁⟩ ⟨hyc.1, hwy⟩ hdy hτ0 hτT hr0 hr1
    have cb2 := hCB A t W w x y c τ r ht.1 hW.1 hwX ⟨hxc.1, hwx⟩ ⟨hyc.1, hwy⟩ hdxy hτ0 hτT hr0 hr1
    rw [cb2.1, cb1.2 W x hW.1 ⟨hxc.1, hwx⟩ hLogBlowupPoint, ← cb1.1,
      ballSup_le_idealNorm_iff hC A ht.1 hW₁.1 hwX hgw (hν w hwX hgw) hr0 hr1]
    have e : (∀ n ≤ ν, maxDerivNorm A.F t W₁ n w * r ^ n ≤ A.idealNorm W₁ w) ↔
        ∀ n ≤ ν, r ^ L * A.idealNorm (powDivIdeal D L n) w ≤ A.idealNorm (weightedPowIdeal t W₁ d L n) w :=
      forall₂_congr fun n hn => maxDerivNorm_mul_pow_le_iff hL hC A ht hW₁ hD hDd hwX hgw hn hr0 hr1
    rw [e]
    constructor
    · intro h; exact h ns hnsν
    · intro h n hn
      have hb := hpos _ (hQb ns) w hwX hgw
      have hbn := (hpos _ (hQb n) w hwX hgw).le
      refine le_of_mul_le_mul_right ?_ hb
      calc r ^ L * A.idealNorm (powDivIdeal D L n) w * A.idealNorm (powDivIdeal D L ns) w
          = (r ^ L * A.idealNorm (powDivIdeal D L ns) w) * A.idealNorm (powDivIdeal D L n) w := by ring
        _ ≤ A.idealNorm (weightedPowIdeal t W₁ d L ns) w * A.idealNorm (powDivIdeal D L n) w := mul_le_mul_of_nonneg_right h hbn
        _ ≤ A.idealNorm (weightedPowIdeal t W₁ d L n) w * A.idealNorm (powDivIdeal D L ns) w := hunif n hn w hw

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial

end BallRadiusPrincipal

section LocalMonomialConclusion

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LocalConclusionMonomial
universe u

namespace LocalConclusionMonomial
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isOpenIn_self {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W := by
  refine ⟨le_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  have hR' := hR
  rw [hWs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, fun R' hR' => ?_⟩
  rw [hWs]
  exact Set.mem_biUnion hA hR'

theorem isStable_integralClosureIdeal_and_normalizedBlowup_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFC : BallAppending.FamilyHypotheses k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) :
    A.IsStable (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) ∧ IsStrictlyStable A.c A.space (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) ∧ normalizedBlowup A.space (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal I) = normalizedBlowup A.space I := by
  have hInv : IsStable A.c A.space I := ⟨hI.1.1, hI.1.2.1, hI.2⟩
  have hEqv : IsEquivariant A.c A.space := (hFC.chainProperties.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv hInv).1
  have hS := (hFC.stability.icl_rad A.c A.F.var A.F.inv hEqv hInv).1
  have hQ := (hL.model.qops (hL.model.self A.F).1 (isOpenIn_self A.F.var) hI.1 hI.1).2.2.2.1
  refine ⟨⟨hQ, fun m hm => ((hFC.stability.sinv A.c A.F.var A.F.inv).1 hS).1.2.2 m hm⟩, hS, ?_⟩
  exact hL.nbl2.icl A.F.var hQ.1 hI.1.1 (fun R _ => hL.icl.span.2.2.2)

theorem isLogRefinement_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s₁ s₂ : IdealSheaf k K}
    (he : normalizedBlowup F.X s₁ = normalizedBlowup F.X s₂) (h : IsLogRefinement F s s₂) : IsLogRefinement F s s₁ :=
  fun w hw R S hR hS => h w hw R S hR ⟨he ▸ hS.1, hS.2⟩

theorem isPrincipalAtCenter_congr {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s₁ s₂ J : IdealSheaf k K}
    {w : GlobalPresentations.SeminormPoint k K} (he : normalizedBlowup F.X s₁ = normalizedBlowup F.X s₂) (h : IsPrincipalAtCenter F s₂ J w) : IsPrincipalAtCenter F s₁ J w := by
  obtain ⟨R, hR, hp⟩ := h
  exact ⟨R, ⟨he ▸ hR.1, hR.2⟩, hp⟩
end LocalConclusionMonomial

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem localConclusionMonomial_of_gaussExtensionProperties (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hG : GaussExtensionProperties k)
    (hGC : GaussPointsOfCubes k) (hCubeUniqueUpToRelabelling : CubeUniqueUpToRelabelling k) (hCB : NormConstantOnBallIff k) (hRF : RhoCriteria k) (hDE : BallFamilies.ExistsIdealOfDerivativeNorm k) : LocalConclusionMonomial k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin ⟨r₀, hr₀, ζ₀, h₀, hSA₀⟩
  refine ⟨ι, inferInstance, fun _ => 1, r₀, fun a => ⟨one_pos, by simpa using (hin.rng r₀ hr₀ a).1,
    (hin.rng r₀ hr₀ a).2⟩, ?_⟩
  intro AU B iU u jc jU hsq
  obtain ⟨W₀, hW₀, hup⟩ := exists_isInvariantUnderUnitBall_of_isGaussExtension hFL hG hGC hCubeUniqueUpToRelabelling hin hr₀ h₀ hSA₀ hsq
  have ht : B.IsStable (pullbackIdeal jc Ac.space Ξ) := (hFL.cubeProperties Ac B jc ι _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  have hJ : B.IsStable (pullbackIdeal (jc.comp ic) A₀.space J₀) :=
    (hFL.cubeProperties A₀ B (jc.comp ic) (ι ⊕ ι) _ _ hsq.B0).2.2.2.1 J₀ hin.stJ
  obtain ⟨W₁', hW₁', hW₁'ref, hW₁'pr⟩ := hC.see.step B W₀ _ hW₀ ht
  obtain ⟨hW₁, hS₁, he₁⟩ := isStable_integralClosureIdeal_and_normalizedBlowup_eq hL hFC B hW₁'
  have hW01 : IsLogRefinement B.F W₀ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') := isLogRefinement_congr he₁ hW₁'ref
  obtain ⟨ν, hν⟩ := hC.bound B.K B.j B.F _ _ ht.1 hW₁.1
  have hDE' := fun n => hDE B (pullbackIdeal jc Ac.space Ξ) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') n ht hW₁ hS₁
  choose D d hDSt hDd using hDE'
  have hlst := isStable_of_mem_principalizedIdeals hC B d ht hW₁ hJ hDSt ν
  obtain ⟨W, hW, hWref, hWpr⟩ := hC.see.step B (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') _ hW₁ (isStable_prodIdeal hC B _ hlst)
  refine ⟨W, hW, fun r hr ζ hζ => ?_⟩
  obtain ⟨hζt, hSA0⟩ := hup r hr ζ hζ
  have hSA1 : IsInvariantUnderUnitBall B (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal W₁') ζ := isInvariantUnderUnitBall_of_isLogRefinement hC B hW₀.1 hW₁.1 hζt hW01 hSA0
  have hSA : IsInvariantUnderUnitBall B W ζ := isInvariantUnderUnitBall_of_isLogRefinement hC B hW₁.1 hW.1 hζt hWref hSA1
  have hpr := hWpr ζ hζt (hSA1.2 _ (isStable_prodIdeal hC B _ hlst).1)
  refine ⟨hSA.1, ?_, fun hrQ => ?_⟩
  · obtain ⟨R, hRc, hRp⟩ := hpr
    exact ⟨R, hRc, isPrincipalAt_of_isPrincipalAt_prodIdeal hC B hW.1 hRc.1 _ hlst hRp _ List.mem_cons_self⟩
  · exact hasBallRadius_of_isPrincipalAtCenter hL hC hCB hRF B ht hW₁ hW hJ hDSt hν hDd hWref hζt
      (isLogRegularAtCenter_pullbackIdeal_of_isGaussExtension hL hFL hG hin hr₀ hsq hrQ hζt hζ) hSA1.1
      (isPrincipalAtCenter_congr he₁ (hW₁'pr ζ hζt (hSA0.2 _ ht.1))) hpr
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end LocalMonomialConclusion
