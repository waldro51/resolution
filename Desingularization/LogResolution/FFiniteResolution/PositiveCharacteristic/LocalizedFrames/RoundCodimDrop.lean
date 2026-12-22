module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundSpaceRestriction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealPullback
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealStability
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RescaledQuotientSeries
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsIntegralClosure
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DominationSpectrum

@[expose] public section

section GaussNormExpansionBound

section BoundedMoveIdealNorm

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {z : Subalgebra k K} {u : SeminormPoint k K}
  (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)

theorem isBoundedMove_mul_of_mem_mulIdeal (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {X Y : IdealSheaf k K} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (hX : ∀ x ∈ X R₀, IsBoundedMove z u τ t₁ x) (hY : ∀ y ∈ Y R₀, IsBoundedMove z u τ t₂ y) :
    ∀ f ∈ mulIdeal X Y R₀, IsBoundedMove z u τ (t₁ * t₂) f := by
  apply isBoundedMove_of_mem_spanIn τ FC hN hu hR₀ (mul_nonneg h₁ h₂)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact isBoundedMove_mul τ FC hN hu (hX x hx) (hY y hy)

theorem isBoundedMove_max_of_mem_addIdeal (FC : FamilyHypotheses k) (hN : IsNoetherianRing z) (hu : u.HasCenterOn z) {R₀ : Subalgebra k K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {X Y : IdealSheaf k K} {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁)
    (hX : ∀ x ∈ X R₀, IsBoundedMove z u τ t₁ x) (hY : ∀ y ∈ Y R₀, IsBoundedMove z u τ t₂ y) :
    ∀ f ∈ addIdeal X Y R₀, IsBoundedMove z u τ (max t₁ t₂) f := by
  apply isBoundedMove_of_mem_spanIn τ FC hN hu hR₀ (le_max_of_le_left h₁)
  rintro x (hx | hx)
  · exact isBoundedMove_mono τ (le_max_left _ _) (hX x hx)
  · exact isBoundedMove_mono τ (le_max_right _ _) (hY x hx)

theorem isBoundedMove_toFun_of_expansion_eq_C (hu : u.HasCenterOn z) {x t : K} (hx : x ∈ z) (h : τ t = C x) : IsBoundedMove z u τ (u.v x) t := by
  classical
  have hv0 : u.v 0 = 0 := (u.supp 0 u.R.zero_mem).2 (fun h => h.2.1 rfl)
  refine ⟨?_, ?_⟩
  · intro d
    rw [h, coeff_C]
    split_ifs
    · exact hx
    · exact z.zero_mem
  · unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
    apply ciSup_le
    intro d
    rw [h, coeff_C]
    split_ifs
    · exact le_rfl
    · rw [hv0]
      exact u.nonneg x
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem isBoundedMove_idealNorm_of_ballSup_le (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) (hcube : IsCubeOneVariable A B i T N)
    {s : IdealSheaf k A.K} (hs : A.IsStable s) {V : BirationalSpace k A.K} (hVs : V ⊆ normalizedBlowup A.space s) {y : Subalgebra k A.K} (hyV : y ∈ V)
    {p : LocalPresentation k B.K} (hp : IsBallPresentation i A.boundaryIdeal y ![T] T p)
    {z : Subalgebra k B.K} (hzPt : BirationalSubalgebras.IsPoint z) (hyz : Dominates z (y.map i)) (hTz : T ∈ z)
    {u : SeminormPoint k B.K} (huz : u.HasCenterOn z) {w : SeminormPoint k A.K} (hr : IsRestriction i u w) (hw : w ∈ A.F.tube A.space)
    (hΛ1 : u.v T ≤ 1)
    {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) (hR₀z : Dominates z R₀) {R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ A.space)
    (h01 : Dominates R₀ (R₁.map i)) {t : IdealSheaf k A.K} (ht : A.IsStable t) (hbd : ballSup A.F s t (u.v T) w ≤ A.idealNorm t w) :
    ∀ x ∈ t R₁, IsBoundedMove z u p.τ (A.idealNorm t w) (i x) := by
  intro x hx
  have hyPt : BirationalSubalgebras.IsPoint y := isPoint_of_mem_variety L.var (L.normalizedBlowup.var A.F.var hs.1.1).1 (hVs hyV)
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := (L.base.pt hzPt).1
  obtain ⟨c, τ₀, e, hτ0, hτT, hkeep, hcoef⟩ := exists_logTaylor_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have hy1 := dominates_of_dominates_map L (hVs hyV) hzl hyz hR₁ (dominates_trans hR₀z h01)
  have hxR₁ : x ∈ R₁ := apply_subset_of_isCoherentIdeal L A.F.var ht.1.1 hR₁ hx
  refine ⟨hasCoeffsIn_expansion_of_mem_dominated L FC Fm hcube (hVs hyV) hyPt hp hzPt hyz hR₀ hR₀z (i x)
    (h01.1 ((map_mem_map_iff (i := i)).2 hxR₁)), ?_⟩
  have hCn : IsCenterOnBlowup A.F s w y := ⟨hVs hyV, hasCenter_of_isRestriction hr huz hyz⟩
  have htay := (C.taylor A.K A.j A.F s t hs.1 ht.1 w hw y hCn c τ₀ hτ0 hτT).2 (u.v T) (u.nonneg T) hΛ1
  have hxp : x ∈ pullback A.space t y := mem_spanIn_of_mem ⟨R₁, hR₁, hy1, hx⟩
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
  apply ciSup_le
  intro d
  have hcy := hkeep x (hy1.1 hxR₁) (Finsupp.equivMapDomain e d)
  have hciz : i (coeff (Finsupp.equivMapDomain e d) (τ₀ x)) ∈ z := hyz.1 ((map_mem_map_iff (i := i)).2 hcy)
  rw [hcoef, u.mul _ (u.R.pow_mem (huz.1 hTz) _) _ (huz.1 hciz), toFun_pow u (huz.1 hTz), ← hr.2]
  have := htay.1 x hxp (Finsupp.equivMapDomain e d)
  rw [degree_equivMapDomain] at this
  rw [mul_comm]
  exact this.trans hbd
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end BoundedMoveIdealNorm

section GaussNormExpansionBound

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem gaussNorm_expansion_le_idealNorm_roundIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) (hcube : IsCubeOneVariable A B i T N)
    {s H a b c : IdealSheaf k A.K} {V : BirationalSpace k A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ roundSpace A B i T s V a b c M, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p →
      ∀ u ∈ B.F.tube {z}, ∀ R₀ ∈ B.space, Dominates z R₀ → ∀ f ∈ roundIdeal A B i T s a b c M R₀,
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm (roundIdeal A B i T s a b c M) u := by
  intro z hz y hyV hyz p hp u hu R₀ hR₀ hR₀z f hf
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  obtain ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, hwall, hnT⟩ := exists_isRestriction_of_mem_tube_roundSpace L Fm C hcube hrad hz hu
  have hJ := isStable_roundIdeal Fm C hcube hs ha hb hc M
  have hzPt : BirationalSubalgebras.IsPoint z := isPoint_of_mem_variety L.var (L.normalizedBlowup.var B.F.var hJ.1.1).1 hz.1
  have hN : IsNoetherianRing z := (L.base.pt hzPt).2.2.2.1
  have hCn : IsCenterOnBlowup A.F s w y := ⟨hrad.op.1 hyV, hasCenter_of_isRestriction hr huz hyz⟩
  have hwV : w ∈ A.F.tube V := ⟨hw.1, hw.2.1, y, hyV, hCn.2⟩
  obtain ⟨hΛ1, hBa, hBb, hBc, -⟩ := hrad.num w hwV (u.v T) (u.nonneg T) hwall
  have hGd : IsLogRegularAtCenter A.F s w := ⟨y, hCn, hrad.good y hyV⟩
  have hPr : IsPrincipalAtCenter A.F s s w := ⟨y, hCn, (L.normalizedBlowup.var A.F.var hs.1.1).2.2.1 y (hrad.op.1 hyV)⟩
  have hsee := C.cn.pr_see A.pp hs.1 hs.1 hw hGd hPr
  have hnum := C.num A.K A.j A.F s s hs.1 hs.1 w hw
  have hBs : ballSup A.F s s (u.v T) w ≤ A.idealNorm s w :=
    ((hnum.2 hGd).2.2.2.2.2.2.2.1 _ _ (u.nonneg T) hΛ1 le_rfl).trans ((hnum.1.1 hsee).2)
  obtain ⟨R₁, hR₁, h01⟩ := exists_dominates_map_of_isCubeOneVariable hcube R₀ hR₀
  have hR₀l : BirationalSubalgebras.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_variety L.base L.var B.F.var hR₀
  have hkeep := hasCoeffsIn_expansion_of_mem_dominated L FC Fm hcube (hrad.op.1 hyV)
    (isPoint_of_mem_variety L.var (L.normalizedBlowup.var A.F.var hs.1.1).1 (hrad.op.1 hyV)) hp hzPt hyz hR₀ hR₀z
  have hwA : ∃ R ∈ A.space, w.HasCenterOn R := hw.2.2
  have hnn : ∀ t : IdealSheaf k A.K, A.IsStable t → 0 ≤ A.idealNorm t w := fun t ht =>
    (L.valuation_point.norm_ops A.F.var ht.1.1 ht.1.1 hwA).2.2.2.2.1
  have hP : ∀ t : IdealSheaf k A.K, A.IsStable t → ballSup A.F s t (u.v T) w ≤ A.idealNorm t w →
      ∀ x ∈ pullbackIdeal i A.space t R₀, IsBoundedMove z u p.τ (A.idealNorm t w) x := by
    intro t ht hbd x hx
    rw [pullbackIdeal_apply_eq_spanIn_image L.var A.F.var hR₁ hR₀l h01] at hx
    refine isBoundedMove_of_mem_spanIn p.τ FC hN huz hkeep (hnn t ht) ?_ x hx
    rintro _ ⟨x, hx, rfl⟩
    exact isBoundedMove_idealNorm_of_ballSup_le L Fm C FC hcube hs hrad.op.1 hyV hp hzPt hyz hTz huz hr hw hΛ1 hR₀ hR₀z hR₁ h01 ht hbd x hx
  have hbc : ∀ x ∈ pullbackIdeal i A.space (mulIdeal b c) R₀, IsBoundedMove z u p.τ (A.idealNorm b w * A.idealNorm c w) x := by
    rw [pullbackIdeal_mulIdeal L.var A.F.var hR₁ hR₀l h01]
    exact isBoundedMove_mul_of_mem_mulIdeal p.τ FC hN huz hkeep (hnn b hb) (hnn c hc) (hP b hb hBb) (hP c hc hBc)
  have habc : ∀ x ∈ pullbackIdeal i A.space (mulIdeal a (mulIdeal b c)) R₀, IsBoundedMove z u p.τ (A.idealNorm a w * (A.idealNorm b w * A.idealNorm c w)) x := by
    rw [pullbackIdeal_mulIdeal L.var A.F.var hR₁ hR₀l h01]
    exact isBoundedMove_mul_of_mem_mulIdeal p.τ FC hN huz hkeep (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)) (hP a ha hBa) hbc
  have hTM : ∀ x ∈ principalIdeal (T ^ M) R₀, IsBoundedMove z u p.τ (u.v (T ^ M)) x := by
    intro x hx
    refine isBoundedMove_of_mem_spanIn p.τ FC hN huz hkeep (u.nonneg _) ?_ x hx
    rintro _ rfl
    refine isBoundedMove_toFun_of_expansion_eq_C p.τ huz (Subalgebra.pow_mem _ hTz M) ?_
    rw [map_pow, ← hp.1, p.apply_radius, hp.1, map_pow]
  have hwallB : ∀ x ∈ wallIdeal i A.space T M a b R₀,
      IsBoundedMove z u p.τ (max (u.v (T ^ M) * A.idealNorm b w) (A.idealNorm a w)) x :=
    isBoundedMove_max_of_mem_addIdeal p.τ FC hN huz hkeep (mul_nonneg (u.nonneg _) (hnn b hb))
      (isBoundedMove_mul_of_mem_mulIdeal p.τ FC hN huz hkeep (u.nonneg _) (hnn b hb) hTM (hP b hb hBb)) (hP a ha hBa)
  have hall := isBoundedMove_mul_of_mem_mulIdeal p.τ FC hN huz hkeep (hnn s hs)
    (mul_nonneg (mul_nonneg (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)))
      (le_max_of_le_right (hnn a ha))) (hP s hs hBs)
    (isBoundedMove_mul_of_mem_mulIdeal p.τ FC hN huz hkeep (mul_nonneg (hnn a ha) (mul_nonneg (hnn b hb) (hnn c hc)))
      (le_max_of_le_right (hnn a ha)) habc hwallB) f hf
  refine hall.2.trans (le_of_eq ?_)
  have hcen : ∃ R ∈ B.space, u.HasCenterOn R := ⟨R', hR', hasCenter_of_dominates huz hd⟩
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  have nmul : ∀ {I J}, B.IsStable I → B.IsStable J → idealNorm B.F.X (mulIdeal I J) u = idealNorm B.F.X I u * idealNorm B.F.X J u :=
    fun hI hJ => (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hcen).1
  have nadd : ∀ {I J}, B.IsStable I → B.IsStable J → idealNorm B.F.X (addIdeal I J) u = max (idealNorm B.F.X I u) (idealNorm B.F.X J u) :=
    fun hI hJ => (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hcen).2.1
  have amul : ∀ {I J}, A.IsStable I → A.IsStable J → idealNorm A.F.X (mulIdeal I J) w = idealNorm A.F.X I w * idealNorm A.F.X J w :=
    fun hI hJ => (L.valuation_point.norm_ops A.F.var hI.1.1 hJ.1.1 hwA).1
  have hbcS := (hA _ _ hb hc).1
  have habcS := (hA _ _ ha hbcS).1
  have hTb := (hops _ _ (isStable_principalIdeal_pow Fm C hcube M) (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb)).1
  have hwS := isStable_wallIdeal Fm C hcube ha hb M
  simp only [LocalizedFrame.idealNorm] at hnm hnT ⊢
  unfold roundIdeal
  rw [nmul (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hs) (hops _ _ (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube habcS) hwS).1, nmul (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube habcS) hwS]
  unfold wallIdeal
  rw [nadd hTb (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube ha), nmul (isStable_principalIdeal_pow Fm C hcube M) (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb), hnT,
    hnm s hs.1.1, hnm _ habcS.1.1, hnm a ha.1.1, hnm b hb.1.1, amul ha hbcS, amul hb hc,
    toFun_pow u (huz.1 hTz)]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end GaussNormExpansionBound

end GaussNormExpansionBound

section LogRegularOfUnit

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isLogRegular_of_isUnitIn (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K} {H a b c : IdealSheaf k A.K} {M e : ℕ}
    (hcube : IsCubeOneVariable A B i T N) (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ roundSpace A B i T s V a b c M, IsUnitIn z T → IsLogRegular B.boundaryIdeal z ∧
      ∃ u ∈ B.F.tube B.space, ∃ y', u.HasCenterOn z ∧ IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' ∧ IsLogBlowupPoint B.boundaryIdeal y' z := by
  intro z hz hU
  have st := hrad.st
  have stA := (C.see.st A).2.2
  have stB := (C.see.st B).2.2
  have hq := (isStable_roundIdeal Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 M).1
  have hmod : B.F.IsNormalizedBlowup (normalizedBlowup B.space (roundIdeal A B i T s a b c M)) := L.model.isModel_normalizedBlowup (L.model.self B.F).1 hq
  obtain ⟨⟨u, tB, -, hcz⟩, -⟩ := L.model.surj hmod hz.1
  have hcn : IsCenterOnBlowup B.F (roundIdeal A B i T s a b c M) u z := ⟨hz.1, hcz⟩
  have hT : u.v T = 1 :=
    le_antisymm (hcz.2 T hU.1).1 (not_lt.1 fun h => (hcz.2 T hU.1).2.1 h hU)
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (PullbackIdeals.mem_roundSpace_iff_exists_isOverWall L Fm C hcube hrad tB hcn).1 hz
  obtain ⟨-, -, -, -, -, -, -, -, ps, -⟩ :=
    PullbackIdeals.isPrincipalAt_of_isCenterOnModel_roundIdeal L Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 hcn
  have hwq : (1 : ℝ) ^ M * A.idealNorm b w₀ = A.idealNorm a w₀ := by rw [← hT]; exact hwall₀.2.2.2
  obtain ⟨⟨y, hcy, pya⟩, ⟨yb, hcyb, pyb⟩, ⟨yc, hcyc, pyc⟩⟩ :=
    (hrad.num w₀ hw₀V 1 zero_le_one hwq).2.2.2.2.2.2 rfl
  have uq := C.cn.ex st.1.1 hwall₀.2.1
  obtain rfl : yb = y := uq.unique hcyb hcy
  obtain rfl : yc = yb := uq.unique hcyc hcy
  have stbc := (stA _ _ st.2.2.2.1 st.2.2.2.2).1
  have pybc := (C.cn.pr_mul st.1.1 st.2.2.2.1.1 st.2.2.2.2.1 hcy.1).2 ⟨pyb, pyc⟩
  have pyabc := (C.cn.pr_mul st.1.1 st.2.2.1.1 stbc.1 hcy.1).2 ⟨pya, pybc⟩
  have qs := RoundOnCube.isStable_pullbackIdeal Fm hcube st.1
  have gdw : IsLogRegularAtCenter A.F s w₀ := by
    obtain ⟨y₀, hy₀V, hcy₀⟩ := hw₀V.2.2
    exact ⟨y₀, ⟨hrad.op.1 hy₀V, hcy₀⟩, hrad.good y₀ hy₀V⟩
  obtain ⟨y', hcy', gy'⟩ := (Fm.cubeGood A B i Unit (fun _ => T) (fun _ => N) hcube s st.1.1 u tB w₀
    hwall₀.2.2.1 gdw).1
  obtain ⟨w₁, -, hr1, -, -, hdom⟩ := (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube).2.2.2.2.2.2.1 u tB
  have ew := RoundOnCube.isRestriction_unique hr1 hwall₀.2.2.1
  subst ew
  have dyy := hdom s st.1.1 yc y' hcy hcy'
  have hly := L.valuation_point.cen_loc hcy.2
  have hly' := L.valuation_point.cen_loc hcy'.2
  have hy := RoundOnCube.exists_dominates_of_mem_normalizedBlowup hcy.1
  have hy' := RoundOnCube.exists_dominates_of_mem_normalizedBlowup hcy'.1
  obtain ⟨R3, h3, d3⟩ := hy'
  have qa := RoundOnCube.isStable_pullbackIdeal Fm hcube st.2.2.1
  have qb := RoundOnCube.isStable_pullbackIdeal Fm hcube st.2.2.2.1
  have qabc := RoundOnCube.isStable_pullbackIdeal Fm hcube (RoundOnCube.isStable_mulIdeal_mulIdeal C st.2.2.1 st.2.2.2.1 st.2.2.2.2)
  have qT : B.IsStable (principalIdeal (T ^ M)) := by
    rw [RoundOnCube.principalIdeal_pow]; have hT' := RoundOnCube.isStable_principalIdeal Fm hcube; exact (stB _ _ hT' hT').2.2 M
  have q1 := (stB _ _ qT qb).1
  have pa' := RoundOnCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pya
  have pabc' := RoundOnCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyabc
  have pb' := RoundOnCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyb
  have pT' := RoundOnCube.isPrincipalAt_pullback_principalIdeal_pow (T := T) L hly' h3 d3 M
  have p1' := (C.cn.pr_mul qs.1 qT.1 qb.1 hcy'.1).2 ⟨pT', pb'⟩
  have ps' : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space s)) y' :=
    (C.cn.dom qs.1 qs.1 tB hcy' hcy').1 ⟨le_rfl, subset_rfl⟩
  obtain ⟨ms, hms, hS, -⟩ := C.cn.pr_mono qs.1 qs.1 hcy'.1 ps'
  obtain ⟨mc, hmc, hC, -⟩ := C.cn.pr_mono qs.1 qabc.1 hcy'.1 pabc'
  obtain ⟨m1, hm1, h1, -⟩ := C.cn.pr_mono qs.1 q1.1 hcy'.1 p1'
  obtain ⟨ma, hma, hA, -⟩ := C.cn.pr_mono qs.1 qa.1 hcy'.1 pa'
  have hround := RoundOnCube.pullback_roundIdeal_eq_spanIn L hly' ⟨R3, h3, d3⟩ hS hC h1 hA
  have dzy' : Dominates z y' := (C.cn.dom qs.1 hq tB hcy' hcn).2 ps
  have lb1 : IsLogBlowupPoint B.boundaryIdeal y' z := by
    refine C.lb.mono (T := {ms * (mc * m1), ms * (mc * ma)}) qs.1 hq tB hcy' hcn dzy' ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hms (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hmc hm1)
      · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hms (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hmc hma)
    · rw [hround]; exact L.icl.span.2.1
  exact ⟨(C.lb.good B.pp qs.1 hq tB hcy' hcn gy' lb1).1, u, tB, y', hcz, hcy', lb1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end LogRegularOfUnit

section BallPresentation

open MvPowerSeries Filter Topology
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

theorem exists_one_le_mul_pow_eq_of_lt_one (D : ℕ → ℝ) (B : ℝ → ℝ) (ν : ℕ) {Λ : ℝ} (h0 : 0 ≤ Λ) (h1 : Λ < 1)
    (hD0 : 0 ≤ D 0) (hmono : Monotone D) (hν : ∀ n, ν ≤ n → D n = D ν)
    (hle : ∀ r, 0 ≤ r → r ≤ 1 → ∀ n, D n * r ^ n ≤ B r)
    (hex : ∀ r, 0 ≤ r → r ≤ 1 → ∃ n, D n * r ^ n = B r)
    (hst : ∀ r, Λ < r → r ≤ 1 → B Λ < B r) : ∃ n, 1 ≤ n ∧ D n * Λ ^ n = B Λ := by
  by_contra hno
  push Not at hno
  have hlt : ∀ n, 1 ≤ n → D n * Λ ^ n < B Λ := fun n hn =>
    lt_of_le_of_ne (hle Λ h0 h1.le n) (hno n hn)
  obtain ⟨n₀, hn₀⟩ := hex Λ h0 h1.le
  have hn0 : n₀ = 0 := by
    by_contra h
    exact hno n₀ (Nat.one_le_iff_ne_zero.2 h) hn₀
  subst hn0
  simp only [pow_zero, mul_one] at hn₀
  have hev : ∀ᶠ r in 𝓝 Λ, ∀ n ∈ Finset.Icc 1 ν, D n * r ^ n < B Λ := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hc : Continuous fun r : ℝ => D n * r ^ n := continuous_const.mul (continuous_pow n)
    exact hc.continuousAt.eventually_lt continuousAt_const (hlt n (Finset.mem_Icc.1 hn).1)
  have hev2 : ∀ᶠ r in 𝓝[>] Λ, (Λ < r ∧ r ≤ 1) ∧ ∀ n ∈ Finset.Icc 1 ν, D n * r ^ n < B Λ := by
    refine Filter.Eventually.and ?_ (nhdsWithin_le_nhds hev)
    have : ∀ᶠ r in 𝓝 Λ, r < 1 := eventually_lt_nhds h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with r hr hr1
    exact ⟨hr, hr1.le⟩
  obtain ⟨r, ⟨hΛr, hr1⟩, hsm⟩ := hev2.exists
  have hr0 : 0 ≤ r := h0.trans hΛr.le
  obtain ⟨n, hn⟩ := hex r hr0 hr1
  have hB := hst r hΛr hr1
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [pow_zero, mul_one] at hn
    linarith
  by_cases hnν : n ≤ ν
  · have := hsm n (Finset.mem_Icc.2 ⟨hnpos, hnν⟩)
    linarith
  · push Not at hnν
    have hDn : D n = D ν := hν n hnν.le
    have hDν0 : 0 ≤ D ν := hD0.trans (hmono (Nat.zero_le _))
    have hpow : r ^ n ≤ r ^ ν := pow_le_pow_of_le_one hr0 hr1 hnν.le
    have h2 : D n * r ^ n ≤ D ν * r ^ ν := by
      rw [hDn]
      exact mul_le_mul_of_nonneg_left hpow hDν0
    rcases Nat.eq_zero_or_pos ν with hν0 | hνpos
    · rw [hν0, pow_zero, mul_one] at h2
      linarith
    · have := hsm ν (Finset.mem_Icc.2 ⟨hνpos, le_rfl⟩)
      linarith

theorem ne_zero_and_mul_pow_eq_of_le {a Dn BΛ Λ : ℝ} {m n : ℕ} (h0 : 0 ≤ Λ) (h1 : Λ < 1) (hn : 1 ≤ n) (hDpos : 0 < Dn)
    (heq : Dn * Λ ^ n = BΛ) (hm : m ≤ n) (ha : a = Dn) (hle : a * Λ ^ m ≤ BΛ) : m ≠ 0 ∧ a * Λ ^ m = BΛ := by
  subst ha
  refine ⟨?_, le_antisymm hle ?_⟩
  · rintro rfl
    have hp : Λ ^ n < 1 := pow_lt_one₀ h0 h1 (by omega)
    rw [pow_zero, mul_one] at hle
    nlinarith
  · rw [← heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1.le hm) hDpos.le

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

theorem exists_isBallPresentation_of_isLogRegular (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsAlgIndepGenerators i ![T]) (π : IdealSheaf k K) {y : Subalgebra k K} (hgood : IsLogRegular π y)
    (hPt : BirationalSubalgebras.IsPoint y) (hπ : π y ⊆ y) : ∃ p, IsBallPresentation i π y ![T] T p := by
  have BF := ExistsRoundCodimDrop.ballTranslationProperties L FC
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (BF.pt π y cy hPt hπ (BallPresentationCoeffInvariant.exists_mem_ne_zero_of_logCoordinates L.monomialsMemMono hPt hπ cy)).1
  obtain ⟨p'', e'', hb'', -, -⟩ := BF.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
  exact ⟨p'', (BF.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentations

end BallPresentation

section BallPresentationCoeff

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem idealNorm_principalIdeal_pow_mul_pullbackIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s H a b c : IdealSheaf k A.K}
    {V : BirationalSpace k A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) {z : Subalgebra k B.K}
    (hz : z ∈ roundSpace A B i T s V a b c M) {u : SeminormPoint k B.K} (hu : u ∈ B.F.tube {z}) {w : SeminormPoint k A.K}
    (hr : IsRestriction i u w) : B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c)) u = u.v T ^ e * A.idealNorm c w := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  obtain ⟨R', hR', hd, huB, huz, hTz, w', -, hr', hnm, -, -⟩ := exists_isRestriction_of_mem_tube_roundSpace L Fm C hcube hrad hz hu
  obtain rfl := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PullbackIdeals.eq_of_isRestriction hr hr'
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  have hJ := isStable_principalIdeal_pow Fm C hcube e
  have hJr := isStable_roundIdeal Fm C hcube hs ha hb hc M
  have hT : B.idealNorm (principalIdeal (T ^ e)) u = u.v T ^ e :=
    (idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz e)).trans
      (toFun_pow u (huz.1 hTz) e)
  unfold LocalizedFrame.idealNorm at hT hnm ⊢
  rw [(L.valuation_point.norm_ops B.F.var hJ.1.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hc).1.1 huB.2.2).1, hT, hnm c hc.1.1]
end

theorem exists_isBallPresentation_coeff_eq_idealNorm (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) {A B : LocalizedFrame k} {i T N s V H a b c M e}
    (hcube : IsCubeOneVariable A B i T N) (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ roundSpace A B i T s V a b c M, ∀ u ∈ B.F.tube {z}, u.v T < 1 → ∃ y ∈ V, Dominates z (y.map i) ∧ ∃ f ∈ y,
      (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c)) u') ∧
      ∃ p, IsBallPresentation i A.boundaryIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
        u.v (coeff d (p.τ (i f))) = B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c)) u := by
  intro z hz u hu hΛ1
  obtain ⟨hs, hH, -, -, -⟩ := hrad.st
  have hVs : V ⊆ normalizedBlowup A.space s := hrad.op.1
  obtain ⟨y, hyV, hyz⟩ := hz.2.1
  have hyPt : BirationalSubalgebras.IsPoint y := isPoint_of_mem_variety L.var (L.normalizedBlowup.var A.F.var hs.1.1).1 (hVs hyV)
  have hgood : IsLogRegular A.boundaryIdeal y := hrad.good y hyV
  have hπy : A.boundaryIdeal y ⊆ y := ExistsSimultaneousSlices.pullback_subset A.F A.F.idl y
  obtain ⟨p, hp⟩ := BallPresentations.exists_isBallPresentation_of_isLogRegular L FC i (BallFamilies.ExistsBallFamily.isAlgIndepGenerators_of_cube hcube) A.boundaryIdeal hgood hyPt hπy
  obtain ⟨cc, τ₀, eq, hτ0, hτT, hkeep, hcoef⟩ := exists_logTaylor_of_isBallPresentation L FC i A.boundaryIdeal hyPt hp
  have at_pt : ∀ u' ∈ B.F.tube {z}, ∃ w', IsRestriction i u' w' ∧ w' ∈ A.F.tube A.space ∧ w' ∈ A.F.tube V ∧
      IsCenterOnBlowup A.F s w' y ∧ IsLogRegularAtCenter A.F s w' ∧ u'.v T ^ M * A.idealNorm b w' = A.idealNorm a w' ∧ u'.HasCenterOn z ∧ T ∈ z ∧
      B.idealNorm (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c)) u' = u'.v T ^ e * A.idealNorm c w' := by
    intro u' hu'
    obtain ⟨-, -, -, -, huz, hTz, w', hw', hr', -, hwall, -⟩ := exists_isRestriction_of_mem_tube_roundSpace L Fm C hcube hrad hz hu'
    have cy : w'.HasCenterOn y := hasCenter_of_isRestriction hr' huz hyz
    exact ⟨w', hr', hw', ⟨hw'.1, hw'.2.1, y, hyV, cy⟩, ⟨hVs hyV, cy⟩, ⟨y, ⟨hVs hyV, cy⟩, hgood⟩, hwall, huz, hTz,
      idealNorm_principalIdeal_pow_mul_pullbackIdeal L Fm C hcube hrad hz hu' hr'⟩
  obtain ⟨w, hr, hw, hwV, hCn, hGd, hwall, huz, hTz, hnmE⟩ := at_pt u hu
  have hΛ0 : 0 ≤ u.v T := u.nonneg T
  have hnum := hrad.num w hwV (u.v T) hΛ0 hwall
  obtain ⟨ν, hν⟩ := C.bound A.K A.j A.F s H hs.1 hH.1
  obtain ⟨hD0, hpos, hmono, hDle, -, -, hBsr, -, -, -⟩ := (C.num A.K A.j A.F s H hs.1 hH.1 w hw).2 hGd
  have hνw := hν w hw hGd
  have hνc : ∀ n, ν ≤ n → maxDerivNorm A.F s H n w = maxDerivNorm A.F s H ν w := fun n hn =>
    le_antisymm ((hDle n).trans hνw.symm.le) (hmono hn)
  have hD0p : 0 < maxDerivNorm A.F s H 0 w := by rw [hD0]; exact hpos
  obtain ⟨n, hn1, hnΛ⟩ := BallPresentations.exists_one_le_mul_pow_eq_of_lt_one (fun n => maxDerivNorm A.F s H n w) (fun r => ballSup A.F s H r w) ν hΛ0 hΛ1
    hD0p.le hmono hνc (fun r h0 h1 => (hBsr r h0 h1).1) (fun r h0 h1 => (hBsr r h0 h1).2)
    (fun r h0 h1 => hnum.2.2.2.2.2.1 r h0 h1)
  have htay := C.taylor A.K A.j A.F s H hs.1 hH.1 w hw y hCn cc τ₀ hτ0 hτT
  obtain ⟨f, hf, d₀, hd₀n, hd₀v⟩ := (htay.1 n).2
  have hBle := (htay.2 (u.v T) hΛ0 hΛ1.le).1 f hf d₀
  have hDpos : 0 < maxDerivNorm A.F s H n w := hD0p.trans_le (hmono (Nat.zero_le n))
  obtain ⟨hdeg, hval⟩ := BallPresentations.ne_zero_and_mul_pow_eq_of_le hΛ0 hΛ1 hn1 hDpos hnΛ hd₀n hd₀v hBle
  have hfy : f ∈ y := ExistsSimultaneousSlices.pullback_subset A.F hH.1.1 y hf
  have hdd : Finsupp.equivMapDomain eq (Finsupp.equivMapDomain eq.symm d₀) = d₀ := by ext; simp
  refine ⟨y, hyV, hyz, f, hfy, ?_, p, hp, Finsupp.equivMapDomain eq.symm d₀, ?_, ?_⟩
  · intro u' hu'
    obtain ⟨w', hr', hw', hwV', hCn', hGd', hwall', -, -, hnmE'⟩ := at_pt u' hu'
    have htay' := C.taylor A.K A.j A.F s H hs.1 hH.1 w' hw' y hCn' cc τ₀ hτ0 hτT
    have h0 := (htay'.2 0 le_rfl zero_le_one).1 f hf 0
    have hdeg0 : Finsupp.degree (0 : (Fin cc.r ⊕ Fin cc.c ⊕ Fin cc.d) →₀ ℕ) = 0 := by simp
    rw [coeff_zero_eq_constantCoeff_apply, hτ0, hdeg0, pow_zero, mul_one, hr'.2 f] at h0
    have hnum' := hrad.num w' hwV' (u'.v T) (u'.nonneg T) hwall'
    have hmonoR := ((C.num A.K A.j A.F s H hs.1 hH.1 w' hw').2 hGd').2.2.2.2.2.2.2.1 0 (u'.v T) le_rfl
      (u'.nonneg T) hnum'.1
    rw [hnmE']
    calc u'.v (i f) ≤ ballSup A.F s H 0 w' := h0
      _ ≤ ballSup A.F s H (u'.v T) w' := hmonoR
      _ = A.idealNorm c w' * u'.v T ^ e := hnum'.2.2.2.2.1
      _ = u'.v T ^ e * A.idealNorm c w' := mul_comm _ _
  · intro h0
    apply hdeg
    rw [← hdd, h0]
    simp
  · rw [hcoef, hdd, hnmE, degree_equivMapDomain]
    have hc1 : coeff d₀ (τ₀ f) ∈ y := hkeep f hfy d₀
    have hc2 : i (coeff d₀ (τ₀ f)) ∈ u.R := huz.1 (hyz.1 ((map_mem_map_iff (i := i)).2 hc1))
    have hTu : T ∈ u.R := huz.1 hTz
    rw [u.mul _ (u.R.pow_mem hTu _) _ hc2, toFun_pow u hTu, ← hr.2, mul_comm, hval, hnum.2.2.2.2.1, mul_comm]
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end BallPresentationCoeff

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsRoundCodimDrop (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) : ExistsRoundCodimDrop k := by
  intro A B i T N s V H a b c M e m hcube hrad hcod
  obtain ⟨hs, hH, ha, hb, hc⟩ := hrad.st
  have hopen := roundSpace_isOpenIn_and_isCoveredByGradedCharts L Fm C hcube hrad
  have hSt := isStable_roundIdeal Fm C hcube hs ha hb hc M
  obtain ⟨F', c', hX, hloc, hpp⟩ := Fm.locEx B _ _ hSt hopen.1 ⟨⊤, hopen.2.2⟩ hopen.2.1
  have hset : IsBallLocalization A B i T N s V F' c' (roundIdeal A B i T s a b c M) :=
    ⟨hcube, hs, hrad.op, hrad.inv, hrad.good, hloc, fun z hz => by rw [hX] at hz; exact hz.2.1⟩
  obtain ⟨c₁, happ⟩ := Fm.ballEx A B i T N s V F' c' _ hset
    (fun z hz => gaussNorm_expansion_le_idealNorm_roundIdeal L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
    (fun z hz => isLogRegular_of_isUnitIn L Fm C FC hcube hrad z (by rw [hX] at hz; exact hz))
  refine ⟨F', c', c₁, ⟨hrad, hX, hpp, hset, happ⟩, ?_⟩
  have hESt : B.IsStable (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c)) :=
    ((C.see.st B).2.2 _ _ (isStable_principalIdeal_pow Fm C hcube e) (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hc)).1
  have hEpr : ∀ z ∈ F'.X, IsPrincipalAt (pullback B.space (mulIdeal (principalIdeal (T ^ e)) (pullbackIdeal i A.space c))) z := by
    intro z hz
    rw [hX] at hz
    have hz1 := hz.1
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
    have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
    rw [IsPrincipalAt, pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_mulIdeal (isDeterminedNear_principalIdeal _ _ _) (isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl _))]
    obtain ⟨g, hg⟩ := (isPrincipalAt_of_mem_normalizedBlowup_roundIdeal L Fm C hcube hs ha hb hc M hz.1).2.2.2.1
    exact ⟨_, mulIdeal_principalIdeal_pow_pullbackIdeal_eq e hg⟩
  exact Fm.ballCod A B i T N s V F' c' _ c₁ _ m hset happ hcod hESt.1 hEpr
    (by rw [hX]; exact ExistsRoundCodimDrop.exists_isBallPresentation_coeff_eq_idealNorm L Fm C FC hcube hrad)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
