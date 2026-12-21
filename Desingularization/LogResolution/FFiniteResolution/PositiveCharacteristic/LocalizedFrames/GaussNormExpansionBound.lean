module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundSpaceRestriction

@[expose] public section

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
