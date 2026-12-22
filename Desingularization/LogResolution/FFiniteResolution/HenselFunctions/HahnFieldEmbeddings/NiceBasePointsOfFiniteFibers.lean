module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves

@[expose] public section

section ConnectedNilpotentSystem

open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FixingPairSubgroup Desingularization.AbsorbingWords.FixingPairSubgroups

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  [∀ i, IsUltrametricDist (E i)] [IsAlgClosed κ] {n : ℕ}
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1}
  {hN : NiceBasePoints ι₀ v} {hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ} {t : Fin n → K}
  {hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q}
  {y₀ : PointClassOver K v ι₀} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v} {hPg : HasResidueMap ι₀ P}

def fiberEquivSameGradedClasses (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) : (attachedSystem T hlink hN hinf hfib).Fiber y₀ ≃ Desingularization.AbsorbingWords.sameGradedClasses P where
  toFun y := ⟨y.1.1.1, by
    obtain ⟨y, hy⟩ := y
    obtain ⟨Q, hQ, hQg, rfl⟩ := exists_eq_pointClass y
    exact ⟨Q, (residueClass_eq_iff_sameGraded hP hQ).1 (congrArg Subtype.val (h.trans hy.symm)), rfl⟩⟩
  invFun z := ⟨⟨⟨z.1, by
      obtain ⟨Q, hQ, e⟩ := z.2
      exact ⟨Q, fun f => (hQ.norm_eq f).trans (hP f), e⟩⟩, by
      obtain ⟨Q, hQ, e⟩ := z.2
      exact ⟨Q, fun f => (hQ.norm_eq f).trans (hP f), Subtype.ext e, ResidueMap.of_sameGraded hPg hQ⟩⟩, by
    obtain ⟨_, Q, hQ, rfl⟩ := z
    exact Subtype.ext (((residueClass_eq_iff_sameGraded hP fun f => (hQ.norm_eq f).trans (hP f)).2 hQ).symm.trans
      (congrArg Subtype.val h))⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def finiteRankSupportSubgroupToEquivariantPerm (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) :
    (attachedSystem T hlink hN hinf hfib).finiteRankSupportSubgroup y₀ →* Desingularization.AbsorbingWords.equivariantPerm P where
  toFun γ := ⟨(fiberEquivSameGradedClasses h).permCongr γ.1, fun σ hσ z => Subtype.ext
    (congrArg (fun y : PointClassOver K v ι₀ => y.1.1) (γ.2.1 ⟨σ.1, mem_isometriesFixingResidue_of_mem_grTrivialAut hσ⟩ hσ ((fiberEquivSameGradedClasses h).symm z)
      ((fiberEquivSameGradedClasses h).symm (σ • z)) rfl))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fiberGroupEmbedding_injective (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) :
    Function.Injective (finiteRankSupportSubgroupToEquivariantPerm (T := T) (hlink := hlink) (hN := hN) (hinf := hinf) (hfib := hfib) h) :=
  fun _ _ e => Subtype.ext ((fiberEquivSameGradedClasses h).permCongr.injective (congrArg Subtype.val e))

theorem fiberGroupEmbedding_smul (h : gradedClass (pointClass v P hP hPg) = gradedClass y₀) {ρ : isometriesFixingResidue k κ ι₀.fieldRange}
    (hρ : ((ρ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (s : Desingularization.AbsorbingWords.isometricAutStabilizer P)
    (hs1 : (s : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∈ isometriesFixingResidue k κ ι₀.fieldRange) (hs : (ρ⁻¹ * ⟨s.1, hs1⟩ * ρ) • y₀ = y₀)
    (g' : (attachedSystem T hlink hN hinf hfib).Stabilizer y₀) (hg : residueAction ι₀ g'.val = residueAction ι₀ ⟨s.1, hs1⟩)
    (γ : (attachedSystem T hlink hN hinf hfib).finiteRankSupportSubgroup y₀) : finiteRankSupportSubgroupToEquivariantPerm h (g' • γ) = s • finiteRankSupportSubgroupToEquivariantPerm h γ := by
  let g'' : (attachedSystem T hlink hN hinf hfib).Stabilizer y₀ := Desingularization.AbsorbingWords.MoveSystem.Stabilizer.ofSmulEq _ _ hs
  have h1 : g' • γ = g'' • γ := by
    rw [← inv_smul_eq_iff, ← mul_smul]
    obtain ⟨D, -, hD⟩ := γ.2.2
    refine Subtype.ext (Equiv.ext fun y => ?_)
    rw [Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.smul_apply, ← hD, smul_inv_smul]
    intro c _
    change residueAction ι₀ ((ρ⁻¹ * ⟨s.1, hs1⟩ * ρ)⁻¹ * g'.val) c = c
    rw [map_mul, map_inv, residueAction_conj hρ, hg, inv_mul_cancel]
    rfl
  let r : Desingularization.AbsorbingWords.isometricAutStabilizer P := ⟨ρ.1, Desingularization.AbsorbingWords.mem_isometricAutStabilizer_of_mem_grTrivialAut P hρ⟩
  have h2 : finiteRankSupportSubgroupToEquivariantPerm h (g'' • γ) = (r⁻¹ * s * r) • finiteRankSupportSubgroupToEquivariantPerm h γ := rfl
  have h3 : ∀ u : Desingularization.AbsorbingWords.isometricAutStabilizer P, (u.1 : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ∀ δ : Desingularization.AbsorbingWords.equivariantPerm P, u • δ = δ :=
    fun u hu δ => Subtype.ext (Equiv.ext fun z => by
      rw [Desingularization.AbsorbingWords.equivariantPerm.smul_apply, ← δ.2 u hu, smul_inv_smul])
  rw [h1, h2, mul_smul, mul_smul, h3 r hρ, h3 r⁻¹ (inv_mem hρ)]

end

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)]
  [∀ i, IsUltrametricDist (E i)] [IsAlgClosed κ] {n : ℕ}

theorem attachedSystem_connectedNilpotent (p : ℕ) [Fact p.Prime] [CharP k p] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (hN : NiceBasePoints ι₀ v) (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) {t : Fin n → K}
    (hfib : ∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) :
    (attachedSystem T hlink hN hinf hfib).ConnectedNilpotent := by
  rintro y₀ _ ⟨A, g₀, hA, rfl⟩
  obtain ⟨ρ, P, hP, hPg, D, hρ, hD, e, hc⟩ := exists_conj_pointClass_coeff_mem_closureField hN y₀ (residueIntermediateField (gradedClass y₀))
  have h : gradedClass (pointClass v P hP hPg) = gradedClass y₀ := Subtype.ext (by
    show residueClass (pointClass v P hP hPg).1 = residueClass y₀.1
    rw [← e, PointClassOver.coe_smul, residueClass_smul, smul_eq_of_mem_grTrivialAut hρ])
  have hDRkFinite : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).IsRkFinite D := Matroid.isRkFinite_of_finite _ hD
  have hB := Desingularization.AbsorbingWords.isFiniteRankFlat_closure (hDRkFinite.union hA.2)
  set B := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).closure (D ∪ A) with hBdef
  obtain ⟨⟨x, hx⟩, -, -, h4, -⟩ := (Desingularization.AbsorbingWords.connectedHullGenericProperties κ _ _ ((attachedSystem T hlink hN hinf hfib).isHomogeneousMatroidAction_stabilizer hinf y₀)
    _ n ((attachedSystem T hlink hN hinf hfib).hasBoundedRankSupport_finiteRankSupportSubgroup y₀) A g₀ hA).2 B hB (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_right)
  rw [← h4 x hx]
  let : MulDistribMulAction (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) (Desingularization.AbsorbingWords.equivariantPerm P) :=
    MulDistribMulAction.compHom (Desingularization.AbsorbingWords.equivariantPerm P) (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hc)
  have hDB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).closure D ⊆ B :=
    (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (residueIntermediateField (gradedClass y₀)) κ).closure_subset_closure subset_union_left
  have hU : D ∪ B = B := union_eq_self_of_subset_left (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_union_left)
  have hB' : Desingularization.AbsorbingWords.IsFiniteRankFlat (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D) κ) B :=
    ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closure_closureField, hU, hB.closure_eq]),
      (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).2 (hDRkFinite.union hB.2)⟩
  have h5 := ((Desingularization.LogResolution.ThickLocalUniformization.finiteSupportAndNilpotentOfFibers k K (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D) κ p n t (fun h' => hinf
    ((Desingularization.AbsorbingWords.isRkFinite_intermediateField_iff (isRkFinite_residueIntermediateField hN _)).1 (((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isRkFinite_closureField_iff hDRkFinite).1 h').subset subset_union_right))) P hc
    (fun Q hQ => hfib Q fun f => (hQ f).trans (hP f))).2 _ ⟨B, finiteRankSupportSubgroupToEquivariantPerm h x, hB', rfl⟩).1
  have hsI : ∀ σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ, Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ ∈ isometriesFixingResidue k κ ι₀.fieldRange :=
    fun σ c hc' => by
      have hcL : c ∈ residueIntermediateField (gradedClass y₀) := (residueIntermediateField (gradedClass y₀)).algebraMap_mem ⟨c, hc'⟩
      have hcM : c ∈ Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D := (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D).algebraMap_mem ⟨c, hcL⟩
      rw [Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom]
      exact σ.commutes ⟨c, hcM⟩
  have hs : ∀ σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ,
      (ρ⁻¹ * ⟨Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom k σ, hsI σ⟩ * ρ) • y₀ = y₀ := fun σ =>
    conj_smul_eq_iff.2 (by
      rw [e]
      exact Subtype.ext (Subtype.ext (congrArg Desingularization.AbsorbingWords.embeddingClass (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHom_comp_of_coeff_mem_range P hc σ))))
  have h6 : ∀ z ∈ Desingularization.AbsorbingWords.fixingOrbit ((attachedSystem T hlink hN hinf hfib).Stabilizer y₀) B x,
      finiteRankSupportSubgroupToEquivariantPerm h z ∈ Desingularization.AbsorbingWords.fixingOrbit (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) B (finiteRankSupportSubgroupToEquivariantPerm h x) := by
    rintro _ ⟨g', hg, rfl⟩
    let σ : κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ := AlgEquiv.ofCommutes
      (e := (residueAction ι₀ g'.val).toRingEquiv) fun c => Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.1 hg c (hDB ((Desingularization.AbsorbingWords.AlgebraicClosureMatroid.coe_closureField D).le c.2))
    exact ⟨σ, Desingularization.AbsorbingWords.mem_fixingSubgroup_iff.2 ((Desingularization.AbsorbingWords.mem_fixingSubgroup_iff (σ := g')).1 hg), (fiberGroupEmbedding_smul h hρ (Desingularization.AbsorbingWords.RealHahnSeries.coeffAutHomToStabilizer P hc σ) (hsI σ) (hs σ) g'
      (AlgEquiv.ext fun c => (Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeffAutHom (k := k) σ c).symm) x).symm⟩
  have h7 : Desingularization.AbsorbingWords.typeRatioSubgroup ((attachedSystem T hlink hN hinf hfib).Stabilizer y₀) B x ≤
      (Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) B (finiteRankSupportSubgroupToEquivariantPerm h x)).comap (finiteRankSupportSubgroupToEquivariantPerm h) :=
    Desingularization.AbsorbingWords.typeRatioSubgroup_le fun a ha b hb => by
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact Desingularization.AbsorbingWords.mul_inv_mem_typeRatioSubgroup (h6 a ha) (h6 b hb)
  refine Subgroup.isNilpotent_of_ker_le_center
    (((finiteRankSupportSubgroupToEquivariantPerm h).comp (Subgroup.subtype _)).codRestrict
      (Desingularization.AbsorbingWords.typeRatioSubgroup (κ ≃ₐ[Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField (residueIntermediateField (gradedClass y₀)) D] κ) B (finiteRankSupportSubgroupToEquivariantPerm h x)) fun z => h7 z.2) fun z hz => ?_
  have : z = 1 := Subtype.ext (fiberGroupEmbedding_injective h ((congrArg Subtype.val hz).trans (map_one _).symm))
  rw [this]
  exact one_mem _

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField

end ConnectedNilpotentSystem

section AttachedSystemOfNiceBasePoints

open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
universe u u' v w x y

def NiceBasePointsOfCountableNearbyFibers : Prop :=
  ∀ (k : Type u) (g : Type u') (K : Type w) (κ : Type v) [Field k] [Field g] [Field K] [Field κ]
    [Algebra k g] [Algebra g K] [Algebra k K] [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ]
    [Algebra.EssFiniteType g K] (p : ℕ) [Fact p.Prime] [CharP k p] (ι₀ : g →ₐ[k] κ),
    Cardinal.lift.{v} (max (Cardinal.mk K) Cardinal.aleph0) < Cardinal.lift.{w} (Cardinal.mk κ) →
    ∀ (v : AbsoluteValue K ℝ), (∀ c : g, v (algebraMap g K c) ≤ 1) →
    ∀ (n : ℕ) (t : Fin n → K), (∀ Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v → Desingularization.LogResolution.ThickLocalUniformization.HasCountableNearbyFiber t Q) →
    NiceBasePoints ι₀ v

theorem existsAttachedSystem_of_niceBasePoints (hN : NiceBasePointsOfCountableNearbyFibers.{u, u', v, w}) : ExistsAttachedSystem.{u, u', v, w, x, y} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ ι₀ hcard v hv n t hfib I N E _ _ _ T hlink
  have h1 : Cardinal.aleph0 < Cardinal.lift.{w} (Cardinal.mk κ) :=
    lt_of_le_of_lt (by rw [Cardinal.lift_max, Cardinal.lift_aleph0]; exact le_max_right _ _) hcard
  have hκ : Cardinal.aleph0 < Cardinal.mk κ := Cardinal.aleph0_lt_lift.1 h1
  have e1 : Cardinal.lift.{w} (Cardinal.mk ι₀.fieldRange) ≤ Cardinal.lift.{v} (Cardinal.mk K) :=
    Cardinal.lift_mk_le'.2 ⟨⟨fun c => algebraMap g K ((AlgEquiv.ofInjectiveField ι₀).symm c),
      fun a b hab => (AlgEquiv.ofInjectiveField ι₀).symm.injective ((algebraMap g K).injective hab)⟩⟩
  have e2 : Cardinal.lift.{v} (Cardinal.mk K) ≤ Cardinal.lift.{v} (max (Cardinal.mk K) Cardinal.aleph0) :=
    Cardinal.lift_le.2 (le_max_left _ _)
  have hk₁ : Cardinal.mk ι₀.fieldRange < Cardinal.mk κ := Cardinal.lift_lt.1 ((e1.trans e2).trans_lt hcard)
  have hinf := not_isRkFinite_univ_of_card_lt hκ hk₁
  have hNl : NiceBasePoints ι₀ v := hN k g K κ p ι₀ hcard v hv n t hfib
  refine ⟨attachedSystem T hlink hNl hinf hfib, fun Q hQ _ => residueClass_mkPointClassOver Q hQ,
    fun Q hQ _ => congrArg SetLike.coe (residueFieldOfClass_residueClass_mkPointClassOver Q hQ), fun _ => Iff.rfl,
    fun σ z hz => Desingularization.AbsorbingWords.GaussPointIsometries.residueAut_coeff_zero (σ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hz, fun i b Q hQ h a' ha hl => ?_,
    attachedSystem_connectedNilpotent p T hlink hNl hinf hfib⟩
  have h' : AlgebraicIndependent (residueFieldOfClass (residueClass (Desingularization.AbsorbingWords.mkPointClassOver Q hQ))) fun j => (a' j).coeff 0 :=
    algebraicIndependent_residueFieldOfClass_of_field (y := pointClass v Q hQ h) hl
  rw [residueFieldOfClass_residueClass_mkPointClassOver] at h'
  obtain ⟨Q', h1⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_isTransformedEmbedding (T i) b hQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent ha h')
  exact ⟨Q', Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1, hasResidueMap_of_isTransformedEmbedding (hlink i) h1 h, h1,
    move_eq_of_movesToClass (l := (i, b)) ⟨a', Q, Q', h1, fun _ => rfl, rfl, rfl⟩⟩

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

end AttachedSystemOfNiceBasePoints

section NiceBasePointsOfFiniteFibers

open Set

universe u u' v w

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.GradedTrivialAutomorphisms
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}

theorem norm_eq_one_of_le_one_of_coeff_zero_ne_zero {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : ‖x‖ ≤ 1) (h0 : x.coeff 0 ≠ 0) : ‖x‖ = 1 :=
  le_antisymm h1 (not_lt.1 fun h => h0 ((Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one h1).2 h))

theorem exists_grTrivialAut_map_eq_C [IsAlgClosed κ] (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hg : HasResidueMap ι₀ Q) :
    ∃ ρ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ c : g, ρ (Q (algebraMap g K c)) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c) := by
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  let φ : g →+* Desingularization.AbsorbingWords.RealHahnSeries κ := (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)
  let e : g ≃+* φ.fieldRange := RingEquiv.ofBijective φ.rangeRestrictField
    ⟨fun a b h => φ.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.1 x.2
      exact ⟨c, Subtype.ext hc⟩⟩
  have he : ∀ c, ((e c : φ.fieldRange) : Desingularization.AbsorbingWords.RealHahnSeries κ) = φ c := fun _ => rfl
  let σ : φ.fieldRange →+* Desingularization.AbsorbingWords.RealHahnSeries κ := (Desingularization.AbsorbingWords.RealHahnSeries.C.comp (ι₀ : g →+* κ)).comp (e.symm : φ.fieldRange →+* g)
  have hσe : ∀ c, σ (e c) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c) := fun c => by
    change Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ (e.symm (e c))) = _
    rw [e.symm_apply_apply]
  have hσ : ∀ x : φ.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    intro x hx
    obtain ⟨c, rfl⟩ := e.surjective x
    have hc : c ≠ 0 := by rintro rfl; exact hx (map_zero e)
    rw [hσe, he]
    have h0 : (φ c).coeff 0 ≠ 0 := by
      change (Q (algebraMap g K c)).coeff 0 ≠ 0
      rw [(hg c).2]; exact (map_ne_zero ι₀).2 hc
    have hn : ‖φ c‖ = 1 := norm_eq_one_of_le_one_of_coeff_zero_ne_zero (hg c).1 h0
    rw [hn, norm_sub_rev]
    exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq (hg c).1 (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (by rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]; exact (hg c).2)
  obtain ⟨ρ, hρ, hext⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ) φ.fieldRange σ hσ
  have hφ : ∀ c, ρ (φ c) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c) := fun c => by rw [← he, hext, hσe]
  let ρk : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofCommutes (e := ρ) fun a => by
    have : algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) a = φ (algebraMap k g a) := by
      change _ = Q (algebraMap g K (algebraMap k g a))
      rw [← IsScalarTower.algebraMap_apply k g K a, AlgHom.commutes]
    conv_lhs => rw [this]
    rw [hφ, AlgHom.commutes, ← Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
  exact ⟨ρk, fun x hx => hρ x hx, fun c => hφ c⟩

theorem trdeg_finite_of_essFiniteType {R A : Type*} [Field R] [Field A] [Algebra R A] [Algebra.EssFiniteType R A] :
    Algebra.trdeg R A < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra R A) A :=
    IsLocalization.isAlgebraic A (Algebra.EssFiniteType.submonoid R A)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := R) (A := A)
    (s := (Algebra.EssFiniteType.finset R A : Set A))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem exists_ringEquiv_coeff_mem_closure_of_map_eq_C {k₁ : Type*} [Field k₁] [Algebra k₁ K] [Algebra k₁ κ] [IsAlgClosed κ]
    [Algebra.EssFiniteType k₁ K] (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : ∀ c : k₁, P (algebraMap k₁ K c) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k₁ κ c)) :
    ∃ ρ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃+* Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ x, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ (∀ c : k₁, ρ (Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k₁ κ c)) = Desingularization.AbsorbingWords.RealHahnSeries.C (algebraMap k₁ κ c)) ∧
      ∃ D : Set κ, D.Finite ∧ ∀ f γ, (ρ (P f)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k₁ κ).closure D := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_finite_of_essFiniteType (R := k₁) (A := K))
  let P₁ : K →ₐ[k₁] Desingularization.AbsorbingWords.RealHahnSeries κ := { P with commutes' := fun c => (hP c).trans (Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C c).symm }
  obtain ⟨ρ, hρ, D, hD, h⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.exists_grTrivialAut_coeff_mem_closure_finite (le_of_eq hn) P₁
  exact ⟨ρ.toRingEquiv, hρ, fun c => by rw [← Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]; exact ρ.commutes c, D, hD, h⟩

theorem exists_grTrivialAut_coeff_mem_closure_of_map_eq_C [IsAlgClosed κ] [Algebra.EssFiniteType g K] (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hP : ∀ c : g, P (algebraMap g K c) = Desingularization.AbsorbingWords.RealHahnSeries.C (ι₀ c)) :
    ∃ ρ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∃ D : Set κ, D.Finite ∧
      ∀ f γ, (ρ (P f)).coeff γ ∈ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).closure D := by
  let e : g ≃ₐ[k] ι₀.fieldRange := AlgEquiv.ofInjectiveField ι₀
  letI : Algebra ι₀.fieldRange g := (e.symm : ι₀.fieldRange →+* g).toAlgebra
  letI : Algebra ι₀.fieldRange K := ((algebraMap g K).comp (algebraMap ι₀.fieldRange g)).toAlgebra
  have : IsScalarTower ι₀.fieldRange g K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType ι₀.fieldRange g :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ι₀.fieldRange g) fun c => ⟨e c, e.symm_apply_apply c⟩
  have : Algebra.EssFiniteType ι₀.fieldRange K := Algebra.EssFiniteType.comp ι₀.fieldRange g K
  obtain ⟨ρ, hρ, hfix, D, hD, h⟩ := exists_ringEquiv_coeff_mem_closure_of_map_eq_C (k₁ := ι₀.fieldRange) (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) fun c => by
    change P (algebraMap g K (e.symm c)) = _
    rw [hP]
    congr 1
    change ((e (e.symm c) : ι₀.fieldRange) : κ) = (c : κ)
    rw [e.apply_symm_apply]
  let ρk : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofCommutes (e := ρ) fun a => by
    have := hfix (algebraMap k ι₀.fieldRange a)
    rw [← IsScalarTower.algebraMap_apply] at this
    rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
    exact this
  exact ⟨ρk, fun x hx => hρ x hx, D, hD, fun f γ => h f γ⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.GradedTrivialAutomorphisms

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.GradedTrivialAutomorphisms Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField

theorem niceBasePointsOfFiniteFibers : NiceBasePointsOfCountableNearbyFibers.{u, u', v, w} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ ι₀ _ v _ n t _ Q _ hg
  obtain ⟨ρ₁, h1, hc⟩ := exists_grTrivialAut_map_eq_C Q hg
  obtain ⟨ρ₂, h2, D, hD, h⟩ := exists_grTrivialAut_coeff_mem_closure_of_map_eq_C ((ρ₁ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) hc
  exact ⟨ρ₂ * ρ₁, mul_mem h2 h1, D, hD, fun f γ => h f γ⟩

universe x y

theorem existsAttachedSystem : ExistsAttachedSystem.{u, u', v, w, x, y} := existsAttachedSystem_of_niceBasePoints niceBasePointsOfFiniteFibers

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

end NiceBasePointsOfFiniteFibers
