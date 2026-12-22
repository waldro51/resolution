module

public import Desingularization.LogResolution.StableChartRefinement.StableTranslationChart
public import Desingularization.LogResolution.StableChartRefinement.GaussExtensionOfAdjoinTuple
public import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
public import Desingularization.LogResolution.StableChartRefinement.ExtendedSeriesHom

@[expose] public section

section StableGaussValuationChart

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_gaussTuple_valuationChart_isStableAt [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hB : IsLargeHahnField k Ω) (hInd : StabilizingChartTheorem k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtend k Ω) (hFormalFlowExtendsToGauss : FlowExtendsToGaussExtension k Ω)
    (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω) (hEssFiniteType : IsSmallFiniteTypeOverGround κg K₀)
    (hAI : AlgebraicIndependent K₀ T) (hLocalMonomialization : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) (hFull : IsFull (normValuation Ω) (adjoinTuple K₀ T))
    (N : ℕ) (a : Fin N → Ω) (hN : 0 < N) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (n : ℕ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a) (hGrp : ∀ t, (FF t).HasGroupLaw) (hTor : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (flows : Fin m → FormalFlow (adjoinTuple K₀ T)) (hA0G : ∀ l, (flows l).IsAffineOver κg) (g : ℝ≥0) (hg : 1 < g)
    (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) :
    ∃ (b : Fin (m + 1) → Ω) (r : Fin (m + 1) → ℝ≥0) (A1 : Fin m → FormalFlow (adjoinTuple (adjoinTuple K₀ T) b))
      (Φ' : Fin n → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) b) a) (τB : Fin (m + 1) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ T) b) a)
      (s : ℕ) (u' : Fin s → Ω) (c' : Fin s → ℝ≥0) (z : Fin m → Fin (j + (m + 1) + s))
      (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u'))
      (FF'' : Fin (n + m + (m + 1)) → AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u') a),
      IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val b r ∧ (∀ i, 0 < r i ∧ r i < 1) ∧
      (∀ l, r (Fin.castAdd 1 l) = (flows l).radius) ∧
      (∀ l, (flows l).IsExtensionTo le_sup_left (Set.range b) (A1 l) ∧ (A1 l).radius = (flows l).radius) ∧
      (∀ t, (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a), (Φ' t).g f = (FF t).g f) ∧ (∀ i, (Φ' t).g (b i) = b i)) ∧
      (∀ i, (τB i).IsTorusAction (adjoinTuple K₀ T) b i) ∧
      IsSmallFiniteTypeOverGround κg (adjoinTuple (adjoinTuple K₀ T) b) ∧ IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b).val a 1 ∧
      (∀ i, 0 < c' i ∧ c' i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) a).val u' c' ∧
      C.HasMonomialDenominators ((A ⊔ Algebra.adjoin k (Set.range b)) ⊔ Algebra.adjoin k (Set.range u')) ∧
      (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (b i)) ∧ (∀ i, C.IsAdaptedMonomial (u' i)) ∧
      (∀ t, (∀ f ∈ adjoinTuple K₀ (Fin.append T b), (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g f = (Φ' t).g f) ∧
        (∀ i, (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g (u' i) = u' i) ∧
        IsStableAt κg C a (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))).g) ∧
      (∀ i, (∀ f ∈ adjoinTuple K₀ (Fin.append T b), (FF'' (Fin.natAdd (n + m) i)).g f = (τB i).g f) ∧
        (∀ i', (FF'' (Fin.natAdd (n + m) i)).g (u' i') = u' i') ∧ IsStableAt κg C a (FF'' (Fin.natAdd (n + m) i)).g) ∧
      (∀ (Φ : AutomorphismFamily κg (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u') a) i, Φ.IsTorusAction (adjoinTuple K₀ (Fin.append T b)) u' i → IsStableAt κg C a Φ.g) ∧
      ∀ l, ‖Fin.append (Fin.append T b) u' (z l)‖₊ ≤ (flows l).cap ∧ ‖Fin.append (Fin.append T b) u' (z l)‖₊ < (flows l).radius * g ∧
        ((∃ l', z l = Fin.castAdd s (Fin.natAdd j (Fin.castAdd 1 l'))) ∨ ∃ i, z l = Fin.natAdd (j + (m + 1)) i) ∧
        ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u'),
          (castExpansion (adjoinTuple_adjoinTuple K₀ T b) (A1 l)).IsExtensionTo le_sup_left (Set.range u') A' →
          ScaledCoeffsIntegral A' C (Fin.append (Fin.append T b) u' (z l)) ∧
          (‖Fin.append (Fin.append T b) u' (z l)‖₊ < (flows l).cap → ExistsScaledCoeffUnit A' C (Fin.append (Fin.append T b) u' (z l))) := by
  classical
  obtain ⟨b, r, A1, Φ', τB, hb, hr, hr1, hr2, hA1, hΦ', hτB, hGaKb, hGT', hEFb, hEb, hFb, hEFK, hEK⟩ :=
    exists_gaussExtension_adjoinTuple hB hAx hFE hFormalFlowExtendsToGauss K₀ j T hEssFiniteType hAI hLocalMonomialization hFull N a hN hGa n FF hTor m flows hA0G
  have hT' : adjoinTuple (adjoinTuple K₀ T) b = adjoinTuple K₀ (Fin.append T b) := adjoinTuple_adjoinTuple K₀ T b
  have castG : ∀ {L L' : IntermediateField k Ω} (h : L = L') (A : FormalFlow L), (castExpansion h A).IsAffineOver κg ↔ A.IsAffineOver κg := by
    intro L L' h A; subst h; rfl
  have hSmb : IsSmall (adjoinTuple K₀ (Fin.append T b)) := hT' ▸ hEFb.2
  have hbmem : ∀ i, b i ∈ adjoinTuple K₀ (Fin.append T b) := fun i => hT' ▸ apply_mem_adjoinTuple (adjoinTuple K₀ T) b i
  have hGa' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)).val a 1 := hT' ▸ hGaKb
  have hnb : ∀ i, ‖b i‖₊ = r i := fun i => hb.1 i
  obtain ⟨Axs, hAxs⟩ : ∃ Axs : Fin m → FormalFlow (adjoinTuple K₀ (Fin.append T b)), ∀ l, Axs l = castExpansion hT' (A1 l) :=
    ⟨_, fun _ => rfl⟩
  have hfixb : ∀ l i (f : adjoinTuple K₀ (Fin.append T b)), (f : Ω) = b i →
      (Axs l).τ f = PowerSeries.C f := fun l i f hf => by
    rw [hAxs]; exact castFlow_expansion_eq_C hT' (A1 l) ⟨b i, apply_mem_adjoinTuple _ b i⟩ f hf.symm ((hA1 l).1.2.2 _ ⟨i, rfl⟩)
  have hzth : ∀ l, ‖b (Fin.castAdd 1 l)‖₊ ≤ (Axs l).radius := fun l =>
    le_of_eq (by rw [hAxs, castFlow_radius, (hA1 l).2.1, ← hr1 l, hnb])
  have hAxF : ∀ l, ∃ Φ : AutomorphismFamily κg (adjoinTuple K₀ (Fin.append T b)) a,
      IsFlowFamily (Axs l) (b (Fin.castAdd 1 l)) ⟨0, hN⟩ Φ ∧ Φ.HasGroupLaw := fun l =>
    exists_isFlowFamily hB hAx (Axs l) (by rw [hAxs]; exact (castG hT' (A1 l)).2 (hA1 l).2.2.2) hSmb a ⟨0, hN⟩ hGa' (b (Fin.castAdd 1 l)) (hbmem _)
      (fun f hf => hfixb l _ f hf) (hzth l)
  choose axF haxF using hAxF
  obtain ⟨FFall, hF1, hF2, hF3⟩ : ∃ FFall : Fin (n + m + (m + 1)) → AutomorphismFamily κg (adjoinTuple K₀ (Fin.append T b)) a,
      (∀ t, FFall (Fin.castAdd (m + 1) (Fin.castAdd m t)) = FamilyFieldCast.castField hT' (Φ' t)) ∧
      (∀ l, FFall (Fin.castAdd (m + 1) (Fin.natAdd n l)) = axF l) ∧
      (∀ i, FFall (Fin.natAdd (n + m) i) = FamilyFieldCast.castField hT' (τB i)) :=
    ⟨Fin.append (Fin.append (fun t => FamilyFieldCast.castField hT' (Φ' t)) axF) (fun i => FamilyFieldCast.castField hT' (τB i)),
      fun t => by simp, fun l => by simp, fun i => by simp⟩
  have hgrp : ∀ t, (FFall t).HasGroupLaw := by
    intro t
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun l => ?_) t
      · rw [hF1]; exact (castField_grp_iff hT' _).2 ((hΦ' t).2.2 (hGrp t))
      · rw [hF2]; exact (haxF l).2
    · rw [hF3]; exact (castField_grp_iff hT' _).2 (hτB i).2
  have htori : ∀ i, ∃ t, (FFall t).IsTorusAction K₀ (Fin.append T b) i := by
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i0 => ?_) i
    · obtain ⟨t0, ht0⟩ := hTor i0
      refine ⟨Fin.castAdd (m + 1) (Fin.castAdd m t0), ?_⟩
      rw [hF1]
      exact isTorus_append_left _ (FF t0).g ht0
        (fun f hf => by rw [FamilyFieldCast.castField_toAlgEquiv]; exact (hΦ' t0).1 f (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (mem_adjoinTuple_of_mem _ a hf)))
        (fun i => by rw [FamilyFieldCast.castField_toAlgEquiv]; exact (hΦ' t0).2.1 i)
    · exact ⟨Fin.natAdd (n + m) i0, by rw [hF3]; exact isTorus_append_right _ i0 ((castField_isTorus_iff hT' _ _ _ _).2 (hτB i0).1)⟩
  have hisAx : ∀ l, IsFlowFamily (Axs l) (Fin.append T b (Fin.natAdd j (Fin.castAdd 1 l))) ⟨0, hN⟩
      (FFall (Fin.castAdd (m + 1) (Fin.natAdd n l))) := fun l => by
    rw [hF2]; simpa using (haxF l).1
  have hvn : ∀ l, ‖Fin.append T b (Fin.natAdd j (Fin.castAdd 1 l))‖₊ = (Axs l).radius := fun l => by
    rw [Fin.append_right, hnb, hr1, hAxs, castFlow_radius, (hA1 l).2.1]
  have hfv : ∀ l, ∀ i ∈ Set.range (fun l : Fin m => Fin.natAdd j (Fin.castAdd 1 l)),
      ∀ f : adjoinTuple K₀ (Fin.append T b), (f : Ω) = Fin.append T b i → (Axs l).τ f = PowerSeries.C f := by
    rintro l _ ⟨l', rfl⟩ f hf
    exact hfixb l _ f (by simpa using hf)
  have hsemi : ∀ t, ∀ i ∈ Set.range (fun l : Fin m => Fin.natAdd j (Fin.castAdd 1 l)),
      (FFall t).IsSemiInvariant (Fin.append T b i) := by
    rintro t _ ⟨l', rfl⟩
    simp only [Fin.append_right]
    refine Fin.addCases (fun t => ?_) (fun i => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun l => ?_) t
      · rw [hF1]; exact semi_of_toAlgEquiv_apply_eq_self _ (by rw [FamilyFieldCast.castField_toAlgEquiv]; exact (hΦ' t).2.1 _)
      · rw [hF2]
        refine semi_of_toAlgEquiv_apply_eq_self _ (toAlgEquiv_apply_eq_of_isFlowFamily (f := ⟨b _, hbmem _⟩) (haxF l).1 ?_ (hfixb l _ _ rfl))
        show b _ ∈ (Axs l).Sg
        rw [hAxs, castFlow_localSubalgebra, (hA1 l).2.2.1]
        exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range b) ≤ _) (Algebra.subset_adjoin ⟨_, rfl⟩))
    · rw [hF3]
      obtain ⟨l, -, hbb⟩ := (hτB i).1
      show ∃ χ ∈ adjoin k (Set.range a), (FamilyFieldCast.castField hT' (τB i)).g (b _) = b _ * χ
      rw [FamilyFieldCast.castField_toAlgEquiv, hbb]
      split_ifs
      · exact ⟨1 + a l, add_mem (one_mem _) (subset_adjoin k _ ⟨l, rfl⟩), rfl⟩
      · exact ⟨1, one_mem _, (mul_one _).symm⟩
  let St := mkOfFamiliesAndExpansions FFall hgrp htori m Axs (fun l => Fin.natAdd j (Fin.castAdd 1 l))
    (fun l => Fin.castAdd (m + 1) (Fin.natAdd n l)) (fun _ => ⟨0, hN⟩) hisAx hvn hfv hsemi
    (fun l => by rw [hAxs]; exact (castG hT' (A1 l)).2 (hA1 l).2.2.2)
  have hpos : ∀ i, 0 < Fin.append (fun i => ‖T i‖₊) r i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact pos_iff_ne_zero.2 (by simpa using hAI.ne_zero i)
    · rw [Fin.append_right]; exact (hr i).1
  have hAI' : AlgebraicIndependent K₀ (Fin.append T b) :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algebraicIndependent_of_isGaussTuple K₀ (fun z => z.2) Subtype.val_injective hGT' hpos
  have hRankOneFunctionField : IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ (Fin.append T b)) :=
    of_mem_of_nnnorm_lt_one hB (hT' ▸ hEFb) (hbmem (Fin.natAdd m 0)) (by rw [hnb, hr2]; norm_num) (by rw [hnb, hr2]; norm_num)
  have hFull' : IsFull (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)) := hT' ▸ hFb
  have htrM := trdeg_adjoinTuple_lt hSmb a
  have hA' : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)) (A ⊔ Algebra.adjoin k (Set.range b)) :=
    hT' ▸ adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hA b (fun i => by rw [hnb]; exact (hr i).2.le)
  have hΨ' : ∀ ψ ∈ Ψ ∪ Finset.univ.image b, ψ ∈ adjoinTuple K₀ (Fin.append T b) ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact ⟨hT' ▸ mem_adjoinTuple_of_mem _ b (hΨ ψ h).1, (hΨ ψ h).2⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      refine ⟨hbmem i, fun h0 => ?_⟩
      have := hnb i; rw [h0, nnnorm_zero] at this; exact (hr i).1.ne this
  obtain ⟨s, u', c', z, C, FF'', hc, hGu, hDen, hSΨ, hSu, -, hFam, hTorS, hAxes⟩ :=
    hInd κg p hB K₀ (j + (m + 1)) (Fin.append T b) hEssFiniteType hAI' hLocalMonomialization hRankOneFunctionField hFull' N a hN hGa' _ St
      (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) a) le_rfl htrM g hg _ hA' _ hΨ'
  refine ⟨b, r, A1, Φ', τB, s, u', c', z, C, FF'', hb, hr, hr1, fun l => ⟨(hA1 l).1, (hA1 l).2.1⟩,
    fun t => ⟨(hΦ' t).1, (hΦ' t).2.1⟩, fun i => (hτB i).1, hEFb, hGaKb, hc, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussTuple_mono le_sup_right hGu, hDen,
    fun ψ hψ => hSΨ ψ (Finset.mem_union_left _ hψ),
    fun i => hSΨ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))), hSu,
    fun t => ?_, fun i => ?_, hTorS, fun l => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hFam (Fin.castAdd (m + 1) (Fin.castAdd m t))
    refine ⟨fun f hf => (h1 f hf).trans ?_, h2, h3⟩
    show (FFall _).g f = _
    rw [hF1, FamilyFieldCast.castField_toAlgEquiv]
  · obtain ⟨h1, h2, h3⟩ := hFam (Fin.natAdd (n + m) i)
    refine ⟨fun f hf => (h1 f hf).trans ?_, h2, h3⟩
    show (FFall _).g f = _
    rw [hF3, FamilyFieldCast.castField_toAlgEquiv]
  · obtain ⟨h1, h2, -, h4, h5⟩ := hAxes l
    have hcap : (Axs l).cap = (flows l).cap := by rw [hAxs, castFlow_cap, (hA1 l).1.1]
    have hth : (Axs l).radius = (flows l).radius := by rw [hAxs, castFlow_radius, (hA1 l).2.1]
    refine ⟨hcap ▸ h1, hth ▸ h2, ?_, fun A' hA'' => ?_⟩
    · rcases h4 with ⟨_, ⟨l', rfl⟩, hz⟩ | h
      · exact Or.inl ⟨l', hz⟩
      · exact Or.inr h
    · obtain ⟨r1, r2⟩ := h5 A' (by show (Axs l).IsExtensionTo _ _ A'; rw [hAxs]; exact hA'')
      exact ⟨r1, fun h => r2 (hcap ▸ h)⟩

end ChartCast
end Desingularization.LogResolution.PushedBall

end StableGaussValuationChart

section StableTranslationChartOfStabilization

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
attribute [local irreducible] castExpansion castChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsStableTranslationChart_of_stabilizingChartTheorem [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hB : IsLargeHahnField k Ω) (hInd : StabilizingChartTheorem k Ω) (hAx : FormalFlowRadiusProperties k Ω) (hFE : FamiliesExtend k Ω) (hFormalFlowExtendsToGauss : FlowExtendsToGaussExtension k Ω)
    (hAC : ExistsTranslationOfCoordinateTranslation k Ω) : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChart k Ω := by
  classical
  intro gk K₀ j T hGO hBS hAI hHasLocalMonomialization hThick N a hN hGa n FF hGrp hTor m Ax g hAxG hg A hA Ψ hΨ
  have hEssFiniteType : IsSmallFiniteTypeOverGround gk K₀ := isSmallFiniteTypeOverGround_of_isGround hB.triv hGO hBS.2
  have hFull : IsFull (normValuation Ω) (adjoinTuple K₀ T) := hThick
  choose axisFlows hA0 using fun l => hAC hB (adjoinTuple K₀ T) (Ax l)
  have hA0G : ∀ l, (axisFlows l).IsAffineOver gk := fun l => (hA0 l).2.2 gk (hAxG l)
  have hg0 : (0 : ℝ) ≤ g := by linarith
  obtain ⟨b, r, _root_.Desingularization.LogResolution.LocalMonomialization.PowerApproximationOfStableDiscs, Φ', τB, s, u', c', z, C, FF'', hb, hr, hr1, hA1, hΦ', hτB, hEFb, hGaKb, hc, hGu, hDen,
    hSΨ, hSb, hSu, hF1, hF3, hTorS, hAxes⟩ :=
    exists_gaussTuple_valuationChart_isStableAt p hB hInd hAx hFE hFormalFlowExtendsToGauss K₀ j T hEssFiniteType hAI hHasLocalMonomialization hFull N a hN hGa n FF hGrp hTor m axisFlows hA0G ⟨g, hg0⟩
      (show (1 : ℝ≥0) < ⟨g, hg0⟩ from hg) A hA Ψ hΨ
  have hT' : adjoinTuple (adjoinTuple K₀ T) b = adjoinTuple K₀ (Fin.append T b) := adjoinTuple_adjoinTuple K₀ T b
  have hL : adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u' = adjoinTuple (adjoinTuple K₀ T) (Fin.append b u') := adjoinTuple_append_adjoinTuple K₀ T b u'
  have hKK' : adjoinTuple K₀ T ≤ adjoinTuple K₀ (Fin.append T b) := le_sup_left.trans hT'.le
  have hbmem : ∀ i, b i ∈ adjoinTuple K₀ (Fin.append T b) := fun i => hT'.le (apply_mem_adjoinTuple _ b i)
  have hEFK' : IsSmallFiniteTypeOverGround gk (adjoinTuple K₀ (Fin.append T b)) := by rw [← hT']; exact hEFb
  have hGaK' : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ (Fin.append T b)).val a 1 := by rw [← hT']; exact hGaKb
  obtain ⟨hE1, -⟩ := hFE gk hB _ N a hEFK' hGaK'
  obtain ⟨-, -, htor⟩ := hE1 s u' c' (fun i => (hc i).1) hGu
  choose τU hτU using fun i => htor i hN
  have hG2 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append b u') (Fin.append r c') := by
    refine PushedFamilies.isGaussTuple_append hb (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussTuple_mono ?_ hGu)
    refine sup_le (sup_le_sup_right hKK' _) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinTuple_of_mem _ a (hbmem i)
  have hcn : ∀ i, Fin.append r c' i = ‖Fin.append b u' i‖₊ := fun i => (hG2.1 i).symm
  have key : ∀ l, ∃ i : Fin (m + 1 + s), Fin.append (Fin.append T b) u' (z l) = Fin.append b u' i := by
    intro l
    rcases (hAxes l).2.2.1 with ⟨l', hz⟩ | ⟨i, hz⟩
    · exact ⟨Fin.castAdd s (Fin.castAdd 1 l'), by rw [hz]; simp⟩
    · exact ⟨Fin.natAdd (m + 1) i, by rw [hz]; simp⟩
  choose ℓ hℓ using key
  obtain ⟨C1, hC1⟩ : ∃ C1 : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')), C1 = castChart hL C := ⟨_, rfl⟩
  obtain ⟨FF1, hFF1⟩ : ∃ FF1 : Fin n → AutomorphismFamily gk (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')) a,
      ∀ t, FF1 t = FamilyFieldCast.castField hL (FF'' (Fin.castAdd (m + 1) (Fin.castAdd m t))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Tor1, hTa, hTb⟩ : ∃ Tor1 : Fin (m + 1 + s) → AutomorphismFamily gk (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')) a,
      (∀ i, Tor1 (Fin.castAdd s i) = FamilyFieldCast.castField hL (FF'' (Fin.natAdd (n + m) i))) ∧
      (∀ i, Tor1 (Fin.natAdd (m + 1) i) = FamilyFieldCast.castField hL (τU i)) :=
    ⟨Fin.append (fun i => FamilyFieldCast.castField hL (FF'' (Fin.natAdd (n + m) i))) (fun i => FamilyFieldCast.castField hL (τU i)),
      fun i => by simp, fun i => by simp⟩
  have cs : ∀ g' : Ω ≃ₐ[k] Ω, IsStableAt gk C a g' → Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsStableUnderAlgEquiv gk C1 a g' := fun g' h => by
    rw [hC1]; exact (castChart_stableAt_iff hL C a g').2 h
  have hAffU : IsAffineModel gk (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u')
      ((A ⊔ Algebra.adjoin k (Set.range b)) ⊔ Algebra.adjoin k (Set.range u')) := by
    have h1 : IsAffineModel gk (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) b) (A ⊔ Algebra.adjoin k (Set.range b)) :=
      adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hA b fun i => by rw [show ‖b i‖₊ = r i from hb.1 i]; exact (hr i).2.le
    rw [hT'] at h1
    exact adjoinTuple_sup_adjoin_of_nnnorm_le_one hB h1 u' fun i => by rw [show ‖u' i‖₊ = c' i from hGu.1 i]; exact (hc i).2.le
  have hCG : C1.IsCenterOfFiniteType gk := by
    have castCG : ∀ {L L' : IntermediateField k Ω} (h : L = L') (C' : ValuationChart (normValuation Ω) L),
        (castChart h C').IsCenterOfFiniteType gk ↔ C'.IsCenterOfFiniteType gk := by
      intro L L' h C'; subst h; unfold castChart; rfl
    rw [hC1, castCG]; exact isCenterOfFiniteType_of_hasMonomialDenominators hAffU hDen
  refine ⟨m + 1 + s, Fin.append b u', Fin.append r c', ℓ, C1, FF1, Tor1, fun i => ?_, hG2, hCG, ?_, ?_, ?_,
    fun t => ?_, fun i => ?_, fun l => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hr i
    · rw [Fin.append_right]; exact hc i
  · rw [hC1, castChart_denOver_iff]
    have e : A ⊔ Algebra.adjoin k (Set.range (Fin.append b u')) =
        A ⊔ Algebra.adjoin k (Set.range b) ⊔ Algebra.adjoin k (Set.range u') := by
      rw [range_append, Algebra.adjoin_union, sup_assoc]
    rw [e]; exact hDen
  · intro ψ hψ; rw [hC1, isAdaptedMonomial_castChart_iff]; exact hSΨ ψ hψ
  · intro i; rw [hC1, isAdaptedMonomial_castChart_iff]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hSb i
    · rw [Fin.append_right]; exact hSu i
  · obtain ⟨h1, h2, h3⟩ := hF1 t
    refine ⟨fun f hf => ?_, fun i => ?_, ?_⟩
    · rw [hFF1, FamilyFieldCast.castField_toAlgEquiv, h1 f (hKK' hf)]
      exact (hΦ' t).1 f (Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem (mem_adjoinTuple_of_mem _ a hf))
    · rw [hFF1, FamilyFieldCast.castField_toAlgEquiv]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, h1 _ (hbmem i)]; exact (hΦ' t).2 i
      · rw [Fin.append_right]; exact h2 i
    · rw [hFF1, FamilyFieldCast.castField_toAlgEquiv]; exact cs _ h3
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨h1, h2, h3⟩ := hF3 i
      rw [hTa, FamilyFieldCast.castField_toAlgEquiv]
      refine ⟨isTorus_append_left _ (τB i).g (hτB i) (fun f hf => by rw [FamilyFieldCast.castField_toAlgEquiv]; exact h1 f (hT'.le hf))
        (fun i' => by rw [FamilyFieldCast.castField_toAlgEquiv]; exact h2 i'), cs _ h3⟩
    · rw [hTb, FamilyFieldCast.castField_toAlgEquiv]
      refine ⟨isTorus_append_right _ i ?_, cs _ (hTorS _ i (hτU i).1)⟩
      rw [castField_isTorus_iff, hT']; exact (hτU i).1
  · obtain ⟨h1, h2, -, h5⟩ := hAxes l
    have hcl : Fin.append r c' (ℓ l) = ‖Fin.append (Fin.append T b) u' (z l)‖₊ := by rw [hcn, hℓ l]
    refine ⟨?_, fun t ht hnf => ?_, fun τ' hτ' => ?_⟩
    · rw [hcl, ← (hA0 l).1]; exact_mod_cast h1
    · have hnf' : ¬ (axisFlows l).NormNonincreasingOnDisc ⟨t, ht.le⟩ := fun hf => hnf (by
        intro f e
        have := (coeffBoundedAtRadius_iff (axisFlows l) ⟨t, ht.le⟩).1 hf f e
        rw [(hA0 l).2.1] at this; exact this)
      have hth : ((axisFlows l).radius : ℝ) ≤ t := by exact_mod_cast radius_le_of_not_coeffBoundedAtRadius (axisFlows l) hnf'
      have h2' : (‖Fin.append (Fin.append T b) u' (z l)‖₊ : ℝ) < ((axisFlows l).radius : ℝ) * g := by exact_mod_cast h2
      rw [hcl]
      exact h2'.trans_le (mul_le_mul_of_nonneg_right hth hg0)
    · obtain ⟨A2, hA2, -⟩ := hFormalFlowExtendsToGauss gk hB _ (castExpansion hT' (_root_.Desingularization.LogResolution.LocalMonomialization.PowerApproximationOfStableDiscs l)) s u' c' (fun i => ⟨(hc i).1, (hc i).2.le⟩)
        (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.isGaussTuple_mono le_sup_left hGu)
      obtain ⟨hRA, hRB⟩ := h5 A2 hA2
      have hco : ∀ (f : adjoinTuple K₀ T) (f' : adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u') e, (f' : Ω) = f →
          A2.coeff e f' = ((PowerSeries.coeff e ((Ax l).τ f) : adjoinTuple K₀ T) : Ω) := by
        intro f f' e hf
        rw [coeff_of_extTo hA2 ⟨(f : Ω), hKK' f.2⟩ f' hf e,
          castFlow_coeff hT' (_root_.Desingularization.LogResolution.LocalMonomialization.PowerApproximationOfStableDiscs l) ⟨(f : Ω), (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) b) f.2⟩ _ rfl e,
          coeff_of_extTo (hA1 l).1 f _ rfl e]
        show ((PowerSeries.coeff e ((axisFlows l).τ f) : adjoinTuple K₀ T) : Ω) = _
        rw [(hA0 l).2.1]
      have hfixu : ∀ i (f' : adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u'), (f' : Ω) = Fin.append b u' i →
          A2.τ f' = PowerSeries.C f' := by
        intro i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · intro f' hf
          rw [Fin.append_left] at hf
          refine expansion_eq_C_of_coeff A2 fun e => ?_
          rw [coeff_of_extTo hA2 ⟨b i, hbmem i⟩ f' hf e, castFlow_coeff hT' (_root_.Desingularization.LogResolution.LocalMonomialization.PowerApproximationOfStableDiscs l) ⟨b i, apply_mem_adjoinTuple _ b i⟩ _ rfl e,
            coeff_of_expansion_eq_C (_root_.Desingularization.LogResolution.LocalMonomialization.PowerApproximationOfStableDiscs l) ((hA1 l).1.2.2 _ ⟨i, rfl⟩) e, hf]
        · intro f' hf
          rw [Fin.append_right] at hf
          exact hA2.2.2 f' ⟨i, hf.symm⟩
      obtain ⟨A3, hA3⟩ : ∃ A3 : FormalFlow (adjoinTuple (adjoinTuple K₀ T) (Fin.append b u')), A3 = castExpansion hL A2 := ⟨_, rfl⟩
      have hRA' : ScaledCoeffsIntegral A3 C1 (Fin.append (Fin.append T b) u' (z l)) := by
        rw [hA3, hC1, ringAlpha_castFlow_castChart_iff]; exact hRA
      have hRB' : ‖Fin.append (Fin.append T b) u' (z l)‖₊ < (axisFlows l).cap →
          ExistsScaledCoeffUnit A3 C1 (Fin.append (Fin.append T b) u' (z l)) := fun h => by
        rw [hA3, hC1, ringBeta_castFlow_castChart_iff]; exact hRB h
      have hτ : A3.τ = τ' := by
        refine AlgHom.coe_ringHom_injective (CenterSubalgebra.ringHom_ext_adjoinTuple (fun f => ?_) (fun i => ?_))
        · ext e
          have h1 := castFlow_coeff hL A2 ⟨(f : Ω), hKK'.trans le_sup_left f.2⟩ (CenterSubalgebra.inclusionAdjoin (Fin.append b u') f) (CenterSubalgebra.coe_inclusionAdjoin (L := adjoinTuple K₀ T) (Fin.append b u') f).symm e
          rw [← hA3] at h1
          have h2 := hco f ⟨(f : Ω), hKK'.trans le_sup_left f.2⟩ e rfl
          have h3 := hτ'.1 f e
          exact h1.trans (h2.trans h3.symm)
        · have h1 := castFlow_expansion_eq_C hL A2 ⟨Fin.append b u' i, hL.symm.le (apply_mem_adjoinTuple _ _ i)⟩
            (CenterSubalgebra.adjoinedGenerator (Fin.append b u') i) (CenterSubalgebra.coe_adjoinedGenerator (L := adjoinTuple K₀ T) (Fin.append b u') i).symm (hfixu i _ rfl)
          rw [← hA3] at h1
          have h2 := hτ'.2 i (CenterSubalgebra.adjoinedGenerator (Fin.append b u') i) rfl
          rw [AlgHom.coe_toRingHom, AlgHom.coe_toRingHom]
          exact h1.trans h2.symm
      subst hτ
      rw [← hℓ l]
      refine ⟨hRA'.1, hRA'.2, fun hlt => hRB' ?_⟩
      rw [hcl, ← (hA0 l).1] at hlt
      exact_mod_cast hlt

end ChartCast
end Desingularization.LogResolution.PushedBall

end StableTranslationChartOfStabilization

section StableTranslationChartInduction

universe u

namespace Desingularization.LogResolution.PushedBall

theorem stableTranslationChart_of_induction : StableTranslationChartOfInduction.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk _ _ hB hI hAx hFE hAxesEq hAC
  obtain ⟨-, hC⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact ChartCast.existsStableTranslationChart_of_stabilizingChartTheorem p hB hI hAx hFE hAxesEq hAC

end Desingularization.LogResolution.PushedBall

end StableTranslationChartInduction

universe u

namespace Desingularization.LogResolution.PushedBall

theorem existsStableTranslationChart_of_corankSucc (hStep : StabilizingChartTheoremCorankSuccHahn.{u}) : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u} :=
  existsStableTranslationChart_of_corankSucc_of_induction hStep stableTranslationChart_of_induction

end Desingularization.LogResolution.PushedBall
