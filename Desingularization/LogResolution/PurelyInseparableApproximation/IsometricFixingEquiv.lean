import Desingularization.LogResolution.PurelyInseparableApproximation.CoefficientAutomorphism

section ClosureExtension

open MvPolynomial IntermediateField Filter Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

include hPc in
lemma coe_adjoinRange_mem (z : adjoinRange P w) : (z : H) ∈ Pc := by
  rw [← SetLike.mem_coe, hPc]
  apply subset_closure
  rw [SetLike.mem_coe, adjoinVariables_eq_adjoinRange]
  exact z.2

def toClosure (z : adjoinRange P w) : Pc := ⟨z, coe_adjoinRange_mem Pc hPc z⟩

lemma isometry_toClosure : Isometry (toClosure Pc hPc) := Isometry.of_dist_eq fun _ _ => rfl

lemma denseRange_toClosure : DenseRange (toClosure Pc hPc) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [hPc] at hx
  apply closure_mono _ hx
  intro y hy
  rw [SetLike.mem_coe, adjoinVariables_eq_adjoinRange] at hy
  exact ⟨toClosure Pc hPc ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

include hPc in
lemma completeSpace_topologicalClosure : CompleteSpace Pc := by
  have hcl : IsClosed (Pc : Set H) := by
    rw [hPc]
    exact isClosed_closure
  exact hcl.completeSpace_coe

lemma toClosure_mul (a b : adjoinRange P w) : toClosure Pc hPc (a * b) = toClosure Pc hPc a * toClosure Pc hPc b := rfl
lemma toClosure_add (a b : adjoinRange P w) : toClosure Pc hPc (a + b) = toClosure Pc hPc a + toClosure Pc hPc b := rfl
lemma toClosure_one : toClosure Pc hPc (1 : adjoinRange P w) = 1 := rfl
lemma toClosure_zero : toClosure Pc hPc (0 : adjoinRange P w) = 0 := rfl

variable (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)

include hg in
lemma isometry_toClosure_coeffAutOnAdjoin : Isometry fun z => toClosure Pc hPc (coeffAutOnAdjoin hG g z) := by
  refine Isometry.of_dist_eq fun a b => ?_
  show dist ((coeffAutOnAdjoin hG g a : adjoinRange P w) : H) (coeffAutOnAdjoin hG g b) = dist (a : H) b
  rw [dist_eq_norm, dist_eq_norm, ← AddSubgroupClass.coe_sub, ← AddSubgroupClass.coe_sub,
    ← map_sub, norm_coeffAutOnAdjoin hG g hg]

noncomputable def closureExtension : Pc → Pc :=
  (IsUniformInducing.isDenseInducing (isometry_toClosure Pc hPc).isUniformInducing
    (denseRange_toClosure Pc hPc)).extend fun z => toClosure Pc hPc (coeffAutOnAdjoin hG g z)

include hg in
lemma closureExtension_toClosure (z : adjoinRange P w) : closureExtension hG Pc hPc g (toClosure Pc hPc z) = toClosure Pc hPc (coeffAutOnAdjoin hG g z) := by
  have := completeSpace_topologicalClosure Pc hPc
  exact uniformly_extend_of_ind (isometry_toClosure Pc hPc).isUniformInducing (denseRange_toClosure Pc hPc)
    (isometry_toClosure_coeffAutOnAdjoin hG Pc hPc g hg).uniformContinuous z

include hg in
lemma continuous_closureExtension : Continuous (closureExtension hG Pc hPc g) := by
  have := completeSpace_topologicalClosure Pc hPc
  exact (uniformContinuous_uniformly_extend (isometry_toClosure Pc hPc).isUniformInducing
    (denseRange_toClosure Pc hPc) (isometry_toClosure_coeffAutOnAdjoin hG Pc hPc g hg).uniformContinuous).continuous

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))
  (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
include hg

lemma closureExtension_mul (a b : Pc) :
    closureExtension hG Pc hPc g (a * b) = closureExtension hG Pc hPc g a * closureExtension hG Pc hPc g b := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  refine (denseRange_toClosure Pc hPc).induction_on₂
    (p := fun a b => closureExtension hG Pc hPc g (a * b) = closureExtension hG Pc hPc g a * closureExtension hG Pc hPc g b) ?_ ?_ a b
  · exact isClosed_eq (hc.comp continuous_mul)
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
  · intro z z'
    rw [← toClosure_mul, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg,
      map_mul, toClosure_mul]

lemma closureExtension_add (a b : Pc) :
    closureExtension hG Pc hPc g (a + b) = closureExtension hG Pc hPc g a + closureExtension hG Pc hPc g b := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  refine (denseRange_toClosure Pc hPc).induction_on₂
    (p := fun a b => closureExtension hG Pc hPc g (a + b) = closureExtension hG Pc hPc g a + closureExtension hG Pc hPc g b) ?_ ?_ a b
  · exact isClosed_eq (hc.comp continuous_add)
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  · intro z z'
    rw [← toClosure_add, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g hg,
      map_add, toClosure_add]

lemma closureExtension_one : closureExtension hG Pc hPc g 1 = 1 := by
  rw [← toClosure_one Pc hPc, closureExtension_toClosure hG Pc hPc g hg, map_one, toClosure_one]

lemma closureExtension_zero : closureExtension hG Pc hPc g 0 = 0 := by
  rw [← toClosure_zero Pc hPc, closureExtension_toClosure hG Pc hPc g hg, map_zero, toClosure_zero]

noncomputable def closureExtensionRingHom : Pc →+* Pc where
  toFun := closureExtension hG Pc hPc g
  map_one' := closureExtension_one hG Pc hPc g hg
  map_mul' := closureExtension_mul hG Pc hPc g hg
  map_zero' := closureExtension_zero hG Pc hPc g hg
  map_add' := closureExtension_add hG Pc hPc g hg

lemma norm_symm_apply_eq : ∀ c : P, ‖((g.symm c : P) : H)‖ = ‖(c : H)‖ := by
  intro c
  have h := hg (g.symm c)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm

lemma closureExtension_symm_closureExtension (a : Pc) : closureExtension hG Pc hPc g.symm (closureExtension hG Pc hPc g a) = a := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  have hc' := continuous_closureExtension hG Pc hPc g.symm (norm_symm_apply_eq g hg)
  refine (denseRange_toClosure Pc hPc).induction_on
    (p := fun a => closureExtension hG Pc hPc g.symm (closureExtension hG Pc hPc g a) = a)
    a (isClosed_eq (hc'.comp hc) continuous_id) ?_
  intro z
  rw [closureExtension_toClosure hG Pc hPc g hg, closureExtension_toClosure hG Pc hPc g.symm (norm_symm_apply_eq g hg), coeffAutOnAdjoin_symm_coeffAutOnAdjoin]

lemma closureExtension_eq_self_of_mem (K' : Subfield H) (hK'P : K' ≤ P)
    (hgK : ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c) (Kc : Subfield H)
    (hKc : (Kc : Set H) = closure (DeckTransformations.adjoinVariables K' w : Set H)) (a : Pc) (ha : (a : H) ∈ Kc) :
    closureExtension hG Pc hPc g a = a := by
  have hc := continuous_closureExtension hG Pc hPc g hg
  have hRat : DeckTransformations.adjoinVariables K' w ≤ DeckTransformations.adjoinVariables P w := sup_le_sup_right hK'P _
  set T : Set Pc := {b | (b : H) ∈ DeckTransformations.adjoinVariables K' w}
  have hT : T ⊆ {b | closureExtension hG Pc hPc g b = b} := by
    intro b hb
    have hbL : (b : H) ∈ adjoinRange P w := by
      have h := hRat hb
      rw [adjoinVariables_eq_adjoinRange] at h
      exact h
    have e : b = toClosure Pc hPc ⟨b, hbL⟩ := rfl
    show closureExtension hG Pc hPc g b = b
    rw [e, closureExtension_toClosure hG Pc hPc g hg, coeffAutOnAdjoin_eq_self_of_mem_adjoinVariables hG g K' hK'P hgK ⟨b, hbL⟩ hb]
  have hcl := closure_minimal hT (isClosed_eq hc continuous_id)
  apply hcl
  rw [closure_subtype]
  rw [← SetLike.mem_coe, hKc] at ha
  apply closure_mono _ ha
  intro x hx
  have hxP : x ∈ Pc := by
    rw [← SetLike.mem_coe, hPc]
    exact subset_closure (hRat hx)
  exact ⟨⟨x, hxP⟩, hx, rfl⟩

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end ClosureExtension

section ClosureExtensionPartialSums

open MvPolynomial IntermediateField Filter Topology Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def partialSum (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    MvPolynomial (Fin m) P :=
  ∑ I ∈ S, monomial I (MvPowerSeries.coeff I c)

omit [CompleteSpace H] in
lemma aeval_partialSum (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    aeval w (partialSum S c) = ∑ I ∈ S, ((MvPowerSeries.coeff I c : P) : H) * monomialValue w I := by
  simp [partialSum, map_sum, aeval_monomial, monomialValue]
  rfl

omit [IsUltrametricDist H] [CompleteSpace H] in
lemma partialSum_map (g : P ≃+* P) (S : Finset (Fin m →₀ ℕ)) (c : MvPowerSeries (Fin m) P) :
    (partialSum S c).map (g : P →+* P) = partialSum S (MvPowerSeries.map (g : P →+* P) c) := by
  simp [partialSum, map_sum, map_monomial, MvPowerSeries.coeff_map]

omit [CompleteSpace H] in
lemma isRestricted_map_subtype (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map P.subtype c) := by
  intro δ hδ
  simpa [MvPowerSeries.coeff_map] using hc δ hδ

omit [CompleteSpace H] in
lemma isRestricted_map_of_isometric (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map (g : P →+* P) c) := by
  intro δ hδ
  convert hc δ hδ using 3 with I
  rw [MvPowerSeries.coeff_map]
  rw [show ‖((g : P →+* P) (MvPowerSeries.coeff I c))‖ = ‖MvPowerSeries.coeff I c‖ from hg _]

lemma tendsto_aeval_partialSum (hw : ∀ j, ‖w j‖ ≤ 1) (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Tendsto (fun S => aeval w (partialSum S c)) atTop
      (𝓝 (Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c))) := by
  have hs := (summable_coeff_mul_monomialValue hw (isRestricted_map_subtype c hc)).hasSum
  have e : (fun S => aeval w (partialSum S c)) = fun S : Finset (Fin m →₀ ℕ) =>
      ∑ I ∈ S, MvPowerSeries.coeff I (MvPowerSeries.map P.subtype c) * monomialValue w I := by
    funext S; rw [aeval_partialSum]; simp [MvPowerSeries.coeff_map]
  rw [e]
  exact hs

variable (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H) (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

include hG hPc in
lemma evalTsum_map_subtype_mem (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c) ∈ Pc := by
  have hcl : IsClosed (Pc : Set H) := by rw [hPc]; exact isClosed_closure
  refine hcl.mem_of_tendsto (tendsto_aeval_partialSum hG.1 c hc) (Eventually.of_forall fun S => ?_)
  rw [← coe_aevalEquivField_algebraMap hG]
  exact coe_adjoinRange_mem Pc hPc _

lemma tendsto_toClosure_partialSum (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Tendsto (fun S => toClosure Pc hPc ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField
      (algebraMap _ (FractionRing _) (partialSum S c)))) atTop
      (𝓝 ⟨_, evalTsum_map_subtype_mem hG Pc hPc c hc⟩) := by
  rw [tendsto_subtype_rng]
  have := tendsto_aeval_partialSum hG.1 c hc
  simpa [toClosure, coe_aevalEquivField_algebraMap hG] using this

lemma closureExtension_evalTsum (g : P ≃+* P) (hg : ∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖)
    (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    closureExtension hG Pc hPc g ⟨_, evalTsum_map_subtype_mem hG Pc hPc c hc⟩ =
      ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg c hc)⟩ := by
  have h1 := tendsto_toClosure_partialSum hG Pc hPc c hc
  have h2 := ((continuous_closureExtension hG Pc hPc g hg).tendsto _).comp h1
  have h3 := tendsto_toClosure_partialSum hG Pc hPc _ (isRestricted_map_of_isometric g hg c hc)
  have h4 : (closureExtension hG Pc hPc g ∘ fun S => toClosure Pc hPc ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField
      (algebraMap _ (FractionRing _) (partialSum S c)))) = fun S => toClosure Pc hPc
        ((algebraicIndependent_of_isGaussVariables P w hG).aevalEquivField (algebraMap _ (FractionRing _)
          (partialSum S (MvPowerSeries.map (g : P →+* P) c)))) := by
    funext S
    rw [Function.comp_apply, closureExtension_toClosure hG Pc hPc g hg, coeffAutOnAdjoin_aevalEquivField, partialSum_map]
  rw [h4] at h2
  exact tendsto_nhds_unique h2 h3

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end ClosureExtensionPartialSums

section SeparableApproximation

open Polynomial IntermediateField

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

lemma exists_pos_le_norm_sub_of_finite {C : Type*} [NormedField C] (s : Set C) (hs : s.Finite) :
    ∃ δ > (0 : ℝ), ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → δ ≤ ‖x - x'‖ := by
  classical
  set T := (hs.prod hs).toFinset.filter (fun q : C × C => q.1 ≠ q.2)
  by_cases hT : T.Nonempty
  · obtain ⟨q, hq, hmin⟩ := T.exists_min_image (fun q => ‖q.1 - q.2‖) hT
    have hq' := (Finset.mem_filter.1 hq).2
    refine ⟨‖q.1 - q.2‖, norm_pos_iff.2 (sub_ne_zero.2 hq'), fun x hx x' hx' hne => ?_⟩
    exact hmin (x, x') (Finset.mem_filter.2 ⟨by simp [hx, hx'], hne⟩)
  · refine ⟨1, one_pos, fun x hx x' hx' hne => absurd ⟨(x, x'), ?_⟩ hT⟩
    exact Finset.mem_filter.2 ⟨by simp [hx, hx'], hne⟩

section
variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {H : Type u} [NormedField H] [Algebra K H] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem mem_range_of_isSeparable_of_approx (hK : ∀ c : K, ‖algebraMap K H c‖ = ‖c‖) (d : H) (hd : IsSeparable K d)
    (happrox : ∀ ε > (0 : ℝ), ∃ a : H, (∃ e : ℕ, a ^ p ^ e ∈ (algebraMap K H).range) ∧
      ‖d - a‖ < ε) : d ∈ (algebraMap K H).range := by
  classical
  let C := AlgebraicClosure K
  let _ : NontriviallyNormedField C := spectralNorm.nontriviallyNormedField K C
  let _ : NormedAlgebra K C := spectralNorm.normedAlgebra K C
  have := IsKrasner.of_completeSpace_of_normal K C
  have hp := (Fact.out : p.Prime)
  have hdi : IsIntegral K d := hd.isIntegral
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_le_norm_sub_of_finite ((minpoly K d).rootSet C) (rootSet_finite _ _)
  obtain ⟨a, ⟨e, k, hk⟩, hda⟩ := happrox δ hδ
  have hai : IsIntegral K a := by
    refine ⟨X ^ (p ^ e) - Polynomial.C k, monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero), ?_⟩
    simp [eval₂_sub, hk]
  set L0 := IntermediateField.adjoin K ({d, a} : Set H) with hL0
  have hdL : d ∈ L0 := subset_adjoin K _ (by simp)
  have haL : a ∈ L0 := subset_adjoin K _ (by simp)
  have : FiniteDimensional K L0 := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    rcases hx with rfl | hx
    · exact hdi
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hai)
  have : Algebra.IsAlgebraic K L0 := Algebra.IsAlgebraic.of_finite K L0
  let ι : L0 →ₐ[K] C := IsAlgClosed.lift
  have hnorm : ∀ z : L0, ‖ι z‖ = ‖(z : H)‖ := by
    intro z
    have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
    rw [NormedAlgebra.norm_eq_spectralNorm K, spectralNorm, minpoly.algHom_eq ι ι.injective,
      show (z : H) = L0.val z from rfl, norm_eq_spectralValue_minpoly hK _ (hz.map L0.val),
      minpoly.algHom_eq L0.val L0.val.injective]
  set x := ι ⟨d, hdL⟩ with hxdef
  set y := ι ⟨a, haL⟩ with hydef
  have hmx : minpoly K x = minpoly K d := by
    rw [hxdef, minpoly.algHom_eq ι ι.injective, IntermediateField.minpoly_eq]
  have hxint : IsIntegral K x := (Algebra.IsIntegral.isIntegral (⟨d, hdL⟩ : L0)).map ι
  have hxsep : (minpoly K x).Separable := by rw [hmx]; exact hd
  have hsp : ((minpoly K x).map (algebraMap K C)).Splits := IsAlgClosed.splits _
  have hyi : IsIntegral K y := (Algebra.IsIntegral.isIntegral (⟨a, haL⟩ : L0)).map ι
  have hkr : ∀ x' : C, IsConjRoot K x x' → x ≠ x' → ‖x - y‖ < ‖x - x'‖ := by
    intro x' hx' hne
    have hxr : x ∈ (minpoly K d).rootSet C := by
      rw [← hmx]; exact (isConjRoot_iff_mem_minpoly_rootSet hxint).1 IsConjRoot.refl
    have hx'r : x' ∈ (minpoly K d).rootSet C := by
      rw [← hmx]; exact (isConjRoot_iff_mem_minpoly_rootSet hxint).1 hx'
    have h1 : ‖x - y‖ = ‖d - a‖ := by rw [hxdef, hydef, ← map_sub, hnorm]; rfl
    rw [h1]; exact hda.trans_le (hδs x hxr x' hx'r hne)
  have hxy := IsKrasner.krasner hxsep hsp hyi hkr
  have hyp : y ∈ perfectClosure K C := by
    rw [mem_perfectClosure_iff]
    refine ⟨e, k, ?_⟩
    rw [ringExpChar.eq K p]
    have : (⟨a, haL⟩ : L0) ^ p ^ e = algebraMap K L0 k := Subtype.ext (by simp [hk])
    rw [hydef, ← map_pow, this, ι.commutes]
  have hxp : x ∈ perfectClosure K C := (adjoin_simple_le_iff.2 hyp) hxy
  have hxs : x ∈ separableClosure K C := (mem_separableClosure_iff).2 hxsep
  have hbot : x ∈ (⊥ : IntermediateField K C) := by
    rw [← separableClosure_inf_perfectClosure]; exact ⟨hxs, hxp⟩
  obtain ⟨k', hk'⟩ := IntermediateField.mem_bot.1 hbot
  refine ⟨k', ?_⟩
  have : algebraMap K L0 k' = ⟨d, hdL⟩ := ι.injective (by
    show ι (algebraMap K L0 k') = ι ⟨d, hdL⟩
    rw [ι.commutes]; exact hk')
  exact congrArg Subtype.val this

end

section
variable {K : Type u} [NormedField K] [CompleteSpace K] {H : Type u} [NormedField H]
  [IsUltrametricDist H] [Algebra K H] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem exists_pow_mem_range_of_isIntegral_of_approx (hK : ∀ c : K, ‖algebraMap K H c‖ = ‖c‖) (c : H) (hc : IsIntegral K c)
    (happrox : ∀ ε > (0 : ℝ), ∃ a : H, (∃ e : ℕ, a ^ p ^ e ∈ (algebraMap K H).range) ∧
      ‖c - a‖ < ε) : ∃ e : ℕ, c ^ p ^ e ∈ (algebraMap K H).range := by
  have hp := (Fact.out : p.Prime)
  haveI : CharP H p := charP_of_injective_algebraMap (algebraMap K H).injective p
  obtain ⟨n, g, hgs, hgf⟩ := exists_separable_of_irreducible p (minpoly.irreducible hc) hp.ne_zero
  set d := c ^ p ^ n with hd
  have hdg : aeval d g = 0 := by
    rw [hd, ← expand_aeval, hgf, minpoly.aeval]
  have hdi : IsIntegral K d := hc.pow _
  have hdsep : IsSeparable K d := hgs.of_dvd (minpoly.dvd K d hdg)
  have happ' : ∀ ε > (0 : ℝ), ∃ a : H, (∃ e : ℕ, a ^ p ^ e ∈ (algebraMap K H).range) ∧
      ‖d - a‖ < ε := by
    intro ε hε
    obtain ⟨a, ⟨e, he⟩, ha⟩ := happrox (min ε 1) (lt_min hε one_pos)
    refine ⟨a ^ p ^ n, ⟨e, ?_⟩, ?_⟩
    · rw [← pow_mul, mul_comm, pow_mul]; exact Subring.pow_mem _ he _
    · rw [hd, ← sub_pow_char_pow, norm_pow]
      have h1 : ‖c - a‖ < 1 := ha.trans_le (min_le_right _ _)
      calc ‖c - a‖ ^ p ^ n ≤ ‖c - a‖ :=
            pow_le_of_le_one (norm_nonneg _) h1.le (pow_ne_zero _ hp.ne_zero)
        _ < ε := ha.trans_le (min_le_left _ _)
  by_cases hnt : ∃ k : K, 1 < ‖k‖
  · let _ : NontriviallyNormedField K := { (inferInstance : NormedField K) with non_trivial := hnt }
    have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      fun a b => by
        rw [← hK, ← hK, ← hK, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
    exact ⟨n, mem_range_of_isSeparable_of_approx hK d hdsep happ'⟩
  · push Not at hnt
    obtain ⟨a, ⟨f, k, hk⟩, ha⟩ := happ' 1 one_pos
    have hai : IsIntegral K a := by
      refine ⟨X ^ (p ^ f) - Polynomial.C k, monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero), ?_⟩
      simp [eval₂_sub, hk]
    have hda : d = a := by
      by_contra hne
      have := norm_eq_one_of_isIntegral_of_ne_zero (fun k => (hK k).trans_le (hnt k)) (d - a) (hdi.sub hai)
        (sub_ne_zero.2 hne)
      linarith
    refine ⟨n + f, ?_⟩
    rw [pow_add, pow_mul, ← hd, hda]
    exact ⟨k, hk⟩

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end SeparableApproximation

section IsometricFixingEquiv

open Polynomial IntermediateField Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

universe u
namespace Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

lemma exists_isRestricted_of_memTateAlgebra {ρ : ℝ} {y : H} (h : DeckTransformations.MemTateAlgebra P w ρ y) :
    ∃ c : MvPowerSeries (Fin m) P, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖MvPowerSeries.coeff I c‖ ≤ ρ) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c) = y := by
  obtain ⟨c0, hc0, hP, rfl⟩ := h
  let c : MvPowerSeries (Fin m) P := fun I => ⟨MvPowerSeries.coeff I c0, (hP I).1⟩
  have hc : MvPowerSeries.map P.subtype c = c0 := by
    ext I
    rw [MvPowerSeries.coeff_map]
    rfl
  refine ⟨c, fun δ hδ => ?_, fun I => (hP I).2, by rw [hc]⟩
  exact hc0 δ hδ

lemma memTateAlgebra_evalTsum_of_norm_coeff_le {ρ : ℝ} (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c)
    (hρ : ∀ I, ‖MvPowerSeries.coeff I c‖ ≤ ρ) :
    DeckTransformations.MemTateAlgebra P w ρ (Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype c)) :=
  ⟨_, isRestricted_map_subtype c hc, fun I => by
    rw [MvPowerSeries.coeff_map]
    exact ⟨(MvPowerSeries.coeff I c).2, hρ I⟩, rfl⟩

end

def IsIsometricFixing {H : Type u} [NormedField H] (P K' : Subfield H) (g : P ≃+* P) : Prop :=
  (∀ c : P, ‖((g c : P) : H)‖ = ‖(c : H)‖) ∧ ∀ c : P, (c : H) ∈ K' → ((g c : P) : H) = c

lemma isIsometricFixing_trans {H : Type u} [NormedField H] {P K' : Subfield H} {g τ : P ≃+* P}
    (hg : IsIsometricFixing P K' g) (hτ : IsIsometricFixing P K' τ) : IsIsometricFixing P K' (g.trans τ) :=
  ⟨fun c => (hτ.1 (g c)).trans (hg.1 c), fun c hc => by
    show ((τ (g c) : P) : H) = c
    have h1 : ((g c : P) : H) = c := hg.2 c hc
    have h2 : g c = c := Subtype.ext h1
    rw [h2]
    exact hτ.2 c hc⟩

lemma isIsometricFixing_refl {H : Type u} [NormedField H] (P K' : Subfield H) :
    IsIsometricFixing P K' (RingEquiv.refl P) := ⟨fun _ => rfl, fun _ _ => rfl⟩

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P K' : Subfield H} {w : Fin m → H} (hG : DeckTransformations.IsGaussVariables P w) (Pc : Subfield H)
  (hPc : (Pc : Set H) = closure (DeckTransformations.adjoinVariables P w : Set H))

noncomputable def closureExtensionEquiv (g : P ≃+* P) (hg : IsIsometricFixing P K' g) : Pc ≃+* Pc :=
  { closureExtensionRingHom hG Pc hPc g hg.1 with
    invFun := closureExtension hG Pc hPc g.symm
    left_inv := fun a => closureExtension_symm_closureExtension hG Pc hPc g hg.1 a
    right_inv := fun a => by
      have := closureExtension_symm_closureExtension hG Pc hPc g.symm (norm_symm_apply_eq g hg.1) a
      rwa [RingEquiv.symm_symm] at this }

lemma closureExtensionEquiv_apply (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (a : Pc) :
    closureExtensionEquiv hG Pc hPc g hg a = closureExtension hG Pc hPc g a := rfl

lemma closureExtensionEquiv_evalTsum (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (c : MvPowerSeries (Fin m) P) (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    closureExtensionEquiv hG Pc hPc g hg ⟨_, evalTsum_map_subtype_mem hG Pc hPc c hc⟩ =
      ⟨_, evalTsum_map_subtype_mem hG Pc hPc _ (isRestricted_map_of_isometric g hg.1 c hc)⟩ :=
  closureExtension_evalTsum hG Pc hPc g hg.1 c hc

end
end Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

end IsometricFixingEquiv
