module

public import Desingularization.LogResolution.OrthonormalFrames.ReductionSubalgebraIndependence
public import Desingularization.LogResolution.IsometricExtensions.TateAlgebra
public import Desingularization.LogResolution.PurelyInseparableApproximation.TateAlgebraPolynomialValues
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

@[expose] public section

section RestrictTaylorCompletion

section AlgebraicIndependentSpanOfReduction

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m}
variable (hR : RestrictTaylorProperties T)
include hR

lemma memTateAlgebra_eval_of_coeff_norm_le_one [CompleteSpace P] (C' : MvPolynomial (Fin m) P) (hC : ∀ I, C'.coeff I ∈ T.K' ∧ ‖C'.coeff I‖ ≤ 1)
    (w : Fin m → P) : MemTateAlgebra T.K' w 1 (MvPolynomial.eval w C') := by
  refine ⟨C', Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_coe C', fun I => ?_, ?_⟩
  · rw [MvPolynomial.coeff_coe]; exact hC I
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; rfl

lemma exists_memTateAlgebra_norm_sub_sum_lt_one [CompleteSpace P] (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (wK : Fin m → T.KK)
    (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toUltrametricSetting.adjoinRangeClosure)
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (wK i)))
    {s : ℕ} (bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (yb : Fin s → T.KK)
    (hbA : ∀ i, (yb i : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) (hb1 : ∀ i, ‖(yb i : P)‖ ≤ 1)
    (hbr : ∀ i, (bb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (yb i)))
    (hspan : ∀ f ∈ reductionSubalgebra hR, f ∈ Submodule.span (Algebra.adjoin (residueSubfield T.K') (Set.range wb)) (Set.range bb)) :
    ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, ‖y‖ ≤ 1 → ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 (c i)) ∧
      ‖y - ∑ i, c i * (yb i : P)‖ < 1 := by
  classical
  intro y hy hy1
  set yK : T.KK := ⟨y, hR.sub y hy⟩
  obtain ⟨G, hG⟩ := exists_mvPolynomial_eq_reduction_restrictTaylor hR hy hy1 (x := yK)
  have hGMemReduction : G ∈ reductionSubalgebra hR := ⟨yK, hy, hy1, hG⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan G hGMemReduction)
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (residueSubfield T.K'), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) ∈ (MvPolynomial.aeval (R := residueSubfield T.K') wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_unitBall_lift_of_residueSubfield T.K' (Q i)
  set C' : Fin s → MvPolynomial (Fin m) P := fun i => MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i) with hC'def
  have hC' : ∀ i I, (C' i).coeff I ∈ T.K' ∧ ‖(C' i).coeff I‖ ≤ 1 := fun i I => by
    rw [hC'def, MvPolynomial.coeff_map]; exact ⟨hQ'K i I, Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _⟩
  set cK : Fin s → T.KK := fun i => evalAmbient (C' i) (fun I => (hC' i I).1) wK with hcK
  have hcK1 : ∀ i, ‖(cK i : P)‖ ≤ 1 := fun i => by
    rw [hcK, coe_evalAmbient]; exact norm_eval_le_of_norm_coeff_le hw1 _ zero_le_one fun I => (hC' i I).2
  refine ⟨fun i => (cK i : P), fun i => ?_, ?_⟩
  · have := memTateAlgebra_eval_of_coeff_norm_le_one hR (C' i) (hC' i) (fun i => (wK i : P))
    rw [← coe_evalAmbient (C' i) (fun I => (hC' i I).1) wK] at this
    exact this
  set d : T.KK := yK - ∑ i, cK i * yb i with hd
  have hdc : (d : P) = y - ∑ i, (cK i : P) * (yb i : P) := by rw [hd]; push_cast; rfl
  rw [← hdc]
  have hdA : (d : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := by
    rw [hdc]
    exact (adjoinRangeClosureSubring T.toUltrametricSetting).sub_mem hy (Subring.sum_mem _ fun i _ => (adjoinRangeClosureSubring T.toUltrametricSetting).mul_mem
      (evalAmbient_mem_adjoinRangeClosure _ _ _ hwA) (hbA i))
  have hterm1 : ∀ i, ‖(cK i : P) * (yb i : P)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hcK1 i) (norm_nonneg _) (hb1 i)
  have hd1 : ‖(d : P)‖ ≤ 1 := by
    rw [hdc, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm1 i
  refine norm_lt_one_of_reduction_restrictTaylor_eq_zero hR hdA hd1 ?_
  have hint : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.restrictTaylor (cK i * yb i)) := fun i => hasIntegralCoeffs_restrictTaylor hR (hterm1 i)
  have hsumI := reduction_sum_and_hasIntegralCoeffs_sum Finset.univ (fun i => T.restrictTaylor (cK i * yb i)) hint
  have hres : T.restrictTaylor d = T.restrictTaylor yK - ∑ i, T.restrictTaylor (cK i * yb i) := by
    rw [hd, ← restrictTaylorHom_apply hR, map_sub, map_sum]; rfl
  have hred : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (cK i * yb i)) =
      ((MvPolynomial.aeval wb (Q i) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [(hR.add _ _).2, Desingularization.NilpotentDerivations.Reduction.reduction_mul (hasIntegralCoeffs_restrictTaylor hR (hcK1 i)) (hasIntegralCoeffs_restrictTaylor hR (hb1 i)), MvPolynomial.coe_mul, hbr,
      reduction_restrictTaylor_evalAmbient hR wK hw1 wb (fun a => hwr a) (C' i) (hC' i) (Q' i) (Q i) rfl (hQ'r i)]
  rw [hres, Desingularization.NilpotentDerivations.Reduction.reduction_sub (hasIntegralCoeffs_restrictTaylor hR hy1) hsumI.2, hsumI.1, ← hG]
  simp_rw [hred]
  rw [sub_eq_zero]
  have : G = ∑ i, MvPolynomial.aeval wb (Q i) * bb i := by
    rw [← hr]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end AlgebraicIndependentSpanOfReduction

section RestrictTaylorCompletion

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} (hR : RestrictTaylorProperties T)
include hR

noncomputable def restrictTaylorBounded : T.KK →+* Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P :=
  (restrictTaylorHom hR).codRestrict (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) fun x => (hR.iso x).1

noncomputable def restrictTaylorCompletion : T.KK →+* completedSeriesField m P := (boundedSeriesToCompletion m P).comp (restrictTaylorBounded hR)

lemma norm_restrictTaylorCompletion (x : T.KK) : ‖restrictTaylorCompletion hR x‖ = ‖(x : P)‖ := by
  rw [restrictTaylorCompletion, RingHom.comp_apply, norm_boundedSeriesToCompletion]; exact supNorm_restrictTaylor hR x

lemma restrictTaylorCompletion_of_mem_coeffField {x : T.KK} (hx : (x : P) ∈ T.K') : restrictTaylorCompletion hR x = completionC m P x := by
  rw [restrictTaylorCompletion, RingHom.comp_apply, completionC, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (hR.cst x hx)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma eval₂_boundedSeriesToCompletion (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (G₀ : MvPolynomial (Fin m) P) :
    MvPolynomial.eval₂ (completionC m P) (fun i => boundedSeriesToCompletion m P (f i)) G₀ =
      boundedSeriesToCompletion m P ⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
        hasBoundedCoeffs_eval₂ G₀ _ fun i => (f i).2⟩ := by
  have e : (⟨MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) (fun i => (f i : MvPowerSeries (Fin m) P)) G₀,
      hasBoundedCoeffs_eval₂ G₀ _ fun i => (f i).2⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = MvPolynomial.eval₂ (boundedC m P) f G₀ := by
    apply Subtype.ext
    show _ = (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P).subtype (MvPolynomial.eval₂ (boundedC m P) f G₀)
    rw [MvPolynomial.eval₂_comp_left]; rfl
  rw [e, MvPolynomial.eval₂_comp_left]; rfl

lemma isGaussVariables_boundedSeriesToCompletion_of_reduction (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P))
    (hind : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb) : IsGaussVariables (constantSubfield m P) (fun i => boundedSeriesToCompletion m P (f i)) := by
  refine ⟨fun i => by rw [norm_boundedSeriesToCompletion]; exact supNorm_le_one_of_hasIntegralCoeffs (hf i), fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (completionC m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨G₀, rfl⟩ := hr
  rw [MvPolynomial.eval_map, eval₂_boundedSeriesToCompletion, norm_boundedSeriesToCompletion, MvPolynomial.coeff_map, norm_completionC]
  have hK : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ (⊤ : Subfield P), ‖x‖ = r := fun r hr => by
    obtain ⟨a, ha⟩ := hP r hr; exact ⟨a, trivial, ha⟩
  have hind1 : AlgebraicIndependent (residueSubfield (⊤ : Subfield P)) wb :=
    hind.restrictScalars (Subtype.val_injective)
  have hind2 : AlgebraicIndependent (residueSubfield (⊤ : Subfield P)) fun i => Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P) := by
    have := hind1.map' (f := ((MvPolynomial.coeToMvPowerSeries.algHom (Desingularization.NilpotentDerivations.Reduction.residueField P)).restrictScalars
      (residueSubfield (⊤ : Subfield P)) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) →ₐ[residueSubfield (⊤ : Subfield P)] MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
      (MvPolynomial.coe_injective _ _)
    convert this using 1
    funext a; rw [← hwb a]; rfl
  exact norm_coeff_le_supNorm_eval₂_of_reduction_indep (⊤ : Subfield P) hK (fun i => (f i : MvPowerSeries (Fin m) P)) hf hind2 G₀
    (fun _ => trivial) I

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma isRestricted_eval₂ {τ : Type*} (G : MvPolynomial τ P) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P) f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_C a
  | add a b ha hb => rw [MvPolynomial.eval₂_add]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_add ha hb
  | mul_X a i ha => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_mul ha (hf i)

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_add (hf a) ih

noncomputable def liftedGeneratorCompletion {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (i : Fin s) : completedSeriesField m P :=
  boundedSeriesToCompletion m P ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
    hasBoundedCoeffs_coe _⟩

lemma exists_isBoundedPolynomialCombination_norm_sub_lt_one (f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P))
    (hfr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i : MvPowerSeries (Fin m) P)) (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i : MvPowerSeries (Fin m) P))
    {s : ℕ} (bt' : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P))
    (hspan : Submodule.span (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = ⊤)
    (Z : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
    ∃ l, IsBoundedPolynomialCombination (constantSubfield m P) (fun i => boundedSeriesToCompletion m P (f i)) (liftedGeneratorCompletion bt') l ∧
      ‖boundedSeriesToCompletion m P ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
        hasBoundedCoeffs_coe _⟩ - l‖ < 1 := by
  classical
  set bt := fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i) with hbt
  have hZ : MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) Z ∈ Submodule.span
      (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb)) (Set.range bt) := by rw [hspan]; trivial
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P), MvPolynomial.aeval wb Q = r i := by
    intro i
    have h3 : ((r i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) ∈ (MvPolynomial.aeval (R := Desingularization.NilpotentDerivations.Reduction.residueField P) wb).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (r i).2
    exact h3
  choose Q hQ using hQ
  choose Q' hQ' using fun i => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (Q i)
  have hfi : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs ((fun a => (f a : MvPowerSeries (Fin m) P)) i) := hf
  set Gs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (Q' i) with hGs
  have hGsI : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (Gs i) := fun i => hasIntegralCoeffs_eval₂ _ _ hfi
  have hGsB : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Gs i) := fun i => ⟨1, hGsI i⟩
  have hGs2 : ∀ i, Gs i = MvPolynomial.eval₂ (C : P →+* MvPowerSeries (Fin m) P)
      (fun a => (f a : MvPowerSeries (Fin m) P)) (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i)) := fun i => by
    rw [hGs, MvPolynomial.eval₂_map]
  set g : Fin s → completedSeriesField m P := fun i => boundedSeriesToCompletion m P ⟨Gs i, hGsB i⟩ with hg
  have hgPW : ∀ i, g i ∈ polynomialValues (constantSubfield m P) (fun i => boundedSeriesToCompletion m P (f i)) := by
    intro i
    obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq_eval₂_completionC (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i)) (fun i => boundedSeriesToCompletion m P (f i))
    refine ⟨A', ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, hA', eval₂_boundedSeriesToCompletion]
    exact congrArg (boundedSeriesToCompletion m P) (Subtype.ext (hGs2 i).symm)
  refine ⟨∑ i, g i * liftedGeneratorCompletion bt' i, ⟨g, fun i => ⟨hgPW i, ?_⟩, rfl⟩, ?_⟩
  · rw [hg, norm_boundedSeriesToCompletion]; exact supNorm_le_one_of_hasIntegralCoeffs (hGsI i)
  set Bs : Fin s → MvPowerSeries (Fin m) P := fun i =>
    ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hBs
  set Zs : MvPowerSeries (Fin m) P :=
    ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Z : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) with hZs
  have hcoeI : ∀ Y : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P), Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype Y :
      MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P)) := fun Y I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  set D := Zs - ∑ i, Gs i * Bs i with hD
  have hDB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs D := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_coe _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hGsB i) (hasBoundedCoeffs_coe _))
  have hΦD : boundedSeriesToCompletion m P ⟨Zs, hasBoundedCoeffs_coe _⟩ - ∑ i, g i * liftedGeneratorCompletion bt' i = boundedSeriesToCompletion m P ⟨D, hDB⟩ := by
    have e : (⟨D, hDB⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = ⟨Zs, hasBoundedCoeffs_coe _⟩ - ∑ i, (⟨Gs i, hGsB i⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) *
        ⟨Bs i, hasBoundedCoeffs_coe _⟩ := by
      apply Subtype.ext; simp [hD]
    rw [e, map_sub, map_sum]
    simp only [map_mul]
    rfl
  rw [hΦD, norm_boundedSeriesToCompletion]
  show Desingularization.NonarchimedeanAnalysis.supNorm D < 1
  have hprodI : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (Gs i * Bs i) := fun i => Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_mul (hGsI i) (hcoeI _)
  have hsumI := reduction_sum_and_hasIntegralCoeffs_sum Finset.univ (fun i => Gs i * Bs i) hprodI
  have hDI : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs D := Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_sub (hcoeI Z) hsumI.2
  have hDr : Desingularization.NonarchimedeanAnalysis.IsRestricted D := Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_sub (Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_coe _)
    (isRestricted_sum _ _ fun i => Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_mul (by rw [hGs2]; exact isRestricted_eval₂ _ _ hfr)
      (Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_coe _))
  refine supNorm_lt_one_of_reduction_eq_zero hDr hDI ?_
  rw [hD, Desingularization.NilpotentDerivations.Reduction.reduction_sub (hcoeI Z) hsumI.2, hsumI.1, sub_eq_zero, reduction_coe_map_subtype]
  have hterm : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (Gs i * Bs i) =
      ((MvPolynomial.aeval wb (Q i) * bt i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    rw [Desingularization.NilpotentDerivations.Reduction.reduction_mul (hGsI i) (hcoeI _), hGs, reduction_eval₂_subtype_eq_aeval (Q' i) _ hfi wb hwb, hQ' i, reduction_coe_map_subtype,
      MvPolynomial.coe_mul]
  simp_rw [hterm]
  rw [← hr]
  have : ∑ i, (r i) • bt i = ∑ i, MvPolynomial.aeval wb (Q i) * bt i := by
    refine Finset.sum_congr rfl fun i _ => ?_; rw [hQ]; rfl
  rw [this]
  exact map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end RestrictTaylorCompletion

end RestrictTaylorCompletion

section MinpolyCoeffTateAlgebraIsometry

section TateAlgebraMapIsometry

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.TateFractionField

section
variable {P H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

lemma memTateAlgebra_zero (K' : Subfield P) {m : ℕ} (w : Fin m → P) : MemTateAlgebra K' w 1 (0 : P) :=
  ⟨0, fun ε hε => by simp [(not_le.2 hε)],
    fun I => by simp [zero_mem], by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]⟩

lemma memTateAlgebra_of_map_isometry (KK : Subfield P) (hKK : IsClosed (KK : Set P)) (K' : Subfield P)
    {m : ℕ} (w : Fin m → P) (hwKK : ∀ i, w i ∈ KK) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (φ : KK →+* H) (hφ : ∀ x, ‖φ x‖ = ‖(x : P)‖)
    (K'H : Subfield H) (hK'H : ∀ z, z ∈ K'H ↔ ∃ c : KK, (c : P) ∈ K' ∧ φ c = z)
    (wH : Fin m → H) (hwH : ∀ i, wH i = φ ⟨w i, hwKK i⟩)
    (x : KK) (hx : MemTateAlgebra K'H wH 1 (φ x)) : MemTateAlgebra K' w 1 (x : P) := by
  obtain ⟨c, hcr, hc, hce⟩ := hx
  have ha : ∀ I, ∃ b : KK, (b : P) ∈ K' ∧ φ b = coeff I c := fun I => (hK'H _).1 (hc I).1
  choose a ha1 ha2 using ha
  let s : MvPowerSeries (Fin m) P := fun I => ((a I : KK) : P)
  have hs : ∀ I, coeff I s = ((a I : KK) : P) := fun I => rfl
  have hsn : ∀ I, ‖coeff I s‖ = ‖coeff I c‖ := fun I => by rw [hs, ← hφ, ha2]
  have hsr : Desingularization.NonarchimedeanAnalysis.IsRestricted s := fun ε hε => (hcr ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢; rwa [hsn] at hI
  refine ⟨s, hsr, fun I => ⟨by rw [hs]; exact ha1 I, by rw [hsn]; exact (hc I).2⟩, ?_⟩
  have hsum := (summable_coeff_mul_monomialEval_of_isRestricted hw1 hsr).hasSum
  set S := ∑' I, coeff I s * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I with hSdef
  let w' : Fin m → KK := fun i => ⟨w i, hwKK i⟩
  let t : (Fin m →₀ ℕ) → KK := fun I => a I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w' I
  have ht : ∀ I, ((t I : KK) : P) = coeff I s * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I := fun I => by
    show KK.subtype (a I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w' I) = _
    rw [map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, map_finsuppProd]
    simp [w', hs]
  have hSK : S ∈ KK := hKK.mem_of_tendsto hsum (Eventually.of_forall fun F => by
    simp only [← ht]; exact sum_mem fun I _ => (t I).2)
  have hsumK : HasSum t ⟨S, hSK⟩ := by
    have hI : Topology.IsInducing (KK.subtype : KK → P) := Topology.IsInducing.subtypeVal
    refine (hI.hasSum_iff t ⟨S, hSK⟩).1 ?_
    simpa [Function.comp_def, ht] using hsum
  have hcont : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous
  have hsumH := hsumK.map φ hcont
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum wH c = φ ⟨S, hSK⟩ := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsumH.tsum_eq]
    congr 1; funext I
    simp only [Function.comp_apply, t, map_mul, ha2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, map_finsuppProd, map_pow, hwH]
    rfl
  have := (RingHom.injective φ) (hev.symm.trans hce)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hSdef]; exact congrArg Subtype.val this

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end TateAlgebraMapIsometry

section MinpolyCoeffTateAlgebraIsometry

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem minpoly_coeff_memTateAlgebra_of_isometry {P H : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (KK : Subfield P) (hKK : IsClosed (KK : Set P)) (K' : Subfield P) (hK'KK : K' ≤ KK)
    {m : ℕ} (w : Fin m → P) (hwKK : ∀ i, w i ∈ KK) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (φ : KK →+* H) (hφ : ∀ x, ‖φ x‖ = ‖(x : P)‖)
    (Kc : Subfield P) (hKc : (Kc : Set P) = closure (adjoinVariables K' w : Set P))
    (K'H : Subfield H) (hK'H : ∀ z, z ∈ K'H ↔ ∃ c : KK, (c : P) ∈ K' ∧ φ c = z)
    (wH : Fin m → H) (hwH : ∀ i, wH i = φ ⟨w i, hwKK i⟩)
    (KcH : Subfield H) (hKcH : (KcH : Set H) = closure (adjoinVariables K'H wH : Set H))
    (y : KK) (hy : ∀ i, MemTateAlgebra K'H wH 1 ((minpoly KcH (φ y)).coeff i : KcH)) :
    ∀ i, MemTateAlgebra K' w 1 ((minpoly Kc (y : P)).coeff i : Kc) := by
  classical
  have hRK : adjoinVariables K' w ≤ KK :=
    sup_le hK'KK (Subfield.closure_le.2 (Set.range_subset_iff.2 hwKK))
  have hKcKK : Kc ≤ KK := fun x hx => by
    rw [← SetLike.mem_coe, hKc] at hx
    exact hKK.closure_subset_iff.2 (fun z hz => hRK hz) hx
  have hR1 : adjoinVariables K' w ≤ Subfield.map KK.subtype ((adjoinVariables K'H wH).comap φ) := by
    refine sup_le (fun c hc => ⟨⟨c, hK'KK hc⟩, ?_, rfl⟩) (Subfield.closure_le.2 ?_)
    · exact (le_sup_left : K'H ≤ adjoinVariables K'H wH) ((hK'H _).2 ⟨_, hc, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      refine ⟨⟨w i, hwKK i⟩, ?_, rfl⟩
      exact (le_sup_right : Subfield.closure (Set.range wH) ≤ adjoinVariables K'H wH)
        (Subfield.subset_closure ⟨i, hwH i⟩)
  have hR1' : ∀ x : KK, (x : P) ∈ adjoinVariables K' w → φ x ∈ adjoinVariables K'H wH := fun x hx => by
    obtain ⟨x', hx', hxx⟩ := hR1 hx
    have : x' = x := Subtype.ext hxx
    subst this; exact hx'
  have hR2 : adjoinVariables K'H wH ≤ Subfield.map φ ((adjoinVariables K' w).comap KK.subtype) := by
    refine sup_le (fun z hz => ?_) (Subfield.closure_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hK'H z).1 hz
      exact ⟨c, (le_sup_left : K' ≤ adjoinVariables K' w) hc, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨w i, hwKK i⟩, (le_sup_right : Subfield.closure (Set.range w) ≤ adjoinVariables K' w)
        (Subfield.subset_closure ⟨i, rfl⟩), (hwH i).symm⟩
  have hiso : Isometry φ := AddMonoidHomClass.isometry_of_norm φ hφ
  have hinto : ∀ x : KK, (x : P) ∈ Kc → φ x ∈ KcH := fun x hx => by
    rw [← SetLike.mem_coe, hKc] at hx
    rw [← SetLike.mem_coe, hKcH]
    have hx' : x ∈ closure {z : KK | (z : P) ∈ adjoinVariables K' w} := by
      rw [closure_subtype]
      have hsub : (adjoinVariables K' w : Set P) ⊆ Subtype.val '' {z : KK | (z : P) ∈ adjoinVariables K' w} :=
        fun z hz => ⟨⟨z, hRK hz⟩, hz, rfl⟩
      exact closure_mono hsub hx
    exact map_mem_closure hiso.continuous hx' fun z hz => hR1' z hz
  have hA : IsClosed (φ '' {z : KK | (z : P) ∈ Kc}) := by
    have : CompleteSpace KK := hKK.completeSpace_coe
    have hcl : IsClosed {z : KK | (z : P) ∈ Kc} := by
      have : IsClosed (Kc : Set P) := by rw [hKc]; exact isClosed_closure
      exact this.preimage continuous_subtype_val
    exact ((hiso.isUniformInducing.isComplete_iff).2 hcl.isComplete).isClosed
  have hsurj : ∀ z ∈ KcH, ∃ x : KK, (x : P) ∈ Kc ∧ φ x = z := fun z hz => by
    rw [← SetLike.mem_coe, hKcH] at hz
    refine hA.closure_subset_iff.2 (fun z hz => ?_) hz
    obtain ⟨x, hx, rfl⟩ := hR2 hz
    refine ⟨x, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← SetLike.mem_coe, hKc]; exact subset_closure hx
  let f : Kc →+* KcH := (φ.comp (Subfield.inclusion hKcKK)).codRestrict KcH
    (fun x => hinto _ x.2)
  have hf : ∀ x : Kc, ((f x : KcH) : H) = φ ⟨x, hKcKK x.2⟩ := fun x => rfl
  have hfs : Function.Surjective f := fun z => by
    obtain ⟨x, hx, hxz⟩ := hsurj z z.2
    exact ⟨⟨x, hx⟩, Subtype.ext (by rw [hf, ← hxz])⟩
  let e : Kc ≃+* KcH := RingEquiv.ofBijective f ⟨f.injective, hfs⟩
  intro i
  by_cases hint : IsIntegral Kc (y : P)
  swap
  · rw [minpoly.eq_zero hint]; simpa using memTateAlgebra_zero K' w
  set p := minpoly Kc (y : P) with hp
  have hev : Polynomial.eval₂ (Subfield.inclusion hKcKK) y p = 0 := by
    apply Subtype.val_injective
    change KK.subtype _ = _
    rw [Polynomial.hom_eval₂]
    exact minpoly.aeval Kc (y : P)
  have key : p.map f = minpoly KcH (φ y) := by
    refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hint).map f)
    · have : p.map f = Polynomial.mapEquiv e p := rfl
      rw [this, MulEquiv.irreducible_iff]
      exact minpoly.irreducible hint
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have : (algebraMap KcH H).comp f = φ.comp (Subfield.inclusion hKcKK) :=
        RingHom.ext fun _ => rfl
      rw [this, ← Polynomial.hom_eval₂, hev, map_zero]
  have := hy i
  rw [← key, Polynomial.coeff_map, hf] at this
  exact memTateAlgebra_of_map_isometry KK hKK K' w hwKK hw1 φ hφ K'H hK'H wH hwH _ this

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end MinpolyCoeffTateAlgebraIsometry

end MinpolyCoeffTateAlgebraIsometry

section MinpolyCoeffTateAlgebra

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} (hR : RestrictTaylorProperties T)

lemma adjoinVariables_le_ambientField (w : Fin m → P) (hw : ∀ i, w i ∈ T.KK) : adjoinVariables T.K' w ≤ T.KK :=
  sup_le T.le₂ (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hw i))

include hR

lemma restrictTaylorCompletion_mem_adjoinVariables (wK : Fin m → T.KK) (r : T.KK) (hr : (r : P) ∈ adjoinVariables T.K' (fun i => (wK i : P))) :
    restrictTaylorCompletion hR r ∈ adjoinVariables (E := completedSeriesField m P) (subfieldImage (m := m) T.K') (fun i => restrictTaylorCompletion hR (wK i)) := by
  set S : Subfield T.KK :=
    Subfield.comap (restrictTaylorCompletion hR) (adjoinVariables (E := completedSeriesField m P) (subfieldImage (m := m) T.K') (fun i => restrictTaylorCompletion hR (wK i)))
  have hle : adjoinVariables T.K' (fun i => (wK i : P)) ≤ S.map T.KK.subtype := by
    refine sup_le (fun c hc => ?_) (Subfield.closure_le.2 ?_)
    · refine ⟨⟨c, T.le₂ hc⟩, Subfield.mem_comap.2 ?_, rfl⟩
      rw [restrictTaylorCompletion_of_mem_coeffField hR (x := ⟨c, T.le₂ hc⟩) hc]
      exact (le_sup_left : subfieldImage (m := m) T.K' ≤ adjoinVariables (E := completedSeriesField m P) _ _) (completionC_mem_subfieldImage hc)
    · rintro _ ⟨i, rfl⟩
      refine ⟨wK i, Subfield.mem_comap.2 ?_, rfl⟩
      exact (le_sup_right : Subfield.closure _ ≤ adjoinVariables (E := completedSeriesField m P) _ _)
        (Subfield.subset_closure ⟨i, rfl⟩)
  obtain ⟨z, hz, hzr⟩ := hle hr
  have : z = r := Subtype.ext hzr
  rw [← this]; exact hz

lemma restrictTaylorCompletion_mem_closure_adjoinVariables (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinVariables T.K' (fun i => (wK i : P)) : Set P)) (x : T.KK)
    (hx : (x : P) ∈ Kc) :
    restrictTaylorCompletion hR x ∈ closure (adjoinVariables (E := completedSeriesField m P) (subfieldImage (m := m) T.K') (fun i => restrictTaylorCompletion hR (wK i)) : Set (completedSeriesField m P)) := by
  rw [← SetLike.mem_coe, hKc] at hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨r, hr, hd⟩ := hx ε hε
  have hrK : r ∈ T.KK := adjoinVariables_le_ambientField _ (fun i => (wK i).2) hr
  refine ⟨restrictTaylorCompletion hR ⟨r, hrK⟩, restrictTaylorCompletion_mem_adjoinVariables hR wK ⟨r, hrK⟩ hr, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_restrictTaylorCompletion]
  rw [dist_eq_norm] at hd
  exact hd

lemma mem_ambientField_of_mem_closure_adjoinVariables (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinVariables T.K' (fun i => (wK i : P)) : Set P)) {x : P} (hx : x ∈ Kc) :
    x ∈ T.KK := by
  rw [← SetLike.mem_coe, hKc] at hx
  exact closure_minimal (adjoinVariables_le_ambientField _ (fun i => (wK i).2)) T.closed hx

lemma isAlgebraic_restrictTaylorCompletion (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinVariables T.K' (fun i => (wK i : P)) : Set P)) (KcH : Subfield (completedSeriesField m P))
    (hKcH : (KcH : Set (completedSeriesField m P)) = closure (adjoinVariables (E := completedSeriesField m P) (subfieldImage (m := m) T.K') (fun i => restrictTaylorCompletion hR (wK i)) : Set (completedSeriesField m P)))
    {d : ℕ} (e : Fin d → T.KK)
    (hspan : ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, y ∈ Submodule.span Kc (Set.range fun i => (e i : P)))
    (y : T.KK) (hy : (y : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) : IsAlgebraic KcH (restrictTaylorCompletion hR y) := by
  refine isAlgebraic_of_forall_pow_mem_span KcH (fun i => restrictTaylorCompletion hR (e i)) _ fun N => ?_
  have hyN : ((y ^ N : T.KK) : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := by
    push_cast; exact (adjoinRangeClosureSubring T.toUltrametricSetting).pow_mem hy N
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan _ hyN)
  have hcK : ∀ i, ((c i : Kc) : P) ∈ T.KK := fun i => mem_ambientField_of_mem_closure_adjoinVariables hR wK Kc hKc (c i).2
  have hyN' : y ^ N = ∑ i, (⟨(c i : P), hcK i⟩ : T.KK) * e i := by
    apply Subtype.ext
    rw [← hc]
    push_cast
    rfl
  rw [← map_pow, hyN', map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : restrictTaylorCompletion hR ⟨(c i : P), hcK i⟩ ∈ KcH := by
    rw [← SetLike.mem_coe, hKcH]; exact restrictTaylorCompletion_mem_closure_adjoinVariables hR wK Kc hKc _ (c i).2
  rw [map_mul]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : KcH) (Submodule.subset_span ⟨i, rfl⟩)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} (hR : RestrictTaylorProperties T)
include hR

set_option maxHeartbeats 800000 in
theorem minpoly_coeff_memTateAlgebra_of_norm_le_one [hp : Fact p.Prime] [CharP k p] (hMT : MinpolyCoeffMemTate.{u}) (hMinpolyMemTateOfMaximal : MinpolyCoeffMemTateDescent.{u} p)
    (wK : Fin m → T.KK) (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toUltrametricSetting.adjoinRangeClosure)
    (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (wK i)))
    (hind : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb)
    (hfin : Module.Finite (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb)) (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
    (Kc : Subfield P) (hKc : (Kc : Set P) = closure (adjoinVariables T.K' (fun i => (wK i : P)) : Set P))
    {d : ℕ} (e : Fin d → T.KK)
    (hspan : ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, y ∈ Submodule.span Kc (Set.range fun i => (e i : P))) :
    ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 ((minpoly Kc y).coeff i : Kc) := by
  classical
  haveI : CharP P p := charP_of_charP_baseField (k := k)
  haveI : IsAlgClosed P := T.big.ac
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  set f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P := fun i => restrictTaylorBounded hR (wK i) with hfdef
  have hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P) := fun i => hasIntegralCoeffs_restrictTaylor hR (hw1 i)
  have hfr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i : MvPowerSeries (Fin m) P) := fun i => hR.restr (wK i) (hwA i)
  set wH : Fin m → completedSeriesField m P := fun i => restrictTaylorCompletion hR (wK i) with hwH
  have hGw : IsGaussVariables (constantSubfield m P) wH := isGaussVariables_boundedSeriesToCompletion_of_reduction T.big.onto f hf wb hwr hind
  obtain ⟨s', bt, hbt⟩ := Module.Finite.exists_fin (R := Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
    (M := MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
  choose bt' hbt' using fun i => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (bt i)
  have hspan' : Submodule.span (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = ⊤ := by
    have : (fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = bt := funext hbt'
    rw [this]; exact hbt
  set b' := liftedGeneratorCompletion bt' with hb'def
  have hb'T : ∀ i, b' i ∈ tateAlgebra (constantSubfield m P) (completionX m P) := by
    intro i
    rw [hb'def, liftedGeneratorCompletion, boundedSeriesToCompletion_coe]
    obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq_eval₂_completionC (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i)) (completionX m P)
    exact Desingularization.LogResolution.DeckTransformations.TateFractionField.polynomialValues_le_tateAlgebra ⟨A', by rw [MvPolynomial.coe_eval₂Hom, hA']⟩
  have hb'1 : ∀ i, ‖b' i‖ ≤ 1 := fun i => by
    rw [hb'def, liftedGeneratorCompletion, norm_boundedSeriesToCompletion]
    exact supNorm_le_one_of_hasIntegralCoeffs fun I => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  have hwT : ∀ i, wH i ∈ tateAlgebra (constantSubfield m P) (completionX m P) := fun i => boundedSeriesToCompletion_mem_tateAlgebra (hfr i) (f i).2
  have hmar := exists_isBoundedPolynomialCombination_norm_sub_lt_one f hf hfr wb hwr bt' hspan'
  have h1 : ∃ l, IsBoundedPolynomialCombination (constantSubfield m P) wH b' l ∧ ‖1 - l‖ < 1 := by
    obtain ⟨l, hl, hlt⟩ := hmar 1
    have e1 : (⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (1 : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), hasBoundedCoeffs_coe _⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = 1 :=
      Subtype.ext (by simp)
    rw [e1, map_one] at hlt
    exact ⟨l, hl, hlt⟩
  have hX : ∀ i, ∃ l, IsBoundedPolynomialCombination (constantSubfield m P) wH b' l ∧ ‖completionX m P i - l‖ < 1 := by
    intro i
    obtain ⟨l, hl, hlt⟩ := hmar (MvPolynomial.X i)
    have e1 : (⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (MvPolynomial.X i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), hasBoundedCoeffs_coe _⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) =
        ⟨X i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i⟩ :=
      Subtype.ext (by simp)
    rw [e1] at hlt
    exact ⟨l, hl, hlt⟩
  have hbb : ∀ i i', ∃ l, IsBoundedPolynomialCombination (constantSubfield m P) wH b' l ∧ ‖b' i * b' i' - l‖ < 1 := by
    intro i i'
    obtain ⟨l, hl, hlt⟩ := hmar (bt' i * bt' i')
    have e1 : (⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i * bt' i') :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), hasBoundedCoeffs_coe _⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) =
        ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
          hasBoundedCoeffs_coe _⟩ * ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i') : MvPolynomial (Fin m) P) :
          MvPowerSeries (Fin m) P), hasBoundedCoeffs_coe _⟩ :=
      Subtype.ext (by simp)
    rw [e1, map_mul] at hlt
    exact ⟨l, hl, hlt⟩
  have hdec := exists_sum_mul_eq_of_mem_tateAlgebra (exists_mem_constantSubfield_norm_eq T.big.onto) isGaussVariables_completionX hwT hb'T hb'1 h1 hX hbb
  set Pc : Subfield (completedSeriesField m P) := (adjoinVariables (constantSubfield m P) wH).topologicalClosure with hPcdef
  have hTT : (tateAlgebra (constantSubfield m P) wH : Set (completedSeriesField m P)) ⊆ tateAlgebra (constantSubfield m P) (completionX m P) :=
    closure_minimal (polynomialValues_le_tateAlgebra hwT) isClosed_tateAlgebra
  have hMinT := hMT (completedSeriesField m P) (constantSubfield m P) Pc (tateAlgebra (constantSubfield m P) (completionX m P)) m s' wH b' isClosed_constantSubfield
    (exists_mem_constantSubfield_norm_eq T.big.onto) hGw rfl (fun i => ⟨hb'T i, hb'1 i⟩)
    (fun y ρ hy => hTT (mem_tateAlgebra_of_memTateAlgebra hGw.1 hy))
    (fun y hy => by
      obtain ⟨c, hc, hyc⟩ := hdec y hy
      exact ⟨c, fun i => memTateAlgebra_mono (memTateAlgebra_norm_of_mem_tateAlgebra isClosed_constantSubfield hGw (hc i).1) (hc i).2, hyc⟩)
  intro y0 hy hy1
  set y0K : T.KK := ⟨y0, hR.sub y0 hy⟩
  have hyA : restrictTaylorCompletion hR y0K ∈ tateAlgebra (constantSubfield m P) (completionX m P) := boundedSeriesToCompletion_mem_tateAlgebra (hR.restr y0K hy) _
  have hM := hMinT _ hyA (by rw [norm_restrictTaylorCompletion]; exact hy1)
  set KcH : Subfield (completedSeriesField m P) :=
    (adjoinVariables (E := completedSeriesField m P) (subfieldImage (m := m) T.K') wH).topologicalClosure with hKcHdef
  have hK'H : ∀ z, z ∈ subfieldImage (m := m) T.K' ↔ ∃ c : T.KK, (c : P) ∈ T.K' ∧ restrictTaylorCompletion hR c = z := by
    intro z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, T.le₂ ha⟩, ha, restrictTaylorCompletion_of_mem_coeffField hR (x := ⟨a, T.le₂ ha⟩) ha⟩
    · rintro ⟨c, hc, rfl⟩
      rw [restrictTaylorCompletion_of_mem_coeffField hR hc]; exact completionC_mem_subfieldImage hc
  have hcard1 : Cardinal.mk (subfieldImage (m := m) T.K') < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (constantSubfield m P)) := by
    have h1 : Cardinal.mk (subfieldImage (m := m) T.K') ≤ Cardinal.mk T.K' := by
      refine Cardinal.mk_le_of_surjective
        (f := fun c : T.K' => (⟨completionC m P c, completionC_mem_subfieldImage c.2⟩ : subfieldImage (m := m) T.K')) ?_
      rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    have h2 : Cardinal.mk T.K' ≤ Cardinal.mk (T.KK : Set P) :=
      Cardinal.mk_le_mk_of_subset (fun x hx => T.le₂ hx)
    exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le T.small.1 card_normResidueField_le_constantSubfield)
  have hcard2 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (constantSubfield m P)) :=
    lt_of_lt_of_le T.small.2 card_normResidueField_le_constantSubfield
  have hwKK : ∀ i, (wK i : P) ∈ T.KK := fun i => (wK i).2
  have halg : IsAlgebraic KcH (restrictTaylorCompletion hR y0K) := isAlgebraic_restrictTaylorCompletion hR wK Kc hKc KcH rfl e hspan y0K hy
  have hMU' := hMinpolyMemTateOfMaximal (completedSeriesField m P) (constantSubfield m P) (subfieldImage (m := m) T.K') KcH Pc m wH (restrictTaylorCompletion hR y0K)
    (isMaximalValuedField_constantSubfield T.big.sph T.big.onto) (subfieldImage_le_constantSubfield T.K') (sphericallyComplete_subfieldImage T.sph) hcard1 hcard2 hGw rfl halg rfl hM
  exact minpoly_coeff_memTateAlgebra_of_isometry T.KK T.closed T.K' T.le₂ (fun i => (wK i : P)) hwKK hw1 (restrictTaylorCompletion hR)
    (norm_restrictTaylorCompletion hR) Kc hKc (subfieldImage (m := m) T.K') hK'H wH (fun i => rfl) KcH rfl y0K hMU'

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {m : ℕ}

lemma memTateAlgebra_mul_of_mem {K' : Subfield P} {w : Fin m → P} {ρ : ℝ} {x : P} (hx : MemTateAlgebra K' w ρ x) {a : P}
    (ha : a ∈ K') : MemTateAlgebra K' w (‖a‖ * ρ) (a * x) := by
  obtain ⟨c, hr, hc, rfl⟩ := hx
  refine ⟨a • c, Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_smul a hr, fun I => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_smul]
    exact ⟨K'.mul_mem ha (hc I).1, by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc I).2 (norm_nonneg _)⟩
  · rw [Desingularization.NonarchimedeanAnalysis.evalTsum, Desingularization.NonarchimedeanAnalysis.evalTsum, ← tsum_mul_left]
    refine tsum_congr fun I => ?_
    rw [MvPowerSeries.coeff_smul, mul_assoc]

lemma exists_radius_memTateAlgebra_minpoly_coeff (K' : Subfield P) (hK' : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) (w : Fin m → P)
    (Kc : Subfield P) (hKK : K' ≤ Kc) (A : Subring P) (hKA : ∀ c ∈ K', c ∈ A)
    (hunit : ∀ y ∈ A, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra K' w 1 ((minpoly Kc y).coeff i : Kc)) :
    ∀ y ∈ A, ∀ i, ∃ ρ, MemTateAlgebra K' w ρ ((minpoly Kc y).coeff i : Kc) := by
  intro y hy i
  by_cases hy1 : ‖y‖ ≤ 1
  · exact ⟨1, hunit y hy hy1 i⟩
  push Not at hy1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1; linarith
  obtain ⟨l, hlK, hl⟩ := hK' ‖y‖⁻¹ (by positivity)
  have hl0 : l ≠ 0 := by
    rintro rfl; rw [norm_zero] at hl; exact (inv_ne_zero (norm_ne_zero_iff.2 hy0)) hl.symm
  set y' := l * y with hy'
  have hy'A : y' ∈ A := A.mul_mem (hKA l hlK) hy
  have hy'1 : ‖y'‖ ≤ 1 := by rw [hy', norm_mul, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  set r : Kc := ⟨l⁻¹, hKK (K'.inv_mem hlK)⟩ with hr
  have hr0 : r ≠ 0 := fun h => inv_ne_zero hl0 (congrArg Subtype.val h)
  have hyr : y = r • y' := by
    rw [Subfield.smul_def]; show y = l⁻¹ * (l * y); field_simp
  by_cases hint : IsIntegral Kc y'
  · rw [hyr, IsIntegrallyClosed.minpoly_smul hr0 hint, Polynomial.coeff_scaleRoots]
    refine ⟨‖l⁻¹ ^ ((minpoly Kc y').natDegree - i)‖ * 1, ?_⟩
    have := memTateAlgebra_mul_of_mem (hunit y' hy'A hy'1 i)
      (K'.pow_mem (K'.inv_mem hlK) ((minpoly Kc y').natDegree - i))
    convert this using 1
    push_cast
    rw [mul_comm]
  · have hnot : ¬ IsIntegral Kc y := by
      intro h'
      apply hint
      have : y' = (⟨l, hKK hlK⟩ : Kc) • y := by rw [Subfield.smul_def]; exact hy'
      rw [this]; exact h'.smul _
    rw [minpoly.eq_zero hnot, Polynomial.coeff_zero]
    exact ⟨1, by simpa using memTateAlgebra_zero K' w⟩

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end MinpolyCoeffTateAlgebra

section CoeffFieldClosed

open scoped NNReal Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma isClosed_coeffField (T : UltrametricSetting p η n n' j) : IsClosed (T.K' : Set P) := by
  haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
  exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end CoeffFieldClosed
