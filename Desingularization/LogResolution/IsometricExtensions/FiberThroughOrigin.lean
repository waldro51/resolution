module

public import Desingularization.LogResolution.IsometricExtensions.TaylorEvaluationNonvanishing

@[expose] public section

section IntegralityOfFiberPoints

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

theorem isIntegral_of_evalTsum_taylor_eq (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) {H : Type u} [NormedField H] [IsUltrametricDist H]
    [CompleteSpace H] (T₁ : G.E →+* H) (hS : ∀ x, ‖T₁ x‖ = ‖x‖) {d : ℝ} {l : P} (hl0 : l ≠ 0)
    (hdl : d ≤ ‖l‖) (hl1 : ‖l‖ < 1) (e : Fin j → H) (he_le : ∀ m, ‖e m‖ ≤ d)
    (hzero : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum e (map T₁ (G.taylor (G.ψ (β x)))) = T₁ (G.ψ (β x))) :
    ∀ m, @IsIntegral G.E H _ _ T₁.toAlgebra (e m) := by
  have hπ : ‖G.ψ (algebraMap P G.O l)‖ = ‖l‖ := norm_embedding_algebraMap G l
  have hπ0 : 0 < ‖G.ψ (algebraMap P G.O l)‖ := by
    rw [hπ]
    exact norm_pos_iff.2 hl0
  have hπ1 : ‖G.ψ (algebraMap P G.O l)‖ < 1 := by
    rw [hπ]
    exact hl1
  have hTπ : T₁ (G.ψ (algebraMap P G.O l)) ≠ 0 := by
    intro h
    have h2 := hS (G.ψ (algebraMap P G.O l))
    rw [h, norm_zero] at h2
    linarith
  have hz1 : ∀ m, ‖e m / T₁ (G.ψ (algebraMap P G.O l))‖ ≤ 1 := fun m => by
    rw [norm_div, hS, hπ]
    exact div_le_one_of_le₀ ((he_le m).trans hdl) (norm_nonneg _)
  have hzp : (fun m => T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l)))) = e := by
    funext m
    field_simp
  have hz' : ∀ m, ‖T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l)))‖ < 1 :=
    fun m => by
      rw [show T₁ (G.ψ (algebraMap P G.O l)) * (e m / T₁ (G.ψ (algebraMap P G.O l))) = e m from
        congrFun hzp m]
      exact (he_le m).trans_lt (hdl.trans_lt hl1)
  have hz0 : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => e m / T₁ (G.ψ (algebraMap P G.O l)))
      (map T₁ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.differenceSystem G β (G.ψ (algebraMap P G.O l)) x)) = 0 := fun x => by
    have h := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.evalTsum_map_differenceSystem (β := β) (hS := hS) (G.ψ (algebraMap P G.O l)) hz' x
    rw [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply, hzp, hzero x, sub_self] at h
    exact h
  have hsep := (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.zeros_differenceSystem_finite_and_isSeparable (β := β) (hS := hS) hFZ hj (G.ψ (algebraMap P G.O l)) hπ0 hπ1).2 _ hz1 hz0
  intro m
  letI : Algebra G.E H := T₁.toAlgebra
  have hm : e m = algebraMap G.E H (G.ψ (algebraMap P G.O l)) *
      (e m / T₁ (G.ψ (algebraMap P G.O l))) := (congrFun hzp m).symm
  rw [hm]
  exact IsIntegral.mul isIntegral_algebraMap (hsep m).isIntegral

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end IntegralityOfFiberPoints

section FiberThroughOriginOfInverse

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_evalTsum_map_eq_of_isIntegral_gaussField (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {l : P} (hl0 : l ≠ 0) (hl1 : ‖l‖ < 1)
    {H : Type u} [NormedField H] [IsUltrametricDist H] (T₁ : G.E →+* H) (hS : ∀ x, ‖T₁ x‖ = ‖x‖)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [IsAlgClosed Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (e : Fin j → H) (hint : ∀ m, @IsIntegral G.E H _ _ T₁.toAlgebra (e m)) :
    ∃ e' : Fin j → Q, (∀ m, ‖e' m‖ = ‖e m‖) ∧ ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (c : G.E),
      HasSum (fun I => T₁ (coeff I f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I) (T₁ c) → Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ f) = ξ c := by
  letI : NontriviallyNormedField G.E :=
    { (inferInstance : NormedField G.E) with
      non_trivial := ⟨(G.ψ (algebraMap P G.O l))⁻¹, by
        rw [norm_inv, norm_embedding_algebraMap]; exact (one_lt_inv₀ (norm_pos_iff.2 hl0)).2 hl1⟩ }
  exact exists_evalTsum_map_eq_of_isIntegral T₁ hS ξ hξ e hint

end

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_mem_fiberThroughOrigin_of_agreeWithinDistance_of_inverse (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hinv : ExistsInverseOfIsAutFixingZero.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : G.E →+* H) (d : ℝ) (hd : d < 1) (hPt : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), a ≠ 0 ∧ ‖a‖ ≤ d := by
  haveI := charP_of_algebra k P p
  haveI := hH.big.ac
  haveI := completeSpace_of_isLargeValuedField hH.big
  have hS : ∀ x, ‖T₁ x‖ = ‖x‖ := fun x => (hPt.1.1 x).1
  have hd0 : 0 ≤ d := by have := hPt.2 1; simpa using this
  obtain ⟨e, he_ne, he_le, hzero⟩ := exists_ne_zero_evalTsum_taylor_of_agreeWithinDistance G β T₁ T₂ d hd hPt hne
  obtain ⟨l, hl0, hdl, hl1⟩ := exists_ne_zero_le_norm_lt_one hH.big hd
  have hint := isIntegral_of_evalTsum_taylor_eq hFZ G β hH.jc T₁ hS hl0 hdl hl1 e he_le hzero
  have hlt : ∀ m, ‖e m‖ < 1 := fun m => (he_le m).trans_lt hd
  have hHS : ∀ x, HasSum (fun I => T₁ (coeff I (G.taylor (G.ψ (β x)))) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I)
      (T₁ (G.ψ (β x))) := fun x => by
    have hs := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hlt (hasBoundedCoeffs_map T₁ hS (hasBoundedCoeffs_taylor G (G.ψ (β x))))).hasSum
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, hzero x] at hs
    simpa [coeff_map] using hs
  obtain ⟨Q, _, _, _, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  haveI := hQ.ac
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  obtain ⟨e', he'n, he'⟩ := exists_evalTsum_map_eq_of_isIntegral_gaussField G hl0 hl1 T₁ hS ξ hξ e hint
  have hB' : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β x)))) = ξ (G.ψ (β x)) := fun x =>
    he' _ _ (hHS x)
  have hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ := hC.2.1
  obtain ⟨σ, hσ, hσ0, hτσ, -⟩ := hinv j Q τ hτ hτ0
  have hd' : ∀ m, ‖e' m‖ ≤ d := fun m => by rw [he'n]; exact he_le m
  have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d σ := isAdmissibleSubst_of_isPolydiscAutomorphism hσ hσ0 hd0
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst d τ := isAdmissibleSubst_of_isPolydiscAutomorphism hτ hτ0 hd0
  obtain ⟨b, hbdef⟩ : ∃ b : Fin j → Q, b = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e' (σ m) := ⟨_, rfl⟩
  have hb : ∀ m, ‖b m‖ ≤ d := fun m => by rw [hbdef]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hAσ hd0 hd.le hd' m
  have hτb : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (τ m) = e' m := fun m => by
    have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAσ hd0 hd hd' (hAτ.hasBoundedCoeffs m)
    rw [hτσ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at h
    rw [hbdef]; exact h.symm
  have hb0 : b ≠ 0 := by
    intro h0
    apply he_ne
    funext m
    have h1 := hτb m
    rw [h0, evalTsum_zero, hτ0 m] at h1
    have h2 := he'n m
    rw [← h1, norm_zero] at h2
    exact norm_eq_zero.1 h2.symm
  let ι : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O)
  let ι' : P →+* Q := (g : Q →+* Q).comp ι
  have hι' : ∀ c, ‖ι' c‖ = ‖c‖ := fun c => by
    show ‖g (ξ (G.ψ (algebraMap P G.O c)))‖ = ‖c‖
    rw [hC.1, hξ, norm_embedding_algebraMap]
  have hbdB : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (G.taylor (G.ψ (β x)))) := fun x => hasBoundedCoeffs_map ξ hξ (hasBoundedCoeffs_taylor G _)
  have hbF : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map ι' (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
    refine ⟨fun m => (hb m).trans_lt hd, fun x => ?_⟩
    have h1 : map ι' (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = map (g : Q →+* Q) (map ι (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
      ext I; simp [coeff_map, ι']
    have h3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β x)))) = map (g : Q →+* Q) (map ι (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
      hC.2.2.1 x
    show Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι' (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = constantCoeff (map ι' (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    rw [h1, ← h3, constantCoeff_comp_of_constantCoeff_eq_zero hτ hτ0 (hbdB x), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hAτ hd0 hd hb (hbdB x)]
    have h2 : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (τ m)) = e' := funext hτb
    rw [h2, hB' x, constantCoeff_map, G.constantCoeff_taylor]
  have hbd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).mp (β m).2
  rw [fiberThroughOrigin_map hFZ hH.big hbd hH.jc Q ι' hι'] at hbF
  obtain ⟨a, haF, hab⟩ := hbF
  refine ⟨a, haF, fun h => hb0 ?_, ?_⟩
  · rw [← hab, h]; funext m; simp
  · refine (pi_norm_le_iff_of_nonneg hd0).2 fun m => ?_
    rw [← hι' (a m)]
    have := congrFun hab m
    simp only at this
    rw [this]; exact hb m

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end FiberThroughOriginOfInverse

section FiberThroughOrigin

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem existsInverseOfIsAutFixingZero : ExistsInverseOfIsAutFixingZero.{u} := by
  intro j Q _ _ _ τ hτ h0
  obtain ⟨σ, hσ, hτσ, hστ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    have h := congrArg constantCoeff (hτσ m)
    rw [constantCoeff_comp_of_constantCoeff_eq_zero hτ h0 (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1), constantCoeff_X] at h
    exact h
  exact ⟨σ, hσ, hσ0, hστ, hτσ⟩

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_mem_fiberThroughOrigin_of_agreeWithinDistance (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : G.E →+* H) (d : ℝ) (hd : d < 1) (hPt : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β d T₁ T₂) (hne : T₁ ≠ T₂) :
    ∃ a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), a ≠ 0 ∧ ‖a‖ ≤ d :=
  exists_mem_fiberThroughOrigin_of_agreeWithinDistance_of_inverse hFZ existsInverseOfIsAutFixingZero G β hH H T₁ T₂ d hd hPt hne

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end FiberThroughOrigin
