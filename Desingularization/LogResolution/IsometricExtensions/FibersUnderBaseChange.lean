module

public import Desingularization.LogResolution.IsometricExtensions.TaylorSubConstTuple
public import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismDescent
public import Desingularization.LogResolution.IsometricExtensions.TaylorEvaluationNonvanishing

@[expose] public section

section FiberThroughOrigin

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

end FiberThroughOrigin

section DeckSet

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P]

def IsDeckSet (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (ρ : ℝ) (Δ : Set (Fin j → G.O)) : Prop :=
  ∀ δ : Fin j → G.O, δ ∈ Δ ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) ∧
    ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => (δ a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = β m

lemma hasBoundedCoeffs_boundedSubalgebra (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (f : G.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).mp f.2

theorem finite_of_isDeckSet (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O)
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {Δ : Set (Fin j → G.O)} (hΔ : IsDeckSet G β ρ Δ) : Δ.Finite := by
  haveI := completeSpace_of_isLargeValuedField hP
  have hS := finite_fiberThroughOrigin_norm_le hFZ hP (fun m => hasBoundedCoeffs_boundedSubalgebra G (β m)) hj hρ1
  let c : (Fin j → G.O) → (Fin j → P) := fun δ m => constantCoeff (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  have hadm : ∀ δ ∈ Δ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun δ hδ =>
    (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_boundedSubalgebra G (δ m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) ((hΔ δ).1 hδ).2.1).2
  have hmaps : c '' Δ ⊆ {a ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) | ‖a‖ ≤ ρ} := by
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨hA, -, hfix⟩ := (hΔ δ).1 hδ
    refine ⟨⟨fun m => (hA.1 m).2, fun x => ?_⟩, (pi_norm_le_iff_of_nonneg hρ0).2 fun m =>
      ((hadm δ hδ) m).2⟩
    rw [← constantCoeff_comp (hadm δ hδ) hρ0 hρ1 (hasBoundedCoeffs_boundedSubalgebra G (β x)), hfix x]
  refine Set.Finite.of_finite_image (hS.subset hmaps) fun δ hδ δ' hδ' h => ?_
  obtain ⟨hA, -, hfix⟩ := (hΔ δ).1 hδ
  obtain ⟨hA', -, hfix'⟩ := (hΔ δ').1 hδ'
  have key := isPolydiscAutomorphism_eq_of_comp_eq_of_constantCoeff_eq (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun m => hasBoundedCoeffs_boundedSubalgebra G (β m)) hj _ _ hA hA'
    hfix hfix' (fun m => congrFun h m)
  funext m
  exact Subtype.ext (congrFun key m)

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end DeckSet

section DeckSetTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P]

noncomputable def baseRingHom (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] (ξ : G.E →+* Q) : P →+* Q :=
  (ξ.comp G.ψ).comp (algebraMap P G.O)

lemma norm_baseRingHom (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {Q : Type u} [NormedField Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (c : P) : ‖baseRingHom G ξ c‖ = ‖c‖ := by
  show ‖ξ (G.ψ (algebraMap P G.O c))‖ = ‖c‖
  rw [hξ, norm_embedding_algebraMap]

theorem exists_mem_deckSet_comp_taylorSubConstTuple_eq [CompleteSpace P] [CharP P p] [PerfectRing P p] (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (ξ : G.E →+* Q)
    (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m)
    (hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (G.taylor (G.ψ (β m)))) =
      map (g : Q →+* Q) (map (baseRingHom G ξ) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {Δ : Set (Fin j → G.O)} (hΔ : IsDeckSet G β ρ Δ)
    (δ0 : Fin j → G.O) (hδ0 : δ0 ∈ Δ) :
    ∃ δ1 ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (map ξ (taylorSubConstTuple G δ0 m)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => map (g : Q →+* Q) (map (baseRingHom G ξ) (δ1 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) (τ m) := by
  obtain ⟨hA0, hd0, hf0⟩ := (hΔ δ0).1 hδ0
  have hι := norm_baseRingHom G ξ hξ
  have hDd := map_taylorSubConstTuple_sub_X_supNorm_le G δ0 ξ hξ hd0
  obtain ⟨h1, h2, h3, h4⟩ := conjugate_comp_eq_and_supNorm_sub_X_le hτ hτ0 hσ hσ0 hστ hτσ hρ0 hρ1
    (D := fun m => map ξ (taylorSubConstTuple G δ0 m)) (fun m => (hDd m).1) (fun m => (hDd m).2)
  have hAγ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (conjugate τ σ fun m => map ξ (taylorSubConstTuple G δ0 m)) := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 h2 h3).2
  have hbβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => hasBoundedCoeffs_boundedSubalgebra G (β m)
  have hbB : ∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun x => hasBoundedCoeffs_map _ hι (hbβ x)
  have hγfix : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ fun m => map ξ (taylorSubConstTuple G δ0 m))
      (map (g : Q →+* Q) (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) =
      map (g : Q →+* Q) (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun x => by
    rw [← hβ' x]
    exact h4 _ (hasBoundedCoeffs_map ξ hξ (hasBoundedCoeffs_taylor G _))
      (comp_map_taylorSubConstTuple_map_taylor_eq G δ0 ξ hξ hρ0 hρ1 (fun m => (hA0.1 m).1) hd0 (β x) (hf0 x))
  let gs : Q →+* Q := (g.symm : Q →+* Q)
  have hgs : ∀ y, ‖gs y‖ = ‖y‖ := fun y => by
    rw [← hg (gs y)]; simp [gs]
  have hgg : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map gs (map (g : Q →+* Q) F) = F := fun F => by
    ext I; simp [gs, coeff_map]
  have hgg' : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map (g : Q →+* Q) (map gs F) = F := fun F => by
    ext I; simp [gs, coeff_map]
  set γ := conjugate τ σ fun m => map ξ (taylorSubConstTuple G δ0 m) with hγdef
  set D1 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map gs (γ m) with hD1def
  have hD1d : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D1 m - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (D1 m - X m) ≤ ρ := fun m => by
    have e : D1 m - X m = map gs (γ m - X m) := by rw [map_sub, map_X]
    rw [e, supNorm_map gs hgs]; exact ⟨hasBoundedCoeffs_map gs hgs (h2 m), h3 m⟩
  obtain ⟨hD1aut, hD1adm⟩ := isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => (hD1d m).1) (fun m => (hD1d m).2)
  have hD1fix : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D1 (map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    fun x => by
      have := map_comp gs hgs hAγ hρ0 hρ1 (hasBoundedCoeffs_map (g : Q →+* Q) hg (hbB x))
      rw [hγfix x, hgg] at this
      exact this.symm
  have hfib : (fun m => constantCoeff (D1 m)) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => map (baseRingHom G ξ) (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    refine ⟨fun m => (hD1aut.1 m).2, fun x => ?_⟩
    rw [← constantCoeff_comp hD1adm hρ0 hρ1 (hbB x), hD1fix x]
  rw [fiberThroughOrigin_map hFZ hP hbβ hj Q (baseRingHom G ξ) hι] at hfib
  obtain ⟨a0, -, ha0⟩ := hfib
  obtain ⟨δr, hδr⟩ := exists_map_eq_of_isPolydiscAutomorphism_comp_map_eq (baseRingHom G ξ) hι (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) hbβ hj D1 hD1aut
    hD1fix a0 (fun m => by have := congrFun ha0 m; simpa using this.symm)
  have hδrb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δr m) := fun m => by
    obtain ⟨B, hB⟩ := hD1adm.hasBoundedCoeffs m
    exact ⟨B, fun I => by rw [← hι, ← coeff_map, hδr]; exact hB I⟩
  have hδrd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δr m - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (δr m - X m) ≤ ρ := fun m => by
    have e : map (baseRingHom G ξ) (δr m - X m) = D1 m - X m := by rw [map_sub, map_X, hδr]
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδrb m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), ?_⟩
    rw [← supNorm_map (baseRingHom G ξ) hι, e]; exact (hD1d m).2
  obtain ⟨hδraut, hδradm⟩ := isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => (hδrd m).1) (fun m => (hδrd m).2)
  let δ1 : Fin j → G.O := fun m => ⟨δr m, (G.O_eq _).2 (hδrb m)⟩
  have hmapinj : ∀ F F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, map (baseRingHom G ξ) F = map (baseRingHom G ξ) F' → F = F' := fun F F' h => by
    ext I; apply (baseRingHom G ξ).injective; rw [← coeff_map, ← coeff_map, h]
  refine ⟨δ1, (hΔ δ1).2 ⟨hδraut, fun m => (hδrd m).2, fun x => ?_⟩, fun m => ?_⟩
  · apply hmapinj
    show map (baseRingHom G ξ) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δr (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = map (baseRingHom G ξ) (β x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [map_comp (baseRingHom G ξ) hι hδradm hρ0 hρ1 (hbβ x)]
    have : (fun m => map (baseRingHom G ξ) (δr m)) = D1 := funext hδr
    rw [this, hD1fix x]
  · have : (fun a => map (g : Q →+* Q) (map (baseRingHom G ξ) (δ1 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) = γ := by
      funext a
      show map (g : Q →+* Q) (map (baseRingHom G ξ) (δr a)) = γ a
      rw [hδr, hD1def, hgg']
    rw [this]
    exact (h1 m).symm

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end DeckSetTaylor

section GenericConjugateToOrigin

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {j : ℕ} {P : Type u}
  [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem genericConjugateToOrigin_of_isDeckSet (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (β : Fin j → G.O) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (ρ : ℝ)
    (Δ : Set (Fin j → G.O)) (hρ : ρ < 1) (hΔ : IsDeckSet G β ρ Δ) : GenericConjugateToOrigin k p G β Δ := by
  haveI := charP_of_algebra k P p
  haveI := hH.big.ac
  haveI := completeSpace_of_isLargeValuedField hH.big
  obtain ⟨Q, iQ1, iQ2, iQ3, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  haveI : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  refine ⟨Q, iQ1, iQ2, iQ3, ξ, g, τ, hQ, hξ, hτ0, hC.1, hC.2.1, hC.2.2.1, ?_, ?_⟩
  · by_cases hρ0 : 0 ≤ ρ
    swap
    · rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun m => ?_⟩
      exfalso
      have h1 := ((hΔ δ).1 hδ).2.1 m
      linarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m)]
    obtain ⟨σ, hσ, hσ0, hστ, hτσ⟩ := existsInverseOfIsAutFixingZero j Q τ hC.2.1 hτ0
    have BK := fun δ0 (h : δ0 ∈ Δ) => exists_mem_deckSet_comp_taylorSubConstTuple_eq hFZ hH.big G β hH.jc ξ hξ g hC.1 hC.2.1 hτ0 hσ
      hσ0 hστ hτσ hC.2.2.1 hρ0 hρ hΔ δ0 h
    choose! Φ hΦΔ hΦ using BK
    have hfin := finite_of_isDeckSet hFZ hH.big G β hH.jc hρ0 hρ hΔ
    have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := isAdmissibleSubst_of_isPolydiscAutomorphism hC.2.1 hτ0 hρ0
    have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := isAdmissibleSubst_of_isPolydiscAutomorphism hσ hσ0 hρ0
    have hbD : ∀ δ0 ∈ Δ, ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (taylorSubConstTuple G δ0 m)) := fun δ0 h m => by
      have h2 := (map_taylorSubConstTuple_sub_X_supNorm_le G δ0 ξ hξ ((hΔ δ0).1 h).2.1 m).1
      simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add h2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
    have hinj : Set.InjOn Φ Δ := fun δ0 h0 δ0' h0' he => by
      apply eq_of_map_taylorSubConstTuple_eq G ξ
      intro m
      apply eq_of_comp_eq_comp hAτ hAσ hρ0 hρ hστ (hbD δ0 h0 m) (hbD δ0' h0' m)
      rw [hΦ δ0 h0 m, hΦ δ0' h0' m, he]
    have hbij := (hfin.injOn_iff_bijOn_of_mapsTo (fun δ0 h0 => hΦΔ δ0 h0)).1 hinj
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨δ0, hδ0, hΦδ0⟩ := hbij.surjOn hδ
    refine ⟨_, ⟨δ0, hδ0, rfl⟩, fun m => ?_⟩
    have h3 := hΦ δ0 hδ0 m
    rw [hΦδ0, map_taylorSubConstTuple] at h3
    exact h3
  · by_cases hρ0 : 0 ≤ ρ
    swap
    · rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨_, ⟨δ, hδ, rfl⟩, fun m => ?_⟩
      exfalso
      have h1 := ((hΔ δ).1 hδ).2.1 m
      linarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m)]
    obtain ⟨σ, hσ, hσ0, hστ, hτσ⟩ := existsInverseOfIsAutFixingZero j Q τ hC.2.1 hτ0
    rintro _ ⟨δ0, hδ0, rfl⟩
    obtain ⟨δ1, hδ1, heq⟩ := exists_mem_deckSet_comp_taylorSubConstTuple_eq hFZ hH.big G β hH.jc ξ hξ g hC.1 hC.2.1 hτ0 hσ
      hσ0 hστ hτσ hC.2.2.1 hρ0 hρ hΔ δ0 hδ0
    refine ⟨_, ⟨δ1, hδ1, rfl⟩, fun m => ?_⟩
    have h4 := heq m
    rw [map_taylorSubConstTuple] at h4
    exact h4

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end GenericConjugateToOrigin

section FibersUnderBaseChange

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem fibersUnderBaseChange_of_finiteSeparableCommonZeros {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) : FibersUnderBaseChange k p := by
  intro j P _ _ _ G β hH
  have hB : ∀ m, _ := fun m => DeckSetTranslation.hasBoundedCoeffs_boundedSubalgebra G (β m)
  refine ⟨fun Q _ _ _ i hi => ?_, fun ρ hρ => ?_, fun H _ _ _ T₁ T₂ d hd hPt hne => ?_,
    fun ρ Δ hρ hΔ => ?_⟩
  · exact DeckSetTranslation.fiberThroughOrigin_map hFZ hH.big hB hH.jc Q i hi
  · exact DeckSetTranslation.finite_fiberThroughOrigin_norm_le hFZ hH.big hB hH.jc hρ
  · exact DeckSetTranslation.exists_mem_fiberThroughOrigin_of_agreeWithinDistance hFZ G β hH H T₁ T₂ d hd hPt hne
  · exact DeckSetTranslation.genericConjugateToOrigin_of_isDeckSet hFZ G β hH ρ Δ hρ hΔ

end Desingularization.LogResolution.FiberSystems

end FibersUnderBaseChange
