module

public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange
public import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismAdmissible
public import Desingularization.LogResolution.IsometricExtensions.TaylorEvaluationNonvanishing

@[expose] public section

section CompTaylor

section SupNormSubstBounds

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialSubst_single_eq_pow (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) (e : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single m e) = τ m ^ e := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I =>
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le

lemma supNorm_pow_le_one {a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) (ha1 : Desingularization.NonarchimedeanAnalysis.supNorm a ≤ 1) (e : ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (a ^ e) ≤ 1 :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow ha e).le.trans (pow_le_one₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) ha1)

lemma supNorm_mul_le_one {a b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b) (ha1 : Desingularization.NonarchimedeanAnalysis.supNorm a ≤ 1)
    (hb1 : Desingularization.NonarchimedeanAnalysis.supNorm b ≤ 1) : Desingularization.NonarchimedeanAnalysis.supNorm (a * b) ≤ 1 :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le ha hb).trans (by nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg b])

lemma supNorm_mul_sub_mul_le_of_le_one {A B A' B' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hA : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A) (hB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B) (hA' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A') (hB' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B')
    (hA1 : Desingularization.NonarchimedeanAnalysis.supNorm A ≤ 1) (hB1 : Desingularization.NonarchimedeanAnalysis.supNorm B' ≤ 1)
    (hAA : Desingularization.NonarchimedeanAnalysis.supNorm (A - A') ≤ ρ) (hBB : Desingularization.NonarchimedeanAnalysis.supNorm (B - B') ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (A * B - A' * B') ≤ ρ := by
  have e : A * B - A' * B' = A * (B - B') + (A - A') * B' := by ring
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hB hB')) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hA hA') hB')).trans
    (max_le ?_ ?_)
  · calc Desingularization.NonarchimedeanAnalysis.supNorm (A * (B - B')) ≤ Desingularization.NonarchimedeanAnalysis.supNorm A * Desingularization.NonarchimedeanAnalysis.supNorm (B - B') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hA (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hB hB')
      _ ≤ 1 * ρ := mul_le_mul hA1 hBB (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ
  · calc Desingularization.NonarchimedeanAnalysis.supNorm ((A - A') * B') ≤ Desingularization.NonarchimedeanAnalysis.supNorm (A - A') * Desingularization.NonarchimedeanAnalysis.supNorm B' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hA hA') hB'
      _ ≤ ρ * 1 := mul_le_mul hAA hB1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hρ0
      _ = ρ := mul_one ρ

lemma supNorm_pow_sub_pow_le_of_le_one {a x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (ha : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a) (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (ha1 : Desingularization.NonarchimedeanAnalysis.supNorm a ≤ 1) (hx1 : Desingularization.NonarchimedeanAnalysis.supNorm x ≤ 1) (hax : Desingularization.NonarchimedeanAnalysis.supNorm (a - x) ≤ ρ) (e : ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (a ^ e - x ^ e) ≤ ρ := by
  induction e with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hρ0]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact supNorm_mul_sub_mul_le_of_le_one hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ha e) ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hx e) hx (supNorm_pow_le_one ha ha1 e) hx1 ih hax

lemma supNorm_monomialSubst_sub_X_le_and_bounded {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst δ I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) ≤ ρ ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst δ I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst δ I) ≤ 1 ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) ≤ 1 := by
  refine Finsupp.induction I ?_ ?_
  · simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
    exact ⟨hρ0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, le_rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, le_rfl⟩
  · intro m e I _ _ ih
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, monomialSubst_single_eq_pow, monomialSubst_single_eq_pow]
    have hdb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := ⟨1, hδ m⟩
    have hd1 : Desingularization.NonarchimedeanAnalysis.supNorm (δ m) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m)
    have hxb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m
    have hx1 : Desingularization.NonarchimedeanAnalysis.supNorm (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le
    refine ⟨supNorm_mul_sub_mul_le_of_le_one hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hdb e) h2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hxb e) h4 (supNorm_pow_le_one hdb hd1 e) h5
      (supNorm_pow_sub_pow_le_of_le_one hρ0 hdb hxb hd1 hx1 (hd m) e) h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hdb e) h2,
      supNorm_mul_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hdb e) h2 (supNorm_pow_le_one hdb hd1 e) h3, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hxb e) h4,
      supNorm_mul_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hxb e) h4 (supNorm_pow_le_one hxb hx1 e) h5⟩

lemma isAdmissibleSubst_of_supNorm_sub_X_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := fun m => ⟨hδ m, by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, hδ m⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) (0 : Fin j →₀ ℕ)
  rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at h
  exact h.trans (hd m)⟩

lemma isAdmissibleSubst_X {ρ : ℝ} (hρ0 : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := fun m =>
  ⟨hasIntegralCoeffs_X m, by rw [constantCoeff_X, norm_zero]; exact hρ0⟩

variable [CompleteSpace P]

lemma norm_coeff_comp_sub_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f)‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := isAdmissibleSubst_of_supNorm_sub_X_le hδ hd
  have hX : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := isAdmissibleSubst_X hρ0
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => X m) f := by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [e, map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hρ0 hρ1 hf J).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hX hρ0 hρ1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, ← map_sub, norm_mul, mul_comm ρ]
  obtain ⟨h1, h2, -, h4, -⟩ := supNorm_monomialSubst_sub_X_le_and_bounded hρ0 hδ hd I
  exact mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub h2 h4) J).trans h1) (norm_nonneg _)
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)

lemma supNorm_comp_sub_self_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f - f) ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) (norm_coeff_comp_sub_le hρ0 hρ1 hδ hd hf)

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end SupNormSubstBounds

section TaylorDeck

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j p : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] [PerfectRing P p]

lemma supNorm_frobeniusRootComponent_pow_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin j → Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent f K ^ p) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hp := (Fact.out : p.Prime)
  have hb := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hf K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hb]
  have hr0 : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((p : ℝ)⁻¹) := Real.rpow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) _
  have hr : (Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((p : ℝ)⁻¹)) ^ p = Desingularization.NonarchimedeanAnalysis.supNorm f :=
    Real.rpow_inv_natCast_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) hp.ne_zero
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent f K) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((p : ℝ)⁻¹) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hr0 fun J => by
    refine le_of_pow_le_pow_left₀ hp.ne_zero hr0 ?_
    rw [hr, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.coeff_frobeniusRootComponent, ← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.toExponent K + p • J) f)) ^ p
        = coeff (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.toExponent K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.toExponent K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _
  exact (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hle p).trans hr.le

end

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def taylorDeck (δ : Fin j → G.O) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))

lemma taylor_hasBoundedCoeffs (x : G.E) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor x) := ⟨‖x‖, G.norm_coeff_taylor_le x⟩

lemma supNorm_taylor_le (x : G.E) : Desingularization.NonarchimedeanAnalysis.supNorm (G.taylor x) ≤ ‖x‖ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg x) (G.norm_coeff_taylor_le x)

lemma norm_embedding_sub_embedding_coordinate (δ : Fin j → G.O) (m : Fin j) :
    ‖G.ψ (δ m) - G.ψ (G.u m)‖ = Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) := by
  rw [← map_sub, G.iso, ← G.u_eq m]; rfl

lemma isAdmissibleSubst_taylorDeck (δ : Fin j → G.O) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (taylorDeck G δ) := fun m => by
  have hc : ‖constantCoeff (taylorDeck G δ m)‖ ≤ ρ := by
    rw [taylorDeck, map_sub, G.constantCoeff_taylor, constantCoeff_C, norm_embedding_sub_embedding_coordinate]; exact hd m
  refine ⟨fun I => ?_, hc⟩
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply]; exact hc.trans hρ1
  · rw [taylorDeck, map_sub, coeff_C, if_neg hI, sub_zero]
    exact (G.norm_coeff_taylor_le _ I).trans (by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m))

noncomputable def substTaylorRingHom (T : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) {ρ : ℝ} (hT : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ T) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E where
  toFun f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp T (G.taylor (G.ψ f))
  map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one T
  map_mul' f g := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hT hρ0 hρ1 (taylor_hasBoundedCoeffs G _) (taylor_hasBoundedCoeffs G _)
  map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero T
  map_add' f g := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hT hρ0 hρ1 (taylor_hasBoundedCoeffs G _) (taylor_hasBoundedCoeffs G _)

noncomputable def substBoundedRingHom (δ : Fin j → G.O) {ρ : ℝ} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : G.O →+* G.O where
  toFun f := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) f,
    (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le ((G.O_eq _).1 f.2))⟩
  map_one' := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one _)
  map_mul' f g := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hA hρ0 hρ1 ((G.O_eq _).1 f.2) ((G.O_eq _).1 g.2))
  map_zero' := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero _)
  map_add' f g := Subtype.ext (show Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + Desingularization.NonarchimedeanAnalysis.Polydisc.comp _ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    from Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hρ0 hρ1 ((G.O_eq _).1 f.2) ((G.O_eq _).1 g.2))

lemma substBoundedRingHom_coordinate (δ : Fin j → G.O) {ρ : ℝ} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : Fin j) : substBoundedRingHom G δ hA hρ0 hρ1 (G.u m) = δ m :=
  Subtype.ext (by
    show Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ((G.u m : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X])

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end TaylorDeck

section TaylorSubstCommutation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
lemma norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma monomialEval_zero_of_ne_zero {E : Type u} [NormedField E] {j : ℕ} (I : Fin j →₀ ℕ) (hI : I ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → E) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm))
    (by simp [zero_pow (show I m ≠ 0 by simpa using hm)])

lemma evalTsum_zero_eq_constantCoeff {E : Type u} [NormedField E] {j : ℕ} (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → E) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero_of_ne_zero I hI, mul_zero]),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
end

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  {δ : Fin j → G.O} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ)
include hρ0 hρ1 hδ hd

noncomputable def taylorThenSubstDeck : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := substTaylorRingHom G (taylorDeck G δ) (isAdmissibleSubst_taylorDeck G δ hρ1.le hδ hd) hρ0 hρ1

noncomputable def substThenTaylor : G.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  G.taylor.comp (G.ψ.comp (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1))

lemma taylorThenSubstDeck_apply (f : G.O) : taylorThenSubstDeck G hρ0 hρ1 hδ hd f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorDeck G δ) (G.taylor (G.ψ f)) := rfl

lemma substThenTaylor_apply (f : G.O) :
    substThenTaylor G hρ0 hρ1 hδ hd f = G.taylor (G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f)) := rfl

lemma taylorThenSubstDeck_coordinate_eq (m : Fin j) : taylorThenSubstDeck G hρ0 hρ1 hδ hd (G.u m) = substThenTaylor G hρ0 hρ1 hδ hd (G.u m) := by
  have hT := isAdmissibleSubst_taylorDeck G δ hρ1.le hδ hd
  rw [taylorThenSubstDeck_apply, substThenTaylor_apply, substBoundedRingHom_coordinate, G.taylor_coordinate, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hT hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, taylorDeck]
  ring

lemma taylorThenSubstDeck_prod_coordinate_pow_eq (K : Fin j → Fin p) :
    taylorThenSubstDeck G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) = substThenTaylor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) := by
  simp only [map_prod, map_pow, taylorThenSubstDeck_coordinate_eq G hρ0 hρ1 hδ hd]

lemma isCoeffBoundedPow_substThenTaylor_prod_coordinate_pow (K : Fin j → Fin p) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 (substThenTaylor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ))) := by
  rw [map_prod]
  refine Finset.prod_induction _ (fun h => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 h)
    (fun a b ha hb => by simpa using ha.mul hb hρ0 hρ1.le zero_le_one zero_le_one) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_one ρ)
    (fun m _ => ?_)
  rw [map_pow]
  have hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 (substThenTaylor G hρ0 hρ1 hδ hd (G.u m)) := by
    rw [substThenTaylor_apply, substBoundedRingHom_coordinate]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_iff.2 fun J => (G.norm_coeff_taylor_le _ J).trans (by rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hδ m))
  simpa using hu.pow hρ0 hρ1.le zero_le_one (K m : ℕ)

lemma isCoeffBoundedPow_taylorThenSubstDeck_sub_substThenTaylor (f : G.O) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) 1 (taylorThenSubstDeck G hρ0 hρ1 hδ hd f - substThenTaylor G hρ0 hρ1 hδ hd f) := by
  have hT := isAdmissibleSubst_taylorDeck G δ hρ1.le hδ hd
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 f.2
  have hxn : ‖G.ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.iso f
  have hwn : ‖G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1.le hfb
  have hwx : ‖G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f) - G.ψ f‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [← map_sub, G.iso]; exact supNorm_comp_sub_self_le hρ0 hρ1 hδ hd hfb
  intro J
  by_cases hJ : J = 0
  · subst hJ
    simp only [map_zero, Nat.sub_zero, pow_one]
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply]
    rw [taylorThenSubstDeck_apply, substThenTaylor_apply, G.constantCoeff_taylor]
    have hz : ∀ m, ‖constantCoeff (taylorDeck G δ m)‖ ≤ ρ := fun m => (hT m).2
    have hza : ∀ m, ‖constantCoeff (taylorDeck G δ m)‖ < 1 := fun m => (hz m).trans_lt hρ1
    have hev := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hT hρ0 hρ1 (a := (0 : Fin j → G.E)) (fun m => by simpa using hρ0)
      (taylor_hasBoundedCoeffs G (G.ψ f))
    simp only [evalTsum_zero_eq_constantCoeff] at hev
    rw [hev]
    have ht := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_taylorPointHom_sub_le (htle := G.norm_coeff_taylor_le) (S := RingHom.id G.E) (hS := fun _ => rfl) hza G.constantCoeff_taylor
      hρ0 hρ1.le hz (G.ψ f)
    simp only [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply, MvPowerSeries.map_id, RingHom.id_apply] at ht
    calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (taylorDeck G δ m)) (G.taylor (G.ψ f)) - G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f)‖
        = ‖(Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (taylorDeck G δ m)) (G.taylor (G.ψ f)) - G.ψ f) -
            (G.ψ (substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hd) hρ0 hρ1 f) - G.ψ f)‖ := by congr 1; ring
      _ ≤ max _ _ := norm_sub_le_max _ _
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ :=
          max_le (by rw [← hxn, mul_comm]; exact ht) (by rw [mul_comm]; exact hwx)
  · have hdeg : 1 - J.degree = 0 := by
      have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
      omega
    rw [hdeg, pow_zero, mul_one, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [taylorThenSubstDeck_apply]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hT hρ0 hρ1.le (taylor_hasBoundedCoeffs G _)) J).trans
        ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hT hρ0 hρ1.le (taylor_hasBoundedCoeffs G _)).trans ((supNorm_taylor_le G _).trans hxn.le))
    · rw [substThenTaylor_apply]; exact (G.norm_coeff_taylor_le _ J).trans hwn

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end TaylorSubstCommutation

section TaylorThenSubstDeckEq

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  {δ : Fin j → G.O} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ)
include hρ0 hρ1 hδ hd

lemma isCoeffBoundedPow_supNorm_taylorThenSubstDeck_sub (N : ℕ) : ∀ f : G.O,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (p ^ N) (taylorThenSubstDeck G hρ0 hρ1 hδ hd f - substThenTaylor G hρ0 hρ1 hδ hd f) := by
  have hp := (Fact.out : p.Prime)
  haveI := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.charP_field G
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) p := charP_of_injective_ringHom (f := (C : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E))
    (fun a b h => by simpa using congrArg (constantCoeff (σ := Fin j) (R := G.E)) h) p
  induction N with
  | zero => intro f; simpa using isCoeffBoundedPow_taylorThenSubstDeck_sub_substThenTaylor G hρ0 hρ1 hδ hd f
  | succ N ih =>
    intro f
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 f.2
    have e : taylorThenSubstDeck G hρ0 hρ1 hδ hd f - substThenTaylor G hρ0 hρ1 hδ hd f =
        ∑ K : Fin j → Fin p, substThenTaylor G hρ0 hρ1 hδ hd (∏ m, G.u m ^ (K m : ℕ)) *
          (taylorThenSubstDeck G hρ0 hρ1 hδ hd ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K, (G.O_eq _).mpr (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hfb K)⟩ -
            substThenTaylor G hρ0 hρ1 hδ hd ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K, (G.O_eq _).mpr (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hfb K)⟩) ^ p := by
      conv_lhs => rw [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_sum_prod_coordinate_pow_mul_pow G f]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, taylorThenSubstDeck_prod_coordinate_pow_eq G hρ0 hρ1 hδ hd, ← mul_sub, sub_pow_char]
    rw [e]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow.sum (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hρ0 _ _ fun K _ => ?_
    have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_frobeniusRootComponent hfb K
    have h1 := isCoeffBoundedPow_substThenTaylor_prod_coordinate_pow G hρ0 hρ1 hδ hd K
    have h2 := (ih ⟨Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K, (G.O_eq _).mpr hgb⟩).pow hρ0 hρ1.le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) p
    have h3 := h1.mul h2 hρ0 hρ1.le zero_le_one (pow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) p)
    rw [one_mul, zero_add, ← pow_succ] at h3
    refine h3.mono_const hρ0 ?_
    show Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.frobeniusRootComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) ^ p ≤ _
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hgb p]; exact supNorm_frobeniusRootComponent_pow_le hfb K

lemma taylorThenSubstDeck_eq_substThenTaylor (f : G.O) : taylorThenSubstDeck G hρ0 hρ1 hδ hd f = substThenTaylor G hρ0 hρ1 hδ hd f := by
  have hp := (Fact.out : p.Prime)
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_isCoeffBoundedPow (C := Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun N => ?_) hρ0 hρ1
  exact (isCoeffBoundedPow_supNorm_taylorThenSubstDeck_sub G hρ0 hρ1 hδ hd N f).antitone_exponent hρ0 hρ1.le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    (Nat.lt_pow_self hp.one_lt).le

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end TaylorThenSubstDeckEq

section CompTaylor

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem comp_taylor_eq_taylor_of_eq_comp {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (f g : G.O)
    (hg : (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))) (G.taylor (G.ψ f)) = G.taylor (G.ψ g) := by
  have hgw : substBoundedRingHom G δ (isAdmissibleSubst_of_supNorm_sub_X_le hδ hdisp) hρ0 hρ1 f = g := Subtype.ext hg.symm
  have e := taylorThenSubstDeck_eq_substThenTaylor G hρ0 hρ1 hδ hdisp f
  rw [taylorThenSubstDeck_apply, substThenTaylor_apply, hgw] at e
  exact e

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end CompTaylor

end CompTaylor

section Conjugation

section SupNormCompEstimates

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_le_one_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf

lemma supNorm_mul_sub_mul_le {x x' y y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x') (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y) {s : ℝ} (hs : 0 ≤ s)
    (hxb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x - x')) (hyb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (y - y')) (h1 : Desingularization.NonarchimedeanAnalysis.supNorm (x - x') ≤ s) (h2 : Desingularization.NonarchimedeanAnalysis.supNorm (y - y') ≤ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm (x * y - x' * y') ≤ s := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hxb (hasBoundedCoeffs_of_hasIntegralCoeffs hy)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hx') hyb)).trans
    (max_le ?_ ?_)
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le hxb (hasBoundedCoeffs_of_hasIntegralCoeffs hy)).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hy, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (x - x'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg y])
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hx') hyb).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hx', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (y - y'), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg x'])

lemma hasIntegralCoeffs_monomialSubst {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I) := by
  show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod]
  exact Subring.prod_mem _ fun m _ => Subring.pow_mem _ (hA m) _

lemma hasIntegralCoeffs_pow {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (x ^ n) :=
  show x ^ n ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P from Subring.pow_mem _ hx _

lemma supNorm_pow_sub_pow_le {x x' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x) (hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs x') {s : ℝ} (hs : 0 ≤ s)
    (h : Desingularization.NonarchimedeanAnalysis.supNorm (x - x') ≤ s) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x ^ n - x' ^ n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (x ^ n - x' ^ n) ≤ s := by
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact hs⟩
  | succ n ih =>
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x - x') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs hx) (hasBoundedCoeffs_of_hasIntegralCoeffs hx')
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hx _)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow hx' _)), ?_⟩
    rw [pow_succ, pow_succ]
    exact supNorm_mul_sub_mul_le (hasIntegralCoeffs_pow hx' n) hx hs ih.1 hb ih.2 h

lemma supNorm_monomialSubst_sub_le {A A' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A m)) (hA' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A' m))
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (A m - A' m) ≤ s) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A' I) ≤ s := by
  induction I using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hs]
  | single_add m n I _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add]
    have e1 : ∀ B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B (Finsupp.single m n) = B m ^ n := fun B => by
      simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [e1, e1]
    have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst hA I)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst hA' I))
    have hp := supNorm_pow_sub_pow_le (hA m) (hA' m) hs (h m) n
    exact supNorm_mul_sub_mul_le (hasIntegralCoeffs_pow (hA' m) n) (hasIntegralCoeffs_monomialSubst hA I) hs hp.1 hb hp.2 ih

variable [CompleteSpace P] {r : ℝ}

theorem supNorm_comp_sub_comp_le {A A' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A') (hr0 : 0 ≤ r)
    (hr1 : r < 1) {s : ℝ} (hs : 0 ≤ s) (h : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (A m - A' m) ≤ s) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp A' f) ≤ s * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg hs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun J => ?_
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hr0 hr1 hf J).tsum_sub
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA' hr0 hr1 hf J)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm s]
  refine mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
  have hb := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst (fun m => (hA m).1) I))
    (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_monomialSubst (fun m => (hA' m).1) I))
  rw [← map_sub]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J).trans
    (supNorm_monomialSubst_sub_le (fun m => (hA m).1) (fun m => (hA' m).1) hs h I)

lemma constantCoeff_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => constantCoeff (A m)) f := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA hr0 hr1 (a := 0) (fun m => by simpa using hr0) hf
  rw [evalTsum_zero] at h
  rw [h]
  congr 1; funext m; exact evalTsum_zero _

lemma comp_sub {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A) (hr0 : 0 ≤ r) (hr1 : r < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp A g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hA hr0 hr1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end SupNormCompEstimates

section PolydiscAutomorphismNearIdentity

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {r : ℝ}

lemma monomialSubst_map (i : P →+* Q) (A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (A m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

theorem map_comp (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst r A)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (A m)) (map i f) := by
  ext J
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hA hr0 hr1 hf J).hasSum).map i.toAddMonoidHom hc
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine (Eq.trans ?_ h.tsum_eq).symm
  congr 1; funext I
  simp [coeff_map, monomialSubst_map]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma constantCoeff_formalPartialDeriv (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) = coeff (Finsupp.single b 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp

lemma norm_det_eq_one_of_norm_sub_one_lt (M : Matrix (Fin j) (Fin j) P) (h1 : ∀ a b, ‖M a b‖ ≤ 1)
    (h2 : ∀ a b, ‖M a b - (1 : Matrix (Fin j) (Fin j) P) a b‖ < 1) : ‖M.det‖ = 1 := by
  classical
  let N : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := Matrix.of fun a b => ⟨M a b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (h1 a b)⟩
  have hN : ((N.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = M.det := by
    rw [show ((N.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype N.det from rfl, RingHom.map_det]; rfl
  have hres : N.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) = 1 := by
    ext a b
    simp only [Matrix.map_apply]
    have hsub : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
        (N a b - (1 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) a b) = 0 := by
      by_contra hne0
      have hne := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne0
      have : ((N a b - (1 : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) =
          M a b - (1 : Matrix (Fin j) (Fin j) P) a b := by
        simp only [Matrix.one_apply]; split_ifs <;> simp [N]
      rw [this] at hne
      exact absurd hne (h2 a b).ne
    rw [map_sub, sub_eq_zero] at hsub
    rw [hsub, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hdet : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) N.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, Matrix.det_one]; exact one_ne_zero
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one, hN] at hdet
  exact hdet

theorem isPolydiscAutomorphism_of_supNorm_sub_X_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ρ : ℝ} (hρ1 : ρ < 1) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ δ := by
  classical
  have hc : ∀ m I, ‖coeff I (δ m - X m)‖ ≤ ρ := fun m I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb m) I).trans (hd m)
  have hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m) := fun m I => by
    have e : coeff I (δ m) = coeff I (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + coeff I (δ m - X m) := by
      rw [map_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hc m I).trans hρ1.le))
    rw [coeff_X]; split_ifs <;> simp
  have hconst : ∀ m, ‖constantCoeff (δ m)‖ ≤ ρ := fun m => by
    have := hc m 0
    rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at this
  refine ⟨⟨fun m => ⟨hint m, (hconst m).trans_lt hρ1⟩, ?_⟩, fun m => ⟨hint m, hconst m⟩⟩
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
  apply norm_det_eq_one_of_norm_sub_one_lt
  · intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_formalPartialDeriv]
    exact hint a _
  · intro a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_formalPartialDeriv]
    have h := hc a (Finsupp.single b 1)
    rw [map_sub, coeff_X] at h
    have e : (1 : Matrix (Fin j) (Fin j) P) a b =
        if (Finsupp.single b 1 : Fin j →₀ ℕ) = Finsupp.single a 1 then 1 else 0 := by
      rw [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg]
        intro h'
        exact hab (Finsupp.single_left_injective one_ne_zero h').symm
    rw [e]; exact lt_of_le_of_lt h hρ1

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end PolydiscAutomorphismNearIdentity

section Conjugation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def conjugate (τ σ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q :=
  fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) (σ m)

theorem conjugate_comp_eq_and_supNorm_sub_X_le {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m)
    (hτσ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) = X m) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hDb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (D m - X m)) (hDd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ) :
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m)) ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (conjugate τ σ D m - X m)) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (conjugate τ σ D m - X m) ≤ ρ) ∧
      ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp D F = F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F := by
  have hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := isAdmissibleSubst_of_isPolydiscAutomorphism hτ hτ0 hρ0
  have hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ := isAdmissibleSubst_of_isPolydiscAutomorphism hσ hσ0 hρ0
  have hAD : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ D := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 hDb hDd).2
  have hAA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hAτ hAD hρ0 hρ1.le
  have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m) := fun m => by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAA hAσ hρ0 hρ1 (hasBoundedCoeffs_of_hasIntegralCoeffs (hτ.1 m).1)
    rw [hστ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X] at this
    exact this.symm
  have hdiff : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a) - τ a) ≤ ρ := fun a => by
    have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a) - τ a = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a - X a) := by
      rw [comp_sub hAτ hρ0 hρ1 (hAD.hasBoundedCoeffs a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
    rw [e]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hAτ hρ0 hρ1.le (hDb a)).trans (hDd a)
  have h3 : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (conjugate τ σ D m - X m) ≤ ρ := fun m => by
    have e : conjugate τ σ D m - X m = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D a)) (σ m) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ m) := by
      rw [hτσ m]; rfl
    rw [e]
    exact (supNorm_comp_sub_comp_le hAA hAτ hρ0 hρ1 hρ0 hdiff (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1)).trans
      (by nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hσ.1 m).1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (σ m)])
  have h2 : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (conjugate τ σ D m - X m) := fun m =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hAA hρ0 hρ1.le (hasBoundedCoeffs_of_hasIntegralCoeffs (hσ.1 m).1)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  refine ⟨h1, h2, h3, fun F hF hDF => ?_⟩
  have hAγ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (conjugate τ σ D) := (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 h2 h3).2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAγ hAτ hρ0 hρ1 hF]
  have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (conjugate τ σ D) (τ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D m) := funext h1
  rw [this, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAτ hAD hρ0 hρ1 hF, hDF]

lemma eq_of_comp_eq_comp {τ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {ρ : ℝ} (hAτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hAσ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hστ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (τ m) = X m) {F F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (hF' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F')
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F') : F = F' := by
  have e : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G → Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ G) = G := fun G hG => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hAσ hAτ hρ0 hρ1 hG, funext hστ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  rw [← e F hF, h, e F' hF']

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end Conjugation

end Conjugation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def taylorSubConstTuple (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
  fun m => G.taylor (G.ψ (δ m)) - C (G.ψ (G.u m))

lemma taylorSubConstTuple_sub_X (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (m : Fin j) :
    taylorSubConstTuple G δ m - X m = G.taylor (G.ψ (δ m - G.u m)) := by
  rw [taylorSubConstTuple, map_sub, map_sub, G.taylor_coordinate]; ring

lemma norm_embedding_sub_coordinate (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (m : Fin j) :
    ‖G.ψ (δ m - G.u m)‖ = Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) := by
  rw [G.iso]
  congr 1
  rw [Subalgebra.coe_sub, G.u_eq]

lemma taylorSubConstTuple_sub_X_supNorm_le (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) {ρ : ℝ}
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorSubConstTuple G δ m - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (taylorSubConstTuple G δ m - X m) ≤ ρ := by
  rw [taylorSubConstTuple_sub_X]
  have h := norm_embedding_sub_coordinate G δ m
  refine ⟨hasBoundedCoeffs_taylor G _, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans (hdisp m)) fun I => ?_⟩
  exact (G.norm_coeff_taylor_le _ I).trans (h ▸ hdisp m)

lemma comp_taylorSubConstTuple_taylor_eq [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (f : G.O)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (taylorSubConstTuple G δ) (G.taylor (G.ψ f)) = G.taylor (G.ψ f) :=
  comp_taylor_eq_taylor_of_eq_comp G δ hρ0 hρ1 hint hdisp f f hf.symm

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma map_taylorSubConstTuple (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (ξ : G.E →+* Q) (m : Fin j) :
    map ξ (taylorSubConstTuple G δ m) = map ξ (G.taylor (G.ψ (δ m))) - C (ξ (G.ψ (G.u m))) := by
  rw [taylorSubConstTuple, map_sub, map_C]

lemma map_taylorSubConstTuple_sub_X_supNorm_le (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (δ : Fin j → G.O) (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    {ρ : ℝ} (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ξ (taylorSubConstTuple G δ m) - X m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (map ξ (taylorSubConstTuple G δ m) - X m) ≤ ρ := by
  have e : map ξ (taylorSubConstTuple G δ m) - X m = map ξ (taylorSubConstTuple G δ m - X m) := by rw [map_sub, map_X]
  rw [e, supNorm_map ξ hξ]
  exact ⟨hasBoundedCoeffs_map ξ hξ (taylorSubConstTuple_sub_X_supNorm_le G δ hdisp m).1, (taylorSubConstTuple_sub_X_supNorm_le G δ hdisp m).2⟩

lemma comp_map_taylorSubConstTuple_map_taylor_eq [CompleteSpace P] [CharP P p] [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
    (δ : Fin j → G.O) (ξ : G.E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hint : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm ((δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - X m) ≤ ρ) (f : G.O)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => (δ m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map ξ (taylorSubConstTuple G δ m)) (map ξ (G.taylor (G.ψ f))) = map ξ (G.taylor (G.ψ f)) := by
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (taylorSubConstTuple G δ) :=
    (isPolydiscAutomorphism_of_supNorm_sub_X_le hρ1 (fun m => (taylorSubConstTuple_sub_X_supNorm_le G δ hdisp m).1) fun m => (taylorSubConstTuple_sub_X_supNorm_le G δ hdisp m).2).2
  rw [← map_comp ξ hξ hA hρ0 hρ1 (hasBoundedCoeffs_taylor G _), comp_taylorSubConstTuple_taylor_eq G δ hρ0 hρ1 hint hdisp f hf]

lemma embedding_injective (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) {a b : G.O} (h : G.ψ a = G.ψ b) : a = b := by
  have h1 : ‖G.ψ (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [G.iso] at h1
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((a - b : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).mp (a - b).2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h1
  exact sub_eq_zero.1 (Subtype.ext (by simpa using this))

lemma eq_of_map_taylorSubConstTuple_eq (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (ξ : G.E →+* Q) {δ δ' : Fin j → G.O}
    (h : ∀ m, map ξ (taylorSubConstTuple G δ m) = map ξ (taylorSubConstTuple G δ' m)) : δ = δ' := by
  funext m
  have h1 := congrArg constantCoeff (h m)
  simp only [constantCoeff_map, taylorSubConstTuple, map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_left_inj] at h1
  exact embedding_injective G (ξ.injective h1)

end

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation
