module

public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange

@[expose] public section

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
