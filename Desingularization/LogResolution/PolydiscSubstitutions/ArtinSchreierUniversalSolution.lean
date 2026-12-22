module

public import Desingularization.LogResolution.PolydiscSubstitutions.ArtinSchreierSubst
public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierUniversal
public import Desingularization.LogResolution.ContractionFlows.DominantExponent
public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section ArtinSchreierReduction

section ArtinSchreierDecomposition

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem isArtinSchreierUniversal_subst_of_artinSchreier_decomposition {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hH : CoeffNormLeOne H) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : CoeffNormLeOne q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) (he : CoeffNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X)) :
    Desingularization.LogResolution.ArtinSchreierFlows.IsArtinSchreierUniversal p π H e y := by
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_mul] at hγ; exact hρ0 hγ.symm
  obtain ⟨h1, h2⟩ := exists_norm_coeff_eq_one_and_coeff_one_ne_zero p hq hq0 he he0 hγ0 K2
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hse : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero he0'
  have hyEq : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := by
    have hK1 := congrArg (PowerSeries.subst e) K1
    simp only [PowerSeries.subst_add hse, PowerSeries.subst_sub hse, PowerSeries.subst_mul hse,
      PowerSeries.subst_pow hse, subst_C, K2] at hK1
    rw [K3]
    simp only [PowerSeries.C_apply, map_sub, map_pow] at hK1 ⊢
    set Z := PowerSeries.subst e g + MvPowerSeries.C κ + MvPowerSeries.C ρ * PowerSeries.X with hZ
    have hfrob : Z ^ p = PowerSeries.subst e g ^ p + MvPowerSeries.C κ ^ p +
        MvPowerSeries.C ρ ^ p * PowerSeries.X ^ p := by
      rw [hZ, add_pow_char, add_pow_char, mul_pow]
    have f1 : MvPowerSeries.C (σ := Unit) π ^ (p - 1) * MvPowerSeries.C π = MvPowerSeries.C π ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    have f2 : MvPowerSeries.C (σ := Unit) c * MvPowerSeries.C π ^ p = 1 := by
      rw [← map_pow, ← map_mul, hc, map_one]
    have f3 : MvPowerSeries.C (σ := Unit) ρ ^ p = MvPowerSeries.C β := by rw [← map_pow, hρ]
    have f4 : MvPowerSeries.C (σ := Unit) γ * MvPowerSeries.C β = MvPowerSeries.C ρ := by
      rw [← map_mul, hγ]
    rw [mul_pow, hfrob]
    linear_combination (-(MvPowerSeries.C (σ := Unit) π ^ p)) * hK1 -
      Z * f1 + MvPowerSeries.C π ^ p * PowerSeries.X ^ p * f3 + MvPowerSeries.C π ^ p * PowerSeries.X * f4 +
      PowerSeries.subst e H * f2
  have hyB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := by
    rw [K3]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ⟨B, norm_coeff_subst_le he he0' hB hg⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ())))
  have hyI : CoeffNormLeOne y := by
    refine coeffNormLeOne_of_artinSchreier p hyB (c := π ^ (p - 1)) ?_ ?_
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hπ1 (by have := hp.out.two_le; omega)
    · have : y ^ p - MvPowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := hyEq
      rw [this]; exact norm_coeff_subst_le he he0' zero_le_one ((coeffNormLeOne_powerSeries_iff H).1 hH)
  exact ⟨he0, he, h1, h2, hyI, hyEq, fun Q _ _ i hi σ _ x f hx hx0 hf hf0 hxeq =>
    exists_subst_eq_of_artinSchreier_eq p hπ hc hρ0 hρ hγ hγ1 hB hg hq hq0 hq1 he0 K1 K2 K3 Q i hi σ x f hx hx0 hf hf0 hxeq⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierDecomposition

section ArtinSchreierUniversalVariable

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem isArtinSchreierUniversal_X_of_artinSchreier_eq {π : P} {H y : PowerSeries P} (hπ : π ≠ 0) (hy : CoeffNormLeOne y)
    (hyEq : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H) : Desingularization.LogResolution.ArtinSchreierFlows.IsArtinSchreierUniversal p π H PowerSeries.X y := by
  refine ⟨PowerSeries.constantCoeff_X, ?_, ⟨1, by simp⟩, by simp, hy, by rw [PowerSeries.X_subst, hyEq], ?_⟩
  · rw [coeffNormLeOne_powerSeries_iff]; intro n; rw [PowerSeries.coeff_X]; split_ifs <;> simp
  intro Q _ _ i hi σ _ x f hx hx0 hf hf0 hxeq
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  refine ⟨f, hf, hf0, by rw [PowerSeries.map_X, PowerSeries.subst_X hsf], ?_⟩
  have hc : i π ^ (p - 1) ≠ 0 := pow_ne_zero _ ((map_ne_zero i).2 hπ)
  refine eq_of_artinSchreier_eq_of_constantCoeff_eq p hc ?_ ?_
  · rw [hxeq, ← hyEq, map_sub, map_mul, PowerSeries.map_C, map_pow (PowerSeries.map i), PowerSeries.subst_sub hsf,
      PowerSeries.subst_pow hsf, subst_C_mul hf0, map_pow i]
  · rw [hx0, constantCoeff_subst hf0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]

end

section
variable {P : Type u} [CommRing P]

theorem coeff_one_subst {A B : PowerSeries P} (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst A B) = PowerSeries.coeff 1 A * PowerSeries.coeff 1 B := by
  have hA' : MvPowerSeries.constantCoeff A = 0 := hA
  have hs : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero hA'
  obtain ⟨B₁, rfl⟩ := PowerSeries.X_dvd_iff.2 hB
  obtain ⟨A₁, hA₁⟩ := PowerSeries.X_dvd_iff.2 hA
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
  have h1 : PowerSeries.constantCoeff (PowerSeries.subst A B₁) = PowerSeries.constantCoeff B₁ := constantCoeff_subst hA' B₁
  have c1 : ∀ F : PowerSeries P, PowerSeries.coeff 1 (PowerSeries.X * F) = PowerSeries.constantCoeff F := fun F => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hA1 : PowerSeries.coeff 1 A = PowerSeries.constantCoeff A₁ := by rw [hA₁, c1]
  have e1 : A * PowerSeries.subst A B₁ = PowerSeries.X * (A₁ * PowerSeries.subst A B₁) := by
    nth_rewrite 1 [hA₁]; ring
  rw [e1, c1, c1, map_mul, h1, hA1]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierUniversalVariable

section ArtinSchreierUniversalTaylorShift

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ) [hp : Fact p.Prime]
  [CharP P p]

theorem hasBoundedCoeffs_C (a : P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C a : PowerSeries P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a

theorem hasBoundedCoeffs_X : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.X : PowerSeries P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()

theorem taylorShift_X_pow_sub_C_mul_X {S₀ : P} (hS : ‖S₀‖ < 1) (γ : P) :
    taylorShift S₀ (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) =
      PowerSeries.C (S₀ ^ p - γ * S₀) + (PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X) := by
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  have hbX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.X : PowerSeries P) := hasBoundedCoeffs_X
  rw [taylorShift_sub hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hbX p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_C γ) hbX), taylorShift_pow hS hbX, taylorShift_C_mul hS γ hbX, taylorShift_X,
    add_pow_char, map_sub, map_pow, map_mul]
  ring

theorem isArtinSchreierUniversal_taylorShift {π c β ρ γ κ : P} {H g q e y : PowerSeries P} {B : ℝ}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hc : c * π ^ p = 1) (hρ0 : ρ ≠ 0) (hρ : ρ ^ p = β) (hγ : γ * β = ρ)
    (hγ1 : ‖γ‖ < 1) (hH : CoeffNormLeOne H) (hB : 0 ≤ B) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hq : CoeffNormLeOne q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : ‖PowerSeries.coeff 1 q‖ = 1) (he : CoeffNormLeOne e)
    (he0 : PowerSeries.constantCoeff e = 0)
    (K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q)
    (K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (K3 : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X))
    {S₀ : P} (hS : ‖S₀‖ < 1) :
    Desingularization.LogResolution.ArtinSchreierFlows.IsArtinSchreierUniversal p π (taylorShift (PowerSeries.constantCoeff (taylorShift S₀ e)) H)
      (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) (taylorShift S₀ y) := by
  set a := PowerSeries.constantCoeff (taylorShift S₀ e) with ha_def
  have ha1 : ‖a‖ < 1 := (norm_constantCoeff_taylorShift_le he he0 S₀ hS.le).trans_lt hS
  set e' := taylorShift S₀ e - PowerSeries.C a with he'_def
  have he'0 : PowerSeries.constantCoeff e' = 0 := constantCoeff_taylorShift_sub_C_constantCoeff S₀ e
  have he'0' : MvPowerSeries.constantCoeff e' = 0 := he'0
  have hse' : PowerSeries.HasSubst e' := PowerSeries.HasSubst.of_constantCoeff_zero he'0'
  have he'i : CoeffNormLeOne e' := coeffNormLeOne_taylorShift_sub_constantCoeff he hS
  set qa := PowerSeries.constantCoeff (taylorShift a q) with hqa_def
  set q' := taylorShift a q - PowerSeries.C qa with hq'_def
  have hq'0 : PowerSeries.constantCoeff q' = 0 := constantCoeff_taylorShift_sub_C_constantCoeff a q
  have hq'i : CoeffNormLeOne q' := coeffNormLeOne_taylorShift_sub_constantCoeff hq ha1
  have hqsplit : taylorShift a q = q' + PowerSeries.C qa := by rw [hq'_def]; ring
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨B, fun I => by rw [finsupp_unit_eq_single I]; exact hg _⟩
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have h2 := taylorShift_subst he he0 (hasBoundedCoeffs_of_coeffNormLeOne hq) hS
  rw [K2, taylorShift_X_pow_sub_C_mul_X p hS, ← ha_def, ← he'_def, hqsplit, PowerSeries.subst_add hse', subst_C,
    ← PowerSeries.C_apply] at h2
  have hcs : PowerSeries.constantCoeff (PowerSeries.subst e' q') = 0 := by
    have := constantCoeff_subst he'0' q'; rw [hq'0] at this; exact this
  have hqa : qa = S₀ ^ p - γ * S₀ := by
    have := congrArg PowerSeries.constantCoeff h2
    simp only [map_add, map_sub, map_pow, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      hcs, zero_add] at this
    rw [zero_pow hp.out.ne_zero, mul_zero, sub_zero, add_zero] at this
    exact this.symm
  have K2' : PowerSeries.subst e' q' = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X := by
    rw [hqa] at h2; linear_combination -h2
  have hqb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q := hasBoundedCoeffs_of_coeffNormLeOne hq
  have hHb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H := hasBoundedCoeffs_of_coeffNormLeOne hH
  set κ' := κ + ρ * S₀ with hκ'
  have hsκ : κ' ^ p - κ' = κ ^ p - κ + β * qa := by
    rw [hκ', add_pow_char, mul_pow, hρ, hqa]; linear_combination S₀ * hγ
  have K1' : PowerSeries.C c * taylorShift a H = PowerSeries.C (κ' ^ p - κ') + (taylorShift a g ^ p - taylorShift a g) +
      PowerSeries.C β * q' := by
    have h := congrArg (taylorShift a) K1
    rw [taylorShift_C_mul ha1 c hHb, taylorShift_add ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb p) hgb))
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_C β) hqb), taylorShift_add ha1 (hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb p) hgb), taylorShift_C,
      taylorShift_sub ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb p) hgb, taylorShift_pow ha1 hgb, taylorShift_C_mul ha1 β hqb, hqsplit] at h
    rw [h, hsκ, map_add, map_mul]
    ring
  have hsg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.subst e g) := ⟨B, norm_coeff_subst_le he he0' hB hg⟩
  have K3' : taylorShift S₀ y = PowerSeries.C π * (PowerSeries.subst e' (taylorShift a g) + PowerSeries.C κ' +
      PowerSeries.C ρ * PowerSeries.X) := by
    rw [K3, taylorShift_C_mul hS π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hsg (hasBoundedCoeffs_C _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_C ρ) hasBoundedCoeffs_X)),
      taylorShift_add hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hsg (hasBoundedCoeffs_C _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_C ρ) hasBoundedCoeffs_X), taylorShift_add hS hsg (hasBoundedCoeffs_C _),
      taylorShift_C, taylorShift_C_mul hS ρ hasBoundedCoeffs_X, taylorShift_X, taylorShift_subst he he0 hgb hS, ← ha_def, ← he'_def, hκ', map_add,
      map_mul]
    ring
  have hu : IsUnit (PowerSeries.coeff 1 q) := by
    refine Ne.isUnit fun h0 => ?_; rw [h0, norm_zero] at hq1; exact zero_ne_one hq1
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLi : CoeffNormLeOne L := coeffNormLeOne_substInvOfIsUnit hq hu hq1
  have hL0 : PowerSeries.constantCoeff L = 0 := PowerSeries.constantCoeff_substInvOfIsUnit q hu
  have hLq : PowerSeries.subst q L = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left q hq0 hu
  have hqa1 : ‖qa‖ < 1 := (norm_constantCoeff_taylorShift_le hq hq0 a ha1.le).trans_lt ha1
  set ℓ := PowerSeries.constantCoeff (taylorShift qa L) with hℓ
  set L' := taylorShift qa L - PowerSeries.C ℓ with hL'
  have hL'0 : PowerSeries.constantCoeff L' = 0 := constantCoeff_taylorShift_sub_C_constantCoeff qa L
  have hL'i : CoeffNormLeOne L' := coeffNormLeOne_taylorShift_sub_constantCoeff hLi hqa1
  have hq'0' : MvPowerSeries.constantCoeff q' = 0 := hq'0
  have hsq' : PowerSeries.HasSubst q' := PowerSeries.HasSubst.of_constantCoeff_zero hq'0'
  have h3 := taylorShift_subst hq hq0 (hasBoundedCoeffs_of_coeffNormLeOne hLi) ha1
  rw [hLq, taylorShift_X, ← hqa_def, ← hq'_def] at h3
  have hsplitL : taylorShift qa L = L' + PowerSeries.C ℓ := by rw [hL']; ring
  rw [hsplitL, PowerSeries.subst_add hsq', subst_C, ← PowerSeries.C_apply] at h3
  have hcs3 : PowerSeries.constantCoeff (PowerSeries.subst q' L') = 0 := by
    have := constantCoeff_subst hq'0' L'; rw [hL'0] at this; exact this
  have hCoeffOne := congrArg (PowerSeries.coeff 1) h3
  rw [map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C, if_neg one_ne_zero, if_neg one_ne_zero,
    zero_add, add_zero, PowerSeries.coeff_X, if_pos rfl, coeff_one_subst hq'0 hL'0] at hCoeffOne
  have hq'1 : ‖PowerSeries.coeff 1 q'‖ = 1 := by
    refine le_antisymm ((coeffNormLeOne_powerSeries_iff q').1 hq'i 1) ?_
    have h4 := congrArg norm hCoeffOne
    rw [norm_one, norm_mul] at h4
    have := (coeffNormLeOne_powerSeries_iff L').1 hL'i 1
    nlinarith [norm_nonneg (PowerSeries.coeff 1 q'), norm_nonneg (PowerSeries.coeff 1 L')]
  exact isArtinSchreierUniversal_subst_of_artinSchreier_decomposition p hπ hπ1 hc hρ0 hρ hγ hγ1 (coeffNormLeOne_taylorShift ha1 hH) hB (norm_coeff_taylorShift_le ha1 hB hg) hq'i hq'0 hq'1 he'i he'0
    K1' K2' K3'

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierUniversalTaylorShift

section ArtinSchreierPowerSeries

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem taylorShift_zero (f : PowerSeries P) : taylorShift 0 f = f := by
  apply powerSeriesAlgEquivMvFinOne.injective
  rw [powerSeriesAlgEquivMvFinOne_taylorShift]
  convert Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (powerSeriesAlgEquivMvFinOne f) using 2
  funext m; fin_cases m; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]

theorem rescale_C (t a : P) : PowerSeries.rescale t (PowerSeries.C a) = PowerSeries.C a := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem exists_forall_le_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) : ∃ C, ∀ m, f m ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨1 + ∑ k ∈ Finset.range N, |f k|, fun m => ?_⟩
  have h0 : 0 ≤ ∑ k ∈ Finset.range N, |f k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rcases lt_or_ge m N with h | h
  · have := Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 h)
    have := le_abs_self (f m)
    linarith
  · have := hN m h; linarith

theorem coeffNormLeOne_of_tendsto_norm_coeff_mul_pow (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {π : P} (hπ1 : ‖π‖ < 1) {H y : PowerSeries P}
    (hH : CoeffNormLeOne H) (hy : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H)
    (hconv : ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) atTop (𝓝 0)) :
    CoeffNormLeOne y := by
  rw [coeffNormLeOne_powerSeries_iff]
  intro n
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := n) fun r hr0 hr1 => ?_
  obtain ⟨t, ht⟩ := honto r hr0.le
  obtain ⟨C, hC⟩ := exists_forall_le_of_tendsto_zero (hconv r hr0 hr1)
  set Y := PowerSeries.rescale t y
  have hYb : ∃ C : ℝ, ∀ I, ‖MvPowerSeries.coeff I Y‖ ≤ C := ⟨C, fun I => by
    rw [finsupp_unit_eq_single I]
    show ‖PowerSeries.coeff (I ()) Y‖ ≤ C
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, ht, mul_comm]; exact hC _⟩
  have hYeq : Y ^ p - PowerSeries.C (π ^ (p - 1)) * Y = PowerSeries.rescale t H := by
    rw [← hy, map_sub, map_mul, rescale_C, map_pow (PowerSeries.rescale t)]
  have hYI : CoeffNormLeOne Y := by
    refine coeffNormLeOne_of_artinSchreier p hYb (c := π ^ (p - 1)) ?_ ?_
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hπ1 (by have := hp.out.two_le; omega)
    · have : Y ^ p - MvPowerSeries.C (π ^ (p - 1)) * Y = PowerSeries.rescale t H := hYeq
      rw [this, coeffNormLeOne_powerSeries_iff]
      intro m
      rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, ht]
      calc r ^ m * ‖PowerSeries.coeff m H‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ hr0.le hr1.le) ((coeffNormLeOne_powerSeries_iff H).1 hH m) (norm_nonneg _) zero_le_one
        _ = 1 := by ring
  have := (coeffNormLeOne_powerSeries_iff Y).1 hYI n
  rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, ht, mul_comm] at this
  exact this

theorem artinSchreier_add_C_sub_constantCoeff {π y₀ : P} {H y : PowerSeries P} (hy : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H)
    (hy₀ : y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H) :
    (y + PowerSeries.C (y₀ - PowerSeries.constantCoeff y)) ^ p -
      PowerSeries.C (π ^ (p - 1)) * (y + PowerSeries.C (y₀ - PowerSeries.constantCoeff y)) = H ∧
    PowerSeries.constantCoeff (y + PowerSeries.C (y₀ - PowerSeries.constantCoeff y)) = y₀ := by
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  refine ⟨?_, by simp⟩
  have h0 := congrArg PowerSeries.constantCoeff hy
  simp only [map_sub, map_pow, map_mul, PowerSeries.constantCoeff_C] at h0
  have hd : (y₀ - PowerSeries.constantCoeff y) ^ p - π ^ (p - 1) * (y₀ - PowerSeries.constantCoeff y) = 0 := by
    rw [sub_pow_char]; linear_combination hy₀ - h0
  rw [add_pow_char, ← map_pow]
  have : PowerSeries.C ((y₀ - PowerSeries.constantCoeff y) ^ p) =
      PowerSeries.C (π ^ (p - 1)) * PowerSeries.C (y₀ - PowerSeries.constantCoeff y) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hd, map_zero]
  rw [this]; linear_combination hy

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierPowerSeries

section ArtinSchreierReduction

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def ArtinSchreierReduction (k : Type u) [Field k] (p : ℕ) : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (π : P) (H : PowerSeries P), π ≠ 0 → ‖π‖ < 1 → CoeffNormLeOne H →
      (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ ArtinSchreierSplitsOn p π H 0 r) →
      {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧ R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H e₀ r}}.Finite →
      ∃ g G : PowerSeries P, (∃ B : ℝ, ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) ∧ PowerSeries.constantCoeff g = 0 ∧
        PowerSeries.C (π ^ p)⁻¹ * H = PowerSeries.C ((π ^ p)⁻¹ * PowerSeries.constantCoeff H) + (g ^ p - g) + G ∧
        1 < ‖PowerSeries.coeff 1 G‖ ∧ ∀ n, ‖PowerSeries.coeff n G‖ ≤ ‖PowerSeries.coeff 1 G‖

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ) [hp : Fact p.Prime]
  [CharP P p]

theorem exists_isArtinSchreierUniversal_of_artinSchreierSplitsOn (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {π y₀ : P} {H : PowerSeries P}
    (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hH : CoeffNormLeOne H)
    (hy₀ : y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → ArtinSchreierSplitsOn p π H 0 r) :
    ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = y₀ ∧
      ∀ S₀ : P, ‖S₀‖ < 1 →
        Desingularization.LogResolution.ArtinSchreierFlows.IsArtinSchreierUniversal p π (taylorShift (PowerSeries.constantCoeff (taylorShift S₀ e)) H)
          (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) (taylorShift S₀ y) := by
  obtain ⟨y1, hy1, -⟩ := hA (1 / 2) (by norm_num) (by norm_num)
  rw [taylorShift_zero] at hy1
  obtain ⟨hyEq, hy0⟩ := artinSchreier_add_C_sub_constantCoeff p hy1 hy₀
  set y := y1 + PowerSeries.C (y₀ - PowerSeries.constantCoeff y1) with hydef
  have hc : π ^ (p - 1) ≠ 0 := pow_ne_zero _ hπ
  have hconv : ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) atTop (𝓝 0) := by
    intro r hr0 hr1
    obtain ⟨yr, hyr, hlim⟩ := hA r hr0 hr1
    rw [taylorShift_zero] at hyr
    obtain ⟨hyrEq, hyr0⟩ := artinSchreier_add_C_sub_constantCoeff p hyr hy₀
    have heq : yr + PowerSeries.C (y₀ - PowerSeries.constantCoeff yr) = y :=
      eq_of_artinSchreier_eq_of_constantCoeff_eq p (σ := Unit) hc (hyrEq.trans hyEq.symm) (hyr0.trans hy0.symm)
    refine hlim.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    show _ = ‖PowerSeries.coeff m y‖ * r ^ m
    rw [← heq, map_add, PowerSeries.coeff_C, if_neg (by omega), add_zero]
  have hyI : CoeffNormLeOne y := coeffNormLeOne_of_tendsto_norm_coeff_mul_pow p honto hπ1 hH hyEq hconv
  have hyb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := hasBoundedCoeffs_of_coeffNormLeOne hyI
  refine ⟨PowerSeries.X, y, PowerSeries.constantCoeff_X, hy0, fun S₀ hS => ?_⟩
  have hcX : PowerSeries.constantCoeff (taylorShift S₀ (PowerSeries.X : PowerSeries P)) = S₀ := by
    rw [taylorShift_X]; simp
  rw [hcX, taylorShift_X, add_sub_cancel_left]
  refine isArtinSchreierUniversal_X_of_artinSchreier_eq p hπ (coeffNormLeOne_taylorShift hS hyI) ?_
  rw [← taylorShift_C_mul hS _ hyb, ← taylorShift_pow hS hyb, ← taylorShift_sub hS (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hyb p) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) hyb), hyEq]

theorem exists_isArtinSchreierUniversal_of_linearCoeff_dominant {π y₀ : P} {H g G : PowerSeries P} (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) (hH : CoeffNormLeOne H)
    (hy₀ : y₀ ^ p - π ^ (p - 1) * y₀ = PowerSeries.constantCoeff H)
    (hroot : ∀ β : P, ∃ ρ : P, ρ ^ p = β)
    (hgB : ∃ B : ℝ, ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (hg0 : PowerSeries.constantCoeff g = 0)
    (hdec : PowerSeries.C (π ^ p)⁻¹ * H =
      PowerSeries.C ((π ^ p)⁻¹ * PowerSeries.constantCoeff H) + (g ^ p - g) + G)
    (hG1 : 1 < ‖PowerSeries.coeff 1 G‖) (hGn : ∀ n, ‖PowerSeries.coeff n G‖ ≤ ‖PowerSeries.coeff 1 G‖) :
    ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = y₀ ∧
      ∀ S₀ : P, ‖S₀‖ < 1 →
        Desingularization.LogResolution.ArtinSchreierFlows.IsArtinSchreierUniversal p π (taylorShift (PowerSeries.constantCoeff (taylorShift S₀ e)) H)
          (taylorShift S₀ e - PowerSeries.C (PowerSeries.constantCoeff (taylorShift S₀ e))) (taylorShift S₀ y) := by
  obtain ⟨B, hB⟩ := hgB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c := (π ^ p)⁻¹ with hcdef
  have hc : c * π ^ p = 1 := inv_mul_cancel₀ (pow_ne_zero _ hπ)
  set β := PowerSeries.coeff 1 G with hβdef
  have hβ0 : β ≠ 0 := by rintro h; rw [h, norm_zero] at hG1; linarith
  obtain ⟨ρ, hρ⟩ := hroot β
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [zero_pow hp.out.ne_zero] at hρ; exact hβ0 hρ.symm
  set γ := ρ / β with hγdef
  have hγ : γ * β = ρ := div_mul_cancel₀ ρ hβ0
  have hρn : ‖ρ‖ ^ p = ‖β‖ := by rw [← norm_pow, hρ]
  have hρ1 : 1 < ‖ρ‖ := by
    by_contra h; push Not at h
    have := pow_le_one₀ (norm_nonneg ρ) h (n := p); linarith
  have hγ1 : ‖γ‖ < 1 := by
    rw [hγdef, norm_div, ← hρn, div_lt_one (by positivity)]
    exact lt_self_pow₀ hρ1 hp.out.one_lt
  set q := PowerSeries.C β⁻¹ * G with hqdef
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    have := congrArg PowerSeries.constantCoeff hdec
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, hg0] at this
    rw [zero_pow hp.out.ne_zero, sub_zero, add_zero] at this
    linear_combination -this
  have hq : CoeffNormLeOne q := by
    rw [coeffNormLeOne_powerSeries_iff]; intro n
    rw [hqdef, PowerSeries.coeff_C_mul, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hGn n
  have hq0 : PowerSeries.constantCoeff q = 0 := by rw [hqdef, map_mul, hG0, mul_zero]
  have hq1c : PowerSeries.coeff 1 q = 1 := by rw [hqdef, PowerSeries.coeff_C_mul, ← hβdef, inv_mul_cancel₀ hβ0]
  have hq1 : ‖PowerSeries.coeff 1 q‖ = 1 := by rw [hq1c, norm_one]
  have hu : IsUnit (PowerSeries.coeff 1 q) := by rw [hq1c]; exact isUnit_one
  set L := PowerSeries.substInvOfIsUnit q hu with hL
  have hLi : CoeffNormLeOne L := coeffNormLeOne_substInvOfIsUnit hq hu hq1
  have hL0 : PowerSeries.constantCoeff L = 0 := PowerSeries.constantCoeff_substInvOfIsUnit q hu
  have hqL : PowerSeries.subst L q = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right q hq0 hu
  set u : PowerSeries P := PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X with hudef
  have hX : CoeffNormLeOne (PowerSeries.X : PowerSeries P) := by
    rw [coeffNormLeOne_powerSeries_iff]; intro n; rw [PowerSeries.coeff_X]; split_ifs <;> simp
  have hui : CoeffNormLeOne u := norm_coeff_sub_le (coeffNormLeOne_pow hX p)
    (fun I => (norm_coeff_C_mul_le γ hX I).trans (by rw [mul_one]; exact hγ1.le))
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [hudef, hp.out.ne_zero]
  have hu0' : MvPowerSeries.constantCoeff u = 0 := hu0
  have hsu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu0'
  have hsL : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  set e := PowerSeries.subst u L with hedef
  have hei : CoeffNormLeOne e := norm_coeff_subst_le hui hu0' zero_le_one ((coeffNormLeOne_powerSeries_iff L).1 hLi)
  have he0 : PowerSeries.constantCoeff e = 0 := PowerSeries.constantCoeff_subst_eq_zero hu0' L hL0
  have K2 : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X := by
    rw [hedef, ← PowerSeries.subst_comp_subst_apply hsL hsu, hqL, PowerSeries.subst_X hsu]
  set κ := y₀ / π with hκ
  have hcκ : c * PowerSeries.constantCoeff H = κ ^ p - κ := by
    have hπp : π ^ (p - 1) * π = π ^ p := pow_sub_one_mul hp.out.ne_zero π
    rw [← hy₀, hcdef, hκ, div_pow, ← hπp]
    field_simp
  have K1 : PowerSeries.C c * H = PowerSeries.C (κ ^ p - κ) + (g ^ p - g) + PowerSeries.C β * q := by
    rw [hdec, hcκ, hqdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, map_one, one_mul]
  set y := PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C κ + PowerSeries.C ρ * PowerSeries.X) with hydef
  have he0' : MvPowerSeries.constantCoeff e = 0 := he0
  have hy0 : PowerSeries.constantCoeff y = y₀ := by
    have h1 : PowerSeries.constantCoeff (PowerSeries.subst e g) = PowerSeries.constantCoeff g := constantCoeff_subst he0' g
    rw [hydef, map_mul, map_add, map_add, map_mul, h1, hg0, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, hκ]
    field_simp
    simp
  refine ⟨e, y, he0, hy0, fun S₀ hS => ?_⟩
  exact isArtinSchreierUniversal_taylorShift p hπ hπ1 hc hρ0 hρ hγ hγ1 hH hB0 hB hq hq0 hq1 hei he0 K1 K2 rfl hS

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierReduction

end ArtinSchreierReduction

section ArtinSchreierReductionOverPerfectField

open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem artinSchreierReduction_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] :
    ArtinSchreierReduction k p := by
  intro P _ _ _ hBig π H hπ _ hH hns hfin
  haveI : CompleteSpace P := ArtinSchreierSolution.completeSpace_of_sphericallyComplete hBig.sph
  haveI : IsAlgClosed P := hBig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP (PowerSeries P) p := charP_mvPowerSeries (σ := Unit) p
  have hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)]
    exact hBig.triv _ (fun h => hn ((CharP.cast_eq_zero_iff k p n).1 h))
  have hH1 := (coeffNormLeOne_powerSeries_iff H).1 hH
  set F : PowerSeries P := PowerSeries.C (π ^ p)⁻¹ * H with hFdef
  set A : ℝ := max 1 (‖π ^ p‖⁻¹) with hAdef
  have hA : 1 ≤ A := le_max_left _ _
  have hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ A := by
    intro n
    rw [hFdef, PowerSeries.coeff_C_mul, norm_mul, norm_inv]
    exact (mul_le_of_le_one_right (by positivity) (hH1 n)).trans (le_max_right _ _)
  obtain ⟨g, G, hFeq, hgb, hGb, hGp⟩ := ArtinSchreierSolution.exists_eq_C_add_pow_sub_self_add_of_norm_le p hBig.sph hA F hF
  have hpi : π ^ p ≠ 0 := pow_ne_zero _ hπ
  have hH' : H = PowerSeries.C (π ^ p) * (PowerSeries.C (PowerSeries.constantCoeff F) + (g ^ p - g) + G) := by
    rw [← hFeq, hFdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hpi, map_one, one_mul]
  obtain ⟨hG1, hGle⟩ := ArtinSchreierSolution.one_lt_norm_coeff_one_and_norm_coeff_le_norm_coeff_one p hπ hH' ⟨A, hgb⟩ hGb hnat hGp hBig.onto hns hfin
  set g0 := PowerSeries.constantCoeff g with hg0
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hGp 0 (dvd_zero p)
  have hgg : g0 ^ p - g0 = 0 := by
    have := congrArg PowerSeries.constantCoeff hFeq
    simp only [map_add, map_sub, map_pow, PowerSeries.constantCoeff_C, hG0, ← hg0] at this
    linear_combination -this
  refine ⟨g - PowerSeries.C g0, G, ⟨A, fun n => ?_⟩, by simp [hg0], ?_, hG1, hGle⟩
  · rw [map_sub, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hg0, sub_self, norm_zero]; linarith
    · rw [sub_zero]; exact hgb n
  · have hcF : PowerSeries.constantCoeff F = (π ^ p)⁻¹ * PowerSeries.constantCoeff H := by
      rw [hFdef, map_mul, PowerSeries.constantCoeff_C]
    rw [← hcF, sub_pow_char, ← map_pow]
    have hC : PowerSeries.C (g0 ^ p) = (PowerSeries.C g0 : PowerSeries P) := by
      rw [← sub_eq_zero, ← map_sub, hgg, map_zero]
    rw [hC]
    conv_lhs => rw [hFeq]
    ring

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal

end ArtinSchreierReductionOverPerfectField

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem existsArtinSchreierUniversalSolutionEverywhere_of_artinSchreierReduction {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hred : ArtinSchreierUniversal.ArtinSchreierReduction k p) : ExistsArtinSchreierUniversalSolutionEverywhere k p := by
  intro P _ _ _ hP π y₀ H hπ hH hy₀ hπ1 _ hfin
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : IsAlgClosed P := hP.ac
  by_cases hA : ∀ r : ℝ, 0 < r → r < 1 → ArtinSchreierSplitsOn p π H 0 r
  · exact ArtinSchreierUniversal.exists_isArtinSchreierUniversal_of_artinSchreierSplitsOn p hP.onto hπ hπ1 hH hy₀ hA
  · have hB : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ ArtinSchreierSplitsOn p π H 0 r := by
      push Not at hA; exact hA
    obtain ⟨g, G, hgB, hg0, hdec, hG1, hGn⟩ := hred P hP π H hπ hπ1 hH hB hfin
    exact ArtinSchreierUniversal.exists_isArtinSchreierUniversal_of_linearCoeff_dominant p hπ hπ1 hH hy₀
      (fun β => IsAlgClosed.exists_pow_nat_eq β hp.out.pos) hgB hg0 hdec hG1 hGn

theorem existsArtinSchreierUniversalSolutionEverywhere_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsArtinSchreierUniversalSolutionEverywhere k p :=
  existsArtinSchreierUniversalSolutionEverywhere_of_artinSchreierReduction ArtinSchreierUniversal.artinSchreierReduction_of_perfectBaseField

end Desingularization.LogResolution.ArtinSchreierFlows
