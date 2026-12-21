module

public import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs
public import Desingularization.LogResolution.IsometricExtensions.SeriesCoefficientMap
public import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation
public import Desingularization.LogResolution.ContractionFlows.ArtinSchreierTowerOrbits

@[expose] public section

section OrthonormalBasisCoefficients

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_inv_le [DecidableEq σ] {f : MvPowerSeries σ P} (h0 : constantCoeff f ≠ 0)
    (hf : ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖) (n : σ →₀ ℕ) :
    ‖coeff n f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv]
    · rw [norm_mul, norm_neg, norm_inv]
      have hc : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 h0
      refine mul_le_of_le_one_right (inv_nonneg.2 hc.le) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
      split_ifs with hx2
      · rw [norm_mul]
        calc ‖coeff x.1 f‖ * ‖coeff x.2 f⁻¹‖ ≤ ‖constantCoeff f‖ * ‖constantCoeff f‖⁻¹ :=
              mul_le_mul (hf _) (ih _ hx2) (norm_nonneg _) hc.le
          _ = 1 := mul_inv_cancel₀ hc.ne'
      · simp

lemma hasBoundedCoeffs_inv_and_mul_inv_eq_one {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f⁻¹ ∧ f * f⁻¹ = 1 := by
  classical
  exact ⟨⟨_, norm_coeff_inv_le hf.1 hf.2⟩, MvPowerSeries.mul_inv_cancel _ hf.1⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

structure IsOrthonormalBasis (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : ℕ) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop where
  w0 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0
  int : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)
  span : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    f = ∑ i, subst w (c i) * bas i
  orth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
    Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i')

lemma exists_isOrthonormalBasis_of_isQuotientPolydisc {p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p w) :
    ∃ (d : ℕ) (bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), IsOrthonormalBasis w d bas := by
  obtain ⟨h1, -, ⟨d, bas, hi, hs, ho⟩, -⟩ := h
  exact ⟨d, bas, ⟨h1, hi, hs, ho⟩⟩

namespace IsOrthonormalBasis
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB : IsOrthonormalBasis w d bas)
include hB

lemma isAdmissibleSubst : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_zero_iff.2 hB.w0

lemma subst_eq_comp (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst w f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w f :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hB.w0 m).2) f).symm

lemma hasBoundedCoeffs_subst {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w f) := by
  rw [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hB.isAdmissibleSubst le_rfl zero_le_one hf

lemma supNorm_subst_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (subst w f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hB.isAdmissibleSubst le_rfl zero_le_one hf

lemma subst_C (a : P) : subst w (C a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C a := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma subst_one : subst w (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]

lemma subst_zero : subst w (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

lemma subst_X (m : Fin j) : subst w (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = w m := by rw [hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

variable [CompleteSpace P]

lemma subst_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    subst w (f + g) = subst w f + subst w g := by
  simp only [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hB.isAdmissibleSubst le_rfl zero_lt_one hf hg

lemma subst_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    subst w (f * g) = subst w f * subst w g := by
  simp only [hB.subst_eq_comp]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hB.isAdmissibleSubst le_rfl zero_lt_one hf hg

lemma subst_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : subst w (-f) = -subst w f := by
  have := hB.subst_add hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf)
  rw [add_neg_cancel, hB.subst_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

lemma subst_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    subst w (f - g) = subst w f - subst w g := by
  rw [sub_eq_add_neg, hB.subst_add hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hg), hB.subst_neg hg, ← sub_eq_add_neg]

lemma subst_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) : subst w (f ^ n) = subst w f ^ n := by
  induction n with
  | zero => simp [hB.subst_one]
  | succ n ih => rw [pow_succ, hB.subst_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma constantCoeff_subst (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (subst w f) = constantCoeff f := by
  rw [hB.subst_eq_comp, Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.constantCoeff_comp]
  simp only [(hB.w0 _).2]
  exact Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.evalTsum_zero f

lemma eq_of_sum_subst_mul_eq {c c' : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) (hc' : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c' i))
    (h : ∑ i, subst w (c i) * bas i = ∑ i, subst w (c' i) * bas i) : c = c' := by
  funext i
  have hd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i - c' i) := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hc i) (hc' i)
  have h0 : ∑ i', subst w (c i' - c' i') * bas i' = 0 := by
    simp only [hB.subst_sub (hc _) (hc' _), sub_mul, Finset.sum_sub_distrib, h, sub_self]
  have := hB.orth _ hd i
  rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hd i) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)))

end IsOrthonormalBasis

open Classical in
noncomputable def basisCoeffs {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB : IsOrthonormalBasis w d bas)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f then (hB.span f h).choose else 0

namespace IsOrthonormalBasis
variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hB : IsOrthonormalBasis w d bas)
include hB

lemma hasBoundedCoeffs_basisCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin d) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (basisCoeffs hB f i) := by
  unfold basisCoeffs; split_ifs with h
  · exact (hB.span f h).choose_spec.1 i
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero

lemma eq_sum_subst_basisCoeffs_mul {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : f = ∑ i, subst w (basisCoeffs hB f i) * bas i := by
  unfold basisCoeffs; rw [dif_pos hf]; exact (hB.span f hf).choose_spec.2

variable [CompleteSpace P]

lemma basisCoeffs_eq_of_eq_sum {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i))
    (h : f = ∑ i, subst w (c i) * bas i) : basisCoeffs hB f = c := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
    rw [h]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst (hc i)) ⟨1, hB.int i⟩
  exact hB.eq_of_sum_subst_mul_eq (hB.hasBoundedCoeffs_basisCoeffs f) hc ((hB.eq_sum_subst_basisCoeffs_mul hf).symm.trans h)

lemma basisCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    basisCoeffs hB (f + g) = basisCoeffs hB f + basisCoeffs hB g := by
  refine hB.basisCoeffs_eq_of_eq_sum (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hB.hasBoundedCoeffs_basisCoeffs f i) (hB.hasBoundedCoeffs_basisCoeffs g i)) ?_
  conv_lhs => rw [hB.eq_sum_subst_basisCoeffs_mul hf, hB.eq_sum_subst_basisCoeffs_mul hg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, hB.subst_add (hB.hasBoundedCoeffs_basisCoeffs f i) (hB.hasBoundedCoeffs_basisCoeffs g i), add_mul]

lemma basisCoeffs_subst_mul {g f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    basisCoeffs hB (subst w g * f) = fun i => g * basisCoeffs hB f i := by
  refine hB.basisCoeffs_eq_of_eq_sum (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg (hB.hasBoundedCoeffs_basisCoeffs f i)) ?_
  conv_lhs => rw [hB.eq_sum_subst_basisCoeffs_mul hf]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.subst_mul hg (hB.hasBoundedCoeffs_basisCoeffs f i), mul_assoc]

lemma basisCoeffs_basis (l : Fin d) : basisCoeffs hB (bas l) = fun i => if i = l then 1 else 0 := by
  refine hB.basisCoeffs_eq_of_eq_sum (fun i => by split_ifs; exacts [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]) ?_
  rw [Finset.sum_eq_single l (fun i _ hi => by rw [if_neg hi, hB.subst_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ l) h), if_pos rfl, hB.subst_one, one_mul]

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end OrthonormalBasisCoefficients

section BasisCoefficientsOfOne

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma dimension_pos : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    have := hB.eq_sum_subst_basisCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (σ := Fin j) (E := P))
    simp at this
  · exact h

lemma one_eq_sum_basisCoeffs : (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ i, subst w (basisCoeffs hB 1 i) * bas i := hB.eq_sum_subst_basisCoeffs_mul Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one

lemma supNorm_basisCoeffs_one_le (i : Fin d) : Desingularization.NonarchimedeanAnalysis.supNorm (basisCoeffs hB 1 i) ≤ 1 := by
  have := hB.orth _ (hB.hasBoundedCoeffs_basisCoeffs 1) i
  rwa [← hB.one_eq_sum_basisCoeffs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one] at this

lemma exists_basisCoeffs_one_hasConstantNorm : ∃ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (basisCoeffs hB 1 l) ∧ ‖constantCoeff (basisCoeffs hB 1 l)‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hB.dimension_pos⟩, Finset.mem_univ _⟩
  have h1 := congrArg constantCoeff hB.one_eq_sum_basisCoeffs
  rw [map_one, map_sum] at h1
  obtain ⟨l, -, hl⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun i => constantCoeff (subst w (basisCoeffs hB 1 i) * bas i))
  rw [← h1, norm_one, map_mul, hB.constantCoeff_subst, norm_mul] at hl
  have hb : ‖constantCoeff (bas l)‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hB.int l 0
  have hE : ‖constantCoeff (basisCoeffs hB 1 l)‖ ≤ 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB.hasBoundedCoeffs_basisCoeffs 1 l) 0).trans (hB.supNorm_basisCoeffs_one_le l)
  have heq : ‖constantCoeff (basisCoeffs hB 1 l)‖ = 1 := by
    refine le_antisymm hE ?_
    calc (1 : ℝ) ≤ _ := hl
      _ ≤ ‖constantCoeff (basisCoeffs hB 1 l)‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := mul_one _
  refine ⟨l, ⟨?_, fun I => ?_⟩, heq⟩
  · intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
  · rw [heq]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hB.hasBoundedCoeffs_basisCoeffs 1 l) I).trans (hB.supNorm_basisCoeffs_one_le l)

theorem supNorm_subst {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (subst w g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  refine le_antisymm (hB.supNorm_subst_le hg) ?_
  obtain ⟨l, hl, hl1⟩ := hB.exists_basisCoeffs_one_hasConstantNorm
  have hc := hB.basisCoeffs_subst_mul hg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (σ := Fin j) (E := P))
  have hsp := hB.eq_sum_subst_basisCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst hg) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one (σ := Fin j) (E := P)))
  rw [hc] at hsp
  have ho := hB.orth (fun i => g * basisCoeffs hB 1 i) (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hg (hB.hasBoundedCoeffs_basisCoeffs 1 i)) l
  rw [← hsp, mul_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hg (hB.hasBoundedCoeffs_basisCoeffs 1 l), Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.supNorm_of_hasConstantNorm hl, hl1,
    mul_one] at ho
  exact ho

lemma eq_of_subst_eq {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (h : subst w f = subst w g) : f = g := by
  have := hB.supNorm_subst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg)
  rw [hB.subst_sub hf hg, h, sub_self, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) this.symm)

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end BasisCoefficientsOfOne

section FiberIdeal

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma basisCoeffs_zero : basisCoeffs hB (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
  hB.basisCoeffs_eq_of_eq_sum (fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero) (by simp [hB.subst_zero])

lemma basisCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    basisCoeffs hB (∑ i ∈ s, f i) = ∑ i ∈ s, basisCoeffs hB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB.basisCoeffs_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hB.basisCoeffs_add (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

lemma basisCoeffs_mul_eq_sum {u x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs u) (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) (i : Fin d) :
    basisCoeffs hB (u * x) i = ∑ l, basisCoeffs hB x l * basisCoeffs hB (u * bas l) i := by
  have hbl : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (u * bas l) := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hu ⟨1, hB.int l⟩
  have key : u * x = ∑ l, subst w (basisCoeffs hB x l) * (u * bas l) := by
    conv_lhs => rw [hB.eq_sum_subst_basisCoeffs_mul hx]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [key, hB.basisCoeffs_sum _ _ (fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_subst (hB.hasBoundedCoeffs_basisCoeffs x l)) (hbl l)),
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hB.basisCoeffs_subst_mul (hB.hasBoundedCoeffs_basisCoeffs x l) (hbl l)]

end IsOrthonormalBasis

variable (w) in
def fiberIdealGenerators (z : Fin j → P) : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :=
  {x | ∃ c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c ∧ (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst w c ∧ Desingularization.NonarchimedeanAnalysis.evalTsum z c = 0}

variable (w) in
noncomputable def fiberIdeal (z : Fin j → P) : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := Ideal.span (fiberIdealGenerators w z)

lemma evalTsum_sum_of_inOpenUnitPolydisc {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hf a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hf i), ih]

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma evalTsum_basisCoeffs_mul_eq_zero {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {u x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs u) (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x)
    (h : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB x i) = 0) (i : Fin d) : Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (u * x) i) = 0 := by
  rw [hB.basisCoeffs_mul_eq_sum hu hx,
    evalTsum_sum_of_inOpenUnitPolydisc hz _ _ fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hB.hasBoundedCoeffs_basisCoeffs _ _) (hB.hasBoundedCoeffs_basisCoeffs _ _)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz (hB.hasBoundedCoeffs_basisCoeffs _ _) (hB.hasBoundedCoeffs_basisCoeffs _ _), h l, zero_mul]

lemma evalTsum_basisCoeffs_eq_zero_of_mem_fiberIdeal {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P} (hx : x ∈ fiberIdeal w z) (i : Fin d) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) = 0 := by
  induction hx using Submodule.span_induction generalizing i with
  | mem x hx =>
    obtain ⟨c, hc, hxc, hcz⟩ := hx
    rw [hxc, ← mul_one (subst w c), hB.basisCoeffs_subst_mul hc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hz hc (hB.hasBoundedCoeffs_basisCoeffs _ _), hcz, zero_mul]
  | zero => simp [hB.basisCoeffs_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, hB.basisCoeffs_add x.2 y.2, Pi.add_apply,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hz (hB.hasBoundedCoeffs_basisCoeffs _ _) (hB.hasBoundedCoeffs_basisCoeffs _ _), hx, hy, add_zero]
  | smul r x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact hB.evalTsum_basisCoeffs_mul_eq_zero hz r.2 x.2 hx i

lemma subst_sub_algebraMap_mem_fiberIdeal {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) {c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    (⟨subst w c, hB.hasBoundedCoeffs_subst hc⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) - algebraMap P _ (Desingularization.NonarchimedeanAnalysis.evalTsum z c) ∈ fiberIdeal w z := by
  refine Ideal.subset_span ⟨c - C (Desingularization.NonarchimedeanAnalysis.evalTsum z c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), ?_, ?_⟩
  · rw [hB.subst_sub hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), hB.subst_C]
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz hc (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_self]

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end FiberIdeal

section FiberIdealQuotient

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

def basisBounded (i : Fin d) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := ⟨bas i, ⟨1, hB.int i⟩⟩

lemma fiberIdeal_ne_top {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : fiberIdeal w z ≠ ⊤ := by
  intro h
  have hb : hB.basisBounded ⟨0, hB.dimension_pos⟩ ∈ fiberIdeal w z := h ▸ Submodule.mem_top
  have := hB.evalTsum_basisCoeffs_eq_zero_of_mem_fiberIdeal hz hb ⟨0, hB.dimension_pos⟩
  simp only [basisBounded] at this
  rw [hB.basisCoeffs_basis] at this
  simp only [if_true, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one] at this
  exact one_ne_zero this

lemma sub_sum_smul_basisBounded_mem_fiberIdeal {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) :
    x - ∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.basisBounded i ∈ fiberIdeal w z := by
  have key : x - ∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.basisBounded i =
      ∑ i, ((⟨subst w (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i), hB.hasBoundedCoeffs_subst (hB.hasBoundedCoeffs_basisCoeffs _ i)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) -
        algebraMap P _ (Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i))) * hB.basisBounded i := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, basisBounded, sub_mul,
      Finset.sum_sub_distrib, smul_eq_C_mul]
    rw [← hB.eq_sum_subst_basisCoeffs_mul x.2]
  rw [key]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hB.subst_sub_algebraMap_mem_fiberIdeal hz (hB.hasBoundedCoeffs_basisCoeffs _ i))

lemma finite_quotient_of_fiberIdeal_le {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (J : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P)) (hJ : fiberIdeal w z ≤ J) :
    Module.Finite P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ J) := by
  classical
  refine ⟨⟨Finset.univ.image (fun i => Ideal.Quotient.mkₐ P J (hB.basisBounded i)), ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : Ideal.Quotient.mk J x = Ideal.Quotient.mkₐ P J
      (∑ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (basisCoeffs hB (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) i) • hB.basisBounded i) := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    exact hJ (hB.sub_sum_smul_basisBounded_mem_fiberIdeal hz x)
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem exists_algHom_ker_eq_of_fiberIdeal_le [IsAlgClosed P] {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (M : Ideal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P))
    [M.IsMaximal] (hIM : fiberIdeal w z ≤ M) :
    ∃ χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P, (∀ x, χ x = 0 ↔ x ∈ M) ∧
      ∀ (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c), χ ⟨subst w c, hB.hasBoundedCoeffs_subst hc⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum z c := by
  let _ : Field (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M) := Ideal.Quotient.field M
  have := hB.finite_quotient_of_fiberIdeal_le hz M hIM
  have : Algebra.IsIntegral P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M) := Algebra.IsIntegral.of_finite P _
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := P) (K := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M)
  let e := AlgEquiv.ofBijective (Algebra.ofId P (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ M)) hbij
  have hχ0 : ∀ x, (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ P M)) x = 0 ↔ x ∈ M := fun x => by
    change e.symm.toRingEquiv (Ideal.Quotient.mk M x) = 0 ↔ x ∈ M
    rw [RingEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ P M), hχ0, fun c hc => ?_⟩
  have h := (hχ0 _).2 (hIM (hB.subst_sub_algebraMap_mem_fiberIdeal hz hc))
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h
  exact h

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end FiberIdealQuotient

section PartialDivisionByVariable

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P]

open Classical in
noncomputable def partDivX (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun J => if ∀ m' < m, J m' = 0 then coeff (J + Finsupp.single m 1) x else 0

lemma coeff_partDivX (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) (J : Fin j →₀ ℕ) :
    coeff J (partDivX x m) = if ∀ m' < m, J m' = 0 then coeff (J + Finsupp.single m 1) x else 0 := by
  rfl

lemma eq_C_add_sum_X_mul_partDivX (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : x = C (constantCoeff x) + ∑ m, X m * partDivX x m := by
  classical
  ext K
  rw [map_add, coeff_C, map_sum]
  simp only [X_def, coeff_monomial_mul, one_mul, coeff_partDivX]
  by_cases hK : K = 0
  · subst hK
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply]
    symm
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    intro h
    have := h m
    simp at this
  · rw [if_neg hK, zero_add]
    have hne : K.support.Nonempty := Finsupp.support_nonempty_iff.2 hK
    set m0 := K.support.min' hne with hm0
    have hK0 : K m0 ≠ 0 := Finsupp.mem_support_iff.1 (K.support.min'_mem hne)
    have hlt : ∀ m' < m0, K m' = 0 := fun m' hm' => by
      by_contra h
      exact absurd (K.support.min'_le m' (Finsupp.mem_support_iff.2 h)) (not_le.2 hm')
    have hle : ∀ m, Finsupp.single m 1 ≤ K ↔ K m ≠ 0 := fun m => by
      rw [Finsupp.single_le_iff]; omega
    rw [Finset.sum_eq_single m0]
    · rw [if_pos ((hle m0).2 hK0), if_pos, tsub_add_cancel_of_le ((hle m0).2 hK0)]
      intro m' hm'
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hm').symm, hlt m' hm']; rfl
    · intro m _ hm
      split_ifs with h1 h2
      · exfalso
        rcases lt_or_gt_of_ne hm with h | h
        · have := hlt m h
          exact ((hle m).1 h1) this
        · have := h2 m0 h
          rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt h)] at this
          exact hK0 (by omega)
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ m0) h

lemma hasBoundedCoeffs_partDivX {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (partDivX x m) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (partDivX x m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm x := by
  have h : ∀ J, ‖coeff J (partDivX x m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm x := fun J => by
    rw [coeff_partDivX]; split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx _
    · rw [norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  exact ⟨⟨_, h⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) h⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end PartialDivisionByVariable

section RadicialAlgHom

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma norm_algHom_apply_le_supNorm (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : ‖χ x‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  by_contra hlt
  push Not at hlt
  have hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := x.2
  set lam := χ x with hlamdef
  have hlam : 0 < ‖lam‖ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans_lt hlt
  set y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) - C lam with hydef
  have hy0 : ‖constantCoeff y‖ = ‖lam‖ := by
    simp only [y, map_sub, constantCoeff_C]
    have h1 : ‖constantCoeff (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ < ‖lam‖ := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx 0).trans_lt hlt
    rw [← norm_neg lam]
    apply Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.norm_eq_of_sub_lt
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg]
    exact h1
  have hyN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm y := by
    refine ⟨fun h => by rw [h, norm_zero] at hy0; exact hlam.ne hy0, fun I => ?_⟩
    rw [hy0]
    simp only [y, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx I).trans hlt.le) ?_)
    rw [coeff_C]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact hlam.le
  obtain ⟨hinvB, hinv⟩ := hasBoundedCoeffs_inv_and_mul_inv_eq_one hyN
  have hyB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs y := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  have h1 : (⟨y, hyB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * ⟨y⁻¹, hinvB⟩ = 1 := Subtype.ext hinv
  have h2 := congrArg χ h1
  rw [map_mul, map_one] at h2
  have h3 : χ ⟨y, hyB⟩ = 0 := by
    have : (⟨y, hyB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = x - algebraMap P _ lam :=
      Subtype.ext (by simp [y, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C])
    rw [this, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [h3, zero_mul] at h2
  exact zero_ne_one h2

def IsRadicial (p : ℕ) (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c

variable {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma inOpenUnitPolydisc_algHom_X (hB : IsOrthonormalBasis w d bas) {p : ℕ} (hp : 0 < p) (hrad : IsRadicial p w) {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z)
    (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P)
    (hχ : ∀ (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c), χ ⟨subst w c, hB.hasBoundedCoeffs_subst hc⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum z c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ := by
  intro m
  obtain ⟨e, c0, hc0, hr⟩ := hrad
  obtain ⟨g, hg, hs⟩ := hr (X m) (Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.hasIntegralCoeffs_X m)
  have hgB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
  have hyB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w g) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) _) (hB.hasBoundedCoeffs_subst hgB)
  have h1 : ‖χ ⟨_, hyB⟩‖ ≤ c0 := (norm_algHom_apply_le_supNorm χ _).trans hs
  have h2 : χ ⟨_, hyB⟩ = (χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩) ^ (p ^ e) - Desingularization.NonarchimedeanAnalysis.evalTsum z g := by
    have : (⟨_, hyB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) =
        (⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) ^ (p ^ e) - ⟨subst w g, hB.hasBoundedCoeffs_subst hgB⟩ :=
      Subtype.ext (by simp)
    rw [this, map_sub, map_pow, hχ g hgB]
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne'
  have hg0 : ‖constantCoeff g‖ ≤ c0 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hyB 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, map_pow, constantCoeff_X, zero_pow hpe,
      hB.constantCoeff_subst, zero_sub, norm_neg] at this
    exact this.trans hs
  have hev : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ < 1 := by
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
    have := Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1.le hρ hz hgB zero_le_one
      (fun I _ => hg I)
    calc ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g‖ = ‖(Desingularization.NonarchimedeanAnalysis.evalTsum z g - constantCoeff g) + constantCoeff g‖ := by rw [sub_add_cancel]
      _ ≤ max ‖Desingularization.NonarchimedeanAnalysis.evalTsum z g - constantCoeff g‖ ‖constantCoeff g‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt (by linarith) (by linarith)
  have h4 : ‖χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩‖ ^ (p ^ e) < 1 := by
    rw [← norm_pow]
    have : (χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩) ^ (p ^ e) = χ ⟨_, hyB⟩ + Desingularization.NonarchimedeanAnalysis.evalTsum z g := by rw [h2, sub_add_cancel]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by linarith) hev)
  by_contra hge
  push Not at hge
  exact absurd h4 (not_lt.2 (one_le_pow₀ hge))

theorem algHom_apply_eq_evalTsum (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hχX : ∀ m, χ ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ = a m) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : χ x = Desingularization.NonarchimedeanAnalysis.evalTsum a x := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have key : ∀ (n : ℕ) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P), ‖χ x - Desingularization.NonarchimedeanAnalysis.evalTsum a x‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, mul_one]
      exact (norm_sub_le_max _ _).trans
        (max_le (norm_algHom_apply_le_supNorm χ x) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ x.2))
    | succ n ih =>
      intro x
      let gO : Fin j → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P := fun m => ⟨partDivX (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m, (hasBoundedCoeffs_partDivX x.2 m).1⟩
      have hx : x = algebraMap P _ (constantCoeff (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
          ∑ m, (⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) * gO m := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C,
          AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, gO]
        exact eq_C_add_sum_X_mul_partDivX _
      have hev : ∀ y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, Desingularization.NonarchimedeanAnalysis.evalTsum a (y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha y := fun _ => rfl
      have hXe : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩ = a m := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X a m
      have hD : χ x - Desingularization.NonarchimedeanAnalysis.evalTsum a x = ∑ m, a m * (χ (gO m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (gO m)) := by
        rw [hev]
        conv_lhs => rw [hx]
        simp only [map_add, map_sum, map_mul, AlgHom.commutes, hχX, hXe, hev]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hD]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (pow_nonneg hρ0 _)) fun m _ => ?_
      rw [norm_mul]
      calc ‖a m‖ * ‖χ (gO m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (gO m)‖ ≤ ρ * (Desingularization.NonarchimedeanAnalysis.supNorm (partDivX (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m) * ρ ^ n) :=
            mul_le_mul (hρ m) (ih _) (norm_nonneg _) hρ0
        _ ≤ ρ * (Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ ^ n) := by
            gcongr
            exact (hasBoundedCoeffs_partDivX x.2 m).2
        _ = Desingularization.NonarchimedeanAnalysis.supNorm (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ρ ^ (n + 1) := by ring
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hρ0 hρ1 fun N => key N x)

theorem exists_point_of_algHom_comp_subst (hB : IsOrthonormalBasis w d bas) {p : ℕ} (hp : 0 < p) (hrad : IsRadicial p w) {z : Fin j → P}
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) (χ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →ₐ[P] P)
    (hχ : ∀ (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c), χ ⟨subst w c, hB.hasBoundedCoeffs_subst hc⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum z c) :
    ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ (∀ x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P, χ x = Desingularization.NonarchimedeanAnalysis.evalTsum a x) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m := by
  have ha := inOpenUnitPolydisc_algHom_X hB hp hrad hz χ hχ
  refine ⟨_, ha, algHom_apply_eq_evalTsum χ ha (fun m => rfl), fun m => ?_⟩
  have hwB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := ⟨1, (hB.w0 m).1⟩
  rw [← algHom_apply_eq_evalTsum χ ha (fun m => rfl) ⟨w m, hwB⟩]
  have : (⟨w m, hwB⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) = ⟨subst w (X m), hB.hasBoundedCoeffs_subst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩ :=
    Subtype.ext (hB.subst_X m).symm
  rw [this, hχ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end RadicialAlgHom

section FiniteFibers

open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasis
variable (hB : IsOrthonormalBasis w d bas)
include hB

lemma evalTsum_subst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  rw [hB.subst_eq_comp]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB.isAdmissibleSubst hρ0) hρ0 hρ1 hρ hc

theorem exists_evalTsum_eq_of_isRadicial [IsAlgClosed P] {p : ℕ} (hp : 0 < p) (hrad : IsRadicial p w) {z : Fin j → P}
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal (fiberIdeal w z) (hB.fiberIdeal_ne_top hz)
  obtain ⟨χ, -, hχ⟩ := hB.exists_algHom_ker_eq_of_fiberIdeal_le hz M hIM
  obtain ⟨a, ha, -, hf⟩ := exists_point_of_algHom_comp_subst hB hp hrad hz χ hχ
  exact ⟨a, ha, hf⟩

lemma evalAlgHom_eq_zero_of_mem_fiberIdeal {z a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (haz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m) :
    ∀ x ∈ fiberIdeal w z, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha x = 0 := by
  intro x hx
  have hle : fiberIdeal w z ≤ RingHom.ker (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a ha) := by
    refine Ideal.span_le.2 fun y hy => ?_
    obtain ⟨c, hc, hyc, hcz⟩ := hy
    change Desingularization.NonarchimedeanAnalysis.evalTsum a (y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0
    rw [hyc, hB.evalTsum_subst ha hc]
    simp only [haz]
    exact hcz
  exact hle hx

theorem finite_setOf_evalTsum_eq {z : Fin j → P} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Finite := by
  have := hB.finite_quotient_of_fiberIdeal_le hz (fiberIdeal w z) le_rfl
  let F : {a // Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m} → (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ⧸ fiberIdeal w z →ₐ[P] P) :=
    fun a => Ideal.Quotient.liftₐ (fiberIdeal w z) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom a.1 a.2.1) (hB.evalAlgHom_eq_zero_of_mem_fiberIdeal a.2.1 a.2.2)
  have hF : Function.Injective F := by
    intro a a' h
    apply Subtype.ext
    funext m
    have h2 := congrArg (fun φ => φ (Ideal.Quotient.mk (fiberIdeal w z) ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩)) h
    simp only [F, Ideal.Quotient.liftₐ_apply] at h2
    change Desingularization.NonarchimedeanAnalysis.evalTsum a.1 (X m) = Desingularization.NonarchimedeanAnalysis.evalTsum a'.1 (X m) at h2
    rwa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X] at h2
  exact Set.finite_coe_iff.1 (Finite.of_injective F hF)

end IsOrthonormalBasis
end

end Desingularization.LogResolution.ArtinSchreierFlows.ConstantFiber

end FiniteFibers
