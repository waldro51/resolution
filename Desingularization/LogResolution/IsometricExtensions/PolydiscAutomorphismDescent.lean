module

public import Desingularization.LogResolution.IsometricExtensions.SeriesBaseChange

@[expose] public section

section OrderOfDifference

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]

lemma hasOrderAtLeast_sub {n : ℕ} {g h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (hg : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n g) (hh : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n h) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast n (g - h) :=
  fun J hJ => by rw [map_sub, hg J hJ, hh J hJ, sub_zero]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (h0 : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]

lemma hasOrderAtLeast_mul_sub_mul {N k l : ℕ} {A A' B B' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K}
    (hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k A) (hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast k A') (hAd : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + k) (A - A'))
    (hB : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast l B) (hB' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast l B') (hBd : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + l) (B - B')) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (k + l) (A * B) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (k + l) (A' * B') ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + (k + l)) (A * B - A' * B') := by
  refine ⟨hA.mul hB, hA'.mul hB', ?_⟩
  have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [e]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add ?_ ?_
  · have := hAd.mul hB
    rwa [show N + k + l = N + (k + l) by omega] at this
  · have := hA'.mul hBd
    rwa [show k + (N + l) = N + (k + l) by omega] at this

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (a : Fin j) (b : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single a b) = τ a ^ b := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

variable {N : ℕ} {ε ε' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K}

lemma hasOrderAtLeast_pow_sub_pow (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) (a : Fin j) (b : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast b (ε a ^ b) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast b (ε' a ^ b) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + b) (ε a ^ b - ε' a ^ b) := by
  induction b with
  | zero => exact ⟨by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, fun J _ => by simp⟩
  | succ b ih =>
    simp only [pow_succ]
    exact hasOrderAtLeast_mul_sub_mul ih.1 ih.2.1 ih.2.2 (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0 a)) (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0' a)) (hd a)

lemma hasOrderAtLeast_monomialSubst_sub (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast I.degree (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I) ∧ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast I.degree (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε' I) ∧
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + I.degree) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε' I) := by
  induction I using Finsupp.induction_linear with
  | zero =>
    simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, map_zero, sub_self]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one, fun J _ => by simp⟩
  | add f g hf hg =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, map_add]
    exact hasOrderAtLeast_mul_sub_mul hf.1 hf.2.1 hf.2.2 hg.1 hg.2.1 hg.2.2
  | single a b =>
    rw [monomialSubst_single, monomialSubst_single, Finsupp.degree_single]
    exact hasOrderAtLeast_pow_sub_pow h0 h0' hd a b

lemma coeff_comp_eq_sum_degree_le (h0 : ∀ m, constantCoeff (ε m) = 0) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (J : Fin j →₀ ℕ) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε H) = ∑ I ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset,
      coeff I H * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  apply tsum_eq_sum
  intro I hI
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I J hI, mul_zero]

lemma exists_eq_single_of_degree_eq_one {I : Fin j →₀ ℕ} (h : I.degree = 1) : ∃ b, I = Finsupp.single b 1 := by
  have hI : I ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨b, hb⟩ := Finsupp.ne_iff.1 hI
  have hb1 : I b ≤ 1 := h ▸ Finsupp.le_degree b I
  have hb' : I b = 1 := by
    simp at hb
    omega
  refine ⟨b, ?_⟩
  have hle : Finsupp.single b 1 ≤ I := by
    intro c
    by_cases hc : c = b
    · subst hc
      simp [hb']
    · simp [Finsupp.single_apply, Ne.symm hc]
  obtain ⟨r, rfl⟩ := le_iff_exists_add.1 hle
  have : r.degree = 0 := by
    rw [map_add, Finsupp.degree_single] at h
    omega
  rw [Finsupp.degree_eq_zero_iff] at this
  rw [this, add_zero]

end
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end OrderOfDifference

section InjectivityOfComp

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {N : ℕ} {ε ε' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K}

lemma coeff_comp_sub_coeff_comp_of_degree_eq_succ (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (J : Fin j →₀ ℕ) (hJ : J.degree = N + 1) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε H) - coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε' H) =
      ∑ b, coeff (Finsupp.single b 1) H * coeff J (ε b - ε' b) := by
  rw [coeff_comp_eq_sum_degree_le h0, coeff_comp_eq_sum_degree_le h0', ← Finset.sum_sub_distrib]
  set T := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset
  have hterm : ∀ I ∈ T, coeff I H * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε I) - coeff I H * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ε' I) =
      ∑ b, if Finsupp.single b 1 = I then coeff I H * coeff J (ε b - ε' b) else 0 := by
    intro I _
    by_cases h1 : I.degree = 1
    · obtain ⟨b0, rfl⟩ := exists_eq_single_of_degree_eq_one h1
      rw [Finset.sum_eq_single b0]
      · rw [if_pos rfl, monomialSubst_single, monomialSubst_single, pow_one, pow_one, map_sub, mul_sub]
      · intro b _ hb
        rw [if_neg]
        intro he
        exact hb (Finsupp.single_left_injective one_ne_zero he)
      · intro h; exact absurd (Finset.mem_univ b0) h
    · rw [Finset.sum_eq_zero]
      · rw [← mul_sub, ← map_sub]
        by_cases h2 : I.degree = 0
        · rw [Finsupp.degree_eq_zero_iff] at h2
          rw [h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, sub_self, map_zero, mul_zero]
        · rw [(hasOrderAtLeast_monomialSubst_sub h0 h0' hd I).2.2 J (by omega), mul_zero]
      · intro b _
        rw [if_neg]
        rintro rfl
        exact h1 (Finsupp.degree_single b 1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq, if_pos]
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finsupp.degree_single, hJ]
  omega

lemma eq_of_forall_hasOrderAtLeast_sub (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (h : ∀ N, ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m)) : ε = ε' := by
  funext m; ext J
  have := h J.degree m J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

theorem eq_of_comp_eq_of_det_linearCoeff_ne_zero (h0 : ∀ m, constantCoeff (ε m) = 0) (h0' : ∀ m, constantCoeff (ε' m) = 0)
    (H : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K)
    (hL : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H x)).det ≠ 0)
    (he : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (H x) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε' (H x)) : ε = ε' := by
  refine eq_of_forall_hasOrderAtLeast_sub h0 h0' fun N => ?_
  induction N with
  | zero => exact fun m => hasOrderAtLeast_sub (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0 m)) (hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0' m))
  | succ N ih =>
    intro m J hJ
    by_cases hJ' : J.degree < N + 1
    · exact ih m J hJ'
    have hJe : J.degree = N + 1 := by omega
    have hv : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H x)).mulVec
        (fun b => coeff J (ε b - ε' b)) = 0 := by
      funext x
      have := coeff_comp_sub_coeff_comp_of_degree_eq_succ h0 h0' ih (H x) J hJe
      rw [he x, sub_self] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact this.symm
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hL hv) m

end
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end InjectivityOfComp

section CoeffsInRangeSubring

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {P : Type u} [NormedField P] (i : P →+* K)

def coeffsInRangeSubring : Subring (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) where
  carrier := {f | ∀ I, coeff I f ∈ i.range}
  zero_mem' := fun I => by rw [map_zero]; exact zero_mem _
  one_mem' := fun I => by
    rw [coeff_one]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := fun ha hb I => by rw [map_add]; exact add_mem (ha I) (hb I)
  neg_mem' := fun ha I => by rw [map_neg]; exact neg_mem (ha I)
  mul_mem' := fun ha hb I => by
    rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (ha _) (hb _)

lemma monomialSubst_mem_coeffsInRangeSubring {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (h : ∀ m, τ m ∈ coeffsInRangeSubring i) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I ∈ coeffsInRangeSubring i := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod]
  exact prod_mem fun m _ => pow_mem (h m) _

noncomputable def truncDegreeLe (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K := fun I => if I.degree ≤ N then coeff I f else 0

lemma coeff_truncDegreeLe (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (I : Fin j →₀ ℕ) :
    coeff I (truncDegreeLe N f) = if I.degree ≤ N then coeff I f else 0 := rfl

theorem coeff_mem_range_of_coeff_comp_map_mem_range {ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K} (h0 : ∀ m, constantCoeff (ε m) = 0) (H0 : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hL : (Matrix.of fun x b => coeff (Finsupp.single b 1) (H0 x)).det ≠ 0)
    (he : ∀ x J, coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (map i (H0 x))) ∈ i.range) : ∀ m J, coeff J (ε m) ∈ i.range := by
  have key : ∀ N m J, J.degree ≤ N → coeff J (ε m) ∈ i.range := by
    intro N
    induction N with
    | zero =>
      intro m J hJ
      rw [Nat.le_zero, Finsupp.degree_eq_zero_iff] at hJ
      rw [hJ, coeff_zero_eq_constantCoeff_apply, h0]; exact zero_mem _
    | succ N ih =>
      intro m J hJ
      by_cases hJ' : J.degree ≤ N
      · exact ih m J hJ'
      have hJe : J.degree = N + 1 := by omega
      set ε' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K := fun m => truncDegreeLe N (ε m) with hε'
      have h0' : ∀ m, constantCoeff (ε' m) = 0 := fun m => by
        rw [← coeff_zero_eq_constantCoeff_apply, hε', coeff_truncDegreeLe, if_pos (by simp),
          coeff_zero_eq_constantCoeff_apply, h0]
      have hd : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (N + 1) (ε m - ε' m) := fun m J hJ => by
        rw [map_sub, hε', coeff_truncDegreeLe, if_pos (by omega), sub_self]
      have hrng : ∀ m, ε' m ∈ coeffsInRangeSubring i := fun m I => by
        rw [hε', coeff_truncDegreeLe]; split_ifs with h
        · exact ih m I h
        · exact zero_mem _
      have hw : ∀ x, ∃ w, i w = ∑ b, i (coeff (Finsupp.single b 1) (H0 x)) * coeff J (ε b) := by
        intro x
        have := coeff_comp_sub_coeff_comp_of_degree_eq_succ h0 h0' hd (map i (H0 x)) J hJe
        have hz : ∀ b, coeff J (ε b - ε' b) = coeff J (ε b) := fun b => by
          rw [map_sub, hε', coeff_truncDegreeLe, if_neg hJ', sub_zero]
        simp only [hz, coeff_map] at this
        rw [← this]
        refine sub_mem (he x J) ?_
        rw [coeff_comp_eq_sum_degree_le h0']
        refine sum_mem fun I _ => mul_mem ?_ (monomialSubst_mem_coeffsInRangeSubring i hrng I J)
        rw [coeff_map]; exact RingHom.mem_range_self _ _
      choose w hw using hw
      set L0 : Matrix (Fin j) (Fin j) P := Matrix.of fun x b => coeff (Finsupp.single b 1) (H0 x)
      set c0 := L0⁻¹.mulVec w
      have hc0 : L0.mulVec c0 = w := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL),
          Matrix.one_mulVec]
      have hv : (L0.map i).mulVec (fun b => coeff J (ε b)) = fun x => i (w x) := by
        funext x
        rw [hw x]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, L0, Matrix.of_apply]
      have hv' : (L0.map i).mulVec (fun b => i (c0 b)) = fun x => i (w x) := by
        funext x
        rw [← hc0, RingHom.map_mulVec]
        rfl
      have hdet : (L0.map i).det ≠ 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (map_ne_zero i).2 hL
      have h00 : (L0.map i).mulVec ((fun b => coeff J (ε b)) - fun b => i (c0 b)) = 0 := by
        rw [Matrix.mulVec_sub, hv, hv', sub_self]
      have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h00) m
      rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      rw [this]; exact RingHom.mem_range_self _ _
  exact fun m J => key J.degree m J le_rfl

end
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end CoeffsInRangeSubring

section CompTranslateSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma comp_map_eq_map_comp {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) = map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  ext J
  have hmono : ∀ I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (τ m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
    intro I; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).hasSum).map i.toAddMonoidHom hc
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine Eq.trans ?_ h.tsum_eq
  congr 1; funext I
  simp [coeff_map, hmono]

lemma formalPartialDeriv_translateSubst (a : Fin j → P) (b a' : Fin j) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a a') = if a' = b then 1 else 0 := by
  have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a a' = ((MvPolynomial.C (a a') + MvPolynomial.X a' : MvPolynomial (Fin j) P) :
      Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_coe, map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_X]
  by_cases h : a' = b
  · subst h; simp
  · rw [if_neg h, Pi.single_apply, if_neg h]; simp

lemma monomialEval_zero_of_ne_zero_of_ultrametric (I : Fin j →₀ ℕ) (hI : I ≠ 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by simpa using hm)) (by simp; omega)

lemma evalTsum_zero_eq_constantCoeff_of_ultrametric (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0 (fun I hI => by rw [monomialEval_zero_of_ne_zero_of_ultrametric I hI, mul_zero]), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma constantCoeff_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) g) = Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  rw [← evalTsum_zero_eq_constantCoeff_of_ultrametric, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha (fun m => by simp) hg]
  simp

lemma coeff_single_one_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (b : Fin j) :
    coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have h1 : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, coeff (Finsupp.single b 1) g = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b g) := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp
  rw [h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρ) hρ0 hρ1 hf b, Finset.sum_eq_single b]
  · rw [formalPartialDeriv_translateSubst, if_pos rfl, mul_one, constantCoeff_comp_translateSubst ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hf b)]
  · intro a' _ h; rw [formalPartialDeriv_translateSubst, if_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma det_linearCoeff_comp_translateSubst_ne_zero {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) :
    (Matrix.of fun x b => coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x))).det ≠ 0 := by
  have : (Matrix.of fun x b => coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x))) =
      Matrix.of fun x b => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β x)) := by
    ext x b; simp only [Matrix.of_apply]; exact coeff_single_one_comp_translateSubst ha (hb x) b
  rw [this, ← evalTsum_jacobian β hb ha, ← norm_ne_zero_iff, norm_evalTsum_of_hasConstantNorm hj ha, norm_ne_zero_iff]
  exact hj.1

lemma comp_eq_comp_translateSubst_constantCoeff {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ m - C (constantCoeff (δ m)))
      (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) f) := by
  obtain ⟨ρ, hρ0, hρ1, hadm⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  set a : Fin j → P := fun m => constantCoeff (δ m)
  have hε : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun m => δ m - C (a m)) := fun m => ⟨fun I => by
      rw [map_sub, coeff_C]; split_ifs with h
      · rw [h, coeff_zero_eq_constantCoeff_apply, sub_self, norm_zero]; exact zero_le_one
      · rw [sub_zero]; exact (hadm m).1 I, by simp [a, hρ0]⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hε (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le fun m => (hadm m).2) hρ0 hρ1 hf]
  congr 1; funext m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hε hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]
  ring

end
end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end CompTranslateSubst

section PolydiscAutomorphismDescent

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.DeckSetTranslation
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem isPolydiscAutomorphism_eq_of_comp_eq_of_constantCoeff_eq {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hf : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β x) = β x) (hf' : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β x) = β x)
    (h0 : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) : δ = δ' := by
  have ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => constantCoeff (δ m) := fun m => (hδ.1 m).2
  have hε0 : ∀ m, constantCoeff (δ m - C (constantCoeff (δ m))) = 0 := fun m => by simp
  have hε0' : ∀ m, constantCoeff (δ' m - C (constantCoeff (δ m))) = 0 := fun m => by
    simp [h0 m]
  have he : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ m - C (constantCoeff (δ m)))
      (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ' m - C (constantCoeff (δ m)))
      (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x)) := by
    intro x
    have e2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β x) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => δ' m - C (constantCoeff (δ m)))
        (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x)) := by
      rw [comp_eq_comp_translateSubst_constantCoeff hδ' (hb x)]; simp only [h0]
    rw [← comp_eq_comp_translateSubst_constantCoeff hδ (hb x), ← e2, hf x, hf' x]
  have hu := eq_of_comp_eq_of_det_linearCoeff_ne_zero hε0 hε0' (fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (δ m)) (β x))
    (det_linearCoeff_comp_translateSubst_ne_zero ha hb hj) he
  funext m
  have := congrFun hu m
  simpa only [sub_left_inj] using this

theorem exists_map_eq_of_isPolydiscAutomorphism_comp_map_eq {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (γ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hγ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism γ) (hfix : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (map i (β x)) = map i (β x))
    (a : Fin j → P) (ha : ∀ m, constantCoeff (γ m) = i (a m)) :
    ∃ δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, ∀ m, map i (δ m) = γ m := by
  have haD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := fun m => by rw [← hi, ← ha m]; exact (hγ.1 m).2
  have hε0 : ∀ m, constantCoeff (γ m - C (constantCoeff (γ m))) = 0 := fun m => by simp
  have hH : ∀ x, map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x)) =
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun m => constantCoeff (γ m)) (map i (β x)) := by
    intro x
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le haD
    rw [← comp_map_eq_map_comp i hi (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρ) hρ0 hρ1 (hb x)]
    congr 1; funext m
    simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, ha]
  have he : ∀ x J, coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => γ m - C (constantCoeff (γ m)))
      (map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x)))) ∈ i.range := by
    intro x J
    rw [hH x, ← comp_eq_comp_translateSubst_constantCoeff hγ (hasBoundedCoeffs_map i hi (hb x)), hfix x, coeff_map]
    exact RingHom.mem_range_self _ _
  have hd := coeff_mem_range_of_coeff_comp_map_mem_range i hε0 (fun x => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (β x)) (det_linearCoeff_comp_translateSubst_ne_zero haD hb hj) he
  have hγr : ∀ m J, coeff J (γ m) ∈ i.range := fun m J => by
    have hc : coeff J (C (constantCoeff (γ m)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) ∈ i.range := by
      rw [coeff_C]; split_ifs
      · rw [ha m]; exact RingHom.mem_range_self _ _
      · exact zero_mem _
    have := add_mem (hd m J) hc
    rwa [← map_add, sub_add_cancel] at this
  choose c hc using hγr
  exact ⟨fun m => (fun J => c m J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), fun m => by ext J; exact hc m J⟩

end Desingularization.LogResolution.FiberSystems.DeckSetTranslation

end PolydiscAutomorphismDescent
