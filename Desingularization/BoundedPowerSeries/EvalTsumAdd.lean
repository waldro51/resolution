module

public import Desingularization.CompleteValuedFields.SupNormEvalTsum

@[expose] public section

section TranslateSubst

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {n : ℕ}

lemma coeff_C_add_X_pow (i : Fin n) (s : P) (k : ℕ) (J : Fin n →₀ ℕ) :
    coeff J ((C s + X i) ^ k : Polydisc.PolydiscSeries n P) =
      if J = Finsupp.single i (J i) then (k.choose (J i) : P) * s ^ (k - J i) else 0 := by
  classical
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ t ∈ Finset.range (k + 1),
      coeff J ((X i : Polydisc.PolydiscSeries n P) ^ t * C s ^ (k - t) * (k.choose t : Polydisc.PolydiscSeries n P))
      = if t = J i ∧ J = Finsupp.single i (J i) then (k.choose (J i) : P) * s ^ (k - J i) else 0 := by
    intro t _
    rw [← map_natCast (C (σ := Fin n) (R := P)), ← map_pow, coeff_mul_C, coeff_mul_C, coeff_X_pow]
    by_cases hk : J = Finsupp.single i t
    · have hJi : J i = t := by rw [hk]; simp
      rw [if_pos hk, if_pos ⟨hJi.symm, hJi ▸ hk⟩, hJi]; ring
    · rw [if_neg hk, if_neg (fun (h : t = J i ∧ J = Finsupp.single i (J i)) => hk (h.1 ▸ h.2))]; ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hJ : J = Finsupp.single i (J i)
  · simp only [hJ.symm, and_true]
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (J i)]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · simp [hJ]

lemma monomialSubst_translateSubst_eq_prod (a : Fin n → P) (I : Fin n →₀ ℕ) :
    monomialSubst (translateSubst a) I = ∏ m, (C (a m) + X m : Polydisc.PolydiscSeries n P) ^ (I m) := by
  rw [monomialSubst, Finsupp.prod_fintype _ _ (fun m => pow_zero _)]; rfl

lemma coeff_monomialSubst_translateSubst (a : Fin n → P) (I J : Fin n →₀ ℕ) :
    coeff J (monomialSubst (translateSubst a) I) = ∏ m, ((I m).choose (J m) : P) * a m ^ (I m - J m) := by
  classical
  rw [monomialSubst_translateSubst_eq_prod, coeff_prod]
  set l0 : Fin n →₀ (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm fun m => Finsupp.single m (J m)
    with hl0
  have hl0m : ∀ m, l0 m = Finsupp.single m (J m) := fun m => by simp [hl0]
  rw [Finset.sum_eq_single l0]
  · refine Finset.prod_congr rfl fun m _ => ?_
    rw [coeff_C_add_X_pow, hl0m, if_pos (by simp)]
    simp
  · intro l hl hne
    by_contra hprod
    have hall := Finset.prod_ne_zero_iff.1 hprod
    have hs : ∀ m, l m = Finsupp.single m (l m m) := fun m => by
      have h := hall m (Finset.mem_univ _)
      rw [coeff_C_add_X_pow] at h
      by_contra h'
      exact h (if_neg h')
    rw [Finset.mem_finsuppAntidiag] at hl
    apply hne
    ext m m'
    rw [hl0m]
    have hsum := congrArg (fun f : Fin n →₀ ℕ => f m) hl.1
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hsum
    have hsum' : ∑ c, l c m = l m m := by
      rw [Finset.sum_eq_single m]
      · intro c _ hc; rw [hs c, Finsupp.single_apply, if_neg hc]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsum'] at hsum
    rw [hs m, hsum]
  · intro h; exfalso; apply h
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    simp only [hl0m]
    exact Finsupp.univ_sum_single J

end

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end TranslateSubst

section EvalComposition

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E P : Type u} [NormedField E] [NormedField P] {n : ℕ}

lemma hasBoundedCoeffs_map (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : E →+* MvPowerSeries (Fin n) E)
    (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (y : E) : HasBoundedCoeffs (map ι (T y)) :=
  ⟨‖y‖, fun I => by rw [coeff_map, hι]; exact hle y I⟩

lemma supNorm_map_le (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : E →+* MvPowerSeries (Fin n) E)
    (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (y : E) : supNorm (map ι (T y)) ≤ ‖y‖ :=
  supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hι]; exact hle y I

variable [IsUltrametricDist P] [CompleteSpace P]

noncomputable def evalCompRingHom (ι : E →+* P) (T : E →+* MvPowerSeries (Fin n) E) {a : Fin n → P}
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ y, HasBoundedCoeffs (map ι (T y))) : E →+* P where
  toFun y := evalTsum a (map ι (T y))
  map_one' := by simp only [map_one]; exact evalTsum_one a
  map_mul' x y := by simp only [map_mul]; exact evalTsum_mul ha (hb x) (hb y)
  map_zero' := by simp only [map_zero]; exact evalTsum_zero a
  map_add' x y := by simp only [map_add]; exact evalTsum_add ha (hb x) (hb y)

lemma coeff_comp_translateSubst_map (ι : E →+* P) (T : E →+* MvPowerSeries (Fin n) E)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x))
    (a : Fin n → P) (x : E) (J : Fin n →₀ ℕ) :
    coeff J (Polydisc.comp (translateSubst a) (map ι (T x))) = evalTsum a (map ι (T (coeff J (T x)))) := by
  classical
  rw [coeff_comp, evalTsum_eq]
  simp_rw [coeff_monomialSubst_translateSubst, coeff_map, hiter]
  set f : (Fin n →₀ ℕ) → P :=
    fun I => ι (coeff I (T x)) * ∏ m, ((I m).choose (J m) : P) * a m ^ (I m - J m) with hf
  have hsupp : Function.support f ⊆ Set.range (fun K => J + K) := by
    intro I hI
    refine ⟨I - J, ?_⟩
    have hle' : J ≤ I := Finsupp.le_def.2 fun m => by
      by_contra h
      push Not at h
      apply hI
      simp only [hf]
      rw [Finset.prod_eq_zero (Finset.mem_univ m)
        (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]), mul_zero]
    exact add_tsub_cancel_of_le hle'
  rw [← (add_right_injective J).tsum_eq hsupp]
  refine tsum_congr fun K => ?_
  have e1 : ∀ m, ((J m + K m).choose (J m) : P) = ((J m + K m).choose (K m) : P) := fun m => by
    rw [Nat.choose_symm_add]
  simp only [hf, Finsupp.coe_add, Pi.add_apply, Nat.add_sub_cancel_left, map_mul, map_prod,
    map_natCast, e1, Finset.prod_mul_distrib]
  rw [monomialEval, Finsupp.prod_fintype _ _ (fun m => pow_zero _)]
  ring

end

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end EvalComposition

section EvalTsumAdd

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem evalTsum_map_evalTsum_eq_evalTsum_add {E P : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖)
    {n : ℕ} (T : E →+* MvPowerSeries (Fin n) E) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (hc : ∀ x, constantCoeff (T x) = x)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x))
    {a : Fin n → P} (ha : ∀ i, ‖a i‖ < 1) {w : Fin n → E} (hw : ∀ i, ‖w i‖ < 1) (x : E) :
    evalTsum a (map ι (T (evalTsum w (T x)))) =
      evalTsum (fun i => a i + evalTsum a (map ι (T (w i)))) (map ι (T x)) := by
  classical
  have hb := hasBoundedCoeffs_map ι hι T hle
  set σa := evalCompRingHom ι T ha hb with hσ
  have hσn : ∀ y, ‖σa y‖ ≤ ‖y‖ := fun y =>
    (norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hb y)).trans (supNorm_map_le ι hι T hle y)
  have hcont : Continuous σa :=
    AddMonoidHomClass.continuous_of_bound σa 1 (fun y => by rw [one_mul]; exact hσn y)
  set b : Fin n → P := fun i => evalTsum a (map ι (T (w i))) with hbdef
  have hbD : Polydisc.InOpenUnitPolydisc b := fun i => (hσn (w i)).trans_lt (hw i)
  have hTx : HasBoundedCoeffs (T x) := ⟨‖x‖, hle x⟩
  rw [← evalTsum_comp_translateSubst (fun i => ha i) hbD (hb x)]
  show σa (evalTsum w (T x)) = _
  rw [evalTsum_eq w (T x), (summable_coeff_mul_monomialEval hw hTx).map_tsum σa hcont, evalTsum_eq b]
  refine tsum_congr fun J => ?_
  rw [map_mul, coeff_comp_translateSubst_map ι T hiter a x J]
  congr 1
  simp only [monomialEval, Finsupp.prod, map_prod, map_pow]
  rfl

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end EvalTsumAdd
