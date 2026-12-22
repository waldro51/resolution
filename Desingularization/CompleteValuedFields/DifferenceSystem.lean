module

public import Desingularization.CompleteValuedFields.MonomialEvalDigits
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Desingularization.CompleteValuedFields.EvalTsum
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section NormSpectralValue

section MonomialEvalNorm

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP E p]
  {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_monomialEval_le_one {u : Fin j → H} (hu : ∀ m, ‖u m‖ ≤ 1) {q : ℕ} (K : Fin j → Fin q) :
    ‖monomialEval u K‖ ≤ 1 := by
  unfold monomialEval
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun m _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu m)

lemma map_monomialEval (S : E →+* H) (u : Fin j → E) {q : ℕ} (K : Fin j → Fin q) :
    S (monomialEval u K) = monomialEval (fun m => S (u m)) K := by
  simp [monomialEval, map_prod]

lemma norm_sub_le_pow_pow_mul_norm {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (S T : E →+* H) (hS : ∀ x, ‖S x‖ ≤ ‖x‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ x, ‖S x - T x‖ ≤ d * ‖x‖) (hST : ∀ m, S (u m) = T (u m))
    (N : ℕ) (x : E) : ‖S x - T x‖ ≤ d ^ p ^ N * ‖x‖ := by
  have : CharP H p := charP_of_injective_ringHom S.injective p
  obtain ⟨b, hb, hbn⟩ := exists_eq_sum_monomialEval_mul_pow_pow hu N x
  have hSu : ∀ m, ‖S (u m)‖ ≤ 1 := fun m =>
    (hS _).trans ((hu.2 (fun _ => 0) (fun _ => 0)).2 m)
  have key : S x - T x =
      ∑ K, (S (monomialEval u K * b K ^ p ^ N) - T (monomialEval u K * b K ^ p ^ N)) := by
    conv_lhs => rw [hb]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  rw [key]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, map_monomialEval, map_monomialEval,
    show (fun m => T (u m)) = fun m => S (u m) from funext fun m => (hST m).symm,
    ← mul_sub, ← sub_pow_char_pow, norm_mul, norm_pow]
  have h1 := norm_monomialEval_le_one hSu K
  have h2 : ‖S (b K) - T (b K)‖ ^ p ^ N ≤ d ^ p ^ N * ‖x‖ := by
    calc ‖S (b K) - T (b K)‖ ^ p ^ N ≤ (d * ‖b K‖) ^ p ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) (hd _) _
      _ = d ^ p ^ N * ‖b K‖ ^ p ^ N := mul_pow _ _ _
      _ ≤ d ^ p ^ N * ‖x‖ := mul_le_mul_of_nonneg_left (hbn K) (by positivity)
  calc ‖monomialEval (fun m => S (u m)) K‖ * ‖S (b K) - T (b K)‖ ^ p ^ N
      ≤ 1 * (d ^ p ^ N * ‖x‖) := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = _ := one_mul _

lemma eq_of_norm_sub_le_of_eq_on_basis {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (S T : E →+* H) (hS : ∀ x, ‖S x‖ ≤ ‖x‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hd : ∀ x, ‖S x - T x‖ ≤ d * ‖x‖)
    (hST : ∀ m, S (u m) = T (u m)) : S = T := by
  ext x
  have hlim : Filter.Tendsto (fun N : ℕ => d ^ N * ‖x‖) Filter.atTop (nhds (0 * ‖x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const _
  rw [zero_mul] at hlim
  have hle : ∀ N : ℕ, ‖S x - T x‖ ≤ d ^ N * ‖x‖ := fun N => by
    refine (norm_sub_le_pow_pow_mul_norm hu S T hS hd0 hd hST N x).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_pow_of_le_one hd0 hd1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have : ‖S x - T x‖ ≤ 0 := ge_of_tendsto' hlim hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma mem_of_isClosed_of_norm_sub_le {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (S T : E →+* H) (hS : ∀ x, ‖S x‖ ≤ ‖x‖)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hd : ∀ x, ‖S x - T x‖ ≤ d * ‖x‖)
    (L : Subfield H) (hL : IsClosed (L : Set H)) (hT : ∀ x, T x ∈ L) (hSu : ∀ m, S (u m) ∈ L)
    (x : E) : S x ∈ L := by
  have : CharP H p := charP_of_injective_ringHom S.injective p
  have hSu1 : ∀ m, ‖S (u m)‖ ≤ 1 := fun m =>
    (hS _).trans ((hu.2 (fun _ => 0) (fun _ => 0)).2 m)
  have happ : ∀ N : ℕ, ∃ y ∈ L, ‖S x - y‖ ≤ d ^ N * ‖x‖ := by
    intro N
    obtain ⟨b, hb, hbn⟩ := exists_eq_sum_monomialEval_mul_pow_pow hu N x
    refine ⟨∑ K, monomialEval (fun m => S (u m)) K * T (b K) ^ p ^ N, ?_, ?_⟩
    · refine L.sum_mem fun K _ => L.mul_mem ?_ (L.pow_mem (hT _) _)
      unfold monomialEval
      exact L.prod_mem fun m _ => L.pow_mem (hSu m) _
    · have key : S x - ∑ K, monomialEval (fun m => S (u m)) K * T (b K) ^ p ^ N =
          ∑ K, monomialEval (fun m => S (u m)) K * (S (b K) - T (b K)) ^ p ^ N := by
        conv_lhs => rw [hb]
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [map_mul, map_pow, map_monomialEval, sub_pow_char_pow, mul_sub]
      rw [key]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
      rw [norm_mul, norm_pow]
      have h2 : ‖S (b K) - T (b K)‖ ^ p ^ N ≤ d ^ N * ‖x‖ := by
        calc ‖S (b K) - T (b K)‖ ^ p ^ N ≤ (d * ‖b K‖) ^ p ^ N :=
              pow_le_pow_left₀ (norm_nonneg _) (hd _) _
          _ = d ^ p ^ N * ‖b K‖ ^ p ^ N := mul_pow _ _ _
          _ ≤ d ^ p ^ N * ‖x‖ := mul_le_mul_of_nonneg_left (hbn K) (by positivity)
          _ ≤ d ^ N * ‖x‖ := mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hd0 hd1.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
              (norm_nonneg _)
      calc _ ≤ 1 * (d ^ N * ‖x‖) :=
            mul_le_mul (norm_monomialEval_le_one hSu1 K) h2 (by positivity) zero_le_one
        _ = _ := one_mul _
  show S x ∈ (L : Set H)
  rw [← hL.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hlim : Filter.Tendsto (fun N : ℕ => d ^ N * ‖x‖) Filter.atTop (nhds (0 * ‖x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const _
  rw [zero_mul] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hy, hyx⟩ := happ N
  exact ⟨y, hy, by rw [dist_eq_norm]; exact hyx.trans_lt hN⟩

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end MonomialEvalNorm

section NormSpectralValue

open scoped NNReal IntermediateField

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

lemma norm_eq_spectralValue_minpoly {K H : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField H] [Algebra K H] (hK : ∀ c : K, ‖algebraMap K H c‖ = ‖c‖) (y : H)
    (hy : IsIntegral K y) : ‖y‖ = spectralValue (minpoly K y) := by
  haveI := IntermediateField.isAlgebraic_adjoin_simple hy
  let f : AbsoluteValue K⟮y⟯ ℝ :=
    { toFun := fun z => ‖(z : H)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : H) b }
  have h := spectralNorm_unique_field_norm_ext (K := K) (L := K⟮y⟯) (f := f)
    (fun c => by simpa [f] using hK c) ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  simpa [f, spectralNorm, IntermediateField.minpoly_eq] using h

lemma norm_eq_of_minpoly_eq {K H₁ H₂ : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedField H₁] [Algebra K H₁] [NormedField H₂] [Algebra K H₂]
    (h₁ : ∀ c : K, ‖algebraMap K H₁ c‖ = ‖c‖) (h₂ : ∀ c : K, ‖algebraMap K H₂ c‖ = ‖c‖)
    (y₁ : H₁) (y₂ : H₂) (hy : IsIntegral K y₁) (hm : minpoly K y₂ = minpoly K y₁) :
    ‖y₂‖ = ‖y₁‖ := by
  have hy2 : IsIntegral K y₂ := by
    by_contra h
    have h0 := minpoly.eq_zero h
    rw [hm] at h0
    exact minpoly.ne_zero hy h0
  rw [norm_eq_spectralValue_minpoly h₁ y₁ hy, norm_eq_spectralValue_minpoly h₂ y₂ hy2, hm]

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end NormSpectralValue

end NormSpectralValue

section DerivationOver

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {A M : Type u} [CommRing A] [CommRing M] (φ : A →+* M) (δ : A → M)

structure IsDerivationOver : Prop where
  add : ∀ x y, δ (x + y) = δ x + δ y
  mul : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x

variable {φ δ}

lemma IsDerivationOver.map_zero (h : IsDerivationOver φ δ) : δ 0 = 0 := by
  have := h.add 0 0; simp at this; exact this

lemma IsDerivationOver.map_one (h : IsDerivationOver φ δ) : δ 1 = 0 := by
  have := h.mul 1 1; simp at this; exact this

lemma IsDerivationOver.map_pow (h : IsDerivationOver φ δ) (y : A) (n : ℕ) : δ (y ^ n) = (n : M) * φ y ^ (n - 1) * δ y := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h.mul, ih]
    rcases n with _ | n
    · simp
    · simp only [_root_.map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

lemma IsDerivationOver.map_pow_char (h : IsDerivationOver φ δ) (p : ℕ) [CharP M p] (y : A) : δ (y ^ p) = 0 := by
  rw [h.map_pow]; simp

lemma IsDerivationOver.map_sum (h : IsDerivationOver φ δ) {ι : Type*} (s : Finset ι) (f : ι → A) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

lemma IsDerivationOver.map_prod_eq_zero (h : IsDerivationOver φ δ) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, δ (f i) = 0) : δ (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.mul, hf a (Finset.mem_insert_self a s),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    simp

lemma IsDerivationOver.eq_zero_of_isOrthonormalPBasis {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP M p]
    {φ : E →+* M} {δ : E → M} (h : IsDerivationOver φ δ) {u : Fin j → E} (hu : IsOrthonormalPBasis p u)
    (h0 : ∀ m, δ (u m) = 0) (x : E) : δ x = 0 := by
  obtain ⟨a, ha⟩ := hu.1 x
  rw [ha, h.map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [h.mul, h.map_pow_char p, h.map_prod_eq_zero _ _ fun m _ => by rw [h.map_pow, h0]; simp]
  simp

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end DerivationOver

section TaylorPointHom

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP E p]
  (tay : E →+* MvPowerSeries (Fin j) E)

noncomputable def firstHasseDeriv (m : Fin j) (x : E) : E := constantCoeff (pderiv (R := E) m (tay x))

lemma firstHasseDeriv_add (m : Fin j) (x y : E) : firstHasseDeriv tay m (x + y) = firstHasseDeriv tay m x + firstHasseDeriv tay m y := by simp [firstHasseDeriv]

variable {tay} (htc : ∀ x, constantCoeff (tay x) = x) {u : Fin j → E}
  (htu : ∀ m, tay (u m) = C (u m) + X m)
include htc htu

lemma isDerivationOver_firstHasseDeriv (m : Fin j) : IsDerivationOver (RingHom.id E) (firstHasseDeriv tay m) where
  add x y := by simp [firstHasseDeriv]
  mul x y := by simp [firstHasseDeriv, Derivation.leibniz, htc]

lemma pderiv_taylor_eq_taylor_firstHasseDeriv (hu : IsOrthonormalPBasis p u) (m : Fin j) (x : E) :
    pderiv (R := E) m (tay x) = tay (firstHasseDeriv tay m x) := by
  have : CharP (MvPowerSeries (Fin j) E) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin j) (R := E)) p
  set δ : E → MvPowerSeries (Fin j) E := fun x => pderiv (R := E) m (tay x) - tay (firstHasseDeriv tay m x)
  have hδ : IsDerivationOver tay δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [δ, map_add, firstHasseDeriv_add]; abel
    · simp only [δ, map_mul, Derivation.leibniz, smul_eq_mul, (isDerivationOver_firstHasseDeriv htc htu m).mul,
        RingHom.id_apply, map_add]; ring
  have h0 : ∀ m', δ (u m') = 0 := by
    classical
    intro m'
    simp only [δ, firstHasseDeriv, htu, map_add, pderiv_C, zero_add]
    by_cases h : m' = m
    · subst h; simp
    · simp [pderiv_X_of_ne h]
  have := hδ.eq_zero_of_isOrthonormalPBasis hu h0 x
  exact sub_eq_zero.mp this

end

lemma norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {j : ℕ}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {tay : E →+* MvPowerSeries (Fin j) E} (htle : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  {S : E →+* H} (hS : ∀ x, ‖S x‖ = ‖x‖)
include htle hS

lemma hasBoundedCoeffs_map (x : E) : HasBoundedCoeffs (map S (tay x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hS]; exact htle x I⟩

noncomputable def taylorPointHom {a : Fin j → H} (ha : ∀ m, ‖a m‖ < 1) : E →+* H where
  toFun x := evalTsum a (map S (tay x))
  map_one' := by simp [PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    simp only [map_mul]; exact PolydiscSeriesComposition.evalTsum_mul ha (hasBoundedCoeffs_map htle hS x) (hasBoundedCoeffs_map htle hS y)
  map_zero' := by simp [PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    simp only [map_add]; exact PolydiscSeriesComposition.evalTsum_add ha (hasBoundedCoeffs_map htle hS x) (hasBoundedCoeffs_map htle hS y)

variable {a : Fin j → H} (ha : ∀ m, ‖a m‖ < 1)

lemma taylorPointHom_apply (x : E) : taylorPointHom htle hS ha x = evalTsum a (map S (tay x)) := rfl

lemma taylorPointHom_apply_of_taylor_eq {u : Fin j → E} (htu : ∀ m, tay (u m) = C (u m) + X m) (m : Fin j) :
    taylorPointHom htle hS ha (u m) = S (u m) + a m := by
  rw [taylorPointHom_apply, htu, map_add, map_C, map_X,
    PolydiscSeriesComposition.evalTsum_add ha (PolydiscSeriesComposition.hasBoundedCoeffs_C _) (PolydiscSeriesComposition.hasBoundedCoeffs_X _), PolydiscSeriesComposition.evalTsum_C, PolydiscSeriesComposition.evalTsum_X]

lemma norm_taylorPointHom_le (x : E) : ‖taylorPointHom htle hS ha x‖ ≤ ‖x‖ :=
  (PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hasBoundedCoeffs_map htle hS x)).trans
    (PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hS]; exact htle x I)

lemma norm_taylorPointHom_sub_le (htc : ∀ x, constantCoeff (tay x) = x) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : E) : ‖taylorPointHom htle hS ha x - S x‖ ≤ ρ * ‖x‖ := by
  classical
  rw [taylorPointHom_apply, ← PolydiscSeriesComposition.evalTsum_C a (S x),
    ← PolydiscSeriesComposition.evalTsum_sub ha (hasBoundedCoeffs_map htle hS x) (PolydiscSeriesComposition.hasBoundedCoeffs_C _), PolydiscSeriesComposition.evalTsum_eq]
  refine PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simp [coeff_zero_eq_constantCoeff_apply, htc]; positivity
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, coeff_map, norm_mul, hS]
    have hdeg : I.degree ≠ 0 := by
      intro h; exact hI ((Finsupp.degree_eq_zero_iff I).mp h)
    calc ‖coeff I (tay x)‖ * ‖PolydiscSeriesComposition.monomialEval a I‖ ≤ ‖x‖ * ρ ^ I.degree :=
          mul_le_mul (htle x I) (PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 haρ I) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖x‖ * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1 hdeg) (norm_nonneg _)
      _ = ρ * ‖x‖ := mul_comm _ _

lemma exists_eq_taylorPointHom {p : ℕ} [Fact p.Prime] [CharP E p] (htc : ∀ x, constantCoeff (tay x) = x)
    {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (htu : ∀ m, tay (u m) = C (u m) + X m)
    (T : E →+* H) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) :
    ∃ ha : ∀ m, ‖T (u m) - S (u m)‖ < 1, T = taylorPointHom htle hS ha := by
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := (hu.2 (fun _ => 0) (fun _ => 0)).2
  have haρ : ∀ m, ‖T (u m) - S (u m)‖ ≤ d := fun m =>
    (hd _).trans (by simpa using mul_le_mul_of_nonneg_left (hu1 m) hd0)
  have ha : ∀ m, ‖T (u m) - S (u m)‖ < 1 := fun m => (haρ m).trans_lt hd1
  refine ⟨ha, (eq_of_norm_sub_le_of_eq_on_basis hu (taylorPointHom htle hS ha) T (norm_taylorPointHom_le htle hS ha) hd0 hd1 (fun x => ?_)
    (fun m => by rw [taylorPointHom_apply_of_taylor_eq htle hS ha htu]; ring)).symm⟩
  have e1 : taylorPointHom htle hS ha x - T x = (taylorPointHom htle hS ha x - S x) - (T x - S x) := by ring
  rw [e1]
  exact (norm_sub_le_max _ _).trans
    (max_le (norm_taylorPointHom_sub_le htle hS ha htc hd0 hd1.le haρ x) (hd x))

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end TaylorPointHom

section FrobeniusRootComponent

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {P : Type u} [Field P] {j p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

noncomputable def toExponent (K : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (K m : ℕ)

noncomputable def frobeniusRootComponent (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) : MvPowerSeries (Fin j) P :=
  fun J => (frobeniusEquiv P p).symm (coeff (toExponent K + p • J) f)

lemma coeff_frobeniusRootComponent (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) (J : Fin j →₀ ℕ) :
    coeff J (frobeniusRootComponent f K) = (frobeniusEquiv P p).symm (coeff (toExponent K + p • J) f) := rfl

lemma coeff_pow_char (g : MvPowerSeries (Fin j) P) (L : Fin j →₀ ℕ) :
    coeff L (g ^ p) = frobenius P p (coeff L (expand p (Fact.out : p.Prime).ne_zero g)) := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map]

lemma eq_sum_monomial_mul_frobeniusRootComponent_pow (f : MvPowerSeries (Fin j) P) :
    f = ∑ K : Fin j → Fin p, monomial (toExponent K) (1 : P) * frobeniusRootComponent f K ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  ext I
  rw [map_sum]
  let K0 : Fin j → Fin p := fun m => ⟨I m % p, Nat.mod_lt _ hp.pos⟩
  let Jq : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / p
  have hK0 : toExponent K0 ≤ I := fun m => by simp [toExponent, K0, Nat.mod_le]
  have hIq : I - toExponent K0 = p • Jq := by
    ext m
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, toExponent, K0, Jq,
      Finsupp.coe_equivFunOnFinite_symm]
    have := Nat.div_add_mod (I m) p
    omega
  have hI : toExponent K0 + p • Jq = I := by rw [← hIq]; exact add_tsub_cancel_of_le hK0
  rw [Finset.sum_eq_single K0]
  · rw [coeff_monomial_mul, if_pos hK0, one_mul, coeff_pow_char, hIq, coeff_expand_smul, coeff_frobeniusRootComponent, hI]
    simp
  · intro K _ hK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char]
      obtain ⟨m, hm⟩ : ∃ m, K m ≠ K0 m := by
        by_contra h; push Not at h; exact hK (funext h)
      have hnd : ¬ p ∣ (I - toExponent K) m := by
        intro hd
        apply hm; ext
        have hle' := hle m
        simp only [toExponent, Finsupp.coe_equivFunOnFinite_symm] at hle'
        simp only [Finsupp.coe_tsub, Pi.sub_apply, toExponent, Finsupp.coe_equivFunOnFinite_symm] at hd
        simp only [K0]
        have h1 := (K m).2
        obtain ⟨c, hc⟩ := hd
        have : I m = K m + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [coeff_expand_of_not_dvd p hp.ne_zero _ hnd, map_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ K0) h

lemma prod_X_pow_eq_monomial (e : Fin j → ℕ) :
    ∏ m, (X m : MvPowerSeries (Fin j) P) ^ e m = monomial (∑ m, Finsupp.single m (e m)) 1 := by
  classical
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

lemma toExponent_eq_sum_single (K : Fin j → Fin p) : toExponent K = ∑ m, Finsupp.single m (K m : ℕ) := by
  classical
  ext m'; simp [toExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

end

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {k : Type u} [Field k] {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [CharP P p] [PerfectRing P p] (G : GaussField p j P)

lemma hasBoundedCoeffs_pderiv {f : MvPowerSeries (Fin j) P} (hf : HasBoundedCoeffs f) (m : Fin j) :
    HasBoundedCoeffs (pderiv (R := P) m f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun n => ?_⟩
  rw [coeff_pderiv, norm_mul]
  have h1 : ‖((n m : P) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one P (n m + 1); push_cast at this; exact this
  calc _ ≤ C0 * 1 := mul_le_mul (hC _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = C0 := mul_one _

noncomputable def pderivBounded (m : Fin j) (f : G.O) : G.O :=
  ⟨pderiv (R := P) m (f : MvPowerSeries (Fin j) P), (G.O_eq _).mpr (hasBoundedCoeffs_pderiv ((G.O_eq _).mp f.2) m)⟩

lemma hasBoundedCoeffs_frobeniusRootComponent {f : MvPowerSeries (Fin j) P} (hf : HasBoundedCoeffs f) (K : Fin j → Fin p) : HasBoundedCoeffs (frobeniusRootComponent f K) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_frobeniusRootComponent]
  set t := ‖(frobeniusEquiv P p).symm (coeff (toExponent K + p • J) f)‖
  have ht : t ^ p ≤ C0 := by
    rw [← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (toExponent K + p • J) f)) ^ p = coeff (toExponent K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (toExponent K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]; exact hC _
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact ((le_self_pow₀ h1.le (Fact.out : p.Prime).ne_zero).trans ht).trans (le_max_right _ _)

lemma charP_field : CharP G.E p :=
  charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p

lemma pderivBounded_coordinate (m m' : Fin j) : pderivBounded G m (G.u m') = if m' = m then 1 else 0 := by
  apply Subtype.ext
  simp only [pderivBounded, G.u_eq]
  by_cases h : m' = m
  · subst h; simp
  · simp [pderiv_X_of_ne h, h]

lemma eq_sum_prod_coordinate_pow_mul_pow (f : G.O) : f = ∑ K : Fin j → Fin p, (∏ m, G.u m ^ (K m : ℕ)) *
    (⟨frobeniusRootComponent (f : MvPowerSeries (Fin j) P) K,
      (G.O_eq _).mpr (hasBoundedCoeffs_frobeniusRootComponent ((G.O_eq _).mp f.2) K)⟩ : G.O) ^ p := by
  apply Subtype.ext
  conv_lhs => rw [eq_sum_monomial_mul_frobeniusRootComponent_pow (f : MvPowerSeries (Fin j) P)]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finsetProd, G.u_eq]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [prod_X_pow_eq_monomial, toExponent_eq_sum_single]

lemma firstHasseDeriv_embedding (m : Fin j) (f : G.O) : firstHasseDeriv G.taylor m (G.ψ f) = G.ψ (pderivBounded G m f) := by
  have := charP_field G
  have htc := G.constantCoeff_taylor
  have htu : ∀ m, G.taylor (G.ψ (G.u m)) = C (G.ψ (G.u m)) + X m := G.taylor_coordinate
  set δ : G.O → G.E := fun f => firstHasseDeriv G.taylor m (G.ψ f) - G.ψ (pderivBounded G m f)
  have hδ : IsDerivationOver G.ψ δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have : pderivBounded G m (x + y) = pderivBounded G m x + pderivBounded G m y := Subtype.ext (by simp [pderivBounded])
      simp only [δ, map_add, firstHasseDeriv_add, this]; abel
    · have : pderivBounded G m (x * y) = x * pderivBounded G m y + y * pderivBounded G m x :=
        Subtype.ext (by simp [pderivBounded, Derivation.leibniz, smul_eq_mul])
      simp only [δ, map_mul, (isDerivationOver_firstHasseDeriv htc htu m).mul, RingHom.id_apply, this, map_add]; ring
  have hu0 : ∀ m', δ (G.u m') = 0 := by
    classical
    intro m'
    simp only [δ, pderivBounded_coordinate, firstHasseDeriv, htu, map_add, pderiv_C, zero_add]
    by_cases h : m' = m
    · subst h; simp
    · simp [pderiv_X_of_ne h, h]
  have h0 : δ f = 0 := by
    rw [eq_sum_prod_coordinate_pow_mul_pow G f, hδ.map_sum]
    refine Finset.sum_eq_zero fun K _ => ?_
    rw [hδ.mul, hδ.map_pow_char p, hδ.map_prod_eq_zero _ _ fun m' _ => by rw [hδ.map_pow, hu0]; simp]
    simp
  exact sub_eq_zero.mp h0

lemma formalPartialDeriv_eq_pderiv {R : Type u} [CommRing R] (m : Fin j) (f : MvPowerSeries (Fin j) R) :
    formalPartialDeriv m f = pderiv (R := R) m f := by
  ext n
  rw [coeff_pderiv, show coeff n (formalPartialDeriv m f) = ((n m + 1 : ℕ) : R) * coeff (n + Finsupp.single m 1) f
    from rfl]
  push_cast; ring

lemma det_firstHasseDeriv_embedding_ne_zero (β : Fin j → G.O) (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P))) :
    Matrix.det (Matrix.of fun i m => firstHasseDeriv G.taylor m (G.ψ (β i))) ≠ 0 := by
  have e1 : Matrix.of (fun i m => firstHasseDeriv G.taylor m (G.ψ (β i))) =
      G.ψ.mapMatrix (Matrix.of fun i m => pderivBounded G m (β i)) := by
    ext i m; simp [firstHasseDeriv_embedding]
  rw [e1, ← RingHom.map_det]
  set JO := Matrix.det (Matrix.of fun i m => pderivBounded G m (β i))
  have e2 : (JO : MvPowerSeries (Fin j) P) = jacobian fun m => (β m : MvPowerSeries (Fin j) P) := by
    simp only [JO, jacobian]
    rw [show ((Matrix.det (Matrix.of fun i m => pderivBounded G m (β i)) : G.O) : MvPowerSeries (Fin j) P) =
      (G.O.val : G.O →+* MvPowerSeries (Fin j) P) (Matrix.det (Matrix.of fun i m => pderivBounded G m (β i)))
      from rfl, RingHom.map_det]
    congr 1; ext i m; simp [pderivBounded, formalPartialDeriv_eq_pderiv]
  intro h0
  have h1 := G.iso JO
  rw [h0, norm_zero, e2] at h1
  have hb : HasBoundedCoeffs (jacobian fun m => (β m : MvPowerSeries (Fin j) P)) := by
    rw [← e2]; exact (G.O_eq _).mp JO.2
  have h2 := PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [← h1, coeff_zero_eq_constantCoeff_apply] at h2
  exact hj.1 (norm_le_zero_iff.mp h2)

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end FrobeniusRootComponent

section DifferenceSystem

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {E : Type u} [NormedField E] {j : ℕ}

noncomputable def rescale (π : E) (g : MvPowerSeries (Fin j) E) : MvPowerSeries (Fin j) E :=
  fun I => π ^ I.degree * coeff I g

lemma coeff_rescale (π : E) (g : MvPowerSeries (Fin j) E) (I : Fin j →₀ ℕ) :
    coeff I (rescale π g) = π ^ I.degree * coeff I g := rfl

lemma pderiv_rescale (π : E) (g : MvPowerSeries (Fin j) E) (m : Fin j) :
    pderiv (R := E) m (rescale π g) = C π * rescale π (pderiv (R := E) m g) := by
  ext n
  rw [coeff_pderiv, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_pderiv, map_add]
  have : Finsupp.degree (Finsupp.single m 1) = 1 := by
    show ∑ i ∈ (Finsupp.single m 1).support, (Finsupp.single m 1) i = 1
    rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
  rw [this, pow_succ]
  ring

lemma map_rescale {H : Type u} [NormedField H] (S : E →+* H) (π : E) (g : MvPowerSeries (Fin j) E) :
    map S (rescale π g) = rescale (S π) (map S g) := by
  ext I; simp [coeff_rescale, coeff_map]

lemma monomialEval_const_mul (c : E) (z : Fin j → E) (I : Fin j →₀ ℕ) :
    PolydiscSeriesComposition.monomialEval (fun m => c * z m) I = c ^ I.degree * PolydiscSeriesComposition.monomialEval z I := by
  simp only [PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree]
  rfl

lemma evalTsum_rescale (c : E) (g : MvPowerSeries (Fin j) E) (z : Fin j → E) :
    evalTsum z (rescale c g) = evalTsum (fun m => c * z m) g := by
  rw [PolydiscSeriesComposition.evalTsum_eq, PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; rw [coeff_rescale, monomialEval_const_mul]; ring

lemma evalTsum_C_mul (c : E) (g : MvPowerSeries (Fin j) E) (z : Fin j → E) :
    evalTsum z (C c * g) = c * evalTsum z g := by
  rw [PolydiscSeriesComposition.evalTsum_eq, PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_left]
  congr 1; ext I; rw [coeff_C_mul]; ring

end

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] (G : GaussField p j P) (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def differenceSystem (π : G.E) (i : Fin j) : MvPowerSeries (Fin j) G.E :=
  rescale π (G.taylor (G.ψ (β i)) - C (G.ψ (β i)))

variable {G} {S : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖)
include hS

lemma evalTsum_map_differenceSystem (π : G.E) {z : Fin j → Q} (hz : ∀ m, ‖S π * z m‖ < 1) (i : Fin j) :
    evalTsum z (map S (differenceSystem G β π i)) = taylorPointHom G.norm_coeff_taylor_le hS hz (G.ψ (β i)) - S (G.ψ (β i)) := by
  rw [differenceSystem, map_rescale, evalTsum_rescale, map_sub, map_C,
    PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_map G.norm_coeff_taylor_le hS _) (PolydiscSeriesComposition.hasBoundedCoeffs_C _), PolydiscSeriesComposition.evalTsum_C, taylorPointHom_apply]

lemma formalPartialDeriv_differenceSystem (π : G.E) (i m : Fin j) :
    formalPartialDeriv m (differenceSystem G β π i) = C π * rescale π (G.taylor (firstHasseDeriv G.taylor m (G.ψ (β i)))) := by
  have := charP_field G
  rw [formalPartialDeriv_eq_pderiv, differenceSystem, pderiv_rescale, map_sub, pderiv_C, sub_zero,
    pderiv_taylor_eq_taylor_firstHasseDeriv G.constantCoeff_taylor (u := fun m => G.ψ (G.u m)) G.taylor_coordinate G.opb]

lemma evalTsum_map_formalPartialDeriv_differenceSystem (π : G.E) {z : Fin j → Q} (i m : Fin j) :
    evalTsum z (map S (formalPartialDeriv m (differenceSystem G β π i))) =
      S π * evalTsum (fun m => S π * z m) (map S (G.taylor (firstHasseDeriv G.taylor m (G.ψ (β i))))) := by
  rw [show formalPartialDeriv m (differenceSystem G β π i) = _ from formalPartialDeriv_differenceSystem β hS π i m, map_mul, map_C, evalTsum_C_mul, map_rescale,
    evalTsum_rescale]

lemma isRestricted_differenceSystem (π : G.E) (hπ1 : ‖π‖ < 1) (i : Fin j) : IsRestricted (differenceSystem G β π i) := by
  classical
  intro ε hε
  refine PolydiscSeriesComposition.finite_setOf_le_norm_of_norm_le_geometric (C := ‖G.ψ (β i)‖) (norm_nonneg π) hπ1 (fun I => ?_) ε hε
  rw [differenceSystem, coeff_rescale, norm_mul, norm_pow, mul_comm, map_sub]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le_max _ _).trans (max_le (G.norm_coeff_taylor_le _ _) ?_)) (by positivity)
  rw [coeff_C]; split_ifs <;> simp

lemma zeros_differenceSystem_finite_and_isSeparable (hFZ : FiniteSeparableCommonZeros.{u}) (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) :
    {z : Fin j → Q | (∀ m, ‖z m‖ ≤ 1) ∧ ∀ i, evalTsum z (map S (differenceSystem G β π i)) = 0}.Finite ∧
    ∀ z : Fin j → Q, (∀ m, ‖z m‖ ≤ 1) → (∀ i, evalTsum z (map S (differenceSystem G β π i)) = 0) →
      ∀ m, @IsSeparable G.E Q _ _ S.toAlgebra (z m) := by
  letI : Algebra G.E Q := S.toAlgebra
  letI : NormedAlgebra G.E Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]; exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  have hmap : (algebraMap G.E Q) = S := rfl
  set δ := Matrix.det (Matrix.of fun i m => firstHasseDeriv G.taylor m (G.ψ (β i)))
  have hδ : δ ≠ 0 := det_firstHasseDeriv_embedding_ne_zero G β hj
  have hc : 0 < ‖π‖ ^ j * ‖δ‖ := by positivity
  have hjac : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ‖π‖ ^ j * ‖δ‖ ≤ ‖Matrix.det (Matrix.of fun i m =>
      evalTsum a (MvPowerSeries.map (algebraMap G.E Q) (formalPartialDeriv m (differenceSystem G β π i))))‖ := by
    intro a ha
    rw [hmap]
    have hz : ∀ m, ‖S π * a m‖ < 1 := fun m => by
      rw [norm_mul, hS]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha m)).trans_lt hπ1
    have hzρ : ∀ m, ‖S π * a m‖ ≤ ‖π‖ := fun m => by
      rw [norm_mul, hS]; exact mul_le_of_le_one_right (norm_nonneg _) (ha m)
    have e1 : (Matrix.of fun i m =>
        evalTsum a (MvPowerSeries.map S (formalPartialDeriv m (differenceSystem G β π i)))) =
        S π • (taylorPointHom G.norm_coeff_taylor_le hS hz).mapMatrix (Matrix.of fun i m => firstHasseDeriv G.taylor m (G.ψ (β i))) := by
      ext i m
      rw [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.of_apply, smul_eq_mul, taylorPointHom_apply]
      exact evalTsum_map_formalPartialDeriv_differenceSystem β hS π i m
    rw [e1, Matrix.det_smul, ← RingHom.map_det, Fintype.card_fin, norm_mul, norm_pow, hS]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := norm_taylorPointHom_sub_le G.norm_coeff_taylor_le hS hz G.constantCoeff_taylor hπ0.le hπ1.le hzρ δ
    have h2 : ‖S δ‖ ≤ max ‖taylorPointHom G.norm_coeff_taylor_le hS hz δ‖ ‖S δ - taylorPointHom G.norm_coeff_taylor_le hS hz δ‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (taylorPointHom G.norm_coeff_taylor_le hS hz δ)
        (S δ - taylorPointHom G.norm_coeff_taylor_le hS hz δ)
    rw [hS] at h2
    rw [norm_sub_rev] at h1
    rcases le_max_iff.mp h2 with h | h
    · exact h
    · exfalso
      have : ‖π‖ * ‖δ‖ < ‖δ‖ := by
        have := norm_pos_iff.mpr hδ; nlinarith
      linarith
  have := hFZ G.E Q j (differenceSystem G β π) (‖π‖ ^ j * ‖δ‖) hc (fun i => isRestricted_differenceSystem β hS π hπ1 i) hjac
  rw [hmap] at this
  exact this

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end DifferenceSystem
