module

public import Desingularization.LogResolution.ContractionFlows.StrictTruncation
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

section Overconvergence

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def truncLe (N : ℕ) (f : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun n => if n ≤ N then PowerSeries.coeff n f else 0

lemma coeff_truncLe (N n : ℕ) (f : PowerSeries P) :
    PowerSeries.coeff n (truncLe N f) = if n ≤ N then PowerSeries.coeff n f else 0 :=
  PowerSeries.coeff_mk _ _

lemma le_of_sq_le_sq_of_nonneg {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (h : x ^ 2 ≤ e ^ 2) : x ≤ e :=
  (pow_le_pow_iff_left₀ hx he two_ne_zero).1 h

theorem exists_overconvergence_of_coeff_subst_eq_zero {β : σ → MvPowerSeries σ P} {C : ℝ} (hC : 1 ≤ C)
    (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))))
    {U : σ → PowerSeries P} (hU0 : ConstantCoeffsZero U) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hUb : ∀ m n, ‖PowerSeries.coeff n (U m)‖ ≤ θ) (hUr : ∀ m, CoeffTendstoZero (U m))
    (hsol : ∀ m d, 2 ≤ d → PowerSeries.coeff d (subst U (β m)) = 0) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m n, ‖PowerSeries.coeff n (U m)‖ * r ^ n ≤ ρ' := by
  set D := Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)) with hDdef
  set d0 := constantCoeff D with hd0def
  have hd0 : d0 ≠ 0 := hD.1
  have hDb : ∀ I, ‖coeff I D‖ ≤ ‖d0‖ := hD.2
  have hd0p : 0 < ‖d0‖ := norm_pos_iff.2 hd0
  have hC0 : 0 ≤ C := by linarith
  have hCp : 0 < C := by linarith
  set Mi : ℝ := max (‖d0‖⁻¹ * C ^ Fintype.card σ) 1 with hMidef
  have hMi1 : 1 ≤ Mi := le_max_right _ _
  set ε : ℝ := 1 / (2 * C * Mi ^ 2) with hεdef
  have hεp : 0 < ε := by positivity
  set δ : ℝ := Mi * ε with hδdef
  have hδeq : δ = 1 / (2 * C * Mi) := by rw [hδdef, hεdef]; field_simp
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδeq, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq : C * δ ^ 2 ≤ ε := by
    rw [hδeq, hεdef]; field_simp; nlinarith
  set η : ℝ := ε ^ 2 / C ^ 2 with hηdef
  have hηp : 0 < η := by positivity
  have hηC : C * η * C = ε ^ 2 := by rw [hηdef]; field_simp
  have hev : ∀ᶠ n in atTop, ∀ m, ‖PowerSeries.coeff n (U m)‖ ≤ η :=
    Filter.eventually_all.2 fun m => (hUr m).eventually (ge_mem_nhds hηp)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  set N := N0 + 1 with hNdef
  set θ1 : ℝ := (1 + θ) / 2 with hθ1def
  have hθθ1 : θ < θ1 := by rw [hθ1def]; linarith
  have hθ11 : θ1 < 1 := by rw [hθ1def]; linarith
  have hθ10 : 0 ≤ θ1 := by rw [hθ1def]; linarith
  obtain ⟨R, hR1, hRN⟩ := exists_one_lt_mul_pow_le hθθ1 N
  set r := Real.sqrt R with hrdef
  have hR0 : 0 < R := by linarith
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0.le
  have hr1 : 1 < r := by rw [hrdef, Real.lt_sqrt zero_le_one]; simpa using hR1
  have hr0 : 0 < r := by linarith
  have hrR : ∀ n, r ^ n ≤ R ^ n := fun n =>
    pow_le_pow_left₀ hr0.le (by nlinarith) n
  set V : σ → PowerSeries P := fun m => truncLe N (U m) with hVdef
  set W : σ → PowerSeries P := fun m => U m - V m with hWdef
  have hcV : ∀ m n, PowerSeries.coeff n (V m) = if n ≤ N then PowerSeries.coeff n (U m) else 0 :=
    fun m n => coeff_truncLe N n (U m)
  have hcW : ∀ m n, PowerSeries.coeff n (W m) = if n ≤ N then 0 else PowerSeries.coeff n (U m) :=
    fun m n => by rw [hWdef]; simp only; rw [map_sub, hcV]; split_ifs <;> simp
  have hV0 : ConstantCoeffsZero V := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcV, if_pos (Nat.zero_le _),
      PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hU0 m
  have hW0 : ConstantCoeffsZero W := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcW, if_pos (Nat.zero_le _)]
  have hVR : ∀ m, WeightedCoeffBounded R (V m) θ1 := fun m n => by
    rw [hcV]; split_ifs with h
    · calc ‖PowerSeries.coeff n (U m)‖ * R ^ n ≤ θ * R ^ N :=
            mul_le_mul (hUb m n) (pow_le_pow_right₀ hR1.le h) (by positivity) hθ0
        _ ≤ θ1 := hRN
    · simpa using hθ10
  have hVr : ∀ m, WeightedCoeffBounded r (V m) θ1 := fun m n =>
    le_trans (mul_le_mul_of_nonneg_left (hrR n) (norm_nonneg _)) (hVR m n)
  have hVr1 : ∀ m, WeightedCoeffBounded r (V m) 1 := fun m => (hVr m).mono hθ11.le
  have hV1 : ∀ m, WeightedCoeffBounded 1 (V m) 1 := fun m n => by
    rw [one_pow, mul_one, hcV]; split_ifs
    · exact (hUb m n).trans hθ.le
    · simp
  have hU1 : ∀ m, WeightedCoeffBounded 1 (U m) 1 := fun m n => by
    rw [one_pow, mul_one]; exact (hUb m n).trans hθ.le
  set E : σ → PowerSeries P := fun m => subst V (β m) - subst U (β m) with hEdef
  have hVU : ∀ s, WeightedCoeffBounded 1 (V s - U s) η := fun s n => by
    rw [one_pow, mul_one, map_sub, hcV]; split_ifs with h
    · simp [hηp.le]
    · rw [zero_sub, norm_neg]; exact hN0 n (by omega) s
  have hE1 : ∀ m, WeightedCoeffBounded 1 (E m) (C * η) := fun m =>
    weightedCoeffBounded_subst_sub one_pos hηp.le hC0 hV0 hU0 hV1 hU1 hVU (hβ m)
  have hEod : ∀ m, CoeffVanishBelow (N + 1) (E m) := fun m =>
    coeffVanishBelow_subst_sub hV0 hU0 (fun s n hn => by rw [map_sub, hcV, if_pos (by omega), sub_self]) (β m)
  have hsV : ∀ m, WeightedCoeffBounded R (subst V (β m)) C := fun m =>
    weightedCoeffBounded_subst hR0 hθ10 hC0 hV0 hVR fun I =>
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hθ10 hθ11.le)).trans (hβ m I)
  have hEr : ∀ m, WeightedCoeffBounded r (E m) ε := by
    intro m d
    by_cases hd : d ≤ N
    · rw [hEod m d (by omega), norm_zero, zero_mul]; exact hεp.le
    · have hcE : PowerSeries.coeff d (E m) = PowerSeries.coeff d (subst V (β m)) := by
        rw [hEdef]; simp only; rw [map_sub, hsol m d (by omega), sub_zero]
      have a1 := hE1 m d
      rw [one_pow, mul_one] at a1
      have a2 := hsV m d
      rw [← hcE] at a2
      apply le_of_sq_le_sq_of_nonneg (by positivity) hεp.le
      calc (‖PowerSeries.coeff d (E m)‖ * r ^ d) ^ 2
          = ‖PowerSeries.coeff d (E m)‖ * (‖PowerSeries.coeff d (E m)‖ * R ^ d) := by
            rw [← hr2, ← pow_mul, mul_comm 2 d, pow_mul]; ring
        _ ≤ (C * η) * C := mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = ε ^ 2 := hηC
  set A : σ → σ → PowerSeries P := fun m l => subst V (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (β m)) with hAdef
  have hA : ∀ m l, WeightedCoeffBounded r (A m l) C := fun m l =>
    weightedCoeffBounded_subst hr0 zero_le_one hC0 hV0 hVr1 fun I => by
      rw [one_pow, mul_one]; exact norm_coeff_formalPartialDeriv_le l (hβ m) I
  set AM : Matrix σ σ (PowerSeries P) := Matrix.of A with hAMdef
  have hdetA : AM.det = subst V D := by
    have := RingHom.map_det (substAlgHom (R := P) hV0.hasSubst).toRingHom
      (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))
    rw [hDdef, ← coe_substAlgHom hV0.hasSubst]
    refine (this.trans ?_).symm
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hAMdef, hAdef,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  set Dv := subst V D with hDvdef
  have hDv0 : PowerSeries.constantCoeff Dv = d0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hDvdef, coeff_zero_subst hV0,
      coeff_zero_eq_constantCoeff_apply]
  have hDvr : WeightedCoeffBounded r Dv ‖d0‖ := weightedCoeffBounded_subst hr0 zero_le_one (norm_nonneg _) hV0 hVr1 fun I => by
    rw [one_pow, mul_one]; exact hDb I
  have hinv : Dv * Dv⁻¹ = 1 := PowerSeries.mul_inv_cancel Dv (by rw [hDv0]; exact hd0)
  have hDinv : WeightedCoeffBounded r Dv⁻¹ ‖d0‖⁻¹ := by
    have := weightedCoeffBounded_inv_of_mul_eq_one hr0 hinv (by rw [hDv0]; exact hd0) (fun n _ => by rw [hDv0]; exact hDvr n)
    rwa [hDv0] at this
  set B : σ → σ → PowerSeries P := fun m l => Dv⁻¹ * AM.adjugate m l with hBdef
  have hB : ∀ m l, WeightedCoeffBounded r (B m l) Mi := fun m l =>
    (weightedCoeffBounded_mul hr0 (by positivity) (by positivity) hDinv
      (weightedCoeffBounded_adjugate hr0 hC AM (fun i j => hA i j) m l)).mono (le_max_left _ _)
  have hVW : V + W = U := by funext m; simp [hWdef]
  have hAW : ∀ m, ∑ l, A m l * W l = -(E m + firstOrderRemainder V W (β m)) := fun m => by
    have : linearTerm V W (β m) = ∑ l, A m l * W l := rfl
    rw [← this]; simp only [firstOrderRemainder, hEdef, hVW]; ring
  have hWid : ∀ m, W m = -∑ l, B m l * (E l + firstOrderRemainder V W (β l)) := by
    have h2 : Matrix.mulVec AM W = -(fun l => E l + firstOrderRemainder V W (β l)) := funext fun m => by
      simp only [Matrix.mulVec, dotProduct, hAMdef, Matrix.of_apply, hAW m, Pi.neg_apply]
    have h1 : Matrix.mulVec AM.adjugate (Matrix.mulVec AM W) = AM.det • W := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    intro m
    have h3 := congrFun h1 m
    rw [h2, Matrix.mulVec_neg, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hdetA] at h3
    calc W m = Dv⁻¹ * (Dv * W m) := by rw [← mul_assoc, mul_comm Dv⁻¹, hinv, one_mul]
      _ = Dv⁻¹ * -(Matrix.mulVec AM.adjugate fun l => E l + firstOrderRemainder V W (β l)) m := by rw [h3]
      _ = -∑ l, B m l * (E l + firstOrderRemainder V W (β l)) := by
        simp only [Matrix.mulVec, dotProduct, hBdef, mul_neg, Finset.mul_sum, mul_assoc]
  have hWr := weightedCoeffBounded_of_eq_neg_sum_mul_remainder hr0 hδ0 (by linarith) hεp.le (by linarith) hC0 hδdef.symm hq hβ hV0 hW0
    hVr1 hEr hB hWid
  refine ⟨r, max θ1 (1 / 2), hr1, max_lt hθ11 (by norm_num), fun m n => ?_⟩
  have e : U m = V m + W m := by rw [← hVW]; rfl
  rw [e]
  exact weightedCoeffBounded_add ((hVr m).mono (le_max_left _ _))
    ((hWr m).mono (hδ2.trans (le_max_right _ _))) hr0.le n

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end Overconvergence

section PowerSeriesEvaluation

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def evalPowerSeries (t : P) (f : PowerSeries P) : P := ∑' n, PowerSeries.coeff n f * t ^ n

lemma finite_setOf_le_norm_coeff_of_coeffTendstoZero {f : PowerSeries P} (hf : CoeffTendstoZero f) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ ‖PowerSeries.coeff n f‖}.Finite := by
  obtain ⟨N, hN⟩ := (hf.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  exact (Set.finite_Iio N).subset fun n hn => by
    by_contra h; exact absurd (hN n (not_lt.1 h)) (not_lt.2 hn)

lemma finite_setOf_le_norm_coeff_mul_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    {n | ε ≤ ‖PowerSeries.coeff n f * t ^ n‖}.Finite :=
  (finite_setOf_le_norm_coeff_of_coeffTendstoZero hf hε).subset fun n hn => by
    simp only [Set.mem_ofPred_eq, norm_mul, norm_pow] at hn ⊢
    exact hn.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht))

variable [CompleteSpace P]

lemma summable_coeff_mul_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable fun n => PowerSeries.coeff n f * t ^ n :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun _ hε => finite_setOf_le_norm_coeff_mul_pow hf ht hε

lemma norm_evalPowerSeries_le {f : PowerSeries P} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B)
    {t : P} (ht : ‖t‖ ≤ 1) : ‖evalPowerSeries t f‖ ≤ B :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans (hf n)

lemma evalPowerSeries_add {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (f + g) = evalPowerSeries t f + evalPowerSeries t g := by
  simp only [evalPowerSeries, map_add, add_mul]; exact (summable_coeff_mul_pow hf ht).tsum_add (summable_coeff_mul_pow hg ht)

lemma evalPowerSeries_neg {f : PowerSeries P} {t : P} : evalPowerSeries t (-f) = -evalPowerSeries t f := by
  simp only [evalPowerSeries, map_neg, neg_mul, tsum_neg]

lemma evalPowerSeries_sub {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (f - g) = evalPowerSeries t f - evalPowerSeries t g := by
  rw [sub_eq_add_neg, evalPowerSeries_add hf (coeffTendstoZero_neg hg) ht, evalPowerSeries_neg, sub_eq_add_neg]

lemma evalPowerSeries_eq_sum_range_of_coeff_eq_zero {f : PowerSeries P} {N : ℕ} (hf : ∀ n, N < n → PowerSeries.coeff n f = 0) (t : P) :
    evalPowerSeries t f = ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n f * t ^ n :=
  tsum_eq_sum fun n hn => by
    rw [Finset.mem_range, not_lt] at hn; rw [hf n (by omega), zero_mul]

lemma evalPowerSeries_coe (F : Polynomial P) (t : P) : evalPowerSeries t (F : PowerSeries P) = F.eval t := by
  rw [evalPowerSeries_eq_sum_range_of_coeff_eq_zero (N := F.natDegree) (fun n hn => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn]),
    Polynomial.eval_eq_sum_range]
  simp [Polynomial.coeff_coe]

lemma evalPowerSeries_C (c : P) (t : P) : evalPowerSeries t (PowerSeries.C c) = c := by
  have := evalPowerSeries_coe (Polynomial.C c) t
  simpa using this

lemma evalPowerSeries_X (t : P) : evalPowerSeries t (PowerSeries.X : PowerSeries P) = t := by
  have := evalPowerSeries_coe (Polynomial.X) t
  simpa using this

lemma evalPowerSeries_zero_eq_coeff_zero (f : PowerSeries P) : evalPowerSeries 0 f = PowerSeries.coeff 0 f := by
  rw [evalPowerSeries, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]; simp

lemma evalPowerSeries_mul {f g : PowerSeries P} (hf : CoeffTendstoZero f) (hg : CoeffTendstoZero g) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (f * g) = evalPowerSeries t f * evalPowerSeries t g := by
  set F : ℕ → P := fun n => PowerSeries.coeff n f * t ^ n with hF
  set G : ℕ → P := fun n => PowerSeries.coeff n g * t ^ n with hG
  have h1 : Summable F := summable_coeff_mul_pow hf ht
  have h2 : Summable G := summable_coeff_mul_pow hg ht
  have h3 : Summable fun x : ℕ × ℕ => F x.1 * G x.2 := h1.mul_of_nonarchimedean h2
  have e := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f := F) (g := G) h1 h2 h3
  have e2 : ∀ K : ℕ, PowerSeries.coeff K (f * g) * t ^ K =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, F x.1 * G x.2 := by
    intro K
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), pow_add]; simp only [F, G]; ring
  change ∑' K, PowerSeries.coeff K (f * g) * t ^ K = (∑' n, F n) * ∑' n, G n
  rw [e]; exact tsum_congr e2

lemma evalPowerSeries_one (t : P) : evalPowerSeries t (1 : PowerSeries P) = 1 := by simpa using evalPowerSeries_C (1 : P) t

lemma coeffTendstoZero_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) (k : ℕ) : CoeffTendstoZero (f ^ k) := by
  induction k with
  | zero => simpa using coeffTendstoZero_one
  | succ k ih => rw [pow_succ]; exact coeffTendstoZero_mul ih hf

lemma evalPowerSeries_pow {f : PowerSeries P} (hf : CoeffTendstoZero f) {t : P} (ht : ‖t‖ ≤ 1) (k : ℕ) :
    evalPowerSeries t (f ^ k) = evalPowerSeries t f ^ k := by
  induction k with
  | zero => simp [evalPowerSeries_one]
  | succ k ih => rw [pow_succ, pow_succ, evalPowerSeries_mul (coeffTendstoZero_pow hf k) hf ht, ih]

lemma evalPowerSeries_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries P) (hf : ∀ i ∈ S, CoeffTendstoZero (f i)) {t : P}
    (ht : ‖t‖ ≤ 1) : evalPowerSeries t (∏ i ∈ S, f i) = ∏ i ∈ S, evalPowerSeries t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [evalPowerSeries_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalPowerSeries_mul (hf a (Finset.mem_insert_self _ _))
      (coeffTendstoZero_prod _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)) ht,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma tsum_comm_of_finite_setOf_le_norm {α β : Type*} (h : α → β → P)
    (hf : ∀ ε : ℝ, 0 < ε → {x : α × β | ε ≤ ‖h x.1 x.2‖}.Finite) :
    ∑' b, ∑' a, h a b = ∑' a, ∑' b, h a b :=
  Summable.tsum_comm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm (t := Function.uncurry h) fun ε hε => by
    simpa [Function.uncurry] using hf ε hε)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma prod_pow_evalPowerSeries_eq_monomialOfFamily {X : σ → PowerSeries P} (hX : ∀ s, CoeffTendstoZero (X s)) {t : P} (ht : ‖t‖ ≤ 1) (I : σ →₀ ℕ) :
    (I.prod fun m e => evalPowerSeries t (X m) ^ e) = evalPowerSeries t (monomialOfFamily X I) := by
  rw [monomialOfFamily_eq_prod_pow, evalPowerSeries_prod _ _ (fun s _ => coeffTendstoZero_pow (hX s) _) ht, Finsupp.prod]
  exact Finset.prod_congr rfl fun s _ => (evalPowerSeries_pow (hX s) ht _).symm

theorem evalTsum_evalPowerSeries_eq_evalPowerSeries_subst {X : σ → PowerSeries P} (h0 : ConstantCoeffsZero X) (hX : ∀ s, CoeffTendstoZero (X s)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (hXb : ∀ s, WeightedCoeffBounded 1 (X s) θ) {G : MvPowerSeries σ P} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ I, ‖coeff I G‖ ≤ C) {t : P} (ht : ‖t‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun s => evalPowerSeries t (X s)) G = evalPowerSeries t (subst X G) := by
  set h : (σ →₀ ℕ) → ℕ → P := fun I n => coeff I G * (PowerSeries.coeff n (monomialOfFamily X I) * t ^ n) with hh
  have hL : Desingularization.NonarchimedeanAnalysis.evalTsum (fun s => evalPowerSeries t (X s)) G = ∑' I, ∑' n, h I n := by
    rw [Desingularization.NonarchimedeanAnalysis.evalTsum]
    refine tsum_congr fun I => ?_
    rw [prod_pow_evalPowerSeries_eq_monomialOfFamily hX ht, evalPowerSeries, ← tsum_mul_left]
  have hR : evalPowerSeries t (subst X G) = ∑' n, ∑' I, h I n := by
    rw [evalPowerSeries]
    refine tsum_congr fun n => ?_
    rw [coeff_subst_eq_sum_of_subset h0 G n (multiIndicesDegreeLe σ n) subset_rfl, Finset.sum_mul, tsum_eq_sum (s := multiIndicesDegreeLe σ n)]
    · exact Finset.sum_congr rfl fun I _ => by rw [hh]; ring
    · intro I hI
      rw [mem_multiIndicesDegreeLe, not_le] at hI
      rw [hh]; simp only; rw [coeff_monomialOfFamily_eq_zero_of_lt_degree h0 hI, zero_mul, mul_zero]
  rw [hL, hR]
  refine (tsum_comm_of_finite_setOf_le_norm h fun ε hε => ?_).symm
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity) hθ
  have hsub : {x : (σ →₀ ℕ) × ℕ | ε ≤ ‖h x.1 x.2‖} ⊆
      ⋃ I ∈ (multiIndicesDegreeLe σ K : Set (σ →₀ ℕ)), {I} ×ˢ {n | ε / (C + 1) ≤ ‖PowerSeries.coeff n (monomialOfFamily X I)‖} := by
    rintro ⟨I, n⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    have hb : ‖h I n‖ ≤ (C + 1) * ‖PowerSeries.coeff n (monomialOfFamily X I)‖ := by
      rw [hh]; simp only [norm_mul, norm_pow]
      calc ‖coeff I G‖ * (‖PowerSeries.coeff n (monomialOfFamily X I)‖ * ‖t‖ ^ n)
          ≤ C * (‖PowerSeries.coeff n (monomialOfFamily X I)‖ * 1) := mul_le_mul (hG I)
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ht) (norm_nonneg _)) (by positivity) hC
        _ ≤ (C + 1) * ‖PowerSeries.coeff n (monomialOfFamily X I)‖ := by nlinarith [norm_nonneg (PowerSeries.coeff n (monomialOfFamily X I))]
    have hc : ε / (C + 1) ≤ ‖PowerSeries.coeff n (monomialOfFamily X I)‖ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hI : I ∈ multiIndicesDegreeLe σ K := by
      rw [mem_multiIndicesDegreeLe]
      by_contra hlt
      have h1 := weightedCoeffBounded_monomialOfFamily zero_lt_one hθ0 hXb I n
      rw [one_pow, mul_one] at h1
      have := h1.trans (pow_le_pow_of_le_one hθ0 hθ.le (not_le.1 hlt).le)
      linarith
    exact Set.mem_biUnion (x := I) hI ⟨rfl, hc⟩
  refine Set.Finite.subset (Set.Finite.biUnion (multiIndicesDegreeLe σ K).finite_toSet fun I _ =>
    (Set.finite_singleton I).prod (finite_setOf_le_norm_coeff_of_coeffTendstoZero (coeffTendstoZero_monomialOfFamily hX I) (by positivity))) hsub

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end PowerSeriesEvaluation

section InfiniteZeroSet

open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_le_one_of_eval_eq_zero {Q : Polynomial P} (hlead : ‖Q.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖Q.coeff j‖ ≤ 1) {t : P} (ht : Q.eval t = 0) : ‖t‖ ≤ 1 := by
  by_contra h
  push Not at h
  rw [eval_eq_sum_range, Finset.sum_range_succ] at ht
  have htop : ‖Q.coeff Q.natDegree * t ^ Q.natDegree‖ = ‖t‖ ^ Q.natDegree := by
    rw [norm_mul, norm_pow, show Q.coeff Q.natDegree = Q.leadingCoeff from rfl, hlead, one_mul]
  rcases Nat.eq_zero_or_pos Q.natDegree with he0 | he0
  · rw [he0] at ht htop
    simp only [Finset.sum_range_zero, pow_zero, mul_one, zero_add] at ht htop
    rw [ht, norm_zero] at htop; exact zero_ne_one htop
  · have hlow : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * t ^ i‖ < ‖t‖ ^ Q.natDegree := by
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (by positivity : (0 : ℝ) ≤ ‖t‖ ^ (Q.natDegree - 1)) fun i hi => ?_) ?_
      · rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hc i)).trans
          (pow_le_pow_right₀ h.le (by omega))
      · exact pow_lt_pow_right₀ h (by omega)
    have hlt : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * t ^ i‖ <
        ‖Q.coeff Q.natDegree * t ^ Q.natDegree‖ := by rw [htop]; exact hlow
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
    rw [ht, norm_zero, max_eq_right hlt.le, htop] at this
    exact absurd this.symm (by positivity)

lemma one_le_norm_prod_sub (s : P) (m : Multiset P) (h : ∀ α ∈ m, 1 ≤ ‖s - α‖) :
    1 ≤ ‖(m.map (s - ·)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
      (ih fun α hα => h α (Multiset.mem_cons_of_mem hα))

lemma exists_lt_forall_le_of_forall_lt (T : Finset ℕ) (f : ℕ → ℝ) (M : ℝ) (h : ∀ n ∈ T, f n < M) :
    ∃ M', M' < M ∧ ∀ n ∈ T, f n ≤ M' := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨M - 1, by linarith, fun n hn => absurd hn (Finset.notMem_empty n)⟩
  | insert a T ha ih =>
    obtain ⟨M1, hM1, hM1T⟩ := ih fun n hn => h n (Finset.mem_insert_of_mem hn)
    refine ⟨max M1 (f a), max_lt hM1 (h a (Finset.mem_insert_self _ _)), fun n hn => ?_⟩
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact le_max_right _ _
    · exact (hM1T n hn).trans (le_max_left _ _)

variable [CompleteSpace P] [IsAlgClosed P]

theorem eq_zero_of_evalPowerSeries_eq_zero_of_infinite {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖) {V : PowerSeries P} (hV : CoeffTendstoZero V)
    {Bad : Set P} (hBad : Bad.Finite) (hz : ∀ s ∈ S, s ∉ Bad → evalPowerSeries s V = 0) : V = 0 := by
  classical
  by_contra hne
  obtain ⟨n0, hn0⟩ : ∃ n, PowerSeries.coeff n V ≠ 0 := by
    by_contra h; push Not at h; exact hne (PowerSeries.ext fun n => by simp [h n])
  have hn0p : 0 < ‖PowerSeries.coeff n0 V‖ := norm_pos_iff.2 hn0
  set Af := (finite_setOf_le_norm_coeff_of_coeffTendstoZero hV hn0p).toFinset with hAf
  have hn0A : n0 ∈ Af := by simp [hAf]
  obtain ⟨nM, hnMA, hnM⟩ := Af.exists_max_image (fun n => ‖PowerSeries.coeff n V‖) ⟨n0, hn0A⟩
  set M := ‖PowerSeries.coeff nM V‖ with hMdef
  have hMax : ∀ n, ‖PowerSeries.coeff n V‖ ≤ M := fun n => by
    by_cases hn : n ∈ Af
    · exact hnM n hn
    · simp only [hAf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
      exact hn.le.trans (hnM n0 hn0A)
  have hM0 : 0 < M := lt_of_lt_of_le hn0p (hnM n0 hn0A)
  set Af2 := Af.filter fun n => ‖PowerSeries.coeff n V‖ = M with hAf2
  have hnM2 : nM ∈ Af2 := by simp [hAf2, hnMA, hMdef]
  set N := Af2.max' ⟨nM, hnM2⟩ with hNdef
  have hN2 : N ∈ Af2 := Af2.max'_mem _
  have hCoeffNormEq : ‖PowerSeries.coeff N V‖ = M := (Finset.mem_filter.1 hN2).2
  have hgt : ∀ n, N < n → ‖PowerSeries.coeff n V‖ < M := fun n hn => by
    rcases lt_or_eq_of_le (hMax n) with h | h
    · exact h
    · exfalso
      have hnA : n ∈ Af := by
        simp only [hAf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; rw [h]; exact hnM n0 hn0A
      have : n ∈ Af2 := Finset.mem_filter.2 ⟨hnA, h⟩
      exact absurd (Af2.le_max' n this) (not_le.2 hn)
  set T := ((finite_setOf_le_norm_coeff_of_coeffTendstoZero hV (half_pos hM0)).toFinset).filter (N < ·) with hT
  obtain ⟨M1, hM1, hM1T⟩ := exists_lt_forall_le_of_forall_lt T (fun n => ‖PowerSeries.coeff n V‖) M fun n hn =>
    hgt n (Finset.mem_filter.1 hn).2
  set M' := max M1 (M / 2) with hM'
  have hM'M : M' < M := max_lt hM1 (half_lt_self hM0)
  have hM'0 : 0 ≤ M' := le_trans (by positivity) (le_max_right _ _)
  have htail : ∀ n, N < n → ‖PowerSeries.coeff n V‖ ≤ M' := fun n hn => by
    by_cases h : M / 2 ≤ ‖PowerSeries.coeff n V‖
    · exact (hM1T n (Finset.mem_filter.2 ⟨by simpa using h, hn⟩)).trans (le_max_left _ _)
    · exact (not_le.1 h).le.trans (le_max_right _ _)
  set Vt : Polynomial P := PowerSeries.trunc (N + 1) V with hVt
  have hcVt : ∀ n, Vt.coeff n = if n < N + 1 then PowerSeries.coeff n V else 0 := fun n =>
    PowerSeries.coeff_trunc _ _ _
  have hdeg : Vt.natDegree = N := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
      rw [hcVt, if_neg (by exact_mod_cast (not_lt.2 (Nat.succ_le_of_lt (by exact_mod_cast hn))))]
    · rw [hcVt, if_pos (Nat.lt_succ_self N)]; exact norm_pos_iff.1 (hCoeffNormEq ▸ hM0)
  have hlead : ‖Vt.leadingCoeff‖ = M := by
    rw [leadingCoeff, hdeg, hcVt, if_pos (Nat.lt_succ_self N), hCoeffNormEq]
  set Tl : PowerSeries P := V - (Vt : PowerSeries P) with hTl
  have hcTl : ∀ n, ‖PowerSeries.coeff n Tl‖ ≤ M' := fun n => by
    rw [hTl, map_sub, Polynomial.coeff_coe, hcVt]
    split_ifs with h
    · simp [hM'0]
    · rw [sub_zero]; exact htail n (by omega)
  set Bad2 : Set P := ⋃ α ∈ (Vt.roots.toFinset : Set P), {s | s ∈ S ∧ ‖s - α‖ < 1} with hBad2
  have hBad2f : Bad2.Finite := by
    refine Set.Finite.biUnion (Vt.roots.toFinset.finite_toSet) fun α _ => ?_
    refine Set.Subsingleton.finite fun s hs s' hs' => ?_
    by_contra hss
    have := hSd s hs.1 s' hs'.1 hss
    have h2 : ‖s - s'‖ < 1 := by
      have e : s - s' = (s - α) + (α - s') := by ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hs.2 (by rw [norm_sub_rev]; exact hs'.2))
    linarith
  obtain ⟨s, hsS, hsB⟩ := (hS.sdiff (hBad.union hBad2f)).nonempty
  rw [Set.mem_union, not_or] at hsB
  have hs0 := hz s hsS hsB.1
  have hroots : ∀ α ∈ Vt.roots, 1 ≤ ‖s - α‖ := fun α hα => by
    by_contra h
    exact hsB.2 (Set.mem_biUnion (x := α) (by simpa using hα) ⟨hsS, not_le.1 h⟩)
  have hpoly : M ≤ ‖Vt.eval s‖ := by
    rw [(IsAlgClosed.splits Vt).eval_eq_prod_roots, norm_mul, hlead]
    exact le_mul_of_one_le_right hM0.le (one_le_norm_prod_sub s _ hroots)
  have hsplit : V = (Vt : PowerSeries P) + Tl := by rw [hTl]; ring
  have hev : evalPowerSeries s V = Vt.eval s + evalPowerSeries s Tl := by
    have := evalPowerSeries_add (coeffTendstoZero_coe Vt) (coeffTendstoZero_sub hV (coeffTendstoZero_coe Vt)) (hS1 s hsS)
    rw [add_sub_cancel, evalPowerSeries_coe] at this; exact this
  have hTs : ‖evalPowerSeries s Tl‖ < ‖Vt.eval s‖ := lt_of_le_of_lt (norm_evalPowerSeries_le hM'0 hcTl (hS1 s hsS))
    (lt_of_lt_of_le hM'M hpoly)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hTs)
  rw [← hev, hs0, norm_zero, max_eq_left hTs.le] at this
  linarith

end

section
variable {P : Type u} [Field P] [IsAlgClosed P] [DecidableEq P]

lemma nodup_roots_sub_C {F : Polynomial P} (hF : 0 < F.natDegree) (hF' : derivative F ≠ 0) {b : P}
    (hb : b ∉ (derivative F).roots.map F.eval) : (F - Polynomial.C b).roots.Nodup := by
  classical
  have hne : F - Polynomial.C b ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C, natDegree_zero] at this; omega
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).1 h
  rw [derivative_sub, derivative_C, sub_zero] at h2
  apply hb
  rw [Multiset.mem_map]
  refine ⟨a, (mem_roots hF').2 h2, ?_⟩
  have := h1; rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this; exact this

lemma card_roots_toFinset_sub_C_eq_natDegree {F : Polynomial P} (hF : 0 < F.natDegree) (hF' : derivative F ≠ 0) {b : P}
    (hb : b ∉ (derivative F).roots.map F.eval) : (F - Polynomial.C b).roots.toFinset.card = F.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_sub_C hF hF' hb), IsAlgClosed.card_roots_eq_natDegree,
    natDegree_sub_C]

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end InfiniteZeroSet
