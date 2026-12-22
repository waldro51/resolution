module

public import Desingularization.LogResolution.AdditivePolynomials.PointAtPower
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

section EvaluationContinuity

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma continuous_of_norm_map_eq (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) : Continuous h :=
  AddMonoidHomClass.continuous_of_bound h 1 (fun z => by rw [hh, one_mul])

lemma map_evalSeries_eq_tsum (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) {f : PowerSeries P} (hf : CoeffTendstoZero f) {s : P}
    (hs : ‖s‖ ≤ 1) : h (evalSeries f s) = ∑' m, h (PowerSeries.coeff m f) * h s ^ m := by
  have := ((summable_coeff_mul_pow hf hs).hasSum.map h (continuous_of_norm_map_eq h hh)).tsum_eq
  rw [evalSeries, ← this]
  simp

lemma norm_map_coeff_sub_mul_pow_le (hφ : IsPowerSeriesLift K' N CC D φ₀) (h : P ≃ₐ[k] P) (hh : ∀ z, ‖h z‖ = ‖z‖) {lam : P}
    (hlam0 : lam ≠ 0) (hlamN : lam ∈ N) {t₁ : P}
    (ht₁ : IsGaussPointOver k ((N : Set P) ∪ h '' (N : Set P)) t₁) {s : P} (hs : ‖s‖ ≤ 1)
    (hsd : h s = lam * t₁ / h lam) (x' : CC →+* P) {ρ : ℝ}
    (hρ : ∀ y : CC, ‖x' y - pointAt hφ t₁ ht₁.1.le y‖ ≤ ρ * ‖(y : P)‖) (y : CC)
    (hx'y : x' y = h (pointAt hφ s hs y)) (m : ℕ) :
    ‖h (lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ y)) - lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ y)‖ * ‖lam‖ ^ m
      ≤ ρ * ‖(y : P)‖ := by
  set a := fun m => PowerSeries.coeff m (φ₀ y)
  have hhl : h lam ≠ 0 := by rw [← norm_ne_zero_iff, hh]; exact norm_ne_zero_iff.2 hlam0
  have hlam1 : ‖lam / h lam‖ = 1 := by
    rw [norm_div, hh]; exact div_self (norm_ne_zero_iff.2 hlam0)
  set F : PowerSeries P := PowerSeries.mk fun m => h (a m) * (lam / h lam) ^ m - a m
  have hFc : ∀ m, PowerSeries.coeff m F = h (a m) * (lam / h lam) ^ m - a m := fun m => by
    simp [F]
  have hFle : ∀ m, ‖PowerSeries.coeff m F‖ ≤ ‖a m‖ := fun m => by
    rw [hFc]; refine norm_sub_le_of_le ?_ le_rfl
    rw [norm_mul, norm_pow, hlam1, one_pow, mul_one, hh]
  have hFR : CoeffTendstoZero F := squeeze_zero (fun _ => norm_nonneg _) hFle (coeffTendstoZero_of_isPowerSeriesLift hφ y)
  have hev : evalSeries F t₁ = x' y - pointAt hφ t₁ ht₁.1.le y := by
    rw [hx'y, pointAt_apply, pointAt_apply, map_evalSeries_eq_tsum h hh (coeffTendstoZero_of_isPowerSeriesLift hφ y) hs, hsd, evalSeries, evalSeries,
      ← Summable.tsum_sub _ (summable_coeff_mul_pow (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht₁.1.le)]
    · congr 1; ext m; rw [hFc]
      field_simp
      ring
    · have := (summable_coeff_mul_pow hFR ht₁.1.le).add (summable_coeff_mul_pow (coeffTendstoZero_of_isPowerSeriesLift hφ y) ht₁.1.le)
      refine this.congr fun m => ?_
      rw [hFc]
      field_simp
      ring
  have hmem : ∀ m, PowerSeries.coeff m F ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) := by
    intro m
    have haN : a m ∈ N := (((hφ.1 y).1).1 m).1
    have h1 : a m ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inl haN)
    have h2 : h (a m) ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inr ⟨_, haN, rfl⟩)
    have h3 : lam ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inl hlamN)
    have h4 : h lam ∈ IntermediateField.adjoin k ((N : Set P) ∪ h '' (N : Set P)) :=
      IntermediateField.subset_adjoin k _ (Or.inr ⟨_, hlamN, rfl⟩)
    rw [hFc]
    exact sub_mem (mul_mem h2 (pow_mem (div_mem h3 h4) _)) h1
  have key := norm_coeff_le_norm_evalSeries ht₁ hFR hmem m
  rw [hev] at key
  refine le_trans (le_of_eq ?_) (key.trans (hρ y))
  rw [hFc]
  rw [map_mul, map_pow, map_inv₀, ← norm_pow, ← norm_mul]
  congr 1
  simp only [a]
  have hl : (1 / lam) ^ m * lam ^ m = 1 := by
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hlam0)]
  linear_combination (-(PowerSeries.coeff m (φ₀ y))) * hl

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end EvaluationContinuity

section BinomialNormEstimates

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

lemma sum_choose_mul_pow_eq_sum_add_pow {R : Type*} [CommRing R] (d : ℕ → R) (t t'' : R) {F L M1 : ℕ} (hL : F < L)
    (hM : F < M1) :
    ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with q.1 + q.2 ≤ F,
      ((q.1 + q.2).choose q.1 : R) * d (q.1 + q.2) * t ^ q.1 * t'' ^ q.2 =
    ∑ n ∈ Finset.range (F + 1), d n * (t + t'') ^ n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ => q.1 + q.2) (t := Finset.range (F + 1))
    (fun q hq => by simp only [Finset.mem_filter] at hq; exact Finset.mem_range.2 (by omega))]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_range.1 hn
  have e : {q ∈ {q ∈ Finset.range L ×ˢ Finset.range M1 | q.1 + q.2 ≤ F} | q.1 + q.2 = n} =
      Finset.HasAntidiagonal.antidiagonal n := by
    ext ⟨l, m⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  rw [e, (Commute.all t t'').add_pow' n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [hq, nsmul_eq_mul]; ring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_lt_one_trans {a b c : P} (h1 : ‖a - b‖ < 1) (h2 : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact norm_add_lt_of_lt h1 h2

lemma norm_sum_sub_sum_lt_one {ι : Type*} (s : Finset ι) (f g : ι → P) (h : ∀ i ∈ s, ‖f i - g i‖ < 1) :
    ‖∑ i ∈ s, f i - ∑ i ∈ s, g i‖ < 1 := by
  rw [← Finset.sum_sub_distrib]; exact norm_sum_lt_of_lt _ _ one_pos h

lemma norm_mul_sub_mul_lt_one {a b c : P} (h : ‖a - b‖ < 1) (hc : ‖c‖ ≤ 1) : ‖a * c - b * c‖ < 1 := by
  rw [← sub_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hc) h

lemma norm_pow_le_one {t : P} (ht : ‖t‖ ≤ 1) (n : ℕ) : ‖t ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end BinomialNormEstimates

section FlowResidueComposition

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma isFlowResidue_add_comp (hφ : IsPowerSeriesLift K' N CC D φ₀) (hga : IsLiftedGaAction K' CC D) {t t'' s : P} (ht : ‖t‖ ≤ 1)
    (ht'' : ‖t''‖ ≤ 1) (hs : ‖s‖ ≤ 1) (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hgx : ∀ y : CC, g y = pointAt hφ t ht y) (hgs : g s = t'') :
    IsFlowResidue D (t + t'') (((g : P →ₐ[k] P) : P →+* P).comp (pointAt hφ s hs)) := by
  classical
  intro y hy
  obtain ⟨F, hF⟩ := hga.fin y hy
  obtain ⟨A, hA⟩ := isFlowResidue_pointAt hφ hs y hy
  set M1 := max A (F + 1) with hM1
  have hB : ∀ m, ∃ B, ∀ L, B ≤ L →
      ‖pointAt hφ t ht (D m y) - ∑ l ∈ Finset.range L, (D l (D m y) : P) * t ^ l‖ < 1 :=
    fun m => isFlowResidue_pointAt hφ ht (D m y) (hga.le m y hy).1
  choose B hB using hB
  set L := F + 1 + ∑ m ∈ Finset.range M1, B m with hL
  have hBL : ∀ m ∈ Finset.range M1, B m ≤ L := fun m hm =>
    le_trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) hm) (Nat.le_add_left _ _)
  refine ⟨F + 1, fun M hM => ?_⟩
  have hd1 : ∀ n, ‖(D n y : P)‖ ≤ 1 := fun n => (hga.le n y hy).1
  have ht2 : ‖t + t''‖ ≤ 1 := norm_add_le_of_le ht ht''
  have c1 : ‖g (pointAt hφ s hs y) - ∑ m ∈ Finset.range M1, g (D m y) * t'' ^ m‖ < 1 := by
    have := hA M1 (le_max_left _ _)
    have e : ∑ m ∈ Finset.range M1, g (D m y) * t'' ^ m =
        g (∑ m ∈ Finset.range M1, (D m y : P) * s ^ m) := by
      simp [map_sum, map_mul, map_pow, hgs]
    rw [e, ← map_sub, hg]; exact this
  have c2 : ‖∑ m ∈ Finset.range M1, g (D m y) * t'' ^ m -
      ∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, (D l (D m y) : P) * t ^ l * t'' ^ m‖ < 1 := by
    refine norm_sum_sub_sum_lt_one _ _ _ fun m hm => ?_
    rw [← Finset.sum_mul, hgx]
    exact norm_mul_sub_mul_lt_one (hB m L (hBL m hm)) (norm_pow_le_one ht'' m)
  set T : ℕ × ℕ → P := fun q => ((q.1 + q.2).choose q.1 : P) * (D (q.1 + q.2) y : P) * t ^ q.1 * t'' ^ q.2
    with hT
  have c3 : ‖∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, (D l (D m y) : P) * t ^ l * t'' ^ m -
      ∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, T (l, m)‖ < 1 := by
    refine norm_sum_sub_sum_lt_one _ _ _ fun m _ => norm_sum_sub_sum_lt_one _ _ _ fun l _ => ?_
    have hi := hga.iter l m y hy
    have hi' : ‖(D l (D m y) : P) - ((l + m).choose l : P) * (D (l + m) y : P)‖ < 1 := by
      simpa using hi
    have e : (D l (D m y) : P) * t ^ l * t'' ^ m - T (l, m) =
        ((D l (D m y) : P) - ((l + m).choose l : P) * (D (l + m) y : P)) * (t ^ l * t'' ^ m) := by
      simp only [hT]; ring
    rw [e, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) hi'
    rw [norm_mul]; exact mul_le_one₀ (norm_pow_le_one ht l) (norm_nonneg _) (norm_pow_le_one ht'' m)
  have e4 : ∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, T (l, m) =
      ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with q.1 + q.2 ≤ F, T q +
      ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with ¬ (q.1 + q.2 ≤ F), T q := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_product_right]
  have hbin : ∑ q ∈ (Finset.range L ×ˢ Finset.range M1) with q.1 + q.2 ≤ F, T q =
      ∑ n ∈ Finset.range (F + 1), (D n y : P) * (t + t'') ^ n :=
    sum_choose_mul_pow_eq_sum_add_pow (fun n => (D n y : P)) t t'' (by omega) (by omega)
  have c4 : ‖∑ m ∈ Finset.range M1, ∑ l ∈ Finset.range L, T (l, m) -
      ∑ n ∈ Finset.range (F + 1), (D n y : P) * (t + t'') ^ n‖ < 1 := by
    rw [e4, hbin, add_sub_cancel_left]
    refine norm_sum_lt_of_lt _ _ one_pos fun q hq => ?_
    simp only [Finset.mem_filter] at hq
    simp only [hT]
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := IsUltrametricDist.norm_natCast_le_one P ((q.1 + q.2).choose q.1)
    have h2 := hF (q.1 + q.2) (by omega)
    have h3 := norm_pow_le_one ht q.1
    have h4 := norm_pow_le_one ht'' q.2
    calc _ ≤ 1 * ‖(D (q.1 + q.2) y : P)‖ * 1 * 1 := by gcongr
      _ < 1 := by simpa using h2
  have c5 : ‖∑ n ∈ Finset.range (F + 1), (D n y : P) * (t + t'') ^ n -
      ∑ n ∈ Finset.range M, (D n y : P) * (t + t'') ^ n‖ < 1 := by
    rw [← Finset.sum_range_add_sum_Ico _ hM, sub_add_cancel_left, norm_neg]
    refine norm_sum_lt_of_lt _ _ one_pos fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one ht2 n)) (hF n (by omega))
  show ‖g (pointAt hφ s hs y) - _‖ < 1
  exact norm_sub_lt_one_trans c1 (norm_sub_lt_one_trans c2 (norm_sub_lt_one_trans c3 (norm_sub_lt_one_trans c4 c5)))

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end FlowResidueComposition

section IsometricAlgEquivExtension

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [Algebra k P]

lemma exists_isometric_algEquiv_extend {N : Subfield P} {CC : Subring P} (hCN : CC ≤ N.toSubring)
    (univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
      (∀ g, ‖x g‖ = ‖(g : P)‖) →
      (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
      ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z)
    (hkC : ∀ c : k, algebraMap k P c ∈ CC) (x : CC →+* P) (hx : ∀ y : CC, ‖x y‖ = ‖(y : P)‖)
    (hxk : ∀ c : k, x ⟨_, hkC c⟩ = algebraMap k P c) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ y : CC, g y = x y := by
  classical
  set M := Subfield.closure (CC : Set P)
  let ι : CC →+* M :=
    { toFun := fun y => ⟨y, Subfield.subset_closure y.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra CC M := ι.toAlgebra
  have hι : ∀ y : CC, ((algebraMap CC M y : M) : P) = y := fun _ => rfl
  have hinjι : Function.Injective (algebraMap CC M) := fun a b h => by
    apply Subtype.ext; rw [← hι a, ← hι b, h]
  have : FaithfulSMul CC M := (faithfulSMul_iff_algebraMap_injective CC M).2 hinjι
  have hsurj : ∀ z : M, ∃ a b : CC, z = algebraMap CC M a / algebraMap CC M b := by
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 z.2
    rw [Subring.closure_eq] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by simp [hι, hab])⟩
  have : IsFractionRing CC M := IsFractionRing.of_field CC M hsurj
  have hinj : Function.Injective x := fun a b h => by
    apply Subtype.ext
    have : ‖x (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    rw [hx] at this
    simpa [sub_eq_zero] using this
  let xl : M →+* P := IsFractionRing.lift hinj
  have hxl : ∀ y : CC, xl (algebraMap CC M y) = x y := IsFractionRing.lift_algebraMap hinj
  have hMN : M ≤ N := Subfield.closure_le.2 fun z hz => hCN hz
  have hnorm : ∀ z : M, ‖xl z‖ = ‖(z : P)‖ := by
    intro z
    obtain ⟨a, b, rfl⟩ := hsurj z
    rw [map_div₀, hxl, hxl, norm_div, hx, hx]
    simp [hι, norm_div]
  have hk : ∀ (c : k) (h : algebraMap k P c ∈ M), xl ⟨_, h⟩ = algebraMap k P c := by
    intro c h
    have : (⟨_, h⟩ : M) = algebraMap CC M ⟨_, hkC c⟩ := Subtype.ext rfl
    rw [this, hxl, hxk]
  obtain ⟨g, hg, hgx⟩ := univ M xl hMN (fun c => Subfield.subset_closure (hkC c)) hnorm hk
  exact ⟨g, hg, fun y => by rw [← hι y, hgx, hxl]⟩

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end IsometricAlgEquivExtension

section IsometricAlgEquivNearPoint

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P] {K' N : Subfield P} {CC : Subring P} {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}
  {r : ℕ} {a : Fin r → P}

lemma norm_symm_apply_eq (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖) (z : P) : ‖g.symm z‖ = ‖z‖ := by
  rw [← hg, AlgEquiv.apply_symm_apply]

lemma norm_pointAt_eq (hφ : IsPowerSeriesLift K' N CC D φ₀) {t : P} (ht : IsGaussPointOver k (N : Set P) t) (y : CC) :
    ‖pointAt hφ t ht.1.le y‖ = ‖(y : P)‖ := by
  refine le_antisymm (norm_pointAt_le hφ ht.1.le y) ?_
  have h := norm_coeff_le_norm_evalSeries ht (coeffTendstoZero_of_isPowerSeriesLift hφ y)
    (fun j => IntermediateField.subset_adjoin k _ (((hφ.1 y).1).1 j).1) 0
  rwa [(hφ.1 y).2] at h

lemma isGoodPoint_comp (hφ : IsPowerSeriesLift K' N CC D φ₀) (g : P ≃ₐ[k] P) (hg : ∀ z, ‖g z‖ = ‖z‖) {t s : P}
    (ht : ‖t‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hgx : ∀ y : CC, g y = pointAt hφ t ht y) :
    IsGoodPoint K' CC (((g : P →ₐ[k] P) : P →+* P).comp (pointAt hφ s hs)) := by
  obtain ⟨c, hc1, hc⟩ := hφ.2.2
  refine ⟨fun y => ?_, max c 0, max_lt hc1 one_pos, fun y hy => ?_⟩
  · show ‖g (pointAt hφ s hs y)‖ ≤ _
    rw [hg]
    exact norm_pointAt_le hφ hs y
  · show ‖g (pointAt hφ s hs y) - y‖ ≤ _
    have e : g (pointAt hφ s hs y) - y = g (pointAt hφ s hs y - y) + (g y - y) := by
      rw [map_sub]; ring
    rw [e, hgx]
    exact norm_add_le_of_le (by rw [hg]; exact norm_pointAt_sub_le hφ hs hc y hy) (norm_pointAt_sub_le hφ ht hc y hy)

lemma exists_isometric_algEquiv_near_pointAt_add (hφ : IsPowerSeriesLift K' N CC D φ₀) (hga : IsLiftedGaAction K' CC D) (haff : IsAffinoidGenerated K' CC a)
    (hCN : CC ≤ N.toSubring)
    (univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
      (∀ g, ‖x g‖ = ‖(g : P)‖) →
      (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
      ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z)
    (hkC : ∀ c : k, algebraMap k P c ∈ CC) (hfixk : ∀ c : k, φ₀ ⟨_, hkC c⟩ = PowerSeries.C (algebraMap k P c))
    {lam : P} (hlam0 : lam ≠ 0) (hlamC : lam ∈ CC) (hfixlam : φ₀ ⟨lam, hlamC⟩ = PowerSeries.C lam)
    {t t'' : P} (ht : IsGaussPointOver k (N : Set P) t) (ht'' : ‖t''‖ = 1) (ht2 : ‖t + t''‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ y : CC, g y = pointAt hφ t ht.1.le y) ∧
      ∃ (s : P) (hs : ‖s‖ ≤ 1), s = g.symm (lam * t'') / lam ∧
        ∃ ρ, ρ < 1 ∧ ∀ y : CC, ‖g (pointAt hφ s hs y) - pointAt hφ (t + t'') ht2 y‖ ≤ ρ * ‖(y : P)‖ := by
  have hxk : ∀ c : k, pointAt hφ t ht.1.le ⟨_, hkC c⟩ = algebraMap k P c := fun c => by
    rw [pointAt_apply, hfixk, evalSeries_C]
  obtain ⟨g, hg, hgx⟩ := exists_isometric_algEquiv_extend hCN univ hkC (pointAt hφ t ht.1.le) (norm_pointAt_eq hφ ht) hxk
  have hglam : g lam = lam := by
    have h := hgx ⟨lam, hlamC⟩
    rw [pointAt_apply, hfixlam, evalSeries_C] at h
    exact h
  set s := g.symm (lam * t'') / lam with hsdef
  have hs : ‖s‖ ≤ 1 := by
    rw [hsdef, norm_div, norm_symm_apply_eq g hg, norm_mul, ht'', mul_one, div_self (norm_ne_zero_iff.2 hlam0)]
  have hgs : g s = t'' := by
    rw [hsdef, map_div₀, AlgEquiv.apply_symm_apply, hglam, mul_div_cancel_left₀ _ hlam0]
  refine ⟨g, hg, hgx, s, hs, rfl, ?_⟩
  have h1 := isGoodPoint_comp hφ g hg ht.1.le hs hgx
  have h2 := isGoodPoint_pointAt hφ ht2 (t := t + t'')
  have r1 := isFlowResidue_add_comp hφ hga ht.1.le ht''.le hs g hg hgx hgs
  have r2 := isFlowResidue_pointAt hφ ht2 (t := t + t'')
  obtain ⟨ρ, hρ1, hρ⟩ := exists_lt_one_norm_sub_le_of_isGoodPoint haff h1 h2 (norm_sub_lt_one_of_isFlowResidue haff r1 r2)
  exact ⟨ρ, hρ1, fun y => hρ y⟩

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end IsometricAlgEquivNearPoint

section MonomialSumEvaluation

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [Field P]

lemma coeff_sum_monomial_fin {n : ℕ} (f : Fin n → P) (i : Fin n) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (f j)).coeff i = f i := by
  classical
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_monomial_apply, if_neg (fun h => hj (Fin.ext h))]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma coeff_sum_monomial_fin_mem {n : ℕ} (f : Fin n → P) (A : Subfield P) (hf : ∀ j, f j ∈ A) (i : ℕ) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (f j)).coeff i ∈ A := by
  rw [Polynomial.finsetSum_coeff]
  refine sum_mem fun j _ => ?_
  rw [Polynomial.coeff_monomial_apply]
  split_ifs
  · exact hf j
  · exact zero_mem _

lemma eval_sum_monomial_fin {n : ℕ} (f : Fin n → P) (z : P) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (f j)).eval z = ∑ j, f j * z ^ (j : ℕ) := by
  simp [Polynomial.eval_finsetSum]

end

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_mul_pow_le_norm_double_sum {N : Set P} {t t'' lam : P} (ht : IsGaussPointOver k N t)
    (ht'' : IsGaussPointOver k (N ∪ {t}) t'') (hlam : lam ∈ N) {n : ℕ} (c : Fin n → Fin n → P)
    (hc : ∀ m l, c m l ∈ N) (m l : Fin n) :
    ‖c m l‖ * ‖lam‖ ^ ((m : ℕ) + l) ≤
      ‖∑ m', ∑ l', c m' l' * (lam * t) ^ (m' : ℕ) * (lam * t'') ^ (l' : ℕ)‖ := by
  set A := IntermediateField.adjoin k (N ∪ {t})
  set A₀ := IntermediateField.adjoin k N
  let e : Fin n → P := fun l' => ∑ m', c m' l' * lam ^ ((m' : ℕ) + l') * t ^ (m' : ℕ)
  have hsum : ∑ m', ∑ l', c m' l' * (lam * t) ^ (m' : ℕ) * (lam * t'') ^ (l' : ℕ) =
      ∑ l', e l' * t'' ^ (l' : ℕ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [mul_pow, mul_pow, pow_add]
    ring
  have hA : ∀ x ∈ N, x ∈ A := fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx)
  have htA : t ∈ A := IntermediateField.subset_adjoin k _ (Or.inr rfl)
  have he : ∀ l', e l' ∈ A := fun l' =>
    sum_mem fun m' _ => mul_mem (mul_mem (hA _ (hc m' l')) (pow_mem (hA _ hlam) _)) (pow_mem htA _)
  have h1 := ht''.2 _ (coeff_sum_monomial_fin_mem e A.toSubfield he) l
  rw [coeff_sum_monomial_fin, eval_sum_monomial_fin, ← hsum] at h1
  let f : Fin n → P := fun m' => c m' l * lam ^ ((m' : ℕ) + l)
  have hf : ∀ m', f m' ∈ A₀ := fun m' =>
    mul_mem (IntermediateField.subset_adjoin k _ (hc m' l))
      (pow_mem (IntermediateField.subset_adjoin k _ hlam) _)
  have h2 := ht.2 _ (coeff_sum_monomial_fin_mem f A₀.toSubfield hf) m
  rw [coeff_sum_monomial_fin, eval_sum_monomial_fin] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq_of_le ?_ h1))
  · simp [f, norm_mul, norm_pow]
  · rfl

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CompleteSpace P] {K' N : Subfield P} {CC : Subring P}
  {D : ℕ → CC → CC} {φ₀ : CC →+* PowerSeries P}

lemma not_exists_lt_one_norm_pointAt_sub_le (hφ : IsPowerSeriesLift K' N CC D φ₀) (hCN : CC ≤ N.toSubring) (η : K →ₐ[k] P)
    (hnn : HasConstantResidueOnNullArcs η (K' : Set P) CC) (hga : IsLiftedGaAction K' CC D) {u : P} (hu : IsGaussPointOver k (N : Set P) u)
    (hL : ∀ g, η g ∈ CC) :
    ¬ ∃ c, c < 1 ∧ ∀ g, ‖pointAt hφ u hu.1.le ⟨η g, hL g⟩ - η g‖ ≤ c * ‖η g‖ := by
  rintro ⟨c, hc1, hc⟩
  have H := hnn φ₀ (fun y => ⟨⟨fun m => ⟨Subfield.mem_top _, (((hφ.1 y).1).1 m).2⟩, ((hφ.1 y).1).2⟩,
    (hφ.1 y).2⟩) hφ.2.2 ⟨c, hc1, fun y hy m hm => ?_⟩
  · obtain ⟨m, x, hm, hx1, hDx⟩ := hga.ne
    have h1 := H x hx1 m hm
    have h2 := hφ.2.1 x hx1 m
    have : ‖(D m x : P)‖ < 1 := by
      have e : (D m x : P) = PowerSeries.coeff m (φ₀ x) - (PowerSeries.coeff m (φ₀ x) - D m x) := by
        ring
      rw [e]
      exact norm_sub_lt_of_lt h1 h2
    linarith
  · obtain ⟨g, hg⟩ := hy
    have hyg : y = ⟨η g, hL g⟩ := Subtype.ext hg.symm
    refine (norm_coeff_le_norm_pointAt_sub hφ hCN hu y m hm).trans ?_
    subst hyg
    exact hc g

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end MonomialSumEvaluation

section Arc

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped NNReal

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  (S : ValuedFieldEmbeddingSetting k K v p)

noncomputable def codRestrictEmbedding : K →+* S.affinoidRing := S.η.toRingHom.codRestrict S.affinoidRing S.hL

lemma coe_codRestrictEmbedding (g : K) : ((codRestrictEmbedding S g : S.affinoidRing) : S.P) = S.η g := rfl

lemma coefficientField_le_affinoidRing : S.K'.toSubring ≤ S.affinoidRing := S.aff.2.2.1

lemma algebraMap_mem_affinoidRing (c : k) : algebraMap k S.P c ∈ S.affinoidRing := coefficientField_le_affinoidRing S (S.le₁ (S.P₀_k c))

lemma scalar_mem_affinoidRing : S.lam ∈ S.affinoidRing := coefficientField_le_affinoidRing S (S.le₁ S.lam_mem.1)

lemma scalar_mem_ambientSubfield : S.lam ∈ S.N := S.le₂ (scalar_mem_affinoidRing S)

variable {S}

noncomputable def arcRingHom (φ₀ : S.affinoidRing →+* PowerSeries S.P) : K →+* PowerSeries S.P :=
  ((PowerSeries.rescale S.lam⁻¹ : PowerSeries S.P →+* PowerSeries S.P)).comp (φ₀.comp (codRestrictEmbedding S))

lemma coeff_arcRingHom (φ₀ : S.affinoidRing →+* PowerSeries S.P) (g : K) (m : ℕ) :
    PowerSeries.coeff m (arcRingHom φ₀ g) = S.lam⁻¹ ^ m * PowerSeries.coeff m (φ₀ (codRestrictEmbedding S g)) := by
  simp [arcRingHom, PowerSeries.coeff_rescale]

noncomputable def arc (φ₀ : S.affinoidRing →+* PowerSeries S.P)
    (hfix : ∀ c : k, φ₀ ⟨_, algebraMap_mem_affinoidRing S c⟩ = PowerSeries.C (algebraMap k S.P c)) :
    K →ₐ[k] PowerSeries S.P :=
  { arcRingHom φ₀ with
    commutes' := fun c => by
      ext m
      have e : codRestrictEmbedding S (algebraMap k K c) = ⟨_, algebraMap_mem_affinoidRing S c⟩ := Subtype.ext (by simp [coe_codRestrictEmbedding])
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe]
      rw [coeff_arcRingHom, e, hfix, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs with h
      · subst h; simp
      · simp }

lemma arc_apply (φ₀ : S.affinoidRing →+* PowerSeries S.P) hfix (g : K) : arc φ₀ hfix g = arcRingHom φ₀ g := rfl

lemma norm_coeff_arc_mul_pow (φ₀ : S.affinoidRing →+* PowerSeries S.P) hfix (g : K) (m : ℕ) :
    ‖PowerSeries.coeff m (arc φ₀ hfix g)‖ * ‖S.lam‖ ^ m = ‖PowerSeries.coeff m (φ₀ (codRestrictEmbedding S g))‖ := by
  rw [arc_apply, coeff_arcRingHom, norm_mul, norm_pow, norm_inv]
  have : ‖S.lam‖ ≠ 0 := norm_ne_zero_iff.2 S.lam_mem.2
  rw [← one_div, mul_right_comm, one_div_pow, one_div_mul_cancel (pow_ne_zero _ this), one_mul]

lemma arcPoint_arc (φ₀ : S.affinoidRing →+* PowerSeries S.P) hfix (b : S.P) (g : K) :
    arcPoint (arc φ₀ hfix) b g = evalSeries (φ₀ (codRestrictEmbedding S g)) (b / S.lam) := by
  unfold arcPoint evalSeries
  congr 1; ext m
  rw [arc_apply, coeff_arcRingHom, div_pow]
  ring

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end Arc

section ArcEmbedding

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped NNReal

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  {S : ValuedFieldEmbeddingSetting k K v p} [CompleteSpace S.P] {φ₀ : S.affinoidRing →+* PowerSeries S.P}
  (hφ : IsPowerSeriesLift S.K' S.N S.affinoidRing S.D φ₀)

omit [CompleteSpace S.P] in
lemma embedding_ne_zero (g : K) (hg : g ≠ 0) : S.η g ≠ 0 := (map_ne_zero S.η).2 hg

variable (S) in
lemma exists_isGaussPointOver_ambientSubfield : ∃ u, IsGaussPointOver k (S.N : Set S.P) u :=
  exists_isGaussPointOver_of_hasGaussPoints S.bigN (card_le_card_add_alephZero _)

include hφ

lemma lift_algebraMap_eq_C (c : k) : φ₀ ⟨_, algebraMap_mem_affinoidRing S c⟩ = PowerSeries.C (algebraMap k S.P c) := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
  exact lift_eq_C_of_mem_perfect_subfield hφ S.le₂ (coefficientField_le_affinoidRing S) hu S.scal.1 S.le₁ _ (S.P₀_k c)

lemma lift_scalar_eq_C : φ₀ ⟨_, scalar_mem_affinoidRing S⟩ = PowerSeries.C S.lam := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
  exact lift_eq_C_of_mem_perfect_subfield hφ S.le₂ (coefficientField_le_affinoidRing S) hu S.scal.1 S.le₁ _ S.lam_mem.1

lemma norm_coeff_lt_norm_embedding (g : K) (hg : g ≠ 0) (m : ℕ) (hm : 0 < m) :
    ‖PowerSeries.coeff m (φ₀ (codRestrictEmbedding S g))‖ < ‖S.η g‖ := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
  obtain ⟨e, c, hc, h⟩ := S.const g hg
  exact norm_coeff_lt_of_norm_pow_sub_lt hφ S.le₂ (coefficientField_le_affinoidRing S) hu (y := codRestrictEmbedding S g) (embedding_ne_zero g hg) e c hc h m hm

lemma norm_pointAt_embedding {t : S.P} (ht : ‖t‖ ≤ 1) (g : K) : ‖pointAt hφ t ht (codRestrictEmbedding S g)‖ = ‖S.η g‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
    have h := norm_pointAt_sub_lt hφ S.le₂ hu (y := codRestrictEmbedding S g) (embedding_ne_zero g hg)
      (fun m hm => norm_coeff_lt_norm_embedding hφ g hg m hm) ht
    rw [coe_codRestrictEmbedding] at h
    have e : pointAt hφ t ht (codRestrictEmbedding S g) = S.η g + (pointAt hφ t ht (codRestrictEmbedding S g) - S.η g) := by ring
    rw [e]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h) |>.trans
      (max_eq_left h.le)

lemma isConvergentArc : IsConvergentArc S.η (arc φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ where
  pos := norm_pos_iff.2 S.lam_mem.2
  const g := by rw [arc_apply, coeff_arcRingHom, pow_zero, one_mul, (hφ.1 _).2, coe_codRestrictEmbedding]
  conv g := by
    simp_rw [norm_coeff_arc_mul_pow]; exact coeffTendstoZero_of_isPowerSeriesLift hφ _
  coeff_mul_pow_degree_lt g hg m hm := by rw [norm_coeff_arc_mul_pow]; exact norm_coeff_lt_norm_embedding hφ g hg m hm

lemma isNonNullArc : IsNonNullArc S.η (arc φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
  refine ⟨S.lam * u, by rw [norm_mul, hu.1, mul_one], fun ⟨c, hc1, hc⟩ => ?_⟩
  refine not_exists_lt_one_norm_pointAt_sub_le hφ S.le₂ S.η S.nn S.ga hu S.hL ⟨c, hc1, fun g => ?_⟩
  have := hc g
  rwa [arcPoint_arc, mul_div_cancel_left₀ _ S.lam_mem.2] at this

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end ArcEmbedding

section ArcGroupLaw

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open scoped NNReal

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {p : ℕ} [Fact p.Prime]
  {S : ValuedFieldEmbeddingSetting k K v p} [CompleteSpace S.P] {φ₀ : S.affinoidRing →+* PowerSeries S.P}
  (hφ : IsPowerSeriesLift S.K' S.N S.affinoidRing S.D φ₀)
include hφ

lemma arcGroupLawAt : ArcGroupLawAt S.η (arc φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ := by
  obtain ⟨u, hu⟩ := exists_isGaussPointOver_ambientSubfield S
  obtain ⟨t'', ht''⟩ := exists_isGaussPointOver_of_hasGaussPoints S.bigN (card_union_le_card_add_alephZero (card_singleton_le_card_add_alephZero (S.N : Set S.P) u))
  have ht2 : ‖u + t''‖ ≤ 1 := norm_add_le_of_le hu.1.le ht''.1.le
  obtain ⟨g, hg, hgx, s, hs, hsd, ρ, hρ1, hρ⟩ := exists_isometric_algEquiv_near_pointAt_add hφ S.ga S.aff S.le₂ S.univ (algebraMap_mem_affinoidRing S)
    (lift_algebraMap_eq_C hφ) S.lam_mem.2 (scalar_mem_affinoidRing S) (lift_scalar_eq_C hφ) hu ht''.1 ht2
  refine ⟨S.lam * u, S.lam * t'', g, ?_, hg, ?_, ?_⟩
  · refine ⟨by rw [norm_mul, hu.1, mul_one], by rw [norm_mul, ht''.1, mul_one], fun n a m l => ?_⟩
    exact norm_mul_pow_le_norm_double_sum hu ht'' (scalar_mem_ambientSubfield S) (fun m l => S.η (a m l))
      (fun m l => S.le₂ (S.hL _)) m l
  · intro h
    rw [arcPoint_arc, mul_div_cancel_left₀ _ S.lam_mem.2, ← pointAt_apply hφ hu.1.le, ← hgx, coe_codRestrictEmbedding]
  · refine ⟨ρ, hρ1, fun h => ?_⟩
    simp only []
    rw [arcPoint_arc, arcPoint_arc, ← mul_add, mul_div_cancel_left₀ _ S.lam_mem.2, ← pointAt_apply hφ ht2,
      ← hsd, ← pointAt_apply hφ hs, norm_pointAt_embedding hφ ht2]
    have := hρ (codRestrictEmbedding S h)
    rwa [coe_codRestrictEmbedding] at this

lemma exists_isStabilizedWithin (h : S.P ≃ₐ[k] S.P) (hiso : IsIsometryFixing (S.η.fieldRange : Set S.P) h) :
    ∃ c : ℝ, c < 1 ∧ IsStabilizedWithin S.η (arc φ₀ (lift_algebraMap_eq_C hφ)) ‖S.lam‖ h c := by
  have hh := hiso.1
  obtain ⟨t₁, ht₁⟩ := exists_isGaussPointOver_of_hasGaussPoints S.bigN (card_union_le_card_add_alephZero (card_image_le_card_add_alephZero (S.N : Set S.P) h))
  set s := h.symm (S.lam * t₁) / S.lam with hsdef
  have hs : ‖s‖ ≤ 1 := by
    rw [hsdef, norm_div, norm_symm_apply_eq h hh, norm_mul, ht₁.1, mul_one, div_self (norm_ne_zero_iff.2 S.lam_mem.2)]
  have hsd : h s = S.lam * t₁ / h S.lam := by rw [hsdef, map_div₀, AlgEquiv.apply_symm_apply]
  obtain ⟨x', hx'g, hx'e, hx'r⟩ := S.act h hiso s hs (pointAt hφ s hs) (isGoodPoint_pointAt hφ hs) (isFlowResidue_pointAt hφ hs)
  have hls : S.lam * s = h.symm (S.lam * t₁) := by
    rw [hsdef]; field_simp [S.lam_mem.2]
  have ht1eq : h (S.lam * s) / S.lam = t₁ := by
    rw [hls, AlgEquiv.apply_symm_apply, mul_div_cancel_left₀ _ S.lam_mem.2]
  rw [ht1eq] at hx'r
  obtain ⟨ρ, hρ1, hρ⟩ := exists_lt_one_norm_sub_le_of_isGoodPoint S.aff hx'g (isGoodPoint_pointAt hφ ht₁.1.le)
    (norm_sub_lt_one_of_isFlowResidue S.aff hx'r (isFlowResidue_pointAt hφ ht₁.1.le))
  refine ⟨ρ, hρ1, fun g m => ?_⟩
  have := norm_map_coeff_sub_mul_pow_le hφ h hh S.lam_mem.2 (scalar_mem_ambientSubfield S) ht₁ hs hsd x' hρ (codRestrictEmbedding S g) (hx'e g) m
  rw [arc_apply, coeff_arcRingHom]
  rwa [coe_codRestrictEmbedding] at this

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

end ArcGroupLaw

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.GaussPointExtension

attribute [local instance] ValuedFieldEmbeddingSetting.nf ValuedFieldEmbeddingSetting.um ValuedFieldEmbeddingSetting.alg ValuedFieldEmbeddingSetting.chp

theorem arcDatumOfPFiniteOfBoundedDerivations_of_existsPowerSeriesLift {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLift : ExistsPowerSeriesLift.{u} p) : ArcDatumOfPFiniteOfBoundedDerivations k p := by
  intro K _ _ v _ _ hS
  obtain ⟨S⟩ := hS
  have : CompleteSpace S.P := completeSpace_of_sphericallyComplete S.big.sph
  obtain ⟨φ₀, hφ⟩ := hLift S.P S.P₀ S.K' S.N S.affinoidRing S.r S.gen S.j S.u S.D S.scal S.le₁ S.closedK
    S.closedN S.le₂ S.opb S.aff S.ga
  refine ⟨S.P, S.nf, S.um, S.alg, inferInstance, S.chp, S.η, arc φ₀ (lift_algebraMap_eq_C hφ), ‖S.lam‖,
    S.η.fieldRange, S.N, 0, S.big, S.iso, isConvergentArc hφ, isNonNullArc hφ, arcGroupLawAt hφ, le_rfl, ?_, ?_, S.tens,
    ?_, ?_, fun h hiso => exists_isStabilizedWithin hφ h hiso⟩
  · intro x hx
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact S.le₂ (S.hL g)
  · rintro x ⟨y, hy, rfl⟩
    simpa [iterateFrobenius_def] using hy
  · refine ⟨0, zero_lt_one, fun g m _ => ⟨PowerSeries.coeff m (arc φ₀ (lift_algebraMap_eq_C hφ) g), ?_, by simp⟩⟩
    refine (le_sup_right : frobeniusPowImage p 0 S.N ≤ _)
      ⟨PowerSeries.coeff m (arc φ₀ (lift_algebraMap_eq_C hφ) g), ?_, by simp⟩
    rw [arc_apply, coeff_arcRingHom]
    exact mul_mem (pow_mem (inv_mem (scalar_mem_ambientSubfield S)) _) (((hφ.1 _).1).1 m).1
  · refine ⟨S.small.1, lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) S.small.2⟩
    rintro x (hx | ⟨⟨g, m⟩, rfl⟩)
    · obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      exact S.le₂ (S.hL g)
    · show PowerSeries.coeff m (arc φ₀ (lift_algebraMap_eq_C hφ) g) ∈ S.N
      rw [arc_apply, coeff_arcRingHom]
      exact mul_mem (pow_mem (inv_mem (scalar_mem_ambientSubfield S)) _) (((hφ.1 _).1).1 m).1

end Desingularization.LogResolution.AnalyticFrames
