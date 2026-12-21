module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties

@[expose] public section

section BoundedOnPolydiscSubalgebra

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma toFun_ne_zero_of_isUnitIn (w : SeminormPoint k K) {b : K} (hb : IsUnitIn w.R b) : w.v b ≠ 0 :=
  fun h0 => ((w.supp b hb.1).mp h0) hb

lemma isBoundedOnPolydisc_one (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) : IsBoundedOnPolydisc w ρ (1 : MvPowerSeries σ K) 1 := by
  have := (h.const (w := w) hρ).1 (1 : K) (one_mem _)
  rwa [map_one, w.one] at this

lemma isBoundedOnPolydisc_pow (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero => simpa using isBoundedOnPolydisc_one h w hρ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact h.mul hρ ih hF

def boundedOnPolydisc (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom k K σ)
    (hk : ∀ c : k, IsBoundedOnPolydisc w ρ (τ (algebraMap k K c)) 1) : Subalgebra k K where
  carrier := {f | IsBoundedOnPolydisc w ρ (τ f) 1}
  mul_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a * b)) 1
    rw [map_mul, ← one_mul (1 : ℝ)]; exact h.mul hρ ha hb
  add_mem' {a b} ha hb := by
    show IsBoundedOnPolydisc w ρ (τ (a + b)) 1
    rw [map_add]; exact (h.add hρ ha hb).1
  algebraMap_mem' c := hk c

lemma isBoundedOnPolydisc_inv_of_isUnitIn (h : GaussBoundRules k) (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection τ) {b : K}
    (hb : IsUnitIn w.R b) (hB : IsBoundedOnPolydisc w ρ (τ b) (w.v b)) : IsBoundedOnPolydisc w ρ (τ b⁻¹) (w.v b)⁻¹ := by
  have hc : IsUnitIn w.R (constantCoeff (τ b)) := by rw [hτ b]; exact hb
  have h1 := h.inv hρ hc (by rw [hτ b]; exact hB)
  rw [hτ b] at h1
  have e : τ b⁻¹ = (τ b)⁻¹ :=
    (MvPowerSeries.eq_inv_iff_mul_eq_one (by rw [hτ b]; exact hb.2.1)).mpr
      (by rw [← map_mul, inv_mul_cancel₀ hb.2.1, map_one])
  rw [e]
  exact h1

def awaySubalgebra (S : Subalgebra k K) {j : K} (hj : j ∈ S) : Subalgebra k K where
  carrier := {y | ∃ n : ℕ, j ^ n * y ∈ S}
  mul_mem' {a b} ha hb := by
    obtain ⟨n₁, h₁⟩ := ha; obtain ⟨n₂, h₂⟩ := hb
    refine ⟨n₁ + n₂, ?_⟩
    have := mul_mem h₁ h₂
    rw [pow_add]; convert this using 1; ring
  add_mem' {a b} ha hb := by
    obtain ⟨n₁, h₁⟩ := ha; obtain ⟨n₂, h₂⟩ := hb
    refine ⟨n₁ + n₂, ?_⟩
    have := add_mem (mul_mem (pow_mem hj n₂) h₁) (mul_mem (pow_mem hj n₁) h₂)
    rw [pow_add]; convert this using 1; ring
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact S.algebraMap_mem c⟩

lemma pow_mul_mem_of_le (S : Subalgebra k K) {j : K} (hj : j ∈ S) {a : K} {n M : ℕ} (h : j ^ n * a ∈ S) (hnM : n ≤ M) :
    j ^ M * a ∈ S := by
  have := mul_mem (pow_mem hj (M - n)) h
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnM] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights

end BoundedOnPolydiscSubalgebra

section IntegralElementDenominators

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_pow_mul_mem_of_isIntegral (S : Subalgebra k K) (hS : IsNormal S) {j : K} (hj : j ∈ S) (A₀ : Subalgebra k K)
    (hA : A₀ ≤ awaySubalgebra S hj) {x : K} (hx : IsIntegral A₀ x) : ∃ N : ℕ, j ^ N * x ∈ S := by
  classical
  obtain ⟨p, hpm, hpx⟩ := hx
  set q : Polynomial K := p.map (algebraMap A₀ K) with hqdef
  have hq : q.Monic := hpm.map _
  have hqx : Polynomial.aeval x q = 0 := by
    rw [Polynomial.coe_aeval_eq_eval, hqdef, Polynomial.eval_map]; exact hpx
  have hc : ∀ i, ∃ n : ℕ, j ^ n * q.coeff i ∈ S := fun i => by
    rw [hqdef, Polynomial.coeff_map]; exact hA (p.coeff i).2
  choose nf hnf using hc
  set N := ∑ i ∈ Finset.range (q.natDegree + 1), nf i with hNdef
  have hN : ∀ i < q.natDegree, nf i ≤ N := fun i hi =>
    Finset.single_le_sum (f := nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  set q' := Polynomial.scaleRoots q (j ^ N) with hq'def
  have hq' : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hq
  have hq'x : Polynomial.aeval (j ^ N * x) q' = 0 := by
    have := Polynomial.scaleRoots_aeval_eq_zero (r := j ^ N) hqx
    simpa using this
  have hcoef : ∀ i, q'.coeff i ∈ S := by
    intro i
    rw [hq'def, Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i q.natDegree with hi | hi
    · rw [← pow_mul, mul_comm (q.coeff i)]
      exact pow_mul_mem_of_le S hj (hnf i) (le_trans (hN i hi) (Nat.le_mul_of_pos_right N (by omega)))
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h, hq.coeff_natDegree]; exact one_mem _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _
  have hlift : q' ∈ Polynomial.lifts (algebraMap S K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨q'', hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hq'
  refine ⟨N, hS _ ⟨q'', hmon, ?_⟩⟩
  rw [← Polynomial.eval_map, hmap, ← Polynomial.coe_aeval_eq_eval]
  exact hq'x

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights

end IntegralElementDenominators
