module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MultiplicativeWeight

@[expose] public section

section IntegralElementDenominators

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

end IntegralElementDenominators

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscWeights
universe u
variable (k : Type u) [Field k]

theorem boundedPassesToBlowup_of_gaussBoundRules (h : GaussBoundRules k) : BoundedPassesToBlowup k := by
  refine ⟨?_, ?_⟩
  · intro K _ _ σ _ w ρ τ S y T j hρ hτ hSn hSR hTS hjT hjU hS hT hy hyc f hf
    classical
    have hjS := hTS hjT
    have hk : ∀ c : k, IsBoundedOnPolydisc w ρ (τ (algebraMap k K c)) 1 := fun c => hS _ (S.algebraMap_mem c)
    have hj0 : j ≠ 0 := hjU.2.1
    have hvj : w.v j ≠ 0 := toFun_ne_zero_of_isUnitIn w hjU
    have hjinv : IsBoundedOnPolydisc w ρ (τ j⁻¹) (w.v j)⁻¹ := isBoundedOnPolydisc_inv_of_isUnitIn h w hρ τ hτ hjU (hT j hjT)
    have hA0G : Algebra.adjoin k ((S : Set K) ∪ (fun f => f / j) '' T) ≤ boundedOnPolydisc h w hρ τ hk := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨g, hgT, rfl⟩)
      · exact hS x hx
      · show IsBoundedOnPolydisc w ρ (τ (g / j)) 1
        rw [div_eq_mul_inv, map_mul, ← mul_inv_cancel₀ hvj]
        exact h.mul hρ (hT g hgT) hjinv
    have hA0L : Algebra.adjoin k ((S : Set K) ∪ (fun f => f / j) '' T) ≤ awaySubalgebra S hjS := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨g, hgT, rfl⟩)
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · refine ⟨1, ?_⟩
        have e : j ^ 1 * (g / j) = g := by field_simp
        rw [e]; exact hTS hgT
    have hChartLeBounded : normalizedBlowupChart S T j ≤ boundedOnPolydisc h w hρ τ hk := by
      unfold normalizedBlowupChart GlobalPresentations.normalization
      rw [Algebra.adjoin_le_iff]
      intro x hx
      have hx' : IsIntegral (Algebra.adjoin k ((S : Set K) ∪ (fun f => f / j) '' T)) x := hx
      obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_isIntegral S hSn hjS _ hA0L hx'
      have hxe : τ x = τ (j ^ N * x) * (τ j⁻¹) ^ N := by
        rw [← map_pow, ← map_mul]; congr 1
        rw [mul_comm (j ^ N) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hj0, one_pow, mul_one]
      have hbx : IsBoundedOnPolydisc w ρ (τ x) (1 * ((w.v j)⁻¹) ^ N) := by
        rw [hxe]; exact h.mul hρ (hS _ hN) (isBoundedOnPolydisc_pow h w hρ hjinv N)
      obtain ⟨p, hpm, hpx⟩ := hx'
      show IsBoundedOnPolydisc w ρ (τ x) 1
      refine h.integral (p.map ((τ : K →+* MvPowerSeries σ K).comp (algebraMap _ K))) hρ hbx (hpm.map _)
        (fun i => ?_) ?_
      · rw [Polynomial.coeff_map]; exact hA0G (p.coeff i).2
      · rw [Polynomial.eval_map]
        have h2 := Polynomial.hom_eval₂ p (algebraMap _ K) (τ : K →+* MvPowerSeries σ K) x
        rw [hpx, map_zero] at h2
        exact h2.symm
    obtain ⟨P, hP, rfl⟩ := hy
    have hyG : localizationAt (normalizedBlowupChart S T j) P ≤ boundedOnPolydisc h w hρ τ hk := by
      unfold localizationAt
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨b, hbP, rfl⟩)
      · exact hChartLeBounded hx
      · have hb0 : (b : K) ≠ 0 := fun h0 => hbP (by
          have : b = 0 := Subtype.ext h0
          rw [this]; exact P.zero_mem)
        have hby : (b : K) ∈ localizationAt (normalizedBlowupChart S T j) P := Algebra.subset_adjoin (Or.inl b.2)
        have hbiy : (b : K)⁻¹ ∈ localizationAt (normalizedBlowupChart S T j) P := Algebra.subset_adjoin (Or.inr ⟨b, hbP, rfl⟩)
        have hbUy : IsUnitIn (localizationAt (normalizedBlowupChart S T j) P) b := ⟨hby, hb0, hbiy⟩
        have hv1 : w.v b = 1 := by
          have := hyc.2 b hby
          exact le_antisymm this.1 (not_lt.mp fun hlt => (this.2.mp hlt) hbUy)
        have hbU : IsUnitIn w.R b := ⟨hyc.1 hby, hb0, hyc.1 hbiy⟩
        show IsBoundedOnPolydisc w ρ (τ (b : K)⁻¹) 1
        have := isBoundedOnPolydisc_inv_of_isUnitIn h w hρ τ hτ hbU (by rw [hv1]; exact hChartLeBounded b.2)
        rwa [hv1, inv_one] at this
    exact hyG hf
  · intro K _ _ σ _ w ρ τ y p m hρ hτ hyR hy hp hpU hpB hm hrad
    classical
    obtain ⟨-, n, hn⟩ := hrad
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hn
    have ha' : (a : K) * m = p ^ n := by rw [← ha]; rfl
    have hBm := hy m hm
    have hBa := hy a a.2
    have hprod : IsBoundedOnPolydisc w ρ (τ m * τ a) (w.v p ^ n) := by
      rw [← map_mul, mul_comm, ha', map_pow]; exact isBoundedOnPolydisc_pow h w hρ hpB n
    refine ⟨hBm.1, fun d => ?_⟩
    have hc := h.cancel hρ hBm hBa hprod d 0
    have hrp0 : radiusPow ρ 0 = 1 := by simp [radiusPow]
    rw [coeff_zero_eq_constantCoeff_apply, hτ, hrp0, mul_one] at hc
    have hmR := hyR hm
    have haR := hyR a.2
    have hvp : w.v p ^ n = w.v a * w.v m := by
      rw [← toFun_pow w hpU.1, ← ha', w.mul _ haR _ hmR]
    have hvpn : w.v p ^ n ≠ 0 := pow_ne_zero _ (toFun_ne_zero_of_isUnitIn w hpU)
    have hva : 0 < w.v a := lt_of_le_of_ne (w.nonneg _) (fun h0 => hvpn (by rw [hvp, ← h0, zero_mul]))
    rw [hvp] at hc
    nlinarith

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
