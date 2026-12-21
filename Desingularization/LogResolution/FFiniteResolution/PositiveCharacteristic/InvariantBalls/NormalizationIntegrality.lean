module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties

@[expose] public section

section IsUnitInDivision

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_of_mul_left {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) :
    IsUnitIn R a := by
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hb h.2.2

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {a : K} (ha : IsUnitIn R a) : IsUnitIn R' a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem div_mul_div_cancel {a b c : K} (hb : b ≠ 0) : a / b * (b / c) = a / c := by
  rw [div_mul_div_comm, mul_comm a b, mul_div_mul_left _ _ hb]

theorem isUnitIn_div_trans {R : Subalgebra k K} {a b c : K} (h1 : IsUnitIn R (a / b)) (h2 : IsUnitIn R (b / c)) (hb : b ≠ 0) :
    IsUnitIn R (a / c) := by
  rw [← div_mul_div_cancel hb]; exact isUnitIn_mul h1 h2

theorem apply_zero (w : SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isUnitIn_of_apply_ne_zero {w : SeminormPoint k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra h'; exact h ((w.supp x hx).2 h')

theorem apply_ne_zero_of_isUnitIn {w : SeminormPoint k K} {x : K} (h : IsUnitIn w.R x) : w.v x ≠ 0 := fun h0 => ((w.supp x h.1).1 h0) h

theorem apply_pos_of_isUnitIn {w : SeminormPoint k K} {x : K} (h : IsUnitIn w.R x) : 0 < w.v x :=
  lt_of_le_of_ne (w.nonneg x) (apply_ne_zero_of_isUnitIn h).symm

theorem apply_neg_one_le_one (w : SeminormPoint k K) : w.v (-1) ≤ 1 := by
  have := w.triv (-1); simpa using this

theorem apply_pow (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem apply_sum_le (w : SeminormPoint k K) {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M) : w.v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply_zero, hM]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs : ∑ i ∈ s, f i ∈ w.R := w.R.sum_mem (fun i hi => (h2 i hi).1)
    exact (w.add _ h1.1 _ hs).trans (max_le h1.2 (ih h2))

theorem apply_ne_zero_of_support_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x ≠ 0 := by
  apply apply_ne_zero_of_isUnitIn
  rw [hw]; exact ⟨trivial, hx, trivial⟩

theorem apply_mul_of_support_eq_top {w : SeminormPoint k K} (hw : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [hw]; trivial) y (by rw [hw]; trivial)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end IsUnitInDivision

section NormalizationIntegrality

open scoped BigOperators
open Polynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_mono {A A' : Subalgebra k K} (h : A ≤ A') {x : K} (hx : IsIntegral A x) :
    IsIntegral A' x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem isIntegral_of_mem_normalization {A : Subalgebra k K} {x : K} (hx : x ∈ GlobalPresentations.normalization A) :
    IsIntegral A x := by
  have hle : GlobalPresentations.normalization A ≤ (integralClosure A K).restrictScalars k := by
    refine Algebra.adjoin_le ?_
    intro y hy
    exact hy
  exact hle hx

theorem mem_normalization_of_isIntegral {A : Subalgebra k K} {x : K} (hx : IsIntegral A x) : x ∈ GlobalPresentations.normalization A :=
  Algebra.subset_adjoin hx

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun a ha =>
  mem_normalization_of_isIntegral (isIntegral_algebraMap (R := A) (A := K) (x := ⟨a, ha⟩))

theorem normalization_mono {A A' : Subalgebra k K} (h : A ≤ A') : GlobalPresentations.normalization A ≤ GlobalPresentations.normalization A' :=
  Algebra.adjoin_le fun _ hx => mem_normalization_of_isIntegral (isIntegral_mono h hx)

theorem normalization_le_of_isNormal {A N : Subalgebra k K} (h : A ≤ N) (hN : IsNormal N) : GlobalPresentations.normalization A ≤ N :=
  Algebra.adjoin_le fun x hx => hN x (isIntegral_mono h hx)

theorem isIntegral_mul_of_mul_coeff_mem {B B' : Subalgebra k K} {x H : K} (p : Polynomial B) (hm : p.Monic)
    (hp : Polynomial.aeval x p = 0) (hH : H ∈ B') (hc : ∀ i, H * ((p.coeff i : B) : K) ∈ B') :
    IsIntegral B' (H * x) := by
  set q : K[X] := p.map (algebraMap B K) with hq
  have hqm : q.Monic := hm.map _
  have hdeg : q.natDegree = p.natDegree := hm.natDegree_map _
  have hqx : q.eval x = 0 := by rw [hq, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hp
  set Q : K[X] := q.scaleRoots H with hQ
  have hQm : Q.Monic := (Polynomial.monic_scaleRoots_iff H).2 hqm
  have hQe : Q.eval (H * x) = 0 := by
    have h2 := Polynomial.scaleRoots_eval₂_mul (p := q) (RingHom.id K) x H
    simp only [Polynomial.eval₂_id, RingHom.id_apply] at h2
    rw [hQ, h2, hqx, mul_zero]
  have hlift : Q ∈ Polynomial.lifts (algebraMap B' K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have hmem : Q.coeff n ∈ B' := by
      rw [hQ, Polynomial.coeff_scaleRoots, hq, Polynomial.coeff_map]
      rcases lt_trichotomy n q.natDegree with hn | hn | hn
      · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
        rw [he, pow_succ', ← mul_assoc, mul_comm _ H]
        exact B'.mul_mem (hc n) (B'.pow_mem hH e)
      · subst hn
        have h1 : p.coeff q.natDegree = 1 := by rw [hdeg]; exact hm.coeff_natDegree
        rw [h1, ← hq, Nat.sub_self]; simp
      · have h0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0]; simp
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hQm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq'map]
  exact hQe

theorem exists_common_mul_mem {P : K → Prop} (hPm : ∀ a b, P a → P b → P (a * b)) {B' : Subalgebra k K}
    (hPB : ∀ a, P a → a ∈ B') (c : ℕ → K) (hc : ∀ i, ∃ H, P H ∧ H * c i ∈ B') (d : ℕ) :
    ∃ H, P H ∧ ∀ i ≤ d, H * c i ∈ B' := by
  induction d with
  | zero =>
    obtain ⟨H, hP, hH⟩ := hc 0
    exact ⟨H, hP, fun i hi => by rw [Nat.le_zero.1 hi]; exact hH⟩
  | succ d ih =>
    obtain ⟨H, hP, hH⟩ := ih
    obtain ⟨H', hP', hH'⟩ := hc (d + 1)
    refine ⟨H * H', hPm _ _ hP hP', fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (d + 1) with h | h
    · rw [mul_comm H H', mul_assoc]; exact B'.mul_mem (hPB _ hP') (hH i (by omega))
    · rw [show i = d + 1 by omega, mul_assoc]; exact B'.mul_mem (hPB _ hP) hH'

theorem exists_isIntegral_mul_of_mul_mem {P : K → Prop} (hP1 : P 1) (hPm : ∀ a b, P a → P b → P (a * b))
    {B B' : Subalgebra k K} (hPB : ∀ a, P a → a ∈ B') (hden : ∀ c ∈ B, ∃ H, P H ∧ H * c ∈ B')
    {x : K} (hx : IsIntegral B x) : ∃ H, P H ∧ IsIntegral B' (H * x) := by
  obtain ⟨p, hm, hp⟩ := hx
  obtain ⟨H, hP, hH⟩ := exists_common_mul_mem hPm hPB (fun i => ((p.coeff i : B) : K))
    (fun i => hden _ (p.coeff i).2) p.natDegree
  refine ⟨H, hP, isIntegral_mul_of_mul_coeff_mem p hm hp (hPB _ hP) (fun i => ?_)⟩
  rcases Nat.lt_or_ge p.natDegree i with h | h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp
  · exact hH i h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end NormalizationIntegrality
