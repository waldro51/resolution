module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.NormalizationIntegrality

@[expose] public section

section BlowupChartRadical

open scoped BigOperators
open Polynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isNormal_localizationAway (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsNormal R) {j : K} (hj : j ∈ R) (hj0 : j ≠ 0) :
    IsNormal (localizationAway R j) := by
  intro x hx
  obtain ⟨H, ⟨m, rfl⟩, hH⟩ := exists_isIntegral_mul_of_mul_mem (P := fun H => ∃ m : ℕ, H = j ^ m) ⟨0, by simp⟩
    (fun a b ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn, pow_add]⟩)
    (B' := R) (fun a ⟨m, hm⟩ => hm ▸ R.pow_mem hj m)
    (fun c hc => by obtain ⟨n, hn⟩ := (hB.mem_away hj hj0).1 hc; exact ⟨j ^ n, ⟨n, rfl⟩, hn⟩) hx
  exact (hB.mem_away hj hj0).2 ⟨m, hR _ hH⟩

theorem adjoin_le_localizationAway {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) (j : K) :
    Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' T) ≤ localizationAway R j := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨t, ht, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · show t / j ∈ localizationAway R j
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hT ht)))
      (Algebra.subset_adjoin (Or.inr rfl))

theorem normalizedBlowupChart_le_localizationAway (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsNormal R) {T : Set K} (hT : T ⊆ R) {j : K}
    (hj : j ∈ R) (hj0 : j ≠ 0) : normalizedBlowupChart R T j ≤ localizationAway R j :=
  normalization_le_of_isNormal (adjoin_le_localizationAway hT j) (isNormal_localizationAway hB hR hj hj0)

theorem exists_pow_mul_pow_mem_of_isIntegral {B R₀ : Subalgebra k K} (hRB : R₀ ≤ B) {g j : K} (hg : IsIntegral B g)
    (hpow : ∀ n : ℕ, ∃ m : ℕ, j ^ m * g ^ n ∈ R₀) (hj : j ∈ R₀) : ∃ M : ℕ, ∀ n : ℕ, j ^ M * g ^ n ∈ B := by
  obtain ⟨p, hm, hp⟩ := hg
  obtain ⟨H, ⟨M, rfl⟩, hH⟩ := exists_common_mul_mem (P := fun H => ∃ m : ℕ, H = j ^ m)
    (fun a b ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [hm, hn, pow_add]⟩)
    (B' := R₀) (fun a ⟨m, hm⟩ => hm ▸ R₀.pow_mem hj m) (fun i => g ^ i)
    (fun i => by obtain ⟨m, hm⟩ := hpow i; exact ⟨j ^ m, ⟨m, rfl⟩, hm⟩) p.natDegree
  refine ⟨M, fun n => ?_⟩
  have hp1 : p ≠ 1 := by rintro rfl; simp at hp
  have hgn : g ^ n = Polynomial.aeval g ((X ^ n : Polynomial B) %ₘ p) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root hp]; simp
  have hlt := Polynomial.natDegree_modByMonic_lt ((X ^ n : Polynomial B)) hm hp1
  rw [hgn, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine B.sum_mem fun i hi => ?_
  have hi' : i ≤ p.natDegree := by
    have := Finset.mem_range.1 hi; omega
  rw [Algebra.smul_def, mul_left_comm]
  exact B.mul_mem (((X ^ n : Polynomial B) %ₘ p).coeff i).2 (hRB (hH i hi'))

theorem apply_le_one_of_isIntegral (w : SeminormPoint k K) {B : Subalgebra k K} (hBw : ∀ b ∈ B, b ∈ w.R ∧ w.v b ≤ 1) {x : K}
    (hxR : x ∈ w.R) (hx : IsIntegral B x) : w.v x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra hlt
  push Not at hlt
  set d := p.natDegree with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm h0
    rw [this] at hp; simp at hp
  have hsum : Polynomial.aeval x p = (∑ i ∈ Finset.range d, ((p.coeff i : B) : K) * x ^ i) + x ^ d := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hd, hm.coeff_natDegree]
    simp [Algebra.smul_def]
  set S := ∑ i ∈ Finset.range d, ((p.coeff i : B) : K) * x ^ i with hS
  have hSR : S ∈ w.R := w.R.sum_mem fun i _ => w.R.mul_mem (hBw _ (p.coeff i).2).1 (w.R.pow_mem hxR i)
  have hv1 : 0 ≤ w.v x := w.nonneg x
  have hSle : w.v S ≤ w.v x ^ (d - 1) := by
    refine apply_sum_le w _ _ (pow_nonneg hv1 _) fun i hi => ⟨w.R.mul_mem (hBw _ (p.coeff i).2).1 (w.R.pow_mem hxR i), ?_⟩
    rw [w.mul _ (hBw _ (p.coeff i).2).1 _ (w.R.pow_mem hxR i), apply_pow w hxR]
    have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
    calc w.v ((p.coeff i : B) : K) * w.v x ^ i ≤ 1 * w.v x ^ (d - 1) :=
          mul_le_mul (hBw _ (p.coeff i).2).2 (pow_le_pow_right₀ hlt.le hi') (pow_nonneg hv1 _) zero_le_one
      _ = w.v x ^ (d - 1) := one_mul _
  have hxd : x ^ d = (-1) * S := by
    have : S + x ^ d = 0 := by rw [← hsum]; exact hp
    linear_combination this
  have hneg : (-1 : K) ∈ w.R := w.R.neg_mem w.R.one_mem
  have : w.v x ^ d ≤ w.v x ^ (d - 1) := by
    rw [← apply_pow w hxR, hxd, w.mul _ hneg _ hSR]
    calc w.v (-1) * w.v S ≤ 1 * w.v S := mul_le_mul_of_nonneg_right (apply_neg_one_le_one w) (w.nonneg _)
      _ ≤ w.v x ^ (d - 1) := by rw [one_mul]; exact hSle
  have h2 : w.v x ^ (d - 1) < w.v x ^ d := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x g : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {f g : K} :
    f ∈ radicalIn R {g} ↔ f ∈ R ∧ ∃ (n : ℕ) (r : K), r ∈ R ∧ f ^ n = r * g := by
  unfold radicalIn
  simp only [Set.mem_setOf_eq, mem_spanIn_singleton_iff]

theorem mem_radicalIn_singleton_trans {R : Subalgebra k K} {p q m : K} (h1 : p ∈ radicalIn R {q}) (h2 : q ∈ radicalIn R {m}) :
    p ∈ radicalIn R {m} := by
  obtain ⟨hp, a, r, hr, ha⟩ := mem_radicalIn_singleton_iff.1 h1
  obtain ⟨_, b, r', hr', hb⟩ := mem_radicalIn_singleton_iff.1 h2
  refine mem_radicalIn_singleton_iff.2 ⟨hp, a * b, r ^ b * r', R.mul_mem (R.pow_mem hr b) hr', ?_⟩
  rw [pow_mul, ha, mul_pow, hb, mul_assoc]

theorem self_mem_radicalIn_singleton {R : Subalgebra k K} {p : K} (hp : p ∈ R) : p ∈ radicalIn R {p} :=
  mem_radicalIn_singleton_iff.2 ⟨hp, 1, 1, R.one_mem, by simp⟩

theorem spanIn_singleton_subset_radicalIn_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    spanIn R {p} ⊆ radicalIn R {m} ↔ p ∈ radicalIn R {m} := by
  constructor
  · intro h; exact h (mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩)
  · intro h x hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    obtain ⟨_, n, r', hr', hn⟩ := mem_radicalIn_singleton_iff.1 h
    exact mem_radicalIn_singleton_iff.2 ⟨R.mul_mem hr hp, n, r ^ n * r', R.mul_mem (R.pow_mem hr n) hr',
      by rw [mul_pow, hn, mul_assoc]⟩

theorem radicalIn_spanIn (R : Subalgebra k K) (S : Set K) : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn spanIn
  rw [Submodule.span_eq]

theorem mem_monomials_principalIdeal_iff {R : Subalgebra k K} {p m : K} (hp : p ∈ R) :
    m ∈ monomials (principalIdeal p) R ↔ m ∈ R ∧ m ≠ 0 ∧ p ∈ radicalIn R {m} := by
  unfold monomials principalIdeal
  simp only [Set.mem_setOf_eq]
  rw [spanIn_singleton_subset_radicalIn_iff hp]

theorem mem_monomials_principalIdeal_congr {R : Subalgebra k K} {p q m : K} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ∈ radicalIn R {q})
    (hqp : q ∈ radicalIn R {p}) : m ∈ monomials (principalIdeal p) R ↔ m ∈ monomials (principalIdeal q) R := by
  rw [mem_monomials_principalIdeal_iff hp, mem_monomials_principalIdeal_iff hq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, mem_radicalIn_singleton_trans hqp h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, mem_radicalIn_singleton_trans hpq h3⟩

theorem mem_radicalIn_singleton_of_radicalIn_spanIn_eq {R : Subalgebra k K} {p q : K} (hp : p ∈ R) (hq : q ∈ R)
    (h : radicalIn R (spanIn R {p}) = radicalIn R {q}) : p ∈ radicalIn R {q} ∧ q ∈ radicalIn R {p} := by
  rw [radicalIn_spanIn] at h
  exact ⟨h ▸ self_mem_radicalIn_singleton hp, h.symm ▸ self_mem_radicalIn_singleton hq⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BlowupChartRadical

section BlowupChartMonomials

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isMonomial_one {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) : C.IsMonomial 1 := ⟨0, by simpa using isUnitIn_one C.R⟩

theorem isMonomial_prod (hR : RegularChartLogCoord k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, C.IsMonomial (f i)) : C.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomial_one C
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ((hR.mon C).2.2.2.1 _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

theorem exists_isAffineChart_isMonomial_mul_mem (hB : SubalgebraSpecProperties k) (hR : RegularChartLogCoord k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {R₀ : Subalgebra k K}
    (hDen : C.HasMonomialDenominators R₀) : ∃ (A : Subalgebra k K) (G : Finset K) (b : K), GlobalPresentations.IsAffineChart A ∧ C.R ∈ spec A ∧
      Algebra.adjoin k (G : Set K) = A ∧ b ∈ R₀ ∧ C.IsMonomial b ∧ ∀ g ∈ G, g * b ∈ R₀ := by
  classical
  obtain ⟨A, hA, hCA⟩ := C.pt
  obtain ⟨G, hG⟩ := hA.1
  have hAC : A ≤ C.R := ((hB.spec_iff).1 hCA).2.1
  have hex : ∀ g ∈ G, ∃ b ∈ R₀, C.IsMonomial b ∧ g * b ∈ R₀ := fun g hg =>
    hDen.2 g (hAC (by rw [← hG]; exact Algebra.subset_adjoin (Finset.mem_coe.2 hg)))
  choose! bf hbf using hex
  refine ⟨A, G, ∏ g ∈ G, bf g, hA, hCA, hG, R₀.prod_mem fun g hg => (hbf g hg).1,
    isMonomial_prod hR C G bf fun g hg => (hbf g hg).2.1, fun g hg => ?_⟩
  rw [← Finset.mul_prod_erase G bf hg, ← mul_assoc]
  exact R₀.mul_mem (hbf g hg).2.2 (R₀.prod_mem fun g' hg' => (hbf g' (Finset.mem_of_mem_erase hg')).1)

theorem exists_pow_div_mem_localRing_of_isMonomial (hR : RegularChartLogCoord k) {η₁ : SeminormPoint k K} (C : LogRegularLocalRing η₁) {b p : K} (hb : C.IsMonomial b)
    (hp : p / ∏ i, C.x i ∈ C.R) : ∃ N : ℕ, p ^ N / b ∈ C.R := by
  obtain ⟨a, ha⟩ := hb
  have hx : ∀ i, C.x i ∈ C.R := fun i => ((hR.mon C).1 i).1
  refine ⟨∑ i, (a i).toNat, ?_⟩
  set N := ∑ i, (a i).toNat with hN
  have hx0 : ∀ i, C.x i ≠ 0 := C.x_ne
  have hP0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  have hQ0 : ∏ i, C.x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
  have hb0 : b ≠ 0 := fun h => ha.2.1 (by rw [h, zero_div])
  have hmid : ∏ i, C.x i ^ ((N : ℤ) - a i) = (∏ i, C.x i) ^ N / ∏ i, C.x i ^ a i := by
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_sub₀ (hx0 i), zpow_natCast]
  have hid : p ^ N / b =
      (p / ∏ i, C.x i) ^ N * ((∏ i, C.x i) ^ N / ∏ i, C.x i ^ a i) * (b / ∏ i, C.x i ^ a i)⁻¹ := by
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hP0)]
  rw [hid, ← hmid]
  refine C.R.mul_mem (C.R.mul_mem (C.R.pow_mem hp N) (C.R.prod_mem fun i _ => ?_)) ha.2.2
  have h1 : (a i).toNat ≤ N := by
    rw [hN]; exact Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : (((a i).toNat : ℕ) : ℤ) ≤ (N : ℤ) := Nat.cast_le.2 h1
  have h3 := Int.self_le_toNat (a i)
  rw [show (N : ℤ) - a i = (((N : ℤ) - a i).toNat : ℤ) by omega, zpow_natCast]
  exact C.R.pow_mem (hx i) _

theorem spanIn_setOf_div_mem_eq {R₀ R : Subalgebra k K} (hR : R₀ ≤ R) (b : K) :
    spanIn R₀ {f | f ∈ R₀ ∧ f / b ∈ R} = {f | f ∈ R₀ ∧ f / b ∈ R} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R₀ {f | f ∈ R₀ ∧ f / b ∈ R} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨R₀.zero_mem, by simp⟩
    | add x y _ _ hx hy => exact ⟨R₀.add_mem hx.1 hy.1, by rw [add_div]; exact R.add_mem hx.2 hy.2⟩
    | smul a x _ hx =>
      change (a : K) * x ∈ R₀ ∧ (a : K) * x / b ∈ R
      exact ⟨R₀.mul_mem a.2 hx.1, by rw [mul_div_assoc]; exact R.mul_mem (hR a.2) hx.2⟩
  · intro x hx; exact Submodule.subset_span hx

theorem spanIn_subset_of_subset {R₀ : Subalgebra k K} {T : Set K} (hT : T ⊆ R₀) : spanIn R₀ T ⊆ R₀ := by
  intro x hx
  have hx' : x ∈ Submodule.span R₀ T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x h => exact hT h
  | zero => exact R₀.zero_mem
  | add x y _ _ hx hy => exact R₀.add_mem hx hy
  | smul a x _ hx => exact R₀.mul_mem a.2 hx

theorem div_mem_adjoin_of_mem_spanIn {R₀ : Subalgebra k K} {T : Set K} (j : K) {c : K} (hc : c ∈ spanIn R₀ T) :
    c / j ∈ Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' T) := by
  have hx' : c ∈ Submodule.span R₀ T := hc
  clear hc
  induction hx' using Submodule.span_induction with
  | mem x h => exact Algebra.subset_adjoin (Or.inr ⟨x, h, rfl⟩)
  | zero => rw [zero_div]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    change (a : K) * x / j ∈ _
    rw [mul_div_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hx

theorem subset_spanIn {R₀ : Subalgebra k K} {T : Set K} : T ⊆ spanIn R₀ T := fun _ h => Submodule.subset_span h

theorem isUnitIn_div_and_gaussNorm_eq (hG : GaussNormProperties k) {η η₁ : SeminormPoint k K} {R₀ CR : Subalgebra k K} {φ : LocalPresentation k K} {T : Set K} {b j : K}
    (hcen : η.HasCenterOn R₀) (hη₁ : η₁.R = ⊤) (hcen1 : η₁.HasCenterOn CR) (hform : ∀ f ∈ R₀, η₁.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ f))
    (hTR : T ⊆ R₀) (hjT : j ∈ T) (hjmax : ∀ t ∈ T, η.v t ≤ η.v j) (hkeep : Preserves φ.τ (spanIn R₀ T))
    (hb : b ∈ spanIn R₀ T) (hb0 : b ≠ 0) (hsub : ∀ f ∈ spanIn R₀ T, f / b ∈ CR) :
    IsUnitIn CR (j / b) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ j) = η.v j := by
  have hSN := hG.isNonarchimedeanMulSeminorm_of_hasCenter hcen
  have hspanR := spanIn_subset_of_subset hTR
  have hle : ∀ f ∈ spanIn R₀ T, η.v f ≤ η.v j :=
    (hG.span_le hSN hTR (η.nonneg j) hjmax).1
  have hjR : j ∈ R₀ := hTR hjT
  have hbR : b ∈ R₀ := hspanR hb
  have h1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ b) ≤ η.v j := by
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm
    exact ciSup_le fun d => hle _ (hkeep b hb d)
  have hcoefj : HasCoeffsIn (R₀ : Set K) (φ.τ j) := fun d => hspanR (hkeep j (subset_spanIn hjT) d)
  have h2 : η.v j ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (φ.τ j) := by
    have := ((hG.le_gaussNorm hSN hcoefj).1 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, φ.id0] at this
    exact this
  have hjb : j / b ∈ CR := hsub j (subset_spanIn hjT)
  have hjeq : j = b * (j / b) := by field_simp
  have h3 : η₁.v j = η₁.v b * η₁.v (j / b) := by
    conv_lhs => rw [hjeq]
    exact apply_mul_of_support_eq_top hη₁ _ _
  have hbpos : 0 < η₁.v b := lt_of_le_of_ne (η₁.nonneg b) (apply_ne_zero_of_support_eq_top hη₁ hb0).symm
  have h4 : η₁.v (j / b) ≤ 1 := (hcen1.2 _ hjb).1
  have hvb := hform b hbR
  have hvj := hform j hjR
  have h5 : η₁.v (j / b) = 1 := by
    apply le_antisymm h4
    by_contra hlt
    push Not at hlt
    have : η₁.v j < η₁.v b := by
      rw [h3]; exact mul_lt_of_lt_one_right hbpos hlt
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hn
    have := ((hcen1.2 _ hjb).2).2 hn
    linarith
  · have : η₁.v j = η₁.v b := by rw [h3, h5, mul_one]
    linarith

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ChartFromBlowup

end BlowupChartMonomials
