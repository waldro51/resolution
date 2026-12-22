module

public import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ExponentSubmonoid
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Desingularization.LogResolution.TorusFamilies.SeminormLocalization

@[expose] public section

section FreeCoordinatesOfMonomialRadical

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

namespace LaurentMonomialStratum

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · rw [h0, laurentMonomial_zero]
    exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1

theorem add_ne_zero_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a b : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (hb : b ∈ C.Q) (hb0 : b ≠ 0) : a + b ≠ 0 := by
  intro hab
  have hU : Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e b) := by
    refine ⟨laurentMonomial_mem C hb, Units.ne_zero _, ?_⟩
    have : (laurentMonomial C.e b)⁻¹ = laurentMonomial C.e a := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
      rw [← laurentMonomial_add, add_comm, hab, laurentMonomial_zero]
    rw [this]
    exact laurentMonomial_mem C ha
  exact (laurentMonomial_mem_nonUnits C hb hb0).2 hU

end LaurentMonomialStratum

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LaurentMonomialStratum in
theorem freeCoordinatesEmptyOfMonomialRadical_of_monomialIsUnitMulLogMonomial (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : LogCoordPBasisTaylorIntegral k) (hMonomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k) :
    FreeCoordinatesEmptyOfMonomialRadical k := by
  intro K _ _ π R hR C hsub
  by_contra hc
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  obtain ⟨hgen, hpb, -⟩ := hA K π R hR C
  have ht0 := ne_zero_of_isPBasis hpb
  set p := ringExpChar K with hp
  let j0 : Fin C.c := ⟨0, Nat.pos_of_ne_zero hc⟩
  have hyN : ∀ j, C.y j ∈ Desingularization.LogRegularModels.nonUnits R := fun j => by
    rw [C.maxl]
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  obtain ⟨-, m, hm⟩ := hsub (hyN j0)
  set q := p ^ m with hq
  have hqm : m < q := Nat.lt_pow_self hprime.one_lt
  have hq0 : 0 < q := by omega
  let X0 : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = laurentMonomial C.e a}
  have hsp : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R) ⊆ (Submodule.span R X0 : Set K) := by
    unfold Desingularization.LogRegularModels.spanIn
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨a, ha, hU⟩ := hMonomialIsUnitMulLogMonomial K π R hR C x hx.2
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [laurentMonomial_zero, div_one] at hU
      exact hx.1.2 hU
    have : x = (⟨x / laurentMonomial C.e a, hU.1⟩ : R) • laurentMonomial C.e a := by
      rw [Subalgebra.smul_def]
      exact (div_mul_cancel₀ x (Units.ne_zero _)).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, ha0, rfl⟩)
  have hrepR := isSumOfPowMulMonomials_of_mem_closure ht0 R.toSubring (exponentSubmonoid C.Q C.c C.d) _
    (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators (R : Set K) C.e C.Q C.y C.W p x hx).imp_left fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
    (fun x hx => hgen (Subalgebra.mem_toSubring.1 hx)) m
  have hP0 : ∀ x ∈ Submodule.span R X0, ∃ s : Multiset (K × (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ)),
      (∀ z ∈ s, z.1 ∈ R ∧ z.2 ∈ exponentSubmonoid C.Q C.c C.d ∧ (fun i => z.2 (Sum.inl i)) ≠ 0) ∧
      x = (s.map (powMulMonomial (logCoordinates C.e C.y C.W) q)).sum := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, ha0, rfl⟩ := hx
      refine ⟨{(1, Sum.elim a 0)}, fun z hz => ?_, ?_⟩
      · rw [Multiset.mem_singleton] at hz
        subst hz
        exact ⟨R.one_mem, ⟨ha, fun j => by simp⟩, ha0⟩
      · simp [powMulMonomial, intMonomial_logCoordinates_sumElim_zero]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', rfl⟩ := hy
      refine ⟨s + s', fun z hz => ?_, by simp⟩
      rcases Multiset.mem_add.1 hz with h | h
      exacts [hs z h, hs' z h]
    | smul a x _ hx =>
      obtain ⟨s', hs', rfl⟩ := hx
      obtain ⟨s, hs, hsa⟩ := hrepR a a.2
      rw [← hq] at hsa
      refine ⟨s.bind fun z => s'.map fun z' => (z.1 * z'.1, z.2 + z'.2), ?_, ?_⟩
      · intro w hw
        obtain ⟨z, hz, hw⟩ := Multiset.mem_bind.1 hw
        obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hw
        obtain ⟨h1, h2⟩ := hs z hz
        obtain ⟨h1', h2', h3'⟩ := hs' z' hz'
        refine ⟨R.mul_mem h1 h1', (exponentSubmonoid C.Q C.c C.d).add_mem h2 h2', ?_⟩
        exact add_ne_zero_of_mem_monoid C h2.1 h2'.1 h3'
      · rw [Subalgebra.smul_def, smul_eq_mul, hsa, Multiset.map_bind, Multiset.sum_bind,
          ← Multiset.sum_map_mul_right]
        congr 1
        refine Multiset.map_congr rfl fun z _ => ?_
        rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
        congr 1
        refine Multiset.map_congr rfl fun z' _ => ?_
        simp only [Function.comp, powMulMonomial]
        rw [intMonomial_add _ ht0, mul_pow]
        ring
  obtain ⟨s, hs, hsum⟩ := hP0 _ (hsp hm)
  let γy : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ := m • Pi.single (Sum.inr (Sum.inl j0)) 1
  have hγy : ∀ i, 0 ≤ γy i ∧ γy i ≤ m := by
    intro i
    simp only [γy]
    rw [Pi.smul_apply]
    by_cases h : i = Sum.inr (Sum.inl j0)
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h]
      simp
  have hTy : intMonomial (logCoordinates C.e C.y C.W) γy = C.y j0 ^ m := by
    simp only [γy]
    rw [intMonomial_nsmul, intMonomial_single]
    rfl
  have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb m s γy (by rw [hTy]; exact hsum)
  set s1 := s.filter (fun z => ExponentsModEq q z.2 γy) with hs1
  let δ : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ) → Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ :=
    fun γ i => (γ i - γy i) / q
  have hδ : ∀ z ∈ s1, ∀ i, z.2 i = γy i + q * δ z.2 i := by
    intro z hz i
    have := (Multiset.mem_filter.1 hz).2 i
    simp only [δ]
    rw [Int.mul_ediv_cancel' this]
    ring
  let w : K := (s1.map fun z => z.1 * intMonomial (logCoordinates C.e C.y C.W) (δ z.2)).sum
  have hw1 : intMonomial (logCoordinates C.e C.y C.W) γy = intMonomial (logCoordinates C.e C.y C.W) γy * w ^ q := by
    conv_lhs => rw [hcl]
    rw [hq, sum_map_pow_char_pow, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z hz => ?_
    simp only [powMulMonomial]
    rw [intMonomial_eq_mul_pow_of_eq_add_mul _ ht0 q (hδ z hz), mul_pow, ← hq]
    ring
  have hwq : w ^ q = 1 := by
    have hne := intMonomial_ne_zero _ ht0 γy
    exact (mul_right_eq_self₀.1 hw1.symm).resolve_right hne
  have hwN : w ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    refine multiset_sum_mem _ fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hz1, ⟨hzQ, hzpos⟩, hz0⟩ := hs z (Multiset.mem_of_mem_filter hz)
    have hinl : ∀ i, z.2 (Sum.inl i) = q * δ z.2 (Sum.inl i) := by
      intro i
      rw [hδ z hz]
      simp [γy]
    have hQ : (fun i => δ z.2 (Sum.inl i)) ∈ C.Q := by
      refine C.sat _ q hq0 ?_
      convert hzQ using 1
      funext i
      rw [hinl i]
      simp
    have hne : (fun i => δ z.2 (Sum.inl i)) ≠ 0 := by
      intro h
      apply hz0
      funext i
      rw [hinl i, show δ z.2 (Sum.inl i) = 0 from congrFun h i]
      simp
    have hpos : ∀ j, 0 ≤ δ z.2 (Sum.inr j) := by
      intro j
      have e := hδ z hz (Sum.inr j)
      have h1 := hzpos j
      have h2 := (hγy (Sum.inr j)).2
      have hqm' : (m : ℤ) < q := by exact_mod_cast hqm
      by_contra hlt
      push Not at hlt
      have : (q : ℤ) * δ z.2 (Sum.inr j) ≤ -q := by nlinarith
      linarith
    have hmo : laurentMonomial C.e (fun i => δ z.2 (Sum.inl i)) ∈ Submodule.span R
        ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) :=
      Submodule.subset_span (Or.inl ⟨_, hQ, hne, rfl⟩)
    have hrest := prod_pow_mem_of_nonneg R C.y C.W (fun j => (hyN j).1) C.res.1 (δ z.2) hpos
    have := Submodule.smul_mem _ (⟨z.1 * _, R.mul_mem hz1 hrest⟩ : R) hmo
    rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]
    convert this using 1
    rw [Subalgebra.smul_def]
    ring
  have h1N : w ^ q ∈ Desingularization.LogRegularModels.nonUnits R := by
    have e : w ^ q = (⟨w ^ (q - 1), R.pow_mem (show w ∈ R ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R w from hwN).1 _⟩ : R) • w := by
      rw [Subalgebra.smul_def, smul_eq_mul, ← pow_succ]
      congr 1
      omega
    rw [e, C.maxl]
    have h := hwN
    rw [C.maxl] at h
    exact Submodule.smul_mem _ _ h
  rw [hwq] at h1N
  exact h1N.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

end FreeCoordinatesOfMonomialRadical

section PowerDivisibilityMembership

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowerDivisibility

theorem mem_of_forall_exists_pow_dvd_sub {r : ℕ} (H : AddSubgroup (Fin r → ℤ))
    (hsat : ∀ (x : Fin r → ℤ) (N : ℕ), 0 < N → N • x ∈ H → x ∈ H) {p : ℕ} (hp : 1 < p) (a : Fin r → ℤ)
    (h : ∀ n : ℕ, ∃ g ∈ H, ∀ i, ((p ^ n : ℕ) : ℤ) ∣ g i - a i) : a ∈ H := by
  let M := (Fin r → ℤ) ⧸ H
  have htf : ∀ (c : ℤ) (z : M), c ≠ 0 → c • z = 0 → z = 0 := by
    intro c z hc hz
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hz
      rw [QuotientAddGroup.eq_zero_iff]
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · refine hsat x c.natAbs (by omega) ?_
        have : (c.natAbs : ℤ) = -c := by omega
        rw [← natCast_zsmul, this, neg_smul]; exact H.neg_mem hz
      · refine hsat x c.natAbs (by omega) ?_
        have : (c.natAbs : ℤ) = c := by omega
        rw [← natCast_zsmul, this]; exact hz
  haveI : Module.IsTorsionFree ℤ M := ⟨fun c hc x y hxy => by
    have hc0 : c ≠ 0 := hc.ne_zero
    have : c • (x - y) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (htf c _ hc0 this)⟩
  haveI : Module.Finite ℤ M := Module.Finite.quotient ℤ H.toIntSubmodule
  let b := Module.Free.chooseBasis ℤ M
  suffices hz : (QuotientAddGroup.mk a : M) = 0 from (QuotientAddGroup.eq_zero_iff a).1 hz
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  set cc := b.repr (QuotientAddGroup.mk a : M) i
  obtain ⟨g, hg, hdiv⟩ := h cc.natAbs
  set q : ℤ := ((p ^ cc.natAbs : ℕ) : ℤ)
  have hq0 : q ≠ 0 := by simp [q]; omega
  let v : Fin r → ℤ := fun j => (a j - g j) / q
  have hv : a = g + q • v := by
    funext j
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hdiv j
    rw [Int.mul_ediv_cancel' (by rw [← dvd_neg, neg_sub]; exact this)]; ring
  have hmk : (QuotientAddGroup.mk a : M) = q • (QuotientAddGroup.mk v : M) := by
    rw [hv, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff g).2 hg, zero_add,
      QuotientAddGroup.mk_zsmul]
  have hd : q ∣ cc := by
    refine ⟨b.repr (QuotientAddGroup.mk v : M) i, ?_⟩
    simp only [cc]; rw [hmk, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_
  simp only [q, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowerDivisibility

end PowerDivisibilityMembership

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

namespace NonUnitsLocalization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {x z : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hz : Desingularization.LogRegularModels.IsUnitIn R z) : Desingularization.LogRegularModels.IsUnitIn R (x * z) :=
  ⟨mul_mem hx.1 hz.1, mul_ne_zero hx.2.1 hz.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hz.2.2⟩

theorem mem_nonUnits_localizationAt_iff {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) ↔ ∃ α β : A, α ∈ P ∧ β ∉ P ∧ x = (α : K) / β := by
  constructor
  · intro hx
    obtain ⟨α, β, hβ, rfl⟩ := (Desingularization.LogResolution.Torification.GaussSeminormLocalization.mem_localizationAt_iff hP).1 hx.1
    refine ⟨α, β, ?_, hβ, rfl⟩
    by_contra hα
    apply hx.2
    refine ⟨hx.1, div_ne_zero (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hα) (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ), ?_⟩
    rw [inv_div]; exact (Desingularization.LogResolution.Torification.GaussSeminormLocalization.mem_localizationAt_iff hP).2 ⟨β, α, hα, rfl⟩
  · rintro ⟨α, β, hα, hβ, rfl⟩
    refine ⟨(Desingularization.LogResolution.Torification.GaussSeminormLocalization.mem_localizationAt_iff hP).2 ⟨α, β, hβ, rfl⟩, fun hU => ?_⟩
    have hβU : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (β : K) := (Desingularization.LogResolution.Torification.GaussSeminormLocalization.isUnitIn_localizationAt_iff hP β).2 hβ
    have := isUnitIn_mul hU hβU
    rw [div_mul_cancel₀ _ (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ)] at this
    exact (Desingularization.LogResolution.Torification.GaussSeminormLocalization.isUnitIn_localizationAt_iff hP α).1 this hα

theorem add_mem_nonUnits_localizationAt {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x z : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P))
    (hz : z ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P)) : x + z ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := (mem_nonUnits_localizationAt_iff hP).1 hx
  obtain ⟨α', β', hα', hβ', rfl⟩ := (mem_nonUnits_localizationAt_iff hP).1 hz
  refine (mem_nonUnits_localizationAt_iff hP).2 ⟨α * β' + α' * β, β * β', P.add_mem (P.mul_mem_right _ hα) (P.mul_mem_right _ hα'),
    fun h => (hP.mem_or_mem h).elim hβ hβ', ?_⟩
  rw [div_add_div _ _ (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ) (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ')]
  push_cast; ring

theorem mul_mem_nonUnits {R : Subalgebra k K} {x z : K} (hx : x ∈ R) (hz : z ∈ Desingularization.LogRegularModels.nonUnits R) : x * z ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨mul_mem hx hz.1, fun hU => hz.2 ⟨hz.1, right_ne_zero_of_mul hU.2.1, ?_⟩⟩
  have : z⁻¹ = x * (x * z)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hU.2.1), one_mul]
  rw [this]; exact mul_mem hx hU.2.2

def nonUnitsSubmodule {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) : Submodule (Desingularization.LogRegularModels.localizationAt A P) K where
  carrier := Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P)
  add_mem' hx hz := add_mem_nonUnits_localizationAt hP hx hz
  zero_mem' := ⟨zero_mem _, fun h => h.2.1 rfl⟩
  smul_mem' c x hx := by rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_nonUnits c.2 hx

theorem exists_sub_of_mem_closure {r : ℕ} {G : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ}
    (ha : a ∈ AddSubgroup.closure (G : Set (Fin r → ℤ))) : ∃ a1 ∈ G, ∃ a2 ∈ G, a = a1 - a2 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a1, h1, a2, h2, rfl⟩ := hx
    obtain ⟨b1, g1, b2, g2, rfl⟩ := hz
    exact ⟨a1 + b1, add_mem h1 g1, a2 + b2, add_mem h2 g2, by abel⟩
  | neg x _ hx =>
    obtain ⟨a1, h1, a2, h2, rfl⟩ := hx
    exact ⟨a2, h2, a1, h1, by abel⟩

end NonUnitsLocalization

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NonUnitsLocalization Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LaurentMonomialStratum in
theorem chartUnitExponentMemFaceClosure_of_logChartRingPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hAC : LogChartRingPBasisTaylorIntegral k) : ChartUnitExponentMemFaceClosure k := by
  intro K _ _ π A r c d e Q y W a₀ hC R hR a ha
  obtain ⟨P, hP, rfl⟩ := hR
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  have hpb := (hAC K π A r c d e Q y W a₀ hC).1
  have ht0 := ne_zero_of_isPBasis hpb
  set p := ringExpChar K with hp
  have hsatQ : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q := hC.2.2.1
  obtain ⟨hPA, hgenA⟩ := hC.2.2.2.2.1
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Torification.GaussSeminormLocalization.le_localizationAt A P
  have hmonoR : ∀ b ∈ Q, laurentMonomial e b ∈ Desingularization.LogRegularModels.localizationAt A P := fun b hb =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))))
  have hyR : ∀ j, y j ∈ Desingularization.LogRegularModels.localizationAt A P := fun j => hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))))
  have hWR : ∀ j, W j ∈ Desingularization.LogRegularModels.localizationAt A P := fun j => hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
  let X : Set K := {x | ∃ b ∈ ((Desingularization.LogRegularModels.localizationAt A P : Subalgebra k K) : Set K), x = b ^ p} ∪ {f | ∃ b ∈ Q, f = laurentMonomial e b} ∪
    Set.range y ∪ Set.range W
  have hcA : ∀ x ∈ A, x ∈ Subring.closure X := fun x hx => Subring.closure_mono (by
      rintro z (((⟨b, hb, rfl⟩ | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl ⟨b, hAR hb, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) (hgenA hx)
  have hgenR : ∀ x ∈ Desingularization.LogRegularModels.localizationAt A P, x ∈ Subring.closure X := by
    intro x hx
    unfold Desingularization.LogRegularModels.localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact hcA x hx
      · have hbinv : (b : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Torification.GaussSeminormLocalization.inv_mem_localizationAt b hb
        have hb0 := Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hb
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hprime.one_lt; omega⟩
        have e1 : (b : K)⁻¹ = (b : K) ^ m * ((b : K)⁻¹) ^ p := by
          rw [hm, pow_succ, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb0), one_mul]
        rw [e1]
        exact mul_mem (pow_mem (hcA _ b.2) _) (Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨_, hbinv, rfl⟩))))
    | algebraMap c => exact hcA _ (A.algebraMap_mem c)
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  let G : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e b)}
      add_mem' := fun {b b'} hb hb' => ⟨Q.add_mem hb.1 hb'.1, by rw [laurentMonomial_add]; exact isUnitIn_mul hb.2 hb'.2⟩
      zero_mem' := ⟨Q.zero_mem, by rw [laurentMonomial_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩⟩ }
  have key : ∀ n : ℕ, ∃ g ∈ AddSubgroup.closure (G : Set (Fin r → ℤ)), ∀ i, ((p ^ n : ℕ) : ℤ) ∣ g i - a i := by
    intro n
    obtain ⟨s, hs, hsum⟩ := isSumOfPowMulMonomials_of_mem_closure ht0 (Desingularization.LogRegularModels.localizationAt A P).toSubring (exponentSubmonoid Q c d) X
      (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators ((Desingularization.LogRegularModels.localizationAt A P : Subalgebra k K) : Set K) e Q y W p x hx).imp_left
        fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
      (fun x hx => hgenR x (Subalgebra.mem_toSubring.1 hx)) n (laurentMonomial e a) ha.1
    have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb n s (Sum.elim a 0) (by rw [intMonomial_logCoordinates_sumElim_zero]; exact hsum)
    by_contra hno
    push Not at hno
    apply (show laurentMonomial e a ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) from ?_).2 ha
    rw [← intMonomial_logCoordinates_sumElim_zero e y W a, hcl]
    have : ((s.filter (fun z => ExponentsModEq (p ^ n) z.2 (Sum.elim a 0))).map (powMulMonomial (logCoordinates e y W) (p ^ n))).sum ∈
        nonUnitsSubmodule (k := k) hP := by
      refine multiset_sum_mem _ fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      have hzf := Multiset.mem_filter.1 hz
      obtain ⟨hz1, hzQ, hzpos⟩ := hs z hzf.1
      have hnotG : ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e (fun i => z.2 (Sum.inl i))) := by
        intro hU
        obtain ⟨i, hi⟩ := hno _ (AddSubgroup.subset_closure ⟨hzQ, hU⟩)
        apply hi
        have := hzf.2 (Sum.inl i)
        rwa [Sum.elim_inl] at this
      have hmN : laurentMonomial e (fun i => z.2 (Sum.inl i)) ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := ⟨hmonoR _ hzQ, hnotG⟩
      have hrest := prod_pow_mem_of_nonneg (Desingularization.LogRegularModels.localizationAt A P) y W hyR hWR z.2 hzpos
      show _ ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P)
      simp only [powMulMonomial]; rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod, ← mul_assoc, mul_comm _ (laurentMonomial e _), mul_assoc]
      rw [mul_comm]
      exact mul_mem_nonUnits (mul_mem (pow_mem hz1 _) hrest) hmN
    exact this
  have hsatH : ∀ (x : Fin r → ℤ) (N : ℕ), 0 < N → N • x ∈ AddSubgroup.closure (G : Set (Fin r → ℤ)) →
      x ∈ AddSubgroup.closure (G : Set (Fin r → ℤ)) := by
    intro x N hN hx
    obtain ⟨g1, hg1, g2, hg2, hxg⟩ := exists_sub_of_mem_closure hx
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    set b := x + g2 with hb
    have hNb : (M + 1) • b = g1 + M • g2 := by
      rw [hb, smul_add, hxg, succ_nsmul g2 M]; abel
    have hNbG : (M + 1) • b ∈ G := by rw [hNb]; exact G.add_mem hg1 (G.nsmul_mem hg2 M)
    have hbQ : b ∈ Q := hsatQ b (M + 1) (by omega) hNbG.1
    have hbG : b ∈ G := by
      refine ⟨hbQ, ?_⟩
      have hMb : M • b ∈ Q := Q.nsmul_mem hbQ M
      have hsplit : laurentMonomial e ((M + 1) • b) = laurentMonomial e b * laurentMonomial e (M • b) := by
        rw [← laurentMonomial_add, succ_nsmul', add_comm]
      have hU := hNbG.2
      refine ⟨hmonoR b hbQ, Units.ne_zero _, ?_⟩
      have : (laurentMonomial e b)⁻¹ = laurentMonomial e (M • b) * (laurentMonomial e ((M + 1) • b))⁻¹ := by
        have h1 : laurentMonomial e b ≠ 0 := Units.ne_zero _
        have h2 : laurentMonomial e (M • b) ≠ 0 := Units.ne_zero _
        rw [hsplit]; field_simp
      rw [this]; exact mul_mem (hmonoR _ hMb) hU.2.2
    have : x = b - g2 := by rw [hb]; abel
    rw [this]
    exact sub_mem (AddSubgroup.subset_closure hbG) (AddSubgroup.subset_closure hg2)
  exact PowerDivisibility.mem_of_forall_exists_pow_dvd_sub _ hsatH hprime.one_lt a key

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
