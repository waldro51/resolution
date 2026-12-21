module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalizationAtUnits

@[expose] public section

section RadicalOfProductQuotients

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem div_pow_mem_nonUnitsIn {ξ : Subalgebra k K} {f j : K} (hf : f ∈ nonUnitsIn ξ) (hj : IsUnitIn ξ j) (n : ℕ) :
    f / j ^ n ∈ nonUnitsIn ξ := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_mem_nonUnitsIn (isUnitIn_inv (isUnitIn_pow hj n)).1 hf

theorem isUnitIn_one_sub_of_mem_nonUnitsIn {B ξ : Subalgebra k K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {p : K} (hpB : p ∈ B)
    (hpN : p ∈ nonUnitsIn ξ) : IsUnitIn B (1 - p) := isUnitIn_sub_of_mem_nonUnitsIn hB hBξ (isUnitIn_one B) hpN hpB

theorem div_mem_of_sub_mul_mem_nonUnitsIn {O ξ B : Subalgebra k K} (hBl : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hOB : O ≤ B) {φ j : K}
    (hφO : φ ∈ O) (hφ0 : φ ≠ 0) (hjO : j ∈ O) (hj : IsUnitIn ξ j) {e : ℕ} (he : 1 ≤ e)
    (hjφ : ∃ u ∈ O, j - φ * u ∈ nonUnitsIn ξ) (hI : ∀ f ∈ O, f ∈ nonUnitsIn ξ → f / j ^ (2 * e) ∈ B) :
    j / φ ∈ B := by
  obtain ⟨u, huO, hiN⟩ := hjφ
  have hiO : j - φ * u ∈ O := O.sub_mem hjO (O.mul_mem hφO huO)
  set z := (j - φ * u) / j ^ (2 * e) with hz
  have hzB : z ∈ B := hI _ hiO hiN
  have hzN : z ∈ nonUnitsIn ξ := div_pow_mem_nonUnitsIn hiN hj _
  obtain ⟨m, hm⟩ : ∃ m, 2 * e = m + 1 := ⟨2 * e - 1, by omega⟩
  have hpB : j ^ m * z ∈ B := B.mul_mem (B.pow_mem (hOB hjO) m) hzB
  have hpN : j ^ m * z ∈ nonUnitsIn ξ := mul_mem_nonUnitsIn (ξ.pow_mem hj.1 m) hzN
  have hv := isUnitIn_one_sub_of_mem_nonUnitsIn hBl hBξ hpB hpN
  have e1 : j / φ = u * (1 - j ^ m * z)⁻¹ := by
    have hj0 := hj.2.1
    have hv0 := hv.2.1
    rw [eq_mul_inv_iff_mul_eq₀ hv0, hz, hm]
    field_simp
    ring
  rw [e1]
  exact B.mul_mem (hOB huO) hv.2.2

theorem prod_eq_pow_mul_prod_div {r : ℕ} (x : Fin r → K) {t : K} (ht : t ≠ 0) :
    ∏ i, x i = t ^ r * ∏ i, (x i / t) := by
  have : ∀ i, x i = t * (x i / t) := fun i => by rw [mul_div_cancel₀ _ ht]
  conv_lhs => rw [Finset.prod_congr rfl (fun i _ => this i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem radicalIn_eq_radicalIn_mul_prod_div_pow {O ξ B : Subalgebra k K} (hξl : IsLocalSubalgebra ξ) (hBl : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hOB : O ≤ B)
    (hOξ : O ≤ ξ) {φ j p : K} (hφO : φ ∈ O) (hφ0 : φ ≠ 0) (hj : IsUnitIn ξ j) (hjB : j ∈ B) (hpO : p ∈ O) (hpφ : p ∈ radicalIn O {φ})
    {r : ℕ} (x : Fin r → K) (hpx : ∀ i, p ∈ radicalIn O {x i}) {n3 : ℕ} (hx'' : ∀ i, x i / j ^ n3 ∈ B)
    (hw : j / φ ∈ B) {n0 : ℕ} (hφj : φ ^ n0 / j ∈ B) {e t2 : ℕ} (ht2 : t2 ≤ 2 * e)
    (hI : ∀ f ∈ O, f ∈ nonUnitsIn ξ → f / j ^ (2 * e) ∈ B)
    (hc : φ ^ t2 ∈ spanIn O ({a | a ∈ O ∧ a * ∏ i, x i ∈ radicalIn O {p}} ∪ {f | f ∈ O ∧ f ∈ nonUnitsIn ξ})) :
    radicalIn B {p} = radicalIn B {φ * ∏ i, x i / j ^ n3} := by
  have hj0 := hj.2.1
  have hpB : p ∈ B := hOB hpO
  have hX : ∏ i, x i = (j ^ n3) ^ r * ∏ i, x i / j ^ n3 := prod_eq_pow_mul_prod_div x (pow_ne_zero n3 hj0)
  have hX''B : (∏ i, x i / j ^ n3) ∈ B := Subalgebra.prod_mem _ fun i _ => hx'' i
  have hqB : φ * ∏ i, x i / j ^ n3 ∈ B := B.mul_mem (hOB hφO) hX''B
  have h1 : p ∈ radicalIn B {φ * ∏ i, x i / j ^ n3} := by
    obtain ⟨_, a, c, hc', hac⟩ := mem_radicalIn_singleton_iff.1 hpφ
    have hb : ∀ i, ∃ b : ℕ, ∃ ci ∈ O, p ^ b = ci * x i := fun i => (mem_radicalIn_singleton_iff.1 (hpx i)).2
    choose b ci hci hbi using hb
    refine mem_radicalIn_singleton_iff.2 ⟨hpB, a + ∑ i, b i, c * (∏ i, ci i) * (j ^ n3) ^ r,
      B.mul_mem (B.mul_mem (hOB hc') (Subalgebra.prod_mem _ fun i _ => hOB (hci i)))
        (B.pow_mem (B.pow_mem hjB _) _), ?_⟩
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum, hac, Finset.prod_congr rfl (fun i _ => hbi i),
      Finset.prod_mul_distrib, hX]
    ring
  have h2 : φ * ∏ i, x i / j ^ n3 ∈ radicalIn B {p} := by
    unfold spanIn at hc
    rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at hc
    have hεrad' : ∀ a ∈ Submodule.span O {a | a ∈ O ∧ a * ∏ i, x i ∈ radicalIn O {p}}, a * ∏ i, x i ∈ radicalIn O {p} := by
      intro a hε
      induction hε using Submodule.span_induction with
      | mem a ha => exact ha.2
      | zero => rw [zero_mul]; exact mem_radicalIn_singleton_iff.2 ⟨O.zero_mem, 1, 0, O.zero_mem, by simp⟩
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem_radicalIn hpO ha hb
      | smul c a _ ha => rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact mul_mem_radicalIn hpO c.2 ha
    obtain ⟨ε0, hε, i0, hi, hsum⟩ := hc
    have hεrad := hεrad' ε0 hε
    have hi' := (mem_spanInterNonunits_iff hξl hOξ).1 hi
    have hz0B : i0 / j ^ (2 * e) ∈ B := hI i0 hi'.1 hi'.2
    have hz0N : i0 / j ^ (2 * e) ∈ nonUnitsIn ξ := div_pow_mem_nonUnitsIn hi'.2 hj _
    obtain ⟨d, hd⟩ : ∃ d, 2 * e = t2 + d := ⟨2 * e - t2, by omega⟩
    have hp0B : φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e)) ∈ B :=
      B.mul_mem (B.mul_mem (B.pow_mem (hOB hφO) d) (B.pow_mem hw _)) hz0B
    have hp0N : φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e)) ∈ nonUnitsIn ξ :=
      mul_mem_nonUnitsIn (hBξ (B.mul_mem (B.pow_mem (hOB hφO) d) (B.pow_mem hw _))) hz0N
    have hv := isUnitIn_one_sub_of_mem_nonUnitsIn hBl hBξ hp0B hp0N
    have key : φ ^ t2 * (1 - φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e))) = ε0 := by
      have hjpow : (j / φ) ^ (2 * e) * φ ^ t2 * φ ^ d = j ^ (2 * e) := by
        rw [mul_assoc, ← pow_add, ← hd, ← mul_pow, div_mul_cancel₀ _ hφ0]
      have hi0 : i0 / j ^ (2 * e) * j ^ (2 * e) = i0 := div_mul_cancel₀ _ (pow_ne_zero _ hj0)
      linear_combination -hsum - hi0 - (i0 / j ^ (2 * e)) * hjpow
    have hφX : φ ^ t2 * ∏ i, x i ∈ radicalIn B {p} := by
      have e1 : φ ^ t2 * ∏ i, x i = (1 - φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e)))⁻¹ *
          (ε0 * ∏ i, x i) := by
        rw [← key]
        generalize (1 - φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e))) = v at hv ⊢
        rw [mul_comm (φ ^ t2) v, mul_assoc v, inv_mul_cancel_left₀ hv.2.1]
      rw [e1]
      exact mul_mem_radicalIn hpB hv.2.2 (radicalIn_mono hOB hεrad)
    have hY : ((φ ^ n0 / j) ^ n3) ^ r * (φ ^ t2 * ∏ i, x i) =
        φ ^ (t2 + n0 * n3 * r) * ∏ i, x i / j ^ n3 := by
      rw [hX, pow_add, pow_mul, pow_mul]
      have : (φ ^ n0 / j) ^ n3 * j ^ n3 = (φ ^ n0) ^ n3 := by rw [← mul_pow, div_mul_cancel₀ _ hj0]
      rw [← this, mul_pow]
      ring
    have h3 : φ ^ (t2 + n0 * n3 * r) * ∏ i, x i / j ^ n3 ∈ radicalIn B {p} := by
      rw [← hY]
      exact mul_mem_radicalIn hpB (B.pow_mem (B.pow_mem hφj _) _) hφX
    refine mem_radicalIn_of_pow_mem hqB (n := t2 + n0 * n3 * r + 1) ?_
    have e2 : (φ * ∏ i, x i / j ^ n3) ^ (t2 + n0 * n3 * r + 1) =
        (φ * (∏ i, x i / j ^ n3) ^ (t2 + n0 * n3 * r)) * (φ ^ (t2 + n0 * n3 * r) * ∏ i, x i / j ^ n3) := by
      rw [mul_pow, pow_succ, pow_succ]
      ring
    rw [e2]
    exact mul_mem_radicalIn hpB (B.mul_mem (hOB hφO) (B.pow_mem hX''B _)) h3
  exact radicalIn_eq_of_mem_of_mem h1 h2

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end RadicalOfProductQuotients

section NonunitsOfSpanProducts

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_forall_ge_exists_eq_div_pow_of_mem_adjoin {O : Subalgebra k K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) {z : K}
    (hz : z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K))) :
    ∃ n₀, ∀ n ≥ n₀, ∃ g ∈ J ^ n, z = g / j ^ n := by
  obtain ⟨m, g, hg, rfl⟩ := exists_eq_div_pow_of_mem_adjoin hj hj0 z hz
  refine ⟨m, fun n hn => ⟨g * j ^ (n - m), ?_, ?_⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]
    exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp

theorem mem_nonUnitsIn_of_mem_span {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) : ∀ z ∈ Submodule.span ξ (nonUnitsIn ξ), z ∈ nonUnitsIn ξ := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact zero_mem_nonUnitsIn ξ
  | add x y _ _ a b => exact add_mem_nonUnitsIn hξ a b
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem_nonUnitsIn r.2 hx

theorem mem_nonUnitsIn_of_mem_span_mul_span {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) :
    ∀ z ∈ Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ), z ∈ nonUnitsIn ξ := by
  intro z hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y a b => add_mem_nonUnitsIn hξ a b)
  rw [mul_comm]
  exact mul_mem_nonUnitsIn (mem_nonUnitsIn_of_mem_span hξ b hb).1 (mem_nonUnitsIn_of_mem_span hξ a ha)

theorem prod_mem_pow_mul_card {O : Subalgebra k K} {J : Submodule O K} {ι : Type*} (s : Finset ι) (a : ι → K) {M : ℕ}
    (h : ∀ i ∈ s, a i ∈ J ^ M) : ∏ i ∈ s, a i ∈ J ^ (M * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero, pow_zero]
    exact mem_one_of_mem (O.one_mem)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add, mul_one, add_comm, pow_add]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self i s))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (a : ι → K) (h : ∀ i ∈ s, IsUnitIn R (a i)) :
    IsUnitIn R (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isUnitIn_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self i s)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem exists_mul_mem_interSubmodule_of_no_generators {O ξ B : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) {Jset : Set K} {j : K} {r : ℕ}
    (x : Fin r → K) (hcl0 : ∀ h ∈ O, h ∈ nonUnitsIn ξ → h ∈ spanIn ξ (Set.range x)) (y : Fin 0 → K) :
    ∀ h ∈ spanInterNonunits O ξ, ∃ (σ : K) (α : Fin 0 → K) (N : ℕ), σ ∈ Submodule.span O Jset ^ N ∧
      (∀ l, α l ∈ Submodule.span O Jset ^ N) ∧ IsUnitIn B (σ / j ^ N) ∧
      σ * h - ∑ l, α l * y l ∈ interSubmodule hOξ (spanInterNonunits O ξ) (maximalSqSupSpanRange ξ x) := by
  intro h hh
  refine ⟨1, fun l => l.elim0, 0, by rw [pow_zero]; exact mem_one_of_mem O.one_mem, fun l => l.elim0,
    by rw [pow_zero, div_one]; exact isUnitIn_one B, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_mul]
  have := (mem_spanInterNonunits_iff hξ hOξ).1 hh
  exact ⟨hh, Submodule.mem_sup_right (hcl0 h this.1 this.2)⟩

theorem sub_mem_nonUnitsIn_of_map_eq {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {a b : ξ} (h : ρ a = ρ b) :
    (a : K) - b ∈ nonUnitsIn ξ :=
  ⟨ξ.sub_mem a.2 b.2, (hρ.2 (a - b)).1 (by rw [map_sub, h, sub_self])⟩

theorem exists_mul_sub_sum_mem_interSubmodule {O ξ B : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ)
    (hBξ : B ≤ ξ) {Jset : Set K} (hJO : Jset ⊆ O) {j : K} (hjJ : j ∈ Jset) (hj : IsUnitIn ξ j)
    (hcl2 : ∀ z ∈ B, ∃ n ∈ adjoinDivSpan O Jset j, ∃ s ∈ adjoinDivSpan O Jset j, IsUnitIn B s ∧ z - n / s ∈ closureIdeal ξ B)
    {c : ℕ} (f : Fin c → K) (hf : ∀ i, f i ∈ closureIdeal ξ O)
    (hα : ∀ h ∈ closureIdeal ξ O, ∃ α : Fin c → ξ, (∀ i, ρ (α i) ∈ residueImage ρ B) ∧ h - ∑ i, (α i : K) * f i ∈
      ((Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) : Submodule ξ K) : Set K))
    {r : ℕ} (x : Fin r → K) :
    ∀ h ∈ spanInterNonunits O ξ, ∃ (σ : K) (α : Fin c → K) (N : ℕ), σ ∈ Submodule.span O Jset ^ N ∧
      (∀ l, α l ∈ Submodule.span O Jset ^ N) ∧ IsUnitIn B (σ / j ^ N) ∧
      σ * h - ∑ l, α l * f l ∈ interSubmodule hOξ (spanInterNonunits O ξ) (maximalSqSupSpanRange ξ x) := by
  intro h hh
  have hh' := (mem_spanInterNonunits_iff hξ hOξ).1 hh
  obtain ⟨α, hαT, hαm⟩ := hα h ⟨hh'.1, fun _ => hh'.2⟩
  have hw : ∀ i, ∃ w : ξ, (w : K) ∈ B ∧ ρ w = ρ (α i) := fun i => mem_residueImage_iff.1 (hαT i)
  choose w hwB hwρ using hw
  have hns : ∀ i, ∃ n ∈ adjoinDivSpan O Jset j, ∃ s ∈ adjoinDivSpan O Jset j, IsUnitIn B s ∧ (w i : K) - n / s ∈ closureIdeal ξ B :=
    fun i => hcl2 _ (hwB i)
  choose n hn s hs hsU hcl using hns
  have hjJ' : j ∈ Submodule.span O Jset := Submodule.subset_span hjJ
  have hj0 := hj.2.1
  have hJ1 : Submodule.span O Jset ≤ 1 := Submodule.span_le.2 fun f hf => mem_one_of_mem (hJO hf)
  have hJO' : ∀ N, ∀ z ∈ Submodule.span O Jset ^ N, z ∈ O := fun N z hz =>
    mem_of_mem_one (pow_le_one_of_le_one hJ1 N hz)
  choose Mn hMn using fun i => exists_forall_ge_exists_eq_div_pow_of_mem_adjoin hjJ' hj0 (hn i)
  choose Ms hMs using fun i => exists_forall_ge_exists_eq_div_pow_of_mem_adjoin hjJ' hj0 (hs i)
  set M := Finset.univ.sup (fun i => max (Mn i) (Ms i))
  have hMi : ∀ i, Mn i ≤ M ∧ Ms i ≤ M := fun i =>
    ⟨(le_max_left _ _).trans (Finset.le_sup (f := fun i => max (Mn i) (Ms i)) (Finset.mem_univ i)),
     (le_max_right _ _).trans (Finset.le_sup (f := fun i => max (Mn i) (Ms i)) (Finset.mem_univ i))⟩
  choose ν hνJ hνe using fun i => hMn i M (hMi i).1
  choose sg hsgJ hsge using fun i => hMs i M (hMi i).2
  have hjM : j ^ M ≠ 0 := pow_ne_zero _ hj0
  have hsgU : ∀ i, IsUnitIn ξ (sg i) := by
    intro i
    have e1 : sg i = s i * j ^ M := by rw [hsge i, div_mul_cancel₀ _ hjM]
    rw [e1]
    exact isUnitIn_mul (isUnitIn_mono hBξ (hsU i)) (isUnitIn_pow hj M)
  refine ⟨∏ i, sg i, fun l => ν l * ∏ i ∈ Finset.univ.erase l, sg i, M * c, ?_, fun l => ?_, ?_, ?_⟩
  · have := prod_mem_pow_mul_card (J := Submodule.span O Jset) Finset.univ sg (M := M) (fun i _ => hsgJ i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · have hcard : (Finset.univ.erase l).card = c - 1 := by simp
    have := prod_mem_pow_mul_card (J := Submodule.span O Jset) (Finset.univ.erase l) sg (M := M) (fun i _ => hsgJ i)
    rw [hcard] at this
    have hc : M * c = M + M * (c - 1) := by
      have : c - 1 + 1 = c := by have := l.pos; omega
      calc M * c = M * (c - 1 + 1) := by rw [this]
        _ = M + M * (c - 1) := by ring
    rw [hc, pow_add]
    exact Submodule.mul_mem_mul (hνJ l) this
  · have e1 : (∏ i, sg i) / j ^ (M * c) = ∏ i, s i := by
      simp only [hsge]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [e1]
    exact isUnitIn_prod _ _ fun i _ => hsU i
  · have hσO : (∏ i, sg i) ∈ O := Subalgebra.prod_mem _ fun i _ => hJO' M _ (hsgJ i)
    have hdiff : ∀ l, (∏ i, sg i) * (α l : K) - ν l * ∏ i ∈ Finset.univ.erase l, sg i ∈ nonUnitsIn ξ := by
      intro l
      have hsg0 := (hsgU l).2.1
      have e1 : (∏ i, sg i) * (α l : K) - ν l * ∏ i ∈ Finset.univ.erase l, sg i =
          (∏ i, sg i) * ((α l : K) - ν l / sg l) := by
        rw [← Finset.mul_prod_erase Finset.univ sg (Finset.mem_univ l)]
        field_simp
      rw [e1]
      refine mul_mem_nonUnitsIn (hOξ hσO) ?_
      have h1 : (α l : K) - w l ∈ nonUnitsIn ξ := sub_mem_nonUnitsIn_of_map_eq hρ (hwρ l).symm
      have h2 : (w l : K) - n l / s l ∈ nonUnitsIn ξ := ((mem_closureIdeal_iff hBξ).1 (hcl l)).2
      have e2 : n l / s l = ν l / sg l := by rw [hνe l, hsge l]; field_simp
      have e3 : (α l : K) - ν l / sg l = ((α l : K) - w l) + ((w l : K) - n l / s l) := by
        rw [e2]; ring
      rw [e3]
      exact add_mem_nonUnitsIn hξ h1 h2
    have eT : (∏ i, sg i) * h - ∑ l, ν l * (∏ i ∈ Finset.univ.erase l, sg i) * f l =
        (∏ i, sg i) * (h - ∑ l, (α l : K) * f l) +
          ∑ l, ((∏ i, sg i) * (α l : K) - ν l * ∏ i ∈ Finset.univ.erase l, sg i) * f l := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
      ring
    have hT2 : (∏ i, sg i) * h - ∑ l, ν l * (∏ i ∈ Finset.univ.erase l, sg i) * f l ∈
        Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) := by
      rw [eT]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun l _ => Submodule.mul_mem_mul
        (Submodule.subset_span (hdiff l)) (Submodule.subset_span ((hf l).2 hOξ)))
      have := Submodule.smul_mem _ (⟨_, hOξ hσO⟩ : ξ) hαm
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    have hTO : (∏ i, sg i) * h - ∑ l, ν l * (∏ i ∈ Finset.univ.erase l, sg i) * f l ∈ O :=
      O.sub_mem (O.mul_mem hσO hh'.1) (Subalgebra.sum_mem _ fun l _ =>
        O.mul_mem (O.mul_mem (hJO' M _ (hνJ l))
          (Subalgebra.prod_mem _ fun i _ => hJO' M _ (hsgJ i))) (hf l).1)
    exact ⟨(mem_spanInterNonunits_iff hξ hOξ).2 ⟨hTO, mem_nonUnitsIn_of_mem_span_mul_span hξ _ hT2⟩, Submodule.mem_sup_left hT2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end NonunitsOfSpanProducts

section TransverseCutWithBoundaryIdeals

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem fg_adjoin_union {A : Subalgebra k K} (hA : A.FG) {T : Set K} (hT : T.Finite) :
    (Algebra.adjoin k ((A : Set K) ∪ T)).FG := by
  obtain ⟨s, hs, hsA⟩ := Subalgebra.fg_def.1 hA
  refine Subalgebra.fg_def.2 ⟨s ∪ T, hs.union hT, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_) (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    have : z ∈ A := by rw [← hsA]; exact Algebra.subset_adjoin hz
    exact Algebra.subset_adjoin (Or.inl this)
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_) (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    rw [SetLike.mem_coe, ← hsA] at hz
    exact Algebra.adjoin_mono Set.subset_union_left hz

theorem fg_adjoinWeightedQuotients (hB : SubalgebraSpecProperties k) {O ξ : Subalgebra k K} (hO : GlobalPresentations.IsAffineChart O) {Jset : Set K} (hJO : Jset ⊆ O)
    {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) : (adjoinWeightedQuotients O ξ Jset x j e).FG := by
  have hN := (hB.chart hO).1
  obtain ⟨T1, hT1J, hT1f, hT1⟩ := hB.fin_span hN hJO
  obtain ⟨T2, hT2P, hT2f, hT2⟩ := hB.fin_span hN (S := {f | f ∈ O ∧ f ∈ nonUnitsIn ξ}) (fun f hf => hf.1)
  set D := Algebra.adjoin k ((O : Set K) ∪ ((fun f => f / j) '' T1 ∪ Set.range (fun i => x i / j ^ (e + 2 * e)) ∪
    (fun f => f / j ^ (2 * e)) '' T2))
  have hOD : O ≤ D := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hCD : adjoinWeightedQuotients O ξ Jset x j e = D := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro z (((hz | ⟨f, hf, rfl⟩) | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
      · exact hOD hz
      · have hf' : f ∈ spanIn O T1 := by rw [hT1]; exact hf
        exact div_mem_of_mem_spanIn hOD (fun z hz => Algebra.subset_adjoin (Or.inr (Or.inl (Or.inl ⟨z, hz, rfl⟩)))) f hf'
      · exact Algebra.subset_adjoin (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
      · have hf' : f ∈ spanIn O T2 := by rw [hT2]; exact hf
        exact div_mem_of_mem_spanIn hOD (fun z hz => Algebra.subset_adjoin (Or.inr (Or.inr ⟨z, hz, rfl⟩))) f hf'
    · refine Algebra.adjoin_le (Set.union_subset (fun z hz => le_adjoinWeightedQuotients hz) ?_)
      rintro z ((⟨f, hf, rfl⟩ | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨f, Submodule.subset_span (hT1J hf), rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨f, Submodule.subset_span (hT2P hf), rfl⟩)
  rw [hCD]
  exact fg_adjoin_union hO.1 (((hT1f.image _).union (Set.finite_range _)).union (hT2f.image _))

theorem nonUnitsIn_eq_spanIn_closureIdeal (hB : SubalgebraSpecProperties k) {ξ R : Subalgebra k K} (hξl : IsLocalSubalgebra ξ) (hξR : ξ ∈ spec R) (hRξ : R ≤ ξ) :
    nonUnitsIn ξ = spanIn ξ (closureIdeal ξ R) := by
  apply Set.eq_of_subset_of_subset
  · intro f hf
    obtain ⟨a, haR, s, hsR, hsU, rfl⟩ := (hB.spec_iff.1 hξR).2.2 f hf.1
    have ha : a ∈ closureIdeal ξ R := by
      refine (mem_closureIdeal_iff hRξ).2 ⟨haR, ?_⟩
      have e1 : a = s * (a / s) := by field_simp [hsU.2.1]
      rw [e1]; exact mul_mem_nonUnitsIn (hRξ hsR) hf
    have := (Submodule.span ξ (closureIdeal ξ R)).smul_mem (⟨s⁻¹, hsU.2.2⟩ : ξ) (Submodule.subset_span ha)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rwa [div_eq_inv_mul]
  · exact fun f hf => mem_nonUnitsIn_of_mem_span hξl f (Submodule.span_mono (fun z hz => ((mem_closureIdeal_iff hRξ).1 hz).2) hf)

theorem transverseCutWithBoundaryIdeals_properties (hB : SubalgebraSpecProperties k) (hCB : TransverseCutProperties k) (hRegularParameterProperties : RegularParameterProperties k) {O ξ R : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hO : GlobalPresentations.IsAffineChart O) (hR : R ∈ spec O) (hRξ : R ≤ ξ) (hξ : ξ ∈ spec O) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    {x : Fin r → K} {p : K} (hcut : TransverseCutWithBoundaryIdeals (fun _ => ({p} : Set K)) ξ R (fun i R => spanIn R {x i}) c) :
    IsNormal (residueImage ρ R) ∧ (∃ y : Fin c → K, closureIdeal ξ R = spanIn R (Set.range x ∪ Set.range y) ∧
      IsMinimalGenerators ξ (Fin.append x y)) ∧ (∏ i, x i) ∈ radicalIn R {p} ∧
      Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' ∧ ∀ i, x i ≠ 0 := by
  obtain ⟨C, b, h, hsnc, hcl, hE⟩ := hcut
  have hEss : IsEssentiallyFiniteType R := ⟨O, hO.1, hO.2.1, hR⟩
  have hξR : ξ ∈ spec R := hB.mid hξ (le_of_mem_spec hR) hRξ
  have hξl := (hB.spec_iff.1 hξ).1
  subst h
  simp only [Fin.cast_eq_self] at hE
  obtain ⟨htr, _, hnorm, _, _, hMG⟩ := hCB (fun _ => {p}) ξ R ρ C.r c hEss hξR hρ ⟨C, b, hsnc, rfl, hcl⟩
  have hxe : ∀ i, ∃ a ∈ R, x i = a * C.e i := fun i =>
    mem_spanIn_singleton_iff.1 (by rw [← hE i]; exact Submodule.subset_span rfl)
  have hex : ∀ i, ∃ a ∈ R, (C.e i : K) = a * x i := fun i =>
    mem_spanIn_singleton_iff.1 (by rw [hE i]; exact Submodule.subset_span rfl)
  have hspan : spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))) =
      spanIn R (Set.range x ∪ Set.range (fun l => C.y (b l))) := by
    unfold spanIn; congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 (Set.union_subset ?_ (fun z hz => Submodule.subset_span (Or.inr hz)))
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha, e1⟩ := hex i
      dsimp only
      rw [e1]
      have := (Submodule.span R (Set.range x ∪ Set.range (fun l => C.y (b l)))).smul_mem (⟨a, ha⟩ : R)
        (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    · refine Submodule.span_le.2 (Set.union_subset ?_ (fun z hz => Submodule.subset_span (Or.inr hz)))
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, ha, e1⟩ := hxe i
      rw [e1]
      have := (Submodule.span R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l)))).smul_mem
        (⟨a, ha⟩ : R) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  rw [hspan] at hcl
  have hmax : nonUnitsIn ξ = spanIn ξ (Set.range x ∪ Set.range (fun l => C.y (b l))) := by
    rw [nonUnitsIn_eq_spanIn_closureIdeal hB hξl hξR hRξ, hcl]
    exact congrArg (fun M : Submodule ξ K => (M : Set K)) (span_spanIn_eq hRξ)
  refine ⟨hnorm, ⟨_, hcl, hMG x _ hmax⟩, ?_, htr, fun i h0 => ?_⟩
  · have hrad := (hRegularParameterProperties.mem C hEss hsnc).2.2.2.2
    choose a ha hae using hxe
    have hxR : ∀ i, x i ∈ R := fun i => by
      rw [hae i]; exact R.mul_mem (ha i) ((hRegularParameterProperties.mem C hEss hsnc).1 i).1
    rw [hrad]
    refine mem_radicalIn_singleton_iff.2 ⟨Subalgebra.prod_mem _ fun i _ => hxR i, 1, ∏ i, a i,
      Subalgebra.prod_mem _ fun i _ => ha i, ?_⟩
    rw [pow_one, Finset.prod_congr rfl (fun i _ => hae i), Finset.prod_mul_distrib]
  · obtain ⟨a, _, e1⟩ := hex i
    rw [h0, mul_zero] at e1
    exact (C.e i).ne_zero e1
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end TransverseCutWithBoundaryIdeals

section ChartPreimagePowIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pow_mul_le_of_le_span_sup {O : Subalgebra k K} {φ : K} (hφ : φ ∈ O) {J I N0 T : Submodule O K}
    (hJ : J ≤ Submodule.span O {φ} ⊔ I) (hI1 : I ≤ 1) (hN0I : N0 ≤ I) (hIT : I * I ≤ T) (t : ℕ)
    (hstep : ∀ m ∈ N0, φ ^ t * m ∈ T) : J ^ t * N0 ≤ T := by
  have hsing : ∀ n : ℕ, Submodule.span O {φ ^ n} ≤ 1 := fun n =>
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_one_of_mem (O.pow_mem hφ n)))
  have hφ1 : Submodule.span O {φ} ≤ 1 :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_one_of_mem hφ))
  have hP : ∀ n : ℕ, J ^ n ≤ Submodule.span O {φ ^ n} ⊔ I := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; exact le_sup_left
    | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih hJ).trans ?_
      rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · rw [Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ]; exact le_sup_left
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (le_refl I) hφ1) (le_of_eq (mul_one I)))
      · exact le_sup_of_le_right
          (le_trans (mul_le_mul' (hsing n) (le_refl I)) (le_of_eq (one_mul I)))
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (le_refl I) hI1) (le_of_eq (mul_one I)))
  refine (mul_le_mul' (hP t) le_rfl).trans ?_
  rw [Submodule.sup_mul]
  refine sup_le (Submodule.mul_le.2 fun a ha m hm => ?_) ((mul_le_mul' le_rfl hN0I).trans hIT)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact T.smul_mem c (hstep m hm)

theorem chartPreimagePowIdeal_properties (hI : IntegralClosureProperties k) {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hOξ : O ≤ ξ)
    {φ : ξ} (hφO : (φ : K) ∈ O) (hφ : IsUnitIn ξ (φ : K)) {S : Set K'}
    (hNn : IsNormal (GlobalPresentations.normalization (residueImage ρ O))) (hSN : S ⊆ GlobalPresentations.normalization (residueImage ρ O))
    (hφS : ρ φ ∈ radicalIn (GlobalPresentations.normalization (residueImage ρ O)) S) {t0 : ℕ}
    (ht0 : ∀ z ∈ GlobalPresentations.normalization (residueImage ρ O), ρ φ ^ t0 * z ∈ residueImage ρ O) {s d : ℕ} (hs : t0 + 1 ≤ s) :
    chartPreimagePowIdeal O ρ φ S s d ⊆ O ∧
    (∀ f ∈ chartPreimagePowIdeal O ρ φ S s d, ∀ hf : f ∈ ξ, ρ ⟨f, hf⟩ / ρ φ ^ s ∈
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (GlobalPresentations.normalization (residueImage ρ O)) ((Submodule.span (GlobalPresentations.normalization (residueImage ρ O)) S ^ d :
        Submodule (GlobalPresentations.normalization (residueImage ρ O)) K') : Set K')) ∧
    (∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal (GlobalPresentations.normalization (residueImage ρ O)) ((Submodule.span (GlobalPresentations.normalization (residueImage ρ O)) S ^ d :
        Submodule (GlobalPresentations.normalization (residueImage ρ O)) K') : Set K'), ρ φ ^ s * h ∈ residueImage ρ O ∧
      ∃ f ∈ chartPreimagePowIdeal O ρ φ S s d, ∃ hf : f ∈ ξ, ρ ⟨f, hf⟩ = ρ φ ^ s * h) ∧
    (∀ f ∈ chartPreimagePowIdeal O ρ φ S s d, ∃ u ∈ O, f - φ * u ∈ nonUnitsIn ξ) ∧
    (∃ n, (φ : K) ^ n ∈ chartPreimagePowIdeal O ρ φ S s d) ∧
    (∀ f ∈ O, f ∈ nonUnitsIn ξ → f ∈ chartPreimagePowIdeal O ρ φ S s d) := by
  set N := GlobalPresentations.normalization (residueImage ρ O)
  set ICL := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal N ((Submodule.span N S ^ d : Submodule N K') : Set K')
  have hρφ : ρ φ ≠ 0 := map_ne_zero_of_isUnitIn hρ hφ
  have hρφs : ρ φ ^ s ≠ 0 := pow_ne_zero _ hρφ
  have hφbar : ρ φ ∈ residueImage ρ O := mem_residueImage_iff.2 ⟨φ, hφO, rfl⟩
  have hpowN : ((Submodule.span N S ^ d : Submodule N K') : Set K') ⊆ N := fun z hz =>
    mem_of_mem_one (pow_le_one_of_le_one (Submodule.span_le.2 fun f hf => mem_one_of_mem (hSN hf)) d hz)
  have hICL : ICL ⊆ N := fun z hz => (hI.sub hNn hpowN hz).1
  have hcond : ∀ m ≥ t0, ∀ h ∈ N, ρ φ ^ m * h ∈ residueImage ρ O := by
    intro m hm h hh
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hφbar _) (ht0 h hh)
  have hmem : ∀ {f : K} (hf : f ∈ ξ), f ∈ O → ρ ⟨f, hf⟩ / ρ φ ^ s ∈ ICL →
      f ∈ chartPreimagePowIdeal O ρ φ S s d :=
    fun hf hfO h => ⟨hfO, fun _ => h⟩
  have h0ICL : (0 : K') ∈ ICL := hI.span.2.2.1 (Submodule.zero_mem _)
  refine ⟨fun f hf => hf.1, fun f hf h => hf.2 h, fun h hh => ?_, fun f hf => ?_, ?_,
    fun f hfO hfN => ?_⟩
  · have h1 := hcond s (by omega) h (hICL hh)
    refine ⟨h1, ?_⟩
    obtain ⟨w, hwO, hw⟩ := mem_residueImage_iff.1 h1
    refine ⟨w, hmem w.2 hwO ?_, w.2, hw⟩
    rw [hw, mul_div_cancel_left₀ _ hρφs]
    exact hh
  · have hf' := hf.2 (hOξ hf.1)
    have h1 := hcond (s - 1) (by omega) _ (hICL hf')
    obtain ⟨w, hwO, hw⟩ := mem_residueImage_iff.1 h1
    refine ⟨w, hwO, ?_⟩
    have := sub_mem_nonUnitsIn_of_map_eq hρ (a := ⟨f, hOξ hf.1⟩) (b := φ * w) (by
      rw [map_mul, hw, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s),
        mul_div_cancel₀ _ hρφs])
    simpa using this
  · obtain ⟨_, m, hm⟩ := hφS
    refine ⟨s + m * d, hmem (ξ.pow_mem φ.2 _) (O.pow_mem hφO _) ?_⟩
    have e1 : ρ ⟨(φ : K) ^ (s + m * d), ξ.pow_mem φ.2 _⟩ = ρ φ ^ (s + m * d) := by
      rw [← map_pow]; rfl
    rw [e1, pow_add, mul_div_cancel_left₀ _ hρφs, pow_mul]
    exact hI.span.2.2.1 (Submodule.subset_span (Submodule.pow_mem_pow _ hm d))
  · refine hmem (hOξ hfO) hfO ?_
    rw [map_eq_zero_of_not_isUnitIn hρ (b := ⟨f, hOξ hfO⟩) hfN.2, zero_div]
    exact h0ICL

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnChartAfterBlowup

end ChartPreimagePowIdeal
