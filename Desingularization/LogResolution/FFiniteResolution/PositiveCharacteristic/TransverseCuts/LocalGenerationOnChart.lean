module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section NonunitsOfLocalSubalgebras

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule

section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem comap_smul_eq_mul_of_le_one (J : Submodule R S) (hJ : J ≤ 1) (M : Submodule R S) :
    (J.comap (Algebra.linearMap R S)) • M = J * M := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr m hm
    rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul hr hm
  · rw [Submodule.mul_le]
    intro a ha m hm
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (hJ ha)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem_smul ha hm

theorem comap_pow_smul_eq_pow_mul (J : Submodule R S) (hJ : J ≤ 1) (M : Submodule R S) (n : ℕ) :
    (J.comap (Algebra.linearMap R S)) ^ n • M = J ^ n * M := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Submodule.mul_smul, ih, comap_smul_eq_mul_of_le_one J hJ, pow_succ', mul_assoc]

theorem exists_pow_mul_inf_le_of_le_one [IsNoetherianRing R] (J M N : Submodule R S) (hJ : J ≤ 1) (hM : M.FG) (hSubmoduleLe : N ≤ M) :
    ∃ s, ∀ n ≥ s, J ^ n * M ⊓ N ≤ J ^ (n - s) * N := by
  have : Module.Finite R M := Module.Finite.iff_fg.2 hM
  obtain ⟨s, hs⟩ := Ideal.exists_pow_inf_eq_pow_smul (J.comap (Algebra.linearMap R S)) (N.comap M.subtype)
  refine ⟨s, fun n hn => ?_⟩
  calc J ^ n * M ⊓ N = Submodule.map M.subtype ((J.comap (Algebra.linearMap R S)) ^ n • ⊤ ⊓ N.comap M.subtype) := by
        rw [Submodule.map_inf _ M.injective_subtype, Submodule.map_smul'', Submodule.map_subtype_top,
          Submodule.map_comap_subtype, inf_eq_right.2 hSubmoduleLe, comap_pow_smul_eq_pow_mul J hJ]
    _ = Submodule.map M.subtype ((J.comap (Algebra.linearMap R S)) ^ (n - s) •
          ((J.comap (Algebra.linearMap R S)) ^ s • ⊤ ⊓ N.comap M.subtype)) := by rw [hs n hn]
    _ ≤ (J.comap (Algebra.linearMap R S)) ^ (n - s) • N := by
        rw [Submodule.map_smul'']
        refine Submodule.smul_mono le_rfl ((Submodule.map_mono inf_le_right).trans ?_)
        rw [Submodule.map_comap_subtype, inf_eq_right.2 hSubmoduleLe]
    _ = J ^ (n - s) * N := comap_pow_smul_eq_pow_mul J hJ N _

theorem fg_of_le_one [IsNoetherianRing R] (N : Submodule R S) (h : N ≤ 1) : N.FG := by
  have : IsNoetherian R (1 : Submodule R S) := by
    rw [Submodule.one_eq_span]; exact isNoetherian_span_of_finite R (Set.finite_singleton 1)
  exact isNoetherian_submodule.1 this N h

end

universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_nonUnitsIn {ξ : Subalgebra k K} {r x : K} (hr : r ∈ ξ) (hx : x ∈ nonUnitsIn ξ) : r * x ∈ nonUnitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨ξ.mul_mem hr hx1, fun ⟨_, h0, hi⟩ => hx2 ⟨hx1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : x⁻¹ = r * (r * x)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul h0)]
  rw [this]; exact ξ.mul_mem hr hi

theorem zero_mem_nonUnitsIn (ξ : Subalgebra k K) : (0 : K) ∈ nonUnitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonUnitsIn {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ nonUnitsIn ξ) (hy : y ∈ nonUnitsIn ξ) :
    x + y ∈ nonUnitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨ξ.add_mem hx1 hy1, fun ⟨_, h0, hi⟩ => ?_⟩
  rcases hξ (x * (x + y)⁻¹) (ξ.mul_mem hx1 hi) with h | h
  · rw [mul_comm] at h; exact (mul_mem_nonUnitsIn hi ⟨hx1, hx2⟩).2 h
  · have e : 1 - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by field_simp; ring
    rw [e] at h; exact (mul_mem_nonUnitsIn hi ⟨hy1, hy2⟩).2 h

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le {B ξ : Subalgebra k K} (h : B ≤ ξ) {a : K} (ha : IsUnitIn B a) : IsUnitIn ξ a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnit_of_isUnitIn {B : Subalgebra k K} {a : K} (ha : IsUnitIn B a) : IsUnit (⟨a, ha.1⟩ : B) :=
  IsUnit.of_mul_eq_one ⟨a⁻¹, ha.2.2⟩ (Subtype.ext (by simp [ha.2.1]))

theorem isLocalRing_of_isLocalSubalgebra {B : Subalgebra k K} (hB : IsLocalSubalgebra B) : IsLocalRing B := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
  rcases hB a a.2 with h | h
  · exact Or.inl (isUnit_of_isUnitIn h)
  · exact Or.inr (isUnit_of_isUnitIn h)

theorem mem_maximalIdeal_of_mem_nonUnitsIn {B ξ : Subalgebra k K} [IsLocalRing B] (hBξ : B ≤ ξ) {x : K} (hx : x ∈ nonUnitsIn ξ) (hxB : x ∈ B) :
    (⟨x, hxB⟩ : B) ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro h
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 h
  have hw' : x * (w : K) = 1 := by simpa using congrArg Subtype.val hw
  apply hx.2
  refine ⟨hx.1, left_ne_zero_of_mul_eq_one hw', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hw']; exact hBξ w.2

theorem isUnitIn_sub_of_mem_nonUnitsIn {B ξ : Subalgebra k K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {t p : K} (ht : IsUnitIn B t)
    (hp : p ∈ nonUnitsIn ξ) (hpB : p ∈ B) : IsUnitIn B (t - p) := by
  rcases hB (p * t⁻¹) (B.mul_mem hpB ht.2.2) with h | h
  · rw [mul_comm] at h; exact absurd (isUnitIn_of_le hBξ h) (mul_mem_nonUnitsIn (hBξ ht.2.2) hp).2
  · have e : t - p = (1 - p * t⁻¹) * t := by field_simp [ht.2.1]
    rw [e]; exact isUnitIn_mul h ht

theorem mem_closureIdeal_iff {ξ B : Subalgebra k K} (h : B ≤ ξ) {x : K} : x ∈ closureIdeal ξ B ↔ x ∈ B ∧ x ∈ nonUnitsIn ξ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩

theorem mem_closureIdeal_of_mem_span {ξ B : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (h : B ≤ ξ) {S : Set K} (hS : S ⊆ closureIdeal ξ B) :
    ∀ x ∈ Submodule.span B S, x ∈ closureIdeal ξ B := by
  intro x hx
  rw [mem_closureIdeal_iff h]
  induction hx using Submodule.span_induction with
  | mem x hx => exact (mem_closureIdeal_iff h).1 (hS hx)
  | zero => exact ⟨B.zero_mem, zero_mem_nonUnitsIn ξ⟩
  | add x y _ _ a b => exact ⟨B.add_mem a.1 b.1, add_mem_nonUnitsIn hξ a.2 b.2⟩
  | smul r x _ hx =>
    rw [Subalgebra.smul_def]
    exact ⟨B.mul_mem r.2 hx.1, mul_mem_nonUnitsIn (h r.2) hx.2⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart

end NonunitsOfLocalSubalgebras

section AdjoinQuotientsOfPowers

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pow_le_one_of_le_one {O : Subalgebra k K} {J : Submodule O K} (hJ : J ≤ 1) (n : ℕ) : J ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hJ).trans (by simp)

theorem mem_of_mem_one {O : Subalgebra k K} {x : K} (h : x ∈ (1 : Submodule O K)) : x ∈ O := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 h
  exact y.2

theorem mem_one_of_mem {O : Subalgebra k K} {x : K} (h : x ∈ O) : x ∈ (1 : Submodule O K) :=
  Submodule.mem_one.2 ⟨⟨x, h⟩, rfl⟩

theorem exists_eq_div_pow_of_mem_adjoin {O : Subalgebra k K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) :
    ∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)),
      ∃ n, ∃ g ∈ J ^ n, z = g / j ^ n := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, x, by rw [pow_zero]; exact mem_one_of_mem hx, by simp⟩
    · exact ⟨1, f, by simpa using hf, by simp⟩
  | algebraMap r =>
    exact ⟨0, algebraMap k K r, by rw [pow_zero]; exact mem_one_of_mem (O.algebraMap_mem r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * j ^ m + g' * j ^ n, add_mem ?_ ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj m)
    · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hg' (Submodule.pow_mem_pow _ hj n)
    · field_simp; ring
  | mul x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * g', ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg hg'
    · rw [pow_add, div_mul_div_comm]

theorem forall_ge_exists_eq_div_pow_of_mem_adjoin {O : Subalgebra k K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) {z : K}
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

theorem div_pow_mem_adjoin_of_mem_pow {O : Subalgebra k K} {J : Submodule O K} {j : K} :
    ∀ n, ∀ g ∈ J ^ n, g / j ^ n ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [pow_zero, div_one] at hg ⊢
    exact Algebra.subset_adjoin (Or.inl (mem_of_mem_one hg))
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun m hm f hf => ?_) (fun x y a b => ?_)
    · have e : m * f / j ^ (n + 1) = m / j ^ n * (f / j) := by rw [pow_succ, div_mul_div_comm]
      rw [e]
      exact Subalgebra.mul_mem _ (ih m hm) (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    · rw [add_div]; exact add_mem a b

theorem exists_sub_mem_of_mem_adjoin_union {S1 S2 S3 : Set K} {B : Subalgebra k K} (hAB : Algebra.adjoin k (S1 ∪ S2 ∪ S3) ≤ B)
    (P : Submodule B K) (h2 : S2 ⊆ P) (h3 : S3 ⊆ P) :
    ∀ a ∈ Algebra.adjoin k (S1 ∪ S2 ∪ S3), ∃ n ∈ Algebra.adjoin k S1, a - n ∈ P := by
  have h1 : Algebra.adjoin k S1 ≤ Algebra.adjoin k (S1 ∪ S2 ∪ S3) :=
    Algebra.adjoin_mono (Set.subset_union_left.trans Set.subset_union_left)
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | hx) | hx
    · exact ⟨x, Algebra.subset_adjoin hx, by simp⟩
    · exact ⟨0, zero_mem _, by simpa using h2 hx⟩
    · exact ⟨0, zero_mem _, by simpa using h3 hx⟩
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, hn, hxn⟩ := a
    obtain ⟨n', hn', hyn⟩ := b
    exact ⟨n + n', add_mem hn hn', by rw [add_sub_add_comm]; exact add_mem hxn hyn⟩
  | mul x y hx _ a b =>
    obtain ⟨n, hn, hxn⟩ := a
    obtain ⟨n', hn', hyn⟩ := b
    refine ⟨n * n', mul_mem hn hn', ?_⟩
    have e : x * y - n * n' = (⟨x, hAB hx⟩ : B) • (y - n') + (⟨n', hAB (h1 hn')⟩ : B) • (x - n) := by
      simp only [Subalgebra.smul_def]; ring
    rw [e]
    exact add_mem (P.smul_mem _ hyn) (P.smul_mem _ hxn)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart

end AdjoinQuotientsOfPowers

section QuotientsInNonunits

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem div_pow_eq_pow_mul_div_pow {j : K} (hj0 : j ≠ 0) {a b c : ℕ} (h : a + b = c) (f : K) : f / j ^ a = j ^ b * (f / j ^ c) := by
  subst h
  rw [pow_add]
  field_simp

theorem div_pow_mem_nonUnitsIn {ξ : Subalgebra k K} {f j : K} (hf : f ∈ nonUnitsIn ξ) (hj : IsUnitIn ξ j) (n : ℕ) :
    f / j ^ n ∈ nonUnitsIn ξ := by
  rw [div_eq_inv_mul, ← inv_pow]
  exact mul_mem_nonUnitsIn (pow_mem hj.2.2 n) hf

theorem div_mem_of_mem_span {O B : Subalgebra k K} (h : O ≤ B) (T : Set K) (u : K) (N : Submodule B K)
    (H : ∀ x ∈ T, x / u ∈ N) : ∀ x ∈ Submodule.span O T, x / u ∈ N := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact H x hx
  | zero => simp
  | add x y _ _ a b =>
    rw [add_div]
    exact add_mem a b
  | smul r x _ hx =>
    have key := N.smul_mem ⟨r, h r.2⟩ hx
    convert key using 1
    change (r : K) * x / u = (r : K) * (x / u)
    ring

theorem div_mem_of_mem_adjoin_of_mem_nonUnitsIn {O ξ B : Subalgebra k K} {I J : Submodule O K} {j : K} {s : ℕ}
    (hI : ∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ nonUnitsIn ξ) (hJ : J ≤ 1) (hj : j ∈ J) (hjξ : IsUnitIn ξ j)
    (hs : ∀ n ≥ s, J ^ n * 1 ⊓ I ≤ J ^ (n - s) * I)
    (hO1B : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) ≤ B)
    (N : Submodule B K) (u : K) (hN : ∀ f ∈ I, f / j ^ s / u ∈ N) :
    ∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)), z ∈ nonUnitsIn ξ → z / u ∈ N := by
  intro z hz hzξ
  obtain ⟨n₀, hn₀⟩ := forall_ge_exists_eq_div_pow_of_mem_adjoin hj hjξ.2.1 hz
  obtain ⟨g, hg, rfl⟩ := hn₀ (n₀ + s) (by omega)
  have hgI : g ∈ I := by
    rw [hI]
    refine ⟨mem_of_mem_one (pow_le_one_of_le_one hJ _ hg), ?_⟩
    have e : g = j ^ (n₀ + s) * (g / j ^ (n₀ + s)) := by field_simp [hjξ.2.1]
    rw [e]
    exact mul_mem_nonUnitsIn (pow_mem hjξ.1 _) hzξ
  have hg2 := hs (n₀ + s) (by omega) ⟨by rw [mul_one]; exact hg, hgI⟩
  rw [Nat.add_sub_cancel] at hg2
  refine Submodule.mul_induction_on (C := fun r => r / j ^ (n₀ + s) / u ∈ N) hg2 (fun h hh f hf => ?_)
    (fun x y a b => ?_)
  · have e : h * f / j ^ (n₀ + s) / u = (⟨h / j ^ n₀, hO1B (div_pow_mem_adjoin_of_mem_pow n₀ h hh)⟩ : B) • (f / j ^ s / u) := by
      change _ = h / j ^ n₀ * (f / j ^ s / u)
      rw [pow_add]
      ring
    rw [e]
    exact N.smul_mem _ (hN f hf)
  · simp only [add_div]
    exact add_mem a b

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart

end QuotientsInNonunits

section QuotientsModuloMaximalIdeal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem div_pow_mem_sup_maximalIdeal_smul {O ξ B : Subalgebra k K} [IsLocalRing B] {I J N₀ : Submodule O K} {r c e₁ s' e b N : ℕ} {j : K}
    {x : Fin r → K} {y : Fin c → K}
    (hI : ∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ nonUnitsIn ξ) (hJ : J ≤ 1) (hj : j ∈ J) (hjξ : IsUnitIn ξ j) (hBξ : B ≤ ξ)
    (hO1B : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) ≤ B)
    (hs' : ∀ n ≥ s', J ^ n * I ⊓ N₀ ≤ J ^ (n - s') * N₀)
    (hN₀e : J ^ e₁ * N₀ ≤ I * I ⊔ Submodule.span O (Set.range x))
    (he : s' + e₁ ≤ e) (hb : s' + e₁ ≤ b) (hy : ∀ l, y l ∈ I) (hIB : ∀ f ∈ I, f / j ^ b ∈ B)
    (P Q : Submodule B K) (hxQ : ∀ i, x i / j ^ (e + b) ∈ Q) (hyQ : ∀ l, y l / j ^ b ∈ Q)
    (hIP : ∀ f ∈ I, f / j ^ b ∈ P) (f : K) (hf : f ∈ I) (σ : K) (α : Fin c → K) (hσ : σ ∈ J ^ N)
    (hα : ∀ l, α l ∈ J ^ N) (hσu : IsUnitIn B (σ / j ^ N)) (hw : σ * f - ∑ l, α l * y l ∈ N₀) :
    f / j ^ b ∈ Q ⊔ IsLocalRing.maximalIdeal B • P := by
  have hj0 := hjξ.2.1
  have hjO : j ∈ O := mem_of_mem_one (hJ hj)
  have hOB : O ≤ B := fun z hz => hO1B (Algebra.subset_adjoin (Or.inl hz))
  have hjB : j ∈ B := hOB hjO
  set T := Q ⊔ IsLocalRing.maximalIdeal B • P with hT
  set w := σ * f - ∑ l, α l * y l with hwdef
  have hw1 : w ∈ J ^ N * I :=
    sub_mem (Submodule.mul_mem_mul hσ hf) (sum_mem fun l _ => Submodule.mul_mem_mul (hα l) (hy l))
  have hw2 : j ^ (s' + e₁) * w ∈ J ^ (N + s' + e₁) * I := by
    have := Submodule.mul_mem_mul (Submodule.pow_mem_pow J hj (s' + e₁)) hw1
    rwa [← mul_assoc, ← pow_add, show s' + e₁ + N = N + s' + e₁ by omega] at this
  have hw3 : j ^ (s' + e₁) * w ∈ N₀ := N₀.smul_mem (⟨j ^ (s' + e₁), pow_mem hjO _⟩ : O) hw
  have hw4 := hs' (N + s' + e₁) (by omega) ⟨hw2, hw3⟩
  rw [show N + s' + e₁ - s' = N + e₁ by omega, pow_add, mul_assoc] at hw4
  have hw5 : j ^ (s' + e₁) * w ∈ J ^ N * (I * I ⊔ Submodule.span O (Set.range x)) :=
    (mul_le_mul' (le_refl (J ^ N)) hN₀e) hw4
  have key : ∀ g ∈ J ^ N * (I * I ⊔ Submodule.span O (Set.range x)),
      g / j ^ (N + (b + (s' + e₁))) ∈ T := by
    intro g hg
    refine Submodule.mul_induction_on (C := fun r => r / j ^ (N + (b + (s' + e₁))) ∈ T) hg
      (fun h hh m hm => ?_) (fun u v hu hv => by simp only [add_div]; exact add_mem hu hv)
    have hm' : m / j ^ (b + (s' + e₁)) ∈ T := by
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Submodule.mem_sup.1 hm
      rw [add_div]
      refine add_mem ?_ ?_
      · refine Submodule.mul_induction_on (C := fun r => r / j ^ (b + (s' + e₁)) ∈ T) hm1
          (fun f1 hf1 f2 hf2 => ?_) (fun u v hu hv => by simp only [add_div]; exact add_mem hu hv)
        obtain ⟨d, hd⟩ : ∃ d, b = s' + e₁ + d := ⟨b - (s' + e₁), by omega⟩
        have hcB : j ^ d * (f2 / j ^ b) ∈ B := B.mul_mem (pow_mem hjB d) (hIB f2 hf2)
        have hcξ : j ^ d * (f2 / j ^ b) ∈ nonUnitsIn ξ :=
          mul_mem_nonUnitsIn (pow_mem (hBξ hjB) d) (div_pow_mem_nonUnitsIn ((hI f2).1 hf2).2 hjξ b)
        have heq : f1 * f2 / j ^ (b + (s' + e₁)) = (⟨_, hcB⟩ : B) • (f1 / j ^ b) := by
          change _ = j ^ d * (f2 / j ^ b) * (f1 / j ^ b)
          rw [hd]; simp only [pow_add]; field_simp
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.smul_mem_smul (mem_maximalIdeal_of_mem_nonUnitsIn hBξ hcξ hcB) (hIP f1 hf1))
      · refine div_mem_of_mem_span hOB _ _ T ?_ m2 hm2
        rintro _ ⟨i, rfl⟩
        obtain ⟨d, hd⟩ : ∃ d, e = s' + e₁ + d := ⟨e - (s' + e₁), by omega⟩
        have e' : x i / j ^ (b + (s' + e₁)) = (⟨j ^ d, pow_mem hjB d⟩ : B) • (x i / j ^ (e + b)) := by
          change _ = j ^ d * _
          rw [hd]; simp only [pow_add]; field_simp
        rw [e']; exact Submodule.mem_sup_left (Q.smul_mem _ (hxQ i))
    have heq : h * m / j ^ (N + (b + (s' + e₁))) =
        (⟨h / j ^ N, hO1B (div_pow_mem_adjoin_of_mem_pow N h hh)⟩ : B) • (m / j ^ (b + (s' + e₁))) := by
      change _ = h / j ^ N * _
      rw [pow_add]; ring
    rw [heq]; exact T.smul_mem _ hm'
  have hk := key _ hw5
  have hsum : ∑ l, α l / j ^ N * (y l / j ^ b) ∈ T := by
    refine sum_mem fun l _ => ?_
    have := Q.smul_mem (⟨α l / j ^ N, hO1B (div_pow_mem_adjoin_of_mem_pow N _ (hα l))⟩ : B) (hyQ l)
    exact Submodule.mem_sup_left this
  have hσ0 : σ ≠ 0 := fun h0 => hσu.2.1 (by rw [h0, zero_div])
  have final : f / j ^ b = (⟨(σ / j ^ N)⁻¹, hσu.2.2⟩ : B) •
      (∑ l, α l / j ^ N * (y l / j ^ b) + j ^ (s' + e₁) * w / j ^ (N + (b + (s' + e₁)))) := by
    change _ = (σ / j ^ N)⁻¹ * _
    have hs1 : ∑ l, α l / j ^ N * (y l / j ^ b) = (∑ l, α l * y l) / (j ^ N * j ^ b) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; field_simp
    rw [hs1, hwdef]
    generalize ∑ l, α l * y l = Sy
    simp only [pow_add]; field_simp; ring
  rw [final]; exact T.smul_mem _ (add_mem hsum hk)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart

end QuotientsModuloMaximalIdeal

section LocalGenerationOnChart

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalGenerationOnChart
universe u

theorem localGenerationOnChart {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : LocalGenerationOnChart k := by
  intro K _ _ O ξ I J N₀ r c e₁ x hON hξ hOξ hI hIleJ hJ hx hN₀ hN₀e
  have hIle : I ≤ 1 := hIleJ.trans hJ
  obtain ⟨s, hs⟩ := exists_pow_mul_inf_le_of_le_one J 1 I hJ (fg_of_le_one 1 le_rfl) hIle
  obtain ⟨s', hs'⟩ := exists_pow_mul_inf_le_of_le_one J I N₀ hJ (fg_of_le_one I hIle) hN₀
  obtain ⟨T0, hT0⟩ := fg_of_le_one I hIle
  refine ⟨s + s' + e₁, fun e he b hb j hj hjξ B hB hBξ hAB => ?_⟩
  have hj0 : j ≠ 0 := hjξ.2.1
  have hjO : j ∈ O := mem_of_mem_one (hJ hj)
  have := isLocalRing_of_isLocalSubalgebra hB
  have hAB1 := hAB.1
  have hO1B : Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) ≤ B :=
    (Algebra.adjoin_mono (Set.subset_union_left.trans Set.subset_union_left)).trans hAB1
  have hOB : O ≤ B := fun z hz => hO1B (Algebra.subset_adjoin (Or.inl hz))
  have hjB : j ∈ B := hOB hjO
  have hIξ : ∀ f ∈ I, f ∈ nonUnitsIn ξ := fun f hf => ((hI f).1 hf).2
  have hxcl : ∀ i, x i / j ^ (e + b) ∈ closureIdeal ξ B := fun i =>
    (mem_closureIdeal_iff hBξ).2 ⟨hAB1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))), div_pow_mem_nonUnitsIn (hIξ _ (hx i)) hjξ _⟩
  have hIB : ∀ f ∈ I, f / j ^ b ∈ B := fun f hf => hAB1 (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hIcl : ∀ f ∈ I, f / j ^ b ∈ closureIdeal ξ B := fun f hf => (mem_closureIdeal_iff hBξ).2 ⟨hIB f hf, div_pow_mem_nonUnitsIn (hIξ f hf) hjξ _⟩
  set P := Submodule.span B (Set.range (fun i => x i / j ^ (e + b)) ∪ (fun f => f / j ^ b) '' (I : Set K))
    with hP
  have hPcl : ∀ z ∈ P, z ∈ closureIdeal ξ B :=
    mem_closureIdeal_of_mem_span hξ hBξ (by rintro _ (⟨i, rfl⟩ | ⟨f, hf, rfl⟩); exacts [hxcl i, hIcl f hf])
  have hxP : ∀ i, x i / j ^ (e + b) ∈ P := fun i => subset_span (Or.inl ⟨i, rfl⟩)
  have hIP : ∀ f ∈ I, f / j ^ b ∈ P := fun f hf => subset_span (Or.inr ⟨f, hf, rfl⟩)
  have hdec := exists_sub_mem_of_mem_adjoin_union hAB1 P (by rintro _ ⟨i, rfl⟩; exact hxP i) (by rintro _ ⟨f, hf, rfl⟩; exact hIP f hf)
  have hone := div_mem_of_mem_adjoin_of_mem_nonUnitsIn hI hJ hj hjξ hs hO1B P (j ^ (b - e)) (fun f hf => by
    rw [div_div, ← pow_add, div_pow_eq_pow_mul_div_pow hj0 (show s + (b - e) + (e - s) = b by omega)]
    exact P.smul_mem (⟨j ^ (e - s), pow_mem hjB _⟩ : B) (hIP f hf))
  have hzero : ∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)), z ∈ nonUnitsIn ξ → z ∈ P := by
    intro z hz hzξ
    have := div_mem_of_mem_adjoin_of_mem_nonUnitsIn hI hJ hj hjξ hs hO1B P 1 (fun f hf => by
      rw [div_one, div_pow_eq_pow_mul_div_pow hj0 (show s + (b - s) = b by omega)]
      exact P.smul_mem (⟨j ^ (b - s), pow_mem hjB _⟩ : B) (hIP f hf)) z hz hzξ
    rwa [div_one] at this
  have hclP : ∀ z ∈ closureIdeal ξ B, z ∈ P := by
    intro z hz
    obtain ⟨hzB, hzξ⟩ := (mem_closureIdeal_iff hBξ).1 hz
    obtain ⟨a, ha, t, ht, htu, rfl⟩ := hAB.2 z hzB
    obtain ⟨n, hn, hnP⟩ := hdec a ha
    have haξ : a ∈ nonUnitsIn ξ := by
      have e : a = t * (a / t) := by field_simp [htu.2.1]
      rw [e]; exact mul_mem_nonUnitsIn (hBξ htu.1) hzξ
    have hnξ : n ∈ nonUnitsIn ξ := by
      have e : n = a + (-1) * (a - n) := by ring
      rw [e]; exact add_mem_nonUnitsIn hξ haξ (mul_mem_nonUnitsIn (neg_mem (one_mem ξ)) ((mem_closureIdeal_iff hBξ).1 (hPcl _ hnP)).2)
    have haP : a ∈ P := by
      have e : a = n + (a - n) := by ring
      rw [e]; exact add_mem (hzero n hn hnξ) hnP
    have e : a / t = (⟨t⁻¹, htu.2.2⟩ : B) • a := by change _ = t⁻¹ * a; rw [div_eq_inv_mul]
    rw [e]; exact P.smul_mem _ haP
  refine ⟨fun z hz hzξ => hPcl _ (hone z hz hzξ), fun z hz => ?_, fun y hy hyf => ?_⟩
  · obtain ⟨a, ha, t, ht, htu, rfl⟩ := hAB.2 z hz
    obtain ⟨n, hn, hnP⟩ := hdec a ha
    obtain ⟨s0, hs0, hs0P⟩ := hdec t ht
    have hU : IsUnitIn B s0 := by
      have := isUnitIn_sub_of_mem_nonUnitsIn hB hBξ htu ((mem_closureIdeal_iff hBξ).1 (hPcl _ hs0P)).2 ((mem_closureIdeal_iff hBξ).1 (hPcl _ hs0P)).1
      rwa [sub_sub_cancel] at this
    refine ⟨n, hn, s0, hs0, hU, hPcl _ ?_⟩
    have hts : (t * s0)⁻¹ ∈ B := (isUnitIn_mul htu hU).2.2
    have e : a / t - n / s0 = (⟨(t * s0)⁻¹, hts⟩ : B) •
        ((⟨s0, hO1B hs0⟩ : B) • (a - n) - (⟨n, hO1B hn⟩ : B) • (t - s0)) := by
      change _ = (t * s0)⁻¹ * (s0 * (a - n) - n * (t - s0))
      field_simp [htu.2.1, hU.2.1]; ring
    rw [e]; exact P.smul_mem _ (sub_mem (P.smul_mem _ hnP) (P.smul_mem _ hs0P))
  · set Q := Submodule.span B (Set.range (fun i => x i / j ^ (e + b)) ∪ Set.range (fun l => y l / j ^ b))
      with hQ
    have hxQ : ∀ i, x i / j ^ (e + b) ∈ Q := fun i => subset_span (Or.inl ⟨i, rfl⟩)
    have hyQ : ∀ l, y l / j ^ b ∈ Q := fun l => subset_span (Or.inr ⟨l, rfl⟩)
    have hgen : P ≤ Q ⊔ IsLocalRing.maximalIdeal B • P := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact Submodule.mem_sup_left (hxQ i)
      · obtain ⟨σ, α, N, hσ, hα, hσu, hw⟩ := hyf f hf
        exact div_pow_mem_sup_maximalIdeal_smul hI hJ hj hjξ hBξ hO1B hs' hN₀e (by omega) (by omega) hy hIB P Q hxQ hyQ hIP f hf σ α
          hσ hα hσu hw
    set P' := Submodule.span B (Set.range (fun i => x i / j ^ (e + b)) ∪ (fun f => f / j ^ b) '' (T0 : Set K))
      with hP'
    have hT0I : (T0 : Set K) ⊆ I := by rw [← hT0]; exact Submodule.subset_span
    have hPP' : P ≤ P' := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact subset_span (Or.inl ⟨i, rfl⟩)
      · rw [← hT0] at hf
        exact div_mem_of_mem_span hOB _ _ P' (fun x hx => subset_span (Or.inr ⟨x, hx, rfl⟩)) f hf
    have hP'P : P' ≤ P := Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hT0I))
    have hP'fg : P'.FG :=
      Submodule.fg_def.2 ⟨_, (Set.finite_range _).union (T0.finite_toSet.image _), rfl⟩
    have hP'Q : P' ≤ Q := Submodule.le_of_le_smul_of_le_jacobson_bot hP'fg
      (IsLocalRing.maximalIdeal_le_jacobson _)
      ((hP'P.trans hgen).trans (sup_le_sup_left (Submodule.smul_mono le_rfl hPP') _))
    apply Set.Subset.antisymm
    · intro z hz; exact hP'Q (hPP' (hclP z hz))
    · intro z hz
      exact mem_closureIdeal_of_mem_span hξ hBξ (by rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩); exacts [hxcl i, hIcl _ (hy l)]) z hz

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end LocalGenerationOnChart
