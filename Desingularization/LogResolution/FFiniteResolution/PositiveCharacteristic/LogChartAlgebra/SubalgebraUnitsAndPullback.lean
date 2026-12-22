module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

@[expose] public section

section StrataFinite

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  simp [LogCharts.laurentMonomial, zpow_add, Finset.prod_mul_distrib]

lemma laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by simp [LogCharts.laurentMonomial]

lemma laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := Units.ne_zero _

lemma isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

lemma isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

lemma spanIn_mono {R : Subalgebra k K} {S S' : Set K} (h : S ⊆ S') : spanIn R S ⊆ spanIn R S' :=
  Submodule.span_mono h

lemma mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x z : K} (hx : x ∈ R) (hz : z ∈ spanIn R S) :
    x * z ∈ spanIn R S := by
  have h3 := Submodule.smul_mem (Submodule.span R S) (⟨x, hx⟩ : R) hz
  rwa [Subalgebra.smul_def] at h3

lemma mem_ideal_span_of_mem_spanIn {A : Subalgebra k K} {S : Set A} {z : A}
    (h : (z : K) ∈ spanIn A ((↑) '' S)) : z ∈ Ideal.span S := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h' : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) := by rw [← e1]; exact h
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp h'
  have : w = z := Subtype.val_injective (by simpa using hwz)
  rw [← this]; exact hw

lemma laurentMonomial_mem_of_isLogChart {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : LogCharts.IsLogChart π A e Q y W a₀) {a : Fin r → ℤ}
    (ha : a ∈ Q) : LogCharts.laurentMonomial e a ∈ A := by
  obtain ⟨-, h, -⟩ := hL.2.2.2.2.1
  exact h (Or.inl (Or.inl ⟨a, ha, rfl⟩))

lemma isUnitIn_or_mem_spanIn_of_mem_closure {R : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Gs : Finset (Fin r → ℤ)}
    (hR : ∀ a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ)), LogCharts.laurentMonomial e a ∈ R) {a : Fin r → ℤ}
    (ha : a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ))) :
    IsUnitIn R (LogCharts.laurentMonomial e a) ∨ LogCharts.laurentMonomial e a ∈ spanIn R {f | ∃ g ∈ Gs, ¬ IsUnitIn R (LogCharts.laurentMonomial e g) ∧ f = LogCharts.laurentMonomial e g} := by
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    by_cases h : IsUnitIn R (LogCharts.laurentMonomial e x)
    · exact Or.inl h
    · exact Or.inr (Submodule.subset_span ⟨x, hx, h, rfl⟩)
  | zero => left; rw [laurentMonomial_zero]; exact isUnitIn_one R
  | add x y hx hy ihx ihy =>
    rw [laurentMonomial_add]
    rcases ihx with h1 | h1
    · rcases ihy with h2 | h2
      · exact Or.inl (isUnitIn_mul h1 h2)
      · exact Or.inr (mul_mem_spanIn (hR x hx) h2)
    · right; rw [mul_comm]; exact mul_mem_spanIn (hR y hy) h1
end
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem setOf_isStratum_finite_of_isLogChart (hB : SubalgebraSpecProperties k) (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k)
    {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : LogCharts.IsLogChart π A e Q y W a₀) :
    {η | η ∈ spec A ∧ IsStratum π η}.Finite := by
  classical
  obtain ⟨Gs, hGs⟩ := AddSubmonoid.isAddFG_iff.mp hL.2.1
  have : IsNoetherianRing A := (hB.chart hL.1).1
  have hmemQ : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ A := fun a ha => laurentMonomial_mem_of_isLogChart hL ha
  have hcl : ∀ {a}, a ∈ Q → a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ)) := by
    intro a ha; rw [hGs]; exact ha
  have hcl' : ∀ {a}, a ∈ AddSubmonoid.closure (Gs : Set (Fin r → ℤ)) → a ∈ Q := by
    intro a ha; rw [← hGs]; exact ha
  let I : Finset (Fin r → ℤ) → Ideal A := fun T => Ideal.span {x : A | ∃ g ∈ T, (x : K) = LogCharts.laurentMonomial e g}
  have hsub : {η | η ∈ spec A ∧ IsStratum π η} ⊆
      ⋃ T ∈ (↑Gs.powerset : Set (Finset (Fin r → ℤ))), (localizationAt A) '' (I T).minimalPrimes := by
    rintro η ⟨hη, hst⟩
    obtain ⟨-, hLoc⟩ := hB.spec_iff.mp hη
    have hAη : A ≤ η := hLoc.1
    obtain ⟨p, hp, hpU, hpη, -⟩ := hB.atPrime hAη hη
    have hPt : IsPoint η := ⟨A, hL.1, hη⟩
    obtain ⟨C, φ, -, hCQ, -, hφU, -⟩ := hCG K π A r c d e Q y W a₀ hL η hη
    let Mset : Set K := {f | ∃ g ∈ Gs, ¬ IsUnitIn η (LogCharts.laurentMonomial e g) ∧ f = LogCharts.laurentMonomial e g}
    have step1 : ∀ m ∈ nonUnitsIn η, m ∈ monomials π η → m ∈ spanIn η Mset := by
      intro m hm hmM
      obtain ⟨b, hb, hbU⟩ := hMonomialDivisorEqUnitMulMonomial K π η hPt C m hmM
      rw [hCQ] at hb
      obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
      have hc0 := laurentMonomial_ne_zero C.e (φ a)
      have ha0 := laurentMonomial_ne_zero e a
      have hu : IsUnitIn η (m / LogCharts.laurentMonomial e a) := by
        have h1 := isUnitIn_div hbU (hφU a)
        have h2 : m / LogCharts.laurentMonomial C.e (φ a) / (LogCharts.laurentMonomial e a / LogCharts.laurentMonomial C.e (φ a)) = m / LogCharts.laurentMonomial e a := by
          field_simp
        rwa [h2] at h1
      have hea : LogCharts.laurentMonomial e a ∈ spanIn η Mset := by
        rcases isUnitIn_or_mem_spanIn_of_mem_closure (R := η) (Gs := Gs) (fun a ha => hAη (hmemQ a (hcl' ha))) (hcl ha) with h | h
        · exfalso; apply hm.2
          have := isUnitIn_mul hu h
          rwa [div_mul_cancel₀ _ ha0] at this
        · exact h
      have hm' : m = (m / LogCharts.laurentMonomial e a) * LogCharts.laurentMonomial e a := (div_mul_cancel₀ _ ha0).symm
      rw [hm']
      exact mul_mem_spanIn hu.1 hea
    have step2 : ∀ x ∈ nonUnitsIn η, ∃ n : ℕ, x ^ n ∈ spanIn η Mset := by
      intro x hx
      obtain ⟨-, n, hn⟩ := hst.2 hx
      refine ⟨n, (Submodule.span_le.mpr ?_) hn⟩
      exact fun m hm => step1 m hm.1 hm.2
    let T := Gs.filter (fun g => ¬ IsUnitIn η (LogCharts.laurentMonomial e g))
    simp only [Set.mem_iUnion, Set.mem_image]
    refine ⟨T, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), p, ?_, hpη.symm⟩
    refine ⟨⟨hp, ?_⟩, fun q hq hqp => ?_⟩
    · rw [Ideal.span_le]
      rintro x ⟨g, hg, hx⟩
      rw [SetLike.mem_coe, hpU, hx]
      exact (Finset.mem_filter.mp hg).2
    · intro x hx
      have hxN : (x : K) ∈ nonUnitsIn η := ⟨hAη x.2, (hpU x).mp hx⟩
      obtain ⟨n, hn⟩ := step2 _ hxN
      obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc hLoc).mp hn
      have hbI : (⟨b, hbA⟩ : A) * x ^ n ∈ I T := by
        apply mem_ideal_span_of_mem_spanIn
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
        refine spanIn_mono ?_ hb
        rintro f ⟨g, hg, hgU, rfl⟩
        exact ⟨⟨LogCharts.laurentMonomial e g, hmemQ g (hcl' (AddSubmonoid.subset_closure hg))⟩,
          ⟨g, Finset.mem_filter.mpr ⟨hg, hgU⟩, rfl⟩, rfl⟩
      have hbq : (⟨b, hbA⟩ : A) ∉ q := fun h => ((hpU _).mp (hqp h)) hbU
      exact hq.1.mem_of_pow_mem n ((hq.1.mem_or_mem (hq.2 hbI)).resolve_left hbq)
  refine (Set.Finite.biUnion (Gs.powerset.finite_toSet) fun T _ =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A (I T)).image _).subset hsub
end
end BoundaryValuations

section
universe u
variable (k : Type u) [Field k]
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

theorem strata_finite (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
      (strata V (pullback X π₀)).Finite := by
  intro K _ _ X π₀ V hGS
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  have key : ∀ R : V, ∃ A : Subalgebra k K, IsAffineChart A ∧ R.1 ∈ spec A ∧ spec A ⊆ V ∧
      {η | η ∈ spec A ∧ IsStratum (pullback X π₀) η}.Finite := by
    rintro ⟨R, hR⟩
    obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
    obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
    obtain ⟨C⟩ := hgood R hR
    obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
    obtain ⟨hAc, hspec⟩ := hB.away_chart hA hsA hsU.2.1
    refine ⟨localizationAway A s, hAc, ?_, ?_, BoundaryValuations.setOf_isStratum_finite_of_isLogChart hB hCG hMonomialDivisorEqUnitMulMonomial hL⟩
    · rw [hspec]; exact ⟨hRA, hsU⟩
    · rw [hspec]; exact fun R' hR' => hAV hR'.1
  choose Af hAf using key
  obtain ⟨s, hs, hcov⟩ := hV.subcover (fun i : V => spec (Af i)) hVv
    (fun i => ⟨fun R hR => (hAf i).2.2.1 hR, fun R hR => ⟨Af i, (hAf i).1, hR, subset_rfl⟩⟩)
  refine (hs.biUnion fun i _ => (hAf i).2.2.2).subset ?_
  rintro η ⟨hηV, hst⟩
  have h1 : η ∈ ⋃ i : V, spec (Af i) := Set.mem_iUnion.mpr ⟨⟨η, hηV⟩, (hAf _).2.1⟩
  rw [hcov] at h1
  simp only [Set.mem_iUnion] at h1 ⊢
  obtain ⟨i, hi, hηi⟩ := h1
  exact ⟨i, hi, hηi, hst⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end StrataFinite

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

lemma isUnitIn_of_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : IsUnitIn R (x * y)) :
    IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact R.mul_mem hy h.2.2

lemma spanIn_mono_subalgebra {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn R T ⊆ spanIn S T := by
  suffices H : ∀ x, x ∈ Submodule.span R T → x ∈ spanIn S T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span S T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S T).add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h r.2) hx

lemma spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · intro x hx
    exact (Submodule.span_le.mpr (spanIn_mono_subalgebra h T)) hx
  · exact spanIn_mono Submodule.subset_span

lemma coe_mem_spanIn_of_mem_span {A : Subalgebra k K} {S : Set A} {z : A} (h : z ∈ Ideal.span S) :
    (z : K) ∈ spanIn A ((↑) '' S) := by
  have e1 : Submodule.span A ((↑) '' S : Set K) = (Submodule.span A S).map (Algebra.linearMap A K) := by
    rw [Submodule.map_span]; congr 1
  have h2 : (z : K) ∈ (Submodule.span A S).map (Algebra.linearMap A K) :=
    Submodule.mem_map.mpr ⟨z, h, by simp⟩
  rw [← e1] at h2
  exact h2

lemma radicalIn_mono_subalgebra {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : radicalIn R T ⊆ radicalIn S T := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_mono_subalgebra h T hn⟩

lemma radicalIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : radicalIn R T ⊆ radicalIn R T' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, spanIn_mono h hn⟩

lemma mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) (z : R) :
    (z : K) ∈ radicalIn R T ↔ z ∈ (Ideal.span {x : R | (x : K) ∈ T}).radical := by
  have hTi : T = (↑) '' {x : R | (x : K) ∈ T} := by
    ext t; constructor
    · intro ht; exact ⟨⟨t, hT ht⟩, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  constructor
  · rintro ⟨-, n, hn⟩
    refine ⟨n, mem_ideal_span_of_mem_spanIn ?_⟩
    rw [← hTi]; simpa using hn
  · rintro ⟨n, hn⟩
    refine ⟨z.2, n, ?_⟩
    have := coe_mem_spanIn_of_mem_span hn
    rw [← hTi] at this; simpa using this

lemma spanIn_radicalIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R (radicalIn R T) ⊆ radicalIn R T := by
  suffices H : ∀ x, x ∈ Submodule.span R (radicalIn R T) → x ∈ radicalIn R T from fun x hx => H x hx
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R T).zero_mem⟩
  | add x y _ _ hx hy =>
    have h1 := (mem_radicalIn_iff hT ⟨x, hx.1⟩).mp hx
    have h2 := (mem_radicalIn_iff hT ⟨y, hy.1⟩).mp hy
    exact (mem_radicalIn_iff hT (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).mpr (Ideal.add_mem _ h1 h2)
  | smul r x _ hx =>
    have h1 := (mem_radicalIn_iff hT ⟨x, hx.1⟩).mp hx
    rw [Subalgebra.smul_def]
    exact (mem_radicalIn_iff hT (r * ⟨x, hx.1⟩)).mpr (Ideal.mul_mem_left _ r h1)

lemma exponent_eq_zero_of_isUnitIn_zpow {R : Subalgebra k K} {g : K} (hg : g ∈ R) (hg0 : g ≠ 0) (hgU : ¬ IsUnitIn R g)
    {n : ℤ} (h : IsUnitIn R (g ^ n)) : n = 0 := by
  rcases n with n | n
  · rcases n with _ | n
    · rfl
    · exfalso; apply hgU
      have e : g ^ (Int.ofNat (n + 1)) = g * g ^ n := by
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, mul_comm]
      rw [e] at h
      exact isUnitIn_of_mul_left hg (R.pow_mem hg n) h
  · exfalso; apply hgU
    have e : g ^ (Int.negSucc n) = (g * g ^ n)⁻¹ := by
      rw [zpow_negSucc, pow_succ, mul_comm]
    rw [e] at h
    have h2 := isUnitIn_inv h
    rw [inv_inv] at h2
    exact isUnitIn_of_mul_left hg (R.pow_mem hg n) h2
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

lemma laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : LogCharts.laurentMonomial e (n • a) = LogCharts.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

lemma isUnitIn_div_of_isUnitIn_div_of_isUnitIn_div {R : Subalgebra k K} {y c e : K} (hc : c ≠ 0) (he : e ≠ 0) (h1 : IsUnitIn R (y / c))
    (h2 : IsUnitIn R (e / c)) : IsUnitIn R (y / e) := by
  have h3 := isUnitIn_div h1 h2
  have e3 : y / c / (e / c) = y / e := by field_simp
  rwa [e3] at h3

lemma isUnitIn_of_isUnitIn_div_of_isUnitIn {R : Subalgebra k K} {y e : K} (he : e ≠ 0) (h1 : IsUnitIn R (y / e)) (h2 : IsUnitIn R e) :
    IsUnitIn R y := by
  have h3 := isUnitIn_mul h1 h2
  rwa [div_mul_cancel₀ _ he] at h3

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V : BirationalSpace k K} (hVv : IsNormalSeparatedVariety V) {R : Subalgebra k K}
    (hR : R ∈ V) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hVv hR
  exact (hB.spec_iff.mp hRA).1

lemma pullback_eq_spanIn_pullback_of_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K}
    (hX : IsNormalSeparatedVariety X) (hπ₀ : IsCoherentIdeal X π₀) (hVv : IsNormalSeparatedVariety V) (hOv : LiesOver V X)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) :
    pullback X π₀ η = spanIn η (pullback X π₀ R) := by
  obtain ⟨R₀, hR₀X, hRR₀⟩ := hOv R hR
  obtain ⟨B, -, hR₀B, hBX⟩ := hV.pt hX hR₀X
  have hLR := isLocalSubalgebra_of_mem hB hV hVv hR
  have hLη := isLocalSubalgebra_of_mem hB hV hVv hη
  have hBR₀ : B ≤ R₀ := (hB.spec_iff.mp hR₀B).2.1
  have hBη : B ≤ η := fun x hx => hRη (hRR₀.1 (hBR₀ hx))
  obtain ⟨R₂, ⟨hR₂B, hηR₂⟩, -⟩ := hB.centre hLη hBη
  have hBR₂ : B ≤ R₂ := (hB.spec_iff.mp hR₂B).2.1
  have hR₀R₂ : R₀ ≤ R₂ := by
    intro z hz
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.mp hR₀B).2.2 z hz
    have hbU2 : IsUnitIn R₂ b := by
      by_contra hn
      have h1 : b ∈ nonUnitsIn η := hηR₂.2 ⟨hBR₂ hb, hn⟩
      exact h1.2 (isUnitIn_of_le hRη (isUnitIn_of_le hRR₀.1 hbU))
    rw [div_eq_mul_inv]
    exact R₂.mul_mem (hBR₂ ha) hbU2.2.2
  have e1 := hI.pull_at (J := π₀) hX (hBX hR₂B) hLη hηR₂
  have e2 := hI.pull_at (J := π₀) hX hR₀X hLR hRR₀
  have e3 := hI.gen hX hπ₀ hR₀X (hBX hR₂B) hR₀R₂
  rw [e1, e2, e3, spanIn_spanIn_of_le hηR₂.1, spanIn_spanIn_of_le hRη]

lemma mem_monomials_pullback_of_le (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K}
    (hX : IsNormalSeparatedVariety X) (hπ₀ : IsCoherentIdeal X π₀) (hVv : IsNormalSeparatedVariety V) (hOv : LiesOver V X)
    {R η : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hRη : R ≤ η) {m : K}
    (hm : m ∈ monomials (pullback X π₀) R) : m ∈ monomials (pullback X π₀) η := by
  refine ⟨hRη hm.1, hm.2.1, ?_⟩
  rw [pullback_eq_spanIn_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hη hRη]
  have hmη : ({m} : Set K) ⊆ η := by
    intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hRη hm.1
  intro f hf
  exact spanIn_radicalIn_subset hmη (spanIn_mono (fun g hg => radicalIn_mono_subalgebra hRη _ (hm.2.2 hg)) hf)

lemma ord_eq_zero_of_isUnitIn {π : IdealSheaf k K} {ξ : Subalgebra k K} {x : K} (hx : IsUnitIn ξ x) : ord π ξ x = 0 := by
  unfold ord
  split_ifs with h
  · obtain ⟨g, hg, hgU, -, hxg⟩ := h.choose_spec
    have hg0 : g ^ h.choose ≠ 0 := zpow_ne_zero _ hg.2.1
    have h1 := isUnitIn_div hx hxg
    have e1 : x / (x / g ^ h.choose) = g ^ h.choose := by field_simp [hx.2.1]
    rw [e1] at h1
    exact exponent_eq_zero_of_isUnitIn_zpow hg.1 hg.2.1 hgU h1
  · rfl

lemma isUnitIn_of_ord_eq_zero {π : IdealSheaf k K} {ξ : Subalgebra k K} (hξ : IsBoundaryComponent π ξ) {x : K} (hx : x ∈ monomials π ξ)
    (h0 : ord π ξ x = 0) : IsUnitIn ξ x := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  obtain ⟨n, hn⟩ := hall x hx
  have h : ∃ n : ℤ, ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg, hgU, hall, by rw [zpow_natCast]; exact hn⟩
  unfold ord at h0
  rw [dif_pos h] at h0
  obtain ⟨g', -, -, -, hxg⟩ := h.choose_spec
  rw [h0, zpow_zero, div_one] at hxg
  exact hxg
end
end BoundaryValuations
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
