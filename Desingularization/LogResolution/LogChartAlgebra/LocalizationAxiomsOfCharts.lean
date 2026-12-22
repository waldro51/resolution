module

public import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
public import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
public import Desingularization.LogResolution.LocalPrincipalization.NormalizedBlowupOfVariety
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

section AffineChartBasics

section AwaySubrings

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_of_mem {A : Subalgebra k K} {N : Submodule A K} {c y : K} (hc : c ∈ A) (hy : y ∈ N) : c * y ∈ N :=
  N.smul_mem (⟨c, hc⟩ : A) hy

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)

theorem away_le {A C : Subalgebra k K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h (Set.singleton_subset_iff.2 hf))

theorem mem_away_iff {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff.1 hx]
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact one_mem _⟩
    | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (mul_mem (pow_mem hf _) hn) (mul_mem (pow_mem hf _) hm)
    | mul x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [e]
      exact mul_mem hn hm
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact mul_mem (pow_mem (inv_mem_away A f) _) (le_away A f hn)

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn S T := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem_of_mem (h r.2) a

theorem mem_spanIn_away_iff {A : Subalgebra k K} {S : Set K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ Desingularization.LogRegularModels.spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.LogRegularModels.spanIn A S := by
  constructor
  · intro hx
    unfold Desingularization.LogRegularModels.spanIn at *
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using subset_span hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have e : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [e]
      exact add_mem (mul_mem_of_mem (pow_mem hf _) hn) (mul_mem_of_mem (pow_mem hf _) hm)
    | smul r x _ a =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 r.2
      refine ⟨l + n, ?_⟩
      show f ^ (l + n) * ((r : K) * x) ∈ _
      have e : f ^ (l + n) * ((r : K) * x) = (f ^ l * r) * (f ^ n * x) := by ring
      rw [e]
      exact mul_mem_of_mem hl hn
  · rintro ⟨n, hn⟩
    have e : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [e]
    exact mul_mem_of_mem (pow_mem (inv_mem_away A f) _) (spanIn_mono (le_away A f) S hn)

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨c, s, hs, e⟩ := (mem_localizationAt hp).1 hi
  apply hs
  have h1 : (c : K) = (a : K)⁻¹ * s := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have h2 : s = a * c := Subtype.ext (by
    show (s : K) = a * c
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
  rw [h2]
  exact p.mul_mem_right _ ha

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (a : K) ↔ a ∉ p :=
  ⟨fun h ha => not_isUnitIn_localizationAt_of_mem hp ha h, fun h => isUnitIn_localizationAt h⟩

theorem exists_isUnitIn_subset_away {A R : Subalgebra k K} {T : Set K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hT : T.Finite) (hTR : T ⊆ R) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ T ⊆ away A f := by
  obtain ⟨p, hp, rfl⟩ := hR
  classical
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  clear hT
  have key : ∃ f : A, f ∉ p ∧ ∀ t ∈ (F : Set K), (f : K) * t ∈ A := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
    | insert a F ha ih =>
      obtain ⟨f, hf, hF⟩ := ih (fun x hx => hTR (by simp [hx]))
      obtain ⟨b, s, hs, e⟩ :=
        (mem_localizationAt hp).1 (hTR (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
      refine ⟨f * s, fun h => (hp.mem_or_mem h).elim hf hs, ?_⟩
      intro t ht
      rw [Finset.coe_insert] at ht
      rcases ht with rfl | ht
      · have e2 : ((f * s : A) : K) * t = f * b := by
          rw [e]; push_cast; field_simp [coe_ne_zero_of_not_mem hs]
        rw [e2]
        exact mul_mem f.2 b.2
      · have e2 : ((f * s : A) : K) * t = s * (f * t) := by push_cast; ring
        rw [e2]
        exact mul_mem s.2 (hF t ht)
  obtain ⟨f, hf, hF⟩ := key
  exact ⟨f, f.2, isUnitIn_localizationAt hf,
    fun t ht => (mem_away_iff f.2 (coe_ne_zero_of_not_mem hf)).2 ⟨1, by rw [pow_one]; exact hF t ht⟩⟩

end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end AwaySubrings

section AwayIntegrality

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule Polynomial

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_finite_subset_spanIn_eq {A : Subalgebra k K} {S : Set K} (hA : IsNoetherianRing A) (hS : S ⊆ A) :
    ∃ T ⊆ S, T.Finite ∧ Desingularization.LogRegularModels.spanIn A T = Desingularization.LogRegularModels.spanIn A S := by
  let φ := Algebra.linearMap A K
  have hfg : (span A S).FG := by
    have hI : (Submodule.comap φ (span A S)).FG := IsNoetherian.noetherian _
    have hmc : Submodule.map φ (Submodule.comap φ (span A S)) = span A S := by
      rw [Submodule.map_comap_eq, inf_eq_right, span_le]
      intro x hx
      exact ⟨⟨x, hS hx⟩, rfl⟩
    rw [← hmc]
    exact hI.map φ
  obtain ⟨s', hs', he⟩ := (fg_span_iff_fg_span_finset_subset S).1 hfg
  exact ⟨s', hs', s'.finite_toSet, by unfold Desingularization.LogRegularModels.spanIn; rw [he]⟩

theorem mem_range_algebraMap {A : Subalgebra k K} {y : K} (h : y ∈ A) :
    y ∈ Set.range (algebraMap A K) := ⟨⟨y, h⟩, rfl⟩

theorem exists_pow_mul_isIntegral_of_isIntegral_away {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0)
    (hx : IsIntegral (away A f) x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, f ^ n * (p.coeff i : K) ∈ A :=
    fun i => (mem_away_iff hf h0).1 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  let N := (Finset.range (d + 1)).sup n
  let P : K[X] := p.map (algebraMap (away A f) K)
  have hPd : P.natDegree = d := hp.natDegree_map _
  let q : K[X] := P.scaleRoots (f ^ N)
  refine ⟨N, ?_⟩
  have hqm : q.Monic := (monic_scaleRoots_iff _).2 (hp.map _)
  have hql : q ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hPd, Polynomial.coeff_map]
    apply mem_range_algebraMap
    rcases lt_trichotomy i d with hi | rfl | hi
    · have hni : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_range.2 (by omega))
      have e : (algebraMap (away A f) K (p.coeff i)) * (f ^ N) ^ (d - i) =
          (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * (f ^ n i * (p.coeff i : K))) := by
        have h3 : (f ^ N) ^ (d - i) = (f ^ N) ^ (d - i - 1) * (f ^ (N - n i) * f ^ n i) := by
          rw [← pow_add, Nat.sub_add_cancel hni, ← pow_succ,
            Nat.sub_add_cancel (by omega : 1 ≤ d - i)]
        rw [h3]
        show (p.coeff i : K) * _ = _
        ring
      rw [e]
      exact mul_mem (pow_mem (pow_mem hf _) _) (mul_mem (pow_mem hf _) (hn i))
    · rw [Nat.sub_self, pow_zero, mul_one]
      have h1 : p.coeff p.natDegree = 1 := hp
      rw [h1, map_one]
      exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
      exact zero_mem _
  obtain ⟨q', hq', -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic hql hqm
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq']
  exact scaleRoots_eval₂_eq_zero (p := P) (RingHom.id K) (r := x) (s := f ^ N)
    (by rw [eval₂_id, Polynomial.eval_map]; exact hpx)

end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end AwayIntegrality

section AwaySpectrum

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem inv_eq_pow_mul_inv_pow_mul {f b : K} (h0 : f ≠ 0) (n : ℕ) : b⁻¹ = f ^ n * (f ^ n * b)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem mem_spec_and_isUnitIn_of_mem_spec_away {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ Desingularization.LogRegularModels.spec (away A f)) : R ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.LogRegularModels.IsUnitIn R f := by
  obtain ⟨P, hP, rfl⟩ := hR
  let ι := Subalgebra.inclusion (le_away A f)
  let fa : away A f := ⟨f, le_away A f hf⟩
  have hfa : fa ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : fa * ⟨f⁻¹, inv_mem_away A f⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [← this]; exact P.mul_mem_right _ h
  have hp : (P.comap ι).IsPrime := Ideal.comap_isPrime ι P
  have hfp : (⟨f, hf⟩ : A) ∉ P.comap ι := fun h => hfa (Ideal.mem_comap.1 h)
  refine ⟨⟨P.comap ι, hp, le_antisymm ?_ ?_⟩, isUnitIn_localizationAt hfa⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact away_le (le_localizationAt A _) (isUnitIn_localizationAt hfp).2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := (mem_away_iff hf h0).1 b.2
      have ha : (⟨_, hn⟩ : A) ∉ P.comap ι := by
        intro h
        rw [Ideal.mem_comap] at h
        have e : ι ⟨_, hn⟩ = fa ^ n * b := Subtype.ext (by simp [ι, fa])
        rw [e] at h
        rcases hP.mem_or_mem h with h | h
        · exact hfa (hP.mem_of_pow_mem _ h)
        · exact hb h
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 n]
      exact mul_mem (le_localizationAt A _ (pow_mem hf n)) (isUnitIn_localizationAt ha).2.2
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_away A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨ι b, fun h => hb (Ideal.mem_comap.2 h), rfl⟩)

theorem mem_spec_away_of_isUnitIn {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ Desingularization.LogRegularModels.spec A) (hu : Desingularization.LogRegularModels.IsUnitIn R f) : R ∈ Desingularization.LogRegularModels.spec (away A f) := by
  obtain ⟨p, hp, rfl⟩ := hR
  let fA : A := ⟨f, hf⟩
  have hfp : fA ∉ p := fun h => not_isUnitIn_localizationAt_of_mem hp h hu
  have hfn : ∀ n : ℕ, fA ^ n ∉ p := fun n h => hfp (hp.mem_of_pow_mem _ h)
  let P : Ideal (away A f) :=
    { carrier := {y | ∃ n : ℕ, ∃ a ∈ p, f ^ n * (y : K) = (a : K)}
      add_mem' := by
        rintro y z ⟨n, a, ha, e⟩ ⟨m, b, hb, e'⟩
        refine ⟨n + m, fA ^ m * a + fA ^ n * b, add_mem (p.mul_mem_left _ ha) (p.mul_mem_left _ hb), ?_⟩
        show f ^ (n + m) * ((y : K) + z) = f ^ m * (a : K) + f ^ n * (b : K)
        rw [← e, ← e']; ring
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      smul_mem' := by
        rintro c y ⟨n, a, ha, e⟩
        obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 c.2
        refine ⟨l + n, ⟨_, hl⟩ * a, p.mul_mem_left _ ha, ?_⟩
        show f ^ (l + n) * ((c : K) * y) = (f ^ l * c) * (a : K)
        rw [← e]; ring }
  have key : ∀ (y : away A f) (l : ℕ) (hl : f ^ l * (y : K) ∈ A), y ∈ P → (⟨_, hl⟩ : A) ∈ p := by
    rintro y l hl ⟨n, a, ha, e⟩
    have : fA ^ n * ⟨_, hl⟩ = fA ^ l * a := Subtype.ext (by
      show f ^ n * (f ^ l * (y : K)) = f ^ l * (a : K)
      rw [← e]; ring)
    have h2 : fA ^ n * ⟨_, hl⟩ ∈ p := by rw [this]; exact p.mul_mem_left _ ha
    exact (hp.mem_or_mem h2).resolve_left (hfn n)
  have hP : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have := key 1 0 (by simp [one_mem]) h
      apply hfn 0; convert this using 1; exact Subtype.ext (by simp)
    · intro y z hyz
      obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 y.2
      obtain ⟨m, hm⟩ := (mem_away_iff hf h0).1 z.2
      have hmem : f ^ (l + m) * ((y * z : away A f) : K) ∈ A := by
        have : f ^ (l + m) * ((y : K) * z) = (f ^ l * y) * (f ^ m * z) := by ring
        show f ^ (l + m) * ((y : K) * z) ∈ A
        rw [this]; exact mul_mem hl hm
      have hyz' := key (y * z) (l + m) hmem hyz
      have e : (⟨_, hmem⟩ : A) = ⟨_, hl⟩ * ⟨_, hm⟩ := Subtype.ext (by
        show f ^ (l + m) * ((y : K) * z) = (f ^ l * y) * (f ^ m * z); ring)
      rw [e] at hyz'
      rcases hp.mem_or_mem hyz' with h | h
      · exact Or.inl ⟨l, _, h, rfl⟩
      · exact Or.inr ⟨m, _, h, rfl⟩
  refine ⟨P, hP, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact fun x hx => le_localizationAt _ P (le_away A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨⟨b, le_away A f b.2⟩, ?_, rfl⟩)
      rintro ⟨n, a, ha, e⟩
      have : fA ^ n * b = a := Subtype.ext (by simpa [fA] using e)
      rw [← this] at ha
      exact (hp.mem_or_mem ha).elim (hfn n) hb
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact away_le (le_localizationAt A _) hu.2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨l, hl⟩ := (mem_away_iff hf h0).1 b.2
      have ha : (⟨_, hl⟩ : A) ∉ p := fun h => hb ⟨l, _, h, rfl⟩
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 l]
      exact mul_mem (le_localizationAt A _ (pow_mem hf l)) (isUnitIn_localizationAt ha).2.2

theorem isAffineChart_away_and_spec_away {A : Subalgebra k K} {f : K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hf : f ∈ A) (h0 : f ≠ 0) :
    Desingularization.LogRegularModels.IsAffineChart (away A f) ∧ Desingularization.LogRegularModels.spec (away A f) = {R ∈ Desingularization.LogRegularModels.spec A | IsUnitIn R f} := by
  classical
  obtain ⟨⟨t, ht⟩, hfr, hn⟩ := hA
  refine ⟨⟨⟨insert f⁻¹ t, ?_⟩, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rw [Finset.coe_insert]
      refine Algebra.adjoin_le (Set.insert_subset (inv_mem_away A f) fun x hx => le_away A f ?_)
      rw [← ht]; exact Algebra.subset_adjoin hx
    · apply away_le
      · rw [← ht]; exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      · exact Algebra.subset_adjoin (by simp)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    exact ⟨a, le_away A f ha, b, le_away A f hb, hb0, e⟩
  · intro x hx
    obtain ⟨N, hN⟩ := exists_pow_mul_isIntegral_of_isIntegral_away hf h0 hx
    exact (mem_away_iff hf h0).2 ⟨N, hn _ hN⟩
  · ext R
    exact ⟨mem_spec_and_isUnitIn_of_mem_spec_away hf h0, fun h => mem_spec_away_of_isUnitIn hf h0 h.1 h.2⟩
end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end AwaySpectrum

section AwayCovers

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem exists_isUnitIn_le_away_of_fg {A B R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hB : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ B ≤ away A f := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨f, hf, hu, ht⟩ := exists_isUnitIn_subset_away hR t.finite_toSet (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hu, Algebra.adjoin_le ht⟩

theorem exists_away_eq_away {A B R : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hB : Desingularization.LogRegularModels.IsAffineChart B) (hRA : R ∈ Desingularization.LogRegularModels.spec A)
    (hRB : R ∈ Desingularization.LogRegularModels.spec B) : ∃ f ∈ A, ∃ g ∈ B, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g := by
  obtain ⟨f1, hf1, hu1, hB1⟩ := exists_isUnitIn_le_away_of_fg hRA hB.1 (le_of_mem_spec hRB)
  obtain ⟨g1, hg1, hv1, hA1⟩ := exists_isUnitIn_le_away_of_fg hRB hA.1 (le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (mem_away_iff hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (mem_away_iff hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : Desingularization.LogRegularModels.IsUnitIn R g := hgd ▸ isUnitIn_mul hv1 (isUnitIn_mul (isUnitIn_pow hv1 m) hu1)
  have hfU : Desingularization.LogRegularModels.IsUnitIn R f := hfd ▸ isUnitIn_mul hu1 (isUnitIn_mul (isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  refine ⟨f, hf, g, hg, hfU, hgU, le_antisymm ?_ ?_⟩
  · have hf1i : f1⁻¹ ∈ away B g := by
      have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
      rw [this]; exact mul_mem (le_away B g (pow_mem hg1 _)) (inv_mem_away B g)
    have hg1i : g1⁻¹ ∈ away B g := by
      have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
      rw [this]; exact mul_mem (le_away B g hm) (inv_mem_away B g)
    have hAg : A ≤ away B g := hA1.trans (away_le (le_away B g) hg1i)
    apply away_le hAg
    have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
    rw [this]; exact mul_mem (pow_mem hf1i _) (inv_mem_away B g)
  · have hf1i : f1⁻¹ ∈ away A f := by
      have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
      rw [this]; exact mul_mem (le_away A f hn) (inv_mem_away A f)
    have hBf : B ≤ away A f := hB1.trans (away_le (le_away A f) hf1i)
    apply away_le hBf
    have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
    rw [this]; exact mul_mem (le_away A f (pow_mem hf1 _)) (inv_mem_away A f)

theorem exists_finite_subcover_isUnitIn {A : Subalgebra k K} {T : Set K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, (∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f) → ∃ f ∈ T', Desingularization.LogRegularModels.IsUnitIn R f := by
  have hN : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  obtain ⟨T', hT', hfin, he⟩ := exists_finite_subset_spanIn_eq hN hT
  refine ⟨T', hT', hfin, ?_⟩
  rintro R ⟨p, hp, rfl⟩ ⟨f, hf, hu⟩
  by_contra hcon
  push Not at hcon
  have hsub : ∀ x ∈ Desingularization.LogRegularModels.spanIn A T', ∃ a ∈ p, x = (a : K) := by
    intro x hx
    unfold Desingularization.LogRegularModels.spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine ⟨⟨x, hT (hT' hx)⟩, ?_, rfl⟩
      by_contra h
      exact hcon x hx (isUnitIn_localizationAt h)
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add x y _ _ a b =>
      obtain ⟨a, ha, rfl⟩ := a
      obtain ⟨b, hb, rfl⟩ := b
      exact ⟨a + b, add_mem ha hb, rfl⟩
    | smul r x _ a =>
      obtain ⟨a, ha, rfl⟩ := a
      exact ⟨r * a, p.mul_mem_left _ ha, rfl⟩
  have hfs : f ∈ Desingularization.LogRegularModels.spanIn A T' := by rw [he]; exact subset_span hf
  obtain ⟨a, ha, rfl⟩ := hsub f hfs
  exact not_isUnitIn_localizationAt_of_mem hp ha hu
end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end AwayCovers

section LocalSubringMaximalIdeal

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one e, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem inv_mem_of_isUnit {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have e : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := by exact_mod_cast congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right e]; exact ((u⁻¹ : Sˣ) : S).2

theorem isLocalRing_of_isLocalSubring {R : Subalgebra k K} (h : IsLocalSubring R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_coe_iff a).1 h)
    · exact Or.inr ((isUnitIn_coe_iff (1 - a)).1 (by push_cast; exact h))

def mulMaximalIdeal (R : Subalgebra k K) [IsLocalRing R] (g : K) : Submodule R K where
  carrier := {z | ∃ r : R, r ∈ IsLocalRing.maximalIdeal R ∧ z = g * r}
  add_mem' := by
    rintro _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    exact ⟨r + s, add_mem hr hs, by push_cast; ring⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩
    exact ⟨c * r, Ideal.mul_mem_left _ c hr, by
      show (c : K) * (g * r) = g * ((c * r : R) : K); push_cast; ring⟩

theorem not_mem_mulMaximalIdeal {R : Subalgebra k K} [IsLocalRing R] {g : K} (h0 : g ≠ 0) : g ∉ mulMaximalIdeal R g := by
  rintro ⟨r, hr, e⟩
  have : r = 1 := Subtype.ext (mul_left_cancel₀ h0 (e.symm.trans (mul_one g).symm))
  rw [this] at hr
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hr)

theorem isUnit_of_not_mem_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] {a : R} (ha : a ∉ IsLocalRing.maximalIdeal R) :
    IsUnit a := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ha; exact ha

theorem exists_generator_mem_of_spanIn_eq_singleton {R : Subalgebra k K} {T : Set K} {g : K} (hR : IsLocalSubring R) (h0 : g ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {g}) : ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {t} := by
  have := isLocalRing_of_isLocalSubring hR
  have h' : span R T = span R {g} := SetLike.coe_injective h
  by_contra hcon
  push Not at hcon
  apply not_mem_mulMaximalIdeal (R := R) h0
  have hle : span R T ≤ mulMaximalIdeal R g := by
    rw [span_le]
    intro t ht
    have : t ∈ span R {g} := by rw [← h']; exact subset_span ht
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 this
    by_cases ha : a ∈ IsLocalRing.maximalIdeal R
    · exact ⟨a, ha, by show (a : K) * g = g * a; ring⟩
    · have hu := isUnit_of_not_mem_maximalIdeal ha
      exfalso
      have hne : a • g ≠ 0 := by
        show (a : K) * g ≠ 0
        exact mul_ne_zero ((isUnitIn_coe_iff a).2 hu).2.1 h0
      exact hcon _ ht hne (by unfold Desingularization.LogRegularModels.spanIn; rw [h', span_singleton_smul_eq hu])
  apply hle
  rw [h']; exact mem_span_singleton_self g

theorem exists_eq_span_singleton_of_mul_eq_span_singleton {R : Subalgebra k K} {I J : Submodule R K} {g : K} (hR : IsLocalSubring R) (h0 : g ≠ 0)
    (h : I * J = span R {g}) : ∃ a, a ≠ 0 ∧ I = span R {a} := by
  have := isLocalRing_of_isLocalSubring hR
  have hex : ∃ x ∈ I, ∃ y ∈ J, x * y ∉ mulMaximalIdeal R g := by
    by_contra hc
    push Not at hc
    have hle : I * J ≤ mulMaximalIdeal R g := Submodule.mul_le.2 hc
    apply not_mem_mulMaximalIdeal (R := R) h0
    apply hle; rw [h]; exact mem_span_singleton_self g
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  have hm : x * y ∈ span R {g} := by rw [← h]; exact Submodule.mul_mem_mul hx hy
  obtain ⟨r, hr⟩ := mem_span_singleton.1 hm
  have hr' : (r : K) * g = x * y := hr
  have hru : IsUnit r := by
    by_contra hn
    exact hxy ⟨r, by rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hn, by rw [← hr']; ring⟩
  have hrU := (isUnitIn_coe_iff r).2 hru
  have hr0 := hrU.2.1
  have hxy0 : x * y ≠ 0 := by rw [← hr']; exact mul_ne_zero hr0 h0
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
  refine ⟨x, hx0, le_antisymm ?_ ?_⟩
  · intro z hz
    have hzm : z * y ∈ span R {g} := by rw [← h]; exact Submodule.mul_mem_mul hz hy
    obtain ⟨s, hs⟩ := mem_span_singleton.1 hzm
    have hs' : (s : K) * g = z * y := hs
    rw [mem_span_singleton]
    refine ⟨s * ⟨_, hrU.2.2⟩, ?_⟩
    show ((s * ⟨_, hrU.2.2⟩ : R) : K) * x = z
    have hz' : z = s * g / y := by rw [hs', mul_div_cancel_right₀ _ hy0]
    have hx' : x = r * g / y := by rw [hr', mul_div_cancel_right₀ _ hy0]
    push_cast
    rw [hz', hx']; field_simp
  · rw [span_le]; exact Set.singleton_subset_iff.2 hx
end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end LocalSubringMaximalIdeal

section ValuationSubalgebras

namespace Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubring_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsLocalSubring O := by
  intro x hx
  by_cases h1 : x = 0
  · right; subst h1; rw [sub_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  by_cases h2 : x = 1
  · left; subst h2; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have h2' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
  by_contra hc
  push Not at hc
  obtain ⟨hx1, hx2⟩ := hc
  have ix : x⁻¹ ∉ O := fun h => hx1 ⟨hx, h1, h⟩
  have i1x : (1 - x)⁻¹ ∉ O := fun h => hx2 ⟨sub_mem (one_mem _) hx, h2', h⟩
  rcases hO (x / (1 - x)) with h | h
  · apply i1x
    have e : (1 - x)⁻¹ = 1 + x / (1 - x) := by
      rw [one_add_div h2', show 1 - x + x = 1 by ring, one_div]
    rw [e]; exact add_mem (one_mem _) h
  · apply ix
    rw [inv_div] at h
    have e : x⁻¹ = 1 + (1 - x) / x := by
      rw [one_add_div h1, show x + (1 - x) = 1 by ring, one_div]
    rw [e]; exact add_mem (one_mem _) h

theorem isNormal_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : IsNormal O := by
  intro x hx
  let V : ValuationSubring K := { O.toSubring with mem_or_inv_mem' := hO }
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hx

theorem exists_spanIn_eq_singleton_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) (T : Set K) (hT : T.Finite) (hne : T.Nonempty) :
    ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g} := by
  classical
  have key : ∀ F : Finset K, F.Nonempty → ∃ g ∈ F, ∀ t ∈ F, t ∈ span O {g} := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | insert a F ha ih =>
      intro _
      rcases F.eq_empty_or_nonempty with hF | hF
      · subst hF
        exact ⟨a, by simp, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | h
          · exact mem_span_singleton_self _
          · exact absurd h (Finset.notMem_empty _)⟩
      obtain ⟨g, hg, hgF⟩ := ih hF
      have choose_a : g ∈ span O {a} → ∃ g' ∈ insert a F, ∀ t ∈ insert a F, t ∈ span O {g'} :=
        fun hga =>
        ⟨a, Finset.mem_insert_self _ _, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact mem_span_singleton_self _
          · exact (span_singleton_le_iff_mem g _).2 hga (hgF t ht)⟩
      have choose_g : a ∈ span O {g} → ∃ g' ∈ insert a F, ∀ t ∈ insert a F, t ∈ span O {g'} :=
        fun hag =>
        ⟨g, Finset.mem_insert_of_mem hg, fun t ht => by
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact hag
          · exact hgF t ht⟩
      by_cases ha0 : a = 0
      · exact choose_g (by rw [ha0]; exact zero_mem _)
      by_cases hg0 : g = 0
      · exact choose_a (by rw [hg0]; exact zero_mem _)
      rcases hO (a / g) with h | h
      · exact choose_g (mem_span_singleton.2 ⟨⟨_, h⟩, div_mul_cancel₀ a hg0⟩)
      · rw [inv_div] at h
        exact choose_a (mem_span_singleton.2 ⟨⟨_, h⟩, div_mul_cancel₀ g ha0⟩)
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  obtain ⟨g, hg, hgF⟩ := key F (by simpa using hne)
  refine ⟨g, hg, ?_⟩
  unfold Desingularization.LogRegularModels.spanIn; congr 1
  apply le_antisymm
  · rw [span_le]; exact hgF
  · rw [span_le, Set.singleton_subset_iff]; exact subset_span hg

theorem exists_isValuationSubalgebra_dominates {R : Subalgebra k K} (hR : IsLocalSubring R) : ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R := by
  have := isLocalRing_of_isLocalSubring hR
  let L : LocalSubring K := ⟨R.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun r => hle (R.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ⟨fun x hx => hle hx, ?_⟩⟩
  rintro x ⟨hxR, hxu⟩
  refine ⟨hle hxR, fun hu => hxu ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨x, hxR⟩) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
  exact ⟨hxR, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩

theorem isIntegral_iff_forall_isValuationSubalgebra {A : Subalgebra k K} {x : K} :
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O := by
  constructor
  · intro hx O hO hAO
    letI : Algebra A O := (Subalgebra.inclusion hAO).toRingHom.toAlgebra
    have : IsScalarTower A O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact isNormal_of_isValuationSubalgebra hO x hx.tower_top
  · intro h
    by_contra hx
    have hx' : x ∉ (integralClosure (Subring.closure (A : Set K)) K).toSubring := by
      intro hm
      apply hx
      have hc : Subring.closure (A : Set K) = A.toSubring := Subring.closure_eq A.toSubring
      have h2 : IsIntegral (Subring.closure (A : Set K)) x := hm
      rw [hc] at h2
      exact h2
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hx'
    push Not at hx'
    obtain ⟨⟨V, hV⟩, hxV⟩ := hx'
    let O : Subalgebra k K :=
      { V.toSubring with algebraMap_mem' := fun r => hV (A.algebraMap_mem r) }
    exact hxV (h O (fun y => V.mem_or_inv_mem y) hV)
end Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization

end ValuationSubalgebras

section AffineChartBasics

namespace Desingularization.LogResolution.BirationalAlgebra.LocalSubrings
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

theorem exists_finite_subset_spanIn_eq : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}, IsNoetherianRing A →
    S ⊆ A → ∃ T ⊆ S, T.Finite ∧ Desingularization.LogRegularModels.spanIn A T = Desingularization.LogRegularModels.spanIn A S :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_finite_subset_spanIn_eq h1 h2
theorem exists_isValuationSubalgebra_dominates : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K}, IsLocalSubring R → ∃ O, IsValuationSubalgebra O ∧ Desingularization.LogRegularModels.Dominates O R :=
  fun h => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_isValuationSubalgebra_dominates h
theorem isLocalSubring_isNormal_of_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {O : Subalgebra k K}, IsValuationSubalgebra O → IsLocalSubring O ∧ IsNormal O ∧
    ∀ T : Set K, T.Finite → T.Nonempty → ∃ g ∈ T, Desingularization.LogRegularModels.spanIn O T = Desingularization.LogRegularModels.spanIn O {g} :=
  fun h => ⟨AffineChartLocalization.isLocalSubring_of_isValuationSubalgebra h, AffineChartLocalization.isNormal_of_isValuationSubalgebra h, AffineChartLocalization.exists_spanIn_eq_singleton_of_isValuationSubalgebra h⟩
theorem isIntegral_iff_forall_isValuationSubalgebra : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O :=
  Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.isIntegral_iff_forall_isValuationSubalgebra
theorem exists_generator_mem_of_spanIn_eq_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {T : Set K} {g : K}, IsLocalSubring R →
    g ≠ 0 → Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {g} → ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn R T = Desingularization.LogRegularModels.spanIn R {t} :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_generator_mem_of_spanIn_eq_singleton h1 h2 h3
theorem exists_eq_span_singleton_of_mul_eq_span_singleton : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {I J : Submodule R K} {g : K},
    IsLocalSubring R → g ≠ 0 → I * J = Submodule.span R {g} → ∃ a, a ≠ 0 ∧ I = Submodule.span R {a} :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton h1 h2 h3
theorem mem_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f x : K}, f ∈ A → f ≠ 0 →
    (x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A) :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.mem_away_iff h1 h2
theorem isAffineChart_away_and_spec_away : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, Desingularization.LogRegularModels.IsAffineChart A → f ∈ A → f ≠ 0 →
    Desingularization.LogRegularModels.IsAffineChart (away A f) ∧ Desingularization.LogRegularModels.spec (away A f) = {R ∈ Desingularization.LogRegularModels.spec A | IsUnitIn R f} :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.isAffineChart_away_and_spec_away h1 h2 h3
theorem mem_spanIn_away_iff : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K} {f x : K}, f ∈ A →
    f ≠ 0 → (x ∈ Desingularization.LogRegularModels.spanIn (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.LogRegularModels.spanIn A S) :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.mem_spanIn_away_iff h1 h2
theorem exists_isUnitIn_subset_away : ∀ {K : Type u} [Field K] [Algebra k K] {A R : Subalgebra k K} {T : Set K}, R ∈ Desingularization.LogRegularModels.spec A → T.Finite →
    T ⊆ R → ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ T ⊆ away A f :=
  fun h1 h2 h3 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_isUnitIn_subset_away h1 h2 h3
theorem exists_away_eq_away : ∀ {K : Type u} [Field K] [Algebra k K] {A B R : Subalgebra k K}, Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.IsAffineChart B →
    R ∈ Desingularization.LogRegularModels.spec A → R ∈ Desingularization.LogRegularModels.spec B → ∃ f ∈ A, ∃ g ∈ B, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g :=
  fun h1 h2 h3 h4 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_away_eq_away h1 h2 h3 h4
theorem exists_finite_subcover_isUnitIn : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {T : Set K}, Desingularization.LogRegularModels.IsAffineChart A → T ⊆ A →
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, (∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f) → ∃ f ∈ T', Desingularization.LogRegularModels.IsUnitIn R f :=
  fun h1 h2 => Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_finite_subcover_isUnitIn h1 h2
end Desingularization.LogResolution.BirationalAlgebra.LocalSubrings

end AffineChartBasics

end AffineChartBasics

namespace Desingularization.LogResolution.BirationalAlgebra
universe u

theorem localizationAxioms (k : Type u) [Field k] : LocalizationAxioms k where
  spec_iff := LocalSubrings.mem_spec_iff
  loc_iff := LocalSubrings.isLocalSubring_iff_isLocalRing
  isU_iff := LocalSubrings.isUnitIn_coe_iff
  nonU_add := LocalSubrings.spanIn_nonUnits
  atPrime := LocalSubrings.exists_isPrime_eq_localizationAt
  centre := LocalSubrings.existsUnique_mem_spec_dominates
  self := LocalSubrings.mem_spec_self
  trans := LocalSubrings.mem_spec_trans
  mid := LocalSubrings.mem_spec_of_le_of_le
  top := LocalSubrings.top_mem_spec
  span_local := LocalSubrings.mem_spanIn_iff_forall_mem_spec
  mem_local := LocalSubrings.mem_iff_forall_mem_spec
  span_loc := LocalSubrings.mem_spanIn_iff_of_isLocalizationOf
  chart := LocalSubrings.isNoetherianRing_and_isIntegrallyClosed_of_isAffineChart
  pt := LocalSubrings.isLocalSubring_and_essFiniteType_of_isPoint
  fin_span := LocalSubrings.exists_finite_subset_spanIn_eq k
  val_ex := LocalSubrings.exists_isValuationSubalgebra_dominates k
  val := LocalSubrings.isLocalSubring_isNormal_of_isValuationSubalgebra k
  normal_val := LocalSubrings.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := LocalSubrings.exists_generator_mem_of_spanIn_eq_singleton k
  princ_factor := LocalSubrings.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := LocalSubrings.mem_away_iff k
  away_chart := LocalSubrings.isAffineChart_away_and_spec_away k
  span_away := LocalSubrings.mem_spanIn_away_iff k
  spread := LocalSubrings.exists_isUnitIn_subset_away k
  refine := LocalSubrings.exists_away_eq_away k
  qc := LocalSubrings.exists_finite_subcover_isUnitIn k

end Desingularization.LogResolution.BirationalAlgebra
