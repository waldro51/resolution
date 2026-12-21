module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalizationAway

@[expose] public section

section ChartFiniteSpan

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_finite_spanIn_eq {A : Subalgebra k K} {S : Set K} (hA : IsNoetherianRing A) (hS : S ⊆ A) :
    ∃ T ⊆ S, T.Finite ∧ spanIn A T = spanIn A S := by
  let φ := Algebra.linearMap A K
  have hfg : (span A S).FG := by
    have hI : (Submodule.comap φ (span A S)).FG := IsNoetherian.noetherian _
    have hmap : Submodule.map φ (Submodule.comap φ (span A S)) = span A S := by
      rw [Submodule.map_comap_eq, inf_eq_right, span_le]
      intro x hx
      exact ⟨⟨x, hS hx⟩, rfl⟩
    rw [← hmap]
    exact hI.map φ
  obtain ⟨s', hs', he⟩ := (fg_span_iff_fg_span_finset_subset S).1 hfg
  exact ⟨s', hs', s'.finite_toSet, by unfold spanIn; rw [he]⟩

theorem mem_range_algebraMap {A : Subalgebra k K} {y : K} (h : y ∈ A) : y ∈ Set.range (algebraMap A K) :=
  ⟨⟨y, h⟩, rfl⟩

theorem exists_isIntegral_pow_mul_of_isIntegral_localizationAway {A : Subalgebra k K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) (hx : IsIntegral (localizationAway A f) x) :
    ∃ N : ℕ, IsIntegral A (f ^ N * x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, f ^ n * (p.coeff i : K) ∈ A :=
    fun i => (mem_localizationAway_iff hf h0).1 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  let N := (Finset.range (d + 1)).sup n
  let P : K[X] := p.map (algebraMap (localizationAway A f) K)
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
      have e : (algebraMap (localizationAway A f) K (p.coeff i)) * (f ^ N) ^ (d - i) =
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization

end ChartFiniteSpan

section SpecLocalizationAway

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem inv_eq_pow_mul_inv_pow_mul {f b : K} (h0 : f ≠ 0) (n : ℕ) : b⁻¹ = f ^ n * (f ^ n * b)⁻¹ := by
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem mem_spec_and_isUnitIn_of_mem_spec_localizationAway {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ spec (localizationAway A f)) : R ∈ spec A ∧ IsUnitIn R f := by
  obtain ⟨P, hP, rfl⟩ := hR
  let ι := Subalgebra.inclusion (le_localizationAway A f)
  let fa : localizationAway A f := ⟨f, le_localizationAway A f hf⟩
  have hfa : fa ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : fa * ⟨f⁻¹, inv_mem_localizationAway A f⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    rw [← this]; exact P.mul_mem_right _ h
  have hp : (P.comap ι).IsPrime := Ideal.comap_isPrime ι P
  have hfp : (⟨f, hf⟩ : A) ∉ P.comap ι := fun h => hfa (Ideal.mem_comap.1 h)
  refine ⟨⟨P.comap ι, hp, le_antisymm ?_ ?_⟩, isUnitIn_localizationAt hfa⟩
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact localizationAway_le (le_localizationAt A _) (isUnitIn_localizationAt hfp).2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := (mem_localizationAway_iff hf h0).1 b.2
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
    · exact fun x hx => le_localizationAt _ P (le_localizationAway A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨ι b, fun h => hb (Ideal.mem_comap.2 h), rfl⟩)

theorem mem_spec_localizationAway_of_isUnitIn {A : Subalgebra k K} {f : K} (hf : f ∈ A) (h0 : f ≠ 0) {R : Subalgebra k K}
    (hR : R ∈ spec A) (hu : IsUnitIn R f) : R ∈ spec (localizationAway A f) := by
  obtain ⟨p, hp, rfl⟩ := hR
  let fA : A := ⟨f, hf⟩
  have hfp : fA ∉ p := fun h => not_isUnitIn_localizationAt_of_mem hp h hu
  have hfn : ∀ n : ℕ, fA ^ n ∉ p := fun n h => hfp (hp.mem_of_pow_mem _ h)
  let P : Ideal (localizationAway A f) :=
    { carrier := {y | ∃ n : ℕ, ∃ a ∈ p, f ^ n * (y : K) = (a : K)}
      add_mem' := by
        rintro y z ⟨n, a, ha, e⟩ ⟨m, b, hb, e'⟩
        refine ⟨n + m, fA ^ m * a + fA ^ n * b, add_mem (p.mul_mem_left _ ha) (p.mul_mem_left _ hb), ?_⟩
        show f ^ (n + m) * ((y : K) + z) = f ^ m * (a : K) + f ^ n * (b : K)
        rw [← e, ← e']; ring
      zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
      smul_mem' := by
        rintro c y ⟨n, a, ha, e⟩
        obtain ⟨l, hl⟩ := (mem_localizationAway_iff hf h0).1 c.2
        refine ⟨l + n, ⟨_, hl⟩ * a, p.mul_mem_left _ ha, ?_⟩
        show f ^ (l + n) * ((c : K) * y) = (f ^ l * c) * (a : K)
        rw [← e]; ring }
  have key : ∀ (y : localizationAway A f) (l : ℕ) (hl : f ^ l * (y : K) ∈ A), y ∈ P → (⟨_, hl⟩ : A) ∈ p := by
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
      obtain ⟨l, hl⟩ := (mem_localizationAway_iff hf h0).1 y.2
      obtain ⟨m, hm⟩ := (mem_localizationAway_iff hf h0).1 z.2
      have hmem : f ^ (l + m) * ((y * z : localizationAway A f) : K) ∈ A := by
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
    · exact fun x hx => le_localizationAt _ P (le_localizationAway A f hx)
    · rintro _ ⟨b, hb, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨⟨b, le_localizationAway A f b.2⟩, ?_, rfl⟩)
      rintro ⟨n, a, ha, e⟩
      have : fA ^ n * b = a := Subtype.ext (by simpa [fA] using e)
      rw [← this] at ha
      exact (hp.mem_or_mem ha).elim (hfn n) hb
  · apply Algebra.adjoin_le
    apply Set.union_subset
    · exact localizationAway_le (le_localizationAt A _) hu.2.2
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨l, hl⟩ := (mem_localizationAway_iff hf h0).1 b.2
      have ha : (⟨_, hl⟩ : A) ∉ p := fun h => hb ⟨l, _, h, rfl⟩
      show (b : K)⁻¹ ∈ _
      rw [inv_eq_pow_mul_inv_pow_mul h0 l]
      exact mul_mem (le_localizationAt A _ (pow_mem hf l)) (isUnitIn_localizationAt ha).2.2

theorem isAffineChart_localizationAway_and_spec_eq {A : Subalgebra k K} {f : K} (hA : IsAffineChart A) (hf : f ∈ A) (h0 : f ≠ 0) :
    IsAffineChart (localizationAway A f) ∧ spec (localizationAway A f) = {R ∈ spec A | IsUnitIn R f} := by
  classical
  obtain ⟨⟨t, ht⟩, hfr, hn⟩ := hA
  refine ⟨⟨⟨insert f⁻¹ t, ?_⟩, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · rw [Finset.coe_insert]
      refine Algebra.adjoin_le (Set.insert_subset (inv_mem_localizationAway A f) fun x hx => le_localizationAway A f ?_)
      rw [← ht]; exact Algebra.subset_adjoin hx
    · apply localizationAway_le
      · rw [← ht]; exact Algebra.adjoin_mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
      · exact Algebra.subset_adjoin (by simp)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    exact ⟨a, le_localizationAway A f ha, b, le_localizationAway A f hb, hb0, e⟩
  · intro x hx
    obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul_of_isIntegral_localizationAway hf h0 hx
    exact (mem_localizationAway_iff hf h0).2 ⟨N, hn _ hN⟩
  · ext R
    exact ⟨mem_spec_and_isUnitIn_of_mem_spec_localizationAway hf h0, fun h => mem_spec_localizationAway_of_isUnitIn hf h0 h.1 h.2⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization

end SpecLocalizationAway

section ChartFiniteSubcover

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem ha.2.2 hb.2.2

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  refine ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, ?_⟩
  rw [← inv_pow]
  exact pow_mem ha.2.2 n

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem exists_le_localizationAway_of_fg {A B R : Subalgebra k K} (hR : R ∈ spec A) (hB : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ B ≤ localizationAway A f := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨f, hf, hu, ht⟩ :=
    exists_subset_localizationAway_of_finite hR t.finite_toSet (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hu, Algebra.adjoin_le ht⟩

theorem exists_localizationAway_eq_of_mem_spec {A B R : Subalgebra k K} (hA : IsAffineChart A) (hB : IsAffineChart B) (hRA : R ∈ spec A)
    (hRB : R ∈ spec B) : ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g := by
  obtain ⟨f1, hf1, hu1, hB1⟩ := exists_le_localizationAway_of_fg hRA hB.1 (le_of_mem_spec hRB)
  obtain ⟨g1, hg1, hv1, hA1⟩ := exists_le_localizationAway_of_fg hRB hA.1 (le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (mem_localizationAway_iff hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (mem_localizationAway_iff hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : IsUnitIn R g := hgd ▸ isUnitIn_mul hv1 (isUnitIn_mul (isUnitIn_pow hv1 m) hu1)
  have hfU : IsUnitIn R f := hfd ▸ isUnitIn_mul hu1 (isUnitIn_mul (isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  refine ⟨f, hf, g, hg, hfU, hgU, le_antisymm ?_ ?_⟩
  · have hf1i : f1⁻¹ ∈ localizationAway B g := by
      have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
      rw [this]
      exact mul_mem (le_localizationAway B g (pow_mem hg1 _)) (inv_mem_localizationAway B g)
    have hg1i : g1⁻¹ ∈ localizationAway B g := by
      have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
      rw [this]
      exact mul_mem (le_localizationAway B g hm) (inv_mem_localizationAway B g)
    have hAg : A ≤ localizationAway B g := hA1.trans (localizationAway_le (le_localizationAway B g) hg1i)
    apply localizationAway_le hAg
    have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by
      rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
    rw [this]
    exact mul_mem (pow_mem hf1i _) (inv_mem_localizationAway B g)
  · have hf1i : f1⁻¹ ∈ localizationAway A f := by
      have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
      rw [this]
      exact mul_mem (le_localizationAway A f hn) (inv_mem_localizationAway A f)
    have hBf : B ≤ localizationAway A f := hB1.trans (localizationAway_le (le_localizationAway A f) hf1i)
    apply localizationAway_le hBf
    have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
    rw [this]
    exact mul_mem (le_localizationAway A f (pow_mem hf1 _)) (inv_mem_localizationAway A f)

theorem exists_finite_subcover_isUnitIn {A : Subalgebra k K} {T : Set K} (hA : IsAffineChart A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f := by
  have hN : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  obtain ⟨T', hT', hfin, he⟩ := exists_finite_spanIn_eq hN hT
  refine ⟨T', hT', hfin, ?_⟩
  rintro R ⟨p, hp, rfl⟩ ⟨f, hf, hu⟩
  by_contra hcon
  push Not at hcon
  have hsub : ∀ x ∈ spanIn A T', ∃ a ∈ p, x = (a : K) := by
    intro x hx
    unfold spanIn at hx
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
  have hfs : f ∈ spanIn A T' := by rw [he]; exact subset_span hf
  obtain ⟨a, ha, rfl⟩ := hsub f hfs
  exact not_isUnitIn_localizationAt_of_mem hp ha hu
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization

end ChartFiniteSubcover

section LocalSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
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

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} (h : IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h | h
    · exact Or.inl ((isUnitIn_iff_isUnit a).1 h)
    · exact Or.inr ((isUnitIn_iff_isUnit (1 - a)).1 (by push_cast; exact h))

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

theorem exists_generator_of_spanIn_eq_singleton {R : Subalgebra k K} {T : Set K} {g : K} (hR : IsLocalSubalgebra R) (h0 : g ≠ 0)
    (h : spanIn R T = spanIn R {g}) : ∃ t ∈ T, t ≠ 0 ∧ spanIn R T = spanIn R {t} := by
  have := isLocalRing_of_isLocalSubalgebra hR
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
        exact mul_ne_zero ((isUnitIn_iff_isUnit a).2 hu).2.1 h0
      exact hcon _ ht hne (by unfold spanIn; rw [h', span_singleton_smul_eq hu])
  apply hle
  rw [h']; exact mem_span_singleton_self g

theorem exists_eq_span_singleton_of_mul_eq_span_singleton {R : Subalgebra k K} {I J : Submodule R K} {g : K} (hR : IsLocalSubalgebra R) (h0 : g ≠ 0)
    (h : I * J = span R {g}) : ∃ a, a ≠ 0 ∧ I = span R {a} := by
  have := isLocalRing_of_isLocalSubalgebra hR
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
  have hrU := (isUnitIn_iff_isUnit r).2 hru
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
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization

end LocalSubalgebra
