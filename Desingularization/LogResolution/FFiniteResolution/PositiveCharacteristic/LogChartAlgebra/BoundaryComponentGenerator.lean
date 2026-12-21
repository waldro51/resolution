module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StratumMaximalIdeal

@[expose] public section

section OrderOfLaurentMonomial

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isUnitIn_zpow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnitIn_pow hx n
  · rw [zpow_negSucc]; exact isUnitIn_inv (isUnitIn_pow hx _)

lemma ord_eq_of_isUnitIn_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg : g ∈ monomials π ξ) (hgU : ¬ IsUnitIn ξ g)
    (hall : ∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) {x : K} {n : ℤ} (hx : IsUnitIn ξ (x / g ^ n)) :
    ord π ξ x = n := by
  have h : ∃ n : ℤ, ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) := ⟨n, g, hg, hgU, hall, hx⟩
  unfold ord
  rw [dif_pos h]
  obtain ⟨g', hg', hg'U, hall', hxg'⟩ := h.choose_spec
  have hg0 : g ≠ 0 := hg.2.1
  have hg'0 : g' ≠ 0 := hg'.2.1
  obtain ⟨q, hq⟩ := hall' g hg
  obtain ⟨q', hq'⟩ := hall g' hg'
  have h2 := isUnitIn_mul (isUnitIn_pow hq' q) hq
  have e2 : (g' / g ^ q') ^ q * (g / g' ^ q) = g ^ ((1 : ℤ) - (q' * q : ℕ)) := by
    rw [zpow_sub₀ hg0, zpow_one, zpow_natCast, div_pow, ← pow_mul]
    field_simp
  rw [e2] at h2
  have h3 := exponent_eq_zero_of_isUnitIn_zpow hg.1 hg0 hgU h2
  have hqq : q' * q = 1 := by omega
  have hq1 : q = 1 := Nat.eq_one_of_mul_eq_one_left hqq
  rw [hq1, pow_one] at hq
  set n' := h.choose
  have h4 := isUnitIn_mul (isUnitIn_div hx hxg') (isUnitIn_zpow hq n')
  have e4 : x / g ^ n / (x / g' ^ n') * (g / g') ^ n' = g ^ (n' - n) := by
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, zero_div] at hx; exact hx.2.1 rfl
    rw [div_zpow, zpow_sub₀ hg0]
    field_simp
  rw [e4] at h4
  have h5 := exponent_eq_zero_of_isUnitIn_zpow hg.1 hg0 hgU h4
  omega
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e (-a) = (LogCharts.laurentMonomial e a)⁻¹ := by
  simp [LogCharts.laurentMonomial, zpow_neg, Finset.prod_inv_distrib]

lemma laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a - b) = LogCharts.laurentMonomial e a / LogCharts.laurentMonomial e b := by
  rw [sub_eq_add_neg, laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

lemma exists_isUnitIn_laurentMonomial_div_zpow {π : IdealSheaf k K} {ξ : Subalgebra k K} {g : K} (hg0 : g ≠ 0)
    (hall : ∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQM : ∀ b ∈ Q, LogCharts.laurentMonomial e b ∈ monomials π ξ) (a : Fin r → ℤ) : ∃ n : ℤ, IsUnitIn ξ (LogCharts.laurentMonomial e a / g ^ n) := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hQ]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨n, hn⟩ := hall _ (hQM b hb)
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  | zero => exact ⟨0, by rw [laurentMonomial_zero, zpow_zero, div_one]; exact isUnitIn_one ξ⟩
  | add a b _ _ iha ihb =>
    obtain ⟨n, hn⟩ := iha
    obtain ⟨m, hm⟩ := ihb
    refine ⟨n + m, ?_⟩
    have e1 : LogCharts.laurentMonomial e (a + b) / g ^ (n + m) = (LogCharts.laurentMonomial e a / g ^ n) * (LogCharts.laurentMonomial e b / g ^ m) := by
      rw [laurentMonomial_add, zpow_add₀ hg0]; field_simp
    rw [e1]; exact isUnitIn_mul hn hm
  | neg a _ iha =>
    obtain ⟨n, hn⟩ := iha
    refine ⟨-n, ?_⟩
    have e1 : LogCharts.laurentMonomial e (-a) / g ^ (-n) = (LogCharts.laurentMonomial e a / g ^ n)⁻¹ := by
      rw [laurentMonomial_neg, zpow_neg, inv_div, div_inv_eq_mul, inv_mul_eq_div]
    rw [e1]; exact isUnitIn_inv hn

lemma mem_iff_zero_le_of_isUnitIn_div_zpow {ξ : Subalgebra k K} {g : K} (hg : g ∈ ξ) (hg0 : g ≠ 0) (hgU : ¬ IsUnitIn ξ g) {x : K}
    {n : ℤ} (hx : IsUnitIn ξ (x / g ^ n)) : x ∈ ξ ↔ 0 ≤ n := by
  constructor
  · intro hxξ
    by_contra hn
    push Not at hn
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    apply hgU
    have e1 : x / g ^ n = x * g ^ m * g := by
      rw [hm, zpow_neg, div_inv_eq_mul, zpow_add₀ hg0, zpow_natCast, zpow_one, mul_assoc]
    rw [e1, mul_comm] at hx
    exact isUnitIn_of_mul_left hg (ξ.mul_mem hxξ (ξ.pow_mem hg m)) hx
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have e1 : x = (x / g ^ (m : ℤ)) * g ^ m := by rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hg0)]
    rw [e1]; exact ξ.mul_mem hx.1 (ξ.pow_mem hg m)
end
end BoundaryValuations
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end OrderOfLaurentMonomial

section BoundaryComponentGenerator

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isBoundaryComponent_of_isDiscreteValuationRing (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParamsAtMonomialPoint : LogCharts.NoFreeParamsAtMonomialPoint k)
    {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hGS : IsGoodOver X π₀ V) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    [IsDiscreteValuationRing ξ] {f : K} (hfMξ : f ∈ monomials (pullback X π₀) ξ) (hfξ : ¬ IsUnitIn ξ f) :
    IsBoundaryComponent (pullback X π₀) ξ := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  have hNU := nonUnitsIn_subset_radicalIn_of_isDiscreteValuationRing hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (pullback X π₀) ξ := ⟨hgood ξ hξV, fun x hx => radicalIn_mono (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξV
  have hPtξ : IsPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  obtain ⟨C⟩ := hgood ξ hξV
  have hc0 : C.c = 0 := hNoFreeParamsAtMonomialPoint K (pullback X π₀) ξ hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ a ∈ C.Q, a ≠ 0 ∧ g = LogCharts.laurentMonomial C.e a}
  have hmaxT : nonUnitsIn ξ = spanIn ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hc0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]; rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonUnitsIn_eq_spanIn_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonUnitsIn ξ = spanIn ξ {LogCharts.laurentMonomial C.e a₁} := hmaxT.trans ht
  have hπξ : pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξV).1
  obtain ⟨htM, htN⟩ := hMonomialsMemMono K (pullback X π₀) ξ hPtξ hπξ C a₁ ha₁
  exact ⟨hst, LogCharts.laurentMonomial C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => exists_isUnitIn_div_pow_of_isDiscreteValuationRing hB htM.1 hmaxt hm.1 hm.2.1⟩

lemma isUnitIn_laurentMonomial_of_closure_eq_top {ξ : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hU : ∀ b ∈ Q, IsUnitIn ξ (LogCharts.laurentMonomial e b)) (a : Fin r → ℤ) :
    IsUnitIn ξ (LogCharts.laurentMonomial e a) := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by rw [hQ]; trivial
  induction ha using AddSubgroup.closure_induction with
  | mem b hb => exact hU b hb
  | zero => rw [laurentMonomial_zero]; exact isUnitIn_one ξ
  | add a b _ _ iha ihb => rw [laurentMonomial_add]; exact isUnitIn_mul iha ihb
  | neg a _ iha => rw [laurentMonomial_neg]; exact isUnitIn_inv iha

lemma exists_monomial_generator_of_isBoundaryComponent {π : IdealSheaf k K} {ξ : Subalgebra k K} (hξ : IsBoundaryComponent π ξ) {r : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQM : ∀ b ∈ Q, LogCharts.laurentMonomial e b ∈ monomials π ξ) :
    ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, IsUnitIn ξ (LogCharts.laurentMonomial e a / g ^ (ord π ξ (LogCharts.laurentMonomial e a))) := by
  obtain ⟨-, g, hg, hgU, hall⟩ := hξ
  refine ⟨g, hg, hgU, hall, fun a => ?_⟩
  obtain ⟨n, hn⟩ := exists_isUnitIn_laurentMonomial_div_zpow hg.2.1 hall hQ hQM a
  rw [ord_eq_of_isUnitIn_div_zpow hg hgU hall hn]
  exact hn

lemma exists_addEquiv_nonneg_iff_of_bijective {r : ℕ} {ι : Type*} [Finite ι] (lam : (Fin r → ℤ) →+ (ι → ℤ)) (hb : Function.Bijective lam) :
    ∃ f : (Fin r → ℤ) ≃+ (Fin r → ℤ), ∀ a, (∀ i, 0 ≤ f a i) ↔ (∀ j, 0 ≤ lam a j) := by
  have := Fintype.ofFinite ι
  let L : (Fin r → ℤ) ≃ₗ[ℤ] (ι → ℤ) := (AddEquiv.ofBijective lam hb).toIntLinearEquiv
  have hcard : Fintype.card ι = r := by
    have h1 := L.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let σ : ι ≃ Fin r := Fintype.equivFinOfCardEq hcard
  refine ⟨(L.trans (LinearEquiv.funCongrLeft ℤ ℤ σ.symm)).toAddEquiv, fun a => ?_⟩
  have hfa : ∀ i, (L.trans (LinearEquiv.funCongrLeft ℤ ℤ σ.symm)).toAddEquiv a i = lam a (σ.symm i) := by
    intro i; rfl
  constructor
  · intro h j
    have := h (σ j)
    rw [hfa, Equiv.symm_apply_apply] at this
    exact this
  · intro h i
    rw [hfa]
    exact h _
end
end BoundaryValuations
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end BoundaryComponentGenerator
