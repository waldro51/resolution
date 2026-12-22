module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StratumMaximalIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StratumComponents
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties

@[expose] public section

section BoundaryComponentGenerator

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

end BoundaryComponentGenerator

section SimpleNormalCrossingsOfMonomialLattice

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k : Type u} [Field k]

theorem isSimpleNormalCrossingsAt_of_monomialLattice_eq_top (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParams : LogCharts.NoFreeParamsAtMonomialPoint k) (hKr : KrullProperty k) (hUnitExpMemUnitFace : LogCharts.LogChartUnitExponentMemUnitFace k)
    (hSI : LogCharts.SncIffFreeMonoid k) {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K}
    (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hLat : monomialLattice V (pullback X π₀) R = ⊤) :
    IsSimpleNormalCrossingsAt (pullback X π₀) R := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (localizationAway A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQM : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ monomials (pullback X π₀) R := fun b hb =>
    (hMonomialsMemMono K (pullback X π₀) R hPtR hπR C b hb).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hQM b hb).1
  have hfin : (components V (pullback X π₀) R).Finite :=
    (strata_pullback_finite_of_isGoodOver k hB hV hI hGC hCG hMonomialDivEqUnitMulMonomial K X π₀ V hGS).subset (fun ξ hξ => ⟨hξ.1, hξ.2.2.1⟩)
  have hinj0 : ∀ d, IsUnitIn R (LogCharts.laurentMonomial C.e d) → d = 0 := by
    intro d hd
    have h1 := hUnitExpMemUnitFace K (pullback X π₀) (localizationAway A s) C.r C.c C.d C.e C.Q C.y C.W a₀ hL R hRA' d hd
    have hsub : {b | b ∈ C.Q ∧ IsUnitIn R (LogCharts.laurentMonomial C.e b)} ⊆ ({0} : Set (Fin C.r → ℤ)) := by
      rintro b ⟨hb, hU⟩
      by_contra hb0
      have h2 : LogCharts.laurentMonomial C.e b ∈ nonUnitsIn R := by
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, hb, hb0, rfl⟩)
      exact h2.2 hU
    have h3 := AddSubgroup.closure_mono hsub h1
    rwa [AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot] at h3
  have hcomp : ∀ ξ ∈ components V (pullback X π₀) R, ∃ g ∈ monomials (pullback X π₀) ξ, ¬ IsUnitIn ξ g ∧
      (∀ m ∈ monomials (pullback X π₀) ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, IsUnitIn ξ (LogCharts.laurentMonomial C.e a / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) := by
    intro ξ hξ
    exact exists_monomial_generator_of_isBoundaryComponent hξ.2.2 C.gen (fun b hb => mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2.1 (hQM b hb))
  have hadd : ∀ ξ ∈ components V (pullback X π₀) R, ∀ a b, ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e (a + b)) =
      ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e b) := by
    intro ξ hξ a b
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ hξ
    apply ord_eq_of_isUnitIn_div_zpow hg hgU hall
    have e1 : LogCharts.laurentMonomial C.e (a + b) / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e b)) =
        (LogCharts.laurentMonomial C.e a / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) *
        (LogCharts.laurentMonomial C.e b / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e b))) := by
      rw [laurentMonomial_add, zpow_add₀ hg.2.1]; field_simp
    rw [e1]; exact isUnitIn_mul (hexp a) (hexp b)
  have hmemξ : ∀ ξ ∈ components V (pullback X π₀) R, ∀ a, (LogCharts.laurentMonomial C.e a ∈ ξ ↔ 0 ≤ ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a)) := by
    intro ξ hξ a
    obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ hξ
    exact mem_iff_zero_le_of_isUnitIn_div_zpow hg.1 hg.2.1 hgU (hexp a)
  let lam : (Fin C.r → ℤ) →+ (components V (pullback X π₀) R → ℤ) :=
    { toFun := fun a ξ => ord (pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a)
      map_zero' := by
        funext ξ; rw [laurentMonomial_zero]; exact ord_eq_zero_of_isUnitIn (isUnitIn_one _)
      map_add' := by intro a b; funext ξ; exact hadd ξ.1 ξ.2 a b }
  have hlam : ∀ a (ξ : components V (pullback X π₀) R), lam a ξ = ord (pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a) := fun _ _ => rfl
  have hmemR : ∀ a, (∀ ξ : components V (pullback X π₀) R, 0 ≤ lam a ξ) → LogCharts.laurentMonomial C.e a ∈ R := by
    intro a ha
    refine (hKr.mem hPtR).mpr fun ξ hξR hdvr => ?_
    have hξ := (hV.gen hVv hR).mp hξR
    by_cases hU : ∀ b ∈ C.Q, IsUnitIn ξ (LogCharts.laurentMonomial C.e b)
    · exact (isUnitIn_laurentMonomial_of_closure_eq_top C.gen hU a).1
    · push Not at hU
      obtain ⟨b, hb, hbU⟩ := hU
      have hbM := mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2 (hQM b hb)
      have hC : IsBoundaryComponent (pullback X π₀) ξ := isBoundaryComponent_of_isDiscreteValuationRing hB hV hI hMonomialsMemMono hNoFreeParams hGS hξ.1 hbM hbU
      have hξc : ξ ∈ components V (pullback X π₀) R := ⟨hξ.1, hξ.2, hC⟩
      exact (hmemξ ξ hξc a).mpr (ha ⟨ξ, hξc⟩)
  have hinj : Function.Injective lam := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h0 : ∀ ξ : components V (pullback X π₀) R, lam d ξ = 0 := fun ξ => congrFun hd ξ
    have hneg : ∀ ξ : components V (pullback X π₀) R, lam (-d) ξ = 0 := fun ξ => by
      rw [map_neg, Pi.neg_apply, h0 ξ, neg_zero]
    have h1 := hmemR d (fun ξ => by rw [h0 ξ])
    have h2 := hmemR (-d) (fun ξ => by rw [hneg ξ])
    apply hinj0
    refine ⟨h1, laurentMonomial_ne_zero _ _, ?_⟩
    rw [← laurentMonomial_neg]; exact h2
  have hsurj : Function.Surjective lam := by
    intro f
    have hf : f ∈ monomialLattice V (pullback X π₀) R := by rw [hLat]; trivial
    have hle : monomialLattice V (pullback X π₀) R ≤ lam.range := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨a, -, hma⟩ := hMonomialDivEqUnitMulMonomial K (pullback X π₀) R hPtR C m hm
      refine ⟨a, funext fun ξ => ?_⟩
      obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ.1 ξ.2
      show ord _ ξ.1 (LogCharts.laurentMonomial C.e a) = ord _ ξ.1 m
      symm; apply ord_eq_of_isUnitIn_div_zpow hg hgU hall
      have hg0 := hg.2.1
      have ha0 := laurentMonomial_ne_zero C.e a
      have e1 : m / g ^ ord (pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a) =
          (m / LogCharts.laurentMonomial C.e a) * (LogCharts.laurentMonomial C.e a / g ^ ord (pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a)) := by
        field_simp
      rw [e1]; exact isUnitIn_mul (isUnitIn_of_le ξ.2.2.1 hma) (hexp a)
    exact hle hf
  have hcone : ∀ a, a ∈ C.Q ↔ ∀ ξ, 0 ≤ lam a ξ := by
    intro a; constructor
    · intro ha ξ; exact (hmemξ ξ.1 ξ.2 a).mp (ξ.2.2.1 (hQR a ha))
    · intro ha
      have haR := hmemR a ha
      obtain ⟨a₀', ha₀'Q, -, hrad⟩ := C.bdry
      have hpos : ∀ ξ : components V (pullback X π₀) R, 1 ≤ lam a₀' ξ := by
        intro ξ
        by_contra hlt
        have hnn : 0 ≤ lam a₀' ξ := (hmemξ ξ.1 ξ.2 a₀').mp (ξ.2.2.1 (hQR a₀' ha₀'Q))
        have h0 : lam a₀' ξ = 0 := by omega
        obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ.1 ξ.2
        have hU : IsUnitIn ξ.1 (LogCharts.laurentMonomial C.e a₀') := by
          have := hexp a₀'; rw [← hlam, h0, zpow_zero, div_one] at this; exact this
        have h1 : LogCharts.laurentMonomial C.e a₀' ∈ radicalIn R (pullback X π₀ R) := by
          rw [hrad]; exact ⟨hQR a₀' ha₀'Q, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
        obtain ⟨-, n, hn⟩ := h1
        have h2 : LogCharts.laurentMonomial C.e a₀' ^ n ∈ pullback X π₀ ξ.1 := by
          rw [pullback_eq_spanIn_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR ξ.2.1 ξ.2.2.1]; exact spanIn_mono_subalgebra ξ.2.2.1 _ hn
        obtain ⟨-, M, hM⟩ := hg.2.2 h2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hM
        change (c : K) * _ = _ at hc
        apply hgU
        have h3 : IsUnitIn ξ.1 (g * c) := by rw [mul_comm, hc, ← pow_mul]; exact isUnitIn_pow hU _
        exact isUnitIn_of_mul_left hg.1 c.2 h3
      have := hfin.fintype
      let N : ℕ := ∑ ξ : components V (pullback X π₀) R, (lam a ξ).toNat
      have hN : ∀ ξ, lam a ξ ≤ N := by
        intro ξ
        have h1 : (lam a ξ).toNat ≤ N :=
          Finset.single_le_sum (f := fun ξ => (lam a ξ).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ξ)
        omega
      have hNa : LogCharts.laurentMonomial C.e (N • a₀' - a) ∈ R := by
        apply hmemR
        intro ξ
        rw [map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
        have := hpos ξ; have := hN ξ
        nlinarith
      have hspan : LogCharts.laurentMonomial C.e a₀' ^ N ∈ spanIn R {LogCharts.laurentMonomial C.e a} := by
        rw [← laurentMonomial_nsmul, show N • a₀' = a + (N • a₀' - a) by abel, laurentMonomial_add, mul_comm]
        exact mul_mem_spanIn hNa (Submodule.subset_span rfl)
      have hMa : LogCharts.laurentMonomial C.e a ∈ monomials (pullback X π₀) R := by
        refine ⟨haR, laurentMonomial_ne_zero _ _, fun f hf => ?_⟩
        have h1 : f ∈ radicalIn R (pullback X π₀ R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
        rw [hrad] at h1
        obtain ⟨hfR, n, hn⟩ := h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hn
        change (c : K) * _ = _ at hc
        refine ⟨hfR, n * N, ?_⟩
        rw [pow_mul, ← hc, mul_pow]
        exact mul_mem_spanIn (R.pow_mem c.2 N) hspan
      obtain ⟨a', ha', hu⟩ := hMonomialDivEqUnitMulMonomial K (pullback X π₀) R hPtR C _ hMa
      have h5 := hinj0 (a - a') (by rw [laurentMonomial_sub]; exact hu)
      rw [sub_eq_zero] at h5; rw [h5]; exact ha'
  have : Finite (components V (pullback X π₀) R) := hfin.to_subtype
  obtain ⟨f, hf⟩ := exists_addEquiv_nonneg_iff_of_bijective lam ⟨hinj, hsurj⟩
  exact (hSI K (pullback X π₀) R hPtR C).mpr ⟨f, fun a => (hcone a).trans (hf a).symm⟩
end
end BoundaryValuations
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end SimpleNormalCrossingsOfMonomialLattice

section MonomialLatticeOfSimpleNormalCrossings

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace BoundaryValuations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_isUnitIn_div_laurentMonomial_of_mem_monomials (hCG : LogCharts.LogChartPointHasLogCoord k) (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) {π : IdealSheaf k K} {A' : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hL : LogCharts.IsLogChart π A' e Q y W a₀) {ξ : Subalgebra k K} (hξA' : ξ ∈ spec A') {m : K}
    (hm : m ∈ monomials π ξ) : ∃ a ∈ Q, IsUnitIn ξ (m / LogCharts.laurentMonomial e a) := by
  obtain ⟨Cξ, φ, -, hCQ, -, hφU, -⟩ := hCG K π A' r c d e Q y W a₀ hL ξ hξA'
  obtain ⟨b', hb', hmb⟩ := hMonomialDivEqUnitMulMonomial K π ξ ⟨A', hL.1, hξA'⟩ Cξ m hm
  rw [hCQ] at hb'
  obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.mp hb'
  exact ⟨b, hb, isUnitIn_div_of_isUnitIn_div_of_isUnitIn_div (laurentMonomial_ne_zero Cξ.e (φ b)) (laurentMonomial_ne_zero e b) hmb (hφU b)⟩

lemma apply_eq_sum_mul_apply_single {r : ℕ} {ι : Type*} (L : (Fin r → ℤ) →+ (ι → ℤ)) (b : Fin r → ℤ) (ξ : ι) :
    L b ξ = ∑ j, b j * L (Pi.single j 1) ξ := by
  have hb : b = ∑ j, b j • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, Pi.smul_apply, smul_eq_mul]
end

section
variable {k : Type u} [Field k]

theorem monomialLattice_eq_top_of_isSimpleNormalCrossingsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hCF : LogCharts.LogChartFaceIsUnitFace k) (hFP : FaceRadicalIsPrime k)
    {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K}
    (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hsnc : IsSimpleNormalCrossingsAt (pullback X π₀) R) :
    monomialLattice V (pullback X π₀) R = ⊤ := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : IsOpenIn V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C, hCQ⟩ := hsnc
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (localizationAway A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (localizationAway A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : localizationAway A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQM : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ monomials (pullback X π₀) R := fun b hb =>
    (hMonomialsMemMono K (pullback X π₀) R hPtR hπR C b hb).1
  have hQR : ∀ b ∈ C.Q, LogCharts.laurentMonomial C.e b ∈ R := fun b hb => (hQM b hb).1
  have hfin : (components V (pullback X π₀) R).Finite :=
    (strata_pullback_finite_of_isGoodOver k hB hV hI hGC hCG hMonomialDivEqUnitMulMonomial K X π₀ V hGS).subset (fun ξ hξ => ⟨hξ.1, hξ.2.2.1⟩)
  have hcomp : ∀ ξ ∈ components V (pullback X π₀) R, ∃ g ∈ monomials (pullback X π₀) ξ, ¬ IsUnitIn ξ g ∧
      (∀ m ∈ monomials (pullback X π₀) ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      ∀ a, IsUnitIn ξ (LogCharts.laurentMonomial C.e a / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) := by
    intro ξ hξ
    exact exists_monomial_generator_of_isBoundaryComponent hξ.2.2 C.gen (fun b hb => mem_monomials_pullback_of_le hB hV hI hX hπ₀ hVv hOv hR hξ.1 hξ.2.1 (hQM b hb))
  have hadd : ∀ ξ ∈ components V (pullback X π₀) R, ∀ a b, ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e (a + b)) =
      ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e b) := by
    intro ξ hξ a b
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ hξ
    apply ord_eq_of_isUnitIn_div_zpow hg hgU hall
    have e1 : LogCharts.laurentMonomial C.e (a + b) / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a) + ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e b)) =
        (LogCharts.laurentMonomial C.e a / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e a))) *
        (LogCharts.laurentMonomial C.e b / g ^ (ord (pullback X π₀) ξ (LogCharts.laurentMonomial C.e b))) := by
      rw [laurentMonomial_add, zpow_add₀ hg.2.1]; field_simp
    rw [e1]; exact isUnitIn_mul (hexp a) (hexp b)
  let lam : (Fin C.r → ℤ) →+ (components V (pullback X π₀) R → ℤ) :=
    { toFun := fun a ξ => ord (pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a)
      map_zero' := by
        funext ξ; rw [laurentMonomial_zero]; exact ord_eq_zero_of_isUnitIn (isUnitIn_one _)
      map_add' := by intro a b; funext ξ; exact hadd ξ.1 ξ.2 a b }
  have hlam : ∀ a (ξ : components V (pullback X π₀) R), lam a ξ = ord (pullback X π₀) ξ.1 (LogCharts.laurentMonomial C.e a) := fun _ _ => rfl
  have hU0 : ∀ (ξ : components V (pullback X π₀) R) a, IsUnitIn ξ.1 (LogCharts.laurentMonomial C.e a) ↔ lam a ξ = 0 := by
    intro ξ a
    obtain ⟨g, hg, hgU, hall, hexp⟩ := hcomp ξ.1 ξ.2
    constructor
    · intro h; exact ord_eq_zero_of_isUnitIn h
    · intro h; have := hexp a; rw [← hlam, h, zpow_zero, div_one] at this; exact this
  let δ : Fin C.r → (Fin C.r → ℤ) := fun i => Pi.single i 1
  have hδQ : ∀ i, δ i ∈ C.Q := fun i => (hCQ _).mpr fun j => by
    simp only [δ, Pi.single_apply]; split_ifs <;> omega
  have hnn : ∀ (ξ : components V (pullback X π₀) R) a, a ∈ C.Q → 0 ≤ lam a ξ := by
    intro ξ a ha
    obtain ⟨g, hg, hgU, -, hexp⟩ := hcomp ξ.1 ξ.2
    exact (mem_iff_zero_le_of_isUnitIn_div_zpow hg.1 hg.2.1 hgU (hexp a)).mp (ξ.2.2.1 (hQR a ha))
  have hge : ∀ (ξ : components V (pullback X π₀) R) b i, b ∈ C.Q → b i * lam (δ i) ξ ≤ lam b ξ := by
    intro ξ b i hb
    rw [apply_eq_sum_mul_apply_single lam b ξ]
    exact Finset.single_le_sum (f := fun j => b j * lam (δ j) ξ)
      (fun j _ => mul_nonneg ((hCQ b).mp hb j) (hnn ξ _ (hδQ j))) (Finset.mem_univ i)
  classical
  have hR0 : ∀ b ∈ C.Q, IsUnitIn R (LogCharts.laurentMonomial C.e b) → b = 0 := by
    intro b hb hbU
    by_contra hb0
    have h1 : LogCharts.laurentMonomial C.e b ∈ nonUnitsIn R := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨b, hb, hb0, rfl⟩)
    exact h1.2 hbU
  have hFi : ∀ i, ∃ ηi ∈ spec R, (∀ R' ∈ spec R, ((∀ b ∈ C.Q, b i ≠ 0 → ¬ IsUnitIn R' (LogCharts.laurentMonomial C.e b)) ↔ R' ≤ ηi)) ∧
      ∀ b ∈ C.Q, b i = 0 → IsUnitIn ηi (LogCharts.laurentMonomial C.e b) := by
    intro i
    let Fi : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {b | b ∈ C.Q ∧ b i = 0}
        add_mem' := by
          rintro b1 b2 ⟨h1, u1⟩ ⟨h2, u2⟩
          exact ⟨C.Q.add_mem h1 h2, by simp [u1, u2]⟩
        zero_mem' := ⟨C.Q.zero_mem, rfl⟩ }
    have hFiQ : Fi ≤ C.Q := fun b hb => hb.1
    have hFiface : ∀ b ∈ C.Q, ∀ b' ∈ C.Q, b + b' ∈ Fi → b ∈ Fi := by
      rintro b hb b' hb' ⟨-, h⟩
      have h1 := (hCQ b).mp hb i
      have h2 := (hCQ b').mp hb' i
      simp only [Pi.add_apply] at h
      exact ⟨hb, by omega⟩
    have hFiR : ∀ b ∈ C.Q, IsUnitIn R (LogCharts.laurentMonomial C.e b) → b ∈ Fi := by
      intro b hb hU; rw [hR0 b hb hU]; exact Fi.zero_mem
    obtain ⟨R'', hR''A', hRR'', hR''F⟩ :=
      hCF K (pullback X π₀) (localizationAway A s) C.r C.c C.d C.e C.Q Fi C.y C.W a₀ hL hFiQ hFiface R hRA' hFiR
    obtain ⟨ηi, hηiR, hchar⟩ := hFP K (pullback X π₀) R hPtR C Fi hFiQ hFiface
    have hR''R : R'' ∈ spec R := hB.mid hR''A' hA'R hRR''
    have hR''η : R'' ≤ ηi := (hchar R'' hR''R).mp (fun b hb hbF hU => hbF ((hR''F b hb).mp hU))
    refine ⟨ηi, hηiR, fun R' hR' => ?_, fun b hb hbi => isUnitIn_of_le hR''η ((hR''F b hb).mpr ⟨hb, hbi⟩)⟩
    rw [← hchar R' hR']
    constructor
    · intro h b hb hbF; exact h b hb (fun h0 => hbF ⟨hb, h0⟩)
    · intro h b hb hbi; exact h b hb (fun hF => hbi hF.2)
  have huniq : ∀ ξ : components V (pullback X π₀) R, ∀ i j, 1 ≤ lam (δ i) ξ → 1 ≤ lam (δ j) ξ → i = j := by
    intro ξ i j hi hj
    by_contra hij
    obtain ⟨ηi, hηiR, hchar, hunit⟩ := hFi i
    have hξR : ξ.1 ∈ spec R := (hV.gen hVv hR).mpr ⟨ξ.2.1, ξ.2.2.1⟩
    have hξη : ξ.1 ≤ ηi := (hchar ξ.1 hξR).mp (fun b hb hbi hU => by
      have h1 := hge ξ b i hb
      have h2 : 0 ≤ b i := (hCQ b).mp hb i
      have h3 := (hU0 ξ b).mp hU
      have h4 : 1 ≤ b i := by omega
      nlinarith)
    have hp := hnn ξ _ (hδQ j)
    have hq := hnn ξ _ (hδQ i)
    let d := (lam (δ j) ξ).toNat • δ i - (lam (δ i) ξ).toNat • δ j
    have hd0 : lam d ξ = 0 := by
      have e1 : lam d ξ = ((lam (δ j) ξ).toNat : ℤ) * lam (δ i) ξ - ((lam (δ i) ξ).toNat : ℤ) * lam (δ j) ξ := by
        simp only [d, map_sub, map_nsmul, Pi.sub_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
      rw [e1, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]; ring
    have hdU : IsUnitIn ηi (LogCharts.laurentMonomial C.e d) := isUnitIn_of_le hξη ((hU0 ξ d).mpr hd0)
    have hqU : IsUnitIn ηi (LogCharts.laurentMonomial C.e ((lam (δ i) ξ).toNat • δ j)) :=
      hunit _ (C.Q.nsmul_mem (hδQ j) _) (by simp [δ, Pi.single_apply, Ne.symm hij])
    have hpU : IsUnitIn ηi (LogCharts.laurentMonomial C.e ((lam (δ j) ξ).toNat • δ i)) := by
      have e1 : (lam (δ j) ξ).toNat • δ i = d + (lam (δ i) ξ).toNat • δ j := by simp [d]
      rw [e1, laurentMonomial_add]; exact isUnitIn_mul hdU hqU
    refine ((hchar ηi hηiR).mpr le_rfl) _ (C.Q.nsmul_mem (hδQ i) _) ?_ hpU
    have hδii : δ i i = 1 := by simp [δ]
    rw [Pi.smul_apply, hδii, nsmul_eq_mul, mul_one]
    omega
  have hzero : ∀ (ξ : components V (pullback X π₀) R) i j, 1 ≤ lam (δ i) ξ → j ≠ i → lam (δ j) ξ = 0 := by
    intro ξ i j hi hji
    have := hnn ξ _ (hδQ j)
    by_contra h
    exact hji (huniq ξ j i (by omega) hi)
  have hex : ∀ ξ : components V (pullback X π₀) R, ∃ i, lam (δ i) ξ = 1 := by
    intro ξ
    obtain ⟨g, hg, hgU, hall, -⟩ := hcomp ξ.1 ξ.2
    have hξA' : ξ.1 ∈ spec (localizationAway A s) := hV.chart_mem hVv hA'V ξ.2.1 (le_trans hA'R ξ.2.2.1)
    obtain ⟨a, haQ, hga⟩ := exists_isUnitIn_div_laurentMonomial_of_mem_monomials hCG hMonomialDivEqUnitMulMonomial hL hξA' hg
    have h1 : lam a ξ = 1 := by
      rw [hlam]; apply ord_eq_of_isUnitIn_div_zpow hg hgU hall
      rw [zpow_one, ← inv_div]; exact isUnitIn_inv hga
    have hterm : ∀ j, 0 ≤ a j * lam (δ j) ξ := fun j => mul_nonneg ((hCQ a).mp haQ j) (hnn ξ _ (hδQ j))
    rw [apply_eq_sum_mul_apply_single lam a ξ] at h1
    obtain ⟨j, hj⟩ : ∃ j, 1 ≤ a j * lam (δ j) ξ := by
      by_contra hno
      push Not at hno
      have : ∑ j, a j * lam (δ (j)) ξ = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (by have := hno j; omega) (hterm j)
      change ∑ j, a j * lam (Pi.single j 1) ξ = 1 at h1
      change ∑ j, a j * lam (Pi.single j 1) ξ = 0 at this
      omega
    have haj : 0 ≤ a j := (hCQ a).mp haQ j
    have hLj : 1 ≤ lam (δ j) ξ := by
      by_contra h; push Not at h
      have := hnn ξ _ (hδQ j)
      nlinarith
    have hsum1 : ∑ k, a k * lam (δ k) ξ = a j * lam (δ j) ξ :=
      Finset.sum_eq_single j (fun k _ hk => by rw [hzero ξ j k hLj hk, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h)
    change ∑ k, a k * lam (Pi.single k 1) ξ = 1 at h1
    change ∑ k, a k * lam (Pi.single k 1) ξ = a j * lam (Pi.single j 1) ξ at hsum1
    rw [hsum1] at h1
    refine ⟨j, ?_⟩
    change lam (Pi.single j 1) ξ = 1
    change 1 ≤ lam (Pi.single j 1) ξ at hLj
    have ha1 : 1 ≤ a j := by
      by_contra h; push Not at h
      have : a j = 0 := by omega
      rw [this, zero_mul] at h1; exact absurd h1 (by norm_num)
    nlinarith
  have hnuξ : ∀ (ξ : components V (pullback X π₀) R) i, 1 ≤ lam (δ i) ξ → ∀ b ∈ C.Q, (IsUnitIn ξ.1 (LogCharts.laurentMonomial C.e b) ↔ b i = 0) := by
    intro ξ i hi b hb
    rw [hU0 ξ b, apply_eq_sum_mul_apply_single lam b ξ]
    have hsum1 : ∑ k, b k * lam (δ k) ξ = b i * lam (δ i) ξ :=
      Finset.sum_eq_single i (fun k _ hk => by rw [hzero ξ i k hi hk, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)
    change ∑ k, b k * lam (Pi.single k 1) ξ = _ ↔ _
    change ∑ k, b k * lam (Pi.single k 1) ξ = b i * lam (Pi.single i 1) ξ at hsum1
    change 1 ≤ lam (Pi.single i 1) ξ at hi
    rw [hsum1]
    constructor
    · intro h; rcases mul_eq_zero.mp h with h | h
      · exact h
      · omega
    · intro h; rw [h, zero_mul]
  have hsame : ∀ ξ ξ' : components V (pullback X π₀) R, ∀ i, 1 ≤ lam (δ i) ξ → 1 ≤ lam (δ i) ξ' → ξ'.1 ≤ ξ.1 := by
    intro ξ ξ' i hi hi'
    obtain ⟨ηi, hηiR, hchar, -⟩ := hFi i
    have hR' : ∀ ζ : components V (pullback X π₀) R, 1 ≤ lam (δ i) ζ → ζ.1 ≤ ηi := by
      intro ζ hζ
      have hζR : ζ.1 ∈ spec R := (hV.gen hVv hR).mpr ⟨ζ.2.1, ζ.2.2.1⟩
      exact (hchar ζ.1 hζR).mp (fun b hb hbi hU => hbi ((hnuξ ζ i hζ b hb).mp hU))
    have hηξ : ηi ≤ ξ.1 := le_of_isStratum_of_not_isUnitIn_laurentMonomial hB hV hCG hMonomialDivEqUnitMulMonomial hVv hL hA'V ξ.2.1 (le_trans hA'R ξ.2.2.1) ξ.2.2.2.1
      (hB.mid hηiR ξ.2.2.1 (hR' ξ hi)) (fun b hb hnu => (hchar ηi hηiR).mpr le_rfl b hb
        (fun h0 => hnu ((hnuξ ξ i hi b hb).mpr h0)))
    exact le_trans (hR' ξ' hi') hηξ
  have hsingle : ∀ ξ : components V (pullback X π₀) R, Pi.single ξ 1 ∈ monomialLattice V (pullback X π₀) R := by
    intro ξ
    obtain ⟨i, hi⟩ := hex ξ
    have hL1 : lam (δ i) = Pi.single ξ 1 := by
      funext ξ'
      by_cases h : ξ' = ξ
      · subst h; rw [Pi.single_eq_same]; exact hi
      · rw [Pi.single_eq_of_ne h]
        by_contra hne
        have h1 : 1 ≤ lam (δ i) ξ' := by have := hnn ξ' _ (hδQ i); omega
        have h2 : 1 ≤ lam (δ i) ξ := by rw [hi]
        exact h (Subtype.ext (le_antisymm (hsame ξ ξ' i h2 h1) (hsame ξ' ξ i h1 h2)))
    rw [← hL1]
    exact AddSubgroup.subset_closure ⟨LogCharts.laurentMonomial C.e (δ i), hQM _ (hδQ i), rfl⟩
  rw [eq_top_iff]
  intro f _
  have := hfin.fintype
  have hf : f = ∑ ξ, f ξ • (Pi.single ξ 1 : components V (pullback X π₀) R → ℤ) := by
    ext ξ; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact AddSubgroup.sum_mem _ fun ξ _ => AddSubgroup.zsmul_mem _ (hsingle ξ) _
end
end BoundaryValuations
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end MonomialLatticeOfSimpleNormalCrossings

section SimpleNormalCrossingsMonomialLattice

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable (k : Type u) [Field k]

theorem isSimpleNormalCrossingsAt_iff_monomialLattice_eq_top (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hCG : LogCharts.LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : LogCharts.MonomialsMemMono k) (hNoFreeParamsAtMonomialPoint : LogCharts.NoFreeParamsAtMonomialPoint k) (hKr : KrullProperty k) (hCF : LogCharts.LogChartFaceIsUnitFace k)
    (hFP : FaceRadicalIsPrime k) (hUnitExponentMemUnitFace : LogCharts.LogChartUnitExponentMemUnitFace k) (hSI : LogCharts.SncIffFreeMonoid k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
      ∀ R ∈ V, (IsSimpleNormalCrossingsAt (pullback X π₀) R ↔ monomialLattice V (pullback X π₀) R = ⊤) := by
  intro K _ _ X π₀ V hGS R hR
  refine ⟨?_, ?_⟩
  · exact BoundaryValuations.monomialLattice_eq_top_of_isSimpleNormalCrossingsAt hB hV hI hGC hCG hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hCF hFP hGS hR
  · exact BoundaryValuations.isSimpleNormalCrossingsAt_of_monomialLattice_eq_top hB hV hI hGC hCG hMonomialDivisorEqUnitMulMonomial hMonomialsMemMono hNoFreeParamsAtMonomialPoint hKr hUnitExponentMemUnitFace hSI hGS hR
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end SimpleNormalCrossingsMonomialLattice
