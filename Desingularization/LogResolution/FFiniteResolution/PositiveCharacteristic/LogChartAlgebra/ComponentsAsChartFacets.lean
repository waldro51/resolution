module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitFaceProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialGenerator
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DvrUniformizerPower
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PositiveWeightMonomial

@[expose] public section

section LocalDivisibilityGeneralization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]
structure LocalDivisibilityGeneralization : Prop where
  div : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K), IsGoodOver X π₀ V →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ monomials (pullback X π₀) R', ∃ m ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' / m)
theorem LocalToricProperties.localDivisibilityGeneralization {k : Type u} [Field k] (h : LocalToricProperties k) : LocalDivisibilityGeneralization k := ⟨h.div, h.gen⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end LocalDivisibilityGeneralization

section FacetFunctionalOrder

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_sub_eq_of_mem_closure {r : ℕ} {S : Set (Fin r → ℤ)} (h0 : (0 : Fin r → ℤ) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {x : Fin r → ℤ} (hx : x ∈ AddSubgroup.closure S) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, x = s₁ - s₂ := by
  refine AddSubgroup.closure_induction (p := fun x _ => ∃ s₁ ∈ S, ∃ s₂ ∈ S, x = s₁ - s₂)
    (fun x hx => ⟨x, hx, 0, h0, by simp⟩) ⟨0, h0, 0, h0, by simp⟩ ?_ ?_ hx
  · rintro x y - - ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, hadd a ha c hc, b + d, hadd b hb d hd, by abel⟩
  · rintro x - ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by abel⟩

theorem exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (x : Fin r → ℤ) : ∃ c₁ ∈ Q, ∃ c₂ ∈ Q, x = c₁ - c₂ := by
  have hx : x ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
    rw [hQ]; exact AddSubgroup.mem_top x
  exact exists_sub_eq_of_mem_closure Q.zero_mem (fun _ ha _ hb => Q.add_mem ha hb) hx

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (MonomialNonUnits.laurentMonomial_ne_zero e b), ← MonomialNonUnits.laurentMonomial_add, sub_add_cancel]

theorem laurentMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul, zpow_natCast, MonomialNonUnits.laurentMonomial_nsmul]
  · rw [neg_smul, natCast_zsmul, zpow_neg, zpow_natCast, ← MonomialNonUnits.laurentMonomial_nsmul]
    apply eq_inv_of_mul_eq_one_left
    rw [← MonomialNonUnits.laurentMonomial_add, neg_add_cancel, MonomialNonUnits.laurentMonomial_zero]

theorem isUnitIn_iff_of_isUnitIn_div {R P : Subalgebra k K} (hle : R ≤ P) {x y : K} (hy : y ≠ 0) (h : IsUnitIn R (x / y)) :
    IsUnitIn P x ↔ IsUnitIn P y := by
  have hP := BoundaryComponents.isUnitIn_of_le hle h
  constructor
  · intro hx
    have hx0 : x ≠ 0 := hx.2.1
    have hyx : y = (x / y)⁻¹ * x := by
      field_simp
    rw [hyx]
    exact BoundaryComponents.isUnitIn_mul (BoundaryComponents.isUnitIn_inv hP) hx
  · intro hy'
    have hxy : x = (x / y) * y := by field_simp
    rw [hxy]
    exact BoundaryComponents.isUnitIn_mul hP hy'

variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_sub_eq_of_isUnitIn_laurentMonomial (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (h : IsLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ spec A)
    {b : Fin r → ℤ} (hb : IsUnitIn P (laurentMonomial e b)) :
    ∃ f₁ ∈ Q, ∃ f₂ ∈ Q, IsUnitIn P (laurentMonomial e f₁) ∧ IsUnitIn P (laurentMonomial e f₂) ∧ b = f₁ - f₂ := by
  have hcl := hUnitExponentMemUnitFace K π A r c d e Q y W a₀ h P hP b hb
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := exists_sub_eq_of_mem_closure (S := {b | b ∈ Q ∧ IsUnitIn P (laurentMonomial e b)})
    ⟨Q.zero_mem, by rw [MonomialNonUnits.laurentMonomial_zero]; exact BoundaryComponents.isUnitIn_one P⟩
    (fun a ha b hb => ⟨Q.add_mem ha.1 hb.1, by rw [MonomialNonUnits.laurentMonomial_add]; exact BoundaryComponents.isUnitIn_mul ha.2 hb.2⟩) hcl
  exact ⟨f₁, hf₁.1, f₂, hf₂.1, hf₁.2, hf₂.2, rfl⟩

theorem laurentMonomial_mem (h : IsLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) : laurentMonomial e a ∈ P :=
  MonomialIdeals.le_of_mem_spec hP (MonomialIdeals.laurentMonomial_mem_of_isLogChart h ha)

theorem exists_isUnitIn_laurentMonomial_div_zpow (h : IsLogChart π A e Q y W a₀) (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K} (hξ : ξ ∈ spec A)
    {g : K} (hg : BoundaryComponents.IsMonomialGenerator π ξ g) (a : Fin r → ℤ) : ∃ n : ℤ, IsUnitIn ξ (laurentMonomial e a / g ^ n) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top h.2.2.2.1 a
  obtain ⟨n₁, hn₁⟩ := hg.2.2 _ (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξ (hπ ξ) hc₁)
  obtain ⟨n₂, hn₂⟩ := hg.2.2 _ (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξ (hπ ξ) hc₂)
  refine ⟨(n₁ : ℤ) - n₂, ?_⟩
  have hg0 := BoundaryComponents.ne_zero_of_isMonomialGenerator hg
  have h1 := MonomialNonUnits.laurentMonomial_ne_zero e c₁
  have h2 := MonomialNonUnits.laurentMonomial_ne_zero e c₂
  have key : laurentMonomial e (c₁ - c₂) / g ^ ((n₁ : ℤ) - n₂) = (laurentMonomial e c₁ / g ^ n₁) / (laurentMonomial e c₂ / g ^ n₂) := by
    rw [laurentMonomial_sub, zpow_sub₀ hg0, zpow_natCast, zpow_natCast]
    field_simp
  rw [key]
  exact BoundaryComponents.isUnitIn_div hn₁ hn₂

theorem ord_laurentMonomial_add (h : IsLogChart π A e Q y W a₀) (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K}
    (hξ : ξ ∈ spec A) {g : K} (hg : BoundaryComponents.IsMonomialGenerator π ξ g) (a b : Fin r → ℤ) :
    ord π ξ (laurentMonomial e (a + b)) = ord π ξ (laurentMonomial e a) + ord π ξ (laurentMonomial e b) := by
  obtain ⟨n, hn⟩ := exists_isUnitIn_laurentMonomial_div_zpow h hπ hξ hg a
  obtain ⟨m, hm⟩ := exists_isUnitIn_laurentMonomial_div_zpow h hπ hξ hg b
  rw [BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg hn, BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg hm, BoundaryComponents.ord_eq_of_isUnitIn_div_zpow (n := n + m) hg]
  have hg0 := BoundaryComponents.ne_zero_of_isMonomialGenerator hg
  have key : laurentMonomial e (a + b) / g ^ (n + m) = (laurentMonomial e a / g ^ n) * (laurentMonomial e b / g ^ m) := by
    rw [MonomialNonUnits.laurentMonomial_add, zpow_add₀ hg0]; field_simp
  rw [key]
  exact BoundaryComponents.isUnitIn_mul hn hm

theorem exists_isFacetFunctional_ord_eq (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (h : IsLogChart π A e Q y W a₀)
    (hπ : ∀ P, π P ⊆ P) {ξ : Subalgebra k K} (hξ : ξ ∈ spec A) (hc : IsBoundaryComponent π ξ) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧ (∀ a ∈ Q, IsUnitIn ξ (laurentMonomial e a) → φ a = 0) ∧
      ∀ a, ord π ξ (laurentMonomial e a) = φ a := by
  obtain ⟨g, hg⟩ := BoundaryComponents.exists_isMonomialGenerator_of_isBoundaryComponent hc
  refine ⟨AddMonoidHom.mk' (fun a => ord π ξ (laurentMonomial e a)) (ord_laurentMonomial_add h hπ hξ hg), ⟨?_, ?_, ?_⟩, ?_,
    fun a => rfl⟩
  · intro a ha
    obtain ⟨n, -, hn⟩ := BoundaryComponents.exists_isUnitIn_div_pow_and_ord_eq_of_mem_monomials hg (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξ (hπ ξ) ha)
    show 0 ≤ ord π ξ (laurentMonomial e a)
    rw [hn]
    exact Int.natCast_nonneg n
  · obtain ⟨a, ha, hu⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hξ hg.1
    refine ⟨a, ha, ?_⟩
    show ord π ξ (laurentMonomial e a) = 1
    apply BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg
    have key : laurentMonomial e a / g ^ (1 : ℤ) = (g / laurentMonomial e a)⁻¹ := by rw [zpow_one, inv_div]
    rw [key]
    exact BoundaryComponents.isUnitIn_inv hu
  · intro b hb
    change ord π ξ (laurentMonomial e b) = 0 at hb
    obtain ⟨n, hn⟩ := exists_isUnitIn_laurentMonomial_div_zpow h hπ hξ hg b
    have hn0 : n = 0 := by rw [← BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg hn, hb]
    rw [hn0, zpow_zero, div_one] at hn
    obtain ⟨f₁, hf₁, f₂, hf₂, hu₁, hu₂, rfl⟩ := exists_sub_eq_of_isUnitIn_laurentMonomial hUnitExponentMemUnitFace h hξ hn
    exact ⟨f₁, hf₁, f₂, hf₂, BoundaryValuations.ord_eq_zero_of_isUnitIn hu₁, BoundaryValuations.ord_eq_zero_of_isUnitIn hu₂, rfl⟩
  · intro a _ hu
    exact BoundaryValuations.ord_eq_zero_of_isUnitIn hu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals

end FacetFunctionalOrder

section MonomialGeneratorUniqueness

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_not_isUnitIn_isMonomialGenerator (hL : LocalDivisibilityGeneralization k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hGS : IsGoodOver X π₀ V)
    {ξ η : Subalgebra k K} (hξV : ξ ∈ V) (hc : IsBoundaryComponent (pullback X π₀) ξ) (hηV : η ∈ V) (hle : ξ ≤ η)
    {g : K} (hg : BoundaryComponents.IsMonomialGenerator (pullback X π₀) ξ g) (hgη : ¬ IsUnitIn η g) : η ≤ ξ := by
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hL.gen K X π₀ V hGS ξ hξV η hηV hle
  obtain ⟨n, hn, hord⟩ := BoundaryComponents.exists_isUnitIn_div_pow_and_ord_eq_of_mem_monomials hg hm
  apply (hmc ξ ⟨hξV, le_rfl, hc⟩).2
  rw [hord]
  have hg0 := BoundaryComponents.ne_zero_of_isMonomialGenerator hg
  have hm0 : m ≠ 0 := hm.2.1
  have hu : IsUnitIn η (g ^ (n : ℤ)) := by
    have hx : g ^ (n : ℤ) = m / (m / g ^ n) := by
      rw [zpow_natCast]; field_simp
    rw [hx]; exact BoundaryComponents.isUnitIn_div hmu (BoundaryComponents.isUnitIn_of_le hle hn)
  have hz := BoundaryComponents.eq_zero_of_isUnitIn_zpow (hle hg.1.1) hgη hu
  exact_mod_cast hz

variable {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
  {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem eq_of_isUnitIn_laurentMonomial_iff (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hL : LocalDivisibilityGeneralization k) (hFP : FaceRadicalIsPrime k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V) (h : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ spec A) {ξ₁ ξ₂ : Subalgebra k K} (h₁ : ξ₁ ∈ components V (pullback X π₀) R)
    (h₂ : ξ₂ ∈ components V (pullback X π₀) R) (hu : ∀ a ∈ Q, (IsUnitIn ξ₁ (laurentMonomial e a) ↔ IsUnitIn ξ₂ (laurentMonomial e a))) : ξ₁ = ξ₂ := by
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  obtain ⟨C, φR, -, hCQ, -, hrat, -⟩ := hCG K (pullback X π₀) A r c d e Q y W a₀ h R hR
  have hCR : ∀ b ∈ C.Q, laurentMonomial C.e b ∈ R := fun b hb => MonomialNonUnits.laurentMonomial_mem_of_mem_monoid C hb
  let FC : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {b | b ∈ C.Q ∧ IsUnitIn ξ₁ (laurentMonomial C.e b)}
      add_mem' := fun {a b} ha hb => ⟨C.Q.add_mem ha.1 hb.1, by
        rw [MonomialNonUnits.laurentMonomial_add]; exact BoundaryComponents.isUnitIn_mul ha.2 hb.2⟩
      zero_mem' := ⟨C.Q.zero_mem, by rw [MonomialNonUnits.laurentMonomial_zero]; exact BoundaryComponents.isUnitIn_one _⟩ }
  have hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ FC → a ∈ FC := by
    intro a ha b hb hab
    refine ⟨ha, ?_⟩
    have h2 : IsUnitIn ξ₁ (laurentMonomial C.e a * laurentMonomial C.e b) := by rw [← MonomialNonUnits.laurentMonomial_add]; exact hab.2
    exact BoundaryComponents.isUnitIn_left_of_mul_of_mem (h₁.2.1 (hCR a ha)) (h₁.2.1 (hCR b hb)) h2
  obtain ⟨η, hηR, hηiff⟩ := hFP K (pullback X π₀) R ⟨A, h.1, hR⟩ C FC (fun b hb => hb.1) hface
  have hηV : η ∈ V := ((hVar.gen hV hRV).1 hηR).1
  have hRη : R ≤ η := ((hVar.gen hV hRV).1 hηR).2
  have htr : ∀ P, R ≤ P → ∀ a, (IsUnitIn P (laurentMonomial e a) ↔ IsUnitIn P (laurentMonomial C.e (φR a))) := fun P hP a =>
    isUnitIn_iff_of_isUnitIn_div hP (MonomialNonUnits.laurentMonomial_ne_zero _ _) (hrat a)
  have hmap : ∀ b ∈ C.Q, ∃ a ∈ Q, φR a = b := by
    intro b hb; rw [hCQ] at hb; exact AddSubmonoid.mem_map.mp hb
  have key : ∀ ξ ∈ components V (pullback X π₀) R, (∀ a ∈ Q, (IsUnitIn ξ₁ (laurentMonomial e a) ↔ IsUnitIn ξ (laurentMonomial e a))) → ξ = η := by
    intro ξ hξ hξu
    have hξspec : ξ ∈ spec R := (hVar.gen hV hRV).2 ⟨hξ.1, hξ.2.1⟩
    have hξA : ξ ∈ spec A := MonomialIdeals.mem_spec_of_le_of_mem hB hVar hV hR hRV hξ.1 hξ.2.1
    have hξη : ξ ≤ η := by
      apply (hηiff ξ hξspec).1
      intro b hb hbF hbu
      obtain ⟨a, ha, rfl⟩ := hmap b hb
      have h1 : IsUnitIn ξ (laurentMonomial e a) := (htr ξ hξ.2.1 a).2 hbu
      exact hbF ⟨hb, (htr ξ₁ h₁.2.1 a).1 ((hξu a ha).2 h1)⟩
    obtain ⟨g, hg⟩ := BoundaryComponents.exists_isMonomialGenerator_of_isBoundaryComponent hξ.2.2
    obtain ⟨a, ha, hga⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hξA hg.1
    have hηle : η ≤ ξ := by
      refine le_of_not_isUnitIn_isMonomialGenerator hL hGS hξ.1 hξ.2.2 hηV hξη hg ?_
      intro hgη
      have hau : IsUnitIn η (laurentMonomial e a) := (isUnitIn_iff_of_isUnitIn_div hξη (MonomialNonUnits.laurentMonomial_ne_zero _ _) hga).1 hgη
      have hnot := (hηiff η hηR).2 le_rfl (φR a) (by rw [hCQ]; exact AddSubmonoid.mem_map_of_mem φR ha)
      apply hnot ?_ ((htr η hRη a).1 hau)
      intro hF
      have h1 : IsUnitIn ξ (laurentMonomial e a) := (hξu a ha).1 ((htr ξ₁ h₁.2.1 a).2 hF.2)
      exact hg.2.1 ((isUnitIn_iff_of_isUnitIn_div le_rfl (MonomialNonUnits.laurentMonomial_ne_zero _ _) hga).2 h1)
    exact le_antisymm hξη hηle
  rw [key ξ₁ h₁ (fun a _ => Iff.rfl), key ξ₂ h₂ hu]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals

end MonomialGeneratorUniqueness

section FacetFunctionalComponent

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isUnitIn_div_pow_of_isFacetFunctional {P : Subalgebra k K} {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    {a₁ : Fin r → ℤ} (ha₁ : φ a₁ = 1) (hP : ∀ a ∈ Q, φ a = 0 → IsUnitIn P (laurentMonomial e a)) (a : Fin r → ℤ) :
    IsUnitIn P (laurentMonomial e a / laurentMonomial e a₁ ^ (φ a)) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, h₁, h₂, hb⟩ := hφ.2.2 (a - φ a • a₁)
    (by rw [map_sub, map_zsmul, ha₁, smul_eq_mul, mul_one, sub_self])
  have : laurentMonomial e a / laurentMonomial e a₁ ^ (φ a) = laurentMonomial e f₁ / laurentMonomial e f₂ := by
    rw [← laurentMonomial_zsmul, ← laurentMonomial_sub, ← laurentMonomial_sub, hb]
  rw [this]; exact BoundaryComponents.isUnitIn_div (hP f₁ hf₁ h₁) (hP f₂ hf₂ h₂)

theorem laurentMonomial_mem_monomials_of_mem (h : IsLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ spec A) (hπ : π P ⊆ P)
    {b : Fin r → ℤ} (hb : laurentMonomial e b ∈ P) : laurentMonomial e b ∈ monomials π P := by
  have hAP := MonomialIdeals.le_of_mem_spec hP
  have hc := h
  obtain ⟨-, -, -, hcl, -, -, -, hn, hrad⟩ := hc
  refine ⟨hb, MonomialNonUnits.laurentMonomial_ne_zero e b, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn P (π P) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad P hP] at hf'
  obtain ⟨hfP, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top hcl b
  obtain ⟨m, hm⟩ := hn c₁ hc₁
  have ht : laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂ ∈ P :=
    mul_mem (hAP (MonomialIdeals.laurentMonomial_mem_of_isLogChart h hm)) (hAP (MonomialIdeals.laurentMonomial_mem_of_isLogChart h hc₂))
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e (c₁ - c₂) * (laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂) := by
    rw [← MonomialNonUnits.laurentMonomial_add, ← MonomialNonUnits.laurentMonomial_add]; congr 1; abel
  refine ⟨hfP, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, ht⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * (laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂)) * laurentMonomial e (c₁ - c₂) = _
  rw [mul_pow, ← MonomialNonUnits.laurentMonomial_nsmul, hsplit]
  ring

variable {X V : BirationalSpace k K} {π₀ : IdealSheaf k K}

theorem exists_mem_components_ord_eq_of_isFacetFunctional (hB : SubalgebraSpecProperties k) (hK : KrullProperty k) (hCF : LogChartFaceIsUnitFace k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hGS : IsGoodOver X π₀ V) (h : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ spec A) (φ : (Fin r → ℤ) →+ ℤ) (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hφR : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → φ a = 0) :
    ∃ ξ ∈ components V (pullback X π₀) R, ∀ a, ord (pullback X π₀) ξ (laurentMonomial e a) = φ a := by
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  have hnn := hφ.1
  obtain ⟨a₁, ha₁Q, ha₁⟩ := hφ.2.1
  let Fm : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | a ∈ Q ∧ φ a = 0}
      add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨Q.zero_mem, map_zero φ⟩ }
  have hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fm → a ∈ Fm := by
    intro a ha b hb hab
    have h1 := hnn a ha
    have h2 := hnn b hb
    have h3 : φ a + φ b = 0 := by rw [← map_add]; exact hab.2
    exact ⟨ha, by omega⟩
  obtain ⟨R', hR'A, hRR', hR'u⟩ := hCF K (pullback X π₀) A r c d e Q Fm y W a₀ h (fun a ha => ha.1) hface R hR
    (fun a ha hu => ⟨ha, hφR a ha hu⟩)
  have hnot' : ¬ IsUnitIn R' (laurentMonomial e a₁) := fun hu => by
    have := ((hR'u a₁ ha₁Q).1 hu).2; rw [ha₁] at this; exact one_ne_zero this
  obtain ⟨ξ, hξR', hdvr, hnot⟩ := hK.ex ⟨A, h.1, hR'A⟩ ⟨laurentMonomial_mem h hR'A ha₁Q, hnot'⟩
    (MonomialNonUnits.laurentMonomial_ne_zero e a₁)
  have hξA : ξ ∈ spec A := hB.trans hR'A hξR'
  have hR'ξ : R' ≤ ξ := MonomialIdeals.le_of_mem_spec hξR'
  have hξV := hAV hξA
  have hUξ : ∀ a ∈ Q, φ a = 0 → IsUnitIn ξ (laurentMonomial e a) := fun a ha h0 =>
    BoundaryComponents.isUnitIn_of_le hR'ξ ((hR'u a ha).2 ⟨ha, h0⟩)
  have hrat := isUnitIn_div_pow_of_isFacetFunctional hφ ha₁ hUξ
  have hgM : laurentMonomial e a₁ ∈ monomials (pullback X π₀) ξ := MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξA (hπ ξ) ha₁Q
  have hg : BoundaryComponents.IsMonomialGenerator (pullback X π₀) ξ (laurentMonomial e a₁) := by
    refine ⟨hgM, hnot, fun m hm => ?_⟩
    obtain ⟨a, ha, hu⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hξA hm
    have hφn : φ a = ((φ a).toNat : ℤ) := (Int.toNat_of_nonneg (hnn a ha)).symm
    refine ⟨(φ a).toNat, ?_⟩
    have h2 := hrat a
    rw [hφn, zpow_natCast] at h2
    have : m / laurentMonomial e a₁ ^ (φ a).toNat = (m / laurentMonomial e a) * (laurentMonomial e a / laurentMonomial e a₁ ^ (φ a).toNat) := by
      have := MonomialNonUnits.laurentMonomial_ne_zero e a
      have := MonomialNonUnits.laurentMonomial_ne_zero e a₁
      field_simp
    rw [this]; exact BoundaryComponents.isUnitIn_mul hu h2
  have hcomp : IsBoundaryComponent (pullback X π₀) ξ := by
    refine ⟨⟨hGS.2.2.2.2 ξ hξV, ?_⟩, laurentMonomial e a₁, hg.1, hg.2.1, hg.2.2⟩
    have := hdvr
    have h1 := BoundaryValuations.nonUnitsIn_subset_radicalIn_of_isDiscreteValuationRing hB (ξ := ξ) (f := laurentMonomial e a₁) ⟨hgM.1, hnot⟩ (MonomialNonUnits.laurentMonomial_ne_zero e a₁)
    exact h1.trans (BoundaryValuations.radicalIn_mono (Set.singleton_subset_iff.mpr ⟨⟨hgM.1, hnot⟩, hgM⟩))
  exact ⟨ξ, ⟨hξV, hRR'.trans hR'ξ, hcomp⟩, fun a => BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg (hrat a)⟩

theorem exists_sub_eq_of_ord_nonneg (hVar : VarietyProperties k) (hB : SubalgebraSpecProperties k) (hL : LocalDivisibilityGeneralization k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V) (h : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ spec A) (a : Fin r → ℤ)
    (hpos : ∀ ξ ∈ components V (pullback X π₀) R, 0 ≤ ord (pullback X π₀) ξ (laurentMonomial e a)) :
    ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, IsUnitIn R (laurentMonomial e a₂) ∧ a = a₁ - a₂ := by
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top h.2.2.2.1 a
  have hm₁ := MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hR (hπ R) hc₁
  have hm₂ := MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hR (hπ R) hc₂
  have hdiv := (hL.div K X π₀ V hGS R hRV (laurentMonomial e c₂) hm₂ (laurentMonomial e c₁) hm₁).2 (fun ξ hξ => by
    have hξA : ξ ∈ spec A := MonomialIdeals.mem_spec_of_le_of_mem hB hVar hV hR hRV hξ.1 hξ.2.1
    obtain ⟨g, hg⟩ := BoundaryComponents.exists_isMonomialGenerator_of_isBoundaryComponent hξ.2.2
    have hadd := ord_laurentMonomial_add h hπ hξA hg (c₁ - c₂) c₂
    rw [sub_add_cancel] at hadd
    have := hpos ξ hξ
    linarith)
  have hmem : laurentMonomial e (c₁ - c₂) ∈ R := by rw [laurentMonomial_sub]; exact hdiv
  obtain ⟨a', ha', hu⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hR (laurentMonomial_mem_monomials_of_mem h hR (hπ R) hmem)
  rw [← laurentMonomial_sub] at hu
  obtain ⟨f₁, hf₁, f₂, hf₂, -, hu₂, hdiff⟩ := exists_sub_eq_of_isUnitIn_laurentMonomial hUnitExponentMemUnitFace h hR hu
  refine ⟨a' + f₁, Q.add_mem ha' hf₁, f₂, hf₂, hu₂, ?_⟩
  rw [add_sub_assoc, ← hdiff]; abel

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals

end FacetFunctionalComponent

section ComponentsAsChartFacets

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

theorem componentsEqChartFacets (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hL : LocalDivisibilityGeneralization k) (hFP : FaceRadicalIsPrime k)
    (hK : KrullProperty k) (hCF : LogChartFaceIsUnitFace k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) :
    ComponentsEqChartFacets k := by
  intro K _ _ X π₀ V A r c d e Q y W a₀ hGS h hAV R hR
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  have hA : ∀ ξ ∈ components V (pullback X π₀) R, ξ ∈ spec A := fun ξ hξ =>
    MonomialIdeals.mem_spec_of_le_of_mem hB hVar hV hR hRV hξ.1 hξ.2.1
  refine ⟨fun ξ hξ => ?_, fun φ hφ hφR => FacetFunctionals.exists_mem_components_ord_eq_of_isFacetFunctional hB hK hCF hCG hMonomialDivisorEqUnitMulMonomial hGS h hAV hR φ hφ hφR,
    fun ξ₁ h₁ ξ₂ h₂ heq => ?_, fun a ha => FacetFunctionals.exists_sub_eq_of_ord_nonneg hVar hB hL hUnitExponentMemUnitFace hCG hMonomialDivisorEqUnitMulMonomial hGS h hAV hR a ha⟩
  · obtain ⟨φ, hφ, hφu, hord⟩ := FacetFunctionals.exists_isFacetFunctional_ord_eq hUnitExponentMemUnitFace hCG hMonomialDivisorEqUnitMulMonomial h hπ (hA ξ hξ) hξ.2.2
    exact ⟨φ, hφ, fun a ha hu => hφu a ha (BoundaryComponents.isUnitIn_of_le hξ.2.1 hu), hord⟩
  · apply FacetFunctionals.eq_of_isUnitIn_laurentMonomial_iff hB hVar hL hFP hCG hMonomialDivisorEqUnitMulMonomial hGS h hAV hR h₁ h₂
    intro a ha
    have hiff : ∀ ξ ∈ components V (pullback X π₀) R,
        (IsUnitIn ξ (laurentMonomial e a) ↔ ord (pullback X π₀) ξ (laurentMonomial e a) = 0) := fun ξ hξ =>
      ⟨BoundaryValuations.ord_eq_zero_of_isUnitIn, BoundaryValuations.isUnitIn_of_ord_eq_zero hξ.2.2 (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h (hA ξ hξ) (hπ ξ) ha)⟩
    rw [hiff ξ₁ h₁, hiff ξ₂ h₂, heq a]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end ComponentsAsChartFacets
