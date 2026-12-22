module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarIdealMonomial

@[expose] public section

section CoherentIdealMonomials

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem isOpenIn_self {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) : IsOpenIn V V := by
  obtain ⟨⟨s, -, -, hs, hVeq⟩, -⟩ := hV
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hVeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  refine ⟨A, hs A hA, hRA, ?_⟩
  rw [hVeq]
  exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA

theorem subset_of_isCoherentIdeal {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) {R : Subalgebra k K}
    (hR : R ∈ X) : π₀ R ⊆ R := by
  obtain ⟨-, hop⟩ := isOpenIn_self hX
  obtain ⟨A, hA, hRA, hAX⟩ := hop R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  exact spanIn_subset_self (hSA.trans (le_of_mem_spec hRA))

theorem pullback_subset {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    pullback X π₀ R ⊆ R := by
  apply spanIn_subset_self
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (subset_of_isCoherentIdeal hX hπ hR₀ hf)

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact LocalSubalgebras.IsUnitIn.mul hx (LocalSubalgebras.IsUnitIn.inv hy)

section
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem laurentMonomial_mem_of_isLogChart (h : IsLogChart π A e Q y W a₀) {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ A := by
  obtain ⟨-, -, -, -, ⟨-, hle, -⟩, -⟩ := h
  exact hle (Or.inl (Or.inl ⟨a, ha, rfl⟩))

theorem laurentMonomial_mem_monomials_of_isLogChart (h : IsLogChart π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) (hπ : π R ⊆ R)
    {a : Fin r → ℤ} (ha : a ∈ Q) : laurentMonomial e a ∈ monomials π R := by
  have hAR := le_of_mem_spec hR
  have hc := h
  obtain ⟨-, -, -, -, -, -, -, hn, hrad⟩ := hc
  refine ⟨hAR (laurentMonomial_mem_of_isLogChart h ha), MonomialNonUnits.laurentMonomial_ne_zero e a, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn R (π R) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad R hR] at hf'
  obtain ⟨hfR, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨m, hm⟩ := hn a ha
  have hb : laurentMonomial e (m • a₀ - a) ∈ R := hAR (laurentMonomial_mem_of_isLogChart h hm)
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e a * laurentMonomial e (m • a₀ - a) := by
    rw [← MonomialNonUnits.laurentMonomial_add]; congr 1; abel
  refine ⟨hfR, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, hb⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by
    rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * laurentMonomial e (m • a₀ - a)) * laurentMonomial e a = _
  rw [mul_pow, ← MonomialNonUnits.laurentMonomial_nsmul, hsplit]
  ring

theorem exists_mem_isUnitIn_div_laurentMonomial (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (h : IsLogChart π A e Q y W a₀) {R : Subalgebra k K}
    (hR : R ∈ spec A) {m : K} (hm : m ∈ monomials π R) : ∃ a ∈ Q, IsUnitIn R (m / laurentMonomial e a) := by
  have hpt : IsPoint R := ⟨A, h.1, hR⟩
  obtain ⟨C, φ, -, hCQ, -, hratio, -⟩ := hCG K π A r c d e Q y W a₀ h R hR
  obtain ⟨b, hb, hu⟩ := hMonomialDivisorEqUnitMulMonomial K π R hpt C m hm
  rw [hCQ] at hb
  obtain ⟨a, ha, rfl⟩ := AddSubmonoid.mem_map.mp hb
  refine ⟨a, ha, ?_⟩
  have h1 := isUnitIn_div hu (hratio a)
  have hne1 : laurentMonomial C.e (φ a) ≠ 0 := MonomialNonUnits.laurentMonomial_ne_zero _ _
  have hne2 : laurentMonomial e a ≠ 0 := MonomialNonUnits.laurentMonomial_ne_zero _ _
  have : m / laurentMonomial C.e (φ a) / (laurentMonomial e a / laurentMonomial C.e (φ a)) = m / laurentMonomial e a := by
    field_simp
  rwa [this] at h1
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals

end CoherentIdealMonomials

section WeightedOrder

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPoint_of_mem {V : BirationalSpace k K} (hV : IsNormalSeparatedVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := (isOpenIn_self hV).2 R hR
  exact ⟨A, hA, hRA⟩

section
variable {V : BirationalSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} {w : components V π η → ℚ}

theorem weightedOrder_congr {x x' : K} (h : ∀ ξ : components V π η, ord π ξ.1 x = ord π ξ.1 x') :
    weightedOrder V π η w x = weightedOrder V π η w x' := by
  unfold weightedOrder
  exact finsum_congr fun ξ => by rw [h ξ]

theorem weightedOrder_pow (hfin : (components V π η).Finite) {m : K} (n : ℕ)
    (h : ∀ ξ : components V π η, ord π ξ.1 (m ^ n) = n * ord π ξ.1 m) :
    weightedOrder V π η w (m ^ n) = n * weightedOrder V π η w m := by
  have : Finite (components V π η) := hfin.to_subtype
  unfold weightedOrder
  rw [mul_finsum _ _]
  exact finsum_congr fun ξ => by rw [h ξ]; push_cast; ring

theorem weightedOrder_pos (hfin : (components V π η).Finite) (hw : ∀ ξ, 0 < w ξ) {m : K}
    (h : ∀ ξ : components V π η, 0 ≤ ord π ξ.1 m) (hpos : ∃ ξ : components V π η, 0 < ord π ξ.1 m) :
    0 < weightedOrder V π η w m := by
  haveI : Fintype (components V π η) := hfin.fintype
  unfold weightedOrder
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨ξ, hξ⟩ := hpos
  exact Finset.sum_pos' (fun ξ _ => mul_nonneg (hw ξ).le (by exact_mod_cast h ξ))
    ⟨ξ, Finset.mem_univ _, mul_pos (hw ξ) (by exact_mod_cast hξ)⟩
end

section
variable {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_mul (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ monomials π ξ)
    (hm' : m' ∈ monomials π ξ) : ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL.ordF K π ξ hξ hc).1 m hm m' hm').1

theorem ord_nonneg (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ monomials π ξ) :
    0 ≤ ord π ξ m :=
  ((hL.ordF K π ξ hξ hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ monomials π ξ) :
    ord π ξ m = 0 ↔ IsUnitIn ξ m :=
  ((hL.ordF K π ξ hξ hc).1 m hm m hm).2.2.2

theorem ord_unit_mul (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x :=
  (hL.ordF K π ξ hξ hc).2 u hu x

theorem ord_pow (hL : LocalToricProperties k) (hξ : IsPoint ξ) (hc : IsBoundaryComponent π ξ) (hπ : π ξ ⊆ ξ) {m : K} (hm : m ∈ monomials π ξ)
    (n : ℕ) : ord π ξ (m ^ n) = n * ord π ξ m := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h0 := (ord_eq_zero_iff_isUnitIn hL hξ hc (one_mem_monomials hπ)).2 (LocalSubalgebras.isUnitIn_one ξ)
    simp [h0]
  | succ n ih =>
    rw [pow_succ, ord_mul hL hξ hc (pow_mem_monomials hπ hm n) hm, ih]
    push_cast
    ring
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals

end WeightedOrder

section StarIdealPullback

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K}

theorem pullback_subset_of_isGoodOver (hGS : IsGoodOver X π₀ V) (R : Subalgebra k K) : pullback X π₀ R ⊆ R :=
  pullback_subset hGS.1 hGS.2.1 R

theorem isCoherentIdeal_pullback (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) : IsCoherentIdeal V (pullback X π₀) :=
  (hI.pull_idl hGS.1 (isOpenIn_self hGS.2.2.1) hGS.2.2.2.1 hGS.2.1).1

theorem pullback_eq_spanIn_of_le (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : pullback X π₀ R' = spanIn R' (pullback X π₀ R) :=
  hI.gen hGS.2.2.1 (isCoherentIdeal_pullback hI hGS) hR hR' hle

theorem monomials_pullback_subset_of_le (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V)
    (hle : R ≤ R') : monomials (pullback X π₀) R ⊆ monomials (pullback X π₀) R' :=
  monomials_subset_of_le hle (pullback_eq_spanIn_of_le hI hGS hR hR' hle)

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (hle : A ≤ R) (S : Set K) : spanIn A S ⊆ spanIn R S := by
  intro x hx
  change x ∈ Submodule.span A S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r, hle r.2⟩ : R) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem subset_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {t : K} (ht : t ∈ spanIn R S) (hu : IsUnitIn R t) :
    (R : Set K) ⊆ spanIn R S := by
  intro x hx
  have e : x = (⟨x * t⁻¹, R.mul_mem hx hu.2.2⟩ : R) • t := by
    rw [Subalgebra.smul_def]
    change x = x * t⁻¹ * t
    field_simp [hu.2.1]
  rw [e]
  exact Submodule.smul_mem _ _ ht

theorem spanIn_monomials_eq_self {π : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) : spanIn R (monomials π R) = R := by
  apply Set.Subset.antisymm (spanIn_subset_self (S := monomials π R) fun m hm => hm.1)
  exact subset_spanIn_of_isUnitIn (Submodule.subset_span (one_mem_monomials hπ)) (LocalSubalgebras.isUnitIn_one R)

theorem starIdeal_eq_self_of_not_le {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ} (hπ : π R ⊆ R)
    (h : ¬ R ≤ η) : starIdeal V π η w N R = R := by
  unfold starIdeal
  have e : {m | m ∈ monomials π R ∧ (R ≤ η → (N : ℚ) ≤ weightedOrder V π η w m)} = monomials π R := by
    ext m
    simp [h]
  rw [e, spanIn_monomials_eq_self hπ]

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact LocalSubalgebras.isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact LocalSubalgebras.IsUnitIn.mul ih h

theorem mem_spec_of_le_of_mem (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hV : IsNormalSeparatedVariety V) {A R R' : Subalgebra k K}
    (hRA : R ∈ spec A) (hR : R ∈ V) (hR' : R' ∈ V) (hle : R ≤ R') : R' ∈ spec A :=
  hB.trans hRA ((hVar.gen hV hR).2 ⟨hR', hle⟩)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals

end StarIdealPullback

section WeightAtLeastMonomials

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

def weightAtLeastMonomials {k K : Type u} [Field k] [Field K] [Algebra k K] (V : BirationalSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) (N : ℕ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ a ∈ Q, x = laurentMonomial e a ∧ (N : ℚ) ≤ weightedOrder V π η w (laurentMonomial e a)}

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem mem_monomials_components (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {m : K} (hm : m ∈ monomials (pullback X π₀) R) (ξ : components V (pullback X π₀) η) : m ∈ monomials (pullback X π₀) ξ.1 :=
  monomials_pullback_subset_of_le hI hGS hR ξ.2.1 (hRη.trans ξ.2.2.1) hm

theorem weightedOrder_unit_mul (hL : LocalToricProperties k) (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hRη : R ≤ η) {u : K}
    (hu : IsUnitIn R u) (x : K) : weightedOrder V (pullback X π₀) η w (u * x) = weightedOrder V (pullback X π₀) η w x :=
  weightedOrder_congr fun ξ => ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (LocalSubalgebras.IsUnitIn.mono (hRη.trans ξ.2.2.1) hu) x

theorem weightedOrder_pow_of_le (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ monomials (pullback X π₀) R) (n : ℕ) :
    weightedOrder V (pullback X π₀) η w (m ^ n) = n * weightedOrder V (pullback X π₀) η w m :=
  weightedOrder_pow (hL.fin K X π₀ V hGS η hηV) n fun ξ =>
    ord_pow hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (pullback_subset_of_isGoodOver hGS _) (mem_monomials_components hI hGS hR hRη hm ξ) n

theorem weightedOrder_pos_of_ord_ne_zero (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ monomials (pullback X π₀) R)
    (hpos : ∃ ξ : components V (pullback X π₀) η, ord (pullback X π₀) ξ.1 m ≠ 0) : 0 < weightedOrder V (pullback X π₀) η w m := by
  have hnn : ∀ ξ : components V (pullback X π₀) η, 0 ≤ ord (pullback X π₀) ξ.1 m := fun ξ =>
    ord_nonneg hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_components hI hGS hR hRη hm ξ)
  obtain ⟨ξ, hξ⟩ := hpos
  exact weightedOrder_pos (hL.fin K X π₀ V hGS η hηV) hw hnn ⟨ξ, lt_of_le_of_ne (hnn ξ) (Ne.symm hξ)⟩

variable {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem starIdeal_eq_spanIn_weightAtLeastMonomials (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V)
    (hAch : IsLogChart (pullback X π₀) A e Q y W a₀) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hle : R₁ ≤ η) (N : ℕ) :
    starIdeal V (pullback X π₀) η w N R₁ = spanIn R₁ (weightAtLeastMonomials V (pullback X π₀) η w N e Q) := by
  unfold starIdeal
  apply Set.Subset.antisymm
  · have : {m | m ∈ monomials (pullback X π₀) R₁ ∧ (R₁ ≤ η → (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w m)} ⊆
        (Submodule.span R₁ (weightAtLeastMonomials V (pullback X π₀) η w N e Q) : Set K) := by
      rintro m ⟨hm, hcond⟩
      obtain ⟨a, ha, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorUnitMul hAch hR₁ hm
      have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by
        field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a]
      have hw' : weightedOrder V (pullback X π₀) η w m = weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
        conv_lhs => rw [hsplit]
        exact weightedOrder_unit_mul hL hGS hle hu _
      have hE : laurentMonomial e a ∈ weightAtLeastMonomials V (pullback X π₀) η w N e Q := ⟨a, ha, rfl, hw' ▸ hcond hle⟩
      have : m = (⟨m / laurentMonomial e a, hu.1⟩ : R₁) • laurentMonomial e a := by
        rw [Subalgebra.smul_def]; exact hsplit
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hE)
    exact Submodule.span_le.mpr this
  · apply Submodule.span_mono
    rintro x ⟨a, ha, rfl, hN⟩
    exact ⟨laurentMonomial_mem_monomials_of_isLogChart hAch hR₁ (pullback_subset_of_isGoodOver hGS _) ha, fun _ => hN⟩

theorem exists_weightedOrder_laurentMonomial_pos (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k)
    (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ) (hAch : IsLogChart (pullback X π₀) A e Q y W a₀)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (pullback X π₀) η).Nonempty) : ∃ a ∈ Q, 0 < weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hξ₀' := hξ₀
  obtain ⟨hξ₀V, hηξ₀, hcomp⟩ := hξ₀'
  have hξ₀A : ξ₀ ∈ spec A := mem_spec_of_le_of_mem hB hVar hGS.2.2.1 hRA hR hξ₀V (hRη.trans hηξ₀)
  obtain ⟨g, hg, hgnu, -⟩ := hcomp.2
  obtain ⟨a, ha, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorUnitMul hAch hξ₀A hg
  have hma := laurentMonomial_mem_monomials_of_isLogChart hAch hRA (pullback_subset_of_isGoodOver hGS _) ha
  refine ⟨a, ha, weightedOrder_pos_of_ord_ne_zero hL hI hGS hηV hw hR hRη hma ⟨⟨ξ₀, hξ₀⟩, fun h0 => hgnu ?_⟩⟩
  have hua : IsUnitIn ξ₀ (laurentMonomial e a) := (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hGS.2.2.1 hξ₀V) hcomp
    (mem_monomials_components hI hGS hR hRη hma ⟨ξ₀, hξ₀⟩)).1 h0
  have : g = (g / laurentMonomial e a) * laurentMonomial e a := by field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a]
  rw [this]; exact LocalSubalgebras.IsUnitIn.mul hu hua
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals

end WeightAtLeastMonomials

section PositiveWeightMonomial

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}
  {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_isUnitIn_laurentMonomial_weightedOrder_pos (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hAch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hRη : R ≤ η)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hn : ¬ R₁ ≤ η) :
    ∃ a ∈ Q, IsUnitIn R₁ (laurentMonomial e a) ∧ 0 < weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
  have hRV := hAV hRA
  have hR₁V := hAV hR₁
  have hVv := hGS.2.2.1
  have hsub := pullback_subset_of_isGoodOver hGS
  have h1 : (1 : K) ∈ monomials (pullback X π₀) R₁ := one_mem_monomials (hsub _)
  obtain ⟨ρ₁, hρ₁V, hR₁ρ₁, hρ₁S, -, hρ₁c⟩ := hL.face K X π₀ V hGS R₁ hR₁V 1 h1
  have hord1 : ∀ ξ ∈ components V (pullback X π₀) R₁, ord (pullback X π₀) ξ 1 = 0 := fun ξ hξ =>
    (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hVv hξ.1) hξ.2.2 (one_mem_monomials (hsub _))).2 (LocalSubalgebras.isUnitIn_one ξ)
  have hcR₁ : ∀ ξ ∈ components V (pullback X π₀) R₁, ρ₁ ≤ ξ := fun ξ hξ => (hρ₁c ξ hξ).2 (hord1 ξ hξ)
  have hRρ₁ : R ≤ ρ₁ := hU R₁ hR₁ ρ₁ ⟨hρ₁V, hρ₁S⟩ hR₁ρ₁
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hL.gen K X π₀ V hGS R hRV ρ₁ hρ₁V hRρ₁
  have hclaim : ∃ ξ₀ ∈ components V (pullback X π₀) η, ¬ ρ₁ ≤ ξ₀ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨mη, hmη, -, hmηc⟩, -⟩ := hL.gen K X π₀ V hGS R hRV η hηV hRη
    have hmηρ : mη ∈ monomials (pullback X π₀) ρ₁ := monomials_pullback_subset_of_le hI hGS hRV hρ₁V hRρ₁ hmη
    obtain ⟨η'', hη''V, hρη'', hη''S, -, hη''c⟩ := hL.face K X π₀ V hGS ρ₁ hρ₁V mη hmηρ
    have hceq : components V (pullback X π₀) η'' = components V (pullback X π₀) η := by
      ext ξ
      constructor
      · rintro ⟨hξV, hη''ξ, hξc⟩
        have hξρ : ξ ∈ components V (pullback X π₀) ρ₁ := ⟨hξV, hρη''.trans hη''ξ, hξc⟩
        have h0 := (hη''c ξ hξρ).1 hη''ξ
        have hξR : ξ ∈ components V (pullback X π₀) R := ⟨hξV, hRρ₁.trans (hρη''.trans hη''ξ), hξc⟩
        exact ⟨hξV, (hmηc ξ hξR).2 h0, hξc⟩
      · rintro ⟨hξV, hηξ, hξc⟩
        have hξρ : ξ ∈ components V (pullback X π₀) ρ₁ := ⟨hξV, hcon ξ ⟨hξV, hηξ, hξc⟩, hξc⟩
        have hξR : ξ ∈ components V (pullback X π₀) R := ⟨hξV, hRη.trans hηξ, hξc⟩
        exact ⟨hξV, (hη''c ξ hξρ).2 ((hmηc ξ hξR).1 hηξ), hξc⟩
    have heq := hL.uniq K X π₀ V hGS R hRV η'' hη''V η hηV (hRρ₁.trans hρη'') hRη hη''S hηS hceq
    exact hn (hR₁ρ₁.trans (heq ▸ hρη''))
  obtain ⟨ξ₀, hξ₀, hnle⟩ := hclaim
  have hξ₀R : ξ₀ ∈ components V (pullback X π₀) R := ⟨hξ₀.1, hRη.trans hξ₀.2.1, hξ₀.2.2⟩
  have hord : ord (pullback X π₀) ξ₀ m ≠ 0 := fun h0 => hnle ((hmc ξ₀ hξ₀R).2 h0)
  obtain ⟨a, ha, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivEqUnitMulMonomial hAch hRA hm
  have hsplit : laurentMonomial e a = (m / laurentMonomial e a)⁻¹ * m := by
    field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a, hm.2.1]
  have hwe : weightedOrder V (pullback X π₀) η w (laurentMonomial e a) = weightedOrder V (pullback X π₀) η w m := by
    rw [hsplit]; exact weightedOrder_unit_mul hL hGS hRη (LocalSubalgebras.IsUnitIn.inv hu) m
  have hpos : 0 < weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
    rw [hwe]; exact weightedOrder_pos_of_ord_ne_zero hL hI hGS hηV hw hRV hRη hm ⟨⟨ξ₀, hξ₀⟩, hord⟩
  have huρ : IsUnitIn ρ₁ (laurentMonomial e a) := by
    rw [hsplit]; exact LocalSubalgebras.IsUnitIn.mul (LocalSubalgebras.IsUnitIn.mono hRρ₁ (LocalSubalgebras.IsUnitIn.inv hu)) hmu
  have hmaR₁ := laurentMonomial_mem_monomials_of_isLogChart hAch hR₁ (hsub _) ha
  have hmaρ₁ := monomials_pullback_subset_of_le hI hGS hR₁V hρ₁V hR₁ρ₁ hmaR₁
  have hdivρ := (hL.div K X π₀ V hGS ρ₁ hρ₁V (laurentMonomial e a) hmaρ₁ 1 (one_mem_monomials (hsub _))).1
    (by rw [one_div]; exact huρ.2.2)
  have hdivR₁ := (hL.div K X π₀ V hGS R₁ hR₁V (laurentMonomial e a) hmaR₁ 1 h1).2
    (fun ξ hξ => hdivρ ξ ⟨hξ.1, hcR₁ ξ hξ, hξ.2.2⟩)
  refine ⟨a, ha, ⟨hmaR₁.1, MonomialNonUnits.laurentMonomial_ne_zero e a, ?_⟩, hpos⟩
  rw [← one_div]; exact hdivR₁
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals

end PositiveWeightMonomial
