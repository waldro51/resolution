module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeFacesAndNormalFan
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarIdealCoherent

@[expose] public section

section FacetFunctionalRadical

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

theorem exists_pos_forall_dvd_of_finite {α : Type*} (P : α → ℕ → Prop) (T : Set α) (hT : T.Finite)
    (h : ∀ t ∈ T, ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → P t N) :
    ∃ n, 0 < n ∧ ∀ t ∈ T, ∀ N, 0 < N → n ∣ N → P t N := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun t ht => by simp at ht⟩
  | @insert a s _ _ ih =>
    obtain ⟨n, hn, hP⟩ := ih (fun t ht => h t (Set.mem_insert_of_mem _ ht))
    obtain ⟨m, hm, hQ⟩ := h a (Set.mem_insert _ _)
    refine ⟨n * m, Nat.mul_pos hn hm, fun t ht N hN hdvd => ?_⟩
    rcases ht with rfl | ht
    · exact hQ N hN ((Dvd.intro_left _ rfl).trans hdvd)
    · exact hP t ht N hN ((Dvd.intro _ rfl).trans hdvd)

theorem exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (h : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, a = a₁ - a₂ := by
  have ha : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := h ▸ AddSubgroup.mem_top a
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    exact ⟨x₁ + y₁, Q.add_mem hx₁ hy₁, x₂ + y₂, Q.add_mem hx₂ hy₂, by abel⟩
  | neg x _ hx =>
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    exact ⟨x₂, hx₂, x₁, hx₁, by abel⟩

theorem exists_mem_eq_zero_pos_of_isFacetFunctional_ne {r : ℕ} {Q : Set (Fin r → ℤ)} {φ₀ φ₁ : (Fin r → ℤ) →+ ℤ} (h₀ : IsFacetFunctional Q φ₀)
    (h₁ : IsFacetFunctional Q φ₁) (hne : φ₀ ≠ φ₁) : ∃ a ∈ Q, φ₀ a = 0 ∧ 0 < φ₁ a := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ a ∈ Q, φ₀ a = 0 → φ₁ a = 0 := fun a ha h => le_antisymm (hcon a ha h) (h₁.1 a ha)
  have hker : ∀ b, φ₀ b = 0 → φ₁ b = 0 := by
    intro b hb
    obtain ⟨a₁, ha₁, a₂, ha₂, h1, h2, rfl⟩ := h₀.2.2 b hb
    rw [map_sub, hz a₁ ha₁ h1, hz a₂ ha₂ h2, sub_zero]
  obtain ⟨a', ha', h1'⟩ := h₀.2.1
  have hlin : ∀ x, φ₁ x = φ₀ x * φ₁ a' := by
    intro x
    have := hker (x - φ₀ x • a') (by rw [map_sub, map_zsmul, h1', smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at this
    exact this
  obtain ⟨a'', -, h1''⟩ := h₁.2.1
  have hl : φ₁ a' = 1 := by
    have h := hlin a''
    rw [h1''] at h
    exact Int.eq_one_of_mul_eq_one_left (h₁.1 a' ha') h.symm
  exact hne (AddMonoidHom.ext fun x => by rw [hlin x, hl, mul_one])

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ R) {n : ℕ} (h : f ^ n ∈ radicalIn R T) :
    f ∈ radicalIn R T := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

theorem radicalIn_spanIn_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : radicalIn R (spanIn R S) ⊆ radicalIn R T := by
  rintro f ⟨hf, n, hn⟩
  have hss : spanIn R (spanIn R S) = spanIn R S := by
    unfold spanIn; rw [Submodule.span_eq]
  rw [hss] at hn
  exact mem_radicalIn_of_pow_mem hf (spanIn_subset_radicalIn h hn)

theorem mem_radicalIn_of_mem {R : Subalgebra k K} {T : Set K} {f : K} (hf : f ∈ R) (hT : f ∈ T) : f ∈ radicalIn R T :=
  ⟨hf, 1, by rw [pow_one]; exact Submodule.subset_span hT⟩

theorem radicalIn_spanIn_eq_of_le {R₀ R₁ : Subalgebra k K} (hle : R₀ ≤ R₁) {P : Set K} {g : K} (hP : P ⊆ R₀) (hg : g ∈ R₀)
    (h : radicalIn R₀ P = radicalIn R₀ {g}) : radicalIn R₁ (spanIn R₁ P) = radicalIn R₁ {g} := by
  apply Set.Subset.antisymm
  · apply radicalIn_spanIn_subset
    intro p hp
    have : p ∈ radicalIn R₀ {g} := h ▸ mem_radicalIn_of_mem (hP hp) hp
    obtain ⟨-, m, hm⟩ := this
    exact ⟨hle (hP hp), m, spanIn_subset_spanIn_of_le hle _ hm⟩
  · have hg1 : g ∈ radicalIn R₁ (spanIn R₁ P) := by
      have : g ∈ radicalIn R₀ P := h ▸ mem_radicalIn_of_mem hg rfl
      obtain ⟨-, m, hm⟩ := this
      refine ⟨hle hg, m, ?_⟩
      have := spanIn_subset_spanIn_of_le hle P hm
      unfold spanIn at this ⊢
      rw [Submodule.span_eq]
      exact this
    rintro f ⟨hf, n, hn⟩
    apply radicalIn_spanIn_subset (Set.singleton_subset_iff.mpr hg1)
    refine ⟨hf, n, ?_⟩
    unfold spanIn at hn ⊢
    rw [Submodule.span_eq]
    exact hn

theorem isOpenIn_spec {V : BirationalSpace k K} {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    IsOpenIn (spec A) V :=
  ⟨hAV, fun _ hR => ⟨A, hA, hR, subset_rfl⟩⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end FacetFunctionalRadical

section LogChartData

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem inv_laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : (laurentMonomial e a)⁻¹ = laurentMonomial e (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← MonomialNonUnits.laurentMonomial_add, add_neg_cancel, MonomialNonUnits.laurentMonomial_zero]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, MonomialNonUnits.laurentMonomial_add, ← inv_laurentMonomial, div_eq_mul_inv]

variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isUnitIn_laurentMonomial_of_neg_mem (h : IsLogChart π A e Q y W a₀) {R : Subalgebra k K} (hR : R ∈ spec A) {a : Fin r → ℤ}
    (ha : a ∈ Q) (hna : -a ∈ Q) : IsUnitIn R (laurentMonomial e a) := by
  refine ⟨le_of_mem_spec hR (laurentMonomial_mem_of_isLogChart h ha), MonomialNonUnits.laurentMonomial_ne_zero e a, ?_⟩
  rw [inv_laurentMonomial]
  exact le_of_mem_spec hR (laurentMonomial_mem_of_isLogChart h hna)
end

structure LogChartData {k K : Type u} [Field k] [Field K] [Algebra k K] (V : BirationalSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (R : Subalgebra k K) where
  n : ℕ
  f : Fin n → Subalgebra k K
  φ : Fin n → ((Fin r → ℤ) →+ ℤ)
  wt : Fin n → ℚ
  mem : ∀ i, f i ∈ components V π R
  surj : ∀ ξ ∈ components V π R, ∃ i, f i = ξ
  ordE : ∀ i a, ord π (f i) (laurentMonomial e a) = φ i a
  wsumE : ∀ a ∈ Q, weightedOrder V π η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ)
  wnn : ∀ i, 0 ≤ wt i
  wpos : ∀ i, 0 < wt i ↔ f i ∈ components V π η
  memQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a
  pointed : ∀ a ∈ Q, -a ∈ Q → a = 0
  inj : Function.Injective φ
  facet : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)
  two : 2 ≤ {i | 0 < wt i}.ncard
  face : ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < wt i
  integ : ∀ a, ∃ z : ℤ, ∑ i, wt i * (φ i a : ℚ) = z

def LogChartData.ofCompsEq {k K : Type u} [Field k] [Field K] [Algebra k K] {V : BirationalSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K}
    {w : components V π η → ℚ} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {R R₂ : Subalgebra k K}
    (D : LogChartData V π η w e Q R) (h : components V π R₂ = components V π R) : LogChartData V π η w e Q R₂ :=
  { D with mem := fun i => h ▸ D.mem i, surj := fun ξ hξ => D.surj ξ (h ▸ hξ) }

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K}

theorem exists_isLogChart_at (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k)
    (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
      (W : Fin d → K) (a₀ : Fin r → ℤ), IsLogChart (pullback X π₀) A e Q y W a₀ ∧ spec A ⊆ V ∧ R ∈ spec A ∧
      (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) ∧
      (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ) := by
  have hVv := hGS.2.2.1
  have hFfin : {ρ | ρ ∈ strata V (pullback X π₀) ∧ ¬ R ≤ ρ}.Finite :=
    (hL.strata K X π₀ V hGS).subset fun ρ hρ => hρ.1
  have hUo := isOpenIn_setOf_forall_not_le hI hVar hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hUo.2 R ⟨hR, fun ρ hρ h => hρ.2 h⟩
  have hA₁V : spec A₁ ⊆ V := fun x hx => (hA₁U hx).1
  obtain ⟨S, hSfin, hSA, -, hS⟩ := isCoherentIdeal_pullback hI hGS A₁ hA₁ hA₁V
  set C := Classical.choice (hGS.2.2.2.2 R hR)
  obtain ⟨s, hsA, hsu, a₀, hch⟩ := hGC K (pullback X π₀) A₁ R hA₁ hRA₁ ⟨S, hSfin, hSA, hS⟩ C
  have hsp := (hB.away_chart hA₁ hsA hsu.2.1).2
  have hRA : R ∈ spec (localizationAway A₁ s) := by rw [hsp]; exact ⟨hRA₁, hsu⟩
  have hAsub : spec (localizationAway A₁ s) ⊆ spec A₁ := by rw [hsp]; exact fun x hx => hx.1
  refine ⟨localizationAway A₁ s, C.r, C.c, C.d, C.e, C.Q, C.y, C.W, a₀, hch, hAsub.trans hA₁V, hRA, ?_, ?_⟩
  · intro a ha hu
    by_contra h0
    exact (MonomialNonUnits.laurentMonomial_mem_nonUnitsIn_of_ne_zero C ha h0).2 hu
  · intro R₁ hR₁ ρ hρ hle
    by_contra hn
    exact (hA₁U (hAsub hR₁)).2 ρ ⟨hρ, hn⟩ hle

theorem ord_one_eq_zero_of_mem (hL : LocalToricProperties k) (hGS : IsGoodOver X π₀ V) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    (hξc : IsBoundaryComponent (pullback X π₀) ξ) : ord (pullback X π₀) ξ 1 = 0 :=
  (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hGS.2.2.1 hξV) hξc (one_mem_monomials (pullback_subset_of_isGoodOver hGS _))).2 (LocalSubalgebras.isUnitIn_one ξ)

theorem eq_zero_of_isUnitIn_of_components_subset (hL : LocalToricProperties k) (hCC : ComponentsEqChartFacets k) (hGS : IsGoodOver X π₀ V) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R R₂ : Subalgebra k K}
    (hRA : R ∈ spec A) (hR₂A : R₂ ∈ spec A) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0)
    (hc : components V (pullback X π₀) R ⊆ components V (pullback X π₀) R₂) :
    ∀ a ∈ Q, IsUnitIn R₂ (laurentMonomial e a) → a = 0 := by
  obtain ⟨h1, -, -, h4⟩ := hCC K X π₀ V A r c d e Q y W a₀ hGS hch hAV R hRA
  intro a ha hu
  have hneg : ∀ ξ ∈ components V (pullback X π₀) R, 0 ≤ ord (pullback X π₀) ξ (laurentMonomial e (-a)) := by
    intro ξ hξ
    obtain ⟨φ, -, -, hφ⟩ := h1 ξ hξ
    have hξ2 := hc hξ
    have hu' : IsUnitIn ξ (laurentMonomial e a) := LocalSubalgebras.IsUnitIn.mono hξ2.2.1 hu
    have h0 : ord (pullback X π₀) ξ (laurentMonomial e a) = 0 := by
      have := ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 hξ.1) hξ.2.2 hu' 1
      rw [mul_one] at this
      rw [this, ord_one_eq_zero_of_mem hL hGS hξ.1 hξ.2.2]
    rw [hφ] at h0 ⊢
    rw [map_neg, h0, neg_zero]
  obtain ⟨a₁, ha₁, a₂, ha₂, hu₂, hdiff⟩ := h4 (-a) hneg
  have h20 := hpt a₂ ha₂ hu₂
  subst h20
  rw [sub_zero] at hdiff
  have hna : -a ∈ Q := hdiff ▸ ha₁
  exact hpt a ha (isUnitIn_laurentMonomial_of_neg_mem hch hRA ha hna)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end LogChartData

section LogChartDataExistence

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

open Classical in
theorem weightedOrder_eq_sum_fin {V : BirationalSpace k K} {π : IdealSheaf k K} {η : Subalgebra k K} (w : components V π η → ℚ) (x : K)
    {S : Set (Subalgebra k K)} (hsub : components V π η ⊆ S) {n : ℕ} (f : Fin n → Subalgebra k K)
    (hinj : Function.Injective f) (hsurj : ∀ ξ ∈ S, ∃ i, f i = ξ) :
    weightedOrder V π η w x = ∑ i, (if h : f i ∈ components V π η then w ⟨f i, h⟩ * (ord π (f i) x : ℚ) else 0) := by
  classical
  let G : Subalgebra k K → ℚ := fun ξ => if h : ξ ∈ components V π η then w ⟨ξ, h⟩ * (ord π ξ x : ℚ) else 0
  have e1 : weightedOrder V π η w x = ∑ᶠ ξ ∈ components V π η, G ξ := by
    unfold weightedOrder
    rw [← finsum_set_coe_eq_finsum_mem]
    exact finsum_congr fun ξ => by simp [G, ξ.2]
  have e2 : ∑ᶠ ξ ∈ components V π η, G ξ = ∑ᶠ ξ ∈ Set.range f, G ξ := by
    apply finsum_mem_inter_support_eq
    ext ξ
    simp only [Set.mem_inter_iff, Function.mem_support]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hsurj ξ (hsub h1), h2⟩
    · rintro ⟨-, h2⟩
      refine ⟨?_, h2⟩
      by_contra h
      exact h2 (by simp [G, h])
  rw [e1, e2, finsum_mem_range hinj, finsum_eq_sum_of_fintype]

variable {X : BirationalSpace k K} {π₀ : IdealSheaf k K} {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem logChartData_nonempty (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k)
    (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K}
    (hRA : R ∈ spec A) (hRη : R ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) :
    Nonempty (LogChartData V (pullback X π₀) η w e Q R) := by
  classical
  have hRV := hAV hRA
  obtain ⟨h1, -, h3, h4⟩ := hCC K X π₀ V A r c d e Q y W a₀ hGS hch hAV R hRA
  choose φf hφf using h1
  have hfin := hL.fin K X π₀ V hGS R hRV
  have : Finite (components V (pullback X π₀) R) := hfin.to_subtype
  let eqv := Finite.equivFin (components V (pullback X π₀) R)
  let f : Fin (Nat.card (components V (pullback X π₀) R)) → Subalgebra k K := fun i => (eqv.symm i).1
  have hfm : ∀ i, f i ∈ components V (pullback X π₀) R := fun i => (eqv.symm i).2
  have hfinj : Function.Injective f := fun i j h => eqv.symm.injective (Subtype.ext h)
  have hfs : ∀ ξ ∈ components V (pullback X π₀) R, ∃ i, f i = ξ := fun ξ hξ =>
    ⟨eqv ⟨ξ, hξ⟩, congrArg Subtype.val (eqv.symm_apply_apply ⟨ξ, hξ⟩)⟩
  let φ : Fin (Nat.card (components V (pullback X π₀) R)) → ((Fin r → ℤ) →+ ℤ) := fun i => φf (f i) (hfm i)
  have hφE : ∀ i a, ord (pullback X π₀) (f i) (laurentMonomial e a) = φ i a := fun i a => (hφf (f i) (hfm i)).2.2 a
  let wt : Fin (Nat.card (components V (pullback X π₀) R)) → ℚ := fun i =>
    if h : f i ∈ components V (pullback X π₀) η then w ⟨f i, h⟩ else 0
  have hwpos : ∀ i, 0 < wt i ↔ f i ∈ components V (pullback X π₀) η := by
    intro i
    by_cases h : f i ∈ components V (pullback X π₀) η
    · simp only [wt, dif_pos h, h, iff_true]; exact hw _
    · simp [wt, h]
  have hwnn : ∀ i, 0 ≤ wt i := by
    intro i
    by_cases h : f i ∈ components V (pullback X π₀) η
    · simp only [wt, dif_pos h]; exact (hw _).le
    · simp only [wt, dif_neg h, le_refl]
  have hcR : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R := fun ξ hξ => ⟨hξ.1, hRη.trans hξ.2.1, hξ.2.2⟩
  have hsumE : ∀ a, weightedOrder V (pullback X π₀) η w (laurentMonomial e a) = ∑ i, wt i * (φ i a : ℚ) := by
    intro a
    rw [weightedOrder_eq_sum_fin w _ hcR f hfinj hfs]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : f i ∈ components V (pullback X π₀) η
    · simp only [wt, dif_pos h, hφE]
    · simp only [wt, dif_neg h, zero_mul]
  refine ⟨⟨Nat.card (components V (pullback X π₀) R), f, φ, wt, hfm, hfs, hφE, fun a _ => hsumE a, hwnn, hwpos, ?_, ?_,
    ?_, fun i => (hφf (f i) (hfm i)).1, ?_, ?_, ?_⟩⟩
  · intro a
    constructor
    · intro ha i; exact (hφf (f i) (hfm i)).1.1 a ha
    · intro hnn
      obtain ⟨a₁, ha₁, a₂, ha₂, hu₂, rfl⟩ := h4 a (fun ξ hξ => by
        obtain ⟨i, rfl⟩ := hfs ξ hξ
        rw [hφE]; exact hnn i)
      rw [hpt a₂ ha₂ hu₂, sub_zero]; exact ha₁
  · exact fun a ha hna => hpt a ha (isUnitIn_laurentMonomial_of_neg_mem hch hRA ha hna)
  · intro i j hij
    apply hfinj
    apply h3 (f i) (hfm i) (f j) (hfm j)
    intro a
    rw [hφE, hφE, hij]
  · have hset : {i | 0 < wt i} = {i | f i ∈ components V (pullback X π₀) η} := by
      ext i; exact hwpos i
    have himg : f '' {i | f i ∈ components V (pullback X π₀) η} = components V (pullback X π₀) η := by
      ext ξ
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hξ
        obtain ⟨i, rfl⟩ := hfs ξ (hcR hξ)
        exact ⟨i, hξ, rfl⟩
    rw [hset, ← Set.ncard_image_of_injective _ hfinj, himg]
    exact hcard
  · obtain ⟨⟨m, hm, -, hmc⟩, -⟩ := hL.gen K X π₀ V hGS R hRV η hηV hRη
    obtain ⟨b, hb, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial hch hRA hm
    refine ⟨b, hb, fun i => ?_⟩
    have hord : ord (pullback X π₀) (f i) (laurentMonomial e b) = ord (pullback X π₀) (f i) m := by
      have hsplit : m = (m / laurentMonomial e b) * laurentMonomial e b := by field_simp [MonomialNonUnits.laurentMonomial_ne_zero e b]
      conv_rhs => rw [hsplit]
      exact (ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 (hfm i).1) (hfm i).2.2 (LocalSubalgebras.IsUnitIn.mono (hfm i).2.1 hu) _).symm
    rw [← hφE, hord, hwpos, ← hmc (f i) (hfm i)]
    exact ⟨fun h => ⟨(hfm i).1, h, (hfm i).2.2⟩, fun h => h.2.1⟩
  · intro a
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_sub_eq_of_closure_eq_top hch.2.2.2.1 a
    have hmη : ∀ b ∈ Q, laurentMonomial e b ∈ monomials (pullback X π₀) η := fun b hb =>
      monomials_pullback_subset_of_le hI hGS hRV hηV hRη (laurentMonomial_mem_monomials_of_isLogChart hch hRA (pullback_subset_of_isGoodOver hGS _) hb)
    obtain ⟨z₁, hz₁⟩ := hint _ (hmη a₁ ha₁)
    obtain ⟨z₂, hz₂⟩ := hint _ (hmη a₂ ha₂)
    refine ⟨z₁ - z₂, ?_⟩
    have hs : ∑ i, wt i * (φ i (a₁ - a₂) : ℚ) = ∑ i, wt i * (φ i a₁ : ℚ) - ∑ i, wt i * (φ i a₂ : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub]; push_cast; ring
    rw [hs, ← hsumE a₁, ← hsumE a₂, hz₁, hz₂]
    push_cast; ring
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end LogChartDataExistence

section StarIdealGeneration

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ}

theorem laurentMonomial_eq_sub_mul (e : Fin r → Kˣ) (a g : Fin r → ℤ) : laurentMonomial e a = laurentMonomial e (a - g) * laurentMonomial e g := by
  rw [← MonomialNonUnits.laurentMonomial_add, sub_add_cancel]

theorem isGeneratedOn_starIdeal (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V)
    (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ spec A)
    (hRη : R ≤ η) (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ) {N : ℕ}
    {Γ : Set (Fin r → ℤ)} (hΓ : ∀ g ∈ Γ, g ∈ Q ∧ (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w (laurentMonomial e g))
    (hcov : ∀ a ∈ Q, (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w (laurentMonomial e a) → ∃ g ∈ Γ, a - g ∈ Q) :
    IsGeneratedOn A (starIdeal V (pullback X π₀) η w N) (laurentMonomial e '' Γ) := by
  have hΓA : laurentMonomial e '' Γ ⊆ A := by rintro x ⟨g, hg, rfl⟩; exact laurentMonomial_mem_of_isLogChart hch (hΓ g hg).1
  refine ⟨hΓA, fun R₁ hR₁ => ?_⟩
  have hAR₁ := le_of_mem_spec hR₁
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_weightAtLeastMonomials hL hCG hMonomialDivEqUnitMulMonomial hGS hch hR₁ h N]
    apply Set.Subset.antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a, ha, rfl, hN⟩
      obtain ⟨g, hg, hag⟩ := hcov a ha hN
      have : laurentMonomial e a = (⟨laurentMonomial e (a - g), hAR₁ (laurentMonomial_mem_of_isLogChart hch hag)⟩ : R₁) • laurentMonomial e g := by
        rw [Subalgebra.smul_def]; exact laurentMonomial_eq_sub_mul e a g
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    · apply Submodule.span_mono
      rintro x ⟨g, hg, rfl⟩
      exact ⟨g, (hΓ g hg).1, rfl, (hΓ g hg).2⟩
  · rw [starIdeal_eq_self_of_not_le (pullback_subset_of_isGoodOver hGS _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_isUnitIn_laurentMonomial_weightedOrder_pos hL hI hCG hMonomialDivEqUnitMulMonomial hGS hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_le_weightedOrder_nsmul hL hI hGS hηV (hAV hRA) hRη (laurentMonomial_mem_monomials_of_isLogChart hch hRA (pullback_subset_of_isGoodOver hGS _) ha) hpos N
      have hna : n • a ∈ Q := AddSubmonoid.nsmul_mem _ ha n
      obtain ⟨g, hg, hng⟩ := hcov (n • a) hna hn
      have hu : IsUnitIn R₁ (laurentMonomial e (n • a)) := by rw [MonomialNonUnits.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      rw [laurentMonomial_eq_sub_mul e (n • a) g, mul_comm] at hu
      have hug := LocalSubalgebras.IsUnitIn.of_mul_left hu (hAR₁ (laurentMonomial_mem_of_isLogChart hch (hΓ g hg).1)) (hAR₁ (laurentMonomial_mem_of_isLogChart hch hng))
      exact subset_spanIn_of_isUnitIn (Submodule.subset_span ⟨g, hg, rfl⟩) hug
    · exact spanIn_subset_self (hΓA.trans hAR₁)

theorem spanIn_spanIn_of_le {R₀ R₁ : Subalgebra k K} (hle : R₀ ≤ R₁) (S : Set K) :
    spanIn R₁ (spanIn R₀ S) = spanIn R₁ S := by
  apply Set.Subset.antisymm
  · have := spanIn_subset_spanIn_of_le hle S
    unfold spanIn at this ⊢
    exact Submodule.span_le.mpr this
  · unfold spanIn
    exact Submodule.span_mono (Submodule.subset_span)

theorem radicalIn_pullback_eq_laurentMonomial (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V)
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R₁ : Subalgebra k K} (hloc : IsLocalSubalgebra R₁)
    (hAR₁ : A ≤ R₁) : radicalIn R₁ (pullback X π₀ R₁) = radicalIn R₁ {laurentMonomial e a₀} := by
  obtain ⟨RA, ⟨hRA, hdom⟩, -⟩ := hB.centre hloc hAR₁
  have hRAV := hAV hRA
  obtain ⟨RX, hRX, hdomX⟩ := hGS.2.2.2.1 RA hRAV
  have hlocA : IsLocalSubalgebra RA := (hB.spec_iff.mp hRA).1
  have h1 := hI.pull_at (J := π₀) hGS.1 hRX hlocA hdomX
  have h2 := hI.pull_at (J := π₀) hGS.1 hRX hloc (LocalSubalgebras.dominates_trans hdom hdomX)
  have hrad := hch.2.2.2.2.2.2.2.2 RA hRA
  have ht := radicalIn_spanIn_eq_of_le hdom.1 (pullback_subset_of_isGoodOver hGS RA) (le_of_mem_spec hRA (laurentMonomial_mem_of_isLogChart hch hch.2.2.2.2.2.2.1)) hrad
  rw [h1, spanIn_spanIn_of_le hdom.1] at ht
  rw [h2]
  exact ht
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end StarIdealGeneration

section NormalizedBlowupLogChart

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) {W' : BirationalSpace k K} (hW : IsNormalSeparatedVariety W') {P : Subalgebra k K}
    (hP : P ∈ W') : IsLocalSubalgebra P := by
  obtain ⟨A', -, hPA, -⟩ := hVar.pt hW hP
  exact (hB.spec_iff.mp hPA).1

theorem exists_isLogChart_normalizedBlowupChart (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hBlowupChartEqAdjoinSaturation : BlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedBaseChange k)
    (hGS : IsGoodOver X π₀ V) {J : IdealSheaf k K} (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) (hΓfin : Γ.Finite) (hΓQ : Γ ⊆ Q)
    {j : Fin r → ℤ} (hj : j ∈ Γ) :
    ∃ M : AddSubmonoid (Fin r → ℤ), (M : Set (Fin r → ℤ)) = saturationAdjoin Q Γ j ∧ Q ≤ M ∧
      spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ normalizedBlowup V J ∧ A ≤ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) ∧
      IsLogChart (pullback X π₀) (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) e M y W a₀ := by
  obtain ⟨M, hMs, hMfg, hblc⟩ := hBlowupChartEqAdjoinSaturation K (pullback X π₀) A r c d e Q y W a₀ Γ j hch hΓfin hΓQ hj
  have hMm : ∀ a, a ∈ M ↔ a ∈ saturationAdjoin Q Γ j := fun a => by rw [← hMs]; rfl
  have hQM : Q ≤ M := fun a ha => (hMm a).mpr
    ⟨1, one_pos, by rw [one_smul]; exact AddSubmonoid.subset_closure (Or.inl ha)⟩
  have hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M := by
    intro a n hn ha
    obtain ⟨m, hm, hcl⟩ := (hMm _).mp ha
    exact (hMm a).mpr ⟨m * n, Nat.mul_pos hm hn, by rw [← smul_smul]; exact hcl⟩
  have hspecN : spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ normalizedBlowup V J := fun R' hR' =>
    ((hN.charts hGS.2.2.1 hAV hGen).mpr ⟨laurentMonomial e j, ⟨j, hj, rfl⟩, MonomialNonUnits.laurentMonomial_ne_zero e j, hR'⟩).1
  have hAB : A ≤ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) := by
    rw [hblc]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hrad : ∀ R ∈ spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = laurentMonomial e a})),
      radicalIn R (pullback X π₀ R) = radicalIn R {laurentMonomial e a₀} := by
    intro R hR
    rw [← hblc] at hR
    exact radicalIn_pullback_eq_laurentMonomial hB hI hGS hch hAV (hB.spec_iff.mp hR).1 (hAB.trans (le_of_mem_spec hR))
  refine ⟨M, hMs, hQM, hspecN, hAB, ?_⟩
  rw [hblc]
  exact (hCS K (pullback X π₀) (pullback X π₀) A r c d e Q M y W a₀ hch hQM hMfg hsat hrad).2

theorem mem_normalizedBlowup_of_isUnitIn (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    (hAV : spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPV : P ∈ V) (hAP : A ≤ P) (hu : IsUnitIn P (laurentMonomial e j)) : P ∈ normalizedBlowup V J ∧ P ∈ spec A := by
  have hPA : P ∈ spec A := hVar.chart_mem hVv hAV hPV hAP
  refine ⟨(hN.of_princ hVv hJ hPV).mpr ⟨1, ?_⟩, hPA⟩
  rw [hGen.2 P hPA, spanIn_one]
  exact Set.Subset.antisymm (spanIn_subset_self (hGen.1.trans hAP))
    (subset_spanIn_of_isUnitIn (Submodule.subset_span ⟨j, hj, rfl⟩) hu)

theorem mem_spec_of_mem_normalizedBlowup_of_isUnitIn (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hVv : IsNormalSeparatedVariety V) (hJ : IsCoherentIdeal V J)
    (hAV : spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPN : P ∈ normalizedBlowup V J) (hAP : A ≤ P) (hu : IsUnitIn P (laurentMonomial e j)) : P ∈ V ∧ P ∈ spec A := by
  have hNv := (hN.var hVv hJ).1
  have hloc := isLocalSubalgebra_of_mem hB hVar hNv hPN
  obtain ⟨P₀, ⟨hP₀A, hdom⟩, -⟩ := hB.centre hloc hAP
  have hAP₀ := le_of_mem_spec hP₀A
  have hjP₀ : laurentMonomial e j ∈ P₀ := hAP₀ (hGen.1 ⟨j, hj, rfl⟩)
  have hu₀ : IsUnitIn P₀ (laurentMonomial e j) := by
    by_contra hn
    exact (hdom.2 ⟨hjP₀, hn⟩).2 hu
  have hP₀N := (mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj (hAV hP₀A) hAP₀ hu₀).1
  have heq := hVar.dom_eq hNv hPN hP₀N hloc (LocalSubalgebras.dominates_refl P) hdom
  rw [heq]
  exact ⟨hAV hP₀A, hP₀A⟩
end

theorem ne_of_smul_eq_weighted_sum {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)} {wt : Fin n → ℚ}
    (hinj : Function.Injective φ) (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) (hwnn : ∀ i, 0 ≤ wt i)
    (htwo : 2 ≤ {i | 0 < wt i}.ncard) (hface : ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < wt i) {c : ℕ} (hc : 0 < c)
    {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (c : ℚ) * ψ₀ a = ∑ i, wt i * (φ i a : ℚ)) (i₀ : Fin n) : ψ₀ ≠ φ i₀ := by
  intro heq
  obtain ⟨b, -, hb⟩ := hface
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have h0 : ∑ i, wt i * (φ i b : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : 0 < wt i
    · rw [(hb i).mpr h]; simp
    · rw [le_antisymm (not_lt.mp h) (hwnn i)]; simp
  have hb0 : φ i₀ b = 0 := by
    have := hψ b
    rw [h0, heq] at this
    have : (φ i₀ b : ℚ) = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hcq.ne'
      · exact h
    exact_mod_cast this
  have hw₀ := (hb i₀).mp hb0
  obtain ⟨i₁, hi₁, hne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < {i | 0 < wt i}.ncard) i₀
  obtain ⟨a, ha, ha0, ha1⟩ := exists_mem_eq_zero_pos_of_isFacetFunctional_ne (hfac i₀) (hfac i₁) (fun h => hne (hinj h).symm)
  have hsum : wt i₁ * (φ i₁ a : ℚ) ≤ ∑ i, wt i * (φ i a : ℚ) :=
    Finset.single_le_sum (f := fun i => wt i * (φ i a : ℚ))
      (fun i _ => mul_nonneg (hwnn i) (by exact_mod_cast (hfac i).1 a ha)) (Finset.mem_univ i₁)
  have hpos : 0 < wt i₁ * (φ i₁ a : ℚ) := mul_pos hi₁ (by exact_mod_cast ha1)
  have := hψ a
  rw [heq, ha0] at this
  simp at this
  linarith
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end NormalizedBlowupLogChart

section NormalizedBlowupComponents

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ}

theorem components_normalizedBlowup_eq_insert_of_dominates (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k) (hN : NormalizedBlowupProperties k) (hBlowupChartEqAdjoinSaturation : BlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedBaseChange k)
    (hGS : IsGoodOver X π₀ V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) (hGoodOverBlowup : IsGoodOver X π₀ (normalizedBlowup V J))
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ spec A)
    (hRη : R ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) (D : LogChartData V (pullback X π₀) η w e Q R)
    {cc : ℕ} (hc : 0 < cc) {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (cc : ℚ) * ψ₀ a = ∑ i, D.wt i * (D.φ i a : ℚ))
    {Γ : Set (Fin r → ℤ)} (hΓfin : Γ.Finite) (hΓQ : Γ ⊆ Q) (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ))
    (hface : ∀ j ∈ Γ, ∀ F' : Set (Fin r → ℤ), IsFace (saturationAdjoin Q Γ j) F' → (∀ a ∈ Q, a ∈ F' → a = 0) →
      ∃ S' : Set (Fin D.n), ¬ {i | 0 < D.wt i} ⊆ S' ∧ (∃ b ∈ Q, ∀ i, D.φ i b = 0 ↔ i ∈ S') ∧
        (∀ i ∈ S', D.φ i j = 0) ∧ (∃ a ∈ saturationAdjoin Q Γ j, (∀ i ∈ S', D.φ i a = 0) ∧ 0 < ψ₀ a) ∧
        IsFacetFunctional (saturationAdjoin Q Γ j) ψ₀ ∧ (∀ a ∈ F', ψ₀ a = 0) ∧
        (∀ i ∈ S', IsFacetFunctional (saturationAdjoin Q Γ j) (D.φ i) ∧ ∀ a ∈ F', D.φ i a = 0) ∧
        (∀ ψ, IsFacetFunctional (saturationAdjoin Q Γ j) ψ → (∀ a ∈ F', ψ a = 0) → ψ = ψ₀ ∨ ∃ i ∈ S', ψ = D.φ i) ∧
        ∀ ψ, IsFacetFunctional (saturationAdjoin Q Γ j) ψ → (∀ a ∈ saturationAdjoin Q Γ j, (∀ i ∈ S', D.φ i a = 0) → ψ a = 0) →
          ∃ i ∈ S', ψ = D.φ i)
    {R' : Subalgebra k K} (hR'N : R' ∈ normalizedBlowup V J) (hdom : Dominates R' R) :
    (∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R,
        IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
        ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (normalizedBlowup V J) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
          ∀ m ∈ monomials (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrder V (pullback X π₀) η w m := by
  have hVv := hGS.2.2.1
  have hNv := (hN.var hVv hJ).1
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hAR' : A ≤ R' := hAR.trans hdom.1
  obtain ⟨s, ⟨j, hj, rfl⟩, -, hR'B⟩ := (hN.charts hVv hAV hGen).mp ⟨hR'N, hAR'⟩
  obtain ⟨M, hMs, hQM, hspecN, -, hchB⟩ := exists_isLogChart_normalizedBlowupChart hB hI hN hBlowupChartEqAdjoinSaturation hCS hGS hch hAV hGen hΓfin hΓQ hj
  have hMm : ∀ a, a ∈ M ↔ a ∈ saturationAdjoin Q Γ j := fun a => by rw [← hMs]; rfl
  have hBR' := le_of_mem_spec hR'B
  have hmB : ∀ a ∈ M, laurentMonomial e a ∈ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) := fun a ha => laurentMonomial_mem_of_isLogChart hchB ha
  let F' : Set (Fin r → ℤ) := {a | a ∈ saturationAdjoin Q Γ j ∧ IsUnitIn R' (laurentMonomial e a)}
  have hF'face : IsFace (saturationAdjoin Q Γ j) F' := by
    refine ⟨fun a ha => ha.1, ⟨(hMm 0).mp M.zero_mem, by rw [MonomialNonUnits.laurentMonomial_zero]; exact LocalSubalgebras.isUnitIn_one R'⟩, ?_, ?_⟩
    · rintro a ⟨ha, hua⟩ b ⟨hb, hub⟩
      refine ⟨(hMm _).mp (M.add_mem ((hMm a).mpr ha) ((hMm b).mpr hb)), ?_⟩
      rw [MonomialNonUnits.laurentMonomial_add]; exact LocalSubalgebras.IsUnitIn.mul hua hub
    · rintro a ha b hb ⟨-, hab⟩
      rw [MonomialNonUnits.laurentMonomial_add] at hab
      exact ⟨ha, LocalSubalgebras.IsUnitIn.of_mul_left hab (hBR' (hmB a ((hMm a).mpr ha))) (hBR' (hmB b ((hMm b).mpr hb)))⟩
  have hF'Q : ∀ a ∈ Q, a ∈ F' → a = 0 := by
    rintro a ha ⟨-, hu⟩
    apply hpt a ha
    by_contra hn
    exact (hdom.2 ⟨hAR (laurentMonomial_mem_of_isLogChart hch ha), hn⟩).2 hu
  obtain ⟨S', hS1, -, hS3, -, hS5, hFaceOfUnit, hS7, hS8, hS9⟩ := hface j hj F' hF'face hF'Q
  let G : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | a ∈ M ∧ ∀ i ∈ S', D.φ i a = 0}
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, fun i hi => by
        rw [map_add, ha.2 i hi, hb.2 i hi, add_zero]⟩
      zero_mem' := ⟨M.zero_mem, fun i _ => map_zero _⟩ }
  have hFaceLeMonoid : G ≤ M := fun a ha => ha.1
  have hφnn : ∀ i ∈ S', ∀ a ∈ M, 0 ≤ D.φ i a := fun i hi a ha => (hS7 i hi).1.1 a ((hMm a).mp ha)
  have hGface : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ G → a ∈ G := by
    intro a ha b hb hab
    refine ⟨ha, fun i hi => ?_⟩
    have h0 := hab.2 i hi
    rw [map_add] at h0
    have := hφnn i hi a ha
    have := hφnn i hi b hb
    omega
  have hF'G : ∀ a ∈ M, IsUnitIn R' (laurentMonomial e a) → a ∈ G := fun a ha hu =>
    ⟨ha, fun i hi => (hS7 i hi).2 a ⟨(hMm a).mp ha, hu⟩⟩
  obtain ⟨R'', hR''B, hR'R'', hR''G⟩ :=
    hCF K (pullback X π₀) _ r c d e M G y W a₀ hchB hFaceLeMonoid hGface R' hR'B hF'G
  have hjM : j ∈ M := hQM (hΓQ hj)
  have huj'' : IsUnitIn R'' (laurentMonomial e j) := (hR''G j hjM).mpr ⟨hjM, hS3⟩
  have hAR'' : A ≤ R'' := hAR'.trans hR'R''
  obtain ⟨hR''V, -⟩ := mem_spec_of_mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj (hspecN hR''B) hAR'' huj''
  have hRR'' : R ≤ R'' := hdom.1.trans hR'R''
  obtain ⟨ρ, hρV, hR''ρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS R'' hR''V 1 (one_mem_monomials (pullback_subset_of_isGoodOver hGS _))
  have hcρ : components V (pullback X π₀) ρ = components V (pullback X π₀) R'' := by
    ext ξ
    constructor
    · intro hξ; exact ⟨hξ.1, hR''ρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ; exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one_eq_zero_of_mem hL hGS hξ.1 hξ.2.2), hξ.2.2⟩
  have hcompN : ∀ ξ ∈ components V (pullback X π₀) R'', ξ ∈ normalizedBlowup V J := fun ξ hξ =>
    (mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj hξ.1 (hAR''.trans hξ.2.1) (LocalSubalgebras.IsUnitIn.mono hξ.2.1 huj'')).1
  obtain ⟨c1, c2, -, -⟩ := hCC K X π₀ (normalizedBlowup V J) _ r c d e M y W a₀ hGoodOverBlowup hchB hspecN R'' hR''B
  obtain ⟨d1, d2, d3, -⟩ := hCC K X π₀ (normalizedBlowup V J) _ r c d e M y W a₀ hGoodOverBlowup hchB hspecN R' hR'B
  have hfacM : ∀ ψ, IsFacetFunctional (M : Set (Fin r → ℤ)) ψ ↔ IsFacetFunctional (saturationAdjoin Q Γ j) ψ := fun ψ => by rw [hMs]
  have hidx : ∀ ξ ∈ components V (pullback X π₀) R, ∀ i, (∀ a, ord (pullback X π₀) ξ (laurentMonomial e a) = D.φ i a) → D.f i = ξ := by
    intro ξ hξ i hi
    obtain ⟨i₀, rfl⟩ := D.surj ξ hξ
    have : D.φ i₀ = D.φ i := AddMonoidHom.ext fun a => by rw [← D.ordE, hi]
    rw [D.inj this]
  have hsub1 : ∀ ξ ∈ components V (pullback X π₀) R'', ∃ i ∈ S', D.f i = ξ := by
    intro ξ hξ
    obtain ⟨ψ, hψf, hψu, hψo⟩ := c1 ξ ⟨hcompN ξ hξ, hξ.2.1, hξ.2.2⟩
    obtain ⟨i, hi, rfl⟩ := hS9 ψ ((hfacM ψ).mp hψf) (fun a ha h0 =>
      hψu a ((hMm a).mpr ha) ((hR''G a ((hMm a).mpr ha)).mpr ⟨(hMm a).mpr ha, h0⟩))
    exact ⟨i, hi, hidx ξ ⟨hξ.1, hRR''.trans hξ.2.1, hξ.2.2⟩ i hψo⟩
  have hsub2 : ∀ i ∈ S', D.f i ∈ components V (pullback X π₀) R'' := by
    intro i hi
    obtain ⟨ξ, hξ, hξo⟩ := c2 (D.φ i) ((hfacM _).mpr (hS7 i hi).1)
      (fun a ha hu => ((hR''G a ha).mp hu).2 i hi)
    obtain ⟨hξV, -⟩ := mem_spec_of_mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj hξ.1 (hAR''.trans hξ.2.1)
      (LocalSubalgebras.IsUnitIn.mono hξ.2.1 huj'')
    rw [hidx ξ ⟨hξV, hRR''.trans hξ.2.1, hξ.2.2⟩ i hξo]
    exact ⟨hξV, hξ.2.1, hξ.2.2⟩
  obtain ⟨ξ', hξ'c, hξ'o⟩ := d2 ψ₀ ((hfacM _).mpr hS5) (fun a ha hu => hFaceOfUnit a ⟨(hMm a).mp ha, hu⟩)
  have hnsub : ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) := by
    intro hsub
    obtain ⟨i, hipos, hiS⟩ := Set.not_subset.mp hS1
    have hfi := hsub ((D.wpos i).mp hipos)
    rw [hcρ] at hfi
    obtain ⟨i', hi', heq⟩ := hsub1 _ hfi
    have : i' = i := D.inj (AddMonoidHom.ext fun a => by rw [← D.ordE, ← D.ordE, heq])
    exact hiS (this ▸ hi')
  refine ⟨?_, ρ, hρV, hRR''.trans hR''ρ, hR'R''.trans hR''ρ, fun hle => hnsub fun ξ hξ =>
    ⟨hξ.1, hle.trans hξ.2.1, hξ.2.2⟩, hρS, hnsub, ξ', cc, hc, ?_, ?_, ?_⟩
  · intro m' hm'
    obtain ⟨a, -, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial hchB hR'B hm'
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_sub_eq_of_closure_eq_top hch.2.2.2.1 a
    refine ⟨laurentMonomial e a₁, laurentMonomial_mem_monomials_of_isLogChart hch hRA (pullback_subset_of_isGoodOver hGS _) ha₁, laurentMonomial e a₂,
      laurentMonomial_mem_monomials_of_isLogChart hch hRA (pullback_subset_of_isGoodOver hGS _) ha₂, ?_⟩
    have : m' * laurentMonomial e a₂ / laurentMonomial e a₁ = m' / laurentMonomial e (a₁ - a₂) := by
      rw [laurentMonomial_sub]; field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a₁, MonomialNonUnits.laurentMonomial_ne_zero e a₂]
    rw [this]; exact hu
  · intro hξ'V
    obtain ⟨i₀, hi₀⟩ := D.surj ξ' ⟨hξ'V, hdom.1.trans hξ'c.2.1, hξ'c.2.2⟩
    exact ne_of_smul_eq_weighted_sum D.inj D.facet D.wnn D.two D.face hc hψ i₀
      (AddMonoidHom.ext fun a => by rw [← hξ'o a, ← D.ordE i₀ a, hi₀])
  · ext ξ
    constructor
    · intro hξ
      obtain ⟨ψ, hψf, hψu, hψo⟩ := d1 ξ hξ
      rcases hS8 ψ ((hfacM ψ).mp hψf) (fun a ha => hψu a ((hMm a).mpr ha.1) ha.2) with rfl | ⟨i, hi, rfl⟩
      · rw [d3 ξ hξ ξ' hξ'c (fun a => by rw [hψo, hξ'o])]
        exact Set.mem_insert _ _
      · have hfi := hsub2 i hi
        have hfiN : D.f i ∈ components (normalizedBlowup V J) (pullback X π₀) R' :=
          ⟨hcompN _ hfi, hR'R''.trans hfi.2.1, hfi.2.2⟩
        rw [d3 ξ hξ (D.f i) hfiN (fun a => by rw [hψo, D.ordE])]
        exact Set.mem_insert_of_mem _ (hcρ ▸ hfi)
    · rintro (rfl | hξ)
      · exact hξ'c
      · rw [hcρ] at hξ
        exact ⟨hcompN ξ hξ, hR'R''.trans hξ.2.1, hξ.2.2⟩
  · intro m hm
    obtain ⟨a, ha, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial hch hRA hm
    have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a]
    have hξ'pt : IsPoint ξ' := isPoint_of_mem hNv hξ'c.1
    have h1 : ord (pullback X π₀) ξ' m = ψ₀ a := by
      conv_lhs => rw [hsplit]
      rw [ord_unit_mul hL hξ'pt hξ'c.2.2 (LocalSubalgebras.IsUnitIn.mono (hdom.1.trans hξ'c.2.1) hu), hξ'o]
    have h2 : weightedOrder V (pullback X π₀) η w m = weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
      conv_lhs => rw [hsplit]
      exact weightedOrder_unit_mul hL hGS hRη hu _
    rw [h1, h2, D.wsumE a ha, hψ a]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end NormalizedBlowupComponents

section StarBlowupChartOfLogChart

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

def IsStarBlowupChartOver {k K : Type u} [Field k] [Field K] [Algebra k K] (X : BirationalSpace k K) (π₀ : IdealSheaf k K) (V : BirationalSpace k K)
    (η : Subalgebra k K) (w : components V (pullback X π₀) η → ℚ) (N : ℕ) (R R' : Subalgebra k K) : Prop :=
  IsLogRegular (pullback X π₀) R' ∧
  (∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
  ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
    ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
    ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
      components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N)) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
      ∀ m ∈ monomials (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrder V (pullback X π₀) η w m

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem exists_dvd_isStarBlowupChartOver_of_logChart (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k) (hN : NormalizedBlowupProperties k) (hBlowupChartEqAdjoinSat : BlowupChartEqAdjoinSaturation k)
    (hCS : LogChartSaturatedBaseChange k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η)
    (hw : ∀ ξ, 0 < w ξ) (hint : ∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R₀ : Subalgebra k K} (hR₀A : R₀ ∈ spec A)
    (hR₀η : R₀ ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R₀ (laurentMonomial e a) → a = 0)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R₀ ≤ ρ) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R₂ ∈ spec A, R₂ ≤ η →
      components V (pullback X π₀) R₂ = components V (pullback X π₀) R₀ →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R₂ → IsStarBlowupChartOver X π₀ V η w N R₂ R' := by
  obtain ⟨D⟩ := logChartData_nonempty hI hL hCG hMonomialDivisorUnitMul hCC hGS hηV hw hint hcard hch hAV hR₀A hR₀η hpt
  obtain ⟨N₀, hN₀, cc, hcc, ψ₀, hψ, hPsiSpec⟩ := hStarSubdivisionNormalFan r Q (Fin D.n) D.φ D.wt hch.2.1 D.memQ D.pointed D.inj
    D.facet D.wnn D.two D.face D.integ
  refine ⟨N₀, hN₀, fun N hNpos hdvd R₂ hR₂A hR₂η hcomp R' hR'N hdom => ?_⟩
  obtain ⟨Γ, hΓfin, hΓ, hcov, hface⟩ := hPsiSpec N hNpos hdvd
  have hJ := isCoherentIdeal_starIdeal hB hVar hI hL hGC hCG hMonomialDivisorUnitMul hGS hηV hηS hw hcard N
  have hIsGoodOverBlowup := hL.isGoodOver_normalizedBlowup K X π₀ V _ hGS hJ (fun R _ => isMonomialIdeal_starIdeal V (pullback X π₀) η w N R)
  have hGen := isGeneratedOn_starIdeal hI hL hCG hMonomialDivisorUnitMul hGS hηV hηS hw hch hAV hR₀A hR₀η hU (N := N) (Γ := Γ)
    (fun g hg => ⟨(hΓ g hg).1, by rw [D.wsumE g (hΓ g hg).1]; exact (hΓ g hg).2⟩)
    (fun a ha h => hcov a ha (by rw [← D.wsumE a ha]; exact h))
  have hpt₂ := eq_zero_of_isUnitIn_of_components_subset hL hCC hGS hch hAV hR₀A hR₂A hpt (fun x hx => by rw [hcomp]; exact hx)
  obtain ⟨hmono, hrest⟩ := components_normalizedBlowup_eq_insert_of_dominates hB hVar hI hL hCG hMonomialDivisorUnitMul hCC hCF hN hBlowupChartEqAdjoinSat hCS hGS hJ hIsGoodOverBlowup hch hAV hR₂A hR₂η hpt₂
    (D.ofCompsEq hcomp) hcc hψ hΓfin (fun g hg => (hΓ g hg).1) hGen hface hR'N hdom
  exact ⟨hIsGoodOverBlowup.2.2.2.2 R' hR'N, hmono, hrest⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

end StarBlowupChartOfLogChart

section StarSubdivisionCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem exists_dvd_isStarBlowupChartOver_of_components_eq (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k) (hN : NormalizedBlowupProperties k)
    (hBlowupChartEqAdjoinSaturation : BlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedBaseChange k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) (C : Set (Subalgebra k K)) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R, R ∈ V → R ≤ η → components V (pullback X π₀) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R → IsStarBlowupChartOver X π₀ V η w N R R' := by
  have hex : ∀ i : {R : Subalgebra k K // R ∈ V ∧ R ≤ η ∧ components V (pullback X π₀) R = C},
      ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
        (W : Fin d → K) (a₀ : Fin r → ℤ), IsLogChart (pullback X π₀) A e Q y W a₀ ∧ spec A ⊆ V ∧ i.1 ∈ spec A ∧
        (∀ a ∈ Q, IsUnitIn i.1 (laurentMonomial e a) → a = 0) ∧
        (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → i.1 ≤ ρ) :=
    fun i => exists_isLogChart_at hB hVar hI hL hGC hGS i.2.1
  choose A r c d e Q y W a₀ hA using hex
  obtain ⟨s, hsfin, hcov⟩ := hVar.subcover (fun i => spec (A i)) hGS.2.2.1
    (fun i => isOpenIn_spec (hA i).1.1 (hA i).2.1)
  obtain ⟨n, hn, hP⟩ := exists_pos_forall_dvd_of_finite (fun i N => ∀ R₂ ∈ spec (A i), R₂ ≤ η →
      components V (pullback X π₀) R₂ = components V (pullback X π₀) i.1 →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R₂ → IsStarBlowupChartOver X π₀ V η w N R₂ R') s hsfin
    (fun i _ => exists_dvd_isStarBlowupChartOver_of_logChart hB hVar hI hL hGC hCG hMonomialDivisorEqUnitMulMonomial hCC hCF hN hBlowupChartEqAdjoinSaturation hCS hStarSubdivisionNormalFan hGS hηV hηS hw hint hcard
      (hA i).1 (hA i).2.1 (hA i).2.2.1 i.2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2)
  refine ⟨n, hn, fun N hNpos hdvd R hRV hRη hRC R' hR'N hdom => ?_⟩
  have hRi : R ∈ ⋃ i, spec (A i) := Set.mem_iUnion.mpr ⟨⟨R, hRV, hRη, hRC⟩, (hA _).2.2.1⟩
  rw [hcov] at hRi
  obtain ⟨i, hi, hRAi⟩ := Set.mem_iUnion₂.mp hRi
  exact hP i hi N hNpos hdvd R hRAi hRη (hRC.trans i.2.2.2.symm) R' hR'N hdom
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
universe u

theorem starSubdivisionCharts (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hCC : ComponentsEqChartFacets k) (hCF : LogChartFaceIsUnitFace k)
    (hN : NormalizedBlowupProperties k) (hBlowupChartEqAdjoinSaturation : BlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedBaseChange k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) : StarSubdivisionCharts k := by
  intro K _ _ X π₀ V hGS η hηV hηS w hw hint hcard
  have hsub := pullback_subset_of_isGoodOver hGS
  have hcls : ((fun R => components V (pullback X π₀) R) '' {R | R ∈ V ∧ R ≤ η}).Finite := by
    apply ((hL.strata K X π₀ V hGS).image (fun R => components V (pullback X π₀) R)).subset
    rintro C ⟨R, ⟨hRV, -⟩, rfl⟩
    obtain ⟨ρ, hρV, hRρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS R hRV 1 (one_mem_monomials (hsub _))
    refine ⟨ρ, ⟨hρV, hρS⟩, ?_⟩
    ext ξ
    constructor
    · intro hξ
      exact ⟨hξ.1, hRρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ
      exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one_eq_zero_of_mem hL hGS hξ.1 hξ.2.2), hξ.2.2⟩
  obtain ⟨N₀, hN₀, hP⟩ := exists_pos_forall_dvd_of_finite (fun C N => ∀ R, R ∈ V → R ≤ η → components V (pullback X π₀) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R → IsStarBlowupChartOver X π₀ V η w N R R') _ hcls
    (fun C _ => exists_dvd_isStarBlowupChartOver_of_components_eq hB hVar hI hL hGC hCG hMonomialDivisorEqUnitMulMonomial hCC hCF hN hBlowupChartEqAdjoinSaturation hCS hStarSubdivisionNormalFan hGS hηV hηS hw hint hcard C)
  refine ⟨N₀, hN₀, fun N hNpos hdvd => ⟨isCoherentIdeal_starIdeal hB hVar hI hL hGC hCG hMonomialDivisorEqUnitMulMonomial hGS hηV hηS hw hcard N,
    fun R _ => isMonomialIdeal_starIdeal V (pullback X π₀) η w N R, fun R hRV hRη R' hR'N hdom => ?_⟩⟩
  exact hP _ ⟨R, ⟨hRV, hRη⟩, rfl⟩ N hNpos hdvd R hRV hRη rfl R' hR'N hdom

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end StarSubdivisionCharts
