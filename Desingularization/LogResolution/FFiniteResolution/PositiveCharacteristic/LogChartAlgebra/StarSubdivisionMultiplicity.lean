module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.OrderAndMonomials
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section RelabelLattice

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
universe u v

def compEquivAddHom {C : Type u} {D : Type v} (e : C ≃ D) : (D → ℤ) →+ (C → ℤ) where
  toFun μ := μ ∘ e
  map_zero' := rfl
  map_add' _ _ := rfl

theorem compEquivAddHom_surjective {C : Type u} {D : Type v} (e : C ≃ D) : Function.Surjective (compEquivAddHom e) :=
  fun f => ⟨f ∘ e.symm, by ext c; simp [compEquivAddHom]⟩

def relabelLattice {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) : AddSubgroup (D → ℤ) :=
  Λ.comap (compEquivAddHom e)

theorem mem_relabelLattice {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) (μ : D → ℤ) :
    μ ∈ relabelLattice e Λ ↔ μ ∘ e ∈ Λ := Iff.rfl

theorem index_relabelLattice {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) :
    (relabelLattice e Λ).index = Λ.index :=
  AddSubgroup.index_comap_of_surjective Λ (compEquivAddHom_surjective e)

theorem finiteIndex_relabelLattice_iff {C : Type u} {D : Type v} (e : C ≃ D) (Λ : AddSubgroup (C → ℤ)) :
    (relabelLattice e Λ).FiniteIndex ↔ Λ.FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff, AddSubgroup.finiteIndex_iff, index_relabelLattice]

theorem exists_int_weightedSum_of_mem_closure {C : Type u} [Fintype C] (w : C → ℚ) (S : Set (C → ℤ))
    (h : ∀ s ∈ S, ∃ z : ℤ, ∑ j, w j * (s j : ℚ) = z) : ∀ l ∈ AddSubgroup.closure S, ∃ z : ℤ, ∑ j, w j * (l j : ℚ) = z := by
  intro l hl
  induction hl using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, ha, hb]⟩
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, ha]⟩

theorem exists_mem_nonneg_eq_zero_iff_mem {C : Type u} (Λ : AddSubgroup (C → ℤ)) (hΛ : Λ.FiniteIndex) (T : Set C) :
    ∃ l ∈ Λ, (∀ j, 0 ≤ l j) ∧ ∀ j, (l j = 0 ↔ j ∈ T) := by
  classical
  have h0 : Λ.index ≠ 0 := AddSubgroup.finiteIndex_iff.1 hΛ
  refine ⟨Λ.index • (fun j => if j ∈ T then (0 : ℤ) else 1), AddSubgroup.nsmul_index_mem Λ _, ?_, ?_⟩
  · intro j; by_cases hj : j ∈ T <;> simp [hj]
  · intro j; by_cases hj : j ∈ T <;> simp [hj, h0]

theorem exists_integral_weight_mem_unitBox (hE : ExistsNonzeroDualPointInUnitBox) {C : Type u} [Fintype C] (Λ : AddSubgroup (C → ℤ)) (h1 : Λ.FiniteIndex)
    (h2 : Λ ≠ ⊤) : ∃ w : C → ℚ, (∀ l ∈ Λ, ∃ z : ℤ, ∑ j, w j * (l j : ℚ) = z) ∧ w ≠ 0 ∧ ∀ j, 0 ≤ w j ∧ w j < 1 := by
  classical
  let e := Fintype.equivFin C
  have h1' : (relabelLattice e Λ).FiniteIndex := (finiteIndex_relabelLattice_iff _ _).2 h1
  have h2' : relabelLattice e Λ ≠ ⊤ := by
    intro ht; apply h2
    rw [eq_top_iff]; intro l _
    have : (l ∘ e.symm) ∈ relabelLattice e Λ := by rw [ht]; trivial
    rw [mem_relabelLattice] at this
    have e2 : (l ∘ e.symm) ∘ e = l := by ext c; simp
    rwa [e2] at this
  obtain ⟨w, hw, hw0, hwb⟩ := hE (Fin (Fintype.card C)) (relabelLattice e Λ) h1' h2'
  refine ⟨w ∘ e, ?_, ?_, fun j => hwb (e j)⟩
  · intro l hl
    have : l ∘ e.symm ∈ relabelLattice e Λ := by
      rw [mem_relabelLattice]
      have e2 : (l ∘ e.symm) ∘ e = l := by ext c; simp
      rwa [e2]
    obtain ⟨z, hz⟩ := hw _ this
    refine ⟨z, ?_⟩
    rw [← hz]
    exact Fintype.sum_equiv e _ _ (fun c => by simp)
  · intro h; apply hw0
    ext i
    have := congrFun h (e.symm i)
    simpa using this

theorem finiteIndex_and_index_lt_of_starSubdivision (hS : StarSubdivisionIndexLT) {C C' : Type u} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
    (Λ : AddSubgroup (C → ℤ)) (Λ' : AddSubgroup (C' → ℤ)) (Φ : C' → C → ℚ) (o : C') (g : C' → C) (v : C → ℚ) (i : C)
    (hΛ : Λ.FiniteIndex)
    (himg : ∀ μ : C' → ℤ, μ ∈ Λ' ↔ ∃ l ∈ Λ, ∀ ξ, (μ ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ))
    (hΦo : Φ o = v) (hΦ : ∀ ξ, ξ ≠ o → Φ ξ = Pi.single (g ξ) 1)
    (hg : ∀ ξ ξ', ξ ≠ o → ξ' ≠ o → g ξ = g ξ' → ξ = ξ') (hv0 : ∀ j, 0 ≤ v j)
    (hvd : ∀ l ∈ Λ, ∃ z : ℤ, ∑ j, v j * (l j : ℚ) = z) (hv1 : ∀ j, v j < 1) (hvi : 0 < v i)
    (hgi : ∀ ξ, ξ ≠ o → g ξ ≠ i) : Λ'.FiniteIndex ∧ Λ'.index < Λ.index := by
  let eC := Fintype.equivFin C
  let eD := Fintype.equivFin C'
  have sumC : ∀ f : C → ℚ, ∑ j, f j = ∑ y, f (eC.symm y) := fun f =>
    Fintype.sum_equiv eC _ _ (fun c => by simp)
  have key := hS (Fin (Fintype.card C)) (Fin (Fintype.card C')) (relabelLattice eC Λ) (relabelLattice eD Λ')
    (fun x y => Φ (eD.symm x) (eC.symm y)) (eD o) (fun x => eC (g (eD.symm x))) (v ∘ eC.symm) (eC i)
    ((finiteIndex_relabelLattice_iff _ _).2 hΛ) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [finiteIndex_relabelLattice_iff, index_relabelLattice, index_relabelLattice] at key; exact key
  · intro μ
    rw [mem_relabelLattice, himg]
    constructor
    · rintro ⟨l, hl, h⟩
      refine ⟨l ∘ eC.symm, by rw [mem_relabelLattice]; convert hl; ext c; simp, fun x => ?_⟩
      have := h (eD.symm x)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      rw [this, sumC]; simp
    · rintro ⟨l₁, hl₁, h⟩
      refine ⟨l₁ ∘ eC, hl₁, fun ξ => ?_⟩
      have := h (eD ξ)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this ⊢
      rw [this, sumC]; simp
  · refine ⟨?_, fun x hx => ?_, fun x x' hx hx' he => ?_, fun j => hv0 _⟩
    · ext y; simp [hΦo]
    · have hx2 : eD.symm x ≠ o := fun h => hx (by rw [← h]; simp)
      ext y
      simp only [hΦ _ hx2, Pi.single_apply, Equiv.symm_apply_eq]
    · have := hg _ _ (fun h => hx (by rw [← h]; simp)) (fun h => hx' (by rw [← h]; simp)) (eC.injective he)
      simpa using congrArg eD this
  · intro l₁ hl₁
    obtain ⟨z, hz⟩ := hvd _ hl₁
    refine ⟨z, ?_⟩
    rw [← hz, sumC]; simp [compEquivAddHom]
  · intro j; exact hv1 _
  · simpa using hvi
  · intro x hx h
    have hx2 : eD.symm x ≠ o := fun h' => hx (by rw [← h']; simp)
    exact hgi _ hx2 (eC.injective h)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices

end RelabelLattice

section OrderLattice

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def orderLattice (π : IdealSheaf k K) (S : Set (Subalgebra k K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_orderLattice (V : BirationalSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : monomialLattice V π R = orderLattice π (components V π R) (monomials π R) := rfl

theorem orderLattice_index_dvd (π : IdealSheaf k K) : ∀ (S S' : Set (Subalgebra k K)) (_ : S = S') (M M' : Set K),
    (∀ m ∈ M', ∃ m₀ ∈ M, ∀ ξ ∈ S, ord π ξ m = ord π ξ m₀) → (orderLattice π S M).index ∣ (orderLattice π S' M').index := by
  intro S S' h M M' hM
  subst h
  apply AddSubgroup.index_dvd_of_le
  rw [orderLattice, AddSubgroup.closure_le]
  rintro x ⟨m, hm, rfl⟩
  obtain ⟨m₀, hm₀, he⟩ := hM m hm
  apply AddSubgroup.subset_closure
  exact ⟨m₀, hm₀, funext fun ξ => (he ξ.1 ξ.2).symm⟩

theorem orderLattice_index_congr (π : IdealSheaf k K) : ∀ (S S' : Set (Subalgebra k K)) (_ : S = S') (M : Set K),
    (orderLattice π S M).index = (orderLattice π S' M).index ∧ ((orderLattice π S M).FiniteIndex ↔ (orderLattice π S' M).FiniteIndex) := by
  intro S S' h M
  subst h
  exact ⟨rfl, Iff.rfl⟩

noncomputable def extendWeightsByZero {V W : BirationalSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} (w : components V π η → ℚ)
    (j : components W π R) : ℚ := by
  classical
  exact if h : j.1 ∈ components V π η then w ⟨j.1, h⟩ else 0

theorem weightedOrder_eq_sum_extendWeightsByZero {V W : BirationalSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} (hsub : components V π η ⊆ components W π R)
    [Fintype (components W π R)] (w : components V π η → ℚ) (m : K) :
    weightedOrder V π η w m = ∑ j : components W π R, extendWeightsByZero w j * (ord π j.1 m : ℚ) := by
  classical
  let F : Subalgebra k K → ℚ := fun ξ => (if h : ξ ∈ components V π η then w ⟨ξ, h⟩ else 0) * (ord π ξ m : ℚ)
  have e1 : weightedOrder V π η w m = ∑ᶠ ξ : components V π η, F ξ := by
    unfold weightedOrder
    apply finsum_congr
    intro ξ
    simp [F, ξ.2]
  rw [e1, finsum_set_coe_eq_finsum_mem]
  rw [finsum_mem_inter_support_eq' F (components V π η) (components W π R) ?_]
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro j _
    simp [F, extendWeightsByZero]
  · intro x hx
    constructor
    · intro h
      exact hsub h
    · intro _
      by_contra hn
      exact hx (by simp [F, hn])

section
variable {X : BirationalSpace k K} {π₀ : IdealSheaf k K}

theorem exists_stratum_le_components_eq_index_dvd (hL : LocalToricProperties k) (hI : IdealSheafProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ η ∈ strata V (pullback X π₀), R ≤ η ∧ components V (pullback X π₀) η = components V (pullback X π₀) R ∧
      (monomialLattice V (pullback X π₀) R).index ∣ (monomialLattice V (pullback X π₀) η).index := by
  obtain ⟨η, hη, hRη, hst, -, hc⟩ := hL.face K X π₀ V hG R hR 1 (one_mem_monomials hI hG hR)
  have hcomps : components V (pullback X π₀) η = components V (pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, hRη.trans h2, h3⟩
    · intro hξ
      refine ⟨hξ.1, ?_, hξ.2.2⟩
      exact (hc ξ hξ).2 (ord_one hL (isPoint_of_mem hG.2.2.1 hξ.1) hξ.2.2 (one_mem_monomials hI hG hξ.1))
  refine ⟨η, ⟨hη, hst⟩, hRη, hcomps, ?_⟩
  rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
  refine orderLattice_index_dvd _ _ _ hcomps.symm _ _ ?_
  intro m hm
  obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K X π₀ V hG R hR η hη hRη).2 m hm
  refine ⟨m₀, hm₀, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (pullback X π₀) η := hcomps ▸ hξ
  exact ord_eq_of_isUnitIn_div hL (isPoint_of_mem hG.2.2.1 hξ'.1) hξ'.2.2 hm₀.2.1 (isUnitIn_of_le hξ'.2.1 hu)

theorem strata_finite (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V) : (strata V (pullback X π₀)).Finite :=
  hL.strata K X π₀ V hG

theorem index_monomialLattice_le_maxMultiplicity (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ strata V (pullback X π₀)) : (monomialLattice V (pullback X π₀) R).index ≤ maxMultiplicity V (pullback X π₀) :=
  le_csSup ((strata_finite hL hG).image _).bddAbove ⟨R, hR, rfl⟩

theorem exists_index_monomialLattice_eq_maxMultiplicity (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V) (hne : (strata V (pullback X π₀)).Nonempty) :
    ∃ R ∈ strata V (pullback X π₀), (monomialLattice V (pullback X π₀) R).index = maxMultiplicity V (pullback X π₀) := by
  obtain ⟨R, hR, he⟩ :=
    Nat.sSup_mem (hne.image (fun R => (monomialLattice V (pullback X π₀) R).index)) ((strata_finite hL hG).image _).bddAbove
  exact ⟨R, hR, he⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices

end OrderLattice

section MonomialLatticeIndexDecrease

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}

theorem sum_mul_intCast_sub {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a b : C → ℤ) :
    ∑ j, Φ ξ j * (((a - b) j : ℤ) : ℚ) = ∑ j, Φ ξ j * (a j : ℚ) - ∑ j, Φ ξ j * (b j : ℚ) := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem sum_mul_intCast_add {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a b : C → ℤ) :
    ∑ j, Φ ξ j * (((a + b) j : ℤ) : ℚ) = ∑ j, Φ ξ j * (a j : ℚ) + ∑ j, Φ ξ j * (b j : ℚ) := by
  simp [mul_add, Finset.sum_add_distrib]

theorem sum_mul_intCast_neg {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a : C → ℤ) :
    ∑ j, Φ ξ j * (((-a) j : ℤ) : ℚ) = - ∑ j, Φ ξ j * (a j : ℚ) := by
  simp [Finset.sum_neg_distrib]

theorem index_monomialLattice_lt_of_dominates (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hS : StarSubdivisionIndexLT) {V W : BirationalSpace k K}
    (hG : IsGoodOver X π₀ V) (hGW : IsGoodOver X π₀ W) {η : Subalgebra k K} (w : components V (pullback X π₀) η → ℚ)
    (hw0 : ∀ ξ, 0 < w ξ) (hw1 : ∀ ξ, w ξ < 1) {R R' : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    (hSR : IsSimplicial V (pullback X π₀) R) (hR' : R' ∈ W) (hd : Dominates R' R)
    (hmono : ∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R,
      IsUnitIn R' (m' * m₂ / m₁))
    {ρ : Subalgebra k K} (hRρ : R ≤ ρ) (hnot : ¬ components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ)
    {ξ' : Subalgebra k K} {c : ℕ} (hc : 0 < c) (hcomps : components W (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ))
    (hord : ∀ m ∈ monomials (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrder V (pullback X π₀) η w m) :
    (monomialLattice W (pullback X π₀) R').FiniteIndex ∧ (monomialLattice W (pullback X π₀) R').index < (monomialLattice V (pullback X π₀) R).index := by
  classical
  letI : Fintype (components V (pullback X π₀) R) := (hL.fin K X π₀ V hG R hR).fintype
  letI : Fintype (components W (pullback X π₀) R') := (hL.fin K X π₀ W hGW R' hR').fintype
  have hsubη : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R := fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
  obtain ⟨i0, hi0, hi0ρ⟩ := Set.not_subset.1 hnot
  let iC : components V (pullback X π₀) R := ⟨i0, hsubη hi0⟩
  let v : components V (pullback X π₀) R → ℚ := fun j => extendWeightsByZero w j / c
  let o : components W (pullback X π₀) R' := ⟨ξ', by rw [hcomps]; exact Set.mem_insert _ _⟩
  have hρmem : ∀ ξ : components W (pullback X π₀) R', ξ ≠ o → ξ.1 ∈ components V (pullback X π₀) ρ := by
    intro ξ hξ
    have h : ξ.1 ∈ insert ξ' (components V (pullback X π₀) ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hξ
    · exact h
  have hmemR : ∀ ξ : components W (pullback X π₀) R', ξ ≠ o → ξ.1 ∈ components V (pullback X π₀) R := by
    intro ξ hξ
    have h := hρmem ξ hξ
    exact ⟨h.1, hRρ.trans h.2.1, h.2.2⟩
  let g : components W (pullback X π₀) R' → components V (pullback X π₀) R :=
    fun ξ => if h : ξ.1 ∈ components V (pullback X π₀) R then ⟨ξ.1, h⟩ else iC
  have hgval : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := by
    intro ξ hξ; simp [g, hmemR ξ hξ]
  let Φ : components W (pullback X π₀) R' → components V (pullback X π₀) R → ℚ :=
    fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hphi : ∀ m ∈ monomials (pullback X π₀) R, ∀ ξ,
      (ord (pullback X π₀) ξ.1 m : ℚ) = ∑ j, Φ ξ j * (ord (pullback X π₀) j.1 m : ℚ) := by
    intro m hm ξ
    by_cases hξ : ξ = o
    · subst hξ
      simp only [Φ, if_true, v]
      have h1 := hord m hm
      rw [weightedOrder_eq_sum_extendWeightsByZero (W := V) (R := R) hsubη] at h1
      have e : ∑ x : components V (pullback X π₀) R, extendWeightsByZero w x / (c : ℚ) * (ord (pullback X π₀) x.1 m : ℚ) =
          (∑ x : components V (pullback X π₀) R, extendWeightsByZero w x * (ord (pullback X π₀) x.1 m : ℚ)) / c := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; ring
      rw [e, ← h1, mul_div_cancel_left₀ _ hcq]
    · simp only [Φ, hξ, if_false, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [hgval ξ hξ]
  have hLR' : IsLocalSubalgebra R' := VarietyProperties.isLocalSubalgebra_of_mem hB hGW.2.2.1 hR'
  have hdecomp : ∀ m' ∈ monomials (pullback X π₀) R', ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R,
      ∀ ξ : components W (pullback X π₀) R',
        ord (pullback X π₀) ξ.1 m' = ord (pullback X π₀) ξ.1 m₁ - ord (pullback X π₀) ξ.1 m₂ := by
    intro m' hm'
    obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
    refine ⟨m₁, h₁, m₂, h₂, fun ξ => ?_⟩
    have hP := isPoint_of_mem hGW.2.2.1 ξ.2.1
    have hC := ξ.2.2.2
    have h₁' := mem_monomials_of_le hI hGW hR' ξ.2.1 ξ.2.2.1 (mem_monomials_of_dominates hB hI hG hR hLR' hd h₁)
    have h₂' := mem_monomials_of_le hI hGW hR' ξ.2.1 ξ.2.2.1 (mem_monomials_of_dominates hB hI hG hR hLR' hd h₂)
    have e : m' * m₂ / m₁ * (m₁ / m₂) = m' := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h₁.2.1 h₂.2.1)]; ring
    have e2 : ord (pullback X π₀) ξ.1 m' = ord (pullback X π₀) ξ.1 (m' * m₂ / m₁ * (m₁ / m₂)) := by rw [e]
    rw [e2, ord_mul_left_of_isUnitIn hL hP hC (isUnitIn_of_le ξ.2.2.1 hu), ord_div hL hP hC h₁' h₂']
  have hback : ∀ l ∈ monomialLattice V (pullback X π₀) R, ∃ μ' ∈ monomialLattice W (pullback X π₀) R',
      ∀ ξ, (μ' ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨tropicalization W (pullback X π₀) R' m,
        AddSubgroup.subset_closure ⟨m, mem_monomials_of_dominates hB hI hG hR hLR' hd hm, rfl⟩,
        fun ξ => hphi m hm ξ⟩
    | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l₁, hl₁, e₁⟩ := hx
      obtain ⟨l₂, hl₂, e₂⟩ := hy
      exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_intCast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
    | neg x _ hx =>
      obtain ⟨l, hl, e⟩ := hx
      exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_intCast_neg, ← e ξ]; simp⟩
  have key := finiteIndex_and_index_lt_of_starSubdivision hS (monomialLattice V (pullback X π₀) R) (monomialLattice W (pullback X π₀) R') Φ o g v iC hSR ?_
    (by simp [Φ]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact key
  · intro μ
    constructor
    · intro hμ
      induction hμ using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨m', hm', rfl⟩ := hx
        obtain ⟨m₁, h₁, m₂, h₂, he⟩ := hdecomp m' hm'
        refine ⟨tropicalization V (pullback X π₀) R m₁ - tropicalization V (pullback X π₀) R m₂,
          AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨m₁, h₁, rfl⟩)
            (AddSubgroup.subset_closure ⟨m₂, h₂, rfl⟩),
          fun ξ => ?_⟩
        rw [sum_mul_intCast_sub]
        have a1 := hphi m₁ h₁ ξ
        have a2 := hphi m₂ h₂ ξ
        simp only [tropicalization] at a1 a2 ⊢
        rw [← a1, ← a2, he ξ]; push_cast; ring
      | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨l₁, hl₁, e₁⟩ := hx
        obtain ⟨l₂, hl₂, e₂⟩ := hy
        exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_intCast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
      | neg x _ hx =>
        obtain ⟨l, hl, e⟩ := hx
        exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_intCast_neg, ← e ξ]; simp⟩
    · rintro ⟨l, hl, hμ⟩
      obtain ⟨μ', hμ', e⟩ := hback l hl
      have : μ = μ' := funext fun ξ => by
        have := (hμ ξ).trans (e ξ).symm
        exact_mod_cast this
      rw [this]; exact hμ'
  · intro ξ hξ; simp [Φ, hξ]
  · intro ξ ξ₂ hξ hξ₂ he
    apply Subtype.ext
    rw [← hgval ξ hξ, ← hgval ξ₂ hξ₂, he]
  · intro j
    apply div_nonneg _ (Nat.cast_nonneg c)
    unfold extendWeightsByZero; split_ifs
    · exact (hw0 _).le
    · exact le_rfl
  · refine exists_int_weightedSum_of_mem_closure v _ (fun s hs => ?_)
    obtain ⟨m, hm, rfl⟩ := hs
    refine ⟨ord (pullback X π₀) ξ' m, ?_⟩
    have := hphi m hm o
    simp only [Φ, if_true] at this
    exact this.symm
  · intro j
    have h0 : 0 ≤ extendWeightsByZero w j := by
      unfold extendWeightsByZero; split_ifs
      · exact (hw0 _).le
      · exact le_rfl
    have h1 : extendWeightsByZero w j < 1 := by
      unfold extendWeightsByZero; split_ifs
      · exact hw1 _
      · exact one_pos
    exact lt_of_le_of_lt (div_le_self h0 (Nat.one_le_cast.2 hc)) h1
  · have : extendWeightsByZero w iC = w ⟨i0, hi0⟩ := by simp [extendWeightsByZero, iC, hi0]
    show 0 < extendWeightsByZero w iC / c
    rw [this]; exact div_pos (hw0 _) (by exact_mod_cast hc)
  · intro ξ hξ h
    apply hi0ρ
    have := congrArg Subtype.val h
    rw [hgval ξ hξ] at this
    rw [← show ξ.1 = i0 from this]; exact hρmem ξ hξ

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices

end MonomialLatticeIndexDecrease

section MaxMultiplicityStratum

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}

theorem exists_stratum_index_eq_maxMultiplicity_ne_top (hI : IdealSheafProperties k) (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V)
    (hSimp : ∀ R ∈ V, IsSimplicial V (pullback X π₀) R) (hns : ∃ R ∈ V, ¬ IsSimpleNormalCrossingsAt (pullback X π₀) R) :
    ∃ R₀ ∈ strata V (pullback X π₀), (monomialLattice V (pullback X π₀) R₀).index = maxMultiplicity V (pullback X π₀) ∧
      monomialLattice V (pullback X π₀) R₀ ≠ ⊤ := by
  obtain ⟨R, hR, hns⟩ := hns
  obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_stratum_le_components_eq_index_dvd hL hI hG hR
  obtain ⟨R₀, hR₀, he⟩ := exists_index_monomialLattice_eq_maxMultiplicity hL hG ⟨ηR, hηR⟩
  refine ⟨R₀, hR₀, he, fun htop => hns ?_⟩
  rw [← AddSubgroup.index_eq_one] at htop
  have h1 : (monomialLattice V (pullback X π₀) ηR).index ≤ 1 := by rw [← htop, he]; exact index_monomialLattice_le_maxMultiplicity hL hG hηR
  have h0 : (monomialLattice V (pullback X π₀) ηR).index ≠ 0 := AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1)
  have h2 : (monomialLattice V (pullback X π₀) ηR).index = 1 := by omega
  rw [h2, Nat.dvd_one, AddSubgroup.index_eq_one] at hdvd
  exact (hL.snc K X π₀ V hG R hR).2 hdvd

theorem exists_monomials_of_mem_monomialLattice (hI : IdealSheafProperties k) (hL : LocalToricProperties k) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) :
    ∀ l ∈ monomialLattice V (pullback X π₀) R, ∃ m₁ ∈ monomials (pullback X π₀) R, ∃ m₂ ∈ monomials (pullback X π₀) R,
      ∀ ξ : components V (pullback X π₀) R, l ξ = ord (pullback X π₀) ξ.1 m₁ - ord (pullback X π₀) ξ.1 m₂ := by
  have h1 := one_mem_monomials hI hG hR
  have hord1 : ∀ ξ : components V (pullback X π₀) R, ord (pullback X π₀) ξ.1 1 = 0 := fun ξ =>
    ord_one hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_of_le hI hG hR ξ.2.1 ξ.2.2.1 h1)
  have hmul : ∀ a ∈ monomials (pullback X π₀) R, ∀ b ∈ monomials (pullback X π₀) R, ∀ ξ : components V (pullback X π₀) R,
      ord (pullback X π₀) ξ.1 (a * b) = ord (pullback X π₀) ξ.1 a + ord (pullback X π₀) ξ.1 b := fun a ha b hb ξ =>
    ord_mul hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_of_le hI hG hR ξ.2.1 ξ.2.2.1 ha)
      (mem_monomials_of_le hI hG hR ξ.2.1 ξ.2.2.1 hb)
  intro l hl
  induction hl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨m, hm, 1, h1, fun ξ => by simp [tropicalization, hord1 ξ]⟩
  | zero => exact ⟨1, h1, 1, h1, fun ξ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, ha₁, a₂, ha₂, ea⟩ := hx
    obtain ⟨b₁, hb₁, b₂, hb₂, eb⟩ := hy
    refine ⟨a₁ * b₁, mul_mem_monomials ha₁ hb₁, a₂ * b₂, mul_mem_monomials ha₂ hb₂, fun ξ => ?_⟩
    rw [Pi.add_apply, ea ξ, eb ξ, hmul _ ha₁ _ hb₁, hmul _ ha₂ _ hb₂]; ring
  | neg x _ hx =>
    obtain ⟨a₁, ha₁, a₂, ha₂, ea⟩ := hx
    exact ⟨a₂, ha₂, a₁, ha₁, fun ξ => by rw [Pi.neg_apply, ea ξ]; ring⟩

theorem exists_stratum_weights_of_monomialLattice_ne_top (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hE : ExistsNonzeroDualPointInUnitBox) {V : BirationalSpace k K} (hG : IsGoodOver X π₀ V)
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hS₀ : IsSimplicial V (pullback X π₀) R₀) (hne : monomialLattice V (pullback X π₀) R₀ ≠ ⊤) :
    ∃ η ∈ V, R₀ ≤ η ∧ IsStratum (pullback X π₀) η ∧ ∃ w : components V (pullback X π₀) η → ℚ, (∀ ξ, 0 < w ξ) ∧
      (∀ ξ, w ξ < 1) ∧ (∀ m ∈ monomials (pullback X π₀) η, ∃ z : ℤ, weightedOrder V (pullback X π₀) η w m = z) ∧
      2 ≤ (components V (pullback X π₀) η).ncard := by
  classical
  letI : Fintype (components V (pullback X π₀) R₀) := (hL.fin K X π₀ V hG R₀ hR₀).fintype
  obtain ⟨w, hwd, hw0, hwb⟩ := exists_integral_weight_mem_unitBox hE (monomialLattice V (pullback X π₀) R₀) hS₀ hne
  obtain ⟨l, hl, hl0, hlT⟩ := exists_mem_nonneg_eq_zero_iff_mem (monomialLattice V (pullback X π₀) R₀) hS₀ {j | w j ≠ 0}
  obtain ⟨m₁, h₁, m₂, h₂, hl12⟩ := exists_monomials_of_mem_monomialLattice hI hL hG hR₀ l hl
  have hdiv : m₁ / m₂ ∈ R₀ := by
    rw [hL.div K X π₀ V hG R₀ hR₀ m₂ h₂ m₁ h₁]
    intro ξ hξ
    have := hl0 ⟨ξ, hξ⟩; rw [hl12] at this; simp only at this; omega
  have hm := div_mem_monomials h₁ h₂ hdiv
  have hordm : ∀ ξ : components V (pullback X π₀) R₀, ord (pullback X π₀) ξ.1 (m₁ / m₂) = l ξ := fun ξ => by
    rw [hl12, ord_div hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_of_le hI hG hR₀ ξ.2.1 ξ.2.2.1 h₁)
      (mem_monomials_of_le hI hG hR₀ ξ.2.1 ξ.2.2.1 h₂)]
  obtain ⟨η, hη, hR₀η, hst, -, hc⟩ := hL.face K X π₀ V hG R₀ hR₀ _ hm
  have hsub : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R₀ := fun ξ h => ⟨h.1, hR₀η.trans h.2.1, h.2.2⟩
  have hmemη : ∀ j : components V (pullback X π₀) R₀, j.1 ∈ components V (pullback X π₀) η ↔ w j ≠ 0 := by
    intro j
    constructor
    · intro h
      have := (hc j.1 j.2).1 h.2.1
      rw [hordm j] at this
      exact (hlT j).1 this
    · intro h
      refine ⟨j.2.1, (hc j.1 j.2).2 ?_, j.2.2.2⟩
      rw [hordm j]; exact (hlT j).2 h
  let w' : components V (pullback X π₀) η → ℚ := fun ξ => w ⟨ξ.1, hsub ξ.2⟩
  have hext : ∀ j, extendWeightsByZero (W := V) (R := R₀) w' j = w j := by
    intro j
    unfold extendWeightsByZero
    split_ifs with h
    · rfl
    · by_contra hne'; exact h ((hmemη j).2 (Ne.symm hne'))
  refine ⟨η, hη, hR₀η, hst, w', fun ξ => ?_, fun ξ => (hwb _).2, ?_, ?_⟩
  · have h1 := (hwb ⟨ξ.1, hsub ξ.2⟩).1
    have h2 : w ⟨ξ.1, hsub ξ.2⟩ ≠ 0 := (hmemη ⟨ξ.1, hsub ξ.2⟩).1 ξ.2
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro m' hm'
    obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K X π₀ V hG R₀ hR₀ η hη hR₀η).2 m' hm'
    have e1 : weightedOrder V (pullback X π₀) η w' m' = weightedOrder V (pullback X π₀) η w' m₀ := by
      unfold weightedOrder
      apply finsum_congr; intro ξ
      rw [ord_eq_of_isUnitIn_div hL (isPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 hm₀.2.1 (isUnitIn_of_le ξ.2.2.1 hu)]
    rw [e1, weightedOrder_eq_sum_extendWeightsByZero (W := V) (R := R₀) hsub]
    obtain ⟨z, hz⟩ := hwd _ (AddSubgroup.subset_closure ⟨m₀, hm₀, rfl⟩)
    refine ⟨z, ?_⟩
    rw [← hz]
    apply Finset.sum_congr rfl; intro j _; rw [hext j]; rfl
  · have hfin : (components V (pullback X π₀) η).Finite := hL.fin K X π₀ V hG η hη
    rw [Nat.succ_le_iff, Set.one_lt_ncard_iff hfin]
    obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    by_cases hall : ∀ j, w j ≠ 0 → j = j₀
    · exfalso
      obtain ⟨l', hl', hl'1⟩ := hL.prim K X π₀ V hG R₀ hR₀ j₀
      obtain ⟨z, hz⟩ := hwd l' hl'
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by
        have : w j = 0 := by by_contra h; exact hj (hall j h)
        rw [this, zero_mul]) (by simp), hl'1] at hz
      simp only [Int.cast_one, mul_one] at hz
      have a1 : (0 : ℚ) < z := hz ▸ lt_of_le_of_ne (hwb j₀).1 (Ne.symm hj₀)
      have a2 : (z : ℚ) < 1 := hz ▸ (hwb j₀).2
      have b1 : 0 < z := by exact_mod_cast a1
      have b2 : z < 1 := by exact_mod_cast a2
      omega
    · push Not at hall
      obtain ⟨j₁, hj₁, hne₁⟩ := hall
      exact ⟨j₀.1, j₁.1, (hmemη j₀).2 hj₀, (hmemη j₁).2 hj₁, fun h => hne₁ (Subtype.ext h.symm)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices

end MaxMultiplicityStratum

section StarSubdivisionMultiplicity

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem normalization_eq_self_of_isPoint (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hP : IsPoint R) : GlobalPresentations.normalization R = R := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    exact (hB.pt hP).2.1 x hx
  · intro x hx
    apply Algebra.subset_adjoin
    show IsIntegral R x
    have : x = algebraMap R K ⟨x, hx⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap

theorem normalizedBlowupChart_one_one (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hP : IsPoint R) : normalizedBlowupChart R {1} 1 = R := by
  unfold normalizedBlowupChart
  have : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / 1) '' ({1} : Set K)) = R := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      apply Set.union_subset subset_rfl
      simp [R.one_mem]
    · intro x hx
      exact Algebra.subset_adjoin (Or.inl hx)
  rw [this, normalization_eq_self_of_isPoint hB hP]

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    spanIn R S = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_span_singleton.2 ⟨⟨s, hS hs⟩, by simp [Algebra.smul_def]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span h1

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.OrderLattices
universe u

theorem starSubdivisionLowersMultiplicity_of_existsNonzeroDualPoint (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hL : LocalToricProperties k)
    (hD : StarSubdivisionCharts k) (hE : ExistsNonzeroDualPointInUnitBox) (hS : StarSubdivisionIndexLT) : StarSubdivisionLowersMultiplicity k := by
  intro K _ _ X π₀ V hG hSimp hns
  classical
  obtain ⟨R₀, hR₀s, hR₀m, hR₀ne⟩ := exists_stratum_index_eq_maxMultiplicity_ne_top hI hL hG hSimp hns
  obtain ⟨η, hη, hR₀η, hst, w, hw0, hw1, hwz, h2⟩ :=
    exists_stratum_weights_of_monomialLattice_ne_top hI hL hE hG hR₀s.1 (hSimp R₀ hR₀s.1) hR₀ne
  obtain ⟨N₀, hN₀, hall⟩ := hD K X π₀ V hG η hη hst w hw0 hwz h2
  obtain ⟨hJ, hJm, hJd⟩ := hall N₀ hN₀ dvd_rfl
  have hGN : IsGoodOver X π₀ (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) := hL.isGoodOver_normalizedBlowup K X π₀ V _ hG hJ hJm
  have hnotin : ∀ R ∈ V, R ≤ η → R ∉ normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀) := by
    intro R hR hRη hRn
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ξ', c, -, hξ'V, hcomps, -⟩ := hJd R hR hRη R hRn (VarietyProperties.dominates_refl R)
    have : ξ' ∈ components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R := by
      rw [hcomps]
      exact Set.mem_insert _ _
    rw [← components_eq_of_mem_of_mem hB hG.2.2.1 hGN.2.2.1 hR hRn] at this
    exact hξ'V this.1
  have hunit : ∀ R ∈ V, ¬ R ≤ η → starIdeal V (pullback X π₀) η w N₀ R = spanIn R {1} := by
    intro R hR h
    exact spanIn_eq_spanIn_one_of_one_mem ⟨one_mem_monomials hI hG hR, fun h' => absurd h' h⟩ (fun m hm => hm.1.1)
  have hnew : ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀), R' ∉ V →
      (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').FiniteIndex ∧
      (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').index < maxMultiplicity V (pullback X π₀) := by
    intro R' hR' hR'V
    obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := id hR'
    by_cases hRη : R ≤ η
    · obtain ⟨-, hmono, ρ, -, hRρ, -, -, -, hnot, ξ', c, hc, -, hcomps, hord⟩ := hJd R hR hRη R' hR' hd
      have key := index_monomialLattice_lt_of_dominates hB hI hL hS hG hGN w hw0 hw1 hR hRη (hSimp R hR) hR' hd hmono hRρ hnot hc hcomps hord
      obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_stratum_le_components_eq_index_dvd hL hI hG hR
      refine ⟨key.1, lt_of_lt_of_le key.2 ?_⟩
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1))) hdvd).trans
        (index_monomialLattice_le_maxMultiplicity hL hG hηR)
    · exfalso
      apply hR'V
      obtain ⟨s, hs, -, hsp⟩ := (hN.at_pt hG.2.2.1 hJ hR (hunit R hR hRη)).1 ⟨hR', hd.1⟩
      rw [Set.mem_singleton_iff] at hs
      rw [hs, normalizedBlowupChart_one_one hB (isPoint_of_mem hG.2.2.1 hR)] at hsp
      exact ((VarietyProperties.mem_spec_iff_mem_variety_and_le hB hG.2.2.1 hR).1 hsp).1
  have hold : ∀ R' ∈ V, R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀) →
      (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').index = (monomialLattice V (pullback X π₀) R').index ∧
      ((monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').FiniteIndex ↔
        (monomialLattice V (pullback X π₀) R').FiniteIndex) := by
    intro R' hV hn
    rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
    have := orderLattice_index_congr (pullback X π₀) _ _
      (components_eq_of_mem_of_mem (π := pullback X π₀) hB hG.2.2.1 hGN.2.2.1 hV hn) (monomials (pullback X π₀) R')
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨starIdeal V (pullback X π₀) η w N₀, hJ, hJm, hGN, ?_, ?_, ?_⟩
  · intro R' hR'
    by_cases hR'V : R' ∈ V
    · exact (hold R' hR'V hR').2.2 (hSimp R' hR'V)
    · exact (hnew R' hR' hR'V).1
  · have hle : maxMultiplicity (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) ≤ maxMultiplicity V (pullback X π₀) := by
      apply csSup_le'
      rintro _ ⟨R', hR's, rfl⟩
      by_cases hR'V : R' ∈ V
      · show (monomialLattice _ _ R').index ≤ _
        rw [(hold R' hR'V hR's.1).1]
        exact index_monomialLattice_le_maxMultiplicity hL hG ⟨hR'V, hR's.2⟩
      · exact (hnew R' hR's.1 hR'V).2.le
    unfold multiplicityMeasure
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le hle with hlt | heq
    · left
      exact hlt
    · right
      refine ⟨heq, ?_⟩
      have hsub : strata (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) ∩
          {R | (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R).index =
            maxMultiplicity (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀)} ⊆
          strata V (pullback X π₀) ∩ {R | (monomialLattice V (pullback X π₀) R).index = maxMultiplicity V (pullback X π₀)} := by
        rintro R' ⟨hR's, hidx⟩
        by_cases hR'V : R' ∈ V
        · refine ⟨⟨hR'V, hR's.2⟩, ?_⟩
          show (monomialLattice V (pullback X π₀) R').index = maxMultiplicity V (pullback X π₀)
          rw [← (hold R' hR'V hR's.1).1, ← heq]
          exact hidx
        · exfalso
          have := (hnew R' hR's.1 hR'V).2
          rw [show (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').index =
            maxMultiplicity (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) from hidx, heq] at this
          exact lt_irrefl _ this
      apply Set.ncard_lt_ncard _ ((strata_finite hL hG).inter_of_left _)
      rw [Set.ssubset_iff_of_subset hsub]
      exact ⟨R₀, ⟨hR₀s, hR₀m⟩, fun h => hnotin R₀ hR₀s.1 hR₀η h.1.1⟩
  · intro R hR hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K X π₀ V hG R hR).1 hsnc
      letI : Fintype (components V (pullback X π₀) R) := (hL.fin K X π₀ V hG R hR).fintype
      have hsubη : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R :=
        fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
      obtain ⟨ξ₀, hξ₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (_root_.Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.components V (_root_.Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback X π₀) η).ncard ≠ 0)
      have hint := exists_int_weightedSum_of_mem_closure (extendWeightsByZero (W := V) (R := R) w) (tropicalization V (pullback X π₀) R '' monomials (pullback X π₀) R)
        (fun s hs => by
          obtain ⟨m, hm, rfl⟩ := hs
          obtain ⟨z, hz⟩ := hwz m (mem_monomials_of_le hI hG hR hη hRη hm)
          exact ⟨z, by rw [← hz, weightedOrder_eq_sum_extendWeightsByZero (W := V) (R := R) hsubη]; rfl⟩)
        (Pi.single ⟨ξ₀, hsubη hξ₀⟩ 1) (by
          show Pi.single _ 1 ∈ monomialLattice V (pullback X π₀) R
          rw [htop]
          trivial)
      obtain ⟨z, hz⟩ := hint
      rw [Finset.sum_eq_single (⟨ξ₀, hsubη hξ₀⟩ : components V (pullback X π₀) R)
        (fun j _ hj => by simp [hj]) (by simp)] at hz
      have e : extendWeightsByZero (W := V) (R := R) w ⟨ξ₀, hsubη hξ₀⟩ = w ⟨ξ₀, hξ₀⟩ := by simp [extendWeightsByZero, hξ₀]
      simp only [Pi.single_eq_same, Int.cast_one, mul_one, e] at hz
      have a1 : (0 : ℚ) < z := hz ▸ hw0 _
      have a2 : (z : ℚ) < 1 := hz ▸ hw1 _
      have b1 : 0 < z := by exact_mod_cast a1
      have b2 : z < 1 := by exact_mod_cast a2
      omega
    · rw [hunit R hR hRη]
      exact Submodule.subset_span rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end StarSubdivisionMultiplicity
