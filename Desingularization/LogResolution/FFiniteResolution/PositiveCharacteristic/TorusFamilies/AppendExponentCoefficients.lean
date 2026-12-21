import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PolynomialOnBox

section AppendExponent

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {K : Type u} [Field K] {τ : Type}

def CoeffSupportLe (p : MvPowerSeries τ K) (A : τ →₀ ℕ) : Prop := ∀ m, coeff m p ≠ 0 → m ≤ A

theorem coeffSupportLe_mul {p q : MvPowerSeries τ K} {A B : τ →₀ ℕ} (hp : CoeffSupportLe p A) (hq : CoeffSupportLe q B) :
    CoeffSupportLe (p * q) (A + B) ∧ coeff (A + B) (p * q) = coeff A p * coeff B q := by
  classical
  constructor
  · intro m hm
    rw [coeff_mul] at hm
    obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx]
    exact add_le_add (hp _ (left_ne_zero_of_mul hx0)) (hq _ (right_ne_zero_of_mul hx0))
  · rw [coeff_mul, Finset.sum_eq_single (A, B)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_contra h0
      apply hne
      have h1 := hp _ (left_ne_zero_of_mul h0)
      have h2 := hq _ (right_ne_zero_of_mul h0)
      have e1 : x.1 = A := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 := congrArg (fun f => f i) hx
        simp only [Finsupp.coe_add, Pi.add_apply] at a3
        omega
      have e2 : x.2 = B := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 := congrArg (fun f => f i) hx
        simp only [Finsupp.coe_add, Pi.add_apply] at a3
        omega
      exact Prod.ext e1 e2
    · intro h
      exfalso
      exact h (by simp)

theorem coeffSupportLe_one : CoeffSupportLe (1 : MvPowerSeries τ K) 0 ∧ coeff 0 (1 : MvPowerSeries τ K) = 1 := by
  classical
  refine ⟨fun m hm => ?_, by simp⟩
  rw [coeff_one] at hm
  split_ifs at hm with h
  · rw [h]
  · exact absurd rfl hm

theorem coeffSupportLe_one_add_X (a : τ) : CoeffSupportLe (1 + X a : MvPowerSeries τ K) (Finsupp.single a 1) ∧
    coeff (Finsupp.single a 1) (1 + X a : MvPowerSeries τ K) = 1 := by
  classical
  constructor
  · intro m hm
    rw [map_add, coeff_one, coeff_X] at hm
    by_cases h0 : m = 0
    · rw [h0]
      exact zero_le
    · by_cases h1 : m = Finsupp.single a 1
      · rw [h1]
      · simp [h0, h1] at hm
  · rw [map_add, coeff_one, coeff_X, if_neg, if_pos rfl, zero_add]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

theorem coeffSupportLe_one_add_X_pow (a : τ) (n : ℕ) : CoeffSupportLe ((1 + X a : MvPowerSeries τ K) ^ n) (Finsupp.single a n) ∧
    coeff (Finsupp.single a n) ((1 + X a : MvPowerSeries τ K) ^ n) = 1 := by
  induction n with
  | zero =>
    simp only [pow_zero, Finsupp.single_zero]
    exact coeffSupportLe_one
  | succ n ih =>
    rw [pow_succ]
    have h := coeffSupportLe_mul ih.1 (coeffSupportLe_one_add_X (K := K) a).1
    have hs : Finsupp.single a n + Finsupp.single a 1 = Finsupp.single a (n + 1) := by
      rw [← Finsupp.single_add]
    rw [hs] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, ih.2, (coeffSupportLe_one_add_X a).2, one_mul]

noncomputable def onePlusXPowProd {s : ℕ} (β : Fin s →₀ ℕ) : MvPowerSeries (Fin s) K := ∏ a, (1 + X a) ^ β a

theorem coeffSupportLe_prod_one_add_X_pow {s : ℕ} (β : Fin s →₀ ℕ) (t : Finset (Fin s)) :
    CoeffSupportLe (∏ a ∈ t, (1 + X a : MvPowerSeries (Fin s) K) ^ β a) (∑ a ∈ t, Finsupp.single a (β a)) ∧
    coeff (∑ a ∈ t, Finsupp.single a (β a)) (∏ a ∈ t, (1 + X a : MvPowerSeries (Fin s) K) ^ β a) = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (coeffSupportLe_one (K := K) (τ := Fin s))
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h := coeffSupportLe_mul (coeffSupportLe_one_add_X_pow (K := K) a (β a)).1 ih.1
    refine ⟨h.1, ?_⟩
    rw [h.2, (coeffSupportLe_one_add_X_pow a (β a)).2, ih.2, one_mul]

theorem coeffSupportLe_onePlusXPowProd {s : ℕ} (β : Fin s →₀ ℕ) : CoeffSupportLe (onePlusXPowProd (K := K) β) β ∧ coeff β (onePlusXPowProd (K := K) β) = 1 := by
  have h := coeffSupportLe_prod_one_add_X_pow (K := K) β Finset.univ
  have hs : ∑ a ∈ Finset.univ, Finsupp.single a (β a) = β := Finsupp.univ_sum_single β
  rw [hs] at h
  exact h

end

section
variable {K : Type u} [Field K] {σ σ' τ : Type}

theorem mapDomain_add_mapDomain_apply_left {e : σ → σ'} {e' : τ → σ'} (he : Function.Injective e) (hdis : ∀ x a, e x ≠ e' a)
    (d : σ →₀ ℕ) (γ : τ →₀ ℕ) (x : σ) :
    (Finsupp.mapDomain e d + Finsupp.mapDomain e' γ) (e x) = d x := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply he, Finsupp.mapDomain_of_notMem_range, add_zero]
  rintro ⟨a, ha⟩
  exact hdis x a ha.symm

theorem mapDomain_add_mapDomain_apply_right {e : σ → σ'} {e' : τ → σ'} (he' : Function.Injective e') (hdis : ∀ x a, e x ≠ e' a)
    (d : σ →₀ ℕ) (γ : τ →₀ ℕ) (a : τ) :
    (Finsupp.mapDomain e d + Finsupp.mapDomain e' γ) (e' a) = γ a := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply he', Finsupp.mapDomain_of_notMem_range, zero_add]
  rintro ⟨x, hx⟩
  exact hdis x a hx

theorem coeff_renameVars_mul_renameVars {e : σ → σ'} {e' : τ → σ'} (he : Function.Injective e) (he' : Function.Injective e')
    (hdis : ∀ x a, e x ≠ e' a) (A : MvPowerSeries σ K) (B : MvPowerSeries τ K) (d : σ →₀ ℕ) (γ : τ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d + Finsupp.mapDomain e' γ) (renameVars e A * renameVars e' B) = coeff d A * coeff γ B := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.mapDomain e d, Finsupp.mapDomain e' γ)]
  · rw [coeff_renameVars_mapDomain he, coeff_renameVars_mapDomain he']
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    obtain ⟨d1, hd1⟩ : ∃ d1, Finsupp.mapDomain e d1 = x.1 := by
      by_contra hh
      exact h1 (coeff_renameVars_eq_zero_of_not_exists A hh)
    obtain ⟨g2, hg2⟩ : ∃ g2, Finsupp.mapDomain e' g2 = x.2 := by
      by_contra hh
      exact h2 (coeff_renameVars_eq_zero_of_not_exists B hh)
    rw [← hd1, ← hg2] at hx
    have ed : d1 = d := by
      ext y
      have := congrArg (fun f => f (e y)) hx
      simpa only [mapDomain_add_mapDomain_apply_left he hdis] using this
    have eg : g2 = γ := by
      ext a
      have := congrArg (fun f => f (e' a)) hx
      simpa only [mapDomain_add_mapDomain_apply_right he' hdis] using this
    apply hne
    rw [ed] at hd1
    rw [eg] at hg2
    exact Prod.ext hd1.symm hg2.symm
  · intro h
    exfalso
    exact h (by simp)

end

section
variable {ρ s : ℕ}

noncomputable def finAppendExponent (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) : Fin (ρ + s) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.append ⇑α ⇑β)
noncomputable def leftExponent (ν : Fin (ρ + s) →₀ ℕ) : Fin ρ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castAdd s i))
noncomputable def rightExponent (ν : Fin (ρ + s) →₀ ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => ν (Fin.natAdd ρ a))

theorem finAppendExponent_castAdd (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) (i : Fin ρ) : finAppendExponent α β (Fin.castAdd s i) = α i := by
  show Fin.append ⇑α ⇑β (Fin.castAdd s i) = α i
  rw [Fin.append_left]

theorem finAppendExponent_natAdd (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) (a : Fin s) : finAppendExponent α β (Fin.natAdd ρ a) = β a := by
  show Fin.append ⇑α ⇑β (Fin.natAdd ρ a) = β a
  rw [Fin.append_right]

theorem leftExponent_apply (ν : Fin (ρ + s) →₀ ℕ) (i : Fin ρ) : leftExponent ν i = ν (Fin.castAdd s i) := rfl
theorem rightExponent_apply (ν : Fin (ρ + s) →₀ ℕ) (a : Fin s) : rightExponent ν a = ν (Fin.natAdd ρ a) := rfl

theorem leftExponent_finAppendExponent (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) : leftExponent (finAppendExponent α β) = α := by
  ext i
  rw [leftExponent_apply, finAppendExponent_castAdd]
theorem rightExponent_finAppendExponent (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) : rightExponent (finAppendExponent α β) = β := by
  ext a
  rw [rightExponent_apply, finAppendExponent_natAdd]
theorem finAppendExponent_leftExponent_rightExponent (ν : Fin (ρ + s) →₀ ℕ) : finAppendExponent (leftExponent ν) (rightExponent ν) = ν := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun a => ?_) i
  · rw [finAppendExponent_castAdd, leftExponent_apply]
  · rw [finAppendExponent_natAdd, rightExponent_apply]

theorem mem_exponentBox_add_iff {D : ℕ} (ν : Fin (ρ + s) →₀ ℕ) : ν ∈ exponentBox (ρ + s) D ↔ leftExponent ν ∈ exponentBox ρ D ∧ rightExponent ν ∈ exponentBox s D := by
  simp only [mem_exponentBox, leftExponent_apply, rightExponent_apply]
  constructor
  · intro h
    exact ⟨fun i => h _, fun a => h _⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun a => ?_) i
    · exact h1 i
    · exact h2 a

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes

end AppendExponent

section AppendExponentCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (z : Subalgebra k K) {σ σ' : Type}

theorem isUnitIn_one : IsUnitIn z (1 : K) := ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩

theorem hasCoeffsIn_add {τ : Type} {F G : MvPowerSeries τ K} (hF : HasCoeffsIn (z : Set K) F) (hG : HasCoeffsIn (z : Set K) G) :
    HasCoeffsIn (z : Set K) (F + G) := fun d => by
  rw [map_add]
  exact z.add_mem (hF d) (hG d)

theorem hasCoeffsIn_X {τ : Type} (a : τ) : HasCoeffsIn (z : Set K) (X a : MvPowerSeries τ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact z.one_mem
  · exact z.zero_mem

theorem hasCoeffsIn_renameVars (e : σ → σ') {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : HasCoeffsIn (z : Set K) (renameVars e F) := by
  intro d
  rw [coeff_renameVars]
  split_ifs
  · exact hF _
  · exact z.zero_mem

theorem hasUnitCoeff_renameVars {e : σ → σ'} (he : Function.Injective e) {F : MvPowerSeries σ K} (hF : HasUnitCoeff z F) :
    HasUnitCoeff z (renameVars e F) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨Finsupp.mapDomain e d, ?_⟩
  rw [coeff_renameVars_mapDomain he]
  exact hd

theorem hasCoeffsIn_onePlusXPowProd {s : ℕ} (β : Fin s →₀ ℕ) : HasCoeffsIn (z : Set K) (onePlusXPowProd (K := K) β) :=
  hasCoeffsIn_prod z _ _ fun a _ => hasCoeffsIn_pow z (hasCoeffsIn_add z (hasCoeffsIn_one z) (hasCoeffsIn_X z a)) _

end

section
variable {K : Type u} [Field K] {σ σ' : Type}

theorem sum_exponentBox_add_eq_sum_sum {ρ s D : ℕ} (f : (Fin (ρ + s) →₀ ℕ) → K) :
    ∑ ν ∈ exponentBox (ρ + s) D, f ν = ∑ β ∈ exponentBox s D, ∑ α ∈ exponentBox ρ D, f (finAppendExponent α β) := by
  have hp := Finset.sum_product_right (s := exponentBox ρ D) (t := exponentBox s D) (f := fun p => f (finAppendExponent p.1 p.2))
  simp only at hp
  rw [← hp]
  refine Finset.sum_nbij' (fun ν => (leftExponent ν, rightExponent ν)) (fun p => finAppendExponent p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    exact Finset.mem_product.mpr ((mem_exponentBox_add_iff ν).mp hν)
  · intro p hp
    rw [mem_exponentBox_add_iff, leftExponent_finAppendExponent, rightExponent_finAppendExponent]
    exact Finset.mem_product.mp hp
  · intro ν _
    exact finAppendExponent_leftExponent_rightExponent ν
  · intro p _
    rw [leftExponent_finAppendExponent, rightExponent_finAppendExponent]
  · intro ν _
    rw [finAppendExponent_leftExponent_rightExponent]

theorem monomialProduct_finAppendExponent {e : σ → σ'} (he : Function.Injective e) {s : ℕ} {e' : Fin s → σ'} (he' : Function.Injective e')
    {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (α : Fin ρ →₀ ℕ) (β : Fin s →₀ ℕ) :
    monomialProduct D (Fin.append (fun i => renameVars e (F i)) (fun a => 1 + X (e' a)))
      (Fin.append (fun i => renameVars e (G i)) (fun _ => (1 : MvPowerSeries σ' K))) (finAppendExponent α β) =
      renameVars e (monomialProduct D F G α) * renameVars e' (onePlusXPowProd β) := by
  unfold monomialProduct onePlusXPowProd
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, finAppendExponent_castAdd, finAppendExponent_natAdd, one_pow, mul_one]
  rw [renameVars_prod he, renameVars_prod he']
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [renameVars_mul he, renameVars_pow he, renameVars_pow he]
  · apply Finset.prod_congr rfl
    intro a _
    rw [renameVars_pow he', renameVars_add he', renameVars_one he', renameVars_X he']

theorem coeff_homogenizedSum_finAppend {e : σ → σ'} (he : Function.Injective e) {s : ℕ} {e' : Fin s → σ'}
    (he' : Function.Injective e') (hdis : ∀ x a, e x ≠ e' a) {ρ D : ℕ} (F G : Fin ρ → MvPowerSeries σ K)
    (q : MvPolynomial (Fin (ρ + s)) K) (hq : q.support ⊆ exponentBox (ρ + s) D) (d : σ →₀ ℕ) (γ : Fin s →₀ ℕ) :
    coeff (Finsupp.mapDomain e d + Finsupp.mapDomain e' γ)
      (homogenizedSum q D (Fin.append (fun i => renameVars e (F i)) (fun a => 1 + X (e' a)))
        (Fin.append (fun i => renameVars e (G i)) (fun _ => (1 : MvPowerSeries σ' K)))) =
      ∑ β ∈ exponentBox s D, ∑ α ∈ exponentBox ρ D, q.coeff (finAppendExponent α β) * (coeff d (monomialProduct D F G α) * coeff γ (onePlusXPowProd (K := K) β)) := by
  rw [homogenizedSum_eq_sum_exponentBox hq, map_sum]
  simp only [coeff_C_mul]
  rw [sum_exponentBox_add_eq_sum_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rw [monomialProduct_finAppendExponent he he', coeff_renameVars_mul_renameVars he he' hdis]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialProductsOnBoxes

end AppendExponentCoefficients
