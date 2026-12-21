module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitRadiusHypotheses

@[expose] public section

section SubstZeroRight

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PartialZeroSubstitution

variable {K : Type*} [CommRing K] {σ σ' : Type*}

noncomputable def substZeroRight : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun j => X (Sum.inl j)) 0

lemma hasSubst_substZeroRight [Finite σ] [Finite σ'] : HasSubst (substZeroRight (K := K) (σ := σ) (σ' := σ')) :=
  hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp [substZeroRight])

lemma sumFinsuppEquivProdFinsupp_snd_eq_zero_iff (x : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp x).2 = 0 ↔ ∀ i, x (Sum.inr i) = 0 := by
  constructor
  · intro h i
    have := congrArg (fun y => y i) h
    simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this
  · intro h
    ext i
    simp [h i]

lemma sumFinsuppEquivProdFinsupp_fst_eq_zero_iff (x : (σ ⊕ σ') →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp x).1 = 0 ↔ ∀ j, x (Sum.inl j) = 0 := by
  constructor
  · intro h j
    have := congrArg (fun y => y j) h
    simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
  · intro h
    ext j
    simp [h j]

open Classical in
lemma prod_pow_substZeroRight (x : (σ ⊕ σ') →₀ ℕ) :
    (x.prod fun s n => (substZeroRight (K := K) s) ^ n) =
      if (Finsupp.sumFinsuppEquivProdFinsupp x).2 = 0 then monomial x 1 else 0 := by
  classical
  split_ifs with h
  · rw [sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h
    rw [monomial_one_eq]
    apply Finset.prod_congr rfl
    intro s hs
    cases s with
    | inl j => rfl
    | inr i => exact absurd (h i) (Finsupp.mem_support_iff.mp hs)
  · rw [sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (i := Sum.inr i) (Finsupp.mem_support_iff.mpr hi)
    simp [substZeroRight, zero_pow hi]

lemma coeff_subst_substZeroRight_of_snd_eq_zero [Finite σ] [Finite σ'] (F : MvPowerSeries (σ ⊕ σ') K) (d : (σ ⊕ σ') →₀ ℕ)
    (hd : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) : coeff d (subst substZeroRight F) = coeff d F := by
  classical
  rw [coeff_subst hasSubst_substZeroRight, finsum_eq_single _ d]
  · rw [prod_pow_substZeroRight, if_pos hd, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro x hx
    rw [prod_pow_substZeroRight]
    split_ifs
    · rw [coeff_monomial_ne (Ne.symm hx)]
      simp
    · simp

lemma eq_zero_of_subst_sumElim_eq_zero [Nontrivial K] [Finite σ] [Finite σ'] (g e : σ' → MvPowerSeries (σ ⊕ σ') K)
    (hg : ∀ i d, coeff d (g i - X (Sum.inr i)) ≠ 0 →
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 ≠ 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0)
    (he : ∀ i, constantCoeff (e i) = 0)
    (hE : ∀ i, subst (Sum.elim (fun j => X (Sum.inl j)) e) (g i) = 0) : e = 0 := by
  classical
  set E : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun j => X (Sum.inl j)) e with hEdef
  have hS : HasSubst E := hasSubst_of_constantCoeff_zero (fun s => by cases s <;> simp [E, he])
  have key : ∀ i, e i = -subst E (g i - X (Sum.inr i)) := by
    intro i
    rw [subst_sub hS, subst_X hS, hE i]
    simp [E]
  have ind : ∀ n : ℕ, ∀ i, (n : ℕ∞) ≤ (e i).order := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [key i, order_neg]
      refine le_trans ?_ (le_weightedOrder_subst (fun _ => 1) hS _)
      simp only [le_iInf_iff]
      intro d hd
      obtain ⟨h1, h2⟩ := hg i d hd
      rw [Ne, sumFinsuppEquivProdFinsupp_fst_eq_zero_iff] at h1
      rw [Ne, sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h2
      push Not at h1 h2
      obtain ⟨j, hj⟩ := h1
      obtain ⟨i', hi'⟩ := h2
      rw [Finsupp.weight_apply, Finsupp.sum]
      have hsub : ({Sum.inl j, Sum.inr i'} : Finset (σ ⊕ σ')) ⊆ d.support := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simpa using (by assumption)
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
      rw [Finset.sum_pair (by simp)]
      have t1 : (1 : ℕ∞) ≤ d (Sum.inl j) • (weightedOrder (fun _ => 1) ∘ E) (Sum.inl j) := by
        have : (1 : ℕ∞) ≤ (E (Sum.inl j)).order :=
          (one_le_order_iff_constCoeff_eq_zero).mpr (by simp [E])
        rw [nsmul_eq_mul]
        exact le_trans this
          (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj))
      have t2 : (n : ℕ∞) ≤ d (Sum.inr i') • (weightedOrder (fun _ => 1) ∘ E) (Sum.inr i') := by
        have : (n : ℕ∞) ≤ (E (Sum.inr i')).order := by simpa [E] using ih i'
        rw [nsmul_eq_mul]
        exact le_trans this
          (le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi'))
      push_cast
      rw [add_comm]
      exact add_le_add t1 t2
  funext i
  exact order_eq_top_iff.mp (ENat.eq_top_iff_forall_ge.mpr (fun m => ind m i))

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PartialZeroSubstitution

end SubstZeroRight

section SubstLeftInverse

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PartialZeroSubstitution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

lemma hasCoeffsIn_X {k K : Type u} [Field k] [Field K] [Algebra k K] {τ : Type} (R : Subalgebra k K) (s : τ) :
    HasCoeffsIn (R : Set K) (X s : MvPowerSeries τ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma exists_subst_leftInverse_of_coeff_eq_X {k : Type u} [Field k] (hB : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {σ σ' : Type}
    [Finite σ] [Finite σ'] (R : Subalgebra k K) (g : σ' → MvPowerSeries (σ ⊕ σ') K)
    (hg1 : ∀ i, HasCoeffsIn (R : Set K) (g i) ∧ ∀ d : (σ ⊕ σ') →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i)))
    (hg2 : ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) :
    ∃ c' : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K, HasZeroConstantCoeffIn (R : Set K) c' ∧
      (∀ F, subst c' (subst (Sum.elim (fun j => X (Sum.inl j)) g) F) = F) ∧
      (∀ j, c' (Sum.inl j) = X (Sum.inl j)) ∧
      ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (c' (Sum.inr i)) = 0 := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite σ'
  set c : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K := Sum.elim (fun j => X (Sum.inl j)) g with hcdef
  have hg0 : ∀ i, constantCoeff (g i) = 0 := by
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hg2 i 0 (by simp)
  have hc0 : HasZeroConstantCoeffIn (R : Set K) c := by
    intro s
    cases s with
    | inl j => exact ⟨hasCoeffsIn_X R _, by simp [c]⟩
    | inr i => exact ⟨(hg1 i).1, by simpa [c] using hg0 i⟩
  have hM : (Matrix.of fun u l => coeff (Finsupp.single (id l) 1) (c u)) = 1 := by
    ext u l
    simp only [Matrix.of_apply, id, Matrix.one_apply]
    cases u with
    | inl j =>
      by_cases h : l = Sum.inl j
      · subst h; simp [c]
      · rw [if_neg (Ne.symm h)]
        simp only [c, Sum.elim_inl, coeff_X]
        rw [if_neg]
        intro h'
        exact h ((Finsupp.single_left_inj one_ne_zero).mp h')
    | inr i =>
      cases l with
      | inl j' =>
        simp only [c, Sum.elim_inr]
        rw [hg2 i _ (by rw [sumFinsuppEquivProdFinsupp_snd_eq_zero_iff]; intro i''; simp)]
        simp
      | inr i' =>
        simp only [c, Sum.elim_inr]
        rw [(hg1 i).2 _ (by rw [sumFinsuppEquivProdFinsupp_fst_eq_zero_iff]; intro j; simp), coeff_X]
        by_cases h : i' = i
        · subst h; simp
        · rw [if_neg, if_neg]
          · intro h'; exact h (Sum.inr_injective h'.symm)
          · intro h'; exact h (Sum.inr_injective ((Finsupp.single_left_inj one_ne_zero).mp h'))
  have hdet : IsUnitIn R (Matrix.det (Matrix.of fun u l => coeff (Finsupp.single (id l) 1) (c u))) := by
    rw [hM, Matrix.det_one]
    exact ⟨R.one_mem, one_ne_zero, by simp⟩
  obtain ⟨c', hc'0, hinv⟩ := hB.inv c id hc0 hdet
  have hcS : HasSubst c := hasSubst_of_constantCoeff_zero (fun s => (hc0 s).2)
  have hc'S : HasSubst c' := hasSubst_of_constantCoeff_zero (fun s => (hc'0 s).2)
  have hl : ∀ j, c' (Sum.inl j) = X (Sum.inl j) := by
    intro j
    have h := hinv (X (Sum.inl j))
    rw [subst_X hcS] at h
    simp only [c, Sum.elim_inl] at h
    rwa [subst_X hc'S] at h
  refine ⟨c', hc'0, hinv, hl, ?_⟩
  set e : σ' → MvPowerSeries (σ ⊕ σ') K := fun i => subst substZeroRight (c' (Sum.inr i)) with hedef
  have hE : ∀ i, subst (Sum.elim (fun j => X (Sum.inl j)) e) (g i) = 0 := by
    intro i
    have h := hinv (X (Sum.inr i))
    rw [subst_X hcS] at h
    simp only [c, Sum.elim_inr] at h
    have h2 := congrArg (subst (substZeroRight (K := K) (σ := σ) (σ' := σ'))) h
    rw [subst_comp_subst_apply hc'S hasSubst_substZeroRight, subst_X hasSubst_substZeroRight] at h2
    have hfun : (fun s => subst substZeroRight (c' s)) = Sum.elim (fun j => X (Sum.inl j)) e := by
      funext s
      cases s with
      | inl j => rw [hl j, subst_X hasSubst_substZeroRight]; rfl
      | inr i => rfl
    rw [hfun] at h2
    simpa [substZeroRight] using h2
  have he0 : ∀ i, constantCoeff (e i) = 0 := by
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply, hedef]
    simp only
    rw [coeff_subst_substZeroRight_of_snd_eq_zero _ 0 (by simp), coeff_zero_eq_constantCoeff_apply]
    exact (hc'0 _).2
  have hgh : ∀ i, ∀ d : (σ ⊕ σ') →₀ ℕ, coeff d (g i - X (Sum.inr i)) ≠ 0 →
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 ≠ 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0 := by
    intro i d hd
    refine ⟨fun h1 => hd ?_, fun h2 => hd ?_⟩
    · rw [map_sub, (hg1 i).2 d h1, sub_self]
    · rw [map_sub, hg2 i d h2, coeff_X, if_neg, sub_zero]
      rintro rfl
      rw [sumFinsuppEquivProdFinsupp_snd_eq_zero_iff] at h2
      simpa using h2 i
  have hez := eq_zero_of_subst_sumElim_eq_zero g e hgh he0 hE
  intro i d hd
  rw [← coeff_subst_substZeroRight_of_snd_eq_zero _ d hd]
  have := congrFun hez i
  simp only [hedef] at this
  rw [this]
  simp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PartialZeroSubstitution

end SubstLeftInverse

section CommuteMovesBounded

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma PartialZeroSubstitution.radiusPow_equivMapDomain_sumComm {σ σ' : Type} (ρ : σ → ℝ) (ρ' : σ' → ℝ) (d : (σ ⊕ σ') →₀ ℕ) :
    radiusPow (Sum.elim ρ' ρ) (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = radiusPow (Sum.elim ρ ρ') d := by
  unfold radiusPow
  rw [Finsupp.prod_equivMapDomain]
  apply Finsupp.prod_congr
  intro s _
  cases s <;> rfl

theorem RhoCriteria.commuteMovesBounded (hGaussBoundRules : GaussBoundRules k) (hB : PowerSeriesHomExtensionLaws k) : RhoCriteria.CommuteMovesBounded k := by
  intro K _ _ σ σ' _ _ R w τ₁ τ₂ f r t hw hr0 hr1 _ _ _ _ _ hC hbd
  obtain ⟨g, hg1, hg2, hQ⟩ := hC
  obtain ⟨c', hc'0, hinv, hl, hvan⟩ := PartialZeroSubstitution.exists_subst_leftInverse_of_coeff_eq_X hB R g hg1 hg2
  set ρ : σ ⊕ σ' → ℝ := Sum.elim (fun _ => 1) (fun _ => r) with hρdef
  have hρ : ∀ s, 0 ≤ ρ s := by intro s; cases s <;> simp [ρ, hr0]
  set Q : MvPowerSeries (σ ⊕ σ') K :=
    fun d => compExpansion τ₂ τ₁ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) with hQdef
  have hQbd : IsBoundedOnPolydisc w ρ Q t := by
    refine ⟨fun d => hbd.1 (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d), fun d => ?_⟩
    have h := hbd.2 (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)
    rw [PartialZeroSubstitution.radiusPow_equivMapDomain_sumComm (fun _ : σ => (1 : ℝ)) (fun _ : σ' => r) d] at h
    exact h
  have hc' : ∀ s, constantCoeff (c' s) = 0 ∧ IsBoundedOnPolydisc w ρ (c' s) (ρ s) := by
    intro s
    refine ⟨(hc'0 s).2, ?_⟩
    cases s with
    | inl j => rw [hl j]; exact (hGaussBoundRules.const hρ).2 (Sum.inl j)
    | inr i =>
      have h1 : IsBoundedOnPolydisc w (Sum.elim (fun _ : σ => (1 : ℝ)) (fun _ : σ' => (1 : ℝ))) (c' (Sum.inr i)) 1 :=
        hGaussBoundRules.keeps hw (by intro s; cases s <;> simp) (hc'0 _).1
      have h2 := hGaussBoundRules.schwarz (ρ := fun _ : σ => (1 : ℝ)) (ρ' := fun _ : σ' => (1 : ℝ)) (c := r)
        (by simp) (by simp) hr0 hr1 h1 (hvan i)
      simp only [mul_one] at h2
      simpa [ρ] using h2
  have hP := hGaussBoundRules.subst (ρ := ρ) (ρ' := ρ) hρ hρ hQbd hc'
  have hQ' : Q = subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion τ₁ τ₂ f) := hQ f
  rw [hQ', hinv] at hP
  exact hP

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end CommuteMovesBounded
