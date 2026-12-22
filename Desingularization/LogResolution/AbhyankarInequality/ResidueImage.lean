module

public import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section ResidueMap

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

theorem exists_algebraicIndependent_mem_of_isAlgebraic_adjoin {k κ : Type*} [Field k] [CommRing κ] [IsDomain κ] [Algebra k κ]
    [FaithfulSMul k κ] (S : Set κ) {m : ℕ} (T : Fin m → κ) (hT : AlgebraicIndependent k T)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin k S) (T i)) :
    ∃ f : Fin m → κ, (∀ i, f i ∈ S) ∧ AlgebraicIndependent k f := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k κ).exists_isBasis S (by simp)
  have hB' := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hcl : Set.range T ⊆ (AlgebraicIndependent.matroid k κ).closure B := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hB).mpr (halg i)
  have hind : (AlgebraicIndependent.matroid k κ).Indep (Set.range T) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hT.to_subtype_range
  have hle : (Set.range T).encard ≤ B.encard := by
    calc (Set.range T).encard ≤ _ := hind.encard_le_eRk_of_subset hcl
      _ = _ := Matroid.eRk_closure_eq _ _
      _ = B.encard := hB.indep.eRk_eq_encard
  have hm : (Set.range T).encard = m := by
    rw [← Set.image_univ, hT.injective.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [hm] at hle
  obtain ⟨t, htB, htm⟩ := Set.exists_subset_encard_eq hle
  have htf : t.Finite := Set.finite_of_encard_eq_coe htm
  have : Fintype t := htf.fintype
  have hcard : Fintype.card t = m := by
    have h1 := Set.encard_eq_coe_toFinset_card t
    rw [Set.toFinset_card, htm] at h1
    exact_mod_cast h1.symm
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i : κ), fun i => hB'.2.1 (htB (e i).2), ?_⟩
  have ht : AlgebraicIndependent k (fun x : t => (x : κ)) :=
    (AlgebraicIndependent.matroid_indep_iff.mp (hB.indep.subset htB))
  exact ht.comp e e.injective

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def valuationSubalgebra (hw : IsTrivialOn k Ω w) : Subalgebra k Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (w.map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := by
    by_cases hc : c = 0
    · simp [hc]
    · exact (hw c hc).le

theorem mem_valuationSubalgebra_iff (hw : IsTrivialOn k Ω w) (x : Ω) : x ∈ valuationSubalgebra hw ↔ w x ≤ 1 := Iff.rfl

def maximalIdeal (hw : IsTrivialOn k Ω w) : Ideal (valuationSubalgebra hw) where
  carrier := {x | w (x : Ω) < 1}
  add_mem' {a b} ha hb := by
    show w ((a : Ω) + b) < 1
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by show w ((0 : valuationSubalgebra hw) : Ω) < 1; simp
  smul_mem' c x hx := by
    show w ((c : Ω) * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) c.2) hx

instance instIsMaximalMaximalIdeal (hw : IsTrivialOn k Ω w) : (maximalIdeal hw).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have : w ((1 : valuationSubalgebra hw) : Ω) < 1 := h
    simp at this
  · have h1 : w (x : Ω) ≤ 1 := x.2
    have h2 : ¬ w (x : Ω) < 1 := hx
    have hx1 : w (x : Ω) = 1 := le_antisymm h1 (not_lt.mp h2)
    have hx0 : (x : Ω) ≠ 0 := fun h => by simp [h] at hx1
    let y : valuationSubalgebra hw := ⟨(x : Ω)⁻¹, by show w _ ≤ 1; rw [map_inv₀, hx1, inv_one]⟩
    have hy : y * x = 1 := Subtype.ext (by simp [y, hx0])
    rw [← hy]; exact J.mul_mem_left y hxJ

abbrev ResidueField (hw : IsTrivialOn k Ω w) := valuationSubalgebra hw ⧸ maximalIdeal hw

instance instIsDomainResidueField (hw : IsTrivialOn k Ω w) : IsDomain (ResidueField hw) :=
  Ideal.Quotient.isDomain _

instance instNontrivialResidueField (hw : IsTrivialOn k Ω w) : Nontrivial (ResidueField hw) := IsDomain.toNontrivial

instance instFaithfulSMulResidueField (hw : IsTrivialOn k Ω w) : FaithfulSMul k (ResidueField hw) :=
  (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k (ResidueField hw)).injective

def residueMap (hw : IsTrivialOn k Ω w) : valuationSubalgebra hw →ₐ[k] ResidueField hw := Ideal.Quotient.mkₐ k (maximalIdeal hw)

theorem residueMap_eq_zero_iff (hw : IsTrivialOn k Ω w) (x : valuationSubalgebra hw) : residueMap hw x = 0 ↔ w (x : Ω) < 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem residueMap_eq_of_valuation_sub_lt_one (hw : IsTrivialOn k Ω w) (x y : valuationSubalgebra hw) (h : w ((x : Ω) - y) < 1) :
    residueMap hw x = residueMap hw y := by
  rw [← sub_eq_zero, ← map_sub, residueMap_eq_zero_iff]; exact h

theorem coe_aeval_valuationSubalgebra (hw : IsTrivialOn k Ω w) {m : ℕ} (W : Fin m → valuationSubalgebra hw) (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : valuationSubalgebra hw) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval W (valuationSubalgebra hw).val) P

theorem residueMap_aeval (hw : IsTrivialOn k Ω w) {m : ℕ} (W : Fin m → valuationSubalgebra hw) (P : MvPolynomial (Fin m) k) :
    residueMap hw (MvPolynomial.aeval W P) = MvPolynomial.aeval (fun i => residueMap hw (W i)) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval W (residueMap hw)) P

theorem algebraicIndependentResidues_iff (hw : IsTrivialOn k Ω w) {m : ℕ} (W : Fin m → valuationSubalgebra hw) :
    Desingularization.AlgebraicIndependentResidues k w (fun i => (W i : Ω)) ↔ AlgebraicIndependent k (fun i => residueMap hw (W i)) := by
  rw [algebraicIndependent_iff]
  constructor
  · intro h P hP
    by_contra hne
    have h1 := h P hne
    rw [← residueMap_aeval, residueMap_eq_zero_iff, coe_aeval_valuationSubalgebra] at hP
    rw [h1] at hP; exact lt_irrefl _ hP
  · intro h P hne
    have h1 : ¬ residueMap hw (MvPolynomial.aeval W P) = 0 :=
      fun h0 => hne (h P (by rw [← residueMap_aeval]; exact h0))
    rw [residueMap_eq_zero_iff, coe_aeval_valuationSubalgebra] at h1
    have h2 := (MvPolynomial.aeval W P).2
    rw [mem_valuationSubalgebra_iff, coe_aeval_valuationSubalgebra] at h2
    exact le_antisymm h2 (not_lt.mp h1)

end Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

end ResidueMap

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def residueImage (hw : IsTrivialOn k Ω w) (l : IntermediateField k Ω) : Set (ResidueField hw) :=
  {y | ∃ x : valuationSubalgebra hw, (x : Ω) ∈ l ∧ residueMap hw x = y}

theorem isAlgebraic_residueMap_of_isIntegral (hw : IsTrivialOn k Ω w) (l : IntermediateField k Ω) (c : valuationSubalgebra hw)
    (hc : IsIntegral l (c : Ω)) :
    IsAlgebraic (Algebra.adjoin k (residueImage hw l)) (residueMap hw c) := by
  classical
  set q := minpoly l (c : Ω) with hq
  have hmon : q.Monic := minpoly.monic hc
  have hq0 : Polynomial.aeval (c : Ω) q = 0 := minpoly.aeval l (c : Ω)
  set d := q.natDegree
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range (d+1))
    (fun j => w (q.coeff j : Ω)) ⟨d, Finset.self_mem_range_succ d⟩
  set lam : Ω := (q.coeff j0 : Ω)
  have hlam1 : 1 ≤ w lam := by
    have := hmax d (Finset.self_mem_range_succ d)
    have hd : q.coeff d = 1 := hmon.coeff_natDegree
    rw [hd] at this; simpa using this
  have hlam0 : lam ≠ 0 := fun h => by
    rw [h, map_zero] at hlam1; exact absurd hlam1 (by norm_num)
  have hle : ∀ j, w (q.coeff j : Ω) ≤ w lam := by
    intro j
    by_cases hj : j ≤ d
    · exact hmax j (Finset.mem_range_succ_iff.mpr hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let a : ℕ → valuationSubalgebra hw := fun j => ⟨(q.coeff j : Ω) / lam, by
    show w _ ≤ 1; rw [map_div₀]; exact div_le_one_of_le₀ (hle j) (by positivity)⟩
  have ha_mem : ∀ j, ((a j : valuationSubalgebra hw) : Ω) ∈ l := fun j => div_mem (q.coeff j).2 (q.coeff j0).2
  set A := Algebra.adjoin k (residueImage hw l)
  let b : ℕ → A := fun j => ⟨residueMap hw (a j), Algebra.subset_adjoin ⟨a j, ha_mem j, rfl⟩⟩
  let p : A[X] := ∑ j ∈ Finset.range (d+1), Polynomial.C (b j) * Polynomial.X ^ j
  refine ⟨p, ?_, ?_⟩
  · intro hp
    have hco := congrArg (fun p => AddMonoidAlgebra.coeff p j0) hp
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hco
    have hb : b j0 = 0 := by simpa [hj0] using hco
    have h1 : residueMap hw (a j0) = 0 := congrArg Subtype.val hb
    rw [residueMap_eq_zero_iff] at h1
    have : ((a j0 : valuationSubalgebra hw) : Ω) = 1 := div_self hlam0
    rw [this, map_one] at h1; exact lt_irrefl _ h1
  · have hsum : (∑ j ∈ Finset.range (d+1), a j * c ^ j : valuationSubalgebra hw) = 0 := by
      apply Subtype.ext
      have e1 : ((∑ j ∈ Finset.range (d+1), a j * c ^ j : valuationSubalgebra hw) : Ω) =
          lam⁻¹ * Polynomial.aeval (c : Ω) q := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [a, Algebra.smul_def, IntermediateField.algebraMap_apply]
        ring
      rw [e1, hq0, mul_zero]; simp
    have : Polynomial.aeval (residueMap hw c) p = residueMap hw (∑ j ∈ Finset.range (d+1), a j * c ^ j) := by
      simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [this, hsum, map_zero]

theorem exists_algebraicIndependentResidues_mem_of_approx (hw : IsTrivialOn k Ω w) (l : IntermediateField k Ω) {m : ℕ} (W : Fin m → Ω)
    (hW : Desingularization.AlgebraicIndependentResidues k w W) (happ : ∀ i, ∃ c, IsIntegral l c ∧ w (W i - c) < 1) :
    ∃ e : Fin m → Ω, (∀ i, e i ∈ l) ∧ Desingularization.AlgebraicIndependentResidues k w e := by
  choose c hci hc using happ
  have hW1 : ∀ i, w (W i) = 1 := fun i => by
    have := hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa using this
  have hc1 : ∀ i, w (c i) = 1 := fun i => by
    rw [← hW1 i]; apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap, hW1 i]; exact hc i
  let W' : Fin m → valuationSubalgebra hw := fun i => ⟨W i, (hW1 i).le⟩
  let c' : Fin m → valuationSubalgebra hw := fun i => ⟨c i, (hc1 i).le⟩
  have hT : AlgebraicIndependent k (fun i => residueMap hw (c' i)) := by
    have h := (algebraicIndependentResidues_iff hw W').mp hW
    have : (fun i => residueMap hw (W' i)) = (fun i => residueMap hw (c' i)) :=
      funext fun i => residueMap_eq_of_valuation_sub_lt_one hw _ _ (hc i)
    rwa [this] at h
  obtain ⟨f, hfS, hf⟩ := exists_algebraicIndependent_mem_of_isAlgebraic_adjoin (residueImage hw l) _ hT
    (fun i => isAlgebraic_residueMap_of_isIntegral hw l (c' i) (hci i))
  choose x hxl hxf using hfS
  refine ⟨fun i => (x i : Ω), hxl, ?_⟩
  rw [algebraicIndependentResidues_iff]
  have : (fun i => residueMap hw (x i)) = f := funext hxf
  rwa [this]

end Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank
