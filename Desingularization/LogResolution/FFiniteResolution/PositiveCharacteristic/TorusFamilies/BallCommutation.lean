module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section SumVariableSplit

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

noncomputable abbrev splitMonomial {α β : Type} (d : (α ⊕ β) →₀ ℕ) : (α →₀ ℕ) × (β →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp d

lemma splitMonomial_add {α β : Type} (a b : (α ⊕ β) →₀ ℕ) : splitMonomial (a + b) = splitMonomial a + splitMonomial b :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_add a b

lemma splitMonomial_zero {α β : Type} : splitMonomial (0 : (α ⊕ β) →₀ ℕ) = 0 :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.map_zero

lemma eq_zero_iff_splitMonomial_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) : d = 0 ↔ (splitMonomial d).1 = 0 ∧ (splitMonomial d).2 = 0 := by
  constructor
  · rintro rfl
    rw [splitMonomial_zero]
    exact ⟨rfl, rfl⟩
  · intro h
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitMonomial d = splitMonomial 0
    rw [splitMonomial_zero]
    exact Prod.ext h.1 h.2

lemma splitMonomial_sumFinsuppEquivProdFinsupp_symm {α β : Type} (x : (α →₀ ℕ) × (β →₀ ℕ)) :
    splitMonomial (Finsupp.sumFinsuppEquivProdFinsupp.symm x) = x :=
  Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply x

lemma sum_antidiagonal_eq_sum_antidiagonal_splitMonomial {M : Type*} [AddCommMonoid M] {α β : Type} [DecidableEq α] [DecidableEq β]
    (d : (α ⊕ β) →₀ ℕ)
    (h : ((α ⊕ β) →₀ ℕ) → ((α ⊕ β) →₀ ℕ) → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, h p.1 p.2 =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).1,
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).2,
        h (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, b.1))
          (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.2, b.2)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (((splitMonomial p.1).1, (splitMonomial p.2).1), ((splitMonomial p.1).2, (splitMonomial p.2).2)))
    (fun x => (Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.1, x.2.1),
      Finsupp.sumFinsuppEquivProdFinsupp.symm (x.1.2, x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    have := splitMonomial_add p1 p2
    rw [hp] at this
    exact ⟨by rw [this]; rfl, by rw [this]; rfl⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    show splitMonomial _ = splitMonomial d
    rw [splitMonomial_add, splitMonomial_sumFinsuppEquivProdFinsupp_symm, splitMonomial_sumFinsuppEquivProdFinsupp_symm]
    exact Prod.ext hx.1 hx.2
  · rintro ⟨p1, p2⟩ _
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ _
    simp
  · rintro ⟨p1, p2⟩ _
    simp

noncomputable def coeffMapSum (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) :
    MvPowerSeries (σ ⊕ σ') K :=
  fun d => coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F))

lemma coeff_msF (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffMapSum φ F) = coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F)) := rfl

lemma msF_mul (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    coeffMapSum φ (F * G) = coeffMapSum φ F * coeffMapSum φ G := by
  classical
  ext d
  rw [coeff_msF, coeff_mul, coeff_mul,
    sum_antidiagonal_eq_sum_antidiagonal_splitMonomial d (fun a b => coeff a (coeffMapSum φ F) * coeff b (coeffMapSum φ G)),
    map_sum, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [map_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_msF, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

lemma msF_one (φ : K →+* MvPowerSeries σ K) : coeffMapSum φ (1 : MvPowerSeries σ' K) = 1 := by
  classical
  ext d
  rw [coeff_msF, coeff_one, coeff_one]
  by_cases h2 : (splitMonomial d).2 = 0
  · rw [if_pos h2, map_one, coeff_one]
    have : d = 0 ↔ (splitMonomial d).1 = 0 := by rw [eq_zero_iff_splitMonomial_eq_zero, h2]; simp
    by_cases h1 : (splitMonomial d).1 = 0
    · rw [if_pos h1, if_pos (this.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (this.1 h))]
  · rw [if_neg h2, map_zero, map_zero, if_neg]
    intro h
    exact h2 ((eq_zero_iff_splitMonomial_eq_zero d).1 h).2

lemma msF_add (φ : K →+* MvPowerSeries σ K) (F G : MvPowerSeries σ' K) :
    coeffMapSum φ (F + G) = coeffMapSum φ F + coeffMapSum φ G := by
  ext d
  simp [coeff_msF]

noncomputable def coeffMapSumRingHom (φ : K →+* MvPowerSeries σ K) :
    MvPowerSeries σ' K →+* MvPowerSeries (σ ⊕ σ') K where
  toFun := coeffMapSum φ
  map_one' := msF_one φ
  map_mul' := msF_mul φ
  map_zero' := by ext d; simp [coeff_msF]
  map_add' := msF_add φ

lemma coeff_coeffMapSumRingHom (φ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffMapSumRingHom φ F) = coeff (splitMonomial d).1 (φ (coeff (splitMonomial d).2 F)) := rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

end SumVariableSplit

section SumVariableEmbeddings

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

abbrev embInl (σ σ' : Type) : σ ↪ σ ⊕ σ' := Function.Embedding.inl
abbrev embInr (σ σ' : Type) : σ' ↪ σ ⊕ σ' := Function.Embedding.inr

lemma splitMonomial_embDomain_embInl (x : σ →₀ ℕ) : splitMonomial (Finsupp.embDomain (embInl σ σ') x) = (x, 0) := by
  refine Prod.ext ?_ ?_ <;> ext y
  · show Finsupp.embDomain (embInl σ σ') x (embInl σ σ' y) = x y
    exact Finsupp.embDomain_apply_self _ _ _
  · show Finsupp.embDomain (embInl σ σ') x (Sum.inr y) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)

lemma splitMonomial_embDomain_embInr (y : σ' →₀ ℕ) : splitMonomial (Finsupp.embDomain (embInr σ σ') y) = (0, y) := by
  refine Prod.ext ?_ ?_ <;> ext x
  · show Finsupp.embDomain (embInr σ σ') y (Sum.inl x) = 0
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by simp)
  · show Finsupp.embDomain (embInr σ σ') y (embInr σ σ' x) = y x
    exact Finsupp.embDomain_apply_self _ _ _

lemma eq_embDomain_embInl_of_splitMonomial_snd_eq_zero (d : (σ ⊕ σ') →₀ ℕ) (h : (splitMonomial d).2 = 0) : d = Finsupp.embDomain (embInl σ σ') (splitMonomial d).1 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitMonomial d = splitMonomial _
  rw [splitMonomial_embDomain_embInl]
  exact Prod.ext rfl h

lemma eq_embDomain_embInr_of_splitMonomial_fst_eq_zero (d : (σ ⊕ σ') →₀ ℕ) (h : (splitMonomial d).1 = 0) : d = Finsupp.embDomain (embInr σ σ') (splitMonomial d).2 := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  show splitMonomial d = splitMonomial _
  rw [splitMonomial_embDomain_embInr]
  exact Prod.ext h rfl

open Classical in
lemma coeff_rename_embInl (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (embInl σ σ') A) = if (splitMonomial d).2 = 0 then coeff (splitMonomial d).1 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_embInl_of_splitMonomial_snd_eq_zero d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitMonomial_embDomain_embInl]

open Classical in
lemma coeff_rename_embInr (A : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (embInr σ σ') A) = if (splitMonomial d).1 = 0 then coeff (splitMonomial d).2 A else 0 := by
  split_ifs with h
  · conv_lhs => rw [eq_embDomain_embInr_of_splitMonomial_fst_eq_zero d h]
    exact coeff_embDomain_rename _ _ _
  · apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain, splitMonomial_embDomain_embInr]

lemma coeff_eq_zero_of_killCompl_eL_eq_zero {W : MvPowerSeries (σ ⊕ σ') K} (h : killCompl (embInl σ σ') W = 0) (d : (σ ⊕ σ') →₀ ℕ)
    (hd : (splitMonomial d).2 = 0) : coeff d W = 0 := by
  rw [eq_embDomain_embInl_of_splitMonomial_snd_eq_zero d hd, ← coeff_killCompl, h, map_zero]

lemma coeff_eq_of_killCompl_eR_eq {W W' : MvPowerSeries (σ ⊕ σ') K} (h : killCompl (embInr σ σ') W = killCompl (embInr σ σ') W')
    (d : (σ ⊕ σ') →₀ ℕ) (hd : (splitMonomial d).1 = 0) : coeff d W = coeff d W' := by
  rw [eq_embDomain_embInr_of_splitMonomial_fst_eq_zero d hd, ← coeff_killCompl, h, coeff_killCompl]

lemma killCompl_eR_rename_eL (A : MvPowerSeries σ K) :
    killCompl (embInr σ σ') (rename (embInl σ σ') A) = C (constantCoeff A) := by
  classical
  ext y
  rw [coeff_killCompl, coeff_rename_embInl, splitMonomial_embDomain_embInr, coeff_C]
  by_cases h : y = 0 <;> simp [h, coeff_zero_eq_constantCoeff_apply]

lemma killCompl_eL_X_inr (i : σ') : killCompl (embInl σ σ') (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = 0 :=
  killCompl_X_eq_zero (by simp)

lemma killCompl_eR_X_inr (i : σ') : killCompl (embInr σ σ') (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = X i :=
  killCompl_X i

lemma coeffMapSumRingHom_C (φ : K →+* MvPowerSeries σ K) (a : K) :
    coeffMapSumRingHom (σ' := σ') φ (C a) = rename (embInl σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_coeffMapSumRingHom, coeff_rename_embInl, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma splitMonomial_single_inr (j : σ') : splitMonomial (Finsupp.single (Sum.inr j : σ ⊕ σ') 1) = (0, Finsupp.single j 1) := by
  rw [show Finsupp.single (Sum.inr j : σ ⊕ σ') 1 = Finsupp.embDomain (embInr σ σ') (Finsupp.single j 1) by
    rw [Finsupp.embDomain_single]; rfl, splitMonomial_embDomain_embInr]

lemma coeffMapSumRingHom_X (φ : K →+* MvPowerSeries σ K) (j : σ') :
    coeffMapSumRingHom φ (X j) = (X (Sum.inr j) : MvPowerSeries (σ ⊕ σ') K) := by
  classical
  ext d
  rw [coeff_coeffMapSumRingHom, coeff_X, coeff_X]
  have key : d = Finsupp.single (Sum.inr j) 1 ↔ (splitMonomial d).1 = 0 ∧ (splitMonomial d).2 = Finsupp.single j 1 := by
    constructor
    · rintro rfl
      rw [splitMonomial_single_inr]
      exact ⟨rfl, rfl⟩
    · intro h
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      show splitMonomial d = splitMonomial _
      rw [splitMonomial_single_inr]
      exact Prod.ext h.1 h.2
  by_cases h2 : (splitMonomial d).2 = Finsupp.single j 1
  · rw [if_pos h2, map_one, coeff_one]
    by_cases h1 : (splitMonomial d).1 = 0
    · rw [if_pos h1, if_pos (key.2 ⟨h1, h2⟩)]
    · rw [if_neg h1, if_neg (fun h => h1 (key.1 h).1)]
  · rw [if_neg h2, map_zero, map_zero, if_neg (fun h => h2 (key.1 h).2)]

noncomputable def coeffMapSumSwap (φ : K →+* MvPowerSeries σ' K) : MvPowerSeries σ K →+* MvPowerSeries (σ ⊕ σ') K :=
  (rename (Equiv.sumComm σ' σ)).toRingHom.comp (coeffMapSumRingHom φ)

lemma coeff_qq (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (coeffMapSumSwap φ A) = coeff (splitMonomial d).2 (φ (coeff (splitMonomial d).1 A)) := by
  let d' : (σ' ⊕ σ) →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm ((splitMonomial d).2, (splitMonomial d).1)
  have hd : d = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' := by
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    refine Prod.ext ?_ ?_ <;> ext y
    · show d (Sum.inl y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' ((Equiv.sumComm σ' σ).toEmbedding (Sum.inr y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inr y)).symm
    · show d (Sum.inr y) = Finsupp.embDomain (Equiv.sumComm σ' σ).toEmbedding d' ((Equiv.sumComm σ' σ).toEmbedding (Sum.inl y))
      exact (Finsupp.embDomain_apply_self (Equiv.sumComm σ' σ).toEmbedding d' (Sum.inl y)).symm
  have h1 : coeff d (coeffMapSumSwap φ A) = coeff d' (coeffMapSumRingHom φ A) := by
    rw [hd]
    exact coeff_embDomain_rename (Equiv.sumComm σ' σ).toEmbedding (coeffMapSumRingHom φ A) d'
  rw [h1, coeff_coeffMapSumRingHom, splitMonomial_sumFinsuppEquivProdFinsupp_symm]

lemma qq_C (φ : K →+* MvPowerSeries σ' K) (a : K) :
    coeffMapSumSwap (σ := σ) φ (C a) = rename (embInr σ σ') (φ a) := by
  classical
  ext d
  rw [coeff_qq, coeff_rename_embInr, coeff_C]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

lemma killCompl_eR_qq (φ : K →+* MvPowerSeries σ' K) (A : MvPowerSeries σ K) :
    killCompl (embInr σ σ') (coeffMapSumSwap φ A) = φ (constantCoeff A) := by
  ext y
  rw [coeff_killCompl, coeff_qq, splitMonomial_embDomain_embInr, coeff_zero_eq_constantCoeff_apply]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

end SumVariableEmbeddings

section CoeffMapSumSwap

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {α σ σ' : Type}

lemma hasCoeffsIn_add {R : Subalgebra k K} {F G : MvPowerSeries α K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F + G) := fun d => by rw [map_add]; exact R.add_mem (hF d) (hG d)

lemma hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries α K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]; exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries α K) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact R.zero_mem

lemma hasCoeffsIn_X {R : Subalgebra k K} (j : α) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries α K) := fun d => by
  classical
  rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma hasCoeffsIn_rename_embInl {R : Subalgebra k K} {A : MvPowerSeries σ K} (hA : HasCoeffsIn (R : Set K) A) :
    HasCoeffsIn (R : Set K) (rename (embInl σ σ') A) := fun d => by
  classical
  rw [coeff_rename_embInl]; split_ifs
  · exact hA _
  · exact R.zero_mem

lemma hasCoeffsIn_mono {R₀ R : Subalgebra k K} (h : R₀ ≤ R) {A : MvPowerSeries α K} (hA : HasCoeffsIn (R₀ : Set K) A) :
    HasCoeffsIn (R : Set K) A := fun d => h (hA d)

lemma isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma exists_coeffMapSumSwap_eq_rename_add_C_mul {R₀ R : Subalgebra k K} (q : K →+* MvPowerSeries σ' K) (hq0 : ∀ f, constantCoeff (q f) = f) (T : K)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (A : MvPowerSeries σ K)
    (hA : HasCoeffsIn (R₀ : Set K) A) :
    ∃ H : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) H ∧ killCompl (embInl σ σ') H = 0 ∧
      coeffMapSumSwap q A = rename (embInl σ σ') A + C T * H := by
  classical
  let H : MvPowerSeries (σ ⊕ σ') K := fun d =>
    if h : (splitMonomial d).2 = 0 then 0 else Classical.choose (hq _ (hA (splitMonomial d).1) _ h)
  have hH : ∀ d, coeff d H = if h : (splitMonomial d).2 = 0 then 0 else Classical.choose (hq _ (hA (splitMonomial d).1) _ h) :=
    fun d => rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro d; rw [hH]; split_ifs with h
    · exact R.zero_mem
    · exact (Classical.choose_spec (hq _ (hA (splitMonomial d).1) _ h)).1
  · ext x; rw [coeff_killCompl, hH, map_zero]; simp
  · ext d; rw [coeff_qq, map_add, coeff_rename_embInl, coeff_C_mul, hH]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, hq0]; simp
    · rw [zero_add]; exact (Classical.choose_spec (hq _ (hA (splitMonomial d).1) _ h)).2

lemma eq_of_C_mul_eq_C_mul {T : K} (hT : T ≠ 0) {F G : MvPowerSeries α K} (h : C T * F = C T * G) : F = G := by
  have h1 : C T⁻¹ * C T = (1 : MvPowerSeries α K) := by rw [← map_mul, inv_mul_cancel₀ hT, map_one]
  calc F = C T⁻¹ * (C T * F) := by rw [← mul_assoc, h1, one_mul]
    _ = G := by rw [h, ← mul_assoc, h1, one_mul]

lemma killCompl_embInr_eq_one_of_rename_mul_eq_one {U : MvPowerSeries σ K} {Ui' : MvPowerSeries (σ ⊕ σ') K} (hU1 : constantCoeff U = 1)
    (h : rename (embInl σ σ') U * Ui' = 1) : killCompl (embInr σ σ') Ui' = (1 : MvPowerSeries σ' K) := by
  have := congrArg (killCompl (embInr σ σ')) h
  rwa [map_mul, map_one, killCompl_eR_rename_eL, hU1, map_one, one_mul] at this

lemma constantCoeff_subst_of_constantCoeff_eq_zero {β : Type} (c : α → MvPowerSeries β K) (hc : HasSubst c) (hc0 : ∀ s, constantCoeff (c s) = 0)
    (W : MvPowerSeries α K) : constantCoeff (subst c W) = constantCoeff W := by
  have h := constantCoeff_subst_eq_zero hc hc0 (f := W - C (constantCoeff W)) (by simp)
  rw [subst_sub hc, map_sub, sub_eq_zero, subst_C, constantCoeff_C] at h
  exact h

lemma coeffMapSumSwap_eq_rename_of_hasCoeffsIn_bot (q : K →+* MvPowerSeries σ' K) (hqk : ∀ c : Desingularization.LogResolution.primeSubfield k, q (algebraMap _ K c) = C (algebraMap _ K c))
    {w : MvPowerSeries σ K} (hw : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) w) : coeffMapSumSwap q w = rename (embInl σ σ') w := by
  classical
  ext d
  rw [coeff_qq, coeff_rename_embInl]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hw (splitMonomial d).1)
  rw [← hc, hqk, coeff_C]

lemma splitMonomial_equivMapDomain_sumComm (d : (σ ⊕ σ') →₀ ℕ) :
    splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = ((splitMonomial d).2, (splitMonomial d).1) := by
  refine Prod.ext ?_ ?_ <;> ext y <;> rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

end CoeffMapSumSwap

section CoeffMapSumSwapDecomposition

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

lemma exists_coeffMapSumSwap_eq_rename_add_mul_X {R₀ R : Subalgebra k K} (q : K →+* MvPowerSeries σ' K) (hq0 : ∀ f, constantCoeff (q f) = f)
    {T : K} (hT0 : T ≠ 0)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (i : σ')
    {A : MvPowerSeries σ K} (hA : HasCoeffsIn (R₀ : Set K) A)
    (hqx : q (constantCoeff A) = C (constantCoeff A) + C T * X i)
    {uT : MvPowerSeries σ K} (huT1 : constantCoeff uT = 1) {UTi : MvPowerSeries (σ ⊕ σ') K}
    (hUTi : HasCoeffsIn (R : Set K) UTi) (hUT : rename (embInl σ σ') uT * UTi = 1) :
    ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (embInr σ σ') gi = X i ∧
      killCompl (embInl σ σ') gi = 0 ∧
      coeffMapSumSwap q A = rename (embInl σ σ') A + rename (embInl σ σ') (C T * uT) * gi := by
  obtain ⟨H, hHR, hMapEqZero, hHeq⟩ := exists_coeffMapSumSwap_eq_rename_add_C_mul q hq0 T hq A hA
  refine ⟨H * UTi, hasCoeffsIn_mul hHR hUTi, ?_, ?_, ?_⟩
  · have h1 := congrArg (killCompl (embInr σ σ')) hHeq
    rw [killCompl_eR_qq, map_add, killCompl_eR_rename_eL, map_mul, killCompl_C, hqx, add_right_inj] at h1
    rw [map_mul, killCompl_embInr_eq_one_of_rename_mul_eq_one huT1 hUT, mul_one]
    exact (eq_of_C_mul_eq_C_mul hT0 h1).symm
  · rw [map_mul, hMapEqZero, zero_mul]
  · rw [hHeq, map_mul, rename_C]
    linear_combination (-(C T * H)) * hUT

lemma exists_coeffMapSumSwap_eq_rename_mul_one_add {R₀ R : Subalgebra k K} (hR : R₀ ≤ R) (hA' : PowerSeriesMapProperties k) (q : K →+* MvPowerSeries σ' K)
    (hq0 : ∀ f, constantCoeff (q f) = f) {T : K} (hT0 : T ≠ 0) (hTR : T ∈ R)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (i : σ') (xi : K)
    (hqx : q xi = C xi * (1 + C T * X i))
    {u : MvPowerSeries σ K} (hu : HasCoeffsIn (R₀ : Set K) u) (hu1 : constantCoeff u = 1)
    {uT : MvPowerSeries σ K} (huT1 : constantCoeff uT = 1) {UTi : MvPowerSeries (σ ⊕ σ') K}
    (hUTi : HasCoeffsIn (R : Set K) UTi) (hUT : rename (embInl σ σ') uT * UTi = 1) :
    ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (embInr σ σ') gi = X i ∧
      killCompl (embInl σ σ') gi = 0 ∧
      coeffMapSumSwap q (C xi * u) = rename (embInl σ σ') (C xi * u) * (1 + rename (embInl σ σ') (C T * uT) * gi) := by
  obtain ⟨H, hHR, hMapEqZero, hHeq⟩ := exists_coeffMapSumSwap_eq_rename_add_C_mul q hq0 T hq u hu
  have hUc : HasCoeffsIn (R : Set K) (rename (embInl σ σ') u) := hasCoeffsIn_rename_embInl (hasCoeffsIn_mono hR hu)
  obtain ⟨hUiR, hUi⟩ := hA'.coefIn_inv hUc (by rw [constantCoeff_rename, hu1]; exact isUnitIn_one R)
  have hkH : killCompl (embInr σ σ') H = 0 := by
    have h1 := congrArg (killCompl (embInr σ σ')) hHeq
    rw [killCompl_eR_qq, map_add, killCompl_eR_rename_eL, map_mul, killCompl_C] at h1
    simp only [hu1, map_one] at h1
    apply eq_of_C_mul_eq_C_mul hT0
    rw [mul_zero]
    linear_combination -h1
  have hkU := killCompl_embInr_eq_one_of_rename_mul_eq_one hu1 hUi
  have hkUT := killCompl_embInr_eq_one_of_rename_mul_eq_one huT1 hUT
  have hXr : rename (embInr σ σ') (X i : MvPowerSeries σ' K) = (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) :=
    rename_X _ i
  set U := rename (embInl σ σ') u with hU
  set Xb : MvPowerSeries (σ ⊕ σ') K := X (Sum.inr i) with hXb
  refine ⟨(Xb + H * U⁻¹ + C T * Xb * H * U⁻¹) * UTi,
    hasCoeffsIn_mul (hasCoeffsIn_add (hasCoeffsIn_add (hasCoeffsIn_X _) (hasCoeffsIn_mul hHR hUiR)) (hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_mul (hasCoeffsIn_C hTR) (hasCoeffsIn_X _)) hHR) hUiR)) hUTi, ?_, ?_, ?_⟩
  · simp only [hXb, map_mul, map_add, killCompl_eR_X_inr, hkH, hkU, hkUT, killCompl_C]
    simp
  · simp only [hXb, map_mul, map_add, killCompl_eL_X_inr, hMapEqZero]
    simp
  · rw [map_mul, qq_C, hqx, hHeq]
    simp only [map_mul, map_add, map_one, rename_C, hXr]
    linear_combination (-(C xi * C T * U * (Xb + H * U⁻¹ + C T * Xb * H * U⁻¹))) * hUT +
      (-(C xi * C T * (H + C T * Xb * H))) * hUi

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

end CoeffMapSumSwapDecomposition

section BallCommutation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballsCommute_of_powerSeriesHomExtensionLaws (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) : CommutesWithBall k := by
  intro K _ _ σ σ' ι _ _ R₀ R τ q x ε v T hτ hq hR₀ hsep htr hqv hTR hT0 hqR hx hv hTs
  classical
  obtain ⟨uT, huTR, huT1, hτT⟩ := hTs
  obtain ⟨hUTiR, hUT⟩ := hA.coefIn_inv (hasCoeffsIn_rename_embInl (σ' := σ') huTR)
    (by rw [constantCoeff_rename, huT1]; exact isUnitIn_one R)
  have hgex : ∀ i, ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (embInr σ σ') gi = X i ∧
      killCompl (embInl σ σ') gi = 0 ∧
      coeffMapSumSwap q.toRingHom (τ (x i)) = (if ε i then rename (embInl σ σ') (τ (x i)) * (1 + rename (embInl σ σ') (τ T) * gi)
        else rename (embInl σ σ') (τ (x i)) + rename (embInl σ σ') (τ T) * gi) := by
    intro i
    have hxi := hx i
    have hqi := htr i
    cases hε : ε i
    · simp only [hε, Bool.false_eq_true, if_false] at hxi hqi ⊢
      obtain ⟨gi, h1, h2, h3, h4⟩ := exists_coeffMapSumSwap_eq_rename_add_mul_X q.toRingHom hq hT0 hqR i hxi
        (by rw [hτ (x i)]; exact hqi) huT1 hUTiR hUT
      exact ⟨gi, h1, h2, h3, by rw [h4, hτT]⟩
    · simp only [hε, if_true] at hxi hqi ⊢
      obtain ⟨u, hu, hu1, hτx⟩ := hxi
      obtain ⟨gi, h1, h2, h3, h4⟩ := exists_coeffMapSumSwap_eq_rename_mul_one_add hR₀ hA q.toRingHom hq hT0 hTR hqR i (x i) hqi hu hu1 huT1 hUTiR hUT
      exact ⟨gi, h1, h2, h3, by rw [hτx, h4, hτT]⟩
  choose g hgR hgkR hgkL hgeq using hgex
  have hc0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K) s) = 0 := by
    rintro (s | i)
    · simp
    · show constantCoeff (g i) = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact coeff_eq_zero_of_killCompl_eL_eq_zero (hgkL i) 0 (by rw [splitMonomial_zero]; rfl)
  have hc := hasSubst_of_constantCoeff_zero hc0
  obtain ⟨τ1, h1⟩ := hA.exists_powerSeriesHom_compose q τ
  obtain ⟨τ2, h2⟩ := hA.exists_powerSeriesHom_compose τ q
  let Lh : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ σ') K := ((rename (Equiv.sumComm σ' σ)).restrictScalars (⊥ : Subfield k)).comp τ1
  let Rh : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (σ ⊕ σ') K := ((substAlgHom hc).restrictScalars (⊥ : Subfield k)).comp τ2
  have hLh : ∀ f, Lh f = coeffMapSumSwap q.toRingHom (τ f) := fun f => by
    show rename (Equiv.sumComm σ' σ) (τ1 f) = _
    rw [h1]; rfl
  have hRh : ∀ f, Rh f = substAlgHom hc (coeffMapSumRingHom τ.toRingHom (q f)) := fun f => by
    show substAlgHom hc (τ2 f) = _
    rw [h2]; rfl
  have hSL : ∀ A : MvPowerSeries σ K, substAlgHom hc (rename (embInl σ σ') A) = rename (embInl σ σ') A := by
    intro A
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext s
    simp [subst_X hc]
  have hSX : ∀ i, substAlgHom hc (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = g i := fun i => by
    rw [substAlgHom_apply, subst_X hc]; rfl
  have hqk : ∀ c : Desingularization.LogResolution.primeSubfield k, q.toRingHom (algebraMap _ K c) = C (algebraMap _ K c) := fun c => by
    exact (q.commutes c).trans MvPowerSeries.algebraMap_apply
  have heq : Lh = Rh := by
    refine hB.uniq (Sum.elim x v) Lh Rh hsep ?_ ?_
    · intro f
      rw [hLh, hRh, substAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero _ hc hc0, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, coeff_qq, coeff_coeffMapSumRingHom]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      exact ((congrArg (fun y => constantCoeff (q y)) (hτ f)).trans (hq f)).trans
        ((congrArg (fun y => constantCoeff (τ y)) (hq f)).trans (hτ f)).symm
    · rintro (i | b)
      · simp only [Sum.elim_inl]
        rw [hLh, hRh, hgeq i, htr i]
        cases hε : ε i
        · simp only [Bool.false_eq_true, if_false, map_add, map_mul, coeffMapSumRingHom_C, coeffMapSumRingHom_X, hSL, hSX]
          rfl
        · simp only [if_true, map_add, map_mul, map_one, coeffMapSumRingHom_C, coeffMapSumRingHom_X, hSL, hSX]
          rfl
      · simp only [Sum.elim_inr]
        obtain ⟨w, hw, _, hτv⟩ := hv b
        rw [hLh, hRh, hqv b, coeffMapSumRingHom_C, hSL, show τ.toRingHom (v b) = C (v b) * w from hτv, hτv,
          map_mul (coeffMapSumSwap q.toRingHom), qq_C, coeffMapSumSwap_eq_rename_of_hasCoeffsIn_bot q.toRingHom hqk hw,
          show q.toRingHom (v b) = C (v b) from hqv b, map_mul (rename (embInl σ σ')), rename_C, rename_C]
  refine ⟨g, fun i => ⟨hgR i, fun d hd => ?_⟩, fun i d hd => coeff_eq_zero_of_killCompl_eL_eq_zero (hgkL i) d hd, fun f => ?_⟩
  · exact coeff_eq_of_killCompl_eR_eq (W' := X (Sum.inr i)) (by rw [hgkR i, killCompl_eR_X_inr]) d hd
  · have e1 : coeffMapSumSwap q.toRingHom (τ f) = subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion τ q f) := by
      rw [← hLh, heq, hRh, substAlgHom_apply]; rfl
    refine Eq.trans (?_ : _ = coeffMapSumSwap q.toRingHom (τ f)) e1
    ext d
    show coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1
        (q (coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 (τ f))) = coeff d (coeffMapSumSwap q.toRingHom (τ f))
    rw [coeff_qq, splitMonomial_equivMapDomain_sumComm]; rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end BallCommutation
