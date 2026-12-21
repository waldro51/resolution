module

public import Desingularization.LogResolution.StableChartRefinement.RationalSpecialization

@[expose] public section

section GaussTupleCoeffBounds

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace TorusInvariants
open Desingularization.LogResolution.PushedBall.Approximation
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coeffsIn_sum {A : Subalgebra k Ω} {ι : Type*} (s : Finset ι) (f : ι → Polynomial Ω)
    (h : ∀ i ∈ s, CoeffsIn A (f i)) : CoeffsIn A (∑ i ∈ s, f i) := fun m => by
  rw [finsetSum_coeff]
  exact sum_mem fun i hi => h i hi m

theorem coeffsIn_pow {A : Subalgebra k Ω} {p : Polynomial Ω} (hp : CoeffsIn A p) (n : ℕ) : CoeffsIn A (p ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact coeffsIn_one
  | succ n ih =>
    rw [pow_succ]
    exact coeffsIn_mul ih hp

theorem comp_eq_sum_coeff_mul_pow (p q : Polynomial Ω) :
    p.comp q = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * q ^ i := by
  rw [comp, eval₂_eq_sum_range]

theorem coeffsIn_comp {A : Subalgebra k Ω} {p q : Polynomial Ω} (hp : CoeffsIn A p) (hq : CoeffsIn A q) :
    CoeffsIn A (p.comp q) := by
  rw [comp_eq_sum_coeff_mul_pow]
  exact coeffsIn_sum _ _ fun i _ => coeffsIn_mul (coeffsIn_C (hp i)) (coeffsIn_pow hq i)

def integerSubalgebra (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) : Subalgebra k Ω where
  carrier := {x | w x ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    calc w x * w y ≤ 1 * 1 := mul_le_mul' hx hy
      _ = 1 := one_mul 1
  add_mem' {x y} hx hy := show w (x + y) ≤ 1 from (Valuation.map_add _ _ _).trans (max_le hx hy)
  algebraMap_mem' c := valuation_algebraMap_le_one hw c

theorem coeff_le_eval_of_isGaussTuple {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w L.val a 1) (l : Fin N)
    (P : Polynomial Ω) (hP : ∀ m, P.coeff m ∈ L) (m : ℕ) : w (P.coeff m) ≤ w (P.eval (a l)) := by
  classical
  set n := P.natDegree
  by_cases hm : n < m
  · rw [P.coeff_eq_zero_of_natDegree_lt hm, map_zero]
    exact bot_le
  push Not at hm
  set Q : MvPolynomial (Fin N) L :=
    ∑ e ∈ Finset.range (n + 1), MvPolynomial.monomial (Finsupp.single l e) ⟨P.coeff e, hP e⟩ with hQ
  have hc : Q.coeff (Finsupp.single l m) = ⟨P.coeff m, hP m⟩ := by
    rw [hQ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Finsupp.single_injective l h)
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have he : MvPolynomial.eval₂ (L.val : L →+* Ω) a Q = P.eval (a l) := by
    rw [hQ, MvPolynomial.eval₂_sum, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
    rfl
  have h := hG.2 Q (Finsupp.single l m)
  rw [hc, he] at h
  simpa using h

theorem coeff_mul_pow_le_eval_of_apply_eq_mul_one_add (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {L F : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} (hG : IsGaussTuple w L.val a 1) (l : Fin N) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z)
    (hF : F ≤ L) (hfix : ∀ y ∈ F, g y = y) {t : Ω} (htL : t ∈ L) (hgt : g t = t * (1 + a l))
    (G : Polynomial Ω) (hCoeffMem : ∀ e, G.coeff e ∈ F) (e : ℕ) : w (G.coeff e) * w t ^ e ≤ w (G.eval t) := by
  classical
  set n := G.natDegree
  by_cases he : n < e
  · rw [G.coeff_eq_zero_of_natDegree_lt he, map_zero, zero_mul]
    exact bot_le
  push Not at he
  set G' : Polynomial Ω := ∑ i ∈ Finset.range (n + 1), monomial i (G.coeff i * t ^ i) with hG'
  have hG'c : ∀ i, G'.coeff i = if i ∈ Finset.range (n + 1) then G.coeff i * t ^ i else 0 := by
    intro i
    rw [hG', finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hG'L : CoeffsIn L.toSubalgebra G' := fun i => by
    rw [hG'c]
    split_ifs
    · exact mul_mem (hF (hCoeffMem i)) (pow_mem htL i)
    · exact zero_mem _
  have hG'e : ∀ u, G'.eval u = G.eval (t * u) := by
    intro u
    rw [hG', eval_finsetSum, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, mul_pow]
    ring
  set H := G'.comp (X + C 1) with hH
  have hCoeffsIn : CoeffsIn L.toSubalgebra H :=
    coeffsIn_comp hG'L (coeffsIn_add coeffsIn_X (coeffsIn_C (L.toSubalgebra.one_mem)))
  have hinv : G' = H.comp (X - C 1) := by
    rw [hH, comp_assoc]
    simp
  have hcoef : G'.coeff e = ∑ m ∈ Finset.range (H.natDegree + 1),
      H.coeff m * ((X - C (1 : Ω)) ^ m : Polynomial Ω).coeff e := by
    conv_lhs => rw [hinv, comp_eq_sum_coeff_mul_pow]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have hint : ∀ m, CoeffsIn (integerSubalgebra hw) ((X - C (1 : Ω)) ^ m) := fun m =>
    coeffsIn_pow (coeffsIn_sub coeffsIn_X (coeffsIn_C ((integerSubalgebra hw).one_mem))) m
  have hHe : H.eval (a l) = g (G.eval t) := by
    rw [hH, eval_comp, eval_add, eval_X, eval_C, hG'e]
    have : g (G.eval t) = G.eval (g t) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfix _ (hCoeffMem i)]
    rw [this, hgt]
    ring_nf
  have hle : w (G'.coeff e) ≤ w (H.eval (a l)) := by
    rw [hcoef]
    refine Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul]
    calc w (H.coeff m) * w (((X - C (1 : Ω)) ^ m : Polynomial Ω).coeff e) ≤ w (H.coeff m) * 1 :=
          mul_le_mul_of_nonneg_left (hint m e) bot_le
      _ = w (H.coeff m) := mul_one _
      _ ≤ _ := coeff_le_eval_of_isGaussTuple hG l H hCoeffsIn m
  rw [hHe, hg, hG'c, if_pos (Finset.mem_range.2 (by omega)), map_mul, map_pow] at hle
  exact hle

end TorusInvariants
end Desingularization.LogResolution.PushedBall

end GaussTupleCoeffBounds

section PartialMonomialSum

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace TorusInvariants
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Classical in
noncomputable def partialMonomialSum (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (p : MvPolynomial (Fin j) K₀)
    (P : (Fin j →₀ ℕ) → Prop) : Ω :=
  ∑ d ∈ p.support, if P d then ((p.coeff d : K₀) : Ω) * ∏ i, T i ^ d i else 0

theorem prod_pow_eq_pow_mul_prod_ite {j : ℕ} (T : Fin j → Ω) (d : Fin j →₀ ℕ) (i : Fin j) :
    ∏ i', T i' ^ d i' = T i ^ d i * ∏ i', (if i' = i then 1 else T i' ^ d i') := by
  classical
  calc ∏ i', T i' ^ d i'
      = ∏ i', ((if i' = i then T i' ^ d i' else 1) * (if i' = i then 1 else T i' ^ d i')) :=
        Finset.prod_congr rfl fun i' _ => by split_ifs <;> simp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem partialMonomialSum_degree_slice_le {K₀ : IntermediateField k Ω} {j : ℕ} (T : Fin j → Ω) (p : MvPolynomial (Fin j) K₀) (i : Fin j)
    (hgi : ∀ G : Polynomial Ω, (∀ e, G.coeff e ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ)) →
      ∀ e, w (G.coeff e) * w (T i) ^ e ≤ w (G.eval (T i)))
    (P : (Fin j →₀ ℕ) → Prop) (e : ℕ) :
    w (partialMonomialSum K₀ T p fun d => P d ∧ d i = e) ≤ w (partialMonomialSum K₀ T p P) := by
  classical
  set F := K₀ ⊔ adjoin k (T '' {i}ᶜ) with hF
  set D := p.support.sup fun d => d i with hD
  have hDle : ∀ d ∈ p.support, d i ≤ D := fun d hd => Finset.le_sup (f := fun d => d i) hd
  let h : ℕ → Ω := fun e' => ∑ d ∈ p.support,
    if P d ∧ d i = e' then ((p.coeff d : K₀) : Ω) * ∏ i', (if i' = i then 1 else T i' ^ d i') else 0
  have hhF : ∀ e', h e' ∈ F := by
    intro e'
    refine sum_mem fun d _ => ?_
    split_ifs
    · refine mul_mem ((le_sup_left : K₀ ≤ F) (p.coeff d).2) (prod_mem fun i' _ => ?_)
      split_ifs with hi'
      · exact one_mem _
      · exact pow_mem ((le_sup_right : adjoin k (T '' {i}ᶜ) ≤ F) (subset_adjoin k _ ⟨i', hi', rfl⟩)) _
    · exact zero_mem _
  have hpart : ∀ e', T i ^ e' * h e' = partialMonomialSum K₀ T p fun d => P d ∧ d i = e' := by
    intro e'
    simp only [partialMonomialSum, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [prod_pow_eq_pow_mul_prod_ite T d i, hd.2]; ring
    · rw [mul_zero]
  set G : Polynomial Ω := ∑ e' ∈ Finset.range (D + 1), monomial e' (h e') with hG
  have hGc : ∀ e', G.coeff e' = if e' ∈ Finset.range (D + 1) then h e' else 0 := by
    intro e'; rw [hG, finsetSum_coeff]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  have hCoeffMem : ∀ e', G.coeff e' ∈ F := fun e' => by
    rw [hGc]; split_ifs
    · exact hhF e'
    · exact zero_mem _
  have hGe : G.eval (T i) = partialMonomialSum K₀ T p P := by
    rw [hG, eval_finsetSum]
    simp only [eval_monomial]
    simp only [fun e' => (mul_comm (h e') (T i ^ e')), hpart, partialMonomialSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hP : P d
    · rw [if_pos hP]
      simp only [hP, true_and]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (hDle d hd)))]
    · rw [if_neg hP]; simp [hP]
  by_cases heD : e ≤ D
  · have h1 := hgi G hCoeffMem e
    rw [hGc, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le heD)), hGe] at h1
    rw [← hpart, map_mul, map_pow, mul_comm]; exact h1
  · have : (partialMonomialSum K₀ T p fun d => P d ∧ d i = e) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [if_neg]; rintro ⟨-, hde⟩; exact heD (hde ▸ hDle d hd)
    rw [this, map_zero]; exact bot_le

theorem isGaussTuple_of_forall_coeff_mul_pow_le {K₀ : IntermediateField k Ω} {j : ℕ} (T : Fin j → Ω)
    (hgi : ∀ i, ∀ G : Polynomial Ω, (∀ e, G.coeff e ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ)) →
      ∀ e, w (G.coeff e) * w (T i) ^ e ≤ w (G.eval (T i))) :
    IsGaussTuple w K₀.val T (fun i => w (T i)) := by
  classical
  refine ⟨fun i => rfl, fun p d => ?_⟩
  have hall : ∀ s : Finset (Fin j),
      w (partialMonomialSum K₀ T p fun d' => ∀ i ∈ s, d' i = d i) ≤ w (partialMonomialSum K₀ T p fun _ => True) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have he : (fun d' : Fin j →₀ ℕ => ∀ i' ∈ insert i s, d' i' = d i') =
          fun d' => (∀ i' ∈ s, d' i' = d i') ∧ d' i = d i := by
        funext d'; apply propext; simp only [Finset.mem_insert, forall_eq_or_imp]; exact and_comm
      rw [he]; exact (partialMonomialSum_degree_slice_le T p i (hgi i) _ (d i)).trans ih
  have h := hall Finset.univ
  have hu : (fun d' : Fin j →₀ ℕ => ∀ i ∈ Finset.univ, d' i = d i) = fun d' => d' = d := by
    funext d'; apply propext; simp only [Finset.mem_univ, true_implies]
    exact ⟨fun h => Finsupp.ext h, fun h i => h ▸ rfl⟩
  have ht : partialMonomialSum K₀ T p (fun _ => True) = MvPolynomial.eval₂ (K₀.val : K₀ →+* Ω) T p := by
    rw [partialMonomialSum, MvPolynomial.eval₂_eq']; simp
  have hd : partialMonomialSum K₀ T p (fun d' => d' = d) = ((p.coeff d : K₀) : Ω) * ∏ i, T i ^ d i := by
    rw [partialMonomialSum]
    by_cases hd : d ∈ p.support
    · refine (Finset.sum_eq_single_of_mem d hd ?_).trans ?_
      · intro b _ hb; exact if_neg hb
      · exact if_pos rfl
    · refine (Finset.sum_eq_zero ?_).trans ?_
      · intro b hb
        have hbd : b ≠ d := fun hbd => hd (hbd ▸ hb)
        exact if_neg hbd
      · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  rw [hu, ht, hd, map_mul, map_prod] at h
  simp only [map_pow] at h
  exact h

end TorusInvariants
end Desingularization.LogResolution.PushedBall

end PartialMonomialSum
