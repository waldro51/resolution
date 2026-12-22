module

public import Desingularization.LogResolution.StableChartRefinement.RationalSpecialization
public import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
public import Desingularization.LogResolution.ValuationCharts.TrivialValuationProductCharts
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank

@[expose] public section

section PartialMonomialSum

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
    simp only [coeff_monomial_apply]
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
    intro e'; rw [hG, finsetSum_coeff]; simp only [coeff_monomial_apply]; rw [Finset.sum_ite_eq']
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

end PartialMonomialSum

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace TorusInvariants
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κg : Subfield Ω}

def invariantField (g : Ω ≃ₐ[k] Ω) : IntermediateField k Ω where
  carrier := {y | g y = y}
  mul_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_mul] at *; rw [hx, hy]
  one_mem' := map_one g
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_add] at *; rw [hx, hy]
  zero_mem' := map_zero g
  algebraMap_mem' c := g.commutes c
  inv_mem' x hx := by simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [hx]

abbrev adjoinInitial (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (m : ℕ) : IntermediateField k Ω :=
  K₀ ⊔ adjoin k (T '' {i | (i : ℕ) < m})

theorem adjoinInitial_succ (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {m : ℕ} (hm : m < j) :
    adjoinInitial K₀ T (m + 1) = adjoinInitial K₀ T m ⊔ k⟮T ⟨m, hm⟩⟯ := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) ((adjoin_le_iff).2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact (le_sup_left : adjoinInitial K₀ T m ≤ _) ((le_sup_right : adjoin k _ ≤ adjoinInitial K₀ T m) (subset_adjoin k _ ⟨i, hi, rfl⟩))
    · have : i = ⟨m, hm⟩ := Fin.ext hi
      subst this
      exact (le_sup_right : k⟮T ⟨m, hm⟩⟯ ≤ _) (mem_adjoin_simple_self k _)
  · refine sup_le (sup_le le_sup_left ((adjoin.mono _ _ _ ?_).trans le_sup_right)) ?_
    · exact Set.image_mono fun i (hi : (i : ℕ) < m) => (Nat.lt_succ_of_lt hi : (i : ℕ) < m + 1)
    · refine adjoin_simple_le_iff.2 ((le_sup_right : adjoin k _ ≤ adjoinInitial K₀ T (m + 1)) (subset_adjoin k _ ?_))
      exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩

theorem adjoinInitial_zero (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) : adjoinInitial K₀ T 0 = K₀ := by
  simp [adjoinInitial]

theorem adjoinInitial_eq_sup_adjoin (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) :
    adjoinInitial K₀ T j = K₀ ⊔ adjoin k (Set.range T) := by
  have : T '' {i | (i : ℕ) < j} = Set.range T := by
    rw [← Set.image_univ]; congr 1; ext i; simp
  rw [adjoinInitial, this]

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω]

theorem hasLocalMonomialization_sup_adjoin_of_isGaussVariable (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {K₀ : IntermediateField k Ω}
    (hK₀ : ∃ A, IsAffineModel κg w K₀ A) {j : ℕ} (T : Fin j → Ω)
    (hg : ∀ m (hm : m < j), IsGaussVariable w (adjoinInitial K₀ T m) (T ⟨m, hm⟩)) (hE : HasLocalMonomialization κg w K₀) :
    HasLocalMonomialization κg w (K₀ ⊔ adjoin k (Set.range T)) := by
  have key : ∀ m, m ≤ j → (∃ A, IsAffineModel κg w (adjoinInitial K₀ T m) A) ∧ HasLocalMonomialization κg w (adjoinInitial K₀ T m) := by
    intro m
    induction m with
    | zero => intro _; rw [adjoinInitial_zero]; exact ⟨hK₀, hE⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [adjoinInitial_succ K₀ T (by omega : m < j)]
      exact ⟨(LocalUniformizationCharts.TrivialOnGroundField.gaussExtGroundMonomializationFull_of_isTrivialOn hw _ _ _ h1 (hg m (by omega))).1,
        (LocalUniformizationCharts.TrivialOnGroundField.gaussExtLocalMonomialization_of_isTrivialOn hw _ _ _ h1 (hg m (by omega)) h2).1⟩
  rw [← adjoinInitial_eq_sup_adjoin]; exact (key j le_rfl).2

end TorusInvariants

open Desingularization.LogResolution.PushedBall.TorusInvariants in
theorem torusInvariant_isGaussExtension {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : TorusInvariantIsGaussExtension k Ω := by
  intro κg K₀ j T N a hEssFiniteType hAI hGa hTor
  have key : ∀ i (F : IntermediateField k Ω), F ≤ K₀ ⊔ adjoin k (T '' {i}ᶜ) → ∀ G : Polynomial Ω,
      (∀ e, G.coeff e ∈ F) → ∀ e, normValuation Ω (G.coeff e) * normValuation Ω (T i) ^ e ≤ normValuation Ω (G.eval (T i)) := by
    intro i F hF G hG e
    obtain ⟨Φ, l, hK, hT⟩ := hTor i
    have hg : ∀ z, normValuation Ω (Φ.g z) = normValuation Ω z := fun z => Subtype.ext (Φ.iso z)
    have hFL : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ adjoinTuple K₀ T :=
      sup_le le_sup_left ((adjoin.mono _ _ _ (Set.image_subset_range _ _)).trans le_sup_right)
    have hfix : ∀ y ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ), Φ.g y = y := by
      have : K₀ ⊔ adjoin k (T '' {i}ᶜ) ≤ invariantField Φ.g := by
        refine sup_le (fun y hy => hK y hy) ((adjoin_le_iff).2 ?_)
        rintro _ ⟨i', hi', rfl⟩
        show Φ.g (T i') = T i'
        rw [hT i', if_neg (fun h => hi' (Set.mem_singleton_iff.2 h))]
      exact fun y hy => this hy
    have hTL : T i ∈ adjoinTuple K₀ T :=
      (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
    have hgt : Φ.g (T i) = T i * (1 + a l) := by rw [hT i, if_pos rfl]
    exact coeff_mul_pow_le_eval_of_apply_eq_mul_one_add (fun c hc => hw c hc) hGa l Φ.g hg hFL hfix hTL hgt G (fun e => hF (hG e)) e
  refine ⟨isGaussTuple_of_forall_coeff_mul_pow_le T fun i G hG e => key i _ le_rfl G hG e, fun hE => ?_⟩
  refine hasLocalMonomialization_sup_adjoin_of_isGaussVariable (fun c hc => hw c hc) hEssFiniteType.1 T (fun m hm => ⟨hAI.ne_zero _, fun G hG e => ?_⟩) hE
  refine key ⟨m, hm⟩ (adjoinInitial K₀ T m) (sup_le_sup_left (adjoin.mono _ _ _ ?_) K₀) G hG e
  rintro _ ⟨i, hi, rfl⟩
  refine ⟨i, fun h => ?_, rfl⟩
  have : (i : ℕ) = m := congrArg Fin.val (Set.mem_singleton_iff.1 h)
  simp only [Set.mem_ofPred_eq] at hi; omega

end Desingularization.LogResolution.PushedBall
