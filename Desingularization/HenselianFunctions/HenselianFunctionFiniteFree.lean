module

public import Desingularization.HenselianFunctions.HenselianFunctionAxioms
public import Desingularization.HenselianFunctions.HenselSystemConditions
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

section WeilRestrictionGenericPoint

section RestrictScalarsMatrix

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n : ℕ}

theorem mul_eq_sum_repr_smul (b : Module.Basis (Fin n) A E) (c x : E) : c * x = ∑ K, b.repr x K • (c * b K) := by
  calc c * x = c * ∑ K, b.repr x K • b K := by rw [b.sum_repr]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => mul_smul_comm _ _ _

theorem repr_mem_of_mem_map (b : Module.Basis (Fin n) A E) (I : Ideal A) {e : E}
    (he : e ∈ I.map (algebraMap A E)) (J : Fin n) : b.repr e J ∈ I := by
  revert J
  refine Submodule.span_induction (p := fun e _ => ∀ J, b.repr e J ∈ I) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨a, ha, rfl⟩ J
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ ha
  · simp
  · intro x y _ _ hx hy J
    simpa using add_mem (hx J) (hy J)
  · intro c x _ hx J
    rw [smul_eq_mul, mul_eq_sum_repr_smul b c x, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun K _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ (hx K)

theorem exists_eq_sum_map_mul_basis {σ : Type*} (b : Module.Basis (Fin n) A E) (P : MvPolynomial σ E) :
    ∃ R : Fin n → MvPolynomial σ A, P = ∑ J, map (algebraMap A E) (R J) * C (b J) := by
  induction P using MvPolynomial.induction_on with
  | C e =>
    refine ⟨fun J => C (b.repr e J), ?_⟩
    simp only [map_C, ← C_mul, ← map_sum]
    congr 1
    conv_lhs => rw [← b.sum_repr e]
    simp [Algebra.smul_def]
  | add p q hp hq =>
    obtain ⟨R₁, h₁⟩ := hp
    obtain ⟨R₂, h₂⟩ := hq
    refine ⟨R₁ + R₂, ?_⟩
    rw [h₁, h₂]
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨R, h⟩ := hp
    refine ⟨fun J => R J * X i, ?_⟩
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [map_mul, map_X]
    ring

theorem aeval_algebraMap_map_eq {σ : Type*} (w₀ : σ → A) (R : MvPolynomial σ A) :
    aeval (fun k => algebraMap A E (w₀ k)) (map (algebraMap A E) R) = algebraMap A E (aeval w₀ R) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left (algebraMap A E) (algebraMap A A) w₀ R]
  simp [Function.comp_def]

theorem repr_aeval_algebraMap_eq_aeval {σ : Type*} (b : Module.Basis (Fin n) A E) (w₀ : σ → A) (Q : MvPolynomial σ E)
    (R : Fin n → MvPolynomial σ A) (h : Q = ∑ J, map (algebraMap A E) (R J) * C (b J)) (J : Fin n) :
    b.repr (aeval (fun k => algebraMap A E (w₀ k)) Q) J = aeval w₀ (R J) := by
  have : aeval (fun k => algebraMap A E (w₀ k)) Q = ∑ J, aeval w₀ (R J) • b J := by
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, aeval_algebraMap_map_eq, aeval_C, Algebra.smul_def]
    rfl
  rw [this, b.repr_sum_self]

noncomputable def restrictScalarsMatrix {m : ℕ} (b : Module.Basis (Fin n) A E) (M : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) A :=
  fun x y => b.repr (M x.1 y.1 * b y.2) x.2

variable {m : ℕ} (b : Module.Basis (Fin n) A E)

theorem restrictScalarsMatrix_mul (M M' : Matrix (Fin m) (Fin m) E) : restrictScalarsMatrix b (M * M') = restrictScalarsMatrix b M * restrictScalarsMatrix b M' := by
  ext ⟨i, J⟩ ⟨q, R⟩
  simp only [restrictScalarsMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, mul_eq_sum_repr_smul b (M i l) (M' l q * b R), map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem restrictScalarsMatrix_one : restrictScalarsMatrix (m := m) b 1 = 1 := by
  ext ⟨i, J⟩ ⟨l, K⟩
  simp only [restrictScalarsMatrix, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = l
  · subst h
    simp [Finsupp.single_apply, eq_comm]
  · simp [h]

theorem restrictScalarsMatrix_sub (M M' : Matrix (Fin m) (Fin m) E) : restrictScalarsMatrix b (M - M') = restrictScalarsMatrix b M - restrictScalarsMatrix b M' := by
  ext x y
  simp [restrictScalarsMatrix, sub_mul]

theorem exists_mul_det_restrictScalarsMatrix_sub_one_mem (I : Ideal A) (M : Matrix (Fin m) (Fin m) E)
    (h : ∃ u : E, u * M.det - 1 ∈ I.map (algebraMap A E)) : ∃ u : A, u * (restrictScalarsMatrix b M).det - 1 ∈ I := by
  obtain ⟨u, hu⟩ := h
  let W : Matrix (Fin m) (Fin m) E := u • M.adjugate
  refine ⟨(restrictScalarsMatrix b W).det, ?_⟩
  rw [← Matrix.det_mul, ← restrictScalarsMatrix_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det]
  have : (Ideal.Quotient.mk I).mapMatrix (restrictScalarsMatrix b (W * M)) = 1 := by
    ext x y
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, ← map_one (Ideal.Quotient.mk I)]
    have h1 : restrictScalarsMatrix b (W * M) x y - (1 : Matrix _ _ A) x y = restrictScalarsMatrix b (W * M - 1) x y := by
      rw [restrictScalarsMatrix_sub, restrictScalarsMatrix_one]; rfl
    have h2 : restrictScalarsMatrix b (W * M - 1) x y ∈ I := by
      refine repr_mem_of_mem_map b I (Ideal.mul_mem_right _ _ ?_) _
      have : W * M - 1 = (u * M.det - 1) • (1 : Matrix (Fin m) (Fin m) E) := by
        simp only [W, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, sub_smul, one_smul]
      rw [this, Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hu
    rw [← h1] at h2
    have h3 := Ideal.Quotient.eq.2 h2
    rw [h3, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, Matrix.det_one, sub_self]

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ) (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_le_one_of_eval₂_monic_eq_zero (P : Polynomial A) (hP : P.Monic) (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (x : F)
    (hx : Polynomial.eval₂ π x P = 0) : ‖x‖ ≤ 1 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < ‖x‖ ^ P.natDegree := pow_pos (by linarith) _
  have h1 : x ^ P.natDegree = - ∑ i ∈ Finset.range P.natDegree, π (P.coeff i) * x ^ i := by
    have := hx
    rw [hP.as_sum] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C] at this
    exact eq_neg_of_add_eq_zero_left this
  have h2 : ‖∑ i ∈ Finset.range P.natDegree, π (P.coeff i) * x ^ i‖ < ‖x‖ ^ P.natDegree := by
    refine norm_sum_lt_of_forall_norm_lt _ _ _ hpos fun i hi => ?_
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hπ _))
      (pow_lt_pow_right₀ hc (Finset.mem_range.1 hi))
  have h3 : ‖x‖ ^ P.natDegree = ‖∑ i ∈ Finset.range P.natDegree, π (P.coeff i) * x ^ i‖ := by
    rw [← norm_pow, h1, norm_neg]
  linarith

theorem isAdmissible_map_of_comp_eq [Module.Finite A E] (I : Ideal A) (π : A →+* F) (hπ : IsAdmissible I π) (χ : E →+* F)
    (hχ : χ.comp (algebraMap A E) = π) : IsAdmissible (I.map (algebraMap A E)) χ := by
  have h1 : ∀ e, ‖χ e‖ ≤ 1 := fun e => by
    obtain ⟨P, hP, h0⟩ := (Algebra.IsIntegral.of_finite A E).isIntegral e
    refine norm_le_one_of_eval₂_monic_eq_zero P hP π hπ.1 (χ e) ?_
    rw [← hχ, ← Polynomial.hom_eval₂, h0, map_zero]
  refine ⟨h1, fun e he => ?_⟩
  refine Submodule.span_induction (p := fun e _ => ‖χ e‖ < 1) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨a, ha, rfl⟩
    have : χ (algebraMap A E a) = π a := by rw [← hχ]; rfl
    rw [this]
    exact hπ.2 a ha
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · intro c x _ hx
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 c)) hx

end IsHenselianFunction
end Desingularization.HenselianFunctions

end RestrictScalarsMatrix

section WeilRestrictionGenericPoint

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] {n m : ℕ}
  (b : Module.Basis (Fin n) A E)

noncomputable def genericPoint (i : Fin m) : MvPolynomial (Fin m × Fin n) E := ∑ K, X (i, K) * C (b K)

noncomputable def substGenericPoint : MvPolynomial (Fin m) E →ₐ[E] MvPolynomial (Fin m × Fin n) E := aeval (genericPoint b)

theorem pderiv_genericPoint (i l : Fin m) (K : Fin n) :
    pderiv (l, K) (genericPoint b i) = if i = l then C (b K) else 0 := by
  classical
  simp only [genericPoint, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul]
  by_cases h : i = l
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single K]
    · simp
    · intro K' _ hK
      rw [pderiv_X_of_ne (by simpa using hK)]
      simp
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun K' _ => ?_
    rw [pderiv_X_of_ne (by simp [h])]
    simp

theorem pderiv_substGenericPoint (l : Fin m) (K : Fin n) (P : MvPolynomial (Fin m) E) :
    pderiv (l, K) (substGenericPoint b P) = substGenericPoint b (pderiv l P) * C (b K) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C e => simp [substGenericPoint]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | mul_X p i hp =>
    have hX : substGenericPoint b (X i : MvPolynomial (Fin m) E) = genericPoint b i := by simp [substGenericPoint]
    rw [map_mul, hX, Derivation.leibniz, Derivation.leibniz, hp, pderiv_genericPoint]
    simp only [smul_eq_mul, map_add, map_mul, hX]
    by_cases h : i = l
    · subst h
      simp only [if_true, pderiv_X_self, map_one]
      ring
    · rw [if_neg h, pderiv_X_of_ne h]
      simp only [map_zero]
      ring

theorem eval₂_substGenericPoint {F : Type u} [CommRing F] (χ : E →+* F) (ŷ : Fin m × Fin n → F)
    (P : MvPolynomial (Fin m) E) :
    eval₂ χ ŷ (substGenericPoint b P) = eval₂ χ (fun i => ∑ K, ŷ (i, K) * χ (b K)) P := by
  induction P using MvPolynomial.induction_on with
  | C e => simp [substGenericPoint]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval₂_mul, hp, eval₂_X]
    congr 1
    simp [substGenericPoint, genericPoint, eval₂_sum]

theorem eval₂_eq_sum_eval₂_mul_basis {F : Type u} [CommRing F] {σ : Type*} (χ : E →+* F) (π : A →+* F)
    (hχ : χ.comp (algebraMap A E) = π) (ŷ : σ → F) (Q : MvPolynomial σ E) (R : Fin n → MvPolynomial σ A)
    (h : Q = ∑ J, map (algebraMap A E) (R J) * C (b J)) :
    eval₂ χ ŷ Q = ∑ J, eval₂ π ŷ (R J) * χ (b J) := by
  rw [h, eval₂_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eval₂_mul, eval₂_map, hχ, eval₂_C]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem isHenselianFunctionWithResidue_const (I : Ideal A) (c a : A) (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I c) :
    IsHenselianFunctionWithResidue I (fun π : A →+* F => π c) a :=
  isHenselianFunctionWithResidue_of_sub_mem (isHenselianFunctionWithResidue_apply c) (Ideal.Quotient.eq.1 h.symm)

theorem exists_isHenselianFunction_eval₂_eq_sum_basis [Module.Finite A E] (I : Ideal A) (p : SquareSystemWithApproxRoot E (I.map (algebraMap A E)))
    (z : MvPolynomial (Fin p.m) E) :
    ∃ gs : Fin n → (A →+* F) → F, (∀ J, IsHenselianFunction I (gs J)) ∧ ∀ π : A →+* F, IsAdmissible I π →
      ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → ∀ t, p.IsHenselSolution χ t →
        eval₂ χ t z = ∑ J, gs J π * χ (b J) := by
  classical
  let w₀ : Fin p.m × Fin n → A := fun x => b.repr (p.y₀ x.1) x.2
  have hw : ∀ i, ∑ K, algebraMap A E (w₀ (i, K)) * b K = p.y₀ i := fun i => by
    conv_rhs => rw [← b.sum_repr (p.y₀ i)]
    simp only [Algebra.smul_def, w₀]
  choose R hR using fun i => exists_eq_sum_map_mul_basis b (substGenericPoint b (p.G i))
  let H : Fin p.m × Fin n → MvPolynomial (Fin p.m × Fin n) A := fun x => R x.1 x.2
  have hev : ∀ P, aeval (fun k => algebraMap A E (w₀ k)) (substGenericPoint b P) = aeval p.y₀ P := fun P => by
    rw [substGenericPoint, comp_aeval_apply]
    congr 2
    funext i
    simp only [genericPoint, map_sum, map_mul, aeval_X, aeval_C]
    exact hw i
  have hH : ∀ x, aeval w₀ (H x) ∈ I := by
    rintro ⟨i, J⟩
    show aeval w₀ (R i J) ∈ I
    rw [← repr_aeval_algebraMap_eq_aeval b w₀ _ _ (hR i) J, hev]
    exact repr_mem_of_mem_map b I (p.hG i) J
  have hJm : (Matrix.of fun x y => aeval w₀ (pderiv y (H x))) = restrictScalarsMatrix b (jacobian p.G p.y₀) := by
    ext ⟨i, J⟩ ⟨l, K⟩
    have hd : pderiv (l, K) (substGenericPoint b (p.G i)) =
        ∑ J', map (algebraMap A E) (pderiv (l, K) (R i J')) * C (b J') := by
      conv_lhs => rw [hR i, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul, pderiv_map, mul_comm]
    have h1 := repr_aeval_algebraMap_eq_aeval b w₀ _ _ hd J
    simp only [Matrix.of_apply, restrictScalarsMatrix, jacobian, H]
    rw [← h1, pderiv_substGenericPoint, map_mul, hev, aeval_C]
    rfl
  have hJ : ∃ u : A, u * (Matrix.of fun x y => aeval w₀ (pderiv y (H x))).det - 1 ∈ I := by
    rw [hJm]
    exact exists_mul_det_restrictScalarsMatrix_sub_one_mem b I _ p.hJ
  obtain ⟨q, e, h0, hs⟩ := exists_of_fintype_of_jacobian_unit (F := F) H w₀ hH hJ
  have hex : ∀ π : A →+* F, IsAdmissible I π → ∃ y, q.IsHenselSolution π y := fun π hπ => (existsUnique_isHenselSolution q π hπ).exists
  let sol : (A →+* F) → Fin q.m → F := fun π => if h : IsAdmissible I π then (hex π h).choose else 0
  have hsolP : ∀ π, IsAdmissible I π → q.IsHenselSolution π (sol π) := fun π h => by
    simp only [sol, h, dif_pos]
    exact (hex π h).choose_spec
  have hy : ∀ k, IsHenselianFunctionWithResidue I (fun π => sol π (e k)) (w₀ k) := fun k =>
    ⟨q, X (e k), by simp [h0], fun π hπ y hy => by
      rw [eval₂_X]
      show sol π (e k) = y (e k)
      rw [(existsUnique_isHenselSolution q π hπ).unique (hsolP π hπ) hy]⟩
  obtain ⟨Z, hZ⟩ := exists_eq_sum_map_mul_basis b (substGenericPoint b z)
  refine ⟨fun J π => eval₂ π (fun k => sol π (e k)) (Z J), fun J => ?_, fun π hπ χ hχ t ht => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      (eval₂ (Ideal.Quotient.mk I) (fun l => Ideal.Quotient.mk I (w₀ l)) (Z J))
    exact ⟨a, isHenselianFunctionWithResidue_eval₂ (fun π => π) (Ideal.Quotient.mk I) (fun c a h => isHenselianFunctionWithResidue_const I c a h)
      (fun π k => sol π (e k)) w₀ hy (Z J) a ha⟩
  obtain ⟨s1, s2⟩ := (hs π (sol π)).1 (hsolP π hπ)
  have hA := isAdmissible_map_of_comp_eq I π hπ χ hχ
  have hχπ : ∀ a, χ (algebraMap A E a) = π a := fun a => by rw [← hχ]; rfl
  set ŷ : Fin p.m × Fin n → F := fun k => sol π (e k) with hŷ
  have ht' : p.IsHenselSolution χ (fun i => ∑ K, ŷ (i, K) * χ (b K)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← eval₂_substGenericPoint, eval₂_eq_sum_eval₂_mul_basis b χ π hχ ŷ _ _ (hR i)]
      refine Finset.sum_eq_zero fun J _ => ?_
      have := s1 (i, J)
      simp only [H] at this
      rw [show ŷ = sol π ∘ e from rfl, this, zero_mul]
    · have e1 : χ (p.y₀ i) = ∑ K, π (w₀ (i, K)) * χ (b K) := by
        conv_lhs => rw [← hw i, map_sum]
        simp only [map_mul, hχπ]
      rw [e1, ← Finset.sum_sub_distrib]
      refine norm_sum_lt_of_forall_norm_lt _ _ _ one_pos fun K _ => ?_
      rw [← sub_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hA.1 _)) (s2 (i, K))
  rw [(existsUnique_isHenselSolution p χ hA).unique ht ht', ← eval₂_substGenericPoint, eval₂_eq_sum_eval₂_mul_basis b χ π hχ ŷ _ _ hZ]

end IsHenselianFunction
end Desingularization.HenselianFunctions

end WeilRestrictionGenericPoint

end WeilRestrictionGenericPoint

section CharpolyRootValuation

open Polynomial
open scoped NNReal TensorProduct
universe u
namespace Desingularization.HenselianFunctions.CharacteristicRoots

variable {F : Type u} [Field F]

theorem valuation_multiset_sum_le (w : Valuation F ℝ≥0) (s : Multiset F) (c : ℝ≥0) (h : ∀ x ∈ s, w x ≤ c) :
    w s.sum ≤ c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact Valuation.map_add_le w (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem valuation_multiset_prod_le_pow (w : Valuation F ℝ≥0) (s : Multiset F) (c : ℝ≥0) (h : ∀ x ∈ s, w x ≤ c) :
    w s.prod ≤ c ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, map_mul, pow_succ, mul_comm]
    exact mul_le_mul' (ih fun x hx => h x (by simp [hx])) (h a (by simp))

theorem valuation_esymm_le_pow (w : Valuation F ℝ≥0) (s : Multiset F) (c : ℝ≥0) (h : ∀ x ∈ s, w x ≤ c) (i : ℕ) :
    w (s.esymm i) ≤ c ^ i := by
  refine valuation_multiset_sum_le w _ _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hts, hc⟩ := Multiset.mem_powersetCard.mp ht
  rw [← hc]
  exact valuation_multiset_prod_le_pow w t c fun x hx => h x (Multiset.mem_of_le hts hx)

theorem mem_spectrum_lmul_iff {B : Type u} [CommRing B] [Algebra F B] (b : B) (z : F) :
    z ∈ spectrum F (Algebra.lmul F B b : Module.End F B) ↔ z ∈ spectrum F b := by
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
  have h : algebraMap F (Module.End F B) z - Algebra.lmul F B b
      = Algebra.lmul F B (algebraMap F B z - b) := by
    rw [map_sub, AlgHom.commutes]
  rw [h]
  constructor
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨(u⁻¹ : (Module.End F B)ˣ).val 1, ?_⟩
    have h1 : (u.val * (u⁻¹ : (Module.End F B)ˣ).val) 1 = 1 := by rw [Units.mul_inv]; rfl
    rw [hu] at h1
    simpa [sub_mul] using h1
  · exact fun h => h.map (Algebra.lmul F B)

end Desingularization.HenselianFunctions.CharacteristicRoots

namespace Desingularization.HenselianFunctions
open Desingularization.HenselianFunctions.CharacteristicRoots

theorem rootValuation_bound_iff_coeff_bound : RootValuationBoundIffCoeffBound := by
  intro F _ _ w p θ hp
  constructor
  · intro h i hi
    have hk := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p)
      (Nat.sub_le p.natDegree i)
    rw [hk, hp.leadingCoeff, one_mul, Nat.sub_sub_self hi, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul]
    exact valuation_esymm_le_pow w _ _ (fun x hx => h x (isRoot_of_mem_roots hx)) i
  · intro h z hz
    by_contra hc
    replace hc := not_le.mp hc
    have hz0 : w z ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have hn : p.natDegree ≠ 0 := by
      intro h0
      have := (Polynomial.Monic.natDegree_eq_zero hp).mp h0
      rw [this] at hz
      simp [IsRoot] at hz
    have hev := congrArg (eval z) hp.as_sum
    rw [show eval z p = 0 from hz, eval_add, eval_pow, eval_X, eval_finsetSum] at hev
    simp only [eval_mul, eval_C, eval_pow, eval_X] at hev
    have heq : z ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i :=
      eq_neg_of_add_eq_zero_left hev.symm
    have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) < w z ^ p.natDegree := by
      refine Valuation.map_sum_lt w (pow_ne_zero _ hz0) fun i hi => ?_
      have hi' : i < p.natDegree := Finset.mem_range.mp hi
      have h1 := h (p.natDegree - i) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hi'.le] at h1
      have h2 : θ ^ (p.natDegree - i) < w z ^ (p.natDegree - i) :=
        pow_lt_pow_left₀ hc zero_le (by omega)
      have h3 : w z ^ (p.natDegree - i) * w z ^ i = w z ^ p.natDegree := by
        rw [← pow_add]; congr 1; omega
      rw [map_mul, map_pow, ← h3]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) (pow_pos (pos_iff_ne_zero.mpr hz0) _)
    rw [← Valuation.map_neg, ← heq, map_pow] at hlt
    exact lt_irrefl _ hlt

theorem isRoot_charpoly_iff_exists_hom : IsRootCharpolyIffExistsHom := by
  intro T E F _ _ _ _ _ _ _ _ π g z
  let _ : Algebra T F := π.toAlgebra
  have hπ : ∀ t, algebraMap T F t = π t := fun _ => rfl
  let gF : F ⊗[T] E := 1 ⊗ₜ g
  have hlm : (Algebra.lmul F (F ⊗[T] E) gF : Module.End F (F ⊗[T] E))
      = (Algebra.lmul T E g : Module.End T E).baseChange F := by
    ext x
    simp [gF]
  have hroot : ((LinearMap.charpoly (Algebra.lmul T E g)).map π).IsRoot z ↔ z ∈ spectrum F gF := by
    rw [← mem_spectrum_lmul_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff_isRoot_charpoly, hlm, LinearMap.charpoly_baseChange]
    rfl
  rw [hroot]
  constructor
  · intro h
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits (spectrum.mem_iff.mp h)
    let _ := Ideal.Quotient.field m
    have : Algebra.IsIntegral F (F ⊗[T] E ⧸ m) := Algebra.IsIntegral.of_finite _ _
    have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := F ⊗[T] E ⧸ m)
    let ε : F ≃+* (F ⊗[T] E ⧸ m) := RingEquiv.ofBijective (algebraMap F _) bij
    let ι : E →+* F ⊗[T] E := (Algebra.TensorProduct.includeRight : E →ₐ[T] F ⊗[T] E).toRingHom
    refine ⟨ε.symm.toRingHom.comp ((Ideal.Quotient.mk m).comp ι), ?_, ?_⟩
    · ext t
      show ε.symm (Ideal.Quotient.mk m (1 ⊗ₜ algebraMap T E t)) = π t
      rw [RingEquiv.symm_apply_eq]
      show _ = Ideal.Quotient.mk m (algebraMap F (F ⊗[T] E) (π t))
      congr 1
      rw [Algebra.algebraMap_eq_smul_one t, ← hπ, Algebra.TensorProduct.algebraMap_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp [Algebra.algebraMap_eq_smul_one]
    · show ε.symm (Ideal.Quotient.mk m gF) = z
      rw [RingEquiv.symm_apply_eq]
      show _ = Ideal.Quotient.mk m (algebraMap F (F ⊗[T] E) z)
      exact (Ideal.Quotient.eq.mpr (by simpa using m.neg_mem hmem))
  · rintro ⟨χ, hχ, rfl⟩
    let χa : E →ₐ[T] F := { χ with commutes' := fun t => by
                                    exact DFunLike.congr_fun hχ t }
    let Φ : F ⊗[T] E →ₐ[F] F := Algebra.TensorProduct.lift (AlgHom.id F F) χa fun _ _ => Commute.all _ _
    rw [spectrum.mem_iff]
    intro hu
    have h1 := hu.map Φ
    have h2 : Φ (algebraMap F _ (χ g) - gF) = 0 := by
      simp [Φ, gF, χa]
    rw [h2] at h1
    exact not_isUnit_zero h1

end Desingularization.HenselianFunctions

end CharpolyRootValuation

open MvPolynomial
open scoped TensorProduct
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [IsAlgClosed F]

theorem henselianFunctionFiniteFree (I : Ideal A) : HenselianFunctionFiniteFree A F I := by
  classical
  intro E _ _ _ _ g hg
  obtain ⟨a₀, p, z, -, hz⟩ := hg
  by_cases hA : Nontrivial A
  swap
  · rw [not_nontrivial_iff_subsingleton] at hA
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun π _ _ => ?_⟩
    have : (1 : F) = 0 := by
      rw [← map_one π, Subsingleton.elim (1 : A) 0, map_zero]
    exact absurd this one_ne_zero
  let n := Module.finrank A E
  let b : Module.Basis (Fin n) A E := Module.finBasis A E
  obtain ⟨gs, hgs, hrep⟩ := exists_isHenselianFunction_eval₂_eq_sum_basis (F := F) b I p z
  choose a ha using hgs
  let R' := MvPolynomial (Fin n) A
  let E' := R' ⊗[A] E
  let γ : E' := ∑ J, (X J : R') ⊗ₜ[A] b J
  let Pc : Polynomial R' := LinearMap.charpoly (Algebra.lmul R' E' γ)
  have hm : Pc.Monic := LinearMap.charpoly_monic _
  refine ⟨Pc.natDegree, fun i π => eval₂ π (fun J => gs J π) (Pc.coeff i), fun i => ?_, fun π hπ w => ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
      (eval₂ (Ideal.Quotient.mk I) (fun l => Ideal.Quotient.mk I (a l)) (Pc.coeff i))
    exact ⟨c, isHenselianFunctionWithResidue_eval₂ (fun π => π) (Ideal.Quotient.mk I) (fun c a h => isHenselianFunctionWithResidue_const I c a h)
      (fun π J => gs J π) a ha _ c hc⟩
  let π' : R' →+* F := eval₂Hom π (fun J => gs J π)
  have hroot := isRoot_charpoly_iff_exists_hom R' E' F π' γ w
  have hl : w ^ Pc.natDegree + ∑ i : Fin Pc.natDegree, eval₂ π (fun J => gs J π) (Pc.coeff i) * w ^ (i : ℕ) =
      (Pc.map π').eval w := by
    conv_rhs => rw [hm.as_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => eval₂ π (fun J => gs J π) (Pc.coeff i) * w ^ i)]
    simp [Polynomial.eval_finsetSum, Polynomial.map_sum, π']
    rfl
  have key : ∀ χ : E →+* F, χ.comp (algebraMap A E) = π → g χ = ∑ J, gs J π * χ (b J) := fun χ hχ => by
    have hA' := isAdmissible_map_of_comp_eq I π hπ χ hχ
    obtain ⟨t, ht, -⟩ := existsUnique_isHenselSolution p χ hA'
    rw [hz χ hA' t ht, hrep π hπ χ hχ t ht]
  have hπ'X : ∀ J, π' (X J) = gs J π := fun J => eval₂_X _ _ _
  have hπ'C : ∀ c, π' (C c) = π c := fun c => eval₂_C _ _ _
  rw [hl]
  refine Iff.trans hroot ?_
  constructor
  · rintro ⟨χ', h1, h2⟩
    have h1' : ∀ r, χ' (r ⊗ₜ[A] (1 : E)) = π' r := fun r => by
      rw [← h1]
      rfl
    let χ : E →+* F := χ'.comp (Algebra.TensorProduct.includeRight : E →ₐ[A] E').toRingHom
    have hχa : ∀ e, χ e = χ' ((1 : R') ⊗ₜ[A] e) := fun _ => rfl
    have hχ : χ.comp (algebraMap A E) = π := by
      ext c
      have e1 : (C c : R') = c • (1 : R') := by rw [smul_eq_C_mul, mul_one]
      have e2 : (1 : R') ⊗ₜ[A] algebraMap A E c = (C c : R') ⊗ₜ[A] (1 : E) := by
        rw [e1, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      show χ (algebraMap A E c) = π c
      rw [hχa, e2, h1', hπ'C]
    refine ⟨χ, hχ, ?_⟩
    rw [key χ hχ, ← h2, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have e3 : (X J : R') ⊗ₜ[A] b J = ((X J : R') ⊗ₜ[A] (1 : E)) * ((1 : R') ⊗ₜ[A] b J) := by simp
    rw [e3, map_mul, h1', hπ'X, ← hχa]
  · rintro ⟨χ, hχ, rfl⟩
    let _ : Algebra A F := π.toAlgebra
    let fa : R' →ₐ[A] F := { π' with commutes' := fun c => by
                                      exact hπ'C c }
    let ga : E →ₐ[A] F := { χ with commutes' := fun c => DFunLike.congr_fun hχ c }
    have hfa : ∀ r, fa r = π' r := fun _ => rfl
    have hga : ∀ e, ga e = χ e := fun _ => rfl
    refine ⟨(Algebra.TensorProduct.productMap fa ga).toRingHom, ?_, ?_⟩
    · refine RingHom.ext fun r => ?_
      show Algebra.TensorProduct.productMap fa ga (r ⊗ₜ[A] (1 : E)) = π' r
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, hfa]
    · rw [key χ hχ]
      show Algebra.TensorProduct.productMap fa ga γ = _
      simp only [γ, map_sum, Algebra.TensorProduct.productMap_apply_tmul, hfa, hga, hπ'X]

end IsHenselianFunction

end Desingularization.HenselianFunctions
