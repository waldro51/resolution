module

public import Desingularization.HenselianFunctions.HenselianFunctionAxioms

@[expose] public section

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
