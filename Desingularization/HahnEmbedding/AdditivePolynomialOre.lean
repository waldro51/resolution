module

public import Desingularization.HahnEmbedding.AdditiveCover

@[expose] public section

section AdditivePolynomial

open Set Polynomial

namespace Desingularization.AbsorbingWords

variable {κ : Type*} [Field κ] (p : ℕ)

@[simp] lemma additivePolyEval_zero_left (x : κ) : additivePolyEval p 0 x = 0 := by simp [additivePolyEval]

lemma additivePolyEval_add_left (a b : κ[X]) (x : κ) : additivePolyEval p (a + b) x = additivePolyEval p a x + additivePolyEval p b x := by
  unfold additivePolyEval
  exact sum_add_index a b _ (by simp) (by intros; ring)

@[simp] lemma additivePolyEval_monomial (i : ℕ) (c x : κ) : additivePolyEval p (monomial i c) x = c * x ^ p ^ i := by
  unfold additivePolyEval
  exact sum_monomial_index _ _ (by simp)

@[simp] lemma additivePolyEval_C (c x : κ) : additivePolyEval p (C c) x = c * x := by
  rw [← monomial_zero_left, additivePolyEval_monomial]; simp

@[simp] lemma additivePolyEval_one (x : κ) : additivePolyEval p 1 x = x := by rw [← C_1, additivePolyEval_C, one_mul]

lemma additivePolyEval_smul_left (c : κ) (a : κ[X]) (x : κ) : additivePolyEval p (c • a) x = c * additivePolyEval p a x := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [smul_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb, mul_add]
  | monomial i d => rw [smul_monomial, additivePolyEval_monomial, additivePolyEval_monomial, smul_eq_mul, mul_assoc]

noncomputable def additivePolyEvalLinear (x : κ) : κ[X] →ₗ[κ] κ where
  toFun a := additivePolyEval p a x
  map_add' a b := additivePolyEval_add_left p a b x
  map_smul' c a := additivePolyEval_smul_left p c a x

lemma additivePolyEval_neg_left (a : κ[X]) (x : κ) : additivePolyEval p (-a) x = -additivePolyEval p a x := map_neg (additivePolyEvalLinear p x) a

lemma additivePolyEval_sub_left (a b : κ[X]) (x : κ) : additivePolyEval p (a - b) x = additivePolyEval p a x - additivePolyEval p b x :=
  map_sub (additivePolyEvalLinear p x) a b

lemma additivePolyEval_sum_left {ι : Type*} (s : Finset ι) (a : ι → κ[X]) (x : κ) :
    additivePolyEval p (∑ i ∈ s, a i) x = ∑ i ∈ s, additivePolyEval p (a i) x := map_sum (additivePolyEvalLinear p x) a s

lemma additivePolyEval_C_mul (c : κ) (a : κ[X]) (x : κ) : additivePolyEval p (C c * a) x = c * additivePolyEval p a x := by
  rw [← smul_eq_C_mul, additivePolyEval_smul_left]

lemma additivePolyEval_X_pow_mul (k : ℕ) (a : κ[X]) (x : κ) : additivePolyEval p (X ^ k * a) x = additivePolyEval p a (x ^ p ^ k) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb]
  | monomial i d => rw [X_pow_mul_monomial, additivePolyEval_monomial, additivePolyEval_monomial, ← pow_mul, ← pow_add,
      add_comm]

lemma additivePolyEval_map {κ' : Type*} [Field κ'] (f : κ →+* κ') (a : κ[X]) (x : κ) :
    additivePolyEval p (a.map f) (f x) = f (additivePolyEval p a x) := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.map_add, additivePolyEval_add_left, additivePolyEval_add_left, ha, hb, map_add]
  | monomial i d => simp

noncomputable def additivePolyToPoly (a : κ[X]) : κ[X] := a.sum fun i c => monomial (p ^ i) c

lemma eval_additivePolyToPoly (a : κ[X]) (x : κ) : (additivePolyToPoly p a).eval x = additivePolyEval p a x := by
  simp [additivePolyToPoly, additivePolyEval, Polynomial.sum, eval_finsetSum]

variable [hp : Fact p.Prime]

lemma coeff_additivePolyToPoly_pow (a : κ[X]) (i : ℕ) : (additivePolyToPoly p a).coeff (p ^ i) = a.coeff i := by
  have hi := Nat.pow_right_injective hp.out.two_le
  simp only [additivePolyToPoly, Polynomial.sum, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, hi.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

lemma natDegree_additivePolyToPoly {a : κ[X]} (ha : a ≠ 0) : (additivePolyToPoly p a).natDegree = p ^ a.natDegree := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_
    exact Nat.pow_le_pow_right hp.out.pos (le_natDegree_of_mem_supp i hi)
  · rw [coeff_additivePolyToPoly_pow]; exact leadingCoeff_ne_zero.2 ha

lemma leadingCoeff_additivePolyToPoly (a : κ[X]) : (additivePolyToPoly p a).leadingCoeff = a.leadingCoeff := by
  by_cases ha : a = 0
  · simp [ha, additivePolyToPoly]
  · rw [leadingCoeff, natDegree_additivePolyToPoly p ha, coeff_additivePolyToPoly_pow, leadingCoeff]

lemma additivePolyEval_zero_right (a : κ[X]) : additivePolyEval p a 0 = 0 := by
  simp [additivePolyEval, Polynomial.sum, hp.out.ne_zero]

lemma finite_setOf_additivePolyEval_eq {a : κ[X]} (ha : a ≠ 0) (y : κ) : {x | additivePolyEval p a x = y}.Finite := by
  have h : additivePolyToPoly p a - C y ≠ 0 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_additivePolyToPoly p ha, natDegree_zero] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  refine (finite_setOfPred_isRoot h).subset fun x hx => ?_
  simpa [eval_additivePolyToPoly, sub_eq_zero] using hx

lemma finite_setOf_additivePolyEval_eq_zero {a : κ[X]} (ha : a ≠ 0) : {x | additivePolyEval p a x = 0}.Finite := finite_setOf_additivePolyEval_eq p ha 0

lemma eq_zero_of_forall_additivePolyEval_eq_zero [Infinite κ] {a : κ[X]} (h : ∀ x, additivePolyEval p a x = 0) : a = 0 := by
  by_contra ha
  exact infinite_univ ((finite_setOf_additivePolyEval_eq_zero p ha).subset fun x _ => h x)

lemma additivePolyEval_ext [Infinite κ] {a b : κ[X]} (h : ∀ x, additivePolyEval p a x = additivePolyEval p b x) : a = b :=
  sub_eq_zero.1 (eq_zero_of_forall_additivePolyEval_eq_zero p fun x => by rw [additivePolyEval_sub_left, h, sub_self])

lemma additivePolyEval_surjective [IsAlgClosed κ] {a : κ[X]} (ha : a ≠ 0) : Function.Surjective (additivePolyEval p a) := by
  intro y
  have h : (additivePolyToPoly p a - C y).degree ≠ 0 := fun h => by
    have := natDegree_eq_of_degree_eq_some h
    rw [natDegree_sub_C, natDegree_additivePolyToPoly p ha] at this
    exact pow_ne_zero _ hp.out.ne_zero this
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ h
  exact ⟨x, by simpa [eval_additivePolyToPoly, sub_eq_zero] using hx⟩

variable [CharP κ p]

lemma additivePolyEval_add_right (a : κ[X]) (x y : κ) : additivePolyEval p a (x + y) = additivePolyEval p a x + additivePolyEval p a y := by
  simp [additivePolyEval, Polynomial.sum, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

noncomputable def additivePolyAddHom (a : κ[X]) : κ →+ κ := AddMonoidHom.mk' (additivePolyEval p a) (additivePolyEval_add_right p a)

@[simp] lemma additivePolyAddHom_apply (a : κ[X]) (x : κ) : additivePolyAddHom p a x = additivePolyEval p a x := rfl

lemma additivePolyEval_neg_right (a : κ[X]) (x : κ) : additivePolyEval p a (-x) = -additivePolyEval p a x := map_neg (additivePolyAddHom p a) x

lemma additivePolyEval_sub_right (a : κ[X]) (x y : κ) : additivePolyEval p a (x - y) = additivePolyEval p a x - additivePolyEval p a y :=
  map_sub (additivePolyAddHom p a) x y

lemma additivePolyEval_sum_right {ι : Type*} (s : Finset ι) (a : κ[X]) (x : ι → κ) :
    additivePolyEval p a (∑ i ∈ s, x i) = ∑ i ∈ s, additivePolyEval p a (x i) := map_sum (additivePolyAddHom p a) x s

noncomputable def additiveComp (a b : κ[X]) : κ[X] :=
  a.sum fun i c => C c * X ^ i * b.map (iterateFrobenius κ p i)

lemma additivePolyEval_additiveComp (a b : κ[X]) (x : κ) : additivePolyEval p (additiveComp p a b) x = additivePolyEval p a (additivePolyEval p b x) := by
  rw [additiveComp, Polynomial.sum, additivePolyEval_sum_left, additivePolyEval, Polynomial.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, additivePolyEval_C_mul, additivePolyEval_X_pow_mul, ← iterateFrobenius_def, additivePolyEval_map, iterateFrobenius_def]

variable [Infinite κ]

lemma additiveComp_assoc (a b c : κ[X]) : additiveComp p (additiveComp p a b) c = additiveComp p a (additiveComp p b c) :=
  additivePolyEval_ext p fun x => by simp only [additivePolyEval_additiveComp]

lemma additiveComp_add_left (a b c : κ[X]) : additiveComp p (a + b) c = additiveComp p a c + additiveComp p b c :=
  additivePolyEval_ext p fun x => by simp only [additivePolyEval_additiveComp, additivePolyEval_add_left]

lemma additiveComp_add_right (a b c : κ[X]) : additiveComp p a (b + c) = additiveComp p a b + additiveComp p a c :=
  additivePolyEval_ext p fun x => by simp only [additivePolyEval_additiveComp, additivePolyEval_add_left, additivePolyEval_add_right]

@[simp] lemma additiveComp_one_left (a : κ[X]) : additiveComp p 1 a = a := additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp]

@[simp] lemma additiveComp_one_right (a : κ[X]) : additiveComp p a 1 = a := additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp]

@[simp] lemma additiveComp_zero_left (a : κ[X]) : additiveComp p 0 a = 0 := additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp]

@[simp] lemma additiveComp_zero_right (a : κ[X]) : additiveComp p a 0 = 0 :=
  additivePolyEval_ext p fun x => by simp [additivePolyEval_additiveComp, additivePolyEval_zero_right]

lemma additivePolyToPoly_additiveComp (a b : κ[X]) : additivePolyToPoly p (additiveComp p a b) = (additivePolyToPoly p a).comp (additivePolyToPoly p b) :=
  Polynomial.funext fun x => by simp only [eval_comp, eval_additivePolyToPoly, additivePolyEval_additiveComp]

lemma leadingCoeff_additiveComp (a b : κ[X]) :
    (additiveComp p a b).leadingCoeff = a.leadingCoeff * b.leadingCoeff ^ p ^ a.natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb, hp.out.ne_zero]
  rw [← leadingCoeff_additivePolyToPoly p, additivePolyToPoly_additiveComp, leadingCoeff_comp, leadingCoeff_additivePolyToPoly,
    leadingCoeff_additivePolyToPoly, natDegree_additivePolyToPoly p ha]
  rw [natDegree_additivePolyToPoly p hb]
  exact pow_ne_zero _ hp.out.ne_zero

lemma additiveComp_ne_zero {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) : additiveComp p a b ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_additiveComp] at *
  exact mul_ne_zero ha (pow_ne_zero _ hb)

lemma natDegree_additiveComp {a b : κ[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (additiveComp p a b).natDegree = a.natDegree + b.natDegree := by
  apply Nat.pow_right_injective hp.out.two_le
  have := congrArg natDegree (additivePolyToPoly_additiveComp p a b)
  rwa [natDegree_comp, natDegree_additivePolyToPoly p ha, natDegree_additivePolyToPoly p hb,
    natDegree_additivePolyToPoly p (additiveComp_ne_zero p ha hb), ← pow_add] at this

lemma natDegree_additiveComp_le (a b : κ[X]) : (additiveComp p a b).natDegree ≤ a.natDegree + b.natDegree := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  exact (natDegree_additiveComp p ha hb).le

end Desingularization.AbsorbingWords

end AdditivePolynomial

open Set Polynomial

namespace Desingularization.AbsorbingWords

section
variable {κ : Type*} [Field κ] {T : Type*} [SetLike T κ] [SubfieldClass T κ] {E : T}
  {a b : κ[X]}

lemma CoeffsMem.mono {A B : Set κ} (h : CoeffsMem A a) (hAB : A ⊆ B) : CoeffsMem B a := fun i => hAB (h i)

lemma coeffsMem_zero : CoeffsMem (E : Set κ) 0 := fun _ => by simp

lemma coeffsMem_monomial (i : ℕ) {c : κ} (h : c ∈ E) : CoeffsMem (E : Set κ) (monomial i c) :=
  fun j => by rw [coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp [h]

lemma coeffsMem_C {c : κ} (h : c ∈ E) : CoeffsMem (E : Set κ) (C c) := coeffsMem_monomial 0 h

lemma coeffsMem_one : CoeffsMem (E : Set κ) 1 := coeffsMem_C (one_mem E)

lemma CoeffsMem.add (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a + b) := fun i => by rw [coeff_add]; exact add_mem (ha i) (hb i)

lemma CoeffsMem.neg (ha : CoeffsMem (E : Set κ) a) : CoeffsMem (E : Set κ) (-a) :=
  fun i => by rw [coeff_neg]; exact neg_mem (ha i)

lemma CoeffsMem.sub (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a - b) := fun i => by rw [coeff_sub]; exact sub_mem (ha i) (hb i)

lemma CoeffsMem.sum {ι : Type*} {s : Finset ι} {f : ι → κ[X]}
    (h : ∀ i ∈ s, CoeffsMem (E : Set κ) (f i)) : CoeffsMem (E : Set κ) (∑ i ∈ s, f i) :=
  fun j => by rw [finsetSum_coeff]; exact sum_mem fun i hi => h i hi j

lemma CoeffsMem.mul (ha : CoeffsMem (E : Set κ) a) (hb : CoeffsMem (E : Set κ) b) :
    CoeffsMem (E : Set κ) (a * b) :=
  fun i => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (ha _) (hb _)

lemma CoeffsMem.leadingCoeff_mem {B : Set κ} (ha : CoeffsMem B a) : a.leadingCoeff ∈ B := ha _

lemma CoeffsMem.additivePolyEval_mem (p : ℕ) (ha : CoeffsMem (E : Set κ) a) {x : κ} (hx : x ∈ E) : additivePolyEval p a x ∈ E :=
  sum_mem fun i _ => mul_mem (ha i) (pow_mem hx _)

lemma CoeffsMem.map_eq {B : Set κ} (ha : CoeffsMem B a) {f : κ →+* κ} (hf : ∀ x ∈ B, f x = x) :
    a.map f = a := by
  ext i; rw [coeff_map, hf _ (ha i)]

lemma CoeffsMem.apply_additivePolyEval (p : ℕ) {B : Set κ} (ha : CoeffsMem B a) {f : κ →+* κ}
    (hf : ∀ x ∈ B, f x = x) (x : κ) : f (additivePolyEval p a x) = additivePolyEval p a (f x) := by
  rw [← additivePolyEval_map, ha.map_eq hf]

lemma CoeffsMem.additiveComp (p : ℕ) [Fact p.Prime] [CharP κ p] (ha : CoeffsMem (E : Set κ) a)
    (hb : CoeffsMem (E : Set κ) b) : CoeffsMem (E : Set κ) (Desingularization.AbsorbingWords.additiveComp p a b) :=
  CoeffsMem.sum fun i _ => by
    simp only [C_mul_X_pow_eq_monomial]
    exact (coeffsMem_monomial i (ha i)).mul fun j => by
      rw [coeff_map, iterateFrobenius_def]; exact pow_mem (hb j) _

end

namespace VectorGroupCharacters
variable {κ : Type*} [Field κ] {T : Type*} [SetLike T κ] [SubfieldClass T κ]

structure EuclideanMul (E : T) (m : κ[X] → κ[X] → κ[X]) : Prop where
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  addl : ∀ a b c, m (a + b) c = m a c + m b c
  addr : ∀ a b c, m a (b + c) = m a b + m a c
  one : ∀ a, m 1 a = a
  one' : ∀ a, m a 1 = a
  zero : ∀ a, m 0 a = 0
  ne : ∀ a b, a ≠ 0 → b ≠ 0 → m a b ≠ 0
  mem : ∀ a b, CoeffsMem (E : Set κ) a → CoeffsMem (E : Set κ) b → CoeffsMem (E : Set κ) (m a b)
  step : ∀ f b, CoeffsMem (E : Set κ) f → CoeffsMem (E : Set κ) b → f ≠ 0 → b ≠ 0 →
    b.natDegree ≤ f.natDegree → ∃ q, CoeffsMem (E : Set κ) q ∧ (m q b).natDegree = f.natDegree ∧
      (m q b).leadingCoeff = f.leadingCoeff

variable {E : T} {m : κ[X] → κ[X] → κ[X]}

lemma EuclideanMul.exists_div_mod (h : EuclideanMul E m) {b : κ[X]} (hb : CoeffsMem (E : Set κ) b) (b0 : b ≠ 0) (f : κ[X])
    (hf : CoeffsMem (E : Set κ) f) : ∃ q r, CoeffsMem (E : Set κ) q ∧ CoeffsMem (E : Set κ) r ∧
      f = m q b + r ∧ r.degree < b.degree := by
  induction f using (degree_lt_wf (R := κ)).induction with
  | _ f ih =>
  by_cases hlt : f.degree < b.degree
  · exact ⟨0, f, coeffsMem_zero, hf, by rw [h.zero, zero_add], hlt⟩
  have f0 : f ≠ 0 := by
    rintro rfl
    exact hlt (by rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 b0))
  obtain ⟨q, hq, e1, e2⟩ := h.step f b hf hb f0 b0 (natDegree_le_natDegree (not_lt.1 hlt))
  have n0 : m q b ≠ 0 := by rwa [← leadingCoeff_ne_zero, e2, leadingCoeff_ne_zero]
  obtain ⟨q', r, hq', hr, e, hd⟩ := ih (f - m q b)
    (degree_sub_lt_left (by rw [degree_eq_natDegree f0, degree_eq_natDegree n0, e1]) f0 e2.symm)
    (hf.sub (h.mem _ _ hq hb))
  exact ⟨q + q', r, hq.add hq', hr, by rw [h.addl, add_assoc, ← e, add_sub_cancel], hd⟩

lemma EuclideanMul.exists_ore (h : EuclideanMul E m) (b : κ[X]) (hb : CoeffsMem (E : Set κ) b) (b0 : b ≠ 0) (a : κ[X])
    (ha : CoeffsMem (E : Set κ) a) : ∃ u u', CoeffsMem (E : Set κ) u ∧ CoeffsMem (E : Set κ) u' ∧
      u ≠ 0 ∧ m u a = m u' b := by
  induction b using (degree_lt_wf (R := κ)).induction generalizing a with
  | _ b ih =>
  obtain ⟨q, r, hq, hr, e, hd⟩ := h.exists_div_mod hb b0 a ha
  by_cases r0 : r = 0
  · exact ⟨1, q, coeffsMem_one, hq, one_ne_zero, by rw [h.one, e, r0, add_zero]⟩
  obtain ⟨w, w', hw, hw', w0, e'⟩ := ih r hd hr r0 b hb
  refine ⟨w', m w' q + w, hw', (h.mem _ _ hw' hq).add hw, ?_, ?_⟩
  · rintro rfl
    exact h.ne _ _ w0 b0 (by rw [e', h.zero])
  · rw [e, h.addr, h.addl, h.assoc, e']

lemma EuclideanMul.exists_ore_finite (h : EuclideanMul E m) {ι : Type*} [Finite ι] (a b : ι → κ[X])
    (ha : ∀ l, CoeffsMem (E : Set κ) (a l)) (hb : ∀ l, CoeffsMem (E : Set κ) (b l)) (b0 : ∀ l, b l ≠ 0) :
    ∃ (u : κ[X]) (Q : ι → κ[X]), CoeffsMem (E : Set κ) u ∧ (∀ l, CoeffsMem (E : Set κ) (Q l)) ∧ u ≠ 0 ∧
      ∀ l, m u (a l) = m (Q l) (b l) := by
  classical
  have key : ∀ s : Finset ι, ∃ u, CoeffsMem (E : Set κ) u ∧ u ≠ 0 ∧
      ∀ l ∈ s, ∃ Q, CoeffsMem (E : Set κ) Q ∧ m u (a l) = m Q (b l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, coeffsMem_one, one_ne_zero, by simp⟩
    | insert l s _ ih =>
      obtain ⟨u, hu, u0, H⟩ := ih
      obtain ⟨w, w', hw, hw', w0, e⟩ := h.exists_ore (b l) (hb l) (b0 l) _ (h.mem _ _ hu (ha l))
      refine ⟨m w u, h.mem _ _ hw hu, h.ne _ _ w0 u0, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨w', hw', by rw [h.assoc, e]⟩
      · obtain ⟨Q, hQ, e⟩ := H k hk
        exact ⟨m w Q, h.mem _ _ hw hQ, by rw [h.assoc, h.assoc, e]⟩
  have := Fintype.ofFinite ι
  obtain ⟨u, hu, u0, H⟩ := key Finset.univ
  choose Q hQ e using fun l => H l (Finset.mem_univ l)
  exact ⟨u, Q, hu, hQ, u0, e⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP κ p] [Infinite κ]

lemma euclideanMul_additiveComp_swap [PerfectRing κ p] (E : T) (hE : ∀ x : κ, x ^ p ∈ E → x ∈ E) :
    EuclideanMul E (fun a b : κ[X] => additiveComp p b a) := by
  refine ⟨fun _ _ _ => (additiveComp_assoc p _ _ _).symm, fun _ _ _ => additiveComp_add_right p _ _ _,
    fun _ _ _ => additiveComp_add_left p _ _ _, additiveComp_one_right p, additiveComp_one_left p,
    additiveComp_zero_right p, fun _ _ h h' => additiveComp_ne_zero p h' h, fun _ _ h h' => CoeffsMem.additiveComp p h' h,
    fun f b hf hb f0 b0 hd => ?_⟩
  have hE' : ∀ (k : ℕ) (x : κ), x ^ p ^ k ∈ E → x ∈ E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact fun x hx => ih x (hE _ (by rwa [← pow_mul, ← pow_succ]))
  have hl := leadingCoeff_ne_zero.2 b0
  obtain ⟨c, hc⟩ := (bijective_iterateFrobenius κ p b.natDegree).2
    (f.leadingCoeff / b.leadingCoeff)
  rw [iterateFrobenius_def] at hc
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hc
    exact div_ne_zero (leadingCoeff_ne_zero.2 f0) hl hc.symm
  refine ⟨monomial (f.natDegree - b.natDegree) c, coeffsMem_monomial _ (hE' b.natDegree c
    (hc ▸ div_mem hf.leadingCoeff_mem hb.leadingCoeff_mem)), ?_, ?_⟩
  · rw [natDegree_additiveComp p b0 (by simpa using c0), natDegree_monomial_eq _ c0]; omega
  · rw [leadingCoeff_additiveComp, leadingCoeff_monomial, hc, mul_div_cancel₀ _ hl]

end VectorGroupCharacters

open Desingularization.AbsorbingWords.VectorGroupCharacters
variable {κ : Type*} [Field κ] {T : Type*} [SetLike T κ] [SubfieldClass T κ]
  (p : ℕ) [hp : Fact p.Prime] [CharP κ p] [Infinite κ] (E : T)

variable [PerfectRing κ p] (hE : ∀ x : κ, x ^ p ∈ E → x ∈ E)
include hE

theorem exists_additiveComp_right_div {f b : κ[X]} (hf : CoeffsMem (E : Set κ) f) (hb : CoeffsMem (E : Set κ) b)
    (b0 : b ≠ 0) : ∃ q r, CoeffsMem (E : Set κ) q ∧ CoeffsMem (E : Set κ) r ∧
      f = additiveComp p b q + r ∧ r.degree < b.degree := (euclideanMul_additiveComp_swap p E hE).exists_div_mod hb b0 f hf

theorem exists_additiveComp_right_ore_finite {ι : Type*} [Finite ι] (a b : ι → κ[X])
    (ha : ∀ l, CoeffsMem (E : Set κ) (a l)) (hb : ∀ l, CoeffsMem (E : Set κ) (b l)) (b0 : ∀ l, b l ≠ 0) :
    ∃ (u : κ[X]) (Q : ι → κ[X]), CoeffsMem (E : Set κ) u ∧ (∀ l, CoeffsMem (E : Set κ) (Q l)) ∧ u ≠ 0 ∧
      ∀ l, additiveComp p (a l) u = additiveComp p (b l) (Q l) := (euclideanMul_additiveComp_swap p E hE).exists_ore_finite a b ha hb b0

end Desingularization.AbsorbingWords
