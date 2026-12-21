module

public import Desingularization.HahnEmbedding.VectorSubgroupParametrization

@[expose] public section

section TwistedCombination

open Set Polynomial

namespace Desingularization.AbsorbingWords.TwistedCharacterCombination

variable {κ : Type*} [Field κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

lemma coeff_additiveComp_monomial_add (j : ℕ) (c : κ) (b : κ[X]) (k : ℕ) :
    (additiveComp p (monomial j c) b).coeff (k + j) = c * b.coeff k ^ p ^ j := by
  rw [additiveComp, sum_monomial_index _ _ (by simp), mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_map,
    iterateFrobenius_def]

lemma coeff_additiveComp_monomial_of_lt (j : ℕ) (c : κ) (b : κ[X]) {k : ℕ} (h : k < j) :
    (additiveComp p (monomial j c) b).coeff k = 0 := by
  rw [additiveComp, sum_monomial_index _ _ (by simp), mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    if_neg h.not_ge, mul_zero]

def DegreeLT {ι : Type*} (d : ℕ) (χ : ι → κ[X]) : Prop := ∀ i k, d ≤ k → (χ i).coeff k = 0

noncomputable def twistedCombination {ι σ : Type*} [Fintype σ] (ψ : σ → ι → κ[X]) (D : σ → ℕ) (c : σ → κ)
    (d : ℕ) : ι → κ[X] := ∑ l, fun i => additiveComp p (monomial (d - D l) (c l ^ p ^ d)) (ψ l i)

section
variable {ι σ : Type*} [Fintype σ] {ψ : σ → ι → κ[X]} {D : σ → ℕ} {c : σ → κ} {d : ℕ}

lemma twistedCombination_coeff (hc : ∀ l, d < D l → c l = 0) (i : ι) (k : ℕ) :
    (twistedCombination p ψ D c d i).coeff (d + k) =
      ∑ l, c l ^ p ^ d * (ψ l i).coeff (D l + k) ^ p ^ (d - D l) := by
  rw [twistedCombination, Finset.sum_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : d < D l
  · simp [hc l h, hp.out.ne_zero, additiveComp]
  · rw [← coeff_additiveComp_monomial_add]; congr 1; omega

lemma degreeLT_twistedCombination (hc : ∀ l, d < D l → c l = 0) (hD : ∀ l i, (ψ l i).natDegree ≤ D l) :
    DegreeLT (d + 1) (twistedCombination p ψ D c d) := fun i k hk => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_assoc, twistedCombination_coeff p hc]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by have := hD l i; omega)]
  simp [hp.out.ne_zero]

lemma coeff_twistedCombination_eq_pow_sum (hc : ∀ l, d < D l → c l = 0) (i : ι) {a : σ → κ}
    (ha : ∀ l, (ψ l i).coeff (D l) = a l ^ p ^ D l) :
    (twistedCombination p ψ D c d i).coeff d = (∑ l, c l * a l) ^ p ^ d := by
  have := twistedCombination_coeff p (ψ := ψ) hc i 0
  rw [add_zero] at this
  rw [this, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : d < D l
  · simp [hc l h, hp.out.ne_zero]
  · rw [add_zero, ha, ← pow_mul, ← pow_add, mul_pow]; congr 3; omega

lemma characterEval_twistedCombination_eq_zero [Fintype ι] {z : ι → κ} (h : ∀ l, characterEval p (ψ l) z = 0) :
    characterEval p (twistedCombination p ψ D c d) z = 0 :=
  (charAnnihilator p {z}).sum_mem (fun l _ => by
    rintro _ rfl
    rw [characterEval_additiveComp, h, additivePolyEval_zero_right]) z rfl
end

variable [IsAlgClosed κ] {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma exists_eq_pow_pow (d : ℕ) (x : κ) : ∃ y, x = y ^ p ^ d :=
  (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.out.pos d)).imp fun _ h => h.symm

def HasInvertibleLeadingMatrix (P : (σ ⊕ σ → κ[X]) → Prop) (ψ : σ → σ ⊕ σ → κ[X]) (D : σ → ℕ) (a : Matrix σ σ κ) : Prop :=
  (∀ l, P (ψ l)) ∧ a.det ≠ 0 ∧ (∀ l i, (ψ l i).natDegree ≤ D l) ∧
    ∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l

omit [IsAlgClosed κ] in
lemma natDegree_le_of_degreeLT_succ {ι : Type*} {d : ℕ} {χ : ι → κ[X]} (h : DegreeLT (d + 1) χ) (i : ι) :
    (χ i).natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.2 fun k hk => h i k hk

lemma exists_coeff_eq_pow_sum_of_degreeLT {P : (σ ⊕ σ → κ[X]) → Prop} {ψ : σ → σ ⊕ σ → κ[X]} {D : σ → ℕ} {a : Matrix σ σ κ}
    (h : HasInvertibleLeadingMatrix p P ψ D a) (hm : ∀ ψ' D' a', HasInvertibleLeadingMatrix p P ψ' D' a' → ∑ l, D l ≤ ∑ l, D' l)
    {χ : σ ⊕ σ → κ[X]} (hχ : P χ) {d : ℕ} (hd : DegreeLT (d + 1) χ) :
    ∃ c : σ → κ, (∀ l, d < D l → c l = 0) ∧
      ∀ i, (χ (Sum.inl i)).coeff d = (∑ l, c l * a l i) ^ p ^ d := by
  choose w hw using fun i => exists_eq_pow_pow p d ((χ (Sum.inl i)).coeff d)
  obtain ⟨c, hc⟩ : ∃ c, Matrix.vecMul c a = w :=
    Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.2.1.isUnit) w
  have hc' : w = ∑ l, c l • a l := by
    ext i; simp [← hc, Matrix.vecMul, dotProduct]
  refine ⟨c, fun l hl => ?_, fun i => by rw [hw, hc']; simp⟩
  by_contra c0
  have := hm (Function.update ψ l χ) (Function.update D l d) (a.updateRow l w) ⟨fun m => ?_, ?_,
    fun m i => ?_, fun m i => ?_⟩
  · refine this.not_gt (Finset.sum_lt_sum (fun m _ => ?_) ⟨l, Finset.mem_univ _, by simpa⟩)
    by_cases e : m = l
    · subst e; simpa using hl.le
    · simp [e]
  · by_cases e : m = l
    · subst e; simpa
    · simpa [e] using h.1 m
  · rw [hc', Matrix.det_updateRow_sum]; exact mul_ne_zero c0 h.2.1
  · by_cases e : m = l
    · subst e; simpa using natDegree_le_of_degreeLT_succ hd i
    · simpa [e] using h.2.2.1 m i
  · by_cases e : m = l
    · subst e; simpa using hw i
    · simpa [e, Matrix.updateRow_ne e] using h.2.2.2 m i

lemma degreeLT_of_degreeLT_succ_of_coeff_eq_zero {ι : Type*} {d : ℕ} {χ : ι → κ[X]} (h : DegreeLT (d + 1) χ) (h' : ∀ i, (χ i).coeff d = 0) :
    DegreeLT d χ := fun i k hk => hk.eq_or_lt.elim (fun e => e ▸ h' i) (h i k)

theorem exists_charAnnihilator_generators_isUnit_leadingCoeff (Z : Set (σ ⊕ σ → κ)) (Q : (σ ⊕ σ → κ[X]) → Prop)
    (h1 : ∀ χ ∈ charAnnihilator p Z, ∀ d, DegreeLT d (fun i => χ (Sum.inl i)) ↔ DegreeLT d fun i => χ (Sum.inr i))
    (h2 : ∀ χ ∈ charAnnihilator p Z, ∀ d, DegreeLT d χ →
      χ ∈ Submodule.span κ {φ | (φ ∈ charAnnihilator p Z ∧ Q φ) ∧ DegreeLT d φ})
    (h3 : ∀ i, ∃ χ ∈ charAnnihilator p Z, Q χ ∧ χ (Sum.inl i) ≠ 0 ∧ ∀ j, j ≠ i → χ (Sum.inl j) = 0) :
    ∃ (ψ : σ → σ ⊕ σ → κ[X]) (D : σ → ℕ) (a b : Matrix σ σ κ),
      (∀ l, ψ l ∈ charAnnihilator p Z ∧ Q (ψ l)) ∧ IsUnit a ∧ IsUnit b ∧ (∀ l i, (ψ l i).natDegree ≤ D l) ∧
      (∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l ∧
        (ψ l (Sum.inr i)).coeff (D l) = b l i ^ p ^ D l) ∧
      ∀ z, (∀ l, characterEval p (ψ l) z = 0) → ∀ χ ∈ charAnnihilator p Z, characterEval p χ z = 0 := by
  classical
  have ex : ∃ n, ∃ ψ D a, HasInvertibleLeadingMatrix p (fun φ => φ ∈ charAnnihilator p Z ∧ Q φ) ψ D a ∧ ∑ l, D l = n := by
    choose χ hN hQ h0 hz using h3
    choose w hw using fun i => exists_eq_pow_pow p (χ i (Sum.inl i)).natDegree (χ i (Sum.inl i)).leadingCoeff
    refine ⟨_, χ, fun i => (χ i (Sum.inl i)).natDegree, Matrix.diagonal w,
      ⟨fun l => ⟨hN l, hQ l⟩, ?_, fun l => ?_, fun l i => ?_⟩, rfl⟩
    · rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun i _ e => h0 i (leadingCoeff_eq_zero.1 ?_)
      rw [hw, e]; simp [hp.out.ne_zero]
    · have e : DegreeLT ((χ l (Sum.inl l)).natDegree + 1) fun i => χ l (Sum.inl i) := fun i k hk => by
        by_cases e : i = l
        · subst e; exact coeff_eq_zero_of_natDegree_lt hk
        · simp [hz l i e]
      rintro (i | i)
      · exact natDegree_le_of_degreeLT_succ e i
      · exact natDegree_le_of_degreeLT_succ ((h1 _ (hN l) _).1 e) i
    · by_cases e : i = l
      · subst e; simpa using hw i
      · simp [hz l i e, Matrix.diagonal_apply_ne' _ e, hp.out.ne_zero]
  obtain ⟨ψ, D, a, h, hn⟩ := Nat.find_spec ex
  have hm : ∀ ψ' D' a', HasInvertibleLeadingMatrix p (fun φ => φ ∈ charAnnihilator p Z ∧ Q φ) ψ' D' a' → ∑ l, D l ≤ ∑ l, D' l :=
    fun ψ' D' a' h' => hn ▸ Nat.find_min' ex ⟨ψ', D', a', h', rfl⟩
  have hc : ∀ c d, twistedCombination p ψ D c d ∈ charAnnihilator p Z := fun c d z hz => characterEval_twistedCombination_eq_zero p fun l => (h.1 l).1 z hz
  choose b hb using fun l i => exists_eq_pow_pow p (D l) ((ψ l (Sum.inr i)).coeff (D l))
  have ua := (Matrix.isUnit_iff_isUnit_det _).2 h.2.1.isUnit
  refine ⟨ψ, D, a, Matrix.of b, h.1, ua, ?_, h.2.2.1, fun l i => ⟨h.2.2.2 l i, hb l i⟩, ?_⟩
  · refine Matrix.vecMul_injective_iff_isUnit.1 ?_
    refine (injective_iff_map_eq_zero (Matrix.vecMulLinear (Matrix.of b))).2 fun c h0 => ?_
    have hd : ∀ l, Finset.univ.sup D < D l → c l = 0 := fun l hl =>
      (hl.not_ge (Finset.le_sup (f := D) (Finset.mem_univ l))).elim
    have l1 := degreeLT_twistedCombination p hd h.2.2.1
    have l2 := (h1 _ (hc c _) _).2 (degreeLT_of_degreeLT_succ_of_coeff_eq_zero (fun i => l1 (Sum.inr i)) fun i => by
      rw [coeff_twistedCombination_eq_pow_sum p hd _ fun l => hb l i]
      have := congrFun h0 i
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply] at this
      rw [this]; simp [hp.out.ne_zero])
    refine Matrix.vecMul_injective_iff_isUnit.2 ua (funext fun i => ?_)
    have := l2 i _ le_rfl
    rw [coeff_twistedCombination_eq_pow_sum p hd _ fun l => h.2.2.2 l i] at this
    simpa [Matrix.vecMul, dotProduct] using pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.1 this
  · intro z hz
    have key : ∀ d, ∀ χ ∈ charAnnihilator p Z, DegreeLT d χ → χ ∈ charAnnihilator p {z} := by
      intro d
      induction d with
      | zero =>
        intro χ _ h0
        have : χ = 0 := funext fun i => Polynomial.ext fun k => h0 i k (Nat.zero_le _)
        rw [this]; exact zero_mem _
      | succ d ih =>
        intro χ hχ hd
        refine Submodule.span_le.2 ?_ (h2 χ hχ _ hd)
        rintro φ ⟨hφ, hd⟩
        obtain ⟨c, c0, hc'⟩ := exists_coeff_eq_pow_sum_of_degreeLT p h hm hφ hd
        have l1 : DegreeLT (d + 1) (φ - twistedCombination p ψ D c d) := fun i k hk => by
          simp [hd i k hk, degreeLT_twistedCombination p c0 h.2.2.1 i k hk]
        have m := sub_mem hφ.1 (hc c d)
        have l2 : DegreeLT d fun i => (φ - twistedCombination p ψ D c d) (Sum.inl i) :=
          degreeLT_of_degreeLT_succ_of_coeff_eq_zero (fun i => l1 (Sum.inl i)) fun i => by
            simp [hc', coeff_twistedCombination_eq_pow_sum p c0 _ fun l => h.2.2.2 l i]
        have := ih _ m (by
          rintro (i | i)
          · exact l2 i
          · exact (h1 _ m _).1 l2 i)
        have m2 : twistedCombination p ψ D c d ∈ charAnnihilator p {z} := by rintro _ rfl; exact characterEval_twistedCombination_eq_zero p hz
        simpa using add_mem this m2
    intro χ hχ
    refine key (Finset.univ.sup (fun i => (χ i).natDegree) + 1) χ hχ (fun i k hk => ?_) z rfl
    exact coeff_eq_zero_of_natDegree_lt
      ((Finset.le_sup (f := fun i => (χ i).natDegree) (Finset.mem_univ i)).trans_lt hk)

end Desingularization.AbsorbingWords.TwistedCharacterCombination

end TwistedCombination

section ClosureMembership

open Set Polynomial

namespace Desingularization.AbsorbingWords.TwistedCharacterCombination
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {S B : Set κ}

lemma exists_aut_apply_not_mem_closure (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {x : κ}
    (hx : x ∉ (AlgebraicIndependent.matroid L κ).closure S) {T : Set κ}
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T) :
    ∃ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) ((AlgebraicIndependent.matroid L κ).closure S),
      σ x ∉ (AlgebraicIndependent.matroid L κ).closure T := by
  obtain ⟨y, hy⟩ := exists_notMem_closure hinf (fS.union fT)
  have hy' : y ∉ (AlgebraicIndependent.matroid L κ).closure S := fun h =>
    hy ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_left h)
  obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_of_algebraicIndependent (ι := Unit) (x := fun _ => x) (y := fun _ => y)
    (algebraicIndependent_unique_type_iff.2 (transcendental_closureField_of_notMem_closure hx))
    (algebraicIndependent_unique_type_iff.2 (transcendental_closureField_of_notMem_closure hy'))
  rw [coe_closureField] at hσ
  exact ⟨σ, hσ, fun h =>
    hy ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right (e () ▸ h))⟩

lemma mem_closure_of_forall_sub_mem (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {x : κ}
    (h : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) ((AlgebraicIndependent.matroid L κ).closure S),
      σ x - x ∈ (AlgebraicIndependent.matroid L κ).closure S) :
    x ∈ (AlgebraicIndependent.matroid L κ).closure S := by
  by_contra hx
  obtain ⟨σ, hσ, e⟩ := exists_aut_apply_not_mem_closure hinf fS hx
    (fS.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton x)))
  refine e ?_
  have h1 : σ x - x ∈ closureField L (S ∪ {x}) := (coe_closureField _).superset
    ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_left (h σ hσ))
  have h2 : x ∈ closureField L (S ∪ {x}) := (coe_closureField _).superset
    (subset_closure_of_subset rfl subset_union_right rfl)
  simpa using (coe_closureField _).subset (add_mem h1 h2)

omit [IsAlgClosed κ] in
lemma mem_closure_of_isAlgebraic {x : κ} (h : IsAlgebraic L x) :
    x ∈ (AlgebraicIndependent.matroid L κ).closure S :=
  mem_closure_iff_isAlgebraic_adjoin.2 (h.extendScalars (algebraMap L _).injective)

omit [IsAlgClosed κ] in
lemma exists_isGenericTupleOver (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fB : (AlgebraicIndependent.matroid L κ).IsRkFinite B) (N : ℕ) :
    ∃ α : Fin N → κ, IsGenericTupleOver L B α := by
  induction N with
  | zero => exact ⟨Fin.elim0, by simp [IsGenericTupleOver]⟩
  | succ N ih =>
    obtain ⟨α, h⟩ := ih
    obtain ⟨t, ht⟩ := exists_notMem_closure hinf (fB.union (isRkFinite_range_of_finite α))
    refine ⟨Fin.cons t α, ?_⟩
    rw [IsGenericTupleOver, Fin.range_cons, union_insert,
      (AlgebraicIndependent.matroid L κ).eRk_insert_eq_add_one (by exact ⟨trivial, ht⟩), h,
      Nat.cast_succ, add_assoc]

omit [IsAlgClosed κ] in
lemma isGenericTupleOver_empty (fB : (AlgebraicIndependent.matroid L κ).IsRkFinite B) {N : ℕ}
    {α : Fin N → κ} (h : IsGenericTupleOver L B α) :
    IsGenericTupleOver L ∅ α := by
  have h1 := (AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk B (range α)
  rw [h] at h1
  have h2 := eRk_range_le_card (L := L) α
  simp only [IsGenericTupleOver, empty_union, Matroid.eRk_empty, zero_add]
  exact le_antisymm (by simpa using h2)
    ((ENat.add_le_add_iff_left fB.eRk_lt_top.ne).1 h1)

lemma dim_le_card_of_forall_subset_closure {ι σ : Type*} [Finite ι] [Fintype σ]
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B)
    {H : Subgroup (Multiplicative (ι → κ))}
    (h : ∀ c ∈ H, ∃ y : σ → κ,
      range c.toAdd ⊆ (AlgebraicIndependent.matroid L κ).closure (B ∪ range y)) :
    infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) H ≤ Fintype.card σ := by
  refine iInf₂_le_of_le B hB (iSup₂_le fun c hc => ?_)
  obtain ⟨y, hy⟩ := h c hc
  rw [relRank_pi_eq, tsub_le_iff_left]
  refine le_trans ((AlgebraicIndependent.matroid L κ).eRk_mono
    (union_subset hy (subset_closure_of_subset rfl subset_union_left))) ?_
  rw [Matroid.eRk_closure_eq]
  refine ((AlgebraicIndependent.matroid L κ).eRk_union_le_eRk_add_eRk _ _).trans ?_
  gcongr
  exact eRk_range_le_card y

lemma characterEval_mem_of_isFiniteRankFlat {ι : Type*} [Fintype ι] (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B)
    {K : Subgroup (Multiplicative (ι → κ))}
    (hK : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x ∈ K, σ • x ∈ K) {χ : ι → κ[X]}
    (hχ : ∀ i, CoeffsMem B (χ i))
    (h0 : ∀ c ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) K, characterEval p χ c.toAdd = 0)
    {g} (hg : g ∈ K) : characterEval p χ g.toAdd ∈ B := by
  rw [← autClosure_eq_of_isFiniteRankFlat hB]
  refine mem_autClosure.2 fun σ hσ => ?_
  have h1 := h0 _ (smul_mul_inv_mem_identityComponent hB hK hg hσ)
  rw [toAdd_mul, toAdd_inv, ← sub_eq_add_neg, characterEval_sub_right, sub_eq_zero] at h1
  exact (map_characterEval_of_coeffsMem p hχ (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) g.toAdd).trans h1

variable {G : Type*} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N e : ℕ}

omit [IsAlgClosed κ] in
lemma map_zero_and_map_neg_of_map_add {A : Type*} [AddGroup A] {Θ : A → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t) :
    Θ 0 = 1 ∧ ∀ s, Θ (-s) = (Θ s)⁻¹ := by
  have h0 : Θ 0 = 1 := by simpa using h 0 0
  exact ⟨h0, fun s => eq_inv_of_mul_eq_one_left (by rw [← h, neg_add_cancel, h0])⟩

omit [IsAlgClosed κ] [MulDistribMulAction (κ ≃ₐ[L] κ) G] in
lemma sub_mem_closure_of_eq {Θ : (Fin e → κ) → G} (h : ∀ s t, Θ (s + t) = Θ s * Θ t)
    (hk : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i)) {x y} (e' : Θ x = Θ y) (i : Fin e) :
    x i - y i ∈ (AlgebraicIndependent.matroid L κ).closure S :=
  mem_closure_of_isAlgebraic (hk (x - y) (by rw [sub_eq_add_neg, h, (map_zero_and_map_neg_of_map_add h).2, e', mul_inv_cancel]) i)

lemma mem_closure_of_forall_smul_eq (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (fS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {Θ : (Fin e → κ) → G}
    (h : ∀ s t, Θ (s + t) = Θ s * Θ t) (hk : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i)) {z : Fin e → κ}
    (hz : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, σ • Θ z = Θ z) (i : Fin e) :
    z i ∈ (AlgebraicIndependent.matroid L κ).closure S :=
  mem_closure_of_forall_sub_mem hinf fS fun σ hσ =>
    sub_mem_closure_of_eq h hk ((hΘ σ z).symm.trans (hz σ (mem_fixingSubgroup_of_subset hσ (subset_closure_of_subset rfl subset_rfl)))) i

lemma exists_additivePolyEval_add_mem (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    (hB : IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B) {Θ : (Fin e → κ) → G} {h : κ → G}
    (ha : ∀ s t, Θ (s + t) = Θ s * Θ t) (hk : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i))
    (ha' : ∀ s t, h (s + t) = h s * h t)
    (hh : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ s, σ • h s = h (σ s)) {χ : Fin e → κ[X]}
    (hχ : ∀ i, CoeffsMem B (χ i)) {s : κ} (hs : s ∉ B) {z : Fin e → κ} (hz : Θ z = h s) :
    ∃ a b : κ[X], CoeffsMem B a ∧ CoeffsMem B b ∧ b ≠ 0 ∧ additivePolyEval p a s + additivePolyEval p b (characterEval p χ z) ∈ B := by
  let T : Subgroup (Multiplicative (Fin 2 → κ)) :=
    { carrier := {x | ∃ z, Θ z = h (x.toAdd 0) ∧ x.toAdd 1 = characterEval p χ z}
      one_mem' := ⟨0, by simp [(map_zero_and_map_neg_of_map_add ha).1, (map_zero_and_map_neg_of_map_add ha').1], by simp⟩
      mul_mem' := by
        rintro x y ⟨z, h1, h2⟩ ⟨w, h3, h4⟩
        exact ⟨z + w, by simp [ha, ha', h1, h3], by simp [characterEval_add_right, h2, h4]⟩
      inv_mem' := by
        rintro x ⟨z, h1, h2⟩
        exact ⟨-z, by simp [(map_zero_and_map_neg_of_map_add ha).2, (map_zero_and_map_neg_of_map_add ha').2, h1], by simp [characterEval_neg_right, h2]⟩ }
  have hT : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B, ∀ x ∈ T, σ • x ∈ T := by
    rintro σ hσ x ⟨z, h1, h2⟩
    refine ⟨fun i => σ (z i), by rw [← hΘ, h1, hh σ hσ]; rfl, ?_⟩
    rw [smul_toAdd_apply, h2]
    exact map_characterEval_of_coeffsMem p hχ (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) z
  have hG := algebraicMatroidGeometry L κ hinf
  have hF := hasBoundedRankSupport_pi (L := L) (κ := κ) (ι := Fin 2)
  have hd : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) T) ≤ Fintype.card Unit := by
    refine dim_le_card_of_forall_subset_closure hB fun c hc => ⟨fun _ => c.toAdd 0, ?_⟩
    obtain ⟨z, h1, h2⟩ := identityComponent_le T hc
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact subset_closure_of_subset rfl subset_union_right ⟨(), rfl⟩
    · have : ∀ i, z i ∈ closureField L (B ∪ range fun _ : Unit => c.toAdd 0) := fun i =>
        (coe_closureField _).superset (mem_closure_of_forall_smul_eq hinf (hB.isRkFinite.union (isRkFinite_range_of_finite _)) ha hk hΘ
          (fun σ hσ => by
            rw [h1, hh σ (mem_fixingSubgroup_of_subset hσ subset_union_left)]
            exact congrArg h (mem_fixingSubgroup_iff.1 hσ _ (Or.inr ⟨(), rfl⟩))) i)
      refine (coe_closureField _).subset ?_
      change c.toAdd 1 ∈ closureField L _
      rw [h2]
      exact sum_mem fun i _ => CoeffsMem.additivePolyEval_mem p ((hχ i).mono
        ((subset_closure_of_subset rfl subset_union_left).trans (coe_closureField _).superset)) (this i)
  obtain ⟨φ, h0, h1, h2⟩ := exists_characterEval_eq_zero_coeffsMem_autClosure p hinf (isConnected_identityComponent hG hF T) (S := B)
    (fun σ hσ c hc => smul_mem_identityComponent hG hF (hT σ hσ) hc) id (hd.trans_lt (by
      rw [Fintype.card_fin, Fintype.card_unit]; exact_mod_cast one_lt_two))
  rw [autClosure_eq_of_isFiniteRankFlat hB] at h1
  have h3 := characterEval_mem_of_isFiniteRankFlat p hB hT h1 h2 (g := Multiplicative.ofAdd ![s, characterEval p χ z]) ⟨z, hz, rfl⟩
  simp only [characterEval.eq_1 p φ, Fin.sum_univ_two, toAdd_ofAdd, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h3
  refine ⟨φ 0, φ 1, h1 0, h1 1, fun b0 => ?_, h3⟩
  have a0 : φ 0 ≠ 0 := fun a0 => h0 (by ext1 j; fin_cases j <;> simp [a0, b0])
  rw [b0, additivePolyEval_zero_left, add_zero] at h3
  obtain ⟨σ, hσ, e'⟩ := exists_aut_apply_not_mem_closure hinf hB.isRkFinite (by rwa [hB.closure_eq])
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
      (finite_setOf_additivePolyEval_eq p a0 (additivePolyEval p (φ 0) s)))
  rw [hB.closure_eq] at hσ
  exact e' (subset_closure_of_subset rfl subset_rfl
    (((h1 0).apply_additivePolyEval p (f := (σ : κ →+* κ)) (mem_fixingSubgroup_iff.1 hσ) s).symm.trans (mem_fixingSubgroup_iff.1 hσ _ h3)))

end Desingularization.AbsorbingWords.TwistedCharacterCombination

end ClosureMembership
