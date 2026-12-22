module

public import Desingularization.LogResolution.PurelyInseparableApproximation.LinearCombinationNorm
public import Desingularization.LogResolution.UniformizationStates.IntegralCoordinateDegreeBound

@[expose] public section

section SeparablePowerSpanning

section ClosureApproximation

open scoped NNReal
open Filter Topology

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma exists_near_of_mem_closure (R Kc : Subfield E) (hK : (Kc : Set E) = closure (R : Set E)) :
    ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ c ∈ R, ‖x - c‖ < ε := by
  intro x hx ε hε
  rw [← SetLike.mem_coe, hK, Metric.mem_closure_iff] at hx
  obtain ⟨c, hc, hd⟩ := hx ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hd⟩

lemma norm_le_norm_linearCombination_of_closure (R Kc : Subfield E) (hK : (Kc : Set E) = closure (R : Set E)) {N : ℕ}
    (g : Fin N → E) (hg1 : ∀ k, ‖g k‖ ≤ 1)
    (hg : ∀ c : Fin N → E, (∀ k, c k ∈ R) → ∀ k, ‖c k‖ ≤ ‖∑ k', c k' * g k'‖) :
    ∀ x : Fin N → Kc, ∀ k, ‖(x k : E)‖ ≤ ‖linearCombination Kc x g‖ := by
  intro x k
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hlt : ∀ k, ∃ c ∈ R, ‖(x k : E) - c‖ < δ / 2 := fun k =>
    exists_near_of_mem_closure R Kc hK _ (x k).2 (δ / 2) (by positivity)
  choose c hcR hcx using hlt
  have h1 := hg c hcR k
  have h2 : ‖∑ k', (c k' - x k') * g k'‖ ≤ δ / 2 := norm_sum_le_of_forall_norm_le _ _ (by positivity) fun k' _ => by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg1 k')).trans (hcx k').le
  have h3 : ∑ k', c k' * g k' = linearCombination Kc x g + ∑ k', (c k' - x k') * g k' := by
    simp [linearCombination, sub_mul, Finset.sum_sub_distrib]
  have h4 : ‖(x k : E)‖ ≤ max ‖c k‖ (δ / 2) := by
    have := IsUltrametricDist.norm_add_le_max (c k) ((x k : E) - c k)
    rw [add_sub_cancel] at this
    exact this.trans (max_le_max le_rfl (hcx k).le)
  rw [h3] at h1
  have h5 := h1.trans (IsUltrametricDist.norm_add_le_max _ _)
  rcases le_max_iff.1 h4 with h6 | h6
  · rcases le_max_iff.1 h5 with h7 | h7
    · linarith [norm_nonneg (linearCombination Kc x g)]
    · have : ‖c k‖ ≤ δ / 2 := h7.trans h2
      linarith [norm_nonneg (linearCombination Kc x g)]
  · linarith [norm_nonneg (linearCombination Kc x g)]

lemma tendsto_one_div_add_one_atTop_zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma exists_linearCombination_eq_of_approx [CompleteSpace E] (R Kc : Subfield E) (hK : (Kc : Set E) = closure (R : Set E))
    {N : ℕ} (g : Fin N → E)
    (hg : ∀ c : Fin N → E, (∀ k, c k ∈ R) → ∀ k, ‖c k‖ ≤ ‖∑ k', c k' * g k'‖) (y : E)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ c : Fin N → E, (∀ k, c k ∈ R) ∧ ‖y - ∑ k, c k * g k‖ < ε) :
    ∃ b : Fin N → Kc, y = linearCombination Kc b g := by
  choose c hcR hcy using fun n : ℕ => hy (1 / ((n : ℝ) + 1)) (by positivity)
  have hcau : ∀ k, CauchySeq fun n => c n k := by
    intro k
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 1 / ((N : ℝ) + 1)) (fun n m M hn hm => ?_)
      tendsto_one_div_add_one_atTop_zero
    rw [dist_eq_norm]
    have h1 := hg (fun k => c n k - c m k) (fun k => R.sub_mem (hcR n k) (hcR m k)) k
    have h2 : ∑ k', (c n k' - c m k') * g k' = -(y - ∑ k', c n k' * g k') + (y - ∑ k', c m k' * g k') := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [h2] at h1
    refine h1.trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_))
    · rw [norm_neg]; refine (hcy n).le.trans ?_
      gcongr
    · refine (hcy m).le.trans ?_
      gcongr
  choose b hb using fun k => cauchySeq_tendsto_of_complete (hcau k)
  have hbK : ∀ k, b k ∈ Kc := by
    intro k
    rw [← SetLike.mem_coe, hK]
    exact mem_closure_of_tendsto (hb k) (Eventually.of_forall fun n => hcR n k)
  refine ⟨fun k => ⟨b k, hbK k⟩, ?_⟩
  have hT1 : Tendsto (fun n => ∑ k, c n k * g k) atTop (𝓝 (∑ k, b k * g k)) :=
    tendsto_finsetSum _ fun k _ => (hb k).mul_const (g k)
  have hT2 : Tendsto (fun n => ∑ k, c n k * g k) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_one_atTop_zero
    rw [norm_sub_rev]; exact (hcy n).le
  exact tendsto_nhds_unique hT2 hT1

end Desingularization.LogResolution.DeckTransformations.DigitMonomials

end ClosureApproximation

section DigitMonomial

open scoped NNReal

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j : ℕ} (u : Fin j → K')

noncomputable def reducedMonomial (I : Fin j → Fin p) : E := ∏ i, ((u i : K') : E) ^ (I i : ℕ)

noncomputable def digitMonomial {a : ℕ} (D : Fin a → Fin j → Fin p) : E :=
  ∏ t : Fin a, (reducedMonomial u (D t)) ^ (p ^ (t : ℕ))

lemma reducedMonomial_mem (I : Fin j → Fin p) : reducedMonomial u I ∈ K' :=
  K'.prod_mem fun i _ => K'.pow_mem (u i).2 _

lemma digitMonomial_mem {a : ℕ} (D : Fin a → Fin j → Fin p) : digitMonomial u D ∈ K' :=
  K'.prod_mem fun t _ => K'.pow_mem (reducedMonomial_mem u _) _

lemma digitMonomial_cons {a : ℕ} (I : Fin j → Fin p) (D : Fin a → Fin j → Fin p) :
    digitMonomial u (Fin.cons I D : Fin (a + 1) → Fin j → Fin p) = reducedMonomial u I * (digitMonomial u D) ^ p := by
  simp only [digitMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    pow_one, Fin.val_succ, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← pow_mul, pow_succ]

lemma digitMonomial_zero (D : Fin 0 → Fin j → Fin p) : digitMonomial u D = 1 := by simp [digitMonomial]

lemma sum_digitMonomial_pow_succ_eq {a : ℕ} (c : (Fin (a + 1) → Fin j → Fin p) → E) :
    ∑ D, digitMonomial u D * c D ^ (p ^ (a + 1)) =
      ∑ I, reducedMonomial u I * (∑ D : Fin a → Fin j → Fin p, digitMonomial u D * c (Fin.cons I D) ^ (p ^ a)) ^ p := by
  rw [← (Fin.consEquiv fun _ : Fin (a + 1) => Fin j → Fin p).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  show digitMonomial u (Fin.cons I D : Fin (a + 1) → Fin j → Fin p) * c (Fin.cons I D) ^ (p ^ (a + 1)) = _
  rw [digitMonomial_cons, mul_pow, ← pow_mul, ← pow_succ, mul_assoc]

variable {u}

lemma exists_eq_sum_reducedMonomial_mul_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    ∀ x ∈ K', ∃ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') ∧ x = ∑ I, reducedMonomial u I * a I ^ p := by
  intro x hx
  obtain ⟨a, ha⟩ := hu.1 ⟨x, hx⟩
  refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
  have := congrArg Subtype.val ha
  push_cast at this
  simpa [reducedMonomial] using this

lemma norm_pow_le_norm_sum_reducedMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    ∀ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') → ∀ J, ‖a J‖ ^ p ≤ ‖∑ I, reducedMonomial u I * a I ^ p‖ := by
  intro a ha J
  have h1 := (hu.2 (fun I => ⟨a I, ha I⟩) J).1
  have h2 : ((∑ I, (∏ m, u m ^ (I m : ℕ)) * (⟨a I, ha I⟩ : K') ^ p : K') : E) =
      ∑ I, reducedMonomial u I * a I ^ p := by
    push_cast; rfl
  calc ‖a J‖ ^ p = ‖(⟨a J, ha J⟩ : K')‖ ^ p := rfl
    _ ≤ _ := h1
    _ = _ := by rw [← h2]; rfl

lemma norm_le_one_of_isOrthonormalPBasis (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : Fin j) : ‖((u m : K') : E)‖ ≤ 1 :=
  (hu.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

theorem exists_eq_sum_digitMonomial_mul_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : ℕ) :
    ∀ x ∈ K', ∃ c : (Fin a → Fin j → Fin p) → E, (∀ D, c D ∈ K') ∧
      x = ∑ D, digitMonomial u D * c D ^ (p ^ a) := by
  induction a with
  | zero =>
    intro x hx
    refine ⟨fun _ => x, fun _ => hx, ?_⟩
    simp [digitMonomial_zero]
  | succ a ih =>
    intro x hx
    obtain ⟨b, hbK, hb⟩ := exists_eq_sum_reducedMonomial_mul_pow hu x hx
    choose c hcK hc using fun I => ih (b I) (hbK I)
    refine ⟨fun D => c (D 0) (Fin.tail D), fun D => hcK _ _, ?_⟩
    rw [sum_digitMonomial_pow_succ_eq, hb]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hc I]
    simp

theorem norm_pow_le_norm_sum_digitMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : ℕ) :
    ∀ c : (Fin a → Fin j → Fin p) → E, (∀ D, c D ∈ K') →
      ∀ D0, ‖c D0‖ ^ (p ^ a) ≤ ‖∑ D, digitMonomial u D * c D ^ (p ^ a)‖ := by
  induction a with
  | zero =>
    intro c _ D0
    have : ∀ D : Fin 0 → Fin j → Fin p, D = D0 := fun D => Subsingleton.elim _ _
    simp [digitMonomial_zero]
    exact le_of_eq (congrArg _ (congrArg c (Subsingleton.elim _ _)))
  | succ a ih =>
    intro c hc D0
    rw [sum_digitMonomial_pow_succ_eq]
    have hb : ∀ I, (∑ D : Fin a → Fin j → Fin p, digitMonomial u D * c (Fin.cons I D) ^ (p ^ a)) ∈ K' :=
      fun I => K'.sum_mem fun D _ => K'.mul_mem (digitMonomial_mem u D) (K'.pow_mem (hc _) _)
    have h1 := norm_pow_le_norm_sum_reducedMonomial hu _ hb (D0 0)
    have h2 := ih (fun D => c (Fin.cons (D0 0) D)) (fun D => hc _) (Fin.tail D0)
    simp only [Fin.cons_self_tail] at h2
    calc ‖c D0‖ ^ (p ^ (a + 1)) = (‖c D0‖ ^ (p ^ a)) ^ p := by rw [← pow_mul, pow_succ]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 p
      _ ≤ _ := h1

end Desingularization.LogResolution.DeckTransformations.DigitMonomials

end DigitMonomial

section RationalFunctionSubfield

open scoped NNReal

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials
open MvPolynomial

variable {E : Type*} [NormedField E] (K' : Subfield E) {m : ℕ} (w : Fin m → E)

def rationalFunctionSubfield : Subfield E where
  carrier := {x | ∃ P Q : MvPolynomial (Fin m) K', aeval w Q ≠ 0 ∧ x = aeval w P / aeval w Q}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    exact ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [h1, h2], by rw [div_add_div _ _ h1 h2]; simp; ring⟩
  mul_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    exact ⟨P1 * P2, Q1 * Q2, by simp [h1, h2], by rw [div_mul_div_comm]; simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, h, rfl⟩
    exact ⟨-P, Q, h, by simp [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, h, rfl⟩
    by_cases hP : aeval w P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

theorem exists_eq_aeval_div_aeval : ∀ x ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w, ∃ P Q : MvPolynomial (Fin m) K',
    aeval w Q ≠ 0 ∧ x = aeval w P / aeval w Q := by
  have key : Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w ≤ rationalFunctionSubfield K' w := by
    refine sup_le (fun x hx => ⟨C ⟨x, hx⟩, 1, by simp, by simp; rfl⟩) (Subfield.closure_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  exact fun x hx => key hx

theorem aeval_mem_adjoinVariables (P : MvPolynomial (Fin m) K') : aeval w P ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact (le_sup_left : K' ≤ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) c.2
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP ((le_sup_right : _ ≤ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) (Subfield.subset_closure ⟨i, rfl⟩))

theorem exists_common_denominator {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → E) (hc : ∀ k, c k ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) :
    ∃ Q : MvPolynomial (Fin m) K', aeval w Q ≠ 0 ∧ ∀ k, ∃ P : MvPolynomial (Fin m) K',
      c k * aeval w Q = aeval w P := by
  choose P Q hQ hcPQ using fun k => exists_eq_aeval_div_aeval K' w (c k) (hc k)
  refine ⟨∏ k, Q k, ?_, fun k => ⟨P k * ∏ k' ∈ Finset.univ.erase k, Q k', ?_⟩⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hQ k
  · rw [hcPQ k, map_mul, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    field_simp [hQ k]

theorem aeval_monomial_eq_mul_prod (N : Fin m →₀ ℕ) (c : K') :
    aeval w (monomial N c) = (c : E) * ∏ l, w l ^ N l := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem aeval_eq_sum_coeff_mul_prod (P : MvPolynomial (Fin m) K') :
    aeval w P = ∑ L ∈ P.support, ((P.coeff L : K') : E) * ∏ l, w l ^ L l := by
  conv_lhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl fun L _ => aeval_monomial_eq_mul_prod K' w L _

end Desingularization.LogResolution.DeckTransformations.DigitMonomials

end RationalFunctionSubfield

section WeightedMonomial

open scoped NNReal

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} (u : Fin j → K') (w : Fin m → E)

lemma p_pow_pos (a : ℕ) : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos a

noncomputable def wMonomial {a : ℕ} (J : Fin m → Fin (p ^ a)) : E := ∏ l, w l ^ (J l : ℕ)

lemma norm_aeval_le_of_coeff_le (hw : ∀ i, ‖w i‖ ≤ 1) (P : MvPolynomial (Fin m) K') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ L, ‖((P.coeff L : K') : E)‖ ≤ C) : ‖aeval w P‖ ≤ C := by
  rw [aeval_eq_sum_coeff_mul_prod]
  refine norm_sum_le_of_forall_norm_le _ _ hC fun L _ => ?_
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (h L)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw l)

lemma prod_pow_eq_wMonomial_mul_pow (a : ℕ) (N : Fin m →₀ ℕ) :
    ∏ l, w l ^ N l = wMonomial w (fun l => (⟨N l % p ^ a, Nat.mod_lt _ (p_pow_pos a)⟩ : Fin (p ^ a))) *
      (∏ l, w l ^ (N l / p ^ a)) ^ (p ^ a) := by
  rw [wMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, ← pow_add]
  congr 1
  simp only
  rw [mul_comm, Nat.mod_add_div]

variable {u}

theorem exists_aeval_eq_sum_digitMonomial_wMonomial (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : ℕ) (P : MvPolynomial (Fin m) K') :
    ∃ c : (Fin a → Fin j → Fin p) × (Fin m → Fin (p ^ a)) → E,
      (∀ k, c k ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) ∧
      aeval w P = ∑ k, digitMonomial u k.1 * wMonomial w k.2 * c k ^ (p ^ a) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial N b =>
    obtain ⟨d, hdK, hd⟩ := exists_eq_sum_digitMonomial_mul_pow hu a (b : E) b.2
    set Nm : Fin m → Fin (p ^ a) := fun l => ⟨N l % p ^ a, Nat.mod_lt _ (p_pow_pos a)⟩
    set W := ∏ l, w l ^ (N l / p ^ a)
    have hW : W ∈ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w := Subfield.prod_mem _ fun l _ =>
      Subfield.pow_mem _ ((le_sup_right : _ ≤ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) (Subfield.subset_closure ⟨l, rfl⟩)) _
    refine ⟨fun k => if k.2 = Nm then d k.1 * W else 0, fun k => ?_, ?_⟩
    · dsimp only; split_ifs
      · exact mul_mem ((le_sup_left : K' ≤ Desingularization.LogResolution.DeckTransformations.adjoinVariables K' w) (hdK _)) hW
      · exact zero_mem _
    · rw [aeval_monomial_eq_mul_prod, prod_pow_eq_wMonomial_mul_pow w a, hd, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_eq_single Nm]
      · show _ = digitMonomial u D * wMonomial w Nm * (if Nm = Nm then d D * W else 0) ^ p ^ a
        rw [if_pos rfl, mul_pow]; ring
      · intro J _ hJ; simp [hJ, zero_pow (p_pow_pos a).ne']
      · simp
  | add P Q hP hQ =>
    obtain ⟨c, hc, hcP⟩ := hP
    obtain ⟨c', hc', hcQ⟩ := hQ
    refine ⟨c + c', fun k => add_mem (hc k) (hc' k), ?_⟩
    rw [map_add, hcP, hcQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.add_apply, add_pow_char_pow, mul_add]

end Desingularization.LogResolution.DeckTransformations.DigitMonomials

end WeightedMonomial

section DigitPolynomialSum

open scoped NNReal

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} (u : Fin j → K') (w : Fin m → E)

noncomputable def exponentFinsupp {a : ℕ} (J : Fin m → Fin (p ^ a)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (J l : ℕ)

lemma exponentFinsupp_apply {a : ℕ} (J : Fin m → Fin (p ^ a)) (l : Fin m) : exponentFinsupp J l = J l := rfl

lemma eq_and_eq_of_exponentFinsupp_add_smul_eq {a : ℕ} {J J0 : Fin m → Fin (p ^ a)} {L L0 : Fin m →₀ ℕ}
    (h : exponentFinsupp J + p ^ a • L = exponentFinsupp J0 + p ^ a • L0) : J = J0 ∧ L = L0 := by
  have hl : ∀ l, (J l : ℕ) + p ^ a * L l = J0 l + p ^ a * L0 l := fun l => by
    have := DFunLike.congr_fun h l
    simpa [exponentFinsupp_apply] using this
  have hJ : ∀ l, (J l : ℕ) = J0 l := fun l => by
    have := congrArg (· % p ^ a) (hl l)
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J l).2, Nat.mod_eq_of_lt (J0 l).2] using this
  refine ⟨funext fun l => Fin.ext (hJ l), Finsupp.ext fun l => ?_⟩
  have := hl l
  rw [hJ l] at this
  exact Nat.eq_of_mul_eq_mul_left (p_pow_pos a) (Nat.add_left_cancel this)

variable {a : ℕ}
abbrev DigitExponentIndex (j m p a : ℕ) := (Fin a → Fin j → Fin p) × (Fin m → Fin (p ^ a))

noncomputable def digitPolynomialSum (P : DigitExponentIndex j m p a → MvPolynomial (Fin m) K') : MvPolynomial (Fin m) K' :=
  ∑ k : DigitExponentIndex j m p a, ∑ L ∈ (P k).support,
    monomial (exponentFinsupp k.2 + p ^ a • L) (⟨digitMonomial u k.1, digitMonomial_mem u k.1⟩ * (P k).coeff L ^ (p ^ a))

lemma aeval_digitPolynomialSum (P : DigitExponentIndex j m p a → MvPolynomial (Fin m) K') :
    aeval w (digitPolynomialSum u P) = ∑ k : DigitExponentIndex j m p a, digitMonomial u k.1 * wMonomial w k.2 * (aeval w (P k)) ^ (p ^ a) := by
  rw [digitPolynomialSum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, aeval_eq_sum_coeff_mul_prod, sum_pow_char_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [aeval_monomial_eq_mul_prod]
  simp only [Subfield.coe_mul, SubmonoidClass.coe_pow, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, exponentFinsupp_apply, pow_add, Finset.prod_mul_distrib, wMonomial,
    mul_pow]
  rw [← Finset.prod_pow]
  simp only [← pow_mul, mul_comm (L _)]
  ring

lemma coeff_digitPolynomialSum (P : DigitExponentIndex j m p a → MvPolynomial (Fin m) K') (J0 : Fin m → Fin (p ^ a))
    (L0 : Fin m →₀ ℕ) :
    (((digitPolynomialSum u P).coeff (exponentFinsupp J0 + p ^ a • L0) : K') : E) =
      ∑ D, digitMonomial u D * (((P (D, J0)).coeff L0 : K') : E) ^ (p ^ a) := by
  classical
  have key : (digitPolynomialSum u P).coeff (exponentFinsupp J0 + p ^ a • L0) =
      ∑ D, (⟨digitMonomial u D, digitMonomial_mem u D⟩ * (P (D, J0)).coeff L0 ^ (p ^ a) : K') := by
    rw [digitPolynomialSum, coeff_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_eq_single J0]
    · rw [coeff_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_eq_single L0]
      · simp
      · intro L _ hL; rw [if_neg]; intro h; exact hL (eq_and_eq_of_exponentFinsupp_add_smul_eq h).2
      · intro hL; rw [if_pos rfl, notMem_support_iff.1 hL, zero_pow (p_pow_pos a).ne', mul_zero]
    · intro J _ hJ
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun L _ => ?_
      rw [coeff_monomial, if_neg]; intro h; exact hJ (eq_and_eq_of_exponentFinsupp_add_smul_eq h).1
    · simp
  rw [key]; push_cast; rfl

end Desingularization.LogResolution.DeckTransformations.DigitMonomials

end DigitPolynomialSum

section SeparablePowerSpanning

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials

variable {E : Type*} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p]

lemma exists_isSeparable_pow (R : Subfield E) (x : E) (hx : IsIntegral R x) : ∃ n, IsSeparable R (x ^ p ^ n) := by
  haveI : CharP R p := Subfield.charP R p
  haveI : ExpChar R p := ExpChar.prime (Fact.out)
  obtain ⟨g, hg, n, hgn⟩ := (minpoly.irreducible hx).hasSeparableContraction p
  refine ⟨n, ?_⟩
  have hroot : aeval (x ^ p ^ n) g = 0 := by rw [← expand_aeval, hgn, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd R _ hroot)

lemma isSeparable_pow_of_le (R : Subfield E) (x : E) {n a : ℕ} (hna : n ≤ a) (h : IsSeparable R (x ^ p ^ n)) :
    IsSeparable R (x ^ p ^ a) := by
  have h1 : x ^ p ^ n ∈ separableClosure R E := (mem_separableClosure_iff).2 h
  have h2 := pow_mem h1 (p ^ (a - n))
  rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hna] at h2
  exact (mem_separableClosure_iff).1 h2

lemma aeval_mem_of_le (R T : Subfield E) (hLe : R ≤ T) {θ : E} (hθ : θ ∈ T) (P : R[X]) :
    aeval θ P ∈ T := by
  rw [aeval_eq_sum_range]
  refine T.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact T.mul_mem (hLe (P.coeff i).2) (T.pow_mem hθ _)

theorem exists_spanning_family_pow_mem_of_isSeparable (R F : Subfield E) (hRF : R ≤ F) {s : ℕ} (θs : Fin s → E)
    (hspan : ∀ y ∈ F, y ∈ Submodule.span R (Set.range θs)) :
    ∃ (D : ℕ) (f : Fin D → E) (a : ℕ) (θ : E), (∀ r, f r ∈ F) ∧
      (∀ y ∈ F, ∃ c : Fin D → E, (∀ r, c r ∈ R) ∧ y = ∑ r, c r * f r) ∧ IsSeparable R θ ∧
      ∀ T : Subfield E, R ≤ T → θ ∈ T → ∀ r, f r ^ (p ^ a) ∈ T := by
  classical
  let Fm : Submodule R E :=
    { carrier := F, add_mem' := F.add_mem, zero_mem' := F.zero_mem,
      smul_mem' := fun c y hy => by rw [Algebra.smul_def]; exact F.mul_mem (hRF c.2) hy }
  have hle : Fm ≤ Submodule.span R (Set.range θs) := fun y hy => hspan y hy
  haveI : FiniteDimensional R (Submodule.span R (Set.range θs)) :=
    FiniteDimensional.span_of_finite R (Set.finite_range θs)
  haveI : FiniteDimensional R Fm := Submodule.finiteDimensional_of_le hle
  let b := Module.finBasis R Fm
  let f : Fin (Module.finrank R Fm) → E := fun r => (b r : E)
  have hfF : ∀ r, f r ∈ F := fun r => (b r).2
  have hspanf : ∀ y ∈ F, ∃ c : Fin (Module.finrank R Fm) → E, (∀ r, c r ∈ R) ∧ y = ∑ r, c r * f r := by
    intro y hy
    refine ⟨fun r => (b.repr ⟨y, hy⟩ r : E), fun r => (b.repr ⟨y, hy⟩ r).2, ?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
    rw [Submodule.coe_sum] at hsum
    refine Eq.trans hsum.symm (Finset.sum_congr rfl fun r _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def]; rfl
  let Fsa : Subalgebra R E := { F.toSubring with algebraMap_mem' := fun c => hRF c.2 }
  have hFG : (Subalgebra.toSubmodule Fsa).FG := by
    have heq : Subalgebra.toSubmodule Fsa = Fm := rfl
    rw [heq]; exact Module.Finite.iff_fg.1 inferInstance
  have hint : ∀ r, IsIntegral R (f r) := fun r => IsIntegral.of_mem_of_fg Fsa hFG _ (hfF r)
  choose n hn using fun r => exists_isSeparable_pow (p := p) R (f r) (hint r)
  let a := Finset.univ.sup n
  have hsep : ∀ r, IsSeparable R (f r ^ p ^ a) := fun r =>
    isSeparable_pow_of_le R (f r) (Finset.le_sup (f := n) (Finset.mem_univ r)) (hn r)
  let L := IntermediateField.adjoin R (Set.range fun r => f r ^ p ^ a)
  haveI : FiniteDimensional R L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨r, rfl⟩; exact (hsep r).isIntegral)
  haveI : Algebra.IsSeparable R L := (IntermediateField.isSeparable_adjoin_iff_isSeparable R E).2 (by
    rintro _ ⟨r, rfl⟩; exact hsep r)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R L
  refine ⟨_, f, a, (α : E), hfF, hspanf, ?_, ?_⟩
  · have h1 := Algebra.IsSeparable.isSeparable R α
    unfold IsSeparable at h1 ⊢
    rwa [← minpoly.algHom_eq L.val Subtype.val_injective α] at h1
  · intro T hLe hθT r
    have hmem : (⟨f r ^ p ^ a, IntermediateField.subset_adjoin R _ ⟨r, rfl⟩⟩ : L) ∈
        IntermediateField.adjoin R ({α} : Set L) := by
      rw [hα]; trivial
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff R _).1 hmem
    have hv := congrArg L.val hPQ
    rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hv
    simp only [IntermediateField.val_mk] at hv
    rw [hv]
    exact T.div_mem (aeval_mem_of_le R T hLe hθT P) (aeval_mem_of_le R T hLe hθT Q)

end Desingularization.LogResolution.DeckTransformations.DigitMonomials

end SeparablePowerSpanning

end SeparablePowerSpanning

namespace Desingularization.LogResolution.DeckTransformations.DigitMonomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma norm_digitMonomial_le_one (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : ℕ} (D : Fin a → Fin j → Fin p) :
    ‖digitMonomial u D‖ ≤ 1 := by
  rw [digitMonomial, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
  rw [norm_pow, reducedMonomial, norm_prod]
  refine pow_le_one₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_isOrthonormalPBasis hu i)

lemma norm_wMonomial_le_one (hw : ∀ i, ‖w i‖ ≤ 1) {a : ℕ} (J : Fin m → Fin (p ^ a)) : ‖wMonomial w J‖ ≤ 1 := by
  rw [wMonomial, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hw i)

end Desingularization.LogResolution.DeckTransformations.DigitMonomials
