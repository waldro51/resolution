module

public import Desingularization.LogResolution.IsometricExtensions.NewtonIteration
public import Mathlib.Algebra.BigOperators.Field
public import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs

@[expose] public section

section GaussPointOrthonormalPBasis

section RationalFunctionValues

open MvPolynomial

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ}

noncomputable def finsuppOfFin {p : ℕ} (I : Fin j → Fin p) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma finsuppOfFin_apply {p : ℕ} (I : Fin j → Fin p) (m : Fin j) : finsuppOfFin I m = I m := rfl

lemma norm_prod_pow_eq_pow_degree (hx : ∀ m, ‖x m‖ = l) (K : Fin j →₀ ℕ) :
    ‖K.prod fun m e => x m ^ e‖ = l ^ K.degree := by
  rw [Finsupp.prod, norm_prod, Finsupp.degree]
  simp_rw [norm_pow, hx]
  exact Finset.prod_pow_eq_pow_sum _ _ _

lemma aeval_eq_sum_support (P : MvPolynomial (Fin j) Om) :
    aeval x P = ∑ K ∈ P.support, ((P.coeff K : Om) : H) * K.prod fun m e => x m ^ e := by
  rw [aeval_def, eval₂_eq]; rfl

lemma exists_norm_aeval_le_norm_coeff_mul_pow (hx : ∀ m, ‖x m‖ = l) (P : MvPolynomial (Fin j) Om) (hP : P ≠ 0) :
    ∃ K ∈ P.support, ‖aeval x P‖ ≤ ‖((P.coeff K : Om) : H)‖ * l ^ K.degree := by
  rw [aeval_eq_sum_support]
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hP
  obtain ⟨K, hK, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun K => ((P.coeff K : Om) : H) * K.prod fun m e => x m ^ e)
  exact ⟨K, hK, by rw [norm_mul, norm_prod_pow_eq_pow_degree hx] at h; exact h⟩

lemma norm_coeff_mul_pow_le_norm_aeval (hg : IsGaussPoint Om l x) (P : MvPolynomial (Fin j) Om) (I : Fin j →₀ ℕ) :
    ‖((P.coeff I : Om) : H)‖ * l ^ I.degree ≤ ‖aeval x P‖ := by
  have h := hg.2 (P.map Om.subtype) (fun I => by rw [coeff_map]; exact (P.coeff I).2) I
  rw [coeff_map, eval_map] at h; exact h

variable {p : ℕ} [Fact p.Prime] [CharP Om p]

lemma dvd_of_coeff_pow_ne_zero (G : MvPolynomial (Fin j) Om) {K : Fin j →₀ ℕ} (h : (G ^ p).coeff K ≠ 0)
    (m : Fin j) : p ∣ K m := by
  classical
  conv at h => lhs; rw [G.as_sum, sum_pow_char, coeff_sum]
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [monomial_pow, coeff_monomial] at hd
  split_ifs at hd with h'
  · rw [← h']; simp
  · exact absurd rfl hd

lemma mod_eq_of_coeff_monomial_mul_pow_ne_zero (I : Fin j → Fin p) (c : Om) (G : MvPolynomial (Fin j) Om) {K : Fin j →₀ ℕ}
    (h : (monomial (finsuppOfFin I) c * G ^ p).coeff K ≠ 0) (m : Fin j) : K m % p = I m := by
  classical
  rw [coeff_monomial_mul'] at h
  split_ifs at h with hle
  · have h1 := dvd_of_coeff_pow_ne_zero G (right_ne_zero_of_mul h) m
    rw [Finsupp.tsub_apply, finsuppOfFin_apply] at h1
    have h2 : (I m : ℕ) ≤ K m := by have := hle m; rwa [finsuppOfFin_apply] at this
    have h3 : (I m : ℕ) < p := (I m).2
    obtain ⟨t, ht⟩ := h1
    have : K m = I m + p * t := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · exact absurd rfl h

theorem norm_term_le_norm_sum_aeval_monomial_mul_pow (hg : IsGaussPoint Om l x) (c : (Fin j → Fin p) → Om)
    (G : (Fin j → Fin p) → MvPolynomial (Fin j) Om) (J : Fin j → Fin p) :
    ‖(c J : H)‖ * l ^ (finsuppOfFin J).degree * ‖aeval x (G J)‖ ^ p ≤
      ‖∑ I, aeval x (monomial (finsuppOfFin I) (c I) * G I ^ p)‖ := by
  classical
  set F : (Fin j → Fin p) → MvPolynomial (Fin j) Om := fun I => monomial (finsuppOfFin I) (c I) * G I ^ p
  have hFJ : ‖aeval x (F J)‖ = ‖(c J : H)‖ * l ^ (finsuppOfFin J).degree * ‖aeval x (G J)‖ ^ p := by
    simp only [F, map_mul, map_pow, aeval_monomial, norm_mul, norm_pow]
    rw [norm_prod_pow_eq_pow_degree hg.1]; rfl
  rw [← hFJ]
  by_cases h0 : F J = 0
  · rw [h0, map_zero, norm_zero]; exact norm_nonneg _
  obtain ⟨K, hK, hle⟩ := exists_norm_aeval_le_norm_coeff_mul_pow hg.1 (F J) h0
  have hsum : ∑ I, aeval x (F I) = aeval x (∑ I, F I) := by rw [map_sum]
  rw [hsum]
  refine hle.trans ?_
  have hc : (∑ I, F I).coeff K = (F J).coeff K := by
    rw [coeff_sum, Finset.sum_eq_single J]
    · intro I _ hIndexNe
      by_contra hne
      have hJK := mod_eq_of_coeff_monomial_mul_pow_ne_zero J (c J) (G J) (mem_support_iff.1 hK)
      have hIK := mod_eq_of_coeff_monomial_mul_pow_ne_zero I (c I) (G I) hne
      exact hIndexNe (funext fun m => Fin.ext (by rw [← hIK m, hJK m]))
    · intro h; exact absurd (Finset.mem_univ J) h
  have := norm_coeff_mul_pow_le_norm_aeval hg (∑ I, F I) K
  rwa [hc] at this
end

section
variable {H : Type u} [NormedField H] (Om : Subfield H) {j : ℕ} (x : Fin j → H)

def ratFuncValueSubfield : Subfield H where
  carrier := {y | ∃ P Q : MvPolynomial (Fin j) Om, aeval x Q ≠ 0 ∧ y = aeval x P / aeval x Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by
      rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by
      rw [div_add_div _ _ hQ hQ']; simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : aeval x P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

lemma sup_closure_range_le_ratFuncValueSubfield : Om ⊔ Subfield.closure (Set.range x) ≤ ratFuncValueSubfield Om x := by
  refine sup_le (fun c hc => ⟨C ⟨c, hc⟩, 1, by simp, by simp; rfl⟩) ((Subfield.closure_le).2 ?_)
  rintro _ ⟨m, rfl⟩
  exact ⟨X m, 1, by simp, by simp⟩

lemma exists_eq_aeval_div_aeval_of_mem {y : H} (hy : y ∈ Om ⊔ Subfield.closure (Set.range x)) :
    ∃ P Q : MvPolynomial (Fin j) Om, aeval x Q ≠ 0 ∧ y = aeval x P / aeval x Q := sup_closure_range_le_ratFuncValueSubfield Om x hy

lemma aeval_mem_sup_closure_range (P : MvPolynomial (Fin j) Om) :
    aeval x P ∈ Om ⊔ Subfield.closure (Set.range x) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact le_sup_left (a := Om) (by simp only [aeval_C]; exact c.2)
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P m hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (le_sup_right (a := Om) (Subfield.subset_closure ⟨m, rfl⟩))
end

section
variable {H : Type u} [NormedField H] {Om : Subfield H} {j : ℕ} {p : ℕ} [Fact p.Prime] [CharP Om p]

lemma exists_eq_sum_monomial_mul_pow (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (N : MvPolynomial (Fin j) Om) :
    ∃ G : (Fin j → Fin p) → MvPolynomial (Fin j) Om, N = ∑ I, monomial (finsuppOfFin I) 1 * G I ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  induction N using MvPolynomial.induction_on' with
  | monomial K c =>
    obtain ⟨d, hd⟩ := hperf c
    let I : Fin j → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.pos⟩
    let K' : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p
    refine ⟨Pi.single I (monomial K' d), ?_⟩
    rw [Finset.sum_eq_single I (fun I' _ h => by
        rw [Pi.single_eq_of_ne h, zero_pow hp.ne_zero, mul_zero]) (by simp)]
    have hK : finsuppOfFin I + p • K' = K := by
      ext m
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, finsuppOfFin_apply]
      show K m % p + p * (K m / p) = K m
      exact Nat.mod_add_div (K m) p
    rw [Pi.single_eq_same, monomial_pow, monomial_mul, one_mul, hd, hK]
  | add P Q hP hQ =>
    obtain ⟨G, hG⟩ := hP
    obtain ⟨G', hG'⟩ := hQ
    refine ⟨G + G', ?_⟩
    rw [hG, hG', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Pi.add_apply, add_pow_char, mul_add]
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end RationalFunctionValues

section PowerSumNormBound

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ} {p : ℕ} [Fact p.Prime] [CharP H p] [CharP Om p] {lam : H}

lemma prod_pow_finsuppOfFin_eq (hlam : lam ≠ 0) (I : Fin j → Fin p) :
    (finsuppOfFin I).prod (fun m e => x m ^ e) = (∏ m, (x m / lam) ^ (I m : ℕ)) * ∏ m, lam ^ (I m : ℕ) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [finsuppOfFin_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hlam)]

lemma degree_finsuppOfFin (I : Fin j → Fin p) : (finsuppOfFin I).degree = ∑ m, (I m : ℕ) := by
  rw [Finsupp.degree_eq_sum]; rfl

theorem exists_sum_mul_pow_of_mem_sup (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (hlamO : lam ∈ Om) (hlam : lam ≠ 0) {y : H}
    (hy : y ∈ Om ⊔ Subfield.closure (Set.range x)) :
    ∃ a : (Fin j → Fin p) → H, (∀ I, a I ∈ Om ⊔ Subfield.closure (Set.range x)) ∧
      y = ∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval_of_mem Om x hy
  obtain ⟨G, hG⟩ := exists_eq_sum_monomial_mul_pow hperf (P * Q ^ (p - 1))
  have hmu : ∀ I : Fin j → Fin p, ∃ d : Om, d ^ p = ∏ m, (⟨lam, hlamO⟩ : Om) ^ (I m : ℕ) :=
    fun I => hperf _
  choose μ hμ using hmu
  refine ⟨fun I => (μ I : H) * aeval x (G I) / aeval x Q, fun I => ?_, ?_⟩
  · refine div_mem (mul_mem (le_sup_left (a := Om) (μ I).2) (aeval_mem_sup_closure_range Om x _)) (aeval_mem_sup_closure_range Om x _)
  · have h1 : aeval x P / aeval x Q = aeval x (P * Q ^ (p - 1)) / aeval x Q ^ p := by
      have : aeval x Q ^ p = aeval x Q * aeval x Q ^ (p - 1) := by
        rw [← pow_succ']; congr 1; exact (Nat.sub_add_cancel hp.one_le).symm
      rw [map_mul, map_pow, this]
      field_simp
    rw [h1, hG, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hμ' : (μ I : H) ^ p = ∏ m, lam ^ (I m : ℕ) := by
      have := congrArg (fun c : Om => (c : H)) (hμ I); simpa using this
    rw [map_mul, map_pow, aeval_monomial, map_one, one_mul, prod_pow_finsuppOfFin_eq hlam, div_pow, mul_pow,
      hμ']
    field_simp

theorem norm_pow_le_norm_sum_of_mem_sup (hg : IsGaussPoint Om l x) (hl : 0 < l) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (a : (Fin j → Fin p) → H) (ha : ∀ I, a I ∈ Om ⊔ Subfield.closure (Set.range x))
    (J : Fin j → Fin p) : ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p‖ := by
  classical
  have hlam : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlaml; linarith
  have hrep := fun I => exists_eq_aeval_div_aeval_of_mem Om x (ha I)
  choose P Q hQ hPQ using hrep
  set D := ∏ I, aeval x (Q I) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun I _ => hQ I
  set R : (Fin j → Fin p) → MvPolynomial (Fin j) Om :=
    fun I => P I * ∏ I' ∈ Finset.univ.erase I, Q I' with hR
  have haR : ∀ I, aeval x (R I) = a I * D := fun I => by
    rw [hR, map_mul, map_prod, hPQ I, hD, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    field_simp [hQ I]
  let c : (Fin j → Fin p) → Om := fun I => (∏ m, (⟨lam, hlamO⟩ : Om) ^ (I m : ℕ))⁻¹
  have hc : ∀ I, (c I : H) = (∏ m, lam ^ (I m : ℕ))⁻¹ := fun I => by simp [c]
  have hsum : ∑ I, aeval x (monomial (finsuppOfFin I) (c I) * R I ^ p) =
      (∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p) * D ^ p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, aeval_monomial, haR, prod_pow_finsuppOfFin_eq hlam]
    show (c I : H) * _ * _ = _
    rw [hc]
    have : (∏ m, lam ^ (I m : ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ hlam
    field_simp
    ring
  have h := norm_term_le_norm_sum_aeval_monomial_mul_pow hg c R J
  rw [hsum, norm_mul, norm_pow (D), haR, norm_mul, mul_pow] at h
  have hcn : ‖(c J : H)‖ * l ^ (finsuppOfFin J).degree = 1 := by
    rw [hc, norm_inv, norm_prod, degree_finsuppOfFin, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [norm_pow, hlaml]
    rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ hl.ne')]
  rw [hcn, one_mul] at h
  have hDp : 0 < ‖D‖ ^ p := pow_pos (norm_pos_iff.2 hD0) _
  exact le_of_mul_le_mul_right h hDp
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ} {p : ℕ} [Fact p.Prime] [CharP H p] [CharP Om p] {lam : H}

lemma norm_prod_div_pow_eq_one (hx : ∀ m, ‖x m‖ = l) (hl : 0 < l) (hlaml : ‖lam‖ = l) (I : Fin j → Fin p) :
    ‖∏ m, (x m / lam) ^ (I m : ℕ)‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun m _ => ?_
  rw [norm_pow, norm_div, hx, hlaml, div_self hl.ne', one_pow]

lemma sum_mul_sub_pow (u : (Fin j → Fin p) → H) (a b : (Fin j → Fin p) → H) :
    ∑ I, u I * (a I - b I) ^ p = ∑ I, u I * a I ^ p - ∑ I, u I * b I ^ p := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun I _ => by rw [sub_pow_char, mul_sub]

theorem norm_pow_le_norm_sum_of_mem_closure (hg : IsGaussPoint Om l x) (hl : 0 < l) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    (a : (Fin j → Fin p) → H) (ha : ∀ I, a I ∈ H₀) (J : Fin j → Fin p) :
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  set u : (Fin j → Fin p) → H := fun I => ∏ m, (x m / lam) ^ (I m : ℕ) with hu
  set S := ∑ I, u I * a I ^ p with hS
  have key : ∀ δ : ℝ, 0 < δ → ‖a J‖ ^ p ≤ max ‖S‖ (δ ^ p) := by
    intro δ hδ
    have hb : ∀ I, ∃ b ∈ (Om ⊔ Subfield.closure (Set.range x) : Subfield H), dist (a I) b < δ :=
      fun I => Metric.mem_closure_iff.1 (by rw [← hH₀]; exact ha I) δ hδ
    choose b hbM hbd using hb
    have h1 := norm_pow_le_norm_sum_of_mem_sup hg hl hlamO hlaml b hbM J
    have h2 : ∑ I, u I * b I ^ p = S - ∑ I, u I * (a I - b I) ^ p := by
      rw [sum_mul_sub_pow, hS]; ring
    have h3 : ‖∑ I, u I * (a I - b I) ^ p‖ ≤ δ ^ p := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hδ.le _) fun I _ => ?_
      rw [norm_mul, hu, norm_prod_div_pow_eq_one hg.1 hl hlaml, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact (hbd I).le) _
    have h4 : ‖b J‖ ^ p ≤ max ‖S‖ (δ ^ p) := by
      refine h1.trans ?_
      show ‖∑ I, u I * b I ^ p‖ ≤ _
      rw [h2]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
      rw [norm_neg]; exact h3
    have h5 : ‖a J‖ ≤ max ‖b J‖ δ := by
      have : a J = b J + (a J - b J) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
      rw [← dist_eq_norm]; exact (hbd J).le
    calc ‖a J‖ ^ p ≤ (max ‖b J‖ δ) ^ p := pow_le_pow_left₀ (norm_nonneg _) h5 _
      _ = max (‖b J‖ ^ p) (δ ^ p) := by
          rcases le_total ‖b J‖ δ with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hδ.le h _)]
      _ ≤ max ‖S‖ (δ ^ p) := max_le h4 (le_max_right _ _)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖a J‖ := by
    by_contra h0; push Not at h0
    have : ‖a J‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, zero_pow hp.ne_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg _))
  have h := key (‖a J‖ / 2) (by positivity)
  have hlt2 : (‖a J‖ / 2) ^ p < ‖a J‖ ^ p :=
    pow_lt_pow_left₀ (by linarith) (by positivity) hp.ne_zero
  rcases le_total ‖S‖ ((‖a J‖ / 2) ^ p) with h' | h'
  · rw [max_eq_right h'] at h; linarith
  · rw [max_eq_left h'] at h; linarith

theorem exists_sum_mul_pow_of_mem_closure [CompleteSpace H] (hg : IsGaussPoint Om l x) (hl : 0 < l)
    (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    {y : H} (hy : y ∈ H₀) :
    ∃ a : (Fin j → Fin p) → H, (∀ I, a I ∈ H₀) ∧ y = ∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  have hlam : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlaml; linarith
  set M : Subfield H := Om ⊔ Subfield.closure (Set.range x) with hM
  rw [← SetLike.mem_coe, hH₀] at hy
  obtain ⟨s, hsM, hsy⟩ := mem_closure_iff_seq_limit.1 hy
  have hdec := fun n => exists_sum_mul_pow_of_mem_sup (x := x) hperf hlamO hlam (hsM n)
  choose a haM has using hdec
  set u : (Fin j → Fin p) → H := fun I => ∏ m, (x m / lam) ^ (I m : ℕ) with hu
  have hcs : ∀ I, CauchySeq fun n => a n I := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.1 hsy.cauchySeq) (ε ^ p) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := norm_pow_le_norm_sum_of_mem_sup hg hl hlamO hlaml (fun I => a n I - a N I)
      (fun I => sub_mem (haM n I) (haM N I)) I
    rw [sum_mul_sub_pow, ← has, ← has] at h1
    have h2 := hN n hn
    rw [dist_eq_norm] at h2 ⊢
    exact lt_of_pow_lt_pow_left₀ p hε.le (h1.trans_lt h2)
  have hlim := fun I => cauchySeq_tendsto_of_complete (hcs I)
  choose A hA using hlim
  refine ⟨A, fun I => ?_, ?_⟩
  · rw [← SetLike.mem_coe, hH₀]
    exact mem_closure_of_tendsto (hA I) (Filter.Eventually.of_forall fun n => haM n I)
  · have ht : Filter.Tendsto (fun n => ∑ I, u I * a n I ^ p) Filter.atTop
        (nhds (∑ I, u I * A I ^ p)) :=
      tendsto_finsetSum _ fun I _ => ((hA I).pow p).const_mul (u I)
    have : (fun n => ∑ I, u I * a n I ^ p) = s := funext fun n => (has n).symm
    rw [this] at ht
    exact tendsto_nhds_unique hsy ht
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end PowerSumNormBound

section GaussPointOrthonormalPBasis

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {σ : Type} {R : Type u} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma vanishesBelowDegree_mul_pow {d : ℕ} {f : MvPowerSeries σ R} (hf : VanishesBelowDegree d f) : ∀ k : ℕ, VanishesBelowDegree (d * k) (f ^ k)
  | 0 => by simpa using vanishesBelowDegree_zero_left (1 : MvPowerSeries σ R)
  | k + 1 => by rw [pow_succ, Nat.mul_succ]; exact (vanishesBelowDegree_mul_pow hf k).mul hf

lemma eq_C_constantCoeff_of_forall_exists_pow_eq (f : MvPowerSeries σ R) (hf : ∀ N, ∃ g, g ^ (p ^ N) = f) :
    f = C (constantCoeff f) := by
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (algebraMap R (MvPowerSeries σ R)).injective p
  have hp := (Fact.out : p.Prime)
  refine eq_of_forall_vanishesBelowDegree_sub fun n => ?_
  obtain ⟨g, hg⟩ := hf n
  set h := g - C (constantCoeff g) with hh
  have h1 : VanishesBelowDegree 1 h := vanishesBelowDegree_one_iff.2 (by simp [hh])
  have hfg : f = C (constantCoeff g) ^ (p ^ n) + h ^ (p ^ n) := by
    rw [← add_pow_char_pow, hh, add_sub_cancel, hg]
  have hc : (C (constantCoeff f) : MvPowerSeries σ R) = C (constantCoeff g) ^ (p ^ n) := by
    rw [← hg, map_pow, map_pow]
  rw [hc, hfg, add_sub_cancel_left]
  have := vanishesBelowDegree_mul_pow h1 (p ^ n)
  rw [one_mul] at this
  exact this.mono (Nat.lt_pow_self hp.one_lt).le
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ} {p : ℕ} [Fact p.Prime] [CharP H p] [CharP Om p] {lam : H}

theorem isOrthonormalPBasis_div_of_isGaussPoint [CompleteSpace H] (hg : IsGaussPoint Om l x) (hl : 0 < l)
    (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    (hu : ∀ m, x m / lam ∈ H₀) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun m => (⟨x m / lam, hu m⟩ : H₀)) := by
  refine ⟨fun y => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨a, ha, hy⟩ := exists_sum_mul_pow_of_mem_closure hg hl hperf hlamO hlaml H₀ hH₀ y.2
    refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext ?_⟩
    rw [hy]; push_cast; rfl
  · have h := norm_pow_le_norm_sum_of_mem_closure hg hl hlamO hlaml H₀ hH₀ (fun I => (a I : H)) (fun I => (a I).2) J
    refine h.trans (le_of_eq ?_)
    show _ = ‖((∑ I, (∏ m, (⟨x m / lam, hu m⟩ : H₀) ^ (I m : ℕ)) * a I ^ p : H₀) : H)‖
    congr 1; push_cast; rfl
  · show ‖x m / lam‖ ≤ 1
    rw [norm_div, hg.1 m, hlaml, div_self hl.ne']
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end GaussPointOrthonormalPBasis

end GaussPointOrthonormalPBasis

section InverseScaledSubstitution

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {j : ℕ}

lemma monomialSubst_C_mul (c : H) (Ξ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (K : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => C c * Ξ m) K = C (c ^ K.degree) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Ξ K := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree]
  rfl

variable (H₀ : Subfield H) (T₀ : H₀ →+* MvPowerSeries (Fin j) H₀) (lam : H)
  (Ξ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H)

lemma hasSubst_C_inv_mul (hΞ : ∀ m, constantCoeff (Ξ m) = 0) : HasSubst (fun m => C lam⁻¹ * Ξ m) :=
  hasSubst_of_constantCoeff_zero fun m => by simp [hΞ m]

noncomputable def substInvScaledComp (hΞ : ∀ m, constantCoeff (Ξ m) = 0) : H₀ →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H :=
  ((MvPowerSeries.substAlgHom (hasSubst_C_inv_mul lam Ξ hΞ)).toRingHom).comp ((MvPowerSeries.map H₀.subtype).comp T₀)

lemma substInvScaledComp_apply (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (y : H₀) :
    substInvScaledComp H₀ T₀ lam Ξ hΞ y = subst (fun m => C lam⁻¹ * Ξ m) (MvPowerSeries.map H₀.subtype (T₀ y)) := by
  rw [substInvScaledComp, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]

lemma coeff_substInvScaledComp (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (y : H₀) (J : Fin j →₀ ℕ) :
    coeff J (substInvScaledComp H₀ T₀ lam Ξ hΞ y) = ∑ K ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset,
      ((coeff K (T₀ y) : H₀) : H) * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => C lam⁻¹ * Ξ m) K) := by
  have h0 : ∀ m, constantCoeff ((fun m => C lam⁻¹ * Ξ m) m) = 0 := fun m => by simp [hΞ m]
  rw [substInvScaledComp_apply, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine tsum_eq_sum fun K hK => ?_
  rw [Set.Finite.mem_toFinset] at hK
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 K J (lt_of_not_ge hK), mul_zero]

lemma constantCoeff_substInvScaledComp (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (y : H₀) : constantCoeff (substInvScaledComp H₀ T₀ lam Ξ hΞ y) = ((constantCoeff (T₀ y) : H₀) : H) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_substInvScaledComp]
  rw [Finset.sum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
  · intro K hK hK0
    rw [Set.Finite.mem_toFinset] at hK
    have hK' : K.degree ≤ (0 : Fin j →₀ ℕ).degree := hK
    rw [map_zero, nonpos_iff_eq_zero, Finsupp.degree_eq_zero_iff] at hK'
    exact absurd hK' hK0
  · intro h
    exact absurd (by simp : (0 : Fin j →₀ ℕ) ∈ _) h

lemma norm_coeff_substInvScaledComp_mul_pow_le (hΞ : ∀ m, constantCoeff (Ξ m) = 0) (hT : ∀ y I, ‖coeff I (T₀ y)‖ ≤ ‖y‖) (hΞi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Ξ m)) {l ν : ℝ}
    (hlam : ‖lam‖ = l) (hl : 0 < l) (hν : 0 < ν) (hνl : ν ≤ l) (hν1 : ν ≤ 1) (y : H₀)
    (J : Fin j →₀ ℕ) : ‖coeff J (substInvScaledComp H₀ T₀ lam Ξ hΞ y)‖ * ν ^ J.degree ≤ ‖y‖ := by
  rw [coeff_substInvScaledComp]
  have hνJ : 0 < ν ^ J.degree := pow_pos hν _
  rw [← le_div_iff₀ hνJ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K hK => ?_
  rw [Set.Finite.mem_toFinset] at hK
  have hKJ : K.degree ≤ J.degree := hK
  rw [monomialSubst_C_mul, coeff_C_mul, norm_mul, norm_mul, norm_pow, norm_inv, hlam]
  have h1 : ‖((coeff K (T₀ y) : H₀) : H)‖ ≤ ‖y‖ := hT y K
  have h2 : ‖coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Ξ K)‖ ≤ 1 := hasIntegralCoeffs_monomialSubst hΞi K J
  have h3 : ν ^ J.degree ≤ l ^ K.degree :=
    (pow_le_pow_of_le_one hν.le hν1 hKJ).trans (pow_le_pow_left₀ hν.le hνl _)
  rw [le_div_iff₀ hνJ]
  calc ‖((coeff K (T₀ y) : H₀) : H)‖ * ((l⁻¹) ^ K.degree * ‖coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Ξ K)‖) * ν ^ J.degree
      ≤ ‖y‖ * ((l⁻¹) ^ K.degree * 1) * l ^ K.degree := by gcongr
    _ = ‖y‖ := by rw [mul_one, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_pos hl _).ne', mul_one]
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end InverseScaledSubstitution

section CoefficientsInSubring

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

section
variable {H : Type u} [NormedField H] {j : ℕ}

lemma tsum_mem_of_isClosed {ι : Type*} (K : Subfield H) (hK : IsClosed (K : Set H)) (t : ι → H)
    (ht : ∀ i, t i ∈ K) : ∑' i, t i ∈ K := by
  classical
  by_cases hs : Summable t
  · refine hK.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => ?_)
    exact sum_mem fun i _ => ht i
  · rw [tsum_eq_zero_of_not_summable hs]
    exact zero_mem K

def CoeffsMem (K : Subfield H) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : Prop := ∀ I, coeff I f ∈ K

lemma coeffsMem_iff_mem_range_map (K : Subfield H) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    CoeffsMem K f ↔ f ∈ (MvPowerSeries.map K.subtype : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H).range := by
  constructor
  · intro h
    exact ⟨fun I => ⟨coeff I f, h I⟩, by ext I; rfl⟩
  · rintro ⟨g, rfl⟩ I
    rw [coeff_map]
    exact (coeff I g).2

lemma coeffsMem_mul {K : Subfield H} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f * g) := by
  rw [coeffsMem_iff_mem_range_map] at *
  exact mul_mem hf hg

lemma coeffsMem_add {K : Subfield H} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f + g) := by
  rw [coeffsMem_iff_mem_range_map] at *
  exact add_mem hf hg

lemma coeffsMem_sub {K : Subfield H} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f - g) := by
  rw [coeffsMem_iff_mem_range_map] at *
  exact sub_mem hf hg

lemma coeffsMem_C {K : Subfield H} {c : H} (hc : c ∈ K) : CoeffsMem K (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  intro I
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem K

lemma coeffsMem_X (K : Subfield H) (m : Fin j) : CoeffsMem K (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs
  · exact one_mem K
  · exact zero_mem K

lemma coeffsMem_monomialSubst {K : Subfield H} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hτ : ∀ m, CoeffsMem K (τ m)) (I : Fin j →₀ ℕ) :
    CoeffsMem K (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  simp only [coeffsMem_iff_mem_range_map] at *
  exact prod_mem fun m _ => pow_mem (hτ m) _

lemma evalTsum_mem (K : Subfield H) (hK : IsClosed (K : Set H)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f)
    {a : Fin j → H} (ha : ∀ m, a m ∈ K) : Desingularization.NonarchimedeanAnalysis.evalTsum a f ∈ K := by
  refine tsum_mem_of_isClosed K hK _ fun I => mul_mem (hf I) ?_
  exact prod_mem fun m _ => pow_mem (ha m) _

lemma coeffsMem_comp (K : Subfield H) (hK : IsClosed (K : Set H)) {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H}
    (hτ : ∀ m, CoeffsMem K (τ m)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : CoeffsMem K f) : CoeffsMem K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := fun J => by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  exact tsum_mem_of_isClosed K hK _ fun I => mul_mem (hf I) (coeffsMem_monomialSubst hτ I J)

lemma coeffsMem_translateSubst {K : Subfield H} {a : Fin j → H} (ha : ∀ m, a m ∈ K) (m : Fin j) :
    CoeffsMem K (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a m) := coeffsMem_add (coeffsMem_C (ha m)) (coeffsMem_X K m)

lemma constantCoeff_monomialSubst_translateSubst (a : Fin j → H) (I : Fin j →₀ ℕ) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) I) = I.prod fun m e => a m ^ e := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, map_add, constantCoeff_C,
    constantCoeff_X, add_zero]

lemma constantCoeff_comp_translateSubst (a : Fin j → H) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.evalTsum]
  congr 1
  funext I
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_monomialSubst_translateSubst]

lemma jacobianAtOrigin_sub_C [Fintype (Fin j)] (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (c : Fin j → H) :
    jacobianAtOrigin (fun m => f m - C (c m)) = jacobianAtOrigin f := by
  classical
  unfold jacobianAtOrigin
  congr 1
  ext a b
  simp only [Matrix.of_apply, map_sub, coeff_C]
  rw [if_neg (fun h => by simpa using (Finsupp.single_eq_zero.1 h)), sub_zero]

lemma comp_C_add [IsUltrametricDist H] {Z : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (h0 : ∀ m, constantCoeff (Z m) = 0) (c : H) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp Z (C c + g) = C c + Desingularization.NonarchimedeanAnalysis.Polydisc.comp Z g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, subst_add (hasSubst_of_constantCoeff_zero h0), subst_C]
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {j : ℕ}

def IsBoundedAtRadius (ν : ℝ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : Prop := ∃ C : ℝ, ∀ I, ‖coeff I f‖ * ν ^ I.degree ≤ C

lemma IsBoundedAtRadius.add {ν : ℝ} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : IsBoundedAtRadius ν f) (hg : IsBoundedAtRadius ν g) (hν : 0 ≤ ν) :
    IsBoundedAtRadius ν (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun I => ?_⟩
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * ν ^ I.degree ≤ (‖coeff I f‖ + ‖coeff I g‖) * ν ^ I.degree :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hν _)
    _ ≤ C + D := by rw [add_mul]; exact add_le_add (hC I) (hD I)

lemma IsBoundedAtRadius.mul {ν : ℝ} {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : IsBoundedAtRadius ν f) (hg : IsBoundedAtRadius ν g) (hν : 0 < ν) :
    IsBoundedAtRadius ν (f * g) := by
  classical
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  refine ⟨C * D, fun I => ?_⟩
  have hνI : 0 < ν ^ I.degree := pow_pos hν _
  rw [coeff_mul, ← le_div_iff₀ hνI]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  have hx' : x.1 + x.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : x.1.degree + x.2.degree = I.degree := by rw [← map_add, hx']
  rw [norm_mul, le_div_iff₀ hνI, ← hdeg, pow_add]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ * (ν ^ x.1.degree * ν ^ x.2.degree)
      = (‖coeff x.1 f‖ * ν ^ x.1.degree) * (‖coeff x.2 g‖ * ν ^ x.2.degree) := by ring
    _ ≤ C * D := mul_le_mul (hC _) (hD _) (by positivity) hC0

lemma isBoundedAtRadius_C (ν : ℝ) (c : H) : IsBoundedAtRadius ν (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  refine ⟨‖c‖, fun I => ?_⟩
  rw [coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma isBoundedAtRadius_X {ν : ℝ} (hν : 0 ≤ ν) (m : Fin j) : IsBoundedAtRadius ν (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  classical
  refine ⟨ν, fun I => ?_⟩
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simp; exact hν
end

section
variable {H : Type u} [NormedField H] {j : ℕ}

lemma map_subtype_injective (K : Subfield H) :
    Function.Injective (MvPowerSeries.map K.subtype : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) := by
  intro f g h
  ext I
  have := congrArg (coeff I) h
  simp only [coeff_map] at this
  exact this

lemma exists_ringHom_lift_of_coeffsMem {R : Type*} [Ring R] (K : Subfield H) (φ : R →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H)
    (h : ∀ r, CoeffsMem K (φ r)) :
    ∃ φ' : R →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K, ∀ r, MvPowerSeries.map K.subtype (φ' r) = φ r := by
  set f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := MvPowerSeries.map K.subtype with hf
  have hinj : Function.Injective f := map_subtype_injective K
  have hr : ∀ r, φ r ∈ f.range := fun r => (coeffsMem_iff_mem_range_map K (φ r)).1 (h r)
  let eqv := RingEquiv.ofBijective f.rangeRestrict ⟨fun a b hab => hinj (by
    simpa using congrArg Subtype.val hab), f.rangeRestrict_surjective⟩
  refine ⟨eqv.symm.toRingHom.comp (φ.codRestrict f.range hr), fun r => ?_⟩
  set q := φ.codRestrict f.range hr r with hq
  have h3 : (f.rangeRestrict (eqv.symm q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) = q := by
    exact congrArg Subtype.val (eqv.apply_symm_apply q)
  rw [RingHom.coe_rangeRestrict] at h3
  exact h3
end

end Desingularization.LogResolution.FiberSystems.RadiusBoundedSeries

end CoefficientsInSubring
