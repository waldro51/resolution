module

public import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
public import Mathlib.RingTheory.MvPolynomial.Groebner

@[expose] public section

section AevalNormBounds

universe u
namespace Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

open MvPolynomial

theorem norm_eq_of_norm_sub_lt {F : Type*} [NormedAddCommGroup F] [IsUltrametricDist F] {a b : F}
    (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max a (-(a - b)); simpa [norm_sub_rev] using this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b); simpa using this
  rcases le_total ‖b‖ ‖a - b‖ with hb | hb
  · rw [max_eq_right hb] at h2; exact absurd h2 (not_le.2 h)
  · rw [max_eq_left hb] at h2
    rw [max_eq_left h.le] at h1
    exact le_antisymm h1 h2

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E]
  [NormedAlgebra P E] {m : ℕ} {y : Fin m → E}

theorem exists_norm_aeval_le_norm_coeff (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) :
    ∃ I, ‖aeval y G‖ ≤ ‖G.coeff I‖ := by
  rw [aeval_def, eval₂_eq]
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le G.support
    (fun d => algebraMap P E (G.coeff d) * ∏ i ∈ d.support, y i ^ d i)
  refine ⟨i, hi.trans ?_⟩
  rw [norm_mul, norm_algebraMap']
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy j)

theorem norm_aeval_le_of_norm_coeff_le (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) {t : ℝ}
    (h : ∀ I, ‖G.coeff I‖ ≤ t) : ‖aeval y G‖ ≤ t := by
  obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy G; exact hI.trans (h I)

theorem norm_aeval_lt_of_norm_coeff_lt (hy : ∀ a, ‖y a‖ ≤ 1) (G : MvPolynomial (Fin m) P) {t : ℝ}
    (h : ∀ I, ‖G.coeff I‖ < t) : ‖aeval y G‖ < t := by
  obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy G; exact hI.trans_lt (h I)

theorem aeval_mem_of_forall_mem {R : Subalgebra P E} (hyR : ∀ a, y a ∈ R) (G : MvPolynomial (Fin m) P) :
    aeval y G ∈ R := by
  have : aeval y G ∈ Algebra.adjoin P (Set.range y) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
  exact Algebra.adjoin_le (Set.range_subset_iff.2 hyR) this

theorem exists_norm_sub_aeval_div_lt_of_mem_closure {x : E}
    (hx : x ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : MvPolynomial (Fin m) P, aeval y b ≠ 0 ∧ ‖x - aeval y a / aeval y b‖ < ε := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hx ε hε
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
  obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 hs
  by_cases hb : aeval y b = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simpa [hb, dist_eq_norm] using hd
  · exact ⟨a, b, hb, by simpa [dist_eq_norm] using hd⟩

end
end Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

end AevalNormBounds

section DivisionWithRemainder

universe u
namespace Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

open MvPolynomial

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

def closedUnitBall : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem exists_map_subtype_eq_of_norm_coeff_le_one (f : MvPolynomial (Fin m) P) (hf : ∀ I, ‖f.coeff I‖ ≤ 1) :
    ∃ F : MvPolynomial (Fin m) (closedUnitBall (P := P)), map (closedUnitBall (P := P)).subtype F = f := by
  have : f ∈ Set.range (map (closedUnitBall (P := P)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hf I⟩, rfl⟩
  exact this

theorem exists_div_add_rem_norm_coeff_le (mo : MonomialOrder (Fin m)) {b₁ : MvPolynomial (Fin m) P}
    (hb : ∀ J, ‖b₁.coeff J‖ ≤ 1) (hl : ‖mo.leadingCoeff b₁‖ = 1) (e : MvPolynomial (Fin m) P) :
    ∃ q r : MvPolynomial (Fin m) P, e = q * b₁ + r ∧ (∀ c ∈ r.support, ¬ mo.degree b₁ ≤ c) ∧
      ∀ I, ∃ J, ‖q.coeff I‖ ≤ ‖e.coeff J‖ := by
  classical
  by_cases he : e = 0
  · exact ⟨0, 0, by simp [he], by simp, fun I => ⟨0, by simp⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image e.support (fun I => ‖e.coeff I‖)
    (support_nonempty.2 he)
  have hs : e.coeff K ≠ 0 := mem_support_iff.1 hK
  have hmax' : ∀ I, ‖e.coeff I‖ ≤ ‖e.coeff K‖ := fun I => by
    by_cases hI : I ∈ e.support
    · exact hmax I hI
    · rw [notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  obtain ⟨E0, hE0⟩ := exists_map_subtype_eq_of_norm_coeff_le_one (C (e.coeff K)⁻¹ * e) (fun I => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' I) (norm_nonneg _))
  obtain ⟨B1, hB1⟩ := exists_map_subtype_eq_of_norm_coeff_le_one b₁ hb
  have hsupp : B1.support = b₁.support := by
    rw [← hB1, support_map_of_injective _ (fun a b h => Subtype.ext h)]
  have hdeg : mo.degree B1 = mo.degree b₁ := by simp only [MonomialOrder.degree, hsupp]
  have hunit : IsUnit (mo.leadingCoeff B1) := by
    have hv : ((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P) = mo.leadingCoeff b₁ := by
      simp only [MonomialOrder.leadingCoeff, hdeg, ← hB1, coeff_map]; rfl
    have h1 : ‖((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P)‖ = 1 := hv ▸ hl
    have h0 : ((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P) ≠ 0 := fun h => by
      rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine isUnit_iff_exists_inv.2 ⟨⟨((mo.leadingCoeff B1 : closedUnitBall (P := P)) : P)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1
      rw [norm_inv, h1, inv_one]
    · simp [h0]
  obtain ⟨g, r, hgr, -, hr⟩ := mo.div_single hunit E0
  refine ⟨C (e.coeff K) * map (closedUnitBall (P := P)).subtype g,
    C (e.coeff K) * map (closedUnitBall (P := P)).subtype r, ?_, ?_, ?_⟩
  · have := congrArg (map (closedUnitBall (P := P)).subtype) hgr
    rw [hE0, map_add, map_mul, hB1] at this
    calc e = C (e.coeff K) * (C (e.coeff K)⁻¹ * e) := by
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hs, C_1, one_mul]
      _ = _ := by rw [this]; ring
  · intro c hc
    rw [← hdeg]
    apply hr c
    rw [mem_support_iff] at hc ⊢
    intro h0; apply hc; rw [coeff_C_mul, coeff_map, h0]; simp
  · intro I; refine ⟨K, ?_⟩
    rw [coeff_C_mul, coeff_map, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (g.coeff I).2

end
end Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

end DivisionWithRemainder

section ApproximateDivision

universe u
namespace Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

open MvPolynomial

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

theorem exists_div_add_error_norm_aeval_le_pow {E : Type u} [NormedField E] [IsUltrametricDist E] [NormedAlgebra P E] {y : Fin m → E}
    (mo : MonomialOrder (Fin m)) (hy : ∀ a, ‖y a‖ ≤ 1)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖aeval y G‖)
    {b₁ b₂ : MvPolynomial (Fin m) P} (hb : ∀ J, ‖b₁.coeff J‖ ≤ 1) (hl : ‖mo.leadingCoeff b₁‖ = 1)
    (a : MvPolynomial (Fin m) P) (n : ℕ) :
    ∃ Q Rr e : MvPolynomial (Fin m) P, a = Q * (b₁ + b₂) + Rr + e ∧
      (∀ c ∈ Rr.support, ¬ mo.degree b₁ ≤ c) ∧ ‖aeval y e‖ ≤ ‖aeval y b₂‖ ^ n * ‖aeval y a‖ := by
  classical
  induction n with
  | zero => exact ⟨0, 0, a, by ring, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨Q, Rr, e, h1, h2, h3⟩ := ih
    obtain ⟨q, r, hqr, hr, hq⟩ := exists_div_add_rem_norm_coeff_le mo hb hl e
    have hqn : ‖aeval y q‖ ≤ ‖aeval y e‖ := by
      obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy q
      obtain ⟨J, hJ⟩ := hq I
      exact hI.trans (hJ.trans (hG e J))
    refine ⟨Q + q, Rr + r, -(q * b₂), ?_, ?_, ?_⟩
    · rw [h1, hqr]; ring
    · intro c hc
      rcases Finset.mem_union.1 (support_add hc) with h | h
      · exact h2 c h
      · exact hr c h
    · rw [map_neg, norm_neg, map_mul, norm_mul, pow_succ]
      calc ‖aeval y q‖ * ‖aeval y b₂‖ ≤ ‖aeval y e‖ * ‖aeval y b₂‖ :=
            mul_le_mul_of_nonneg_right hqn (norm_nonneg _)
        _ ≤ (‖aeval y b₂‖ ^ n * ‖aeval y a‖) * ‖aeval y b₂‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = _ := by ring

theorem exists_le_norm_coeff_mul_eq (mo : MonomialOrder (Fin m)) {b G : MvPolynomial (Fin m) P} {μ : Fin m →₀ ℕ} {ρ : ℝ}
    (hb : ∀ J, ‖b.coeff J‖ ≤ 1) (hμ : ‖b.coeff μ‖ = 1)
    (hμmax : ∀ J, ‖b.coeff J‖ = 1 → mo.toSyn J ≤ mo.toSyn μ)
    (hρ : 0 < ρ) (hG : ∀ I, ‖G.coeff I‖ ≤ ρ) (hGe : ∃ I, ‖G.coeff I‖ = ρ) :
    ∃ K, μ ≤ K ∧ ‖(G * b).coeff K‖ = ρ := by
  classical
  set S := G.support.filter (fun I => ‖G.coeff I‖ = ρ) with hS
  have hSne : S.Nonempty := by
    obtain ⟨I, hI⟩ := hGe
    refine ⟨I, Finset.mem_filter.2 ⟨mem_support_iff.2 fun h => ?_, hI⟩⟩
    rw [h, norm_zero] at hI; exact hρ.ne hI
  obtain ⟨ν, hνS, hνmax⟩ := Finset.exists_max_image S mo.toSyn hSne
  have hν : ‖G.coeff ν‖ = ρ := (Finset.mem_filter.1 hνS).2
  refine ⟨ν + μ, le_add_self, ?_⟩
  have hlt : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal (ν + μ)).erase (ν, μ),
      ‖G.coeff x.1 * b.coeff x.2‖ < ρ := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [norm_mul]
    by_cases hJ : ‖b.coeff x.2‖ = 1
    · rw [hJ, mul_one]
      have hJμ : x.2 ≠ μ := by
        intro h; apply hne
        have : x.1 = ν := by rw [h] at hx; exact add_right_cancel hx
        exact Prod.ext this h
      have hlt2 : mo.toSyn x.2 < mo.toSyn μ :=
        lt_of_le_of_ne (hμmax _ hJ) (fun h => hJμ (mo.toSyn.injective h))
      have hlt1 : mo.toSyn ν < mo.toSyn x.1 := by
        by_contra h; rw [not_lt] at h
        have := add_lt_add_of_le_of_lt h hlt2
        rw [← map_add, ← map_add, hx] at this
        exact lt_irrefl _ this
      refine lt_of_le_of_ne (hG _) fun h => ?_
      have hmem : x.1 ∈ S := Finset.mem_filter.2
        ⟨mem_support_iff.2 fun h0 => by rw [h0, norm_zero] at h; exact hρ.ne h, h⟩
      exact absurd (hνmax _ hmem) (not_le.2 hlt1)
    · have h1 : ‖b.coeff x.2‖ < 1 := lt_of_le_of_ne (hb _) hJ
      calc ‖G.coeff x.1‖ * ‖b.coeff x.2‖ ≤ ρ * ‖b.coeff x.2‖ :=
            mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)
        _ < ρ := mul_lt_of_lt_one_right hρ h1
  have hmem : (ν, μ) ∈ Finset.HasAntidiagonal.antidiagonal (ν + μ) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (ν + μ)).erase (ν, μ),
      G.coeff x.1 * b.coeff x.2‖ < ρ := by
    by_cases hne : ((Finset.HasAntidiagonal.antidiagonal (ν + μ)).erase (ν, μ)).Nonempty
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun x => G.coeff x.1 * b.coeff x.2)
      exact hle.trans_lt (hlt i hi)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, norm_zero]; exact hρ
  have h0 : ‖G.coeff (ν, μ).1 * b.coeff (ν, μ).2‖ = ρ := by simp [norm_mul, hν, hμ]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hrest.ne'), h0,
    max_eq_left hrest.le]

end Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

end ApproximateDivision

section LeadingFormObstruction

universe u
namespace Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

open MvPolynomial

theorem false_of_norm_mul_aeval_sub_lt {P E : Type u} [NormedField P] [IsUltrametricDist P] [NormedField E]
    [IsUltrametricDist E] [NormedAlgebra P E] {m : ℕ} {y : Fin m → E} {R : Subalgebra P E}
    (hy : ∀ a, ‖y a‖ ≤ 1) (hyR : ∀ a, y a ∈ R)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖aeval y G‖)
    (hLF : ∀ x ∈ R, x ≠ 0 → ∃ G : MvPolynomial (Fin m) P, ‖x - aeval y G‖ < ‖x‖)
    {x : E} (hxR : x ∈ R) {ε : ℝ} (hε : 0 < ε) (hfar : ∀ G : MvPolynomial (Fin m) P, ε ≤ ‖x - aeval y G‖)
    (a b : MvPolynomial (Fin m) P) (hb : ∀ J, ‖b.coeff J‖ ≤ 1) (K : Fin m →₀ ℕ)
    (hK : ‖b.coeff K‖ = 1) (hx : ‖x * aeval y b - aeval y a‖ < ε) : False := by
  classical
  let mo : MonomialOrder (Fin m) := MonomialOrder.lex
  let b₁ : MvPolynomial (Fin m) P :=
    ∑ J ∈ b.support.filter (fun J => ‖b.coeff J‖ = 1), monomial J (b.coeff J)
  have hc1 : ∀ I, b₁.coeff I = if ‖b.coeff I‖ = 1 then b.coeff I else 0 := by
    intro I
    simp only [b₁, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    by_cases h : ‖b.coeff I‖ = 1
    · have : b.coeff I ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
      simp [Finset.mem_filter, h, this]
    · simp [Finset.mem_filter, h]
  let b₂ : MvPolynomial (Fin m) P := b - b₁
  have hbb : b = b₁ + b₂ := by simp [b₂]
  have hb₂ : ∀ I, ‖b₂.coeff I‖ < 1 := fun I => by
    simp only [b₂, MvPolynomial.coeff_sub, hc1]
    split_ifs with h
    · simp
    · simpa using lt_of_le_of_ne (hb I) h
  have hε₀ : ‖aeval y b₂‖ < 1 := norm_aeval_lt_of_norm_coeff_lt hy b₂ hb₂
  have hb₁ : ∀ J, ‖b₁.coeff J‖ ≤ 1 := fun J => by
    rw [hc1]; split_ifs
    · exact hb J
    · simp
  have hb₁0 : b₁ ≠ 0 := fun h => by
    have := hc1 K
    rw [h, MvPolynomial.coeff_zero, Finsupp.zero_apply, if_pos hK] at this
    rw [← this, norm_zero] at hK; exact zero_ne_one hK
  have hμb : ‖b.coeff (mo.degree b₁)‖ = 1 := by
    by_contra h
    apply mo.coeff_degree_ne_zero_iff.2 hb₁0
    rw [hc1, if_neg h]
  have hl : ‖mo.leadingCoeff b₁‖ = 1 := by
    show ‖b₁.coeff (mo.degree b₁)‖ = 1
    rw [hc1, if_pos hμb]; exact hμb
  have hμmax : ∀ J, ‖b.coeff J‖ = 1 → mo.toSyn J ≤ mo.toSyn (mo.degree b₁) := fun J hJ =>
    mo.le_degree (mem_support_iff.2 (by
      rw [hc1, if_pos hJ]; intro h0; rw [h0, norm_zero] at hJ; exact zero_ne_one hJ))
  have hNb : ‖aeval y b‖ = 1 :=
    le_antisymm (norm_aeval_le_of_norm_coeff_le hy b hb) (hK ▸ hG b K)
  have hNa : 0 < ‖aeval y a‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hNa) hε₀
  obtain ⟨Q, Rr, e, hae, hRr, he⟩ := exists_div_add_error_norm_aeval_le_pow mo hy hG hb₁ hl a n
  rw [← hbb] at hae
  have he' : ‖aeval y e‖ < ε := by
    calc ‖aeval y e‖ ≤ ‖aeval y b₂‖ ^ n * ‖aeval y a‖ := he
      _ ≤ ‖aeval y b₂‖ ^ n * (‖aeval y a‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (norm_nonneg _) _)
      _ < ε := (lt_div_iff₀ hNa).1 hn
  have hA : aeval y a = aeval y Q * aeval y b + aeval y Rr + aeval y e := by
    rw [hae]; simp only [map_add, map_mul]
  set X' := x - aeval y Q with hX'
  have hρ : ε ≤ ‖X'‖ := hfar Q
  have hρ0 : 0 < ‖X'‖ := hε.trans_le hρ
  have key1 : ‖X' * aeval y b - aeval y Rr‖ < ε := by
    have : X' * aeval y b - aeval y Rr = (x * aeval y b - aeval y a) + aeval y e := by
      rw [hA, hX']; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx he')
  have hX'R : X' ∈ R := sub_mem hxR (aeval_mem_of_forall_mem hyR Q)
  have hX'0 : X' ≠ 0 := fun h => by rw [h, norm_zero] at hρ0; exact lt_irrefl _ hρ0
  obtain ⟨G, hGx⟩ := hLF X' hX'R hX'0
  have hNG : ‖aeval y G‖ = ‖X'‖ := norm_eq_of_norm_sub_lt hGx
  have key2 : ‖aeval y (Rr - G * b)‖ < ‖X'‖ := by
    have : aeval y (Rr - G * b) = -(X' * aeval y b - aeval y Rr) + (X' - aeval y G) * aeval y b := by
      simp only [map_sub, map_mul]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_neg]; exact key1.trans_le hρ
    · rw [norm_mul, hNb, mul_one]; exact hGx
  have hGe : ∃ I, ‖G.coeff I‖ = ‖X'‖ := by
    obtain ⟨I, hI⟩ := exists_norm_aeval_le_norm_coeff hy G
    exact ⟨I, le_antisymm (hNG ▸ hG G I) (hNG ▸ hI)⟩
  obtain ⟨K', hK'μ, hK'⟩ := exists_le_norm_coeff_mul_eq mo hb hμb hμmax hρ0 (fun I => hNG ▸ hG G I) hGe
  have hR0 : Rr.coeff K' = 0 := notMem_support_iff.1 (fun h => hRr K' h hK'μ)
  have : ‖(Rr - G * b).coeff K'‖ = ‖X'‖ := by rw [MvPolynomial.coeff_sub, hR0, zero_sub, norm_neg, hK']
  exact lt_irrefl _ ((this.symm.trans_le (hG _ K')).trans_lt key2)

end Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

end LeadingFormObstruction

section ApproxByLeadingForms

universe u
namespace Desingularization.LogResolution.FiberSystems

open MvPolynomial Desingularization.LogResolution.FiberSystems.PolynomialDivisionNorm

theorem approxByPolynomialsOfLeadingForms : ApproxByPolynomialsOfLeadingForms := by
  intro P E _ _ _ _ _ m y R hyy _hval hG hLF x hxR hxcl ε hε
  classical
  by_contra hcon
  have hfar : ∀ G : MvPolynomial (Fin m) P, ε ≤ ‖x - aeval y G‖ := fun G =>
    not_lt.1 fun h => hcon ⟨G, h⟩
  have hy : ∀ a, ‖y a‖ ≤ 1 := fun a => (hyy a).1
  have hyR : ∀ a, y a ∈ R := fun a => (hyy a).2
  obtain ⟨a, b, hb0, hab⟩ := exists_norm_sub_aeval_div_lt_of_mem_closure hxcl hε
  have hbne : b ≠ 0 := fun h => hb0 (by rw [h, map_zero])
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image b.support (fun I => ‖b.coeff I‖)
    (support_nonempty.2 hbne)
  have hc : b.coeff K ≠ 0 := mem_support_iff.1 hK
  have hmax' : ∀ I, ‖b.coeff I‖ ≤ ‖b.coeff K‖ := fun I => by
    by_cases hI : I ∈ b.support
    · exact hmax I hI
    · rw [notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  set b' := C (b.coeff K)⁻¹ * b with hb'
  set a' := C (b.coeff K)⁻¹ * a with ha'
  have hb'c : ∀ J, ‖b'.coeff J‖ ≤ 1 := fun J => by
    rw [hb', coeff_C_mul, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' J) (norm_nonneg _)
  have hb'K : ‖b'.coeff K‖ = 1 := by rw [hb', coeff_C_mul, inv_mul_cancel₀ hc, norm_one]
  have hNb' : ‖aeval y b'‖ = 1 := le_antisymm (norm_aeval_le_of_norm_coeff_le hy b' hb'c) (hb'K ▸ hG b' K)
  have hB'0 : aeval y b' ≠ 0 := fun h => by rw [h, norm_zero] at hNb'; exact zero_ne_one hNb'
  have hu : algebraMap P E (b.coeff K)⁻¹ ≠ 0 := by simpa using hc
  have hfr : aeval y a' / aeval y b' = aeval y a / aeval y b := by
    rw [ha', hb', map_mul, map_mul, aeval_C, mul_div_mul_left _ _ hu]
  have hx : ‖x * aeval y b' - aeval y a'‖ < ε := by
    have : x * aeval y b' - aeval y a' = (x - aeval y a' / aeval y b') * aeval y b' := by
      field_simp
    rw [this, norm_mul, hNb', mul_one, hfr]; exact hab
  exact false_of_norm_mul_aeval_sub_lt hy hyR hG hLF hxR hε hfar a' b' hb'c K hb'K hx

end Desingularization.LogResolution.FiberSystems

end ApproxByLeadingForms
