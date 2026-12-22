module

public import Desingularization.LogResolution.ThickLocalUniformization.UltrametricBoundFamily
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfActionDefs
public import Desingularization.LogResolution.ThickLocalUniformization.SimpleZeroTruncation
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution

@[expose] public section

section GaussBound

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

theorem exists_isPresentedFunctionWithResidue_eq_eval_at_zero {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I : Ideal A) (F : Type u) [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (E : α → MvPolynomial (α ⊕ ρ) A) (hCoeffMem : ∀ j d, AddMonoidAlgebra.coeff (E j) d ∈ I) (z : MvPolynomial (α ⊕ ρ) A) (a₀ : A)
    (hz : ∀ d, AddMonoidAlgebra.coeff (z - C a₀) d ∈ I) :
    ∃ g : (A →+* F) → F, IsPresentedFunctionWithResidue κ I g a₀ ∧ ∀ π, IsAdmissible I π → ∀ Y : α → F, (∀ j, ‖Y j‖ < 1) →
      (∀ j, Y j + eval₂ π (Sum.elim Y (seriesValue n arg φ π Y)) (E j) = 0) →
      g π = eval₂ π (Sum.elim Y (seriesValue n arg φ π Y)) z := by
  classical
  let G : α → MvPolynomial (α ⊕ ρ) A := fun j => X (Sum.inl j) + E j
  have hdI : ∀ j x d, AddMonoidAlgebra.coeff (pderiv x (E j)) d ∈ I := fun j x d => by
    rw [coeff_pderiv]; exact Ideal.mul_mem_right _ _ (hCoeffMem j _)
  obtain ⟨P, e, f, h1, h2, h3, h4⟩ := exists_implicitPresentation (F := F) (I := I) n arg φ G (fun _ => 0)
    (fun l i => I.zero_mem)
    (fun j => by
      simp only [G, map_add, aeval_X, Sum.elim_inl, zero_add]
      exact aeval_mem_of_forall_coeff_mem _ _ _ (hCoeffMem j))
    ⟨1, by
      rw [one_mul, ← Ideal.Quotient.eq, RingHom.map_det, map_one]
      have : (Ideal.Quotient.mk I).mapMatrix (jacobian n arg φ G fun _ => 0) = 1 := by
        ext j a
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobian, Matrix.of_apply, G, map_add, map_sum, map_mul]
        have z1 : ∀ x, Ideal.Quotient.mk I (aeval (Sum.elim (fun _ : α => (0 : A)) fun l => algebraMap κ A (φ l 0))
            (pderiv x (E j))) = 0 := fun x => Ideal.Quotient.eq_zero_iff_mem.2 (aeval_mem_of_forall_coeff_mem _ _ _ (hdI j x))
        simp only [z1, pderiv_X, add_zero]
        by_cases hja : j = a
        · subst hja; simp
        · simp [hja, Matrix.one_apply, Pi.single_apply]
      rw [this, Matrix.det_one]⟩
  let zp : MvPolynomial (Fin P.m ⊕ Fin P.r) A := rename (Sum.map e f) z
  let g : (A →+* F) → F := fun π =>
    if h : ∃ y, P.IsSolutionAt π y then eval₂ π (Sum.elim h.choose (P.seriesValue π h.choose)) zp else 0
  have hF : ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y → g π = eval₂ π (Sum.elim y (P.seriesValue π y)) zp := by
    intro π hπ y hy
    have hex : ∃ y, P.IsSolutionAt π y := ⟨y, hy⟩
    have : hex.choose = y := (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ).unique hex.choose_spec hy
    simp only [g, dif_pos hex, this]
  refine ⟨g, ⟨P, zp, ?_, hF⟩, fun π hπ Y hY hz0 => ?_⟩
  · have := aeval_mem_of_forall_coeff_mem I ((Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) ∘ Sum.map e f) _ hz
    simpa [zp, aeval_rename] using this
  · have he : (Y ∘ e.symm) ∘ e = Y := by funext a; simp
    have hsolY : P.IsSolutionAt π (Y ∘ e.symm) := by
      rw [h4, he]
      exact ⟨fun j => by simpa [G] using hz0 j, fun a => by simpa using hY a⟩
    rw [hF π hπ _ hsolY, eval₂_rename]
    congr 1
    funext x
    rcases x with a | l
    · simp
    · simp [h3, he]

theorem eq_tsum_taylorMap_of_norm_sub_le {κ : Type u} [Field κ] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] (π χ : κ →+* F) (hπ : ∀ c, ‖π c‖ ≤ 1) (ρ : ℝ) (hρ : ρ < 1)
    (h : ∀ c, ‖χ c - π c‖ ≤ ρ) (c : κ) :
    χ c = ∑' d : Fin e →₀ ℕ, π (t.T c d) * ∏ i, (χ (t.s i) - π (t.s i)) ^ d i := by
  set σ : Fin e → F := fun b => χ (t.s b) - π (t.s b)
  have hσ : ∀ b, ‖σ b‖ < 1 := fun b => (h _).trans_lt hρ
  have hr0 : 0 ≤ ρ := (norm_nonneg _).trans (h 0)
  obtain ⟨χ0, -, hu⟩ := twistExistsUnique t F π σ hπ hσ
  have hc : IsTwist t π σ (TaylorHom.taylorHom t π σ hπ ρ hr0 hρ fun b => h _) :=
    ⟨fun b => TaylorHom.taylorHom_pBasis t _ σ hπ ρ hr0 hρ _ b, ρ, hρ, TaylorHom.norm_taylorHom_sub_le t _ σ hπ ρ hr0 hρ _⟩
  have e1 : χ = TaylorHom.taylorHom t π σ hπ ρ hr0 hρ fun b => h _ :=
    (hu χ ⟨fun b => by simp [σ], ρ, hρ, h⟩).trans (hu _ hc).symm
  exact (congrArg (fun f : κ →+* F => f c) e1).trans (TaylorHom.taylorHom_apply t π σ hπ ρ hr0 hρ _ c)

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ}

def gaussBound (e : ℕ) : ℝ≥0 → MvPolynomial (Fin e) K → Prop := coeffBound (fun r x => v x ≤ r) (Fin e)

theorem isUltrametricBoundFamily_gaussBound : IsUltrametricBoundFamily (gaussBound v e) := (isUltrametricBoundFamily_valuation_le v).coeffBound _

theorem norm_eval₂_le_of_coeffBound {R : Type*} [CommRing R] {N : ℝ≥0 → R → Prop} {τ : Type*} (π : R →+* F)
    (hπ : ∀ r x, N r x → ‖π x‖ ≤ r) (y : τ → F) (hy : ∀ i, ‖y i‖ ≤ 1) {r : ℝ≥0} {Q : MvPolynomial τ R}
    (h : coeffBound N τ r Q) : ‖eval₂ π y Q‖ ≤ r := by
  rw [eval₂_eq]
  refine norm_sum_le_of_forall_norm_le _ _ r.2 fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)).trans
    (hπ _ _ (h d))
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy i)

variable {v}
theorem norm_eval₂Hom_le_of_gaussBound {P : K →+* F} {s : Fin e → F} (h : IsIsometricPolydiscPoint v P s) (r : ℝ≥0) (x : MvPolynomial (Fin e) K) (hx : gaussBound v e r x) :
    ‖eval₂Hom P s x‖ ≤ r :=
  norm_eval₂_le_of_coeffBound P (N := fun r x => v x ≤ r) (fun r x hx => by rw [h.1]; exact_mod_cast hx) s h.2 hx

omit [IsUltrametricDist F] in
theorem gaussBound_of_norm_eval₂Hom_le {P : K →+* F} {s : Fin e → F} (h : IsIsometricPolydiscPoint v P s)
    (hG : ∀ (q : MvPolynomial (Fin e) K) d, ‖P (q.coeff d)‖ ≤ ‖eval₂ P s q‖) {r : ℝ≥0} {x : MvPolynomial (Fin e) K}
    (hx : ‖eval₂Hom P s x‖ ≤ r) : gaussBound v e r x := fun d => by
  have := (hG x d).trans hx
  rw [h.1] at this; exact_mod_cast this

theorem exists_gaussBound (x : MvPolynomial (Fin e) K) : ∃ r, gaussBound v e r x :=
  ⟨x.support.sup fun d => v (AddMonoidAlgebra.coeff x d), fun d => by
    by_cases hd : d ∈ x.support
    · exact Finset.le_sup (f := fun d => v (AddMonoidAlgebra.coeff x d)) hd
    · rw [notMem_support_iff.1 hd]; simp⟩

theorem exists_integer_lift_mem_smallConstantsIdeal {r : ℝ≥0} (hr : r < 1) (x : MvPolynomial (Fin e) K) (hx : gaussBound v e r x) :
    ∃ y : MvPolynomial (Fin e) v.integer, map v.integer.subtype y = x ∧ y ∈ smallConstantsIdeal v e := by
  refine ⟨∑ d ∈ x.support, monomial d ⟨AddMonoidAlgebra.coeff x d, (hx d).trans hr.le⟩, ?_, Ideal.sum_mem _ fun d _ => ?_⟩
  · rw [map_sum]; simp only [map_monomial]; exact x.as_sum.symm
  · have key : ∀ a : v.integer, v (a : K) < 1 → monomial d a ∈ smallConstantsIdeal v e := fun a ha => by
      rw [← mul_one a, ← C_mul_monomial]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)
    exact key _ ((hx d).trans_lt hr)

theorem exists_integer_coeff_lift_mem_smallConstantsIdeal {τ : Type*} {r : ℝ≥0} (hr : r < 1) (Q : MvPolynomial τ (MvPolynomial (Fin e) K))
    (hQ : coeffBound (gaussBound v e) τ r Q) : ∃ Q' : MvPolynomial τ (MvPolynomial (Fin e) v.integer),
      map (map v.integer.subtype) Q' = Q ∧ ∀ d, AddMonoidAlgebra.coeff Q' d ∈ smallConstantsIdeal v e := by
  classical
  choose y hy hm using fun d => exists_integer_lift_mem_smallConstantsIdeal hr _ (hQ d)
  refine ⟨∑ d ∈ Q.support, monomial d (y d), ?_, fun d => ?_⟩
  · rw [map_sum]; simp only [map_monomial, hy]; exact Q.as_sum.symm
  · rw [coeff_sum]
    refine Ideal.sum_mem _ fun d' _ => ?_
    rw [coeff_monomial]; split_ifs
    · exact hm _
    · exact Ideal.zero_mem _

omit [IsUltrametricDist F] in
theorem eval₂Hom_comp_map (P : K →+* F) (s : Fin e → F) :
    (eval₂Hom P s).comp (map v.integer.subtype) = eval₂Hom (P.comp v.integer.subtype) s := by
  ext x <;> simp

theorem isAdmissible_smallConstantsIdeal_eval₂Hom {P : K →+* F} {s : Fin e → F} (h : IsIsometricPolydiscPoint v P s) :
    IsAdmissible (smallConstantsIdeal v e) (eval₂Hom (P.comp v.integer.subtype) s) := by
  have h1 : ∀ a, ‖eval₂Hom (P.comp v.integer.subtype) s a‖ ≤ 1 := fun a => by
    rw [← eval₂Hom_comp_map]
    exact norm_eval₂Hom_le_of_gaussBound h 1 _ fun d => by rw [coeff_map]; exact (AddMonoidAlgebra.coeff a d).2
  refine ⟨h1, fun a ha => ?_⟩
  refine Submodule.span_induction (p := fun x _ => ‖eval₂Hom (P.comp v.integer.subtype) s x‖ < 1) ?_ (by simp)
    (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ha
  · rintro _ ⟨r, hr, rfl⟩
    simp only [coe_eval₂Hom, eval₂_C, RingHom.comp_apply, Subring.coe_subtype, h.1]
    exact_mod_cast hr
  · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (h1 r)) hx
end

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds

end GaussBound

section UniformPolynomialLimit

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
open Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

variable {K : Type u} [Field K] {v : Valuation K ℝ≥0} {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ}
  {act : (K →+* F) → (Fin e → F) → (K →+* F)}

theorem norm_sub_le_of_norm_le {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_norm_le hx (by rwa [norm_neg])

theorem exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial {f : K} (h : IsUniformlyGradedTrivial v act f) : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ P s, IsIsometricPolydiscPoint v P s → ‖act P s f - P f‖ ≤ θ * v f := by
  obtain ⟨θ, h1, h2⟩ := h
  exact ⟨max θ 0, le_max_right _ _, max_lt h1 one_pos, fun P s g =>
    (h2 P s g).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v f).2)⟩

theorem norm_act_eq_of_isUniformlyGradedTrivial {f : K} (h : IsUniformlyGradedTrivial v act f) {P s} (g : IsIsometricPolydiscPoint v P s) : ‖act P s f‖ = v f := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial h
  by_cases hf : f = 0
  · simp [hf]
  have hv : (0 : ℝ) < v f := by exact_mod_cast (Valuation.pos_iff v).2 hf
  have hlt : ‖act P s f - P f‖ < ‖P f‖ := by rw [g.1]; exact (h2 P s g).trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, g.1] at this
  exact this

theorem isUniformlyGradedTrivial_mul {a b : K} (ha : IsUniformlyGradedTrivial v act a) (hb : IsUniformlyGradedTrivial v act b) : IsUniformlyGradedTrivial v act (a * b) := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial ha
  obtain ⟨θ', h0', h1', h2'⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial hb
  refine ⟨max θ θ', max_lt h1 h1', fun P s g => ?_⟩
  have e1 : act P s (a * b) - P (a * b) = (act P s a - P a) * act P s b + P a * (act P s b - P b) := by
    simp only [map_mul]; ring
  have ha0 : (0 : ℝ) ≤ v a := (v a).2
  have hb0 : (0 : ℝ) ≤ v b := (v b).2
  rw [e1, map_mul, NNReal.coe_mul]
  refine norm_add_le_of_norm_le ((norm_mul_le_mul_of_norm_le (h2 P s g) (norm_act_eq_of_isUniformlyGradedTrivial hb g).le).trans ?_) ((norm_mul_le_mul_of_norm_le (g.1 a).le (h2' P s g)).trans ?_)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ha0 hb0)
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ha0 hb0)

theorem isUniformlyGradedTrivial_inv {b : K} (hb : IsUniformlyGradedTrivial v act b) : IsUniformlyGradedTrivial v act b⁻¹ := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial hb
  refine ⟨θ, h1, fun P s g => ?_⟩
  by_cases hf : b = 0
  · simp [hf]
  have hv : (0 : ℝ) < v b := by exact_mod_cast (Valuation.pos_iff v).2 hf
  have n1 : act P s b ≠ 0 := (map_ne_zero _).2 hf
  have n2 : P b ≠ 0 := (map_ne_zero _).2 hf
  have e1 : act P s b⁻¹ - P b⁻¹ = -(act P s b - P b) / (act P s b * P b) := by
    simp only [map_inv₀]; field_simp; ring
  rw [e1, norm_div, norm_neg, norm_mul, norm_act_eq_of_isUniformlyGradedTrivial hb g, g.1, map_inv₀, NNReal.coe_inv, div_le_iff₀ (by positivity)]
  refine (h2 P s g).trans (le_of_eq ?_)
  field_simp

theorem isUniformPolynomialLimit_mul {a b : K} (ha : IsUniformPolynomialLimit v act a) (hb : IsUniformPolynomialLimit v act b) (ga : IsUniformlyGradedTrivial v act a) (gb : IsUniformlyGradedTrivial v act b) :
    IsUniformPolynomialLimit v act (a * b) := by
  intro ε hε
  have ha0 : (0 : ℝ) ≤ v a := (v a).2
  have hb0 : (0 : ℝ) ≤ v b := (v b).2
  obtain ⟨qa, hqa⟩ := ha (min 1 (ε / (v b + 1))) (by positivity)
  obtain ⟨qb, hqb⟩ := hb (ε / (v a + 1)) (by positivity)
  refine ⟨qa * qb, fun P s g => ?_⟩
  have e1 : act P s (a * b) - eval₂ P s (qa * qb) =
      (act P s a - eval₂ P s qa) * act P s b + eval₂ P s qa * (act P s b - eval₂ P s qb) := by
    simp only [map_mul, eval₂_mul]; ring
  have hq : ‖eval₂ P s qa‖ ≤ v a + 1 := by
    have : eval₂ P s qa = act P s a - (act P s a - eval₂ P s qa) := by ring
    rw [this]
    exact norm_sub_le_of_norm_le (by rw [norm_act_eq_of_isUniformlyGradedTrivial ga g]; linarith) ((hqa P s g).trans ((min_le_left _ _).trans (by linarith)))
  rw [e1]
  refine norm_add_le_of_norm_le ((norm_mul_le_mul_of_norm_le ((hqa P s g).trans (min_le_right _ _)) (norm_act_eq_of_isUniformlyGradedTrivial gb g).le).trans ?_)
    ((norm_mul_le_mul_of_norm_le hq (hqb P s g)).trans (le_of_eq (by field_simp)))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

theorem isUniformPolynomialLimit_inv {b : K} (hb : IsUniformPolynomialLimit v act b) (gb : IsUniformlyGradedTrivial v act b) : IsUniformPolynomialLimit v act b⁻¹ := by
  intro ε hε
  by_cases hf : b = 0
  · exact ⟨0, fun P s _ => by simp [hf, hε.le]⟩
  obtain ⟨θ, h0, h1, h2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial gb
  have hv : (0 : ℝ) < v b := by exact_mod_cast (Valuation.pos_iff v).2 hf
  set δ : ℝ := min (1 / 2) (ε * v b) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q, hq⟩ := hb (δ * v b) (by positivity)
  have ht1 : max θ δ < 1 := max_lt h1 ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 ht1
  refine ⟨C b⁻¹ * ∑ i ∈ Finset.range n, (1 - q * C b⁻¹) ^ i, fun P s g => ?_⟩
  have n1 : act P s b ≠ 0 := (map_ne_zero _).2 hf
  have n2 : P b ≠ 0 := (map_ne_zero _).2 hf
  set x := act P s b / P b with hx
  set u := 1 - eval₂ P s q * (P b)⁻¹ with hu
  set S := ∑ i ∈ Finset.range n, u ^ i with hS
  have hev : eval₂ P s (C b⁻¹ * ∑ i ∈ Finset.range n, (1 - q * C b⁻¹) ^ i) = (P b)⁻¹ * S := by
    rw [← coe_eval₂Hom]; simp [hS, hu, map_sum]
  have hdiv : ∀ {z : F} {r : ℝ}, ‖z‖ ≤ r * v b → ‖z / P b‖ ≤ r := fun {z r} hz => by
    rw [norm_div, g.1, div_le_iff₀ hv]; exact hz
  have a1 : ‖(1 - u) - x‖ ≤ δ := by
    have : (1 - u) - x = -(act P s b - eval₂ P s q) / P b := by rw [hu, hx]; field_simp; ring
    rw [this]; exact hdiv (by rw [norm_neg]; exact hq P s g)
  have a2 : ‖u‖ ≤ max θ δ := by
    have : u = -((act P s b - P b) / P b) - ((1 - u) - x) := by rw [hx]; field_simp; ring
    rw [this]
    exact norm_sub_le_of_norm_le (by rw [norm_neg]; exact (hdiv (h2 P s g)).trans (le_max_left _ _)) (a1.trans (le_max_right _ _))
  have a3 : ‖S‖ ≤ 1 := norm_sum_le_of_forall_norm_le _ _ zero_le_one fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (a2.trans ht1.le)
  have a4 : S * (1 - u) = 1 - u ^ n := by rw [hS]; exact geom_sum_mul_neg u n
  have e1 : act P s b⁻¹ - (P b)⁻¹ * S = (u ^ n + ((1 - u) - x) * S) / act P s b := by
    have : u ^ n = 1 - S * (1 - u) := by rw [a4]; ring
    rw [this, map_inv₀, hx]; field_simp; ring
  rw [hev, e1, norm_div, norm_act_eq_of_isUniformlyGradedTrivial gb g, div_le_iff₀ hv]
  refine le_trans (norm_add_le_of_norm_le (r := δ) ?_ ?_) (min_le_right _ _)
  · rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) a2 n).trans hn.le
  · simpa using norm_mul_le_mul_of_norm_le a1 a3

theorem isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_subring (R : Subring K) (hR : ∀ f : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ f = a / b)
    (h1 : ∀ f ∈ R, IsUniformPolynomialLimit v act f) (h2 : ∀ f ∈ R, IsUniformlyGradedTrivial v act f) (f : K) : IsUniformPolynomialLimit v act f ∧ IsUniformlyGradedTrivial v act f := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
  rw [div_eq_mul_inv]
  exact ⟨isUniformPolynomialLimit_mul (h1 a ha) (isUniformPolynomialLimit_inv (h1 b hb) (h2 b hb)) (h2 a ha) (isUniformlyGradedTrivial_inv (h2 b hb)),
    isUniformlyGradedTrivial_mul (h2 a ha) (isUniformlyGradedTrivial_inv (h2 b hb))⟩

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds

end UniformPolynomialLimit

section ActionFactorization

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.GaussBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

theorem exists_ne_zero_valuation_lt_of_exists {K : Type u} [Field K] (v : Valuation K ℝ≥0) (hx : ∃ x : K, x ≠ 0 ∧ v x < 1) {a b c : ℝ≥0} (hc : 0 < c) :
    ∃ μ : K, μ ≠ 0 ∧ v μ < 1 ∧ a * v μ < 1 ∧ b * v μ < c := by
  obtain ⟨x, h0, h1⟩ := hx
  have hδ : 0 < min 1 (min (a + 1)⁻¹ (c * (b + 1)⁻¹)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ h1
  rw [lt_min_iff, lt_min_iff, ← map_pow] at hn
  obtain ⟨k1, k2, k3⟩ := hn
  refine ⟨x ^ n, pow_ne_zero _ h0, k1, ?_, ?_⟩
  · rw [lt_inv_comm₀ ((Valuation.pos_iff v).2 (pow_ne_zero _ h0)) (by positivity), ← one_div,
      lt_div_iff₀ ((Valuation.pos_iff v).2 (pow_ne_zero _ h0))] at k2
    exact lt_of_le_of_lt (mul_le_mul_left le_self_add _) k2
  · rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm] at k3
    exact lt_of_le_of_lt (mul_le_mul_left le_self_add _) k3

set_option maxHeartbeats 1600000 in
theorem exists_act_eq_mul_isPresentedFunctionWithResidue_one (p e' : ℕ) [hp : Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (t₀ : TaylorDatum κ p e') (K : Type u) [Field K]
    [Algebra κ K] [CharP K p] (v : Valuation K ℝ≥0) [Algebra κ v.integer]
    (hκ : ∀ c : κ, ((algebraMap κ v.integer c : v.integer) : K) = algebraMap κ K c) (hx : ∃ x : K, x ≠ 0 ∧ v x < 1)
    {D : ℕ} (t : Fin D → K) (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] (e : ℕ)
    (act : (K →+* F) → (Fin e → F) → (K →+* F)) (τ : Fin D → MvPolynomial (Fin e) K)
    (P₀ : K →+* F) (s₀ : Fin e → F) (g₀ : IsIsometricPolydiscPoint v P₀ s₀)
    (hG₀ : ∀ (q : MvPolynomial (Fin e) K) d, ‖P₀ (q.coeff d)‖ ≤ ‖eval₂ P₀ s₀ q‖)
    (hτ : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ i, act P s (t i) = eval₂ P s (τ i))
    (hl : ∀ P s, IsIsometricPolydiscPoint v P s → ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖act P s (algebraMap κ K c) - P (algebraMap κ K c)‖ ≤ ρ)
    (hA : ∀ f, IsUniformPolynomialLimit v act f) (hT : ∀ f, IsUniformlyGradedTrivial v act f) {M : ℕ} (H : Fin M ⊕ Fin e' → K)
    (hHs : ∀ b, H (.inr b) = algebraMap κ K (t₀.s b)) (P' : Fin M ⊕ Fin e' → (Fin D → Fin p) → MvPolynomial (Fin M) κ)
    (hH : ∀ j, H j = ∑ I, (∏ i, t i ^ (I i : ℕ)) * aeval (H ∘ .inl) (P' j I) ^ p)
    (G : MvPolynomial (Fin M) κ) (f : K) (hfG : f = aeval (H ∘ .inl) G) (hf : f ≠ 0) :
    ∃ g : (MvPolynomial (Fin e) v.integer →+* F) → F, IsPresentedFunctionWithResidue κ (smallConstantsIdeal v e) g 1 ∧
      ∀ P s, IsIsometricPolydiscPoint v P s → act P s f = P f * g (eval₂Hom (P.comp v.integer.subtype) s) := by
  classical
  have hvκ : ∀ c : κ, v (algebraMap κ K c) ≤ 1 := fun c => by rw [← hκ]; exact (algebraMap κ v.integer c).2
  have B1 := isUltrametricBoundFamily_gaussBound v (e := e)
  choose θb hθ0 hθ1 hθ using fun b : Fin e' => exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial (hT (H (.inr b)))
  obtain ⟨θf, hf0, hf1, hf2⟩ := exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial (hT f)
  let θ : ℝ≥0 := Finset.univ.sup fun b => (⟨θb b, hθ0 b⟩ : ℝ≥0)
  have hθlt : θ < 1 := (Finset.sup_lt_iff (by simp)).2 fun b _ => by exact_mod_cast hθ1 b
  have hZ : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ b, ‖act P s (H (.inr b)) - P (H (.inr b))‖ ≤ θ := fun P s g b => by
    refine (hθ b P s g).trans ((mul_le_of_le_one_right (hθ0 b) ?_).trans ?_)
    · rw [hHs]; exact_mod_cast hvκ _
    · exact_mod_cast (Finset.le_sup (f := fun b => (⟨θb b, hθ0 b⟩ : ℝ≥0)) (Finset.mem_univ b) : (⟨θb b, hθ0 b⟩ : ℝ≥0) ≤ θ)
  let c0 : ℝ≥0 := 1 + ∑ j, v (H j)
  have hc0 : 1 ≤ c0 := le_self_add
  have hcH : ∀ j, v (H j) ≤ c0 := fun j =>
    (Finset.single_le_sum (f := fun j => v (H j)) (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
  let nn : ℕ := max G.totalDegree (Finset.univ.sup fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).totalDegree)
  let τI : (Fin D → Fin p) → MvPolynomial (Fin e) K := fun I => ∏ i, τ i ^ (I i : ℕ)
  choose rI hrI using fun I => exists_gaussBound (v := v) (τI I)
  let cτ : ℝ≥0 := Finset.univ.sup rI
  have hcτ : ∀ I, gaussBound v e cτ (τI I) := fun I => B1.mono (hrI I) (Finset.le_sup (Finset.mem_univ I))
  have hvf : 0 < v f := (Valuation.pos_iff v).2 hf
  obtain ⟨μ, hμ0, hm1, hm2, hm3⟩ := exists_ne_zero_valuation_lt_of_exists v hx (a := cτ * (c0 ^ nn) ^ p) (b := c0 ^ nn) hvf
  have hm0 : 0 < v μ := (Valuation.pos_iff v).2 hμ0
  have hθ' : max θ (v μ) < 1 := max_lt hθlt hm1
  obtain ⟨M', hM'⟩ := exists_pow_lt_of_lt_one hm0 hθ'
  have hM1 : max θ (v μ) ^ (M' + 1) ≤ v μ := by
    rw [pow_succ]; exact (mul_le_of_le_one_right zero_le hθ'.le).trans hM'.le
  have hε : (0 : ℝ) < (v μ / 2 : ℝ≥0) := by exact_mod_cast half_pos hm0
  have hεm : v μ / 2 < v μ := half_lt_self hm0
  choose H0 hH0 using fun j => hA (H j) _ hε
  let Cs : Finset κ := G.coeffs ∪ Finset.univ.biUnion fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).coeffs
  let α := (Fin M ⊕ Fin e') ⊕ Fin e'
  let ρ := Cs × Fin e'
  let B := MvPolynomial (Fin e) K
  have B2 := B1.coeffBound (α ⊕ ρ)
  let φ : ρ → MvPowerSeries (Fin e') κ := fun l => tailSeries M' (t₀.T l.1) l.2
  let arg : ∀ _ : ρ, Fin e' → α := fun _ b => .inr b
  let W : Fin M ⊕ Fin e' → MvPolynomial (α ⊕ ρ) B := fun j => C (C μ) * X (.inl (.inl j))
  let Hp : Fin M ⊕ Fin e' → MvPolynomial (α ⊕ ρ) B := fun j => C (H0 j) + W j
  let z0 : Fin e' → B := fun b => H0 (.inr b) - C (H (.inr b))
  let Zp : Fin e' → MvPolynomial (α ⊕ ρ) B := fun b => C (z0 b) + W (.inr b)
  let cst0 : κ → B := fun c => ∑ d ∈ box e' M', C (algebraMap κ K (t₀.T c d)) * ∏ b, z0 b ^ d b
  let cst : κ → MvPolynomial (α ⊕ ρ) B := fun c => if h : c ∈ Cs then
    ∑ d ∈ box e' M', C (C (algebraMap κ K (t₀.T c d))) * ∏ b, Zp b ^ d b + ∑ i, Zp i ^ (M' + 1) * X (.inr (⟨c, h⟩, i)) else 0
  let Q : MvPolynomial (Fin M) κ → MvPolynomial (α ⊕ ρ) B := fun G' => evalWithConstants cst (Hp ∘ .inl) G'
  let Q0 : MvPolynomial (Fin M) κ → B := fun G' => evalWithConstants cst0 (H0 ∘ .inl) G'
  have bW : ∀ j, coeffBound (gaussBound v e) _ (v μ) (W j) := fun j => by
    simpa using B2.mul (coeffBound_C B1 (coeffBound_C (isUltrametricBoundFamily_valuation_le v) (le_refl (v μ)))) (coeffBound_X B1 _)
  have bH0 : ∀ j, gaussBound v e c0 (H0 j) := fun j => gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
    have : eval₂Hom P₀ s₀ (H0 j) = act P₀ s₀ (H j) - (act P₀ s₀ (H j) - eval₂ P₀ s₀ (H0 j)) :=
      (sub_sub_cancel _ _).symm
    rw [this]
    exact norm_sub_le_of_norm_le (by rw [norm_act_eq_of_isUniformlyGradedTrivial (hT _) g₀]; exact_mod_cast hcH j)
      ((hH0 j _ _ g₀).trans (by exact_mod_cast (hεm.le.trans hm1.le).trans hc0)))
  have bz0 : ∀ b, gaussBound v e (max θ (v μ)) (z0 b) := fun b => gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
    have : eval₂Hom P₀ s₀ (z0 b) = (act P₀ s₀ (H (.inr b)) - P₀ (H (.inr b))) -
        (act P₀ s₀ (H (.inr b)) - eval₂ P₀ s₀ (H0 (.inr b))) := by
      simp only [z0]; rw [map_sub, coe_eval₂Hom, eval₂_C]; ring
    rw [this]
    exact norm_sub_le_of_norm_le ((hZ _ _ g₀ b).trans (by exact_mod_cast le_max_left _ _))
      ((hH0 _ _ _ g₀).trans (by exact_mod_cast hεm.le.trans (le_max_right _ _))))
  have bZp : ∀ b, coeffBound (gaussBound v e) _ (max θ (v μ)) (Zp b) := fun b =>
    B2.add (coeffBound_C B1 (bz0 b)) (B2.mono (bW _) (le_max_right _ _))
  have dH : ∀ j, BoundedWithCloseDifference (coeffBound (gaussBound v e) _) c0 (v μ) (Hp j) (C (H0 j)) := fun j =>
    ⟨B2.add (coeffBound_C B1 (bH0 j)) (B2.mono (bW j) (hm1.le.trans hc0)), coeffBound_C B1 (bH0 j), by
      simpa [Hp] using B2.mono (bW j) (le_mul_of_one_le_left zero_le hc0)⟩
  have dZ : ∀ b, BoundedWithCloseDifference (coeffBound (gaussBound v e) _) 1 (v μ) (Zp b) (C (z0 b)) := fun b =>
    ⟨B2.mono (bZp b) hθ'.le, coeffBound_C B1 (B1.mono (bz0 b) hθ'.le), by simpa [Zp] using bW (.inr b)⟩
  have dC : ∀ c ∈ Cs, BoundedWithCloseDifference (coeffBound (gaussBound v e) _) 1 (v μ) (cst c) (C (cst0 c)) := fun c hc => by
    have d1 : BoundedWithCloseDifference (coeffBound (gaussBound v e) (α ⊕ ρ)) 1 (v μ) (∑ d ∈ box e' M', C (C (algebraMap κ K (t₀.T c d))) * ∏ b, Zp b ^ d b)
        (C (cst0 c)) := by
      simp only [cst0, map_sum, map_mul, map_prod, map_pow]
      refine BoundedWithCloseDifference.sum B2 _ _ _ fun d _ => ?_
      exact ((BoundedWithCloseDifference.refl B2 (coeffBound_C B1 (coeffBound_C (isUltrametricBoundFamily_valuation_le v) (hvκ _)))).mul B2 (BoundedWithCloseDifference.prod_pow B2 Finset.univ _ _ d dZ)).mono B2
        (le_of_eq (by simp))
    have d2 : coeffBound (gaussBound v e) (α ⊕ ρ) (v μ) (∑ i, Zp i ^ (M' + 1) * X (.inr (⟨c, hc⟩, i))) :=
      B2.sum _ _ fun i _ => B2.mono (B2.mul (B2.pow (bZp i) _) (coeffBound_X B1 _)) (by simpa using hM1)
    simp only [cst, dif_pos hc]
    refine ⟨B2.add d1.1 (B2.mono d2 hm1.le), d1.2.1, ?_⟩
    rw [add_sub_right_comm]; exact B2.add d1.2.2 (by simpa using d2)
  have dQ : ∀ G' : MvPolynomial (Fin M) κ, G'.coeffs ⊆ Cs → G'.totalDegree ≤ nn →
      coeffBound (gaussBound v e) _ (c0 ^ nn * v μ) (Q G' - C (Q0 G')) := fun G' h1 h2 => by
    simp only [Q, Q0, map_evalWithConstants]
    exact (BoundedWithCloseDifference.evalWithConstants B2 hc0 _ _ _ _ G' (fun i => dH _) (fun d hd => dC _ (h1 (coeff_mem_coeffs d (mem_support_iff.1 hd)))) h2).2.2
  have sP : ∀ j I, (P' j I).coeffs ⊆ Cs := fun j I => (Finset.subset_biUnion_of_mem
    (fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).coeffs) (Finset.mem_univ (j, I))).trans Finset.subset_union_right
  have tP : ∀ j I, (P' j I).totalDegree ≤ nn := fun j I => (Finset.le_sup
    (f := fun x : (Fin M ⊕ Fin e') × (Fin D → Fin p) => (P' x.1 x.2).totalDegree) (Finset.mem_univ (j, I))).trans (le_max_right _ _)
  let Y : (K →+* F) → (Fin e → F) → α → F := fun P s =>
    Sum.elim (fun j => (act P s (H j) - eval₂ P s (H0 j)) / P μ) fun b => act P s (H (.inr b)) - P (H (.inr b))
  let val : (K →+* F) → (Fin e → F) → α ⊕ ρ → F := fun P s =>
    Sum.elim (Y P s) (seriesValue (fun _ => e') arg φ (eval₂Hom (P.comp v.integer.subtype) s) (Y P s))
  let ev : (K →+* F) → (Fin e → F) → MvPolynomial (α ⊕ ρ) B →+* F := fun P s => eval₂Hom (eval₂Hom P s) (val P s)
  have hπκ : ∀ (P : K →+* F) (s : Fin e → F) (c : κ), eval₂Hom (P.comp v.integer.subtype) s
      (algebraMap κ (MvPolynomial (Fin e) v.integer) c) = P (algebraMap κ K c) := fun P s c => by
    simp [MvPolynomial.algebraMap_apply, hκ]
  have hPκ : ∀ (P : K →+* F) (s : Fin e → F), IsIsometricPolydiscPoint v P s → ∀ c : κ, ‖P (algebraMap κ K c)‖ ≤ 1 := fun P s g c => by
    rw [g.1]; exact_mod_cast hvκ c
  have hY : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ j, ‖Y P s j‖ < 1 := fun P s g j => by
    rcases j with j | b
    · simp only [Y, Sum.elim_inl]
      rw [norm_div, g.1, div_lt_one (by exact_mod_cast hm0)]
      exact (hH0 j P s g).trans_lt (by exact_mod_cast hεm)
    · exact (hZ P s g b).trans_lt (by exact_mod_cast hθlt)
  have hval : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ x, ‖val P s x‖ ≤ 1 := fun P s g x => by
    rcases x with j | l
    · exact (hY P s g j).le
    · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun d => ?_
      rw [hπκ]
      simpa using norm_mul_le_mul_of_norm_le (hPκ P s g (φ l d)) (norm_prod_pow_le_pow_sum (θ := 1) (fun i => Y P s (arg l i)) (fun i => (hY P s g _).le) d)
  have evb : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ r Q', coeffBound (gaussBound v e) (α ⊕ ρ) r Q' → ‖ev P s Q'‖ ≤ r := fun P s g r Q' h =>
    norm_eval₂_le_of_coeffBound (eval₂Hom P s) (norm_eval₂Hom_le_of_gaussBound g) _ (hval P s g) h
  have eC : ∀ P s (b : B), ev P s (C b) = eval₂ P s b := fun P s b => eval₂Hom_C _ _ _
  have eW : ∀ P s j, ev P s (W j) = act P s (H j) - eval₂ P s (H0 j) := fun P s j => by
    have : P μ ≠ 0 := (map_ne_zero _).2 hμ0
    simp only [W, map_mul, eC, eval₂_C]; simp only [ev, val, Y, eval₂Hom_X', Sum.elim_inl]; field_simp
  have eH : ∀ P s j, ev P s (Hp j) = act P s (H j) := fun P s j => by simp only [Hp, map_add, eC, eW]; ring
  have eZ : ∀ P s b, ev P s (Zp b) = Y P s (.inr b) := fun P s b => by
    simp only [Zp, map_add, eC, eW, z0, Y, Sum.elim_inr]
    rw [← coe_eval₂Hom, map_sub, coe_eval₂Hom, eval₂_C]; ring
  have eK : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ c ∈ Cs, ev P s (cst c) = act P s (algebraMap κ K c) := fun P s g c hc => by
    obtain ⟨r, hr, hr'⟩ := hl P s g
    have h1 := eq_tsum_taylorMap_of_norm_sub_le t₀ (P.comp (algebraMap κ K)) ((act P s).comp (algebraMap κ K)) (hPκ P s g) r hr hr' c
    simp only [RingHom.comp_apply, ← hHs] at h1
    have h2 := tsum_eq_sum_box_add_tailSeries θ.2 (by exact_mod_cast hθlt) (fun d => P (algebraMap κ K (t₀.T c d))) (fun d => hPκ P s g _) _
      (hZ P s g) M'
    refine Eq.trans ?_ (h1.trans h2).symm
    simp only [cst, dif_pos hc, map_add, map_sum, map_mul, map_prod, map_pow, eZ, eC, eval₂_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [ev, val, eval₂Hom_X', Sum.elim_inr, seriesValue, hπκ]
    refine tsum_congr fun d => ?_
    congr 1
    simp only [φ, tailSeries]; split_ifs <;> simp
  have eQ : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ G' : MvPolynomial (Fin M) κ, G'.coeffs ⊆ Cs →
      ev P s (Q G') = act P s (aeval (H ∘ .inl) G') := fun P s g G' h1 => by
    rw [aeval_eq_evalWithConstants, map_evalWithConstants, map_evalWithConstants, evalWithConstants_congr (cst' := act P s ∘ algebraMap κ K) _ _
      fun d hd => eK P s g _ (h1 (coeff_mem_coeffs d (mem_support_iff.1 hd)))]
    congr 1; funext i; exact eH P s _
  let S : Fin M ⊕ Fin e' → MvPolynomial (α ⊕ ρ) B := fun j => C (H0 j) - ∑ I, C (τI I) * Q (P' j I) ^ p
  have eS : ∀ P s, IsIsometricPolydiscPoint v P s → ∀ j, ev P s (S j) = -(act P s (H j) - eval₂ P s (H0 j)) := fun P s g j => by
    have : ∀ I, eval₂ P s (τI I) = act P s (∏ i, t i ^ (I i : ℕ)) := fun I => by
      rw [← coe_eval₂Hom]; simp only [τI, map_prod, map_pow, coe_eval₂Hom, hτ P s g]
    simp only [S, map_sub, map_sum, map_mul, map_pow, eC, eQ P s g _ (sP _ _), this]
    conv_rhs => rw [hH j]
    simp only [map_sum, map_mul, map_pow]; ring
  let r : ℝ≥0 := max (v μ / 2) (cτ * (c0 ^ nn * v μ) ^ p)
  have hr : r < v μ := max_lt hεm (by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    calc cτ * (c0 ^ nn * v μ) ^ p = (cτ * (c0 ^ nn) ^ p * v μ) * v μ * v μ ^ k := by rw [mul_pow, hk]; ring
      _ ≤ (cτ * (c0 ^ nn) ^ p * v μ) * v μ := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hm1.le)
      _ < v μ := mul_lt_of_lt_one_left hm0 hm2)
  have bS : ∀ j, coeffBound (gaussBound v e) _ r (S j) := fun j => by
    have b1 : coeffBound (gaussBound v e) (α ⊕ ρ) r (∑ I, C (τI I) * (Q (P' j I) - C (Q0 (P' j I))) ^ p) :=
      B2.sum _ _ fun I _ => B2.mono (B2.mul (coeffBound_C B1 (hcτ I)) (B2.pow (dQ _ (sP j I) (tP j I)) p)) (le_max_right _ _)
    have e1 : S j + ∑ I, C (τI I) * (Q (P' j I) - C (Q0 (P' j I))) ^ p = C (H0 j - ∑ I, τI I * Q0 (P' j I) ^ p) := by
      simp only [S, sub_pow_char, mul_sub, Finset.sum_sub_distrib, map_sub, map_sum, map_mul, map_pow]; ring
    have b2 : gaussBound v e r (H0 j - ∑ I, τI I * Q0 (P' j I) ^ p) := gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
      rw [coe_eval₂Hom, ← eC, ← e1, map_add, eS _ _ g₀]
      exact norm_add_le_of_norm_le (by rw [norm_neg]; exact (hH0 j _ _ g₀).trans (by exact_mod_cast le_max_left _ _)) (evb _ _ g₀ _ _ b1))
    rw [← eq_sub_iff_add_eq] at e1
    rw [e1]; exact B2.sub (coeffBound_C B1 b2) b1
  have sc : ∀ {x : K} {r' : ℝ≥0} {Q'}, x ≠ 0 → r' < v x → coeffBound (gaussBound v e) (α ⊕ ρ) r' Q' →
      ∃ Q'' : MvPolynomial (α ⊕ ρ) (MvPolynomial (Fin e) v.integer),
        map (map v.integer.subtype) Q'' = C (C x⁻¹) * Q' ∧ ∀ d, AddMonoidAlgebra.coeff Q'' d ∈ smallConstantsIdeal v e := fun {x r' Q'} h0 h1 h2 =>
    exists_integer_coeff_lift_mem_smallConstantsIdeal (r := v x⁻¹ * r') (by rw [map_inv₀, inv_mul_lt_one₀ ((Valuation.pos_iff v).2 h0)]; exact h1) _
      (B2.mul (coeffBound_C B1 (coeffBound_C (isUltrametricBoundFamily_valuation_le v) le_rfl)) h2)
  choose E1 hE1 mE1 using fun j => sc hμ0 hr (bS j)
  choose E2 hE2 mE2 using fun b => exists_integer_coeff_lift_mem_smallConstantsIdeal hθ' _ (B2.neg (bZp b))
  have sG : G.coeffs ⊆ Cs := Finset.subset_union_left
  let r2 : ℝ≥0 := max (c0 ^ nn * v μ) (⟨θf, hf0⟩ * v f)
  have hr2 : r2 < v f := max_lt hm3 (mul_lt_of_lt_one_left hvf (by exact_mod_cast hf1))
  have bQ : coeffBound (gaussBound v e) (α ⊕ ρ) r2 (Q G - C (C f)) := by
    have b1 := B2.mono (dQ G sG (le_max_left _ _)) (le_max_left _ _ : _ ≤ r2)
    have b2 : gaussBound v e r2 (Q0 G - C f) := gaussBound_of_norm_eval₂Hom_le g₀ hG₀ (by
      have : eval₂Hom P₀ s₀ (Q0 G - C f) = (act P₀ s₀ f - P₀ f) - ev P₀ s₀ (Q G - C (Q0 G)) := by
        rw [map_sub (ev P₀ s₀), eC, eQ _ _ g₀ G sG, ← hfG, map_sub, coe_eval₂Hom, eval₂_C]; ring
      rw [this]
      exact norm_sub_le_of_norm_le ((hf2 _ _ g₀).trans (by exact_mod_cast (le_max_right _ _ : _ ≤ r2))) (evb _ _ g₀ _ _ b1))
    have : Q G - C (C f) = (Q G - C (Q0 G)) + C (Q0 G - C f) := by rw [map_sub]; ring
    rw [this]; exact B2.add b1 (coeffBound_C B1 b2)
  obtain ⟨z, hz, mz⟩ := sc hf hr2 bQ
  obtain ⟨g, hg, hgv⟩ := exists_isPresentedFunctionWithResidue_eq_eval_at_zero (κ := κ) (smallConstantsIdeal v e) F (fun _ : ρ => e') arg φ (Sum.elim E1 E2)
    (by rintro (j | b) d; exacts [mE1 j d, mE2 b d]) (z + C 1) 1 (by simpa using mz)
  have evm : ∀ P s Q', eval₂ (eval₂Hom (P.comp v.integer.subtype) s) (val P s) Q' =
      ev P s (map (map v.integer.subtype) Q') := fun P s Q' => by
    simp only [ev, coe_eval₂Hom (eval₂Hom P s), eval₂_map, eval₂Hom_comp_map]
  refine ⟨g, hg, fun P s gp => ?_⟩
  have hPf : P f ≠ 0 := (map_ne_zero _).2 hf
  rw [hgv _ (isAdmissible_smallConstantsIdeal_eval₂Hom gp) (Y P s) (hY P s gp), evm, map_add, hz]
  · simp only [map_add, map_mul, map_sub, map_one, eC, eval₂_C, eQ P s gp G sG, ← hfG, map_inv₀]
    field_simp; ring
  · rintro (j | b)
    · rw [evm, Sum.elim_inl, hE1, map_mul, eS P s gp, eC, eval₂_C, map_inv₀]
      simp only [Y, Sum.elim_inl]; ring
    · rw [evm, Sum.elim_inr, hE2, map_neg, eZ]; ring

end Desingularization.LogResolution.ThickLocalUniformization.GaussBounds

end ActionFactorization
