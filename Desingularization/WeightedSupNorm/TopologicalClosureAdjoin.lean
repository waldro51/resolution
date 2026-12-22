module

public import Desingularization.WeightedSupNorm.NewtonIteration
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Field.Ultra

@[expose] public section

section ClosedSubfieldAdjoin

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb]

theorem sup_closure_singleton_eq_adjoin (Kc : Subfield Kb) (θ : Kb) :
    (Kc ⊔ Subfield.closure {θ} : Subfield Kb) = (IntermediateField.adjoin Kc {θ}).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have hr : Set.range (algebraMap Kc Kb) = (Kc : Set Kb) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hr, Subfield.closure_eq]

noncomputable abbrev subfieldNontriviallyNormedField (Kc : Subfield Kb) (h : ∃ x ∈ Kc, 1 < ‖x‖) : NontriviallyNormedField Kc where
  __ := SubfieldClass.toNormedField Kc
  non_trivial := by obtain ⟨x, hx, h1⟩ := h; exact ⟨⟨x, hx⟩, h1⟩

instance instContinuousSMulSubfield (Kc : Subfield Kb) : ContinuousSMul Kc Kb :=
  ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩

theorem isClosed_of_finiteDimensional [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) (W : Submodule Kc Kb) [FiniteDimensional Kc W] :
    IsClosed (W : Set Kb) := by
  refine @Submodule.closed_of_finiteDimensional Kc Kb (subfieldNontriviallyNormedField Kc h) ?_ _ _ _ _ _ _ W ?_
  · letI := subfieldNontriviallyNormedField Kc h
    have hi : Isometry (Subtype.val : Kc → Kb) := Isometry.of_dist_eq fun x y => rfl
    rw [completeSpace_iff_isComplete_range hi.isUniformInducing]
    rw [Subtype.range_coe]
    exact hc.isComplete
  · assumption

theorem isClosed_sup_closure_of_isIntegral [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) {θ : Kb} (hθ : IsIntegral Kc θ) :
    IsClosed (((Kc ⊔ Subfield.closure {θ} : Subfield Kb)) : Set Kb) := by
  rw [sup_closure_singleton_eq_adjoin]
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule := this
  exact isClosed_of_finiteDimensional Kc hc h (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

end ClosedSubfieldAdjoin

section PolynomialNormBounds

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem norm_natCast_le_one (n : ℕ) : ‖(n : Kb)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one (R := Kb)).1 inferInstance n

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Kb) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 h

theorem norm_eval_le_of_coeff_le (g : Kb[X]) {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ i, ‖g.coeff i‖ ≤ ε) {y : Kb}
    (hy : ‖y‖ ≤ 1) : ‖g.eval y‖ ≤ ε := by
  rw [eval_eq_sum_range]
  refine norm_sum_le_of_forall_le _ _ hε fun i _ => ?_
  rw [norm_mul, norm_pow]
  calc ‖g.coeff i‖ * ‖y‖ ^ i ≤ ε * 1 := by
        gcongr
        · exact hg i
        · exact pow_le_one₀ (norm_nonneg _) hy
    _ = ε := mul_one ε

theorem norm_eval_derivative_le_of_coeff_le (g : Kb[X]) {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ i, ‖g.coeff i‖ ≤ ε) {y : Kb}
    (hy : ‖y‖ ≤ 1) : ‖g.derivative.eval y‖ ≤ ε := by
  refine norm_eval_le_of_coeff_le _ hε (fun i => ?_) hy
  rw [coeff_derivative, norm_mul]
  have : ‖((i : Kb) + 1)‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one (Kb := Kb) (i + 1)
  calc ‖g.coeff (i + 1)‖ * ‖(i : Kb) + 1‖ ≤ ε * 1 := by
        gcongr
        · exact hg _
    _ = ε := mul_one ε

theorem norm_le_one_of_isRoot_monic (f : Kb[X]) (hm : f.Monic) (hf : ∀ i, ‖f.coeff i‖ ≤ 1) {x : Kb}
    (hx : f.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hx1
  push Not at hx1
  set n := f.natDegree
  have hsplit : f.eval x = x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    rw [hsplit, this] at hx; simp at hx
  have hrest : ‖∑ i ∈ Finset.range n, f.coeff i * x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    refine norm_sum_le_of_forall_le _ _ (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc ‖f.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) := by
          gcongr
          · exact hf i
          · exact hx1.le
      _ = _ := one_mul _
  have hlt : ‖x‖ ^ (n - 1) < ‖x ^ n‖ := by
    rw [norm_pow]; exact pow_lt_pow_right₀ hx1 (by omega)
  have := norm_eq_of_norm_sub_lt (a := x ^ n + ∑ i ∈ Finset.range n, f.coeff i * x ^ i) (b := x ^ n)
    (by rw [add_sub_cancel_left]; exact lt_of_le_of_lt hrest hlt)
  rw [← hsplit, hx, norm_zero] at this
  have h0 : (0 : ℝ) < ‖x ^ n‖ := lt_of_le_of_lt (by positivity) hlt
  linarith

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

end PolynomialNormBounds

section ScaledSimpleRoot

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem scaleRoots_comp_C_mul_X (μ : Kb[X]) (c : Kb) :
    (scaleRoots μ c).comp (C c * X) = C (c ^ μ.natDegree) * μ := by
  ext i
  rw [comp_C_mul_X_coeff, coeff_scaleRoots, coeff_C_mul]
  by_cases h : i ≤ μ.natDegree
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem exists_mul_simpleRoot_monic_integral (Kc : Subfield Kb) (hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r)
    (θ₀ : Kb) (hsep : IsSeparable Kc θ₀) :
    ∃ c ∈ Kc, c ≠ 0 ∧ ∃ f : Kb[X], f.Monic ∧ (∀ i, f.coeff i ∈ Kc ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (c * θ₀) = 0 ∧ f.derivative.eval (c * θ₀) ≠ 0 := by
  set μ := (minpoly Kc θ₀).map (algebraMap Kc Kb) with hμ
  have hμm : μ.Monic := (minpoly.monic hsep.isIntegral).map _
  have hμθ : μ.eval θ₀ = 0 := by rw [hμ, eval_map_algebraMap]; exact minpoly.aeval _ _
  have hμ' : μ.derivative.eval θ₀ ≠ 0 := by
    rw [hμ, derivative_map, eval_map_algebraMap]
    exact (show (minpoly Kc θ₀).Separable from hsep).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hμK : ∀ i, μ.coeff i ∈ Kc := fun i => by
    rw [hμ, coeff_map]; exact ((minpoly Kc θ₀).coeff i).2
  set n := μ.natDegree
  set M : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), ‖μ.coeff i‖ with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖μ.coeff i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hM0 : 0 < M := by linarith
  have hμM : ∀ i, ‖μ.coeff i‖ ≤ M := by
    intro i
    by_cases h : i ≤ n
    · have := Finset.single_le_sum (f := fun i => ‖μ.coeff i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      exact le_trans this (by linarith)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; linarith
  obtain ⟨c, hcK, hc0, hcM⟩ := hsmall (1 / M) (by positivity)
  have hc1 : ‖c‖ ≤ 1 := hcM.trans (by rw [div_le_one hM0]; exact hM1)
  refine ⟨c, hcK, hc0, scaleRoots μ c, (monic_scaleRoots_iff c).2 hμm, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_scaleRoots]; exact Kc.mul_mem (hμK i) (Kc.pow_mem hcK _)
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    by_cases h : i < n
    · have hp : ‖c‖ ^ (n - i) ≤ ‖c‖ := pow_le_of_le_one (norm_nonneg _) hc1 (by omega)
      calc ‖μ.coeff i‖ * ‖c‖ ^ (n - i) ≤ M * ‖c‖ := by
            apply mul_le_mul (hμM i) hp (by positivity) (by positivity)
        _ ≤ M * (1 / M) := by gcongr
        _ = 1 := by field_simp
    · by_cases h' : i = n
      · rw [h', hμm.coeff_natDegree, Nat.sub_self]; simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · rw [scaleRoots_eval_mul, hμθ, mul_zero]
  · intro h0
    have e := congrArg (fun q => q.eval θ₀) (congrArg derivative (scaleRoots_comp_C_mul_X μ c))
    simp only [derivative_comp, derivative_C_mul, derivative_X, eval_mul, eval_C,
      eval_comp, eval_X, eval_one, mul_one] at e
    rw [h0, mul_zero] at e
    exact hμ' ((mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hc0))

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

end ScaledSimpleRoot

section SeparableApproximation

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem sup_closure_eq_of_mem_of_mem (Kc : Subfield Kb) {θ θ' : Kb} (h1 : θ' ∈ Kc ⊔ Subfield.closure {θ})
    (h2 : θ ∈ Kc ⊔ Subfield.closure {θ'}) :
    Kc ⊔ Subfield.closure {θ'} = Kc ⊔ Subfield.closure {θ} :=
  le_antisymm (sup_le le_sup_left (Subfield.closure_le.2 (Set.singleton_subset_iff.2 h1)))
    (sup_le le_sup_left (Subfield.closure_le.2 (Set.singleton_subset_iff.2 h2)))

theorem mem_sup_closure_self (Kc : Subfield Kb) (θ : Kb) : θ ∈ Kc ⊔ Subfield.closure {θ} :=
  (le_sup_right : Subfield.closure {θ} ≤ Kc ⊔ Subfield.closure {θ}) (Subfield.subset_closure rfl)

theorem mem_sup_closure_of_mem (Kc : Subfield Kb) (θ : Kb) {x : Kb} (hx : x ∈ Kc) :
    x ∈ Kc ⊔ Subfield.closure {θ} := (le_sup_left : Kc ≤ Kc ⊔ Subfield.closure {θ}) hx

theorem isIntegral_of_mem_sup_closure (Kc : Subfield Kb) {θ : Kb} (hθ : IsIntegral Kc θ) {x : Kb}
    (hx : x ∈ Kc ⊔ Subfield.closure {θ}) : IsIntegral Kc x := by
  rw [sup_closure_singleton_eq_adjoin] at hx
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ
  have := (Algebra.IsIntegral.isIntegral (R := Kc)
    (⟨x, hx⟩ : IntermediateField.adjoin Kc {θ})).algebraMap (B := Kb)
  simpa using this

theorem sup_closure_mul_eq (Kc : Subfield Kb) {c : Kb} (hc : c ∈ Kc) (hc0 : c ≠ 0) (θ : Kb) :
    Kc ⊔ Subfield.closure {c * θ} = Kc ⊔ Subfield.closure {θ} := by
  apply sup_closure_eq_of_mem_of_mem
  · exact Subfield.mul_mem _ (mem_sup_closure_of_mem Kc θ hc) (mem_sup_closure_self Kc θ)
  · have e : θ = c⁻¹ * (c * θ) := by field_simp
    have h := Subfield.mul_mem _ (mem_sup_closure_of_mem Kc (c * θ) (Kc.inv_mem hc))
      (mem_sup_closure_self Kc (c * θ))
    rwa [← e] at h

theorem isSeparable_of_isSimpleRoot (L : Subfield Kb) (f : Kb[X]) (hf : ∀ i, f.coeff i ∈ L) {x : Kb}
    (h0 : f.eval x = 0) (h1 : f.derivative.eval x ≠ 0) : IsSeparable L x := by
  have hl : f ∈ lifts (algebraMap L Kb) :=
    (lifts_iff_coeff_lifts (f := algebraMap L Kb) f).2 fun n => ⟨⟨_, hf n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts f).1 hl
  have hq0 : aeval x q = 0 := by rw [← eval_map_algebraMap, hq, h0]
  have hf0 : f ≠ 0 := by rintro rfl; simp at h1
  have hqne : q ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hq; exact hf0 hq.symm
  have hint : IsIntegral L x := (show IsAlgebraic L x from ⟨q, hqne, hq0⟩).isIntegral
  obtain ⟨r, hr⟩ := minpoly.dvd L x hq0
  have hm : (minpoly L x).derivative ≠ 0 := by
    intro hd
    have e : f.derivative = ((minpoly L x).map (algebraMap L Kb)).derivative *
        r.map (algebraMap L Kb) +
        (minpoly L x).map (algebraMap L Kb) * (r.map (algebraMap L Kb)).derivative := by
      rw [← hq, hr, Polynomial.map_mul, derivative_mul]
    rw [derivative_map, hd, Polynomial.map_zero, zero_mul, zero_add] at e
    apply h1
    rw [e, eval_mul, eval_map_algebraMap, minpoly.aeval, zero_mul]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hm

theorem exists_integral_poly_approx (Kc L : Subfield Kb)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε) (f : Kb[X])
    (hf : ∀ i, f.coeff i ∈ Kc ∧ ‖f.coeff i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ f₁ : Kb[X], (∀ i, f₁.coeff i ∈ L ∧ ‖f₁.coeff i‖ ≤ 1) ∧ ∀ i, ‖(f₁ - f).coeff i‖ ≤ ε := by
  have hb : ∀ i, ∃ y ∈ L, ‖f.coeff i - y‖ < ε := fun i => hdense _ (hf i).1 ε hε
  choose b hbL hbε using hb
  set n := f.natDegree
  refine ⟨∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i, fun i => ?_, fun i => ?_⟩ <;>
    simp only [coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
  · split_ifs with h
    · refine ⟨hbL i, ?_⟩
      have e : b i = f.coeff i + -(f.coeff i - b i) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf i).2 ?_)
      rw [norm_neg]; exact (hbε i).le.trans hε1
    · simp [L.zero_mem]
  · split_ifs with h
    · rw [← norm_neg, neg_sub]; exact (hbε i).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp; exact hε.le

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

end SeparableApproximation

section DenseSeparableGenerator

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem exists_one_lt_norm_of_small (Kc : Subfield Kb) (hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r) :
    ∃ x ∈ Kc, 1 < ‖x‖ := by
  obtain ⟨c, hc, hc0, hc2⟩ := hsmall (1 / 2) (by norm_num)
  refine ⟨c⁻¹, Kc.inv_mem hc, ?_⟩
  rw [norm_inv]
  have : 0 < ‖c‖ := norm_pos_iff.2 hc0
  rw [lt_inv_comm₀ (by norm_num) this]; linarith

theorem exists_isSeparable_generator_of_dense [CompleteSpace Kb] (Kc L : Subfield Kb) (hLc : L ≤ Kc) (hc : IsClosed (Kc : Set Kb))
    (hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε) (θ₀ : Kb) (hsep : IsSeparable Kc θ₀) :
    ∃ θ₁ : Kb, IsSeparable L θ₁ ∧
      Kc ⊔ Subfield.closure {θ₁} = Kc ⊔ Subfield.closure {θ₀} := by
  have hnt := exists_one_lt_norm_of_small Kc hsmall
  obtain ⟨c, hcK, hc0, f, hfm, hfc, hfθ, hf'θ⟩ := exists_mul_simpleRoot_monic_integral Kc hsmall θ₀ hsep
  set θ := c * θ₀ with hθdef
  have hK1 : Kc ⊔ Subfield.closure {θ} = Kc ⊔ Subfield.closure {θ₀} := sup_closure_mul_eq Kc hcK hc0 θ₀
  have hf1 : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => (hfc i).2
  have hθ1 : ‖θ‖ ≤ 1 := norm_le_one_of_isRoot_monic f hfm hf1 hfθ
  set d := ‖f.derivative.eval θ‖ with hd
  have d0 : 0 < d := norm_pos_iff.2 hf'θ
  have d1 : d ≤ 1 := norm_eval_derivative_le_one f hf1 hθ1
  set ε := d ^ 2 / 2 with hε
  have ε0 : 0 < ε := by positivity
  have εd2 : ε < d ^ 2 := by rw [hε]; linarith [pow_pos d0 2]
  have εd : ε < d := by rw [hε]; nlinarith
  have ε1 : ε ≤ 1 := by linarith
  obtain ⟨f₁, hf₁c, hg⟩ := exists_integral_poly_approx Kc L hdense f hfc ε0 ε1
  have hf₁1 : ∀ i, ‖f₁.coeff i‖ ≤ 1 := fun i => (hf₁c i).2
  set g := f₁ - f with hgdef
  have gev : ∀ y : Kb, ‖y‖ ≤ 1 → ‖f₁.eval y - f.eval y‖ ≤ ε := fun y hy => by
    have := norm_eval_le_of_coeff_le g ε0.le hg hy; rwa [hgdef, eval_sub] at this
  have gdv : ∀ y : Kb, ‖y‖ ≤ 1 → ‖f₁.derivative.eval y - f.derivative.eval y‖ ≤ ε := fun y hy => by
    have := norm_eval_derivative_le_of_coeff_le g ε0.le hg hy; rwa [hgdef, derivative_sub, eval_sub] at this
  have hθint : IsIntegral Kc θ := isIntegral_of_mem_sup_closure Kc hsep.isIntegral (hK1 ▸ mem_sup_closure_self Kc θ)
  have hK1c : IsClosed ((Kc ⊔ Subfield.closure {θ} : Subfield Kb) : Set Kb) := isClosed_sup_closure_of_isIntegral Kc hc hnt hθint
  have hf₁d : ‖f₁.derivative.eval θ‖ = d := norm_eq_of_norm_sub_lt (lt_of_le_of_lt (gdv θ hθ1) εd)
  have hf₁θ : ‖f₁.eval θ‖ < ‖f₁.derivative.eval θ‖ ^ 2 := by
    rw [hf₁d]
    have := gev θ hθ1; rw [hfθ, sub_zero] at this; linarith
  obtain ⟨θ₁, hθ₁K, hθ₁0, hθ₁θ, hθ₁d, hθ₁1⟩ := exists_root_of_norm_eval_lt_sq _ hK1c f₁ hf₁1
    (fun i => mem_sup_closure_of_mem Kc θ (hLc (hf₁c i).1)) θ hθ1 (mem_sup_closure_self Kc θ) hf₁θ
  rw [hf₁d] at hθ₁θ hθ₁d
  have hθ₁int : IsIntegral Kc θ₁ := isIntegral_of_mem_sup_closure Kc hθint hθ₁K
  have hK2c : IsClosed ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb) :=
    isClosed_sup_closure_of_isIntegral Kc hc hnt hθ₁int
  have hfd1 : ‖f.derivative.eval θ₁‖ = d := by
    rw [← hθ₁d]
    refine norm_eq_of_norm_sub_lt ?_
    rw [← norm_neg, neg_sub, hθ₁d]; exact lt_of_le_of_lt (gdv θ₁ hθ₁1) εd
  have hfθ₁ : ‖f.eval θ₁‖ < ‖f.derivative.eval θ₁‖ ^ 2 := by
    rw [hfd1]
    have := gev θ₁ hθ₁1; rw [hθ₁0, zero_sub, norm_neg] at this; linarith
  obtain ⟨θ₂, hθ₂K, hθ₂0, hθ₂θ, -, -⟩ := exists_root_of_norm_eval_lt_sq _ hK2c f hf1
    (fun i => mem_sup_closure_of_mem Kc θ₁ (hfc i).1) θ₁ hθ₁1 (mem_sup_closure_self Kc θ₁) hfθ₁
  rw [hfd1] at hθ₂θ
  have heq : θ = θ₂ := by
    refine eq_of_roots_near_of_norm_eval_derivative f hf1 hθ1 hfθ hθ₂0 (by rw [sub_self, norm_zero]; exact d0) ?_
    have e : θ₂ - θ = (θ₂ - θ₁) + (θ₁ - θ) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hθ₂θ hθ₁θ)
  refine ⟨θ₁, isSeparable_of_isSimpleRoot L f₁ (fun i => (hf₁c i).1) hθ₁0 ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at hθ₁d; linarith
  · rw [← hK1]
    exact sup_closure_eq_of_mem_of_mem Kc hθ₁K (heq ▸ hθ₂K)

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

end DenseSeparableGenerator

section TopologicalClosureAdjoin

open Polynomial Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem sup_closure_eq_adjoin (K : Subfield Kb) (S : Set Kb) :
    (K ⊔ Subfield.closure S : Subfield Kb) = (IntermediateField.adjoin K S).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union]
  congr 1
  have : Set.range (algebraMap K Kb) = (K : Set Kb) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  rw [this, Subfield.closure_eq]

theorem exists_mul_aeval_eq_aeval {e : ℕ} (K : Subfield Kb) (s : Fin e → Kb) {x : Kb}
    (hx : x ∈ (K ⊔ Subfield.closure (Set.range s) : Subfield Kb)) :
    ∃ P Q : MvPolynomial (Fin e) K, MvPolynomial.aeval s Q ≠ 0 ∧
      x * MvPolynomial.aeval s Q = MvPolynomial.aeval s P := by
  rw [sup_closure_eq_adjoin] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨P, rfl⟩ := ha
  obtain ⟨Q, rfl⟩ := hb
  by_cases hQ : MvPolynomial.aeval s Q = 0
  · refine ⟨0, 1, by simp, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ ⊢
    rw [hQ, div_zero, zero_mul, map_zero]
  · refine ⟨P, Q, hQ, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ ⊢
    field_simp

theorem exists_common_denominator {e r : ℕ} (K : Subfield Kb) (s : Fin e → Kb) (c : Fin r → Kb)
    (hc : ∀ i, c i ∈ (K ⊔ Subfield.closure (Set.range s) : Subfield Kb)) :
    ∃ (Q : MvPolynomial (Fin e) K) (A : Fin r → MvPolynomial (Fin e) K),
      MvPolynomial.aeval s Q ≠ 0 ∧ ∀ i, c i * MvPolynomial.aeval s Q = MvPolynomial.aeval s (A i) := by
  choose P Q hQ hPQ using fun i => exists_mul_aeval_eq_aeval K s (hc i)
  classical
  refine ⟨∏ i, Q i, fun i => P i * ∏ k ∈ Finset.univ.erase i, Q k, ?_, fun i => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hQ i
  · rw [map_prod, map_mul, map_prod, ← hPQ i, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring

theorem norm_aeval_le {e : ℕ} (K : Subfield Kb) (s : Fin e → Kb) (hs : ∀ i, ‖s i‖ ≤ 1)
    (A : MvPolynomial (Fin e) K) {B : ℝ} (hB : 0 ≤ B) (hA : ∀ I, ‖((A.coeff I : K) : Kb)‖ ≤ B) :
    ‖MvPolynomial.aeval s A‖ ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine norm_sum_le_of_forall_le _ _ hB fun I _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ∏ i, ‖s i ^ I i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs i)
  calc ‖algebraMap K Kb (A.coeff I)‖ * ∏ i, ‖s i ^ I i‖ ≤ B * 1 := by
        gcongr
        · exact hA I
    _ = B := mul_one B

theorem aeval_mem_sup_closure_range {e : ℕ} (K : Subfield Kb) (s : Fin e → Kb) (A : MvPolynomial (Fin e) K) :
    MvPolynomial.aeval s A ∈ (K ⊔ Subfield.closure (Set.range s) : Subfield Kb) := by
  rw [sup_closure_eq_adjoin]
  have : MvPolynomial.aeval s A ∈ Algebra.adjoin K (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨A, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin K _ this

theorem sup_closure_eq_closure_sup_closure_insert {e : ℕ} (K'' Kc : Subfield Kb) (s : Fin e → Kb) (θ₁ : Kb)
    (hKc : (Kc : Set Kb) = closure ((K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb) : Set Kb))
    (hcl : IsClosed ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb)) :
    ((Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) : Set Kb) =
      closure ((K'' ⊔ Subfield.closure (insert θ₁ (Set.range s)) : Subfield Kb) : Set Kb) := by
  set L := (K'' ⊔ Subfield.closure (Set.range s) : Subfield Kb)
  set F := (K'' ⊔ Subfield.closure (insert θ₁ (Set.range s)) : Subfield Kb)
  have hLF : L ≤ F := sup_le_sup_left (Subfield.closure_mono (Set.subset_insert _ _)) _
  have hθF : θ₁ ∈ F := (le_sup_right : Subfield.closure _ ≤ F) (Subfield.subset_closure (Set.mem_insert _ _))
  have hLKc : L ≤ Kc := fun x hx => by rw [← SetLike.mem_coe, hKc]; exact subset_closure hx
  apply le_antisymm
  · show (Kc ⊔ Subfield.closure {θ₁} : Subfield Kb) ≤ F.topologicalClosure
    refine sup_le (fun x hx => ?_) (Subfield.closure_le.2 (Set.singleton_subset_iff.2
      (F.le_topologicalClosure hθF)))
    rw [← SetLike.mem_coe, hKc] at hx
    exact closure_mono (fun y hy => hLF hy) hx
  · refine closure_minimal (fun x hx => ?_) hcl
    have hFK : F ≤ Kc ⊔ Subfield.closure {θ₁} := by
      refine sup_le (fun y hy => mem_sup_closure_of_mem Kc θ₁ (hLKc ((le_sup_left : K'' ≤ L) hy)))
        (Subfield.closure_le.2 fun y hy => ?_)
      rcases hy with rfl | ⟨i, rfl⟩
      · exact mem_sup_closure_self Kc _
      · exact mem_sup_closure_of_mem Kc θ₁ (hLKc ((le_sup_right : Subfield.closure _ ≤ L)
          (Subfield.subset_closure ⟨i, rfl⟩)))
    exact hFK hx

end Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions

end TopologicalClosureAdjoin
