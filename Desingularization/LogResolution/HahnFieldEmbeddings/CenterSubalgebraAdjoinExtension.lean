module

public import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
public import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependenceOfGaussTuple
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria

@[expose] public section

section EvalAlongAlgHom

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ}

theorem norm_evalAlongAlgHom_lt_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ < 1) : ‖evalAlongAlgHom φ a p‖ < 1 := by
  rw [evalAlongAlgHom_eq_sum]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem norm_evalAlongAlgHom_le_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ ≤ 1) : ‖evalAlongAlgHom φ a p‖ ≤ 1 := by
  rw [evalAlongAlgHom_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem aevalOverSubalgebra_eq_evalAlongAlgHom (B : Subalgebra k Ω) (a : Fin N → Ω) (p : MvPolynomial (Fin N) B) :
    aevalOverSubalgebra B a p = evalAlongAlgHom (B.val) a p := by
  rw [aevalOverSubalgebra_apply, evalAlongAlgHom, coe_eval₂Hom]

theorem norm_aevalOverSubalgebra_lt_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖((p.coeff d : B) : Ω)‖ < 1) : ‖aevalOverSubalgebra B a p‖ < 1 := by
  rw [aevalOverSubalgebra_eq_evalAlongAlgHom]
  exact norm_evalAlongAlgHom_lt_one ha _ p h

theorem exists_norm_coeff_eq_one_of_norm_aeval_eq_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (p : MvPolynomial (Fin N) B) (h : ‖aevalOverSubalgebra B a p‖ = 1) :
    ∃ d, ‖((p.coeff d : B) : Ω)‖ = 1 := by
  by_contra hc
  push Not at hc
  have := norm_aevalOverSubalgebra_lt_one ha p fun d => lt_of_le_of_ne (hB1 _ (p.coeff d).2) (hc d)
  rw [h] at this
  exact lt_irrefl _ this

theorem norm_coeff_le_norm_evalAlongAlgHom {F : IntermediateField k Ω} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) F.val a 1)
    {B : Subalgebra k Ω} (φ : B →ₐ[k] Ω) (hφ : ∀ x, φ x ∈ F) (p : MvPolynomial (Fin N) B) (d : Fin N →₀ ℕ) :
    ‖φ (p.coeff d)‖ ≤ ‖evalAlongAlgHom φ a p‖ := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let φF : B →+* F := (φ : B →+* Ω).codRestrict F.toSubalgebra hφ
  have h := (Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hG).2 (MvPolynomial.map φF p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have hp : ‖∏ i, a i ^ d i‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_pow, ha1, one_pow]
  rw [hp, mul_one, show ((F.val : F →+* Ω).comp φF) = (φ : B →+* Ω) from RingHom.ext fun _ => rfl] at h
  exact h

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end EvalAlongAlgHom

section EvalAlongAlgHomCloseness

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ}

theorem exists_clear_denominators {B₀ R : Subalgebra k Ω} (a : Fin N → Ω) (ev : B₀ →ₐ[k] Ω) (pg : MvPolynomial (Fin N) R)
    (h : ∀ d, ∃ g h : B₀, ‖ev h‖ = 1 ∧ ((pg.coeff d : R) : Ω) = ev g / ev h) :
    ∃ (e : B₀) (p : MvPolynomial (Fin N) B₀), ‖ev e‖ = 1 ∧ evalAlongAlgHom ev a p = ev e * aevalOverSubalgebra R a pg := by
  classical
  choose g hd hh hgh using h
  set s := pg.support
  refine ⟨∏ d ∈ s, hd d, ∑ d ∈ s, monomial d (g d * ∏ d' ∈ s.erase d, hd d'), ?_, ?_⟩
  · rw [map_prod, norm_prod]; exact Finset.prod_eq_one fun d _ => hh d
  · rw [aevalOverSubalgebra_eq_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d hds => ?_
    rw [evalAlongAlgHom, eval₂Hom_monomial, Finsupp.prod]
    have h0 : ev (hd d) ≠ 0 := fun h0 => by
      have := hh d; rw [h0, norm_zero] at this; exact zero_ne_one this
    have e1 : ev (g d) = ((pg.coeff d : R) : Ω) * ev (hd d) := by rw [hgh d, div_mul_cancel₀ _ h0]
    have hp : ev (∏ d ∈ s, hd d) = ev (hd d) * ∏ d' ∈ s.erase d, ev (hd d') := by
      rw [map_prod, Finset.mul_prod_erase s (fun d' => ev (hd d')) hds]
    rw [hp]
    simp only [AlgHom.coe_toRingHom, RingHom.coe_coe, map_mul, map_prod, e1]
    ring

theorem norm_pow_sub_pow_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx) ih
    · rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)) h

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (x y : ι → Ω) (hx : ∀ i ∈ s, ‖x i‖ ≤ 1)
    (hy : ∀ i ∈ s, ‖y i‖ ≤ 1)
    (h : ∀ i ∈ s, ‖x i - y i‖ < 1) : ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x j - y j) * ∏ i ∈ s, y i := by ring
    rw [e]
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hx j (Finset.mem_insert_self _ _))) ih'
    · rw [norm_mul, norm_prod]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h j (Finset.mem_insert_self _ _))
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i hi => hy i (Finset.mem_insert_of_mem hi)

theorem norm_evalAlongAlgHom_sub_aeval_lt_one {B : Subalgebra k Ω} {a a' : Fin N → Ω} (ha1 : ∀ i, ‖a i‖ = 1)
    (haa : ∀ i, ‖a' i - a i‖ < 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalAlongAlgHom φ a' p - aevalOverSubalgebra B a p‖ < 1 := by
  have ha' : ∀ i, ‖a' i‖ = 1 := fun i => by
    rw [← ha1 i]; exact norm_eq_of_norm_sub_lt (by rw [ha1]; exact haa i)
  rw [evalAlongAlgHom_eq_sum, aevalOverSubalgebra_eq_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  have e : φ (p.coeff d) * ∏ i ∈ d.support, a' i ^ d i
      - ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i =
      (φ (p.coeff d) - ((p.coeff d : B) : Ω)) * ∏ i ∈ d.support, a' i ^ d i +
        ((p.coeff d : B) : Ω) * (∏ i ∈ d.support, a' i ^ d i - ∏ i ∈ d.support, a i ^ d i) := by
    ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, norm_prod_pow_eq_one ha', mul_one]; exact hφ _
  · rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB1 _ (p.coeff d).2)) ?_
    refine norm_prod_sub_prod_lt_one _ _ _ (fun i _ => by rw [norm_pow, ha']; simp)
      (fun i _ => by rw [norm_pow, ha1]; simp)
      fun i _ => norm_pow_sub_pow_lt_one (ha' i).le (ha1 i).le (haa i) _

theorem norm_evalAlongAlgHom_eq_one_of_close {B : Subalgebra k Ω} {a a' : Fin N → Ω} (ha1 : ∀ i, ‖a i‖ = 1)
    (haa : ∀ i, ‖a' i - a i‖ < 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖aevalOverSubalgebra B a p‖ = 1) : ‖evalAlongAlgHom φ a' p‖ = 1 := by
  rw [← h]; exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalAlongAlgHom_sub_aeval_lt_one ha1 haa hB1 φ hφ p)

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end EvalAlongAlgHomCloseness

section CenterSubalgebraAdjoinExtension

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a a' : Fin N → Ω} {B : Subalgebra k Ω}

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

theorem evalAlongAlgHom_div_eq_of_aeval_div_eq {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (haa : ∀ i, ‖a' i - a i‖ < 1)
    (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) {pg ph pg' ph' : MvPolynomial (Fin N) B}
    (hh : ‖aevalOverSubalgebra B a ph‖ = 1) (hh' : ‖aevalOverSubalgebra B a ph'‖ = 1)
    (he : aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph = aevalOverSubalgebra B a pg' / aevalOverSubalgebra B a ph') :
    evalAlongAlgHom φ a' pg / evalAlongAlgHom φ a' ph = evalAlongAlgHom φ a' pg' / evalAlongAlgHom φ a' ph' := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : aevalOverSubalgebra B a ph ≠ 0 := fun h => by
    rw [h, norm_zero] at hh
    exact zero_ne_one hh
  have h0' : aevalOverSubalgebra B a ph' ≠ 0 := fun h => by
    rw [h, norm_zero] at hh'
    exact zero_ne_one hh'
  have q0 : evalAlongAlgHom φ a' ph ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one_of_close ha1 haa hB1 φ hφ hh
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have q0' : evalAlongAlgHom φ a' ph' ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one_of_close ha1 haa hB1 φ hφ hh'
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [div_eq_div_iff h0 h0'] at he
  rw [div_eq_div_iff q0 q0']
  have key : pg * ph' = pg' * ph := aevalOverSubalgebra_injective hBL hG (by rw [map_mul, map_mul, he])
  rw [← map_mul, ← map_mul, key]

theorem exists_extension_to_centerSubalgebra_adjoin {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (haa : ∀ i, ‖a' i - a i‖ < 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) :
    ∃ P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω,
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
        (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a' pg / evalAlongAlgHom φ a' ph) ∧ (∀ f, ‖P f - f‖ < 1) := by
  classical
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let V : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) → Ω := fun f =>
    evalAlongAlgHom φ a' (Classical.choose (exists_eq_div_aevalOverSubalgebra f.2)) / evalAlongAlgHom φ a' (Classical.choose (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2)))
  have hV : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph →
      V f = evalAlongAlgHom φ a' pg / evalAlongAlgHom φ a' ph := by
    intro f pg ph hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2))
    exact evalAlongAlgHom_div_eq_of_aeval_div_eq hBL hB1 hG haa φ hφ hs.1 hh (hs.2.symm.trans hf)
  have n1 : ‖aevalOverSubalgebra B a 1‖ = 1 := by rw [map_one, norm_one]
  have nmul : ∀ {p q : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → ‖aevalOverSubalgebra B a q‖ = 1 →
      ‖aevalOverSubalgebra B a (p * q)‖ = 1 := fun hp hq => by rw [map_mul, norm_mul, hp, hq, one_mul]
  have ne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → aevalOverSubalgebra B a p ≠ 0 := fun hp h => by
    rw [h, norm_zero] at hp
    exact zero_ne_one hp
  have qne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → evalAlongAlgHom φ a' p ≠ 0 := fun hp h => by
    have := norm_evalAlongAlgHom_eq_one_of_close ha1 haa hB1 φ hφ hp
    rw [h, norm_zero] at this
    exact zero_ne_one this
  let P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 n1 (by rw [map_one, div_one]; rfl), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f * g) (pf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, map_mul, map_mul, div_mul_div_comm]), map_mul, map_mul,
          div_mul_div_comm]
      map_zero' := by
        rw [hV 0 0 1 n1 (by rw [map_zero, zero_div]; rfl), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f + g) (pf * qg + qf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne0 hqf) (ne0 hqg), map_add, map_mul, map_mul,
            map_mul]), div_add_div _ _ (qne0 hqf) (qne0 hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV _ (C (algebraMap k B c)) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_C]; rfl), map_one, div_one,
          evalAlongAlgHom_C, AlgHom.commutes] }
  refine ⟨P, fun f pg ph hh hf => hV f pg ph hh hf, fun f => ?_⟩
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
  show ‖V f - f‖ < 1
  rw [hV f pg ph hh hf, hf]
  have hq := norm_evalAlongAlgHom_eq_one_of_close ha1 haa hB1 φ hφ hh
  rw [div_sub_div _ _ (qne0 hh) (ne0 hh), norm_div, norm_mul, hq, hh, mul_one, div_one]
  have e : evalAlongAlgHom φ a' pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ a' ph * aevalOverSubalgebra B a pg =
      (evalAlongAlgHom φ a' pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph - (evalAlongAlgHom φ a' ph - aevalOverSubalgebra B a ph) * aevalOverSubalgebra B a pg := by ring
  rw [e]
  refine lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, hh, mul_one]
    exact norm_evalAlongAlgHom_sub_aeval_lt_one ha1 haa hB1 φ hφ pg
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_aevalOverSubalgebra_le_one ha1 hB1 pg))
      (norm_evalAlongAlgHom_sub_aeval_lt_one ha1 haa hB1 φ hφ ph)

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end CenterSubalgebraAdjoinExtension
