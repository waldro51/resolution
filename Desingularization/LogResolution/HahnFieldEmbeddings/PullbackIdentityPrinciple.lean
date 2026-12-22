module

public import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
public import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependenceOfGaussTuple
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
public import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
public import Desingularization.LogResolution.StableChartRefinement.NormOnCenterRing
public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraExtension
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PresentedFunction

@[expose] public section

section CenterSubalgebraAdjoinExtension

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
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)

theorem norm_evalAlongAlgHom_le_one {B : Subalgebra k Ω} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1) (φ : B →ₐ[k] Ω)
    (p : MvPolynomial (Fin N) B) (h : ∀ d, ‖φ (p.coeff d)‖ ≤ 1) : ‖evalAlongAlgHom φ a p‖ ≤ 1 := by
  rw [evalAlongAlgHom_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => by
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
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i hi => hy i (Finset.mem_insert_of_mem hi)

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

end CenterSubalgebraAdjoinExtension

section ExtensionData

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure ExtensionData (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] where
  L₁ : IntermediateField k Ω
  M : ℕ
  d : Fin M → Ω
  d0 : Fin M → Ω
  σ : L₁ →ₐ[k] Ω
  F : IntermediateField k Ω
  C : ValuationChart (normValuation Ω) F
  B₀ : Subalgebra k Ω
  hGd : IsGaussTuple (normValuation Ω) L₁.val d 1
  hGd0 : IsGaussTuple (normValuation Ω) F.val d0 1
  hσF : ∀ x, σ x ∈ F
  hFσ : ∀ y ∈ F, ∃ x, σ x = y
  hB₀L : ∀ x ∈ B₀, x ∈ L₁
  hB₀1 : ∀ x ∈ B₀, ‖x‖ ≤ 1
  hσB : ∀ x : L₁, (x : Ω) ∈ B₀ → ‖σ x‖ ≤ 1 ∧ (‖(x : Ω)‖ < 1 → ‖σ x‖ < 1)
  hCB : ∀ x : L₁, (x : Ω) ∈ B₀ → σ x ∈ C.R
  hCR : ∀ y ∈ C.R, ∃ g h : L₁, (g : Ω) ∈ B₀ ∧ (h : Ω) ∈ B₀ ∧ ‖σ h‖ = 1 ∧ y = σ g / σ h

namespace ExtensionData
variable (D : ExtensionData k Ω)

theorem baseSubalgebra_le_sourceField : D.B₀ ≤ D.L₁.toSubalgebra := fun x hx => D.hB₀L x hx

def embeddingOnBase : D.B₀ →ₐ[k] Ω := D.σ.comp (Subalgebra.inclusion D.baseSubalgebra_le_sourceField)

theorem embeddingOnBase_apply (b : D.B₀) : D.embeddingOnBase b = D.σ ⟨b, D.hB₀L b b.2⟩ := rfl

theorem norm_gaussVars : ∀ i, ‖D.d i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd
theorem norm_targetGaussVars : ∀ i, ‖D.d0 i‖ = 1 := norm_eq_one_of_isGaussTuple D.hGd0

theorem injective_eval₂Hom_targetGaussVars : Function.Injective (eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0) := by
  let σF : D.L₁ →+* D.F := (D.σ : D.L₁ →+* Ω).codRestrict D.F.toSubalgebra D.hσF
  have hF : Function.Injective σF := σF.injective
  have e : ∀ q, eval₂Hom (D.σ : D.L₁ →+* Ω) D.d0 q = eval₂Hom (D.F.val : D.F →+* Ω) D.d0 (map σF q) := by
    intro q; simp only [coe_eval₂Hom, eval₂_map]; rfl
  intro p q hpq
  rw [e, e] at hpq
  exact map_injective σF hF (PushedPoint.eval₂Hom_injective_of_isGaussTuple D.hGd0 (fun _ => one_pos) hpq)

theorem exists_algHom_extending_embedding : ∃ Q : adjoinTuple D.L₁ D.d →ₐ[k] Ω, (∀ x : D.L₁, Q (IntermediateField.inclusion le_sup_left x) = D.σ x) ∧
    ∀ i, Q ⟨D.d i, PushedPoint.mem_adjoinTuple D.L₁ D.d i⟩ = D.d0 i :=
  PushedPoint.exists_extend_algHom_adjoinTuple_of_injective D.σ (PushedPoint.eval₂Hom_injective_of_isGaussTuple D.hGd (fun _ => one_pos)) D.injective_eval₂Hom_targetGaussVars

def extendedEmbedding : adjoinTuple D.L₁ D.d →ₐ[k] Ω := Classical.choose D.exists_algHom_extending_embedding

theorem extendedEmbedding_apply_of_eq_coe (x : D.L₁) (y : adjoinTuple D.L₁ D.d) (h : (y : Ω) = x) : D.extendedEmbedding y = D.σ x := by
  have := (Classical.choose_spec D.exists_algHom_extending_embedding).1 x
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedEmbedding_apply_of_eq_gaussVars (i) (y : adjoinTuple D.L₁ D.d) (h : (y : Ω) = D.d i) : D.extendedEmbedding y = D.d0 i := by
  have := (Classical.choose_spec D.exists_algHom_extending_embedding).2 i
  rw [← this]; congr 1; exact Subtype.ext h

theorem extendedEmbedding_injective : Function.Injective D.extendedEmbedding := D.extendedEmbedding.toRingHom.injective

def evalGaussVars : MvPolynomial (Fin D.M) D.B₀ →+* adjoinTuple D.L₁ D.d :=
  eval₂Hom ((IntermediateField.inclusion (le_sup_left : D.L₁ ≤ adjoinTuple D.L₁ D.d) : D.L₁ →+* adjoinTuple D.L₁ D.d).comp
    (Subalgebra.inclusion D.baseSubalgebra_le_sourceField : D.B₀ →+* D.L₁)) fun i => ⟨D.d i, PushedPoint.mem_adjoinTuple D.L₁ D.d i⟩

theorem coe_evalGaussVars (p : MvPolynomial (Fin D.M) D.B₀) : ((D.evalGaussVars p : adjoinTuple D.L₁ D.d) : Ω) = aevalOverSubalgebra D.B₀ D.d p := by
  have : ((adjoinTuple D.L₁ D.d).val : adjoinTuple D.L₁ D.d →+* Ω).comp D.evalGaussVars = (aevalOverSubalgebra D.B₀ D.d : MvPolynomial (Fin D.M) D.B₀ →+* Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro b; simp [evalGaussVars, aevalOverSubalgebra_C]; rfl
    · intro i; simp [evalGaussVars, aevalOverSubalgebra_X]
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

theorem extendedEmbedding_evalGaussVars (p : MvPolynomial (Fin D.M) D.B₀) : D.extendedEmbedding (D.evalGaussVars p) = evalAlongAlgHom D.embeddingOnBase D.d0 p := by
  have : (D.extendedEmbedding : adjoinTuple D.L₁ D.d →+* Ω).comp D.evalGaussVars = evalAlongAlgHom D.embeddingOnBase D.d0 := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.coe_comp, Function.comp_apply, evalGaussVars, eval₂Hom_C, evalAlongAlgHom_C]
      exact D.extendedEmbedding_apply_of_eq_coe _ _ rfl
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, evalGaussVars, eval₂Hom_X', evalAlongAlgHom_X]
      exact D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl
  exact congrArg (fun g : MvPolynomial (Fin D.M) D.B₀ →+* Ω => g p) this

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end ExtensionData

section PullbackSubalgebraMembership

section PullbackSubalgebra

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ExtensionData
variable (D : ExtensionData k Ω)

def pullbackSubalgebra : Subalgebra k Ω := ((centerSubalgebraSupAdjoin D.C D.d0).comap D.extendedEmbedding).map (adjoinTuple D.L₁ D.d).val

theorem mem_pullbackSubalgebra_iff {x : Ω} : x ∈ D.pullbackSubalgebra ↔ ∃ h : x ∈ adjoinTuple D.L₁ D.d, D.extendedEmbedding ⟨x, h⟩ ∈ centerSubalgebraSupAdjoin D.C D.d0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨x, h⟩, hy, rfl⟩

theorem pullbackSubalgebra_le_adjoinTuple : D.pullbackSubalgebra ≤ (adjoinTuple D.L₁ D.d).toSubalgebra := fun _ hx => (D.mem_pullbackSubalgebra_iff.1 hx).1

def embeddingOnPullback : D.pullbackSubalgebra →ₐ[k] Ω := D.extendedEmbedding.comp (Subalgebra.inclusion D.pullbackSubalgebra_le_adjoinTuple)

theorem embeddingOnPullback_apply (f : D.pullbackSubalgebra) : D.embeddingOnPullback f = D.extendedEmbedding ⟨f, D.pullbackSubalgebra_le_adjoinTuple f.2⟩ := rfl

theorem embeddingOnPullback_mem_centerSubalgebraAdjoin (f : D.pullbackSubalgebra) : D.embeddingOnPullback f ∈ centerSubalgebraSupAdjoin D.C D.d0 := (D.mem_pullbackSubalgebra_iff.1 f.2).2

theorem mem_targetField_of_mem_centerRing {y : Ω} (hy : y ∈ D.C.R) : y ∈ D.F := MonomialElements.mem_of_mem_centerRing D.C hy

theorem norm_le_one_of_mem_centerRing : ∀ y ∈ D.C.R, ‖y‖ ≤ 1 := Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.norm_le_one_of_mem_centerRing D.C

theorem norm_evalAlongAlgHom_lt_one_of_norm_aeval_lt_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖aevalOverSubalgebra D.B₀ D.d q‖ < 1) :
    ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ < 1 :=
  norm_evalAlongAlgHom_lt_one (fun i => (D.norm_targetGaussVars i).le) D.embeddingOnBase q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).2
      (lt_of_le_of_lt (norm_coeff_le_norm_aevalOverSubalgebra D.hB₀L D.hGd q α) h)

theorem norm_evalAlongAlgHom_le_one (q : MvPolynomial (Fin D.M) D.B₀) : ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ ≤ 1 :=
  Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom.norm_evalAlongAlgHom_le_one (fun i => (D.norm_targetGaussVars i).le) D.embeddingOnBase q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).1

theorem norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ = 1) :
    ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1 :=
  le_antisymm (norm_aevalOverSubalgebra_le_one D.norm_gaussVars D.hB₀1 q) (not_lt.1 fun hl => by
    have := D.norm_evalAlongAlgHom_lt_one_of_norm_aeval_lt_one q hl
    rw [h] at this
    exact lt_irrefl _ this)

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem exists_fraction_of_extendedEmbedding_mem (x : adjoinTuple D.L₁ D.d) (hx : D.extendedEmbedding x ∈ centerSubalgebraSupAdjoin D.C D.d0) : ∃ p q : MvPolynomial (Fin D.M) D.B₀,
    ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ = 1 ∧ (x : Ω) = aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q ∧
      D.extendedEmbedding x = evalAlongAlgHom D.embeddingOnBase D.d0 p / evalAlongAlgHom D.embeddingOnBase D.d0 q := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_div_aevalOverSubalgebra hx
  have hc : ∀ (pp : MvPolynomial (Fin D.M) D.C.R) α, ∃ g h : D.B₀, ‖D.embeddingOnBase h‖ = 1 ∧
      ((pp.coeff α : D.C.R) : Ω) = D.embeddingOnBase g / D.embeddingOnBase h := by
    intro pp α
    obtain ⟨g, h, hg, hh, h1, e⟩ := D.hCR _ (pp.coeff α).2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, h1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_clear_denominators D.d0 D.embeddingOnBase pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_clear_denominators D.d0 D.embeddingOnBase ph (hc ph)
  have hq' : evalAlongAlgHom D.embeddingOnBase D.d0 (q * MvPolynomial.C e1) = D.embeddingOnBase e2 * aevalOverSubalgebra D.C.R D.d0 ph * D.embeddingOnBase e1 := by
    rw [map_mul, hq, evalAlongAlgHom_C]
  have hp' : evalAlongAlgHom D.embeddingOnBase D.d0 (p * MvPolynomial.C e2) = D.embeddingOnBase e1 * aevalOverSubalgebra D.C.R D.d0 pg * D.embeddingOnBase e2 := by
    rw [map_mul, hp, evalAlongAlgHom_C]
  have hn : ‖evalAlongAlgHom D.embeddingOnBase D.d0 (q * MvPolynomial.C e1)‖ = 1 := by
    rw [hq', norm_mul, norm_mul, he1, he2, hh]
    simp
  have hΨ : D.extendedEmbedding x = evalAlongAlgHom D.embeddingOnBase D.d0 (p * MvPolynomial.C e2) /
      evalAlongAlgHom D.embeddingOnBase D.d0 (q * MvPolynomial.C e1) := by
    rw [hp', hq', he]
    have := ne_zero_of_norm_eq_one he1
    have := ne_zero_of_norm_eq_one he2
    have := ne_zero_of_norm_eq_one hh
    field_simp
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, hn, ?_, hΨ⟩
  have hA : D.extendedEmbedding (x * D.evalGaussVars (q * MvPolynomial.C e1)) = D.extendedEmbedding (D.evalGaussVars (p * MvPolynomial.C e2)) := by
    rw [map_mul, extendedEmbedding_evalGaussVars, extendedEmbedding_evalGaussVars, hΨ, div_mul_cancel₀ _ (ne_zero_of_norm_eq_one hn)]
  have hA' := congrArg (fun z : adjoinTuple D.L₁ D.d => (z : Ω)) (D.extendedEmbedding_injective hA)
  simp only [MulMemClass.coe_mul, coe_evalGaussVars] at hA'
  have h0 : aevalOverSubalgebra D.B₀ D.d (q * MvPolynomial.C e1) ≠ 0 := ne_zero_of_norm_eq_one (D.norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one _ hn)
  rw [eq_div_iff h0]
  exact hA'

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end PullbackSubalgebra

section PullbackSubalgebraMembership

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : normValuation Ω z = 1 := NNReal.eq (by simpa using h)

theorem norm_eq_one_of_normValuation_eq_one {z : Ω} (h : normValuation Ω z = 1) : ‖z‖ = 1 := by
  have := congrArg NNReal.toReal h
  simpa using this

theorem aevalOverSubalgebra_mem_sup_adjoin {B : Subalgebra k Ω} {N : ℕ} (a : Fin N → Ω) (p : MvPolynomial (Fin N) B) :
    aevalOverSubalgebra B a p ∈ B ⊔ Algebra.adjoin k (Set.range a) := by
  rw [aevalOverSubalgebra_eq_sum]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (Algebra.mem_sup_left (p.coeff d).2) ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem evalAlongAlgHom_mem_sup_adjoin {B S : Subalgebra k Ω} {N : ℕ} (a : Fin N → Ω) (φ : B →ₐ[k] Ω) (hφ : ∀ b, φ b ∈ S)
    (p : MvPolynomial (Fin N) B) : evalAlongAlgHom φ a p ∈ S ⊔ Algebra.adjoin k (Set.range a) := by
  rw [evalAlongAlgHom_eq_sum]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (Algebra.mem_sup_left (hφ _)) ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem div_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {x y : Ω} (hx : x ∈ C.R) (hy : y ∈ C.R)
    (h1 : ‖y‖ = 1) : x / y ∈ C.R := by
  obtain ⟨_, B, -, hR⟩ := C.aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hx
  have hy' : y ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hy
  obtain ⟨g1, hg1, h1', hh1, w1, rfl⟩ := hx'
  obtain ⟨g2, hg2, h2, hh2, w2, rfl⟩ := hy'
  have n1 := norm_eq_one_of_normValuation_eq_one w1
  have n2 := norm_eq_one_of_normValuation_eq_one w2
  have hh10 : h1' ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
  have hh20 : h2 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
  have ng2 : ‖g2‖ = 1 := by rw [norm_div, n2, div_one] at h1; exact h1
  have hg20 : g2 ≠ 0 := fun h => by rw [h, norm_zero] at ng2; exact zero_ne_one ng2
  have : (g1 / h1') / (g2 / h2) ∈ centerLocalization (normValuation Ω) B :=
    ⟨g1 * h2, Subalgebra.mul_mem _ hg1 hh2, h1' * g2, Subalgebra.mul_mem _ hh1 hg2,
      normValuation_eq_one_of_norm_eq_one (by rw [norm_mul, n1, ng2, one_mul]), by field_simp⟩
  rw [← hR] at this
  exact this

namespace ExtensionData
variable (D : ExtensionData k Ω)

theorem div_mem_centerSubalgebraAdjoin {g h : Ω} (hg : g ∈ D.C.R ⊔ Algebra.adjoin k (Set.range D.d0))
    (hh : h ∈ D.C.R ⊔ Algebra.adjoin k (Set.range D.d0)) (h1 : ‖h‖ = 1) : g / h ∈ centerSubalgebraSupAdjoin D.C D.d0 :=
  ⟨g, hg, h, hh, normValuation_eq_one_of_norm_eq_one h1, rfl⟩

theorem pullbackSubalgebra_le_centerSubalgebra (R : Subalgebra k Ω) (hBR : D.B₀ ≤ R) : D.pullbackSubalgebra ≤ centerSubalgebra (normValuation Ω) (R ⊔ Algebra.adjoin k (Set.range D.d)) := by
  intro x hx
  obtain ⟨h, hΨ⟩ := D.mem_pullbackSubalgebra_iff.1 hx
  obtain ⟨p, q, hn, hxe, -⟩ := D.exists_fraction_of_extendedEmbedding_mem ⟨x, h⟩ hΨ
  have hsub : D.B₀ ⊔ Algebra.adjoin k (Set.range D.d) ≤ R ⊔ Algebra.adjoin k (Set.range D.d) :=
    sup_le_sup_right hBR _
  exact ⟨_, hsub (aevalOverSubalgebra_mem_sup_adjoin D.d p), _, hsub (aevalOverSubalgebra_mem_sup_adjoin D.d q), normValuation_eq_one_of_norm_eq_one (D.norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one q hn), hxe⟩

theorem norm_evalAlongAlgHom_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖) : ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ = 1 := by
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_aeval_eq_one (fun i => (D.norm_gaussVars i).le) D.hB₀1 q hq
  refine le_antisymm (D.norm_evalAlongAlgHom_le_one q) ?_
  have := norm_coeff_le_norm_evalAlongAlgHom D.hGd0 D.embeddingOnBase (fun b => D.hσF _) q α
  rw [hpres, hα] at this
  exact this

theorem extendedEmbedding_apply_of_eq_div (p q : MvPolynomial (Fin D.M) D.B₀) (y : adjoinTuple D.L₁ D.d)
    (hy : (y : Ω) = aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q) : D.extendedEmbedding y = evalAlongAlgHom D.embeddingOnBase D.d0 p / evalAlongAlgHom D.embeddingOnBase D.d0 q := by
  have : y = D.evalGaussVars p / D.evalGaussVars q := Subtype.ext (by rw [hy]; simp [coe_evalGaussVars])
  rw [this, map_div₀, extendedEmbedding_evalGaussVars, extendedEmbedding_evalGaussVars]

theorem div_mem_pullbackSubalgebra (p q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖) :
    aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q ∈ D.pullbackSubalgebra := by
  refine D.mem_pullbackSubalgebra_iff.2 ⟨?_, ?_⟩
  · rw [← coe_evalGaussVars, ← coe_evalGaussVars]
    exact ((D.evalGaussVars p) / (D.evalGaussVars q)).2
  · rw [D.extendedEmbedding_apply_of_eq_div p q _ rfl]
    exact D.div_mem_centerSubalgebraAdjoin (evalAlongAlgHom_mem_sup_adjoin _ _ (fun b => D.hCB ⟨(b : Ω), D.hB₀L _ b.2⟩ b.2) p)
      (evalAlongAlgHom_mem_sup_adjoin _ _ (fun b => D.hCB ⟨(b : Ω), D.hB₀L _ b.2⟩ b.2) q)
      (D.norm_evalAlongAlgHom_eq_one q hq hpres)

theorem norm_embeddingOnPullback_eq_one_of_eq_div (p q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖ ∧ ‖D.embeddingOnBase (p.coeff α)‖ = ‖((p.coeff α : D.B₀) : Ω)‖)
    (f : D.pullbackSubalgebra) (hf : (f : Ω) = aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q) (h1 : ‖(f : Ω)‖ = 1) : ‖D.embeddingOnPullback f‖ = 1 := by
  rw [embeddingOnPullback_apply, D.extendedEmbedding_apply_of_eq_div p q _ hf, norm_div, D.norm_evalAlongAlgHom_eq_one q hq fun α => (hpres α).1, div_one]
  have hp : ‖aevalOverSubalgebra D.B₀ D.d p‖ = 1 := by
    rw [hf, norm_div, hq, div_one] at h1
    exact h1
  exact D.norm_evalAlongAlgHom_eq_one p hp fun α => (hpres α).2

theorem gaussVars_mem_pullbackSubalgebra (i) : D.d i ∈ D.pullbackSubalgebra :=
  D.mem_pullbackSubalgebra_iff.2 ⟨PushedPoint.mem_adjoinTuple D.L₁ D.d i, by
    rw [D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl]
    exact le_centerSubalgebra _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩))⟩

theorem mem_pullbackSubalgebra_of_mem_baseSubalgebra (x : D.L₁) (hx : (x : Ω) ∈ D.B₀) : (x : Ω) ∈ D.pullbackSubalgebra :=
  D.mem_pullbackSubalgebra_iff.2 ⟨(le_sup_left : D.L₁ ≤ adjoinTuple D.L₁ D.d) x.2, by
    rw [D.extendedEmbedding_apply_of_eq_coe x _ rfl]
    exact le_centerSubalgebra _ (Algebra.mem_sup_left (D.hCB x hx))⟩

theorem embeddingOnPullback_apply_of_eq_coe (x : D.L₁) (f : D.pullbackSubalgebra) (h : (f : Ω) = x) : D.embeddingOnPullback f = D.σ x := D.extendedEmbedding_apply_of_eq_coe x _ h

theorem embeddingOnPullback_apply_of_eq_gaussVars (i) (f : D.pullbackSubalgebra) (h : (f : Ω) = D.d i) : D.embeddingOnPullback f = D.d0 i := D.extendedEmbedding_apply_of_eq_gaussVars i _ h

theorem inv_mem_pullbackSubalgebra (f : D.pullbackSubalgebra) (h1 : ‖D.embeddingOnPullback f‖ = 1) : (f : Ω)⁻¹ ∈ D.pullbackSubalgebra := by
  have hf : (f : Ω) ∈ adjoinTuple D.L₁ D.d := D.pullbackSubalgebra_le_adjoinTuple f.2
  refine D.mem_pullbackSubalgebra_iff.2 ⟨IntermediateField.inv_mem _ hf, ?_⟩
  have e : (⟨(f : Ω)⁻¹, IntermediateField.inv_mem _ hf⟩ : adjoinTuple D.L₁ D.d) = (⟨f, hf⟩ : adjoinTuple D.L₁ D.d)⁻¹ := rfl
  rw [e, map_inv₀]
  obtain ⟨g, hg, h, hh, hh1, e2⟩ := D.embeddingOnPullback_mem_centerSubalgebraAdjoin f
  have e3 : D.extendedEmbedding ⟨f, hf⟩ = g / h := e2
  rw [e3, inv_div]
  have nh := norm_eq_one_of_normValuation_eq_one hh1
  have ng : ‖g‖ = 1 := by
    rw [embeddingOnPullback_apply, e3, norm_div, nh, div_one] at h1
    exact h1
  exact ⟨h, hh, g, hg, normValuation_eq_one_of_norm_eq_one ng, rfl⟩

theorem norm_embeddingOnPullback_le_one (f : D.pullbackSubalgebra) : ‖D.embeddingOnPullback f‖ ≤ 1 := norm_le_one_of_mem_centerSubalgebra_sup_adjoin D.norm_targetGaussVars D.norm_le_one_of_mem_centerRing (D.embeddingOnPullback_mem_centerSubalgebraAdjoin f)

theorem isAdmissible_normLtOneIdeal : Desingularization.HenselianFunctions.IsAdmissible (IdentityPrinciple.normLtOneIdeal D.pullbackSubalgebra) (D.embeddingOnPullback : D.pullbackSubalgebra →+* Ω) := by
  refine ⟨D.norm_embeddingOnPullback_le_one, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hΨ⟩ := D.mem_pullbackSubalgebra_iff.1 x.2
    obtain ⟨p, q, hn, hxe, hΨe⟩ := D.exists_fraction_of_extendedEmbedding_mem ⟨x, h⟩ hΨ
    have hq := D.norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one q hn
    have hp : ‖aevalOverSubalgebra D.B₀ D.d p‖ < 1 := by
      have hx' : ‖(x : Ω)‖ < 1 := hx
      rw [hxe, norm_div, hq, div_one] at hx'
      exact hx'
    show ‖D.extendedEmbedding ⟨x, h⟩‖ < 1
    rw [hΨe, norm_div, hn, div_one]
    exact D.norm_evalAlongAlgHom_lt_one_of_norm_aeval_lt_one p hp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (D.norm_embeddingOnPullback_le_one a)) hx

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

end PullbackSubalgebraMembership

end PullbackSubalgebraMembership

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ExtensionData
variable (D : ExtensionData k Ω)

theorem embedding_mem_centerRing_of_mem_centerSubalgebraAdjoin (x : D.L₁) (hx : D.σ x ∈ centerSubalgebraSupAdjoin D.C D.d0) : D.σ x ∈ D.C.R := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_div_aevalOverSubalgebra hx
  have hz : D.σ x ∈ closure (D.F : Set Ω) := subset_closure (D.hσF x)
  have h0 : aevalOverSubalgebra D.C.R D.d0 ph ≠ 0 := ne_zero_of_norm_eq_one hh
  have hm : aevalOverSubalgebra D.C.R D.d0 pg = D.σ x * aevalOverSubalgebra D.C.R D.d0 ph := by rw [he, div_mul_cancel₀ _ h0]
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_aeval_eq_one (fun i => (D.norm_targetGaussVars i).le) D.norm_le_one_of_mem_centerRing ph hh
  have hc := coeff_eq_mul_coeff_of_aevalOverSubalgebra_eq_mul (fun f hf => D.mem_targetField_of_mem_centerRing hf) D.hGd0 hz hm α
  have hα0 : ((ph.coeff α : D.C.R) : Ω) ≠ 0 := ne_zero_of_norm_eq_one hα
  have : D.σ x = ((pg.coeff α : D.C.R) : Ω) / ((ph.coeff α : D.C.R) : Ω) := by
    rw [hc, mul_div_cancel_right₀ _ hα0]
  rw [this]
  exact div_mem_centerRing D.C (pg.coeff α).2 (ph.coeff α).2 hα

theorem embedding_mem_centerRing_of_coe_eq (x : D.L₁) (f : D.pullbackSubalgebra) (h : (f : Ω) = x) : D.σ x ∈ D.C.R := by
  have := D.embeddingOnPullback_mem_centerSubalgebraAdjoin f
  rw [D.embeddingOnPullback_apply_of_eq_coe x f h] at this
  exact D.embedding_mem_centerRing_of_mem_centerSubalgebraAdjoin x this

def toCenterSubalgebraAdjoin : D.pullbackSubalgebra →ₐ[k] centerSubalgebraSupAdjoin D.C D.d0 := D.embeddingOnPullback.codRestrict (centerSubalgebraSupAdjoin D.C D.d0) D.embeddingOnPullback_mem_centerSubalgebraAdjoin

theorem hasIdentityPrinciple [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) (hκA : ∀ c ∈ κ, c ∈ D.pullbackSubalgebra)
    (hA1 : ∀ x ∈ D.pullbackSubalgebra, ‖x‖ ≤ 1) (hT : IsFull (normValuation Ω) (adjoinTuple D.L₁ D.d)) : IdentityPrinciple.HasIdentityPrinciple κ D.pullbackSubalgebra := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨C', hR, -⟩ := LocalUniformizationCharts.LocalUniformizationCharts.existsChartAdjoinGaussUnits p hk D.F D.C D.M D.d0 D.hGd0.1 fun P d => by simpa using D.hGd0.2 P d
  have hT' : Desingularization.LogResolution.ThickLocalUniformization.IsThick p (Desingularization.restrict (normValuation Ω) (adjoinTuple D.L₁ D.d)) := by
    rw [← LocalUniformizationCharts.LocalUniformizationCharts.ringExpChar_eq (Ω := Ω) (p := p)]; exact hT
  have hL : ∀ x : D.L₁, D.extendedEmbedding (IntermediateField.inclusion le_sup_left x) = D.σ x := fun x => D.extendedEmbedding_apply_of_eq_coe x _ rfl
  have hd : ∀ i, D.d i ∈ adjoinTuple D.L₁ D.d := fun i =>
    (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  refine ⟨hκA, hκ, GroundAdjunction.isPresentedFunction_eq_zero_of_isThick p hk D.extendedEmbedding (fun x => ?_) (fun y hy => ?_) C' D.pullbackSubalgebra
    (fun x => by rw [hR]; exact D.mem_pullbackSubalgebra_iff) hA1 hT' hκ hκA⟩
  · have : adjoinTuple D.L₁ D.d ≤ ((adjoinTuple D.F D.d0).comap D.extendedEmbedding).map (adjoinTuple D.L₁ D.d).val := by
      refine sup_le (fun z hz => ⟨IntermediateField.inclusion le_sup_left ⟨z, hz⟩, ?_, rfl⟩)
        (IntermediateField.adjoin_le_iff.2 ?_)
      · show D.extendedEmbedding _ ∈ adjoinTuple D.F D.d0
        rw [hL]; exact (le_sup_left : D.F ≤ _) (D.hσF _)
      · rintro _ ⟨i, rfl⟩
        refine ⟨⟨D.d i, hd i⟩, ?_, rfl⟩
        show D.extendedEmbedding _ ∈ adjoinTuple D.F D.d0
        rw [D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl]
        exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    obtain ⟨y, hy, e⟩ := this x.2
    rw [← show y = x from Subtype.ext e]
    exact hy
  · have : adjoinTuple D.F D.d0 ≤ D.extendedEmbedding.fieldRange := by
      refine sup_le (fun z hz => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
      · obtain ⟨x, rfl⟩ := D.hFσ z hz; exact ⟨_, hL x⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨⟨D.d i, hd i⟩, D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl⟩
    exact this hy

theorem exists_algHom_near_embeddingOnPullback (S : Subalgebra k Ω) (hCS : D.C.R ≤ S) (π : S →ₐ[k] Ω) (hπ : ∃ θ : ℝ, θ < 1 ∧ ∀ f : S, ‖π f - f‖ ≤ θ)
    (d' : Fin D.M → Ω) (hd' : ∀ i, ‖d' i - D.d0 i‖ < 1) :
    ∃ χ : D.pullbackSubalgebra →ₐ[k] Ω, (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖χ f - D.embeddingOnPullback f‖ ≤ θu) ∧
      (∀ (x : D.L₁) (f : D.pullbackSubalgebra) (z : S), (f : Ω) = x → (z : Ω) = D.σ x → χ f = π z) ∧
      ∀ i (f : D.pullbackSubalgebra), (f : Ω) = D.d i → χ f = d' i := by
  obtain ⟨θ, hθ, hπ⟩ := hπ
  let φ : D.C.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hCS)
  have hφ : ∀ f : D.C.R, ‖φ f - f‖ < 1 := fun f => (hπ _).trans_lt hθ
  obtain ⟨P, hP, hPc⟩ := exists_extension_to_centerSubalgebra_adjoin (fun f hf => D.mem_targetField_of_mem_centerRing hf) D.norm_le_one_of_mem_centerRing D.hGd0 hd' φ hφ
  obtain ⟨θ', hθ', h0, h1, h2⟩ : ∃ θ' : ℝ, θ' < 1 ∧ 0 ≤ θ' ∧ θ ≤ θ' ∧ ∀ i, ‖d' i - D.d0 i‖ ≤ θ' := by
    refine ⟨max θ ((Finset.univ.sup fun i => ‖d' i - D.d0 i‖₊ : ℝ≥0) : ℝ), max_lt hθ ?_,
      (NNReal.coe_nonneg _).trans (le_max_right _ _), le_max_left _ _, fun i => le_trans ?_ (le_max_right _ _)⟩
    · exact_mod_cast (Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0) < 1)).2 fun i _ => by exact_mod_cast hd' i
    · exact_mod_cast Finset.le_sup (f := fun i => ‖d' i - D.d0 i‖₊) (Finset.mem_univ i)
  have hu : ∀ f, ‖P f - f‖ ≤ θ' := GroundAdjunction.norm_sub_le_of_le_on_generators P (fun f => norm_le_one_of_mem_centerSubalgebra_sup_adjoin D.norm_targetGaussVars D.norm_le_one_of_mem_centerRing f.2) hPc h0
    (fun f hf => by
      rw [hP f (MvPolynomial.C ⟨f, hf⟩) 1 (by rw [map_one, norm_one]) (by rw [aevalOverSubalgebra_C, map_one, div_one]),
        evalAlongAlgHom_C, map_one, div_one]
      exact (hπ _).trans h1)
    (fun i f hf => by
      rw [hP f (MvPolynomial.X i) 1 (by rw [map_one, norm_one]) (by rw [aevalOverSubalgebra_X, map_one, div_one]; exact hf),
        evalAlongAlgHom_X, map_one, div_one, hf]
      exact h2 i)
  refine ⟨P.comp D.toCenterSubalgebraAdjoin, ⟨θ', hθ', fun f => hu (D.toCenterSubalgebraAdjoin f)⟩, fun x f z hf hz => ?_, fun i f hf => ?_⟩
  · have hm := D.embedding_mem_centerRing_of_coe_eq x f hf
    have e1 : ((D.toCenterSubalgebraAdjoin f : centerSubalgebraSupAdjoin D.C D.d0) : Ω) = D.σ x := D.embeddingOnPullback_apply_of_eq_coe x f hf
    have e2 : ((D.toCenterSubalgebraAdjoin f : centerSubalgebraSupAdjoin D.C D.d0) : Ω) =
        aevalOverSubalgebra D.C.R D.d0 (MvPolynomial.C (⟨D.σ x, hm⟩ : D.C.R)) / aevalOverSubalgebra D.C.R D.d0 1 := by
      rw [aevalOverSubalgebra_C, map_one, div_one]; exact e1
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e2, evalAlongAlgHom_C, map_one, div_one]
    show π _ = π z
    congr 1
    exact Subtype.ext hz.symm
  · have e1 : ((D.toCenterSubalgebraAdjoin f : centerSubalgebraSupAdjoin D.C D.d0) : Ω) = aevalOverSubalgebra D.C.R D.d0 (MvPolynomial.X i) / aevalOverSubalgebra D.C.R D.d0 1 := by
      rw [aevalOverSubalgebra_X, map_one, div_one]; exact D.embeddingOnPullback_apply_of_eq_gaussVars i f hf
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e1, evalAlongAlgHom_X, map_one, div_one]

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords
