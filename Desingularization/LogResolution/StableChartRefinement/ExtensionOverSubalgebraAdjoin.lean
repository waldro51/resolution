module

public import Desingularization.LogResolution.StableChartRefinement.ExtendedPoint

@[expose] public section

section EvaluationOverSubalgebra

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω}

theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h1
  have h2 := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact absurd h3 (not_le.2 h)
    · exact h3

def aevalOverSubalgebra (B : Subalgebra k Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) B →ₐ[k] Ω :=
  (MvPolynomial.aeval a).restrictScalars k

def evalAlongAlgHom {B : Subalgebra k Ω} (φ : B →ₐ[k] Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) B →+* Ω :=
  eval₂Hom (φ : B →+* Ω) a

variable {B : Subalgebra k Ω}

theorem aevalOverSubalgebra_apply (p : MvPolynomial (Fin N) B) : aevalOverSubalgebra B a p = eval₂ (B.val : B →+* Ω) a p := rfl

theorem aevalOverSubalgebra_eq_sum (p : MvPolynomial (Fin N) B) :
    aevalOverSubalgebra B a p = ∑ d ∈ p.support, ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i := by
  rw [aevalOverSubalgebra_apply, eval₂_eq]; rfl

theorem evalAlongAlgHom_eq_sum (φ : B →ₐ[k] Ω) (p : MvPolynomial (Fin N) B) :
    evalAlongAlgHom φ a p = ∑ d ∈ p.support, φ (p.coeff d) * ∏ i ∈ d.support, a i ^ d i := by
  rw [evalAlongAlgHom, coe_eval₂Hom, eval₂_eq]; rfl

theorem aevalOverSubalgebra_C (b : B) : aevalOverSubalgebra B a (C b) = b := by rw [aevalOverSubalgebra_apply, eval₂_C]; rfl

theorem aevalOverSubalgebra_X (i : Fin N) : aevalOverSubalgebra B a (X i : MvPolynomial (Fin N) B) = a i := by rw [aevalOverSubalgebra_apply, eval₂_X]

theorem evalAlongAlgHom_C (φ : B →ₐ[k] Ω) (b : B) : evalAlongAlgHom φ a (C b) = φ b := by rw [evalAlongAlgHom, eval₂Hom_C]; rfl

theorem evalAlongAlgHom_X (φ : B →ₐ[k] Ω) (i : Fin N) : evalAlongAlgHom φ a (X i : MvPolynomial (Fin N) B) = a i := by
  rw [evalAlongAlgHom, eval₂Hom_X']

theorem norm_prod_pow_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (d : Fin N →₀ ℕ) : ‖∏ i ∈ d.support, a i ^ d i‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, ha1, one_pow]

theorem norm_coeff_le_norm_aevalOverSubalgebra {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (p : MvPolynomial (Fin N) B) (d : Fin N →₀ ℕ) : ‖((p.coeff d : B) : Ω)‖ ≤ ‖aevalOverSubalgebra B a p‖ := by
  let ι : B →+* L :=
    { toFun := fun b => ⟨b, hBL b b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := hG.2 (p.map ι) d
  rw [coeff_map, eval₂_map] at h
  have e : ((L.val : L →+* Ω).comp ι) = (B.val : B →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  exact h

theorem aevalOverSubalgebra_injective {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    {p q : MvPolynomial (Fin N) B} (h : aevalOverSubalgebra B a p = aevalOverSubalgebra B a q) : p = q := by
  rw [← sub_eq_zero]
  ext d
  have h0 : aevalOverSubalgebra B a (p - q) = 0 := by rw [map_sub, h, sub_self]
  have := norm_coeff_le_norm_aevalOverSubalgebra hBL hG (p - q) d
  rw [h0, norm_zero] at this
  simpa using norm_le_zero_iff.1 this

theorem norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalAlongAlgHom φ a p - aevalOverSubalgebra B a p‖ < 1 := by
  rw [evalAlongAlgHom_eq_sum, aevalOverSubalgebra_eq_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [← sub_mul, norm_mul, norm_prod_pow_eq_one ha1, mul_one]
  exact hφ _

theorem norm_aevalOverSubalgebra_le_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (p : MvPolynomial (Fin N) B) :
    ‖aevalOverSubalgebra B a p‖ ≤ 1 := by
  rw [aevalOverSubalgebra_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one ha1, mul_one]
  exact hB1 _ (p.coeff d).2

theorem exists_aevalOverSubalgebra_eq_of_mem_sup_adjoin {g : Ω} (hg : g ∈ B ⊔ Algebra.adjoin k (Set.range a)) : ∃ p, aevalOverSubalgebra B a p = g := by
  have hle : B ⊔ Algebra.adjoin k (Set.range a) ≤ (aevalOverSubalgebra B a).range := by
    refine sup_le (fun b hb => ⟨C ⟨b, hb⟩, aevalOverSubalgebra_C _⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, aevalOverSubalgebra_X i⟩
  exact hle hg

theorem norm_evalAlongAlgHom_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖aevalOverSubalgebra B a p‖ = 1) : ‖evalAlongAlgHom φ a p‖ = 1 := by
  rw [← h]
  exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 φ hφ p)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end EvaluationOverSubalgebra

section ExtensionOverSubalgebraAdjoin

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem norm_eq_one_of_isGaussTuple {L : IntermediateField k Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) : ∀ i, ‖a i‖ = 1 := fun i => by
  have := hG.1 i
  exact congrArg NNReal.toReal this

theorem exists_eq_div_aevalOverSubalgebra {f : Ω} (hf : f ∈ centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) :
    ∃ pg ph : MvPolynomial (Fin N) B, ‖aevalOverSubalgebra B a ph‖ = 1 ∧ f = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨pg, rfl⟩ := exists_aevalOverSubalgebra_eq_of_mem_sup_adjoin hg
  obtain ⟨ph, rfl⟩ := exists_aevalOverSubalgebra_eq_of_mem_sup_adjoin hh
  exact ⟨pg, ph, congrArg NNReal.toReal hh1, rfl⟩

theorem evalAlongAlgHom_div_eq_of_aevalOverSubalgebra_div_eq {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) {pg ph pg' ph' : MvPolynomial (Fin N) B}
    (hh : ‖aevalOverSubalgebra B a ph‖ = 1) (hh' : ‖aevalOverSubalgebra B a ph'‖ = 1)
    (he : aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph = aevalOverSubalgebra B a pg' / aevalOverSubalgebra B a ph') :
    evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph = evalAlongAlgHom φ a pg' / evalAlongAlgHom φ a ph' := by
  have ha1 := norm_eq_one_of_isGaussTuple hG
  have h0 : aevalOverSubalgebra B a ph ≠ 0 := fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh
  have h0' : aevalOverSubalgebra B a ph' ≠ 0 := fun h => by rw [h, norm_zero] at hh'; exact zero_ne_one hh'
  have q0 : evalAlongAlgHom φ a ph ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh; rw [h, norm_zero] at this; exact zero_ne_one this
  have q0' : evalAlongAlgHom φ a ph' ≠ 0 := fun h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh'; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [div_eq_div_iff h0 h0'] at he
  rw [div_eq_div_iff q0 q0']
  have : pg * ph' = pg' * ph := aevalOverSubalgebra_injective hBL hG (by rw [map_mul, map_mul, he])
  rw [← map_mul, ← map_mul, this]

theorem exists_extension_centerSubalgebra_sup_adjoin {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) :
    ∃ P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω,
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
        (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph) ∧ (∀ f, ‖P f - f‖ < 1) := by
  classical
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let V : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) → Ω := fun f =>
    evalAlongAlgHom φ a (Classical.choose (exists_eq_div_aevalOverSubalgebra f.2)) / evalAlongAlgHom φ a (Classical.choose (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2)))
  have hV : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph →
      V f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph := by
    intro f pg ph hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2))
    exact evalAlongAlgHom_div_eq_of_aevalOverSubalgebra_div_eq hBL hG φ hφ hs.1 hh (hs.2.symm.trans hf)
  have n1 : ‖aevalOverSubalgebra B a 1‖ = 1 := by rw [map_one, norm_one]
  have nmul : ∀ {p q : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → ‖aevalOverSubalgebra B a q‖ = 1 →
      ‖aevalOverSubalgebra B a (p * q)‖ = 1 := fun hp hq => by rw [map_mul, norm_mul, hp, hq, one_mul]
  have ne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → aevalOverSubalgebra B a p ≠ 0 := fun hp h => by
    rw [h, norm_zero] at hp; exact zero_ne_one hp
  have qne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → evalAlongAlgHom φ a p ≠ 0 := fun hp h => by
    have := norm_evalAlongAlgHom_eq_one ha1 φ hφ hp; rw [h, norm_zero] at this; exact zero_ne_one this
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
  have hq := norm_evalAlongAlgHom_eq_one ha1 φ hφ hh
  rw [div_sub_div _ _ (qne0 hh) (ne0 hh), norm_div, norm_mul, hq, hh, mul_one, div_one]
  have e : evalAlongAlgHom φ a pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph * aevalOverSubalgebra B a pg =
      (evalAlongAlgHom φ a pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph + aevalOverSubalgebra B a pg * (aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, hh, mul_one]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 φ hφ pg
  · rw [norm_mul, norm_sub_rev]
    calc ‖aevalOverSubalgebra B a pg‖ * ‖evalAlongAlgHom φ a ph - aevalOverSubalgebra B a ph‖ ≤ 1 * ‖evalAlongAlgHom φ a ph - aevalOverSubalgebra B a ph‖ :=
          mul_le_mul_of_nonneg_right (norm_aevalOverSubalgebra_le_one ha1 hB1 pg) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 φ hφ ph

theorem norm_extension_sub_le (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) {θ : ℝ} (hθ : θ < 1)
    (hφ : ∀ f : B, ‖φ f - f‖ ≤ θ) (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (hP : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph → P f = evalAlongAlgHom φ a pg / evalAlongAlgHom φ a ph) (f) : ‖P f - f‖ ≤ θ := by
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hφ 0)
  have hd : ∀ p : MvPolynomial (Fin N) B, ‖evalAlongAlgHom φ a p - aevalOverSubalgebra B a p‖ ≤ θ := fun p => by
    rw [evalAlongAlgHom_eq_sum, aevalOverSubalgebra_eq_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le _ _ h0 fun d _ => ?_
    rw [← sub_mul, norm_mul, norm_prod_pow_eq_one ha1, mul_one]
    exact hφ _
  obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
  rw [hP f pg ph hh hf, hf]
  have hq := norm_evalAlongAlgHom_eq_one ha1 φ (fun f => (hφ f).trans_lt hθ) hh
  rw [div_sub_div _ _ (norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)) (norm_ne_zero_iff.1 (by rw [hh]; exact one_ne_zero)),
    norm_div, norm_mul, hq, hh, mul_one, div_one]
  have e : evalAlongAlgHom φ a pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph * aevalOverSubalgebra B a pg =
      (evalAlongAlgHom φ a pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph + aevalOverSubalgebra B a pg * (aevalOverSubalgebra B a ph - evalAlongAlgHom φ a ph) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, hh, mul_one]; exact hd pg
  · rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_aevalOverSubalgebra_le_one ha1 hB1 pg)).trans (hd ph)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ExtensionOverSubalgebraAdjoin
