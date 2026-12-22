module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

section BoxMonomials

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace Stability
namespace PowerSumForms
namespace BoxMonomials
variable {F : Type u} [Field F] {e q : ℕ}

noncomputable def xPowAdd (q : ℕ) (g : Fin e → MvPolynomial (Fin e) F) (l : Fin e) : MvPolynomial (Fin e) F :=
  X l ^ q + g l

def boxMonomials (F : Type u) [Field F] (e q : ℕ) : Set (MvPolynomial (Fin e) F) :=
  {m | ∃ α : Fin e →₀ ℕ, (∀ l, α l < q) ∧ m = monomial α 1}

theorem boxMonomials_finite : (boxMonomials F e q).Finite := by
  refine (Set.finite_range fun β : Fin e → Fin q =>
    (monomial (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) (1 : F))).subset ?_
  rintro _ ⟨α, hα, rfl⟩
  refine ⟨fun l => ⟨α l, hα l⟩, ?_⟩
  congr 1
  ext l; simp

theorem monomial_mem_span_boxMonomials (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q) :
    ∀ n (α : Fin e →₀ ℕ), α.degree < n →
      monomial α (1 : F) ∈ Submodule.span (Algebra.adjoin F (Set.range (xPowAdd q g))) (boxMonomials F e q) := by
  intro n
  induction n with
  | zero => intro α h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro α hα
    by_cases hlow : ∀ l, α l < q
    · exact Submodule.subset_span ⟨α, hlow, rfl⟩
    push Not at hlow
    obtain ⟨l, hl⟩ := hlow
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hg l)
    set β := α - Finsupp.single l q with hβ
    have hαβ : α = β + Finsupp.single l q := by
      ext i
      simp only [hβ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases h : i = l
      · subst h; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne h]
    have hdeg : β.degree + q = α.degree := by
      rw [hαβ, map_add, Finsupp.degree_single]
    have hβn : β.degree < n := by omega
    have e0 : monomial (β + Finsupp.single l q) (1 : F) = monomial β 1 * X l ^ q := by
      rw [X_pow_eq_monomial, monomial_mul, mul_one]
    have e1 : monomial α (1 : F) = xPowAdd q g l * monomial β 1 - monomial β 1 * g l := by
      rw [hαβ, e0, xPowAdd]; ring
    rw [e1]
    refine Submodule.sub_mem _ ?_ ?_
    · have e2 : xPowAdd q g l * monomial β 1 = (⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ :
          Algebra.adjoin F (Set.range (xPowAdd q g))) • monomial β (1 : F) := rfl
      rw [e2]; exact Submodule.smul_mem _ _ (ih β hβn)
    · rw [(g l).as_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [monomial_mul, one_mul]
      have e3 : monomial (β + m) ((g l).coeff m) = (g l).coeff m • monomial (β + m) (1 : F) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [e3]
      refine Submodule.smul_of_tower_mem _ _ (ih _ ?_)
      have hm' : m.degree ≤ (g l).totalDegree := le_totalDegree hm
      have := hg l
      rw [map_add]; omega

theorem span_boxMonomials_eq_top (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q) :
    Submodule.span (Algebra.adjoin F (Set.range (xPowAdd q g))) (boxMonomials F e q) = ⊤ := by
  rw [eq_top_iff]; intro p _
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [show monomial m (p.coeff m) = p.coeff m • monomial m (1 : F) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_of_tower_mem _ _ (monomial_mem_span_boxMonomials g hg _ m (Nat.lt_succ_self _))

theorem moduleFinite_adjoin_range_xPowAdd (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q) :
    Module.Finite (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F) :=
  ⟨⟨boxMonomials_finite.toFinset, by rw [Set.Finite.coe_toFinset]; exact span_boxMonomials_eq_top g hg⟩⟩

end BoxMonomials
end PowerSumForms
end Stability
end Desingularization.HenselianFunctions

end BoxMonomials

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace Stability
namespace PowerSumForms
namespace BoxMonomials
variable {F : Type u} [Field F] {e q : ℕ}

theorem exists_eval_xPowAdd_eq [IsAlgClosed F] (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q)
    (y : Fin e → F) : ∃ x : Fin e → F, ∀ l, eval x (xPowAdd q g l) = y l := by
  classical
  haveI := moduleFinite_adjoin_range_xPowAdd g hg
  haveI : Algebra.IsIntegral (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F) := inferInstance
  haveI : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F) := inferInstance
  have hB : IsTranscendenceBasis F (xPowAdd q g) :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F (xPowAdd q g) (by simp)
  have hind : AlgebraicIndependent F (xPowAdd q g) := hB.1
  let ev : Algebra.adjoin F (Set.range (xPowAdd q g)) →ₐ[F] F := (aeval y).comp hind.aevalEquiv.symm.toAlgHom
  have hsurj : Function.Surjective ev := fun c => ⟨algebraMap F _ c, by simp [ev]⟩
  haveI hm : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial (Fin e) F)
    (RingHom.ker ev) (by
      intro r hr
      rw [RingHom.mem_ker] at hr
      have : r = 0 := Subtype.ext hr
      rw [this]; exact zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal F hQ
  refine ⟨x, fun l => ?_⟩
  have hX : hind.aevalEquiv.symm ⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ = X l := by
    rw [AlgEquiv.symm_apply_eq]; apply Subtype.ext; simp
  have hmem : (⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin F (Set.range (xPowAdd q g))) -
      algebraMap F _ (y l) ∈ RingHom.ker ev := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
    show aeval y (hind.aevalEquiv.symm _) - y l = 0
    rw [hX, aeval_X, sub_self]
  rw [← hQc, Ideal.mem_comap] at hmem
  have e1 : algebraMap (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F)
      ((⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ : Algebra.adjoin F (Set.range (xPowAdd q g))) -
        algebraMap F _ (y l)) = xPowAdd q g l - C (y l) := by
    rw [map_sub]; rfl
  rw [e1, hx, mem_vanishingIdeal_singleton_iff, map_sub, aeval_C, sub_eq_zero] at hmem
  exact hmem

end BoxMonomials
end PowerSumForms
end Stability
end Desingularization.HenselianFunctions
