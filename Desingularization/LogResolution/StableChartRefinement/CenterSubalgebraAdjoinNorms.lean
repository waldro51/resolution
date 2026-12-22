module

public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinExtension
public import Desingularization.LogResolution.StableChartRefinement.UniformNormBound

@[expose] public section

section GaussTupleNormBounds

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e : x = (x - y) + y := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h), max_eq_right h.le]

theorem norm_le_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : ‖x‖ ≤ 1 := by
  have e : x = (x - y) + y := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le hy)

theorem norm_pow_sub_pow_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n+1) - y ^ (n+1) = (x - y) * x ^ n + y * (x ^ n - y ^ n) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt h
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans_lt ih

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (f g : ι → Ω) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ i, ‖f i - g i‖ < 1) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
        (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    rw [e]
    have hF : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hf j
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hF).trans_lt (h i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans_lt ih

theorem norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

variable {L : IntermediateField k Ω}

theorem norm_eq_one_of_isGaussTuple {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h : ‖a i‖₊ = 1 := hG.1 i
  rw [← coe_nnnorm, h]; rfl

theorem norm_le_one_of_mem_sup_adjoin (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) {g : Ω}
    (hg : g ∈ C.R ⊔ Algebra.adjoin k (Set.range a)) : ‖g‖ ≤ 1 := by
  obtain ⟨Q, rfl⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a hg
  rw [MvPolynomial.eval₂_eq']
  refine norm_sum_le_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod]
  have hc : ‖((Q.coeff d : C.R) : Ω)‖ ≤ 1 := by
    have := MonomialElements.nnnorm_le_one_of_mem_centerRing C (Q.coeff d).2
    rw [← coe_nnnorm]; exact_mod_cast this
  refine mul_le_one₀ hc (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow, norm_eq_one_of_isGaussTuple hG i, one_pow]

theorem exists_algHom_centerSubalgebraAdjoin_extend (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (P : C.R →ₐ[k] Ω) (hP : ∀ f : C.R, ‖P f - f‖ < 1) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π' : centerSubalgebraSupAdjoin C a →ₐ[k] Ω, (∀ f : C.R, π' (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f) = P f) ∧
      (∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → π' f = v i) ∧ ∀ f : centerSubalgebraSupAdjoin C a, ‖π' f - f‖ < 1 := by
  set B : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (Set.range a) with hBdef
  have hRL : ∀ f ∈ C.R, f ∈ L := fun f hf => MonomialElements.mem_of_mem_centerRing C hf
  let ιB : B →ₐ[k] centerSubalgebraSupAdjoin C a := Subalgebra.inclusion (MonomialElements.le_centerSubalgebra B)
  have haB : ∀ i, a i ∈ B := fun i =>
    (show Algebra.adjoin k (Set.range a) ≤ B from le_sup_right) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => norm_le_one_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple hG i).le (hv i)
  have hc1 : ∀ c : C.R, ‖(c : Ω)‖ ≤ 1 := fun c => by
    have := MonomialElements.nnnorm_le_one_of_mem_centerRing C c.2
    rw [← coe_nnnorm]; exact_mod_cast this
  let φ := MonomialElements.pointOnAdjoin C.R hRL hG P v
  have hdiff : ∀ Q : MvPolynomial (Fin N) C.R,
      ‖eval₂ (P : C.R →+* Ω) v Q - eval₂ (C.R.val : C.R →+* Ω) a Q‖ < 1 := by
    intro Q
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
    have e : (P : C.R →+* Ω) (Q.coeff d) * ∏ i, v i ^ d i - (C.R.val : C.R →+* Ω) (Q.coeff d) * ∏ i, a i ^ d i =
        (P (Q.coeff d) - ((Q.coeff d : C.R) : Ω)) * ∏ i, v i ^ d i + ((Q.coeff d : C.R) : Ω) * (∏ i, v i ^ d i - ∏ i, a i ^ d i) := by
      simp only [RingHom.coe_coe, Subalgebra.coe_val]; ring
    rw [e]
    have hV : ‖∏ i, v i ^ d i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv1 i)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hV).trans_lt (hP _)
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hc1 _)).trans_lt ?_
      refine norm_prod_sub_prod_lt_one _ _ _ (fun i => ?_) (fun i => ?_) fun i =>
        norm_pow_sub_pow_lt_one (hv1 i) (norm_eq_one_of_isGaussTuple hG i).le (hv i) _
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv1 i)
      · rw [norm_pow, norm_eq_one_of_isGaussTuple hG i, one_pow]
  have hφB : ∀ g : B, ‖φ g - g‖ < 1 := by
    intro g
    obtain ⟨Q, hQ⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a g.2
    rw [MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hG P v g Q hQ, hQ]
    exact hdiff Q
  have hφ0 : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0 := by
    intro h h1 e
    have h2 := hφB h
    have h1' : ‖(h : Ω)‖ = 1 := by rw [← coe_nnnorm, h1]; rfl
    rw [e, zero_sub, norm_neg, h1'] at h2
    exact lt_irrefl _ h2
  obtain ⟨φ', hφ'⟩ := MonomialElements.exists_extend_to_centerSubalgebra B φ hφ0
  refine ⟨φ', fun f => ?_, fun i f hf => ?_, fun f => ?_⟩
  · have e : Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin C a) f =
        ιB ⟨f, (show C.R ≤ B from le_sup_left) f.2⟩ := rfl
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hG P v _ (MvPolynomial.C f) (by simp [MonomialElements.evalAt_apply])]
    simp
  · have e : f = ιB ⟨a i, haB i⟩ := Subtype.ext hf
    rw [e, hφ', MonomialElements.pointOnAdjoin_eq_eval₂ C.R hRL hG P v _ (MvPolynomial.X i) (by simp [MonomialElements.evalAt_apply]), eval₂_X]
  · have hf2 : (f : Ω) ∈ centerLocalization (normValuation Ω) B := f.2
    obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
    let gB : B := ⟨g, hg⟩
    let hB : B := ⟨h, hh⟩
    have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
    have hfe : f * ιB hB = ιB gB := Subtype.ext (by
      show (f : Ω) * h = g
      rw [hf, div_mul_cancel₀ _ h0])
    have hn1 : ‖h‖ = 1 := by
      have : ‖h‖₊ = 1 := h1
      rw [← coe_nnnorm, this]; rfl
    have hφh : ‖φ hB‖ = 1 := by
      rw [← hn1]; exact norm_eq_of_norm_sub_lt (by rw [hn1]; exact hφB hB)
    have e1 : φ' f * φ hB = φ gB := by rw [← hφ', ← hφ', ← map_mul]; exact congrArg φ' hfe
    have e2 : (f : Ω) * h = g := by rw [hf, div_mul_cancel₀ _ h0]
    have key : (φ' f - f) * (φ hB * h) = (φ gB - g) * h + g * (h - φ hB) := by
      have e3 : ((gB : B) : Ω) = g := rfl
      have e4 : ((hB : B) : Ω) = h := rfl
      linear_combination h * e1 - (φ hB) * e2
    have hn := congrArg norm key
    rw [norm_mul, norm_mul, hφh, hn1, mul_one, mul_one] at hn
    rw [hn]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hn1, mul_one]; exact hφB gB
    · rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_sup_adjoin C hG hg)).trans_lt ?_
      rw [norm_sub_rev]
      exact hφB hB

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end GaussTupleNormBounds

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {L : IntermediateField k Ω}

theorem norm_lt_norm_of_nnnorm_lt {x y : Ω} (h : ‖x‖₊ < ‖y‖₊) : ‖x‖ < ‖y‖ := by
  have := NNReal.coe_lt_coe.mpr h; simpa using this

theorem norm_sub_lt_one_of_isInUnitBall {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (hπ : IsInUnitBall (normValuation Ω) S x π)
    (f : S) : ‖π f - f‖ < 1 := by
  have h : ‖π f - f‖₊ < 1 := IsInUnitBall.normValuation_sub_lt_one hπ f
  have := NNReal.coe_lt_coe.mpr h; simpa using this

theorem norm_apply_eq_of_isInUnitBall (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R) (π : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (z : S)
    (e : Fin C'.r → ℤ) (hw : (z : Ω) / ∏ l, C'.x l ^ e l ∈ localHenselization κg (normValuation Ω) C'.R)
    (hw1 : ‖(z : Ω) / ∏ l, C'.x l ^ e l‖ = 1) : ‖π z‖ = ‖(z : Ω)‖ := by
  have hxS : ∀ l, C'.x l ∈ S := fun l => by
    have : C'.x l ∈ localHenselization κg (normValuation Ω) C'.R := LocalHenselization.mem_localHenselization_of_mem_centerLocalization (LocalHenselization.ground_subset_centerLocalization_of_mem hw) (le_centerSubalgebra _ (C'.x_mem l).1)
    rw [← hS] at this; exact this
  have hwS : (z : Ω) / ∏ l, C'.x l ^ e l ∈ S := by
    have := hw; rw [← hS] at this; exact this
  let xS : Fin C'.r → S := fun l => ⟨C'.x l, hxS l⟩
  have hx : ∀ l, ‖π (xS l)‖ = ‖C'.x l‖ := fun l => norm_eq_of_norm_sub_lt (norm_lt_norm_of_nnnorm_lt (hπ.2 l (xS l) rfl))
  let wS : S := ⟨_, hwS⟩
  have hwn : ‖π wS‖ = 1 := by
    rw [← hw1]; exact norm_eq_of_norm_sub_lt (by rw [hw1]; exact norm_sub_lt_one_of_isInUnitBall hπ wS)
  let D : S := ∏ l, xS l ^ (-e l).toNat
  let Nn : S := wS * ∏ l, xS l ^ (e l).toNat
  have hDc : (D : Ω) = ∏ l, C'.x l ^ (-e l).toNat := by simp [D, xS]
  have hNc : (Nn : Ω) = ((z : Ω) / ∏ l, C'.x l ^ e l) * ∏ l, C'.x l ^ (e l).toNat := by simp [Nn, xS, wS]
  have hM : ∏ l, C'.x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (MonomialElements.monomialCoords_ne_zero C' l)
  have key : ∏ l, C'.x l ^ (e l).toNat = (∏ l, C'.x l ^ e l) * ∏ l, C'.x l ^ (-e l).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (MonomialElements.monomialCoords_ne_zero C' l)]; congr 1; omega
  have hzD : z * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hDc, hNc, key, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hM]
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]; simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]; simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx, hwn, hw1]
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (MonomialElements.monomialCoords_ne_zero C' l))
  have h1 : ‖π z‖ * ‖(D : Ω)‖ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π z‖ * ‖(D : Ω)‖ = ‖π z‖ * ‖π D‖ := by rw [hD]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← map_mul, hzD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by rw [← hzD, Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (f : centerSubalgebraSupAdjoin C a) :
    ‖(f : Ω)‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, hf⟩ := (f.2 : (f : Ω) ∈ centerLocalization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
  have hn1 : ‖h‖ = 1 := by
    have : ‖h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  rw [hf, norm_div, hn1, div_one]; exact norm_le_one_of_mem_sup_adjoin C hG hg

theorem centerSubalgebraAdjoin_algHom_ext (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (φ₁ φ₂ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (h1 : ∀ f : centerSubalgebraSupAdjoin C a, (f : Ω) ∈ C.R → φ₁ f = φ₂ f) (h2 : ∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → φ₁ f = φ₂ f)
    (h0 : ∀ f : centerSubalgebraSupAdjoin C a, ‖(f : Ω)‖ = 1 → φ₂ f ≠ 0) : φ₁ = φ₂ := by
  set B : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (Set.range a) with hBdef
  have hB : ∀ x, x ∈ B → ∀ hx : x ∈ centerSubalgebraSupAdjoin C a, φ₁ ⟨x, hx⟩ = φ₂ ⟨x, hx⟩ := by
    intro x hx
    rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro hx'
      rcases hx with hx | ⟨i, rfl⟩
      · exact h1 _ (by simpa using hx)
      · exact h2 i _ rfl
    | algebraMap c =>
      intro hx'
      have e : (⟨algebraMap k Ω c, hx'⟩ : centerSubalgebraSupAdjoin C a) = algebraMap k (centerSubalgebraSupAdjoin C a) c := rfl
      rw [e, AlgHom.commutes, AlgHom.commutes]
    | add x y hx hy ihx ihy =>
      intro h'
      have hx' : x ∈ centerSubalgebraSupAdjoin C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hx)
      have hy' : y ∈ centerSubalgebraSupAdjoin C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hy)
      have e : (⟨x + y, h'⟩ : centerSubalgebraSupAdjoin C a) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e, map_add, map_add, ihx hx', ihy hy']
    | mul x y hx hy ihx ihy =>
      intro h'
      have hx' : x ∈ centerSubalgebraSupAdjoin C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hx)
      have hy' : y ∈ centerSubalgebraSupAdjoin C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hy)
      have e : (⟨x * y, h'⟩ : centerSubalgebraSupAdjoin C a) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [e, map_mul, map_mul, ihx hx', ihy hy']
  ext f
  obtain ⟨g, hg, h, hh, hn, hf⟩ := (f.2 : (f : Ω) ∈ centerLocalization (normValuation Ω) B)
  have h0' : h ≠ 0 := by intro e; rw [e, map_zero] at hn; exact zero_ne_one hn
  let gR : centerSubalgebraSupAdjoin C a := ⟨g, MonomialElements.le_centerSubalgebra B hg⟩
  let hR : centerSubalgebraSupAdjoin C a := ⟨h, MonomialElements.le_centerSubalgebra B hh⟩
  have hfe : f * hR = gR := Subtype.ext (by show (f : Ω) * h = g; rw [hf, div_mul_cancel₀ _ h0'])
  have hn1 : ‖((hR : centerSubalgebraSupAdjoin C a) : Ω)‖ = 1 := by
    have : ‖h‖₊ = 1 := hn
    show ‖h‖ = 1
    rw [← coe_nnnorm, this]; rfl
  have eh : φ₁ hR = φ₂ hR := hB h hh _
  have eg : φ₁ gR = φ₂ gR := hB g hg _
  have e1 : φ₁ f * φ₁ hR = φ₂ f * φ₂ hR := by rw [← map_mul, ← map_mul, hfe, eg]
  rw [eh] at e1
  exact mul_right_cancel₀ (h0 hR hn1) e1

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
